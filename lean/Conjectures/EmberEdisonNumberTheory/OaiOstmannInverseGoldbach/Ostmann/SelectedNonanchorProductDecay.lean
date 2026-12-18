import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UniformFixedPivotHistoryEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialMovingAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexCharacterConjugation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OuterKernelFamily
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OuterDivisorParameters
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmallKernelMoment
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedNonanchorWitness
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLeftGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalSeparatedBulkBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingCoefficient.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem initialMovingTuple_scale (P : Finset ℕ) (b d r : ℕ)
    (sl sr : Fin d → P) (XL XR : P)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P) (X : ℝ) :
    ((∏ i, ((initialMovingTuple b d r sl sr XL XR y i : P) : ℕ) : ℕ) : ℝ) / X =
      ((XL : ℕ) * (XR : ℕ) * (∏ i, (y i : ℕ)) : ℕ) /
        (X / ((∏ i, ((Fin.append sl sr i : P) : ℕ)) : ℕ)) := by
  rw [initialMovingTuple_product, Nat.cast_mul, div_div_eq_mul_div]
  ring


theorem initial_moving_coefficient (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, p.Prime) (b d r : ℕ)
    (S : ∀ q : ℕ, Finset (ZMod q)) (fav : ℕ → Bool)
    (sl sr : Fin d → P) (hdistinct : Function.Injective (Fin.append sl sr))
    (XL XR : P) (y : MovingRegularSlot 0 (r + r) (b + b) → P)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (V : ℕ) :
    let q : Fin (d + d) → ℕ := fun i => ((Fin.append sl sr i : P) : ℕ)
    let hc : Pairwise (fun i j => (q i).Coprime (q j)) := fun i j hij =>
      (Nat.coprime_primes (hP _ (Fin.append sl sr i).property)
        (hP _ (Fin.append sl sr j).property)).mpr
          (fun h => hij (hdistinct (Subtype.ext h)))
    let M := (XL : ℕ) * (XR : ℕ) * ∏ i, (y i : ℕ)
    let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (Fin.append sl sr i).property⟩
    primeTupleFourierCoefficient P
      (Fin.append (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p))
        (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p)))
      ψ X V (initialMovingTuple b d r sl sr XL XR y) =
    ∑ s ∈ transferFrequencyRange V,
      normalizedFourierProfile (fun t => 𝓕 ψ t) s ((M : ℝ) / (X / (∏ i, q i : ℕ))) *
        (∏ i, spectatorHistoryLeaf (fun _ : Unit => M) (normalizedResidueFamily S (q i))
          (initialSpectatorCofactor q hc i) () s) *
        movingTaggedTransform
          (Sum.elim (fun a : Bool => if a then (XL : ℕ) else (XR : ℕ)) (fun i => (y i : ℕ)))
          (Sum.elim (fun _ => true) (fun _ => false))
          (normalizedResidueFamily S) (normalizedResidueFamily S) fav (∏ i, q i) s := by
  intro q hc M
  have : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (Fin.append sl sr i).property⟩
  unfold primeTupleFourierCoefficient
  apply Finset.sum_congr rfl
  intro s _
  rw [initialMovingTuple_scale]
  have hp : (∏ i, Sum.elim (fun a : Bool => if a then (XL : ℕ) else (XR : ℕ))
      (fun i => (y i : ℕ)) i) = M := by
    simp only [Fintype.prod_sum_type, Fintype.prod_bool, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
      ite_false, ite_true]
    rfl
  have ht := initial_moving_transform P b d r S fav sl sr XL XR y s
  dsimp only at ht
  rw [hp] at ht
  change _ = movingRegularTransform q (fun i => normalizedResidueFamily S (q i)) M s * _ at ht
  rw [initial_spectator_transform q hc] at ht
  rw [ht]
  dsimp only [M, q]
  simp only [mul_assoc]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem initialHalfAssemble_bulk {P : Type*} (b d r : ℕ)
    (sl : Fin d → P) (y : InitialRetainedSlot b r → P) (i : Fin b) :
    initialHalfAssemble b d r sl y (i.castAdd (d + r)).succ = y (.inr (.inl i)) := by
  change (Sum.elim sl y) ((initialSpectatorSlotEquiv b d r).symm
    (initialSpectatorSlotEquiv b d r (.inr (.inr (.inl i))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem initialHalfCutoffWeight_assembled {P : Type*} (value : P → ℕ) (b d r : ℕ)
    (cb cd : ℝ) (sl : Fin d → P) (y : InitialRetainedSlot b r → P) :
    initialHalfCutoffWeight value b d r cb cd (Fin.tail (initialHalfAssemble b d r sl y)) =
      initialLogSumWeight value cb (fun i => y (.inr (.inl i))) *
        initialLogSumWeight value cd sl := by
  unfold initialHalfCutoffWeight
  simp only [Fin.tail, initialHalfAssemble_bulk, initialHalfAssemble_spectator]

noncomputable def initialMovingCutoffWeight {P : Type*} (value : P → ℕ) (b d r : ℕ)
    (cb cd : ℝ) (sl sr : Fin d → P) (y : MovingRegularSlot 0 (r + r) (b + b) → P) : ℂ :=
  ((initialLogSumWeight value cb (fun i : Fin b => y ((), .inr (i.castAdd b))) *
    initialLogSumWeight value cd sl : ℝ) : ℂ) *
  ((initialLogSumWeight value cb (fun i : Fin b => y ((), .inr (Fin.natAdd b i))) *
    initialLogSumWeight value cd sr : ℝ) : ℂ)

theorem initialMovingTuple_cutoff {P : Type*} (value : P → ℕ) (b d r : ℕ)
    (cb cd : ℝ) (sl sr : Fin d → P) (XL XR : P)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P) :
    doubledHalfWeight (fun x : Fin (b + (d + r) + 1) → P =>
      (initialHalfCutoffWeight value b d r cb cd (Fin.tail x) : ℂ))
      (initialMovingTuple b d r sl sr XL XR y) =
    initialMovingCutoffWeight value b d r cb cd sl sr y := by
  let z : Bool ⊕ MovingRegularSlot 0 (r + r) (b + b) → P :=
    Sum.elim (fun a : Bool => if a then XL else XR) y
  have hx := initial_reassembled_moving_tuple b d r sl sr z
  change _ = initialMovingTuple b d r sl sr XL XR y at hx
  rw [← hx]
  simp only [doubledHalfWeight, Fin.append_left, Fin.append_right]
  change (initialHalfCutoffWeight value b d r cb cd
    (Fin.tail (initialHalfAssemble b d r sl (z ∘ initialRetainedIndexEquiv b r ∘ Sum.inl))) : ℂ) *
      (initialHalfCutoffWeight value b d r cb cd
    (Fin.tail (initialHalfAssemble b d r sr (z ∘ initialRetainedIndexEquiv b r ∘ Sum.inr))) : ℂ) = _
  rw [initialHalfCutoffWeight_assembled, initialHalfCutoffWeight_assembled]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalLargeMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_original_large_first_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) → 2 ≤ Q.toList.prod →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧
        (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R m) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖) ≤
        Real.exp ((9 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T) + Real.exp (-113 * T) := by
  filter_upwards [eventual_principalFourier_grid H Φ hH hΦ,
    eventual_large_kernel_prime_moment hB Cpop hCpop H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hgrid hm hT
  intro Q hQ D P N Z k l hK hQT hlarge hL hL2 hP hodd hPZ hZ hpop hZU hk hsize
    hkL hkU hl hlL hlU hN h₀ θ R hrange
  let S := largeSquarefreeKernels Q.toList.prod N
  let B := Real.exp ((9 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)
  have hLe : (Q.toList.prod : ℝ) ≤ Real.exp T :=
    hL.trans (Real.exp_le_exp.mpr (by linarith))
  have hcard : (S.card : ℝ) ≤ Real.exp (14 * T) :=
    (Nat.cast_le.mpr (filteredKernel_card_le Q.toList.prod N _)).trans hN
  have hspec (s : ℕ) (hs : s ∈ S) := largeSquarefreeKernels_spec Q.toList.prod N s hL2 hs
  have hprodOdd (m : ℕ) (hm : m ∈ primeSubsetProducts P k) : Odd m :=
    (Finset.mem_filter.mp (primeSubsetProducts_mem_range P k Z hP hodd hPZ hm)).2.1
  have hcover (m : ℕ) (hmem : m ∈ primeSubsetProducts P k) :
      ∃ i : smallKernelParameters T Q.toList.prod,
        ‖principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
    obtain ⟨hh, hθ0, hθ1, hR, hRU, hmargin⟩ := hrange m hmem
    obtain ⟨i, hi, _, he⟩ := hgrid Q hQ D m N (h₀ m) (θ m) (R m) hQT hlarge hLe
      (hprodOdd m hmem) hh hθ0 hθ1 hR hRU hmargin hN
    exact ⟨⟨i, hi⟩, he⟩
  have hkP : k ≤ P.card := by nlinarith
  have hne : (primeSubsetProducts P k).Nonempty := by
    apply Finset.card_pos.mp
    rw [primeSubsetProducts_card P k hP]
    exact Nat.choose_pos hkP
  obtain ⟨m₀, hm₀⟩ := hne
  obtain ⟨i₀, _⟩ := hcover m₀ hm₀
  have hex (m : ℕ) : ∃ i : smallKernelParameters T Q.toList.prod,
      m ∈ primeSubsetProducts P k →
        ‖principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
    by_cases hh : m ∈ primeSubsetProducts P k
    · obtain ⟨i, hi⟩ := hcover m hh
      exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h => (hh h).elim⟩
  choose pick hpick using hex
  let SR := S.biUnion Nat.primeFactors
  have hmoment := hm Q hQ D P S SR N Z k l hK hQT hlarge hL
    (fun s hs => (hspec s hs).2.2.1)
    (fun s hs => Finset.subset_biUnion_of_mem Nat.primeFactors hs)
    (fun s hs => ⟨(hspec s hs).2.2.2.2, (hspec s hs).2.2.2.1.symm⟩) hP hodd
    (fun s hs => (hspec s hs).2.1) hPZ hcard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hN
    (fun m => ⟨(pick m).val, smallKernelParameters_principal T Q.toList.prod (pick m).property⟩)
  have hmean := quadraticArrayStatistic_mean_of_moment P S k l
    (fun i : smallKernelParameters T Q.toList.prod => fixedQuadraticCoefficient T Q hQ D Φ i)
    pick B hP hl (by positivity) (by simpa only [quadraticArrayStatistic] using hmoment)
  rw [← primeSubsetProducts_card P k hP]
  rw [← primeSubsetProducts_card P k hP] at hmean
  apply finite_mean_pointwise_le_add _ _ _ (Real.exp (-113 * T)) B (Real.exp_nonneg _) _ hmean
  intro m hmem
  have hp := hpick m hmem
  have hh := norm_add_le
    (principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
      quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
    (quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
  simp only [sub_add_cancel] at hh
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalOuterMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_original_outer_first_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧ H * R m * Q.toList.prod ≤ N) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k, ∑ d ∈ m.divisors.erase 1,
          ‖quadraticArrayStatistic (squarefreeKernelSupport Q.toList.prod N) m
            (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m))‖) ≤
        (2 : ℝ) ^ k * (Real.exp ((-799 / 1000 : ℝ) * Q.card) +
          Real.exp (-10 * T) + Real.exp (-113 * T)) := by
  classical
  filter_upwards [eventual_fixed_quadratic_family_covers H Φ hH hΦ,
    eventual_outer_kernel_prime_moment hB Cpop hCpop H Φ hH hΦ,
    eventually_ge_atTop (1 : ℝ)] with T hgrid hm hT
  intro Q hQ D P N Z k l hK hKU hlarge hL hP hodd hPZ hmin hZ hpop hZU hk hsize
    hkL hkU hl hlL hlU hN h₀ θ R hrange
  let A := primeSubsetProducts P k
  let S := squarefreeKernelSupport Q.toList.prod N
  let active (m : ℕ) := (m.divisors.erase 1).filter (fun d => d ^ 2 ≤ N)
  let f (m d : ℕ) := ‖quadraticArrayStatistic S m
    (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m))‖
  let g (m : ℕ) (i : outerQuadraticParameters T Q.toList.prod) :=
    ‖quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖
  let B := Real.exp ((-799 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)
  have hQT : (Q.card : ℝ) ≤ T := hKU.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num))
  have hLe : (Q.toList.prod : ℝ) ≤ Real.exp T :=
    hL.trans (Real.exp_le_exp.mpr (by linarith))
  have hspec (s : ℕ) (hs : s ∈ S) := (mem_squarefreeKernelSupport Q.toList.prod N s).mp hs
  have hcard : (S.card : ℝ) ≤ Real.exp (14 * T) :=
    (Nat.cast_le.mpr (squarefreeKernelSupport_card_le Q.toList.prod N)).trans hN
  have hcover (m : ℕ) (hmem : m ∈ A) (d : ℕ) (hd : d ∈ active m) :
      ∃ i : outerQuadraticParameters T Q.toList.prod, f m d ≤ g m i + Real.exp (-113 * T) := by
    obtain ⟨hdM, hdN⟩ := Finset.mem_filter.mp hd
    obtain ⟨hh, hθ0, hθ1, hR, hRU, _⟩ := hrange m hmem
    have hd0 : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hdM)
    have hdU := outerDivisor_upper T N d hN hdN
    have hmOdd : Odd m :=
      (Finset.mem_filter.mp (primeSubsetProducts_mem_range P k Z hP hodd hPZ hmem)).2.1
    obtain ⟨i, hi, hid, _, he⟩ := hgrid Q hQ D m (h₀ m) d (θ m) (R m)
      hQT hlarge hLe hmOdd hh hd0 hdU hθ0 hθ1 hR hRU
    have hiO : i ∈ outerQuadraticParameters T Q.toList.prod :=
      Finset.mem_filter.mpr ⟨hi, hid ▸ primeProduct_divisor_lower P hP k m d
        (Real.exp T) hmin hmem hdM⟩
    have herr : ‖quadraticArrayStatistic S m
        (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m)) -
        quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
        Real.exp (-113 * T) := by
      apply quadraticArrayStatistic_grid_error
      · exact fun s hs => (hspec s hs).1
      · exact hcard
      · exact fun s hs => he s (hspec s hs).1 ((Nat.cast_le.mpr (hspec s hs).2.1).trans hN)
    refine ⟨⟨i, hiO⟩, ?_⟩
    have hh := norm_add_le
      (quadraticArrayStatistic S m (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m)) -
        quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i))
      (quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i))
    simp only [sub_add_cancel] at hh
    change _ ≤ _ + _
    exact hh.trans (by linarith)
  have hmean (pick : ℕ → outerQuadraticParameters T Q.toList.prod) :
      (A.card : ℝ)⁻¹ * (∑ m ∈ A, g m (pick m)) ≤ B := by
    let SR := S.biUnion Nat.primeFactors
    have hmoment := hm Q hQ D P S SR N Z k l hK hKU hlarge hL
      (fun s hs => (hspec s hs).2.2.1)
      (fun s hs => Finset.subset_biUnion_of_mem Nat.primeFactors hs) hP hodd
      (fun s hs => (hspec s hs).2.1) hPZ hcard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hN pick
    have hh := quadraticArrayStatistic_mean_of_moment P S k l
      (fun i : outerQuadraticParameters T Q.toList.prod => fixedQuadraticCoefficient T Q hQ D Φ i)
      pick B hP hl (by positivity) (by simpa only [quadraticArrayStatistic] using hmoment)
    simpa only [A, g, primeSubsetProducts_card P k hP] using hh
  have htrim (m : ℕ) (hmem : m ∈ A) :
      (∑ d ∈ m.divisors.erase 1, f m d) = ∑ d ∈ active m, f m d := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hn : d ^ 2 ≤ N
    · simp only [hn, ite_true]
    · simp only [hn, ite_false]
      symm
      change ‖quadraticArrayStatistic S m _‖ = 0
      rw [quadraticArrayStatistic_zero_outer Q hQ D m N d (h₀ m) (θ m) (R m) H Φ S
        (by have hh := (hrange m hmem).2.2.2.1; linarith) hH
        (fun s hs => (hspec s hs).1) (hrange m hmem).2.2.2.2.2 (Nat.lt_of_not_ge hn) hΦ,
        norm_zero]
  rw [← primeSubsetProducts_card P k hP]
  change (A.card : ℝ)⁻¹ * (∑ m ∈ A, ∑ d ∈ m.divisors.erase 1, f m d) ≤ _
  rw [Finset.sum_congr rfl htrim]
  apply finite_inner_sum_mean_le A active f g ((2 : ℝ) ^ k) (Real.exp (-113 * T)) B
    (by positivity) (by positivity) (by positivity)
    (fun _ _ _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) _ hcover hmean
  intro m hm
  have hc : (active m).card ≤ m.divisors.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.card_le_card (Finset.erase_subset _ _))
  have he := primeProduct_divisors_card P hP k m hm
  exact_mod_cast hc.trans_eq he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalSmallMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_original_small_second_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧
        (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R m) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖ ^ 2) ≤
        (Real.exp ((103 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T) +
          Real.exp (-113 * T)) ^ 2 := by
  filter_upwards [eventual_principalFourier_grid H Φ hH hΦ,
    eventual_small_kernel_prime_moment hB Cpop hCpop H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hgrid hm hT
  intro Q hQ D P N Z k l hK hQT hlarge hL hP hodd hPZ hZ hpop hZU hk hsize
    hkL hkU hl hlL hlU hN h₀ θ R hrange
  let S := smallSquarefreeKernels Q.toList.prod N
  let B := Real.exp ((103 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)
  have hLe : (Q.toList.prod : ℝ) ≤ Real.exp T :=
    hL.trans (Real.exp_le_exp.mpr (by linarith))
  have hcard : (S.card : ℝ) ≤ Real.exp (14 * T) :=
    (Nat.cast_le.mpr (filteredKernel_card_le Q.toList.prod N _)).trans hN
  have hspec (s : ℕ) (hs : s ∈ S) := smallSquarefreeKernels_spec Q.toList.prod N s hs
  have hprodOdd (m : ℕ) (hm : m ∈ primeSubsetProducts P k) : Odd m :=
    (Finset.mem_filter.mp (primeSubsetProducts_mem_range P k Z hP hodd hPZ hm)).2.1
  have hcover (m : ℕ) (hmem : m ∈ primeSubsetProducts P k) :
      ∃ i : smallKernelParameters T Q.toList.prod,
        ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
    obtain ⟨hh, hθ0, hθ1, hR, hRU, hmargin⟩ := hrange m hmem
    obtain ⟨i, hi, he, _⟩ := hgrid Q hQ D m N (h₀ m) (θ m) (R m) hQT hlarge hLe
      (hprodOdd m hmem) hh hθ0 hθ1 hR hRU hmargin hN
    exact ⟨⟨i, hi⟩, he⟩
  have hkP : k ≤ P.card := by nlinarith
  have hne : (primeSubsetProducts P k).Nonempty := by
    apply Finset.card_pos.mp
    rw [primeSubsetProducts_card P k hP]
    exact Nat.choose_pos hkP
  obtain ⟨m₀, hm₀⟩ := hne
  obtain ⟨i₀, _⟩ := hcover m₀ hm₀
  have hex (m : ℕ) : ∃ i : smallKernelParameters T Q.toList.prod,
      m ∈ primeSubsetProducts P k →
        ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
    by_cases hh : m ∈ primeSubsetProducts P k
    · obtain ⟨i, hi⟩ := hcover m hh
      exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h => (hh h).elim⟩
  choose pick hpick using hex
  let SR := S.biUnion Nat.primeFactors
  have hmoment := hm Q hQ D P S SR N Z k l hK hQT hlarge hL
    (fun s hs => (hspec s hs).2.2.1)
    (fun s hs => Finset.subset_biUnion_of_mem Nat.primeFactors hs)
    (fun s hs => (hspec s hs).2.2.2.2) hP hodd
    (fun s hs => (hspec s hs).2.1) hPZ hcard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hN pick
  have hsecond := finite_second_mean_le_of_even_moment (primeSubsetProducts P k)
    (fun m => ‖quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m))‖)
    B l hl (by simpa only [primeSubsetProducts_card P k hP, quadraticArrayStatistic] using hmoment)
  rw [← primeSubsetProducts_card P k hP]
  apply finite_second_moment_pointwise_le_add _ _ _ (Real.exp (-113 * T)) B
    (Real.exp_nonneg _) (by positivity) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) _ hsecond
  intro m hmem
  have hp := hpick m hmem
  have hh := norm_add_le
    (principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
      quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
    (quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
  simp only [sub_add_cancel] at hh
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalWitnessProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap Classical

theorem eventual_original_witness_probability (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      2 ≤ Q.toList.prod →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      1 ≤ N → (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧
        (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R m) →
      (∀ m ∈ primeSubsetProducts P k, H * R m * Q.toList.prod ≤ N) →
      Real.exp ((3 / 200 : ℝ) * Q.card) ≤ (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖originalPositiveFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖) →
      Real.exp (-(Q.card : ℝ) / 5) ≤ (P.card.choose k : ℝ)⁻¹ *
        ((primeSubsetProducts P k).filter (fun m =>
          principalSmallWitness Q hQ D m N (h₀ m) (θ m) (R m) Φ)).card := by
  classical
  filter_upwards [eventual_original_small_second_moment hB Cpop hCpop H Φ hH hΦ,
    eventual_original_large_first_moment hB Cpop hCpop H Φ hH hΦ,
    eventual_original_off_witness_mean hB Cpop hCpop H Φ hH hΦ,
    eventual_original_outer_first_moment hB Cpop hCpop H Φ hH hΦ,
    eventual_two_pow_moment_budget, eventually_ge_atTop (1 : ℝ)] with T hs hl ho hr hp hT
  intro Q hQ D P N Z k l hK hK3 hKU hlarge hL hL2 hP hodd hPZ hmin hZ hpop hZU hk hsize
    hkL hkU hll hlL hlU hN1 hN h₀ θ R hrange hcut hfirst
  have hQT : (Q.card : ℝ) ≤ T := hKU.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num))
  have hK3' : (3000 : ℝ) ≤ Q.card := by exact_mod_cast hK3
  have hK1 : 1 ≤ Q.card := by omega
  have hsecond := hs Q hQ D P N Z k l hK hQT hlarge hL hP hodd hPZ hZ hpop hZU
    hk hsize hkL hkU hll hlL hlU hN h₀ θ R hrange
  have hlargeMean := hl Q hQ D P N Z k l hK hQT hlarge hL hL2 hP hodd hPZ hZ hpop hZU
    hk hsize hkL hkU hll hlL hlU hN h₀ θ R hrange
  have hfail := ho Q hQ D P N Z k l hK hK1 hQT hlarge hL hP hodd hPZ hZ hpop hZU
    hk hsize hkL hkU hll hlL hlU hN h₀ θ R hrange
  have houter := hr Q hQ D P N Z k l hK hKU hlarge hL hP hodd hPZ hmin hZ hpop hZU
    hk hsize hkL hkU hll hlL hlU hN h₀ θ R (fun m hm =>
      ⟨(hrange m hm).1, (hrange m hm).2.1, (hrange m hm).2.2.1,
        (hrange m hm).2.2.2.1, (hrange m hm).2.2.2.2.1, hcut m hm⟩)
  have houterOne := houter.trans (original_outer_moment_budget T Q.card k hK3' hQT
    (hp k Q.card hk hkU hK))
  rw [← primeSubsetProducts_card P k hP] at hfirst hsecond hlargeMean hfail houterOne ⊢
  apply original_moment_witness_probability (primeSubsetProducts P k)
    (fun m => principalSmallWitness Q hQ D m N (h₀ m) (θ m) (R m) Φ)
    (fun m => ‖originalPositiveFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖)
    (fun m => ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖)
    (fun m => ‖principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖)
    (fun m => ∑ d ∈ m.divisors.erase 1, ‖quadraticArrayStatistic
      (squarefreeKernelSupport Q.toList.prod N) m
      (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m))‖)
    T Q.card hK3' hQT _ hfirst hsecond hlargeMean houterOne hfail
  intro m hm
  have hmpos : 0 < m := by
    have hh := primeSubsetProducts_mem_range P k Z hP hodd hPZ hm
    have hh' := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
    omega
  let : NeZero m := ⟨hmpos.ne'⟩
  exact originalPositiveFourier_norm_le_kernels Q hQ D m N (h₀ m) (θ m) (R m) H Φ
    (by have hh := (hrange m hm).2.2.2.1; linarith) hH hN1 (hcut m hm) hΦ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedAnchorNaturalEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem uniform_selected_anchor_natural_energy (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K d ε : ℝ) (hd : 0 ≤ d) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ M : ℝ in atTop,
    let V := naturalTransferCutoff (d * M) M
    ∀ {I : Type*} [Fintype I] (role : I → CopyScheduleRole) (size : I → ℕ)
      (χ : (Σ a, Fin (size a)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ a, Fin (size a)) → ℕ → ℂ) (pivot : ℕ → (Σ a, Fin (size a)))
      (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
      (_hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
      (p : I) (_hp : role p = .pivot n) (_hunique : ∀ j, role j = .pivot n → j = p)
      (m : ℕ) (bulk : Fin m ↪ (Σ a, Fin (size a)))
    (hrole : ∀ i, role (bulk i).1 = .word)
      (X lo upper : ℝ)
      (P : Finset ℕ) (cells : (Σ a, Fin (size a)) → Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime ∧ V n < p)
      (_hX : 0 < X) (_hXlo : 1 < X * lo) (_hlo : Real.exp (d * M - C₀) ≤ lo)
      (_hsub : ∀ j, cells j ⊆ P) (_hmass : ∀ j, 0 < ∑ p ∈ cells j, (p : ℝ)⁻¹)
      (h J : ℕ)
      (_hsmall : V n ^ ((2 ^ (n + 1) - 1) * (n + 2)) ≤ 2 ^ h)
      (_hrange : ∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J))
      (a C₁ L z : ℝ) (_ha : 0 < a) (_hL : 1 ≤ L)
      (_hcell : a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹) (_hJ : (J : ℝ) ≤ Real.exp (C₁ * L))
      (_hz : 0 < z) (_hm : (m : ℝ) ≤ z * L)
      (_hbulk : ∀ x, L ≤ ∑ p ∈ cells (copyScheduleOrigin n
        (selectedBulkCoordinates (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole x).val.val), (p : ℝ)⁻¹)
      (atomLo atomHi : I → ℕ) (_hranges : ranges = atomIntervalRanges role atomLo atomHi)
      (_hpositive : 0 < ∏ h : CopyScheduleH role n, (atomLo (copyScheduleOrigin n h.val) : ℝ))
      (A B : ℕ) (_hA : 0 < A) (gap : ℝ) (_hgap : Real.exp gap * (B : ℝ) ≤ ∏ h : CopyScheduleH role n, (atomLo (copyScheduleOrigin n h.val) : ℝ)),
      (∑ N ∈ Finset.Icc A B,
        (constituentMatchingFamily role size χ κ pivot n P (fun p hp => (hP p hp).1) cells
          childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo upper)
          (scheduledFrequencyHistory V n)
          (selectedAnchorMatchingSet (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole) N).re) ≤
      Real.exp (-gap) *
        (Fintype.card (SelectedNonbulkH (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole)).factorial *
        (∏ h : SelectedNonbulkH (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole,
          (∑ p ∈ cells (copyScheduleOrigin n h.val.val), (p : ℝ)⁻¹)⁻¹) *
        Real.exp ((Real.log 2 + Real.log z) * (2 ^ n * m : ℕ) +
          ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * M)) := by
  filter_upwards [uniform_constituent_natural_history_energy n ψ C₀ K d ε hd hε hψ] with M hE
  intro V I instI role size χ κ pivot hκ childBound pivotBound ranges i hi hu p hp hunique m bulk hrole
    X lo upper P cells hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L z ha hL
    hcell hJ hz hm hbulk atomLo atomHi hranges hpositive A B hA gap hgap
  apply selected_anchor_diagonal_on_product role size χ κ pivot n m P (fun p hp => (hP p hp).1) cells
    childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo upper) (scheduledFrequencyHistory V n)
    hκ (scheduledFrequencyHistory_injective V n) (scheduledRootIndex V n)
    (scheduledRootIndex_eq_iff V n) bulk hrole atomLo atomHi hranges A B hA gap
    ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * M) L z
    hpositive hgap (lt_of_lt_of_le zero_lt_one hL) hz hm (fun _ => hmass _) hbulk
  intro N _
  exact hE role size childBound pivotBound ranges i hi hu p hp hunique X lo upper N P cells
    hP hX hXlo hlo hsub (fun j => (hmass j).ne') h J hsmall hrange a C₁ L ha hL hcell hJ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedNaturalAnchorDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem eventual_selected_natural_anchor_decay (n Bnb : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K d ε c B B₁ C₁ a z : ℝ)
    (hd : 0 ≤ d) (hε : 0 < ε) (hc : 0 ≤ c) (ha : 0 < a)
    (hC₁ : 0 ≤ C₁) (hz : 1 ≤ z)
    (hbudget : 4 * c * Bnb ≤ z)
    (hB : 2 * B₁ + (C₁ + max (Real.log (3 / a)) 0 + ε) + Real.log 2 + 6 ≤ B)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∃ M₀ : ℝ, ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, M₀ ≤ (m : ℝ) →
    let M := (m : ℝ)
    let V := naturalTransferCutoff (d * M) M
    ∀ {I : Type*} [Fintype I] (role : I → CopyScheduleRole) (size : I → ℕ)
      (χ : (Σ a, Fin (size a)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ a, Fin (size a)) → ℕ → ℂ) (pivot : ℕ → (Σ a, Fin (size a)))
      (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
      (_hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
      (p : I) (_hp : role p = .pivot n) (_hunique : ∀ j, role j = .pivot n → j = p)
      (bulk : Fin m ↪ (Σ a, Fin (size a)))
    (hrole : ∀ i, role (bulk i).1 = .word)
      (X lo upper : ℝ)
      (P : Finset ℕ) (cells : (Σ a, Fin (size a)) → Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime ∧ V n < p)
      (_hX : 0 < X) (_hXlo : 1 < X * lo) (_hlo : Real.exp (d * M - C₀) ≤ lo)
      (_hsub : ∀ j, cells j ⊆ P) (_hmass : ∀ j, 0 < ∑ p ∈ cells j, (p : ℝ)⁻¹)
      (h J : ℕ)
      (_hsmall : V n ^ ((2 ^ (n + 1) - 1) * (n + 2)) ≤ 2 ^ h)
      (_hrange : ∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J))
      (_hL : 1 ≤ L) (_hLM : L ≤ M)
      (_hcell : a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹) (_hJ : (J : ℝ) ≤ Real.exp (C₁ * L))
      (_hm : (m : ℝ) ≤ z * L) (_hmlo : z * L / 2 ≤ (m : ℝ))
      (_hbulk : ∀ x, L ≤ ∑ p ∈ cells (copyScheduleOrigin n
        (selectedBulkCoordinates (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole x).val.val), (p : ℝ)⁻¹)
      (atomLo atomHi : I → ℕ) (_hranges : ranges = atomIntervalRanges role atomLo atomHi)
      (_hpositive : 0 < ∏ h : CopyScheduleH role n, (atomLo (copyScheduleOrigin n h.val) : ℝ))
      (A top : ℕ) (_hA : 0 < A) (gap : ℝ) (_hgap : Real.exp gap * (top : ℝ) ≤ ∏ h : CopyScheduleH role n, (atomLo (copyScheduleOrigin n h.val) : ℝ))
      (_hgaprate : (B + 20 * Real.log z - 1) * (2 ^ n : ℕ) * M ≤ gap)
      (_hcard : Nat.card {i : Σ a, Fin (size a) //
        i ∉ Set.range bulk ∧ role i.1 ≠ .outside} ≤ Bnb)
      (_hmassnb : ∀ h : SelectedNonbulkH (fun i : Σ a, Fin (size a) => role i.1)
        n m bulk hrole, Real.exp (-c * L) ≤
          ∑ p ∈ cells (copyScheduleOrigin n h.val.val), (p : ℝ)⁻¹),
      (∑ N ∈ Finset.Icc A top,
        (constituentMatchingFamily role size χ κ pivot n P (fun p hp => (hP p hp).1) cells
          childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo upper)
          (scheduledFrequencyHistory V n)
          (selectedAnchorMatchingSet (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole) N).re) ≤
        Real.exp (-(2 * B₁ + 4) * (2 ^ n : ℕ) * M) := by
  obtain ⟨M₀, hM₀⟩ := (eventually_atTop.mp
    (uniform_selected_anchor_natural_energy n ψ C₀ K d ε hd hε hψ))
  refine ⟨M₀, ?_⟩
  filter_upwards [eventual_selected_nonbulk_cost n Bnb c 1 z hc (by norm_num)
    (lt_of_lt_of_le zero_lt_one hz) (by simpa only [one_mul] using hbudget)] with L hnb
  intro m hm₀ M V I instI role size χ κ pivot hκ childBound pivotBound ranges i hi hu p hp hunique
    bulk hrole X lo upper P cells hP hX hXlo hlo hsub hmass h J hsmall hrange hL hLM
    hcell hJ hm hmlo hbulk atomLo atomHi hranges hpositive A top hA gap hgap hgaprate hcard hmassnb
  have he := hM₀ M hm₀ role size χ κ pivot hκ childBound pivotBound ranges i hi hu p hp hunique
    m bulk hrole X lo upper P cells hP hX hXlo hlo hsub hmass h J hsmall hrange
    a C₁ L z ha hL hcell hJ (lt_of_lt_of_le zero_lt_one hz) hm hbulk
    atomLo atomHi hranges hpositive A top hA gap hgap
  have hn := hnb (fun i : Σ a, Fin (size a) => role i.1) m bulk hrole hmlo hcard
    (fun h => ∑ p ∈ cells (copyScheduleOrigin n h.val), (p : ℝ)⁻¹) hmassnb
  simp only [one_mul] at hn
  have hpow : (1 : ℝ) ≤ (2 ^ n : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  have henergy :
      (C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * M ≤
        (C₁ + max (Real.log (3 / a)) 0 + ε) * (2 ^ n : ℕ) * M := by
    have hfirst := mul_le_mul_of_nonneg_left hLM
      (mul_nonneg (add_nonneg hC₁ (le_max_right (Real.log (3 / a)) 0)) (Nat.cast_nonneg (α := ℝ) (2 ^ n)))
    have hsecond := mul_le_mul_of_nonneg_left hpow (mul_nonneg hε.le (Nat.cast_nonneg m))
    change ε * M * 1 ≤ ε * M * (2 ^ n : ℕ) at hsecond
    nlinarith only [hfirst, hsecond]
  have hsmall := character_anchor_diagonal_small B B₁
    (C₁ + max (Real.log (3 / a)) 0 + ε) z M gap
    ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * M)
    (selectedNonbulkCost (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole
      (fun h => ∑ p ∈ cells (copyScheduleOrigin n h.val), (p : ℝ)⁻¹))
    n hz (Nat.cast_nonneg m) hB hgaprate henergy hn
  exact he.trans (by simpa only [selectedNonbulkCost, Nat.cast_mul, mul_assoc] using hsmall)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedAnchorSymmetry.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem selectedAnchorMatchingSet_symm {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : Equiv.Perm (CopyScheduleH role n))
    (he : e ∈ selectedAnchorMatchingSet role n m bulk hbulk) :
    e.symm ∈ selectedAnchorMatchingSet role n m bulk hbulk := by
  obtain ⟨hl, hc⟩ := (mem_selectedAnchorMatchingSet role n m bulk hbulk e).mp he
  have hl' : ∀ h, selectedBulkLabel role n m bulk hbulk (e.symm h) = selectedBulkLabel role n m bulk hbulk h := by
    intro h
    simpa only [e.apply_symm_apply] using (hl (e.symm h)).symm
  apply (mem_selectedAnchorMatchingSet role n m bulk hbulk e.symm).mpr
  refine ⟨hl', ?_⟩
  let f := separatedMatchingLeft (selectedSeparatedMatching role n m bulk hbulk ⟨e, hl⟩)
  let f' := separatedMatchingLeft (selectedSeparatedMatching role n m bulk hbulk ⟨e.symm, hl'⟩)
  intro x
  have hinv : f (f' x) = x := by
    apply (selectedBulkCoordinates role n m bulk hbulk).injective
    apply Subtype.ext
    have h := selectedBulkMatching_slot role n m bulk hbulk ⟨e, hl⟩ (f' x)
    have h' := selectedBulkMatching_slot role n m bulk hbulk ⟨e.symm, hl'⟩ x
    change e ((selectedBulkCoordinates role n m bulk hbulk (f' x)).val) =
      (selectedBulkCoordinates role n m bulk hbulk (f (f' x))).val at h
    change e.symm ((selectedBulkCoordinates role n m bulk hbulk x).val) =
      (selectedBulkCoordinates role n m bulk hbulk (f' x)).val at h'
    rw [← h', e.apply_symm_apply] at h
    exact h.symm
  have h := hc (f' x)
  change scheduledBulkAnchorCode n (f (f' x)) = scheduledBulkAnchorCode n (f' x) at h
  rw [hinv] at h
  exact h.symm

theorem selected_nonanchor_symm {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : Equiv.Perm (CopyScheduleH role n))
    (he : e ∈ cellPreservingMatchings (selectedBulkLabel role n m bulk hbulk) \
      selectedAnchorMatchingSet role n m bulk hbulk) :
    e.symm ∈ cellPreservingMatchings (selectedBulkLabel role n m bulk hbulk) \
      selectedAnchorMatchingSet role n m bulk hbulk := by
  obtain ⟨hl, hn⟩ := Finset.mem_sdiff.mp he
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_cellPreservingMatchings _ _).mpr
    intro h
    have hx := ((mem_cellPreservingMatchings _ _).mp hl) (e.symm h)
    simpa only [e.apply_symm_apply] using hx.symm
  · intro h
    exact hn (by simpa only [Equiv.symm_symm] using selectedAnchorMatchingSet_symm role n m bulk hbulk e.symm h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedSupportedPairDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
universe u
open Filter
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem eventual_selected_supported_pair_decay {I : Type u} [Fintype I]
    (role : I → CopyScheduleRole) (n Ar Kr : ℕ)
    (s C S H z α βw γs βa γw c : ℝ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hS : 1 ≤ S) (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hα : 0 < α) (hαw : α < βw) (hsw : γs < βw)
    (hαa : α < βa) (hwa : γw < βa) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (size : I → ℕ) (Smax : ℕ)
      (_hSmax : 1 ≤ Smax) (_hsize : ∀ i, size i ≤ Smax)
      (M : ℝ) (_hm : 0 ≤ M) (_hmL : M ≤ z * L) (_hSm : (Smax : ℝ) ≤ s * (1 + M))
      (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
      (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) (n + 1)))
      (_hχ : ∀ i, χ (copyScheduleOrigin (n + 1) (e i).val) = χ (copyScheduleOrigin (n + 1) i.val))
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (_hrange : ∀ j ≤ n + 1, ∀ r ∈ ranges j, r.atoms.length ≤ Ar)
      (_hcount : ∀ j ≤ n + 1, (ranges j).length ≤ Kr)
      (ψ : 𝓢(ℝ, ℂ)) (_hreal : ∀ y, conj (ψ y) = ψ y)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (_hX : 0 < X) (_hXlo : 1 < X * lo)
      (_hu : ∀ j ≤ n + 1, ∀ a b, role a = .pivot j → role b = .pivot j → a = b),
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let K := CopyScheduleH ρ (n + 1) ⊕ CopyScheduleY ρ (n + 1)
    let FP := WordFourierParameters.uniform (n + 1) (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
    ∀ (m : ℕ) (bulk : Fin m ↪ (Σ a, Fin (size a))) (hbulk : ∀ i, ρ (bulk i) = .word)
      (_he : e ∈ cellPreservingMatchings (selectedBulkLabel ρ (n + 1) m bulk hbulk) \
        selectedAnchorMatchingSet ρ (n + 1) m bulk hbulk)
      (small large : Fin (n + 1) → (Σ a, Fin (size a)))
      (_hsmall : ∀ j, ρ (small j) = .anchor j) (_hlarge : ∀ j, ρ (large j) = .anchor j)
      (_hp : ∀ j < n + 1, ρ (pivot j) = .pivot j)
      (P : Finset ℕ) (_hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
      (Q₀ : (Σ i, Fin (size i)) → Finset ℕ) (_hQP : ∀ i, Q₀ i ⊆ P)
      (_hQmass : ∀ i, 0 < ∑ q ∈ Q₀ i, (q : ℝ)⁻¹)
      (_hχsmall : ∀ j q, q ∈ Q₀ (small j) → χ (small j) q ^ 2 ≠ 1)
      (_hχword : ∀ i q, q ∈ Q₀ (bulk i) → χ (bulk i) q ^ 2 ≠ 1)
      (ℓs ℓw : ℝ) (_hℓs : 0 < ℓs) (_hℓw : 0 < ℓw) (Bs Bw Aw Ew Aa Ea : ℕ)
      (_hAw : 0 < Aw) (_hAa : 0 < Aa)
      (_hsmallrange : ∀ j q, q ∈ Q₀ (small j) → ℓs ≤ (q : ℝ) ∧ q ≤ Bs)
      (_hwordrange : ∀ i p, p ∈ Q₀ (bulk i) →
        (ℓw ≤ (p : ℝ) ∧ p ≤ Bw) ∧ (2 * Aw ≤ p ∧ p ≤ Ew))
      (_hlargerange : ∀ j p, p ∈ Q₀ (large j) → 2 * Aa ≤ p ∧ p ≤ Ea)
      (V R : ℝ) (_hV : 0 < V) (_hR : 3 ≤ R) (N : ℕ) (_hN : (N : ℝ) ≤ R)
      (_hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (_hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
      (Z : ℝ) (_hZ : 0 < Z) (_hproduct : ConstituentHProductLower role size (n + 1) childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo hi) Z)
      (cutoff : ℕ → ℕ) (_hcutoff : Monotone cutoff)
      (_hVfreq : (cutoff (n + 1) : ℝ) ≤ Real.exp (C * (1 + M)))
      (_hs₀ : SchwartzMap.seminorm ℝ 0 0 FP.profile ≤ S)
      (_hs₁ : SchwartzMap.seminorm ℝ 0 1 FP.profile ≤ S)
      (_hwidth : ∀ i, FP.upper i - FP.lower i ≤ Real.exp (C * (1 + M)))
      (_hEw : ((Nat.log 2 Ew + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)))
      (_hEa : ((Nat.log 2 Ea + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)))
      (_hQinv : ∀ i, (∑ q ∈ Q₀ i, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + M)))
      (_hshorts : Real.exp (c * Real.exp (α * L)) ≤ ℓs)
      (_hshortw : Real.exp (c * Real.exp (α * L)) ≤ ℓw)
      (_hlongw : Real.exp (Real.exp (βw * L)) ≤ (Aw : ℝ))
      (_hlonga : Real.exp (Real.exp (βa * L)) ≤ (Aa : ℝ))
      (_hBs : (Bs : ℝ) ≤ Real.exp (Real.exp (γs * L)))
      (_hBw : (Bw : ℝ) ≤ Real.exp (Real.exp (γw * L)))
      (_hmin : ∀ p ∈ P, Real.exp (c * Real.exp (α * L)) ≤ (p : ℝ))
      (_hratio : Real.log R / V ≤ Real.exp (H * (1 + M)))
      (_hprimefreq : ∀ p ∈ P, cutoff (n + 1) < p)
      (d d' : ScheduledFrequencyIndex cutoff (n + 1)),
    let Q : K → Finset ℕ := Sum.elim
      (fun h => Q₀ (copyScheduleOrigin (n + 1) h.val))
      (fun y => Q₀ (copyScheduleOrigin (n + 1) y.val))
    let core := fun x : K → P => constituentCharacterCore role size χ κ pivot (n + 1) P hprime
      childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
      (scheduledFrequencyHistory cutoff (n + 1)) (fun y => x (.inr y)) N
    ‖∑ x : K → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ h, primeSubsetPrior P (Q (.inl h)) (x (.inl (e h))) : ℝ) : ℂ) *
      (core x ((fun h => x (.inl h)), d) * conj (core x ((fun h => x (.inl (e h))), d')))‖ ≤
      (∏ h : CopyScheduleH ρ (n + 1), (∑ p ∈ Q (.inl h), (p : ℝ)⁻¹)⁻¹) * Z⁻¹ *
        Real.exp (-(c / 32) * Real.exp (α * L)) := by
  filter_upwards [eventual_constituent_supported_pair_from_sizes role (n + 1) Ar Kr
      s C S H z α βw γs c hs hC hS hH hz hα hαw hsw hc,
    eventual_constituent_supported_pair_from_sizes role (n + 1) Ar Kr
      s C S H z α βa γw c hs hC hS hH hz hα hαa hwa hc] with L hdecw hdeca
  intro size Smax hSmax hsize M hm hmL hSm χ κ pivot hκ e hχ childBound pivotBound ranges
    hrange hcount ψ hreal X lo hi hlo hhi hX hXlo hu ρ K FP m bulk hbulk he small large hsmall hlarge
    hp P hP hprime Q₀ hQP hQmass hχsmall hχword ℓs ℓw hℓs hℓw Bs Bw Aw Ew Aa Ea hAw hAa
    hsmallrange hwordrange hlargerange V R hV hR N hN hlowerP hupperP Z hZ hproduct
    cutoff hcutoff hVfreq hs₀ hs₁ hwidth hEw hEa hQinv hshorts hshortw hlongw hlonga hBs hBw
    hmin hratio hprimefreq d d' Q core
  let t := scheduledFrequencyHistory cutoff (n + 1) d
  let t' := scheduledFrequencyHistory cutoff (n + 1) d'
  have hnonneg : 0 ≤ (∏ h : CopyScheduleH ρ (n + 1),
      (∑ p ∈ Q (.inl h), (p : ℝ)⁻¹)⁻¹) * Z⁻¹ * Real.exp (-(c / 32) * Real.exp (α * L)) :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (inv_nonneg.mpr hZ.le))
      (Real.exp_nonneg _)
  by_cases hzero : ∀ (x : K → P) (l : CopyScheduleH ρ (n + 1) → P), core x (l, d) = 0
  · simp only [hzero, zero_mul, mul_zero, Finset.sum_const_zero, norm_zero]
    exact hnonneg
  by_cases hzero' : ∀ (x : K → P) (l : CopyScheduleH ρ (n + 1) → P), core x (l, d') = 0
  · simp only [hzero', map_zero, mul_zero, Finset.sum_const_zero, norm_zero]
    exact hnonneg
  push Not at hzero hzero'
  obtain ⟨x, l, hxl⟩ := hzero
  obtain ⟨x', l', hxl'⟩ := hzero'
  obtain ⟨ht, hn⟩ := constituentCharacterCore_nonzero_frequencies role size χ κ pivot (n + 1)
    P hprime childBound pivotBound ranges ψ X lo hi hX hXlo
    (scheduledFrequencyHistory cutoff (n + 1)) (fun y => x (.inr y)) N l d hxl
  obtain ⟨ht', hn'⟩ := constituentCharacterCore_nonzero_frequencies role size χ κ pivot (n + 1)
    P hprime childBound pivotBound ranges ψ X lo hi hX hXlo
    (scheduledFrequencyHistory cutoff (n + 1)) (fun y => x' (.inr y)) N l' d' hxl'
  have hfv := scheduledFrequencyHistory_all_bound cutoff hcutoff (n + 1) d
  have hfv' := scheduledFrequencyHistory_all_bound cutoff hcutoff (n + 1) d'
  obtain ⟨hfreq, hrealFreq⟩ := finite_frequency_range_data P hP R (cutoff (n + 1))
    hprimefreq hupperP (n + 1) t hn hfv
  obtain ⟨hfreq', hrealFreq'⟩ := finite_frequency_range_data P hP R (cutoff (n + 1))
    hprimefreq hupperP (n + 1) t' hn' hfv'
  obtain ⟨a, b, hab, hself, hreverse, hnonprincipal, hcases⟩ :=
    selected_nonanchor_prime_ranges ρ pivot n m bulk hbulk e he small large hsmall hlarge hp χ Q₀
      hχsmall hχword ℓs ℓw Bs Bw Aw Ew Aa Ea hsmallrange hwordrange hlargerange
  have hQP' : ∀ i, Q i ⊆ P := by intro i; cases i <;> exact hQP _
  have hQmass' : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹ := by intro i; cases i <;> exact hQmass _
  have hQinv' : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + M)) := by
    intro i; cases i <;> exact hQinv _
  rcases hcases with hcase | hcase
  · exact hdecw size Smax hSmax hsize M hm hmL hSm χ κ pivot hκ e hχ childBound pivotBound ranges
      hrange hcount ψ hreal X lo hi hlo hhi hu a b hab t t' ht ht' hself hreverse P hP hprime Q
      hQP' hQmass' hnonprincipal Aw Ew hAw hfreq hfreq'
      (fun p hp => (hcase.2 p hp).1) (fun p hp => (hcase.2 p hp).2) ℓs hℓs
      (fun q hq => (hcase.1 q hq).1) Bs (fun q => (hcase.1 q.val q.property).2)
      V R hV hR N hN hlowerP hupperP hrealFreq hrealFreq' Z hZ hproduct
      (cutoff (n + 1)) hVfreq hfv hfv' hs₀ hs₁ hwidth hEw hQinv' hshorts hlongw hBs hmin hratio
  · exact hdeca size Smax hSmax hsize M hm hmL hSm χ κ pivot hκ e hχ childBound pivotBound ranges
      hrange hcount ψ hreal X lo hi hlo hhi hu a b hab t t' ht ht' hself hreverse P hP hprime Q
      hQP' hQmass' hnonprincipal Aa Ea hAa hfreq hfreq'
      (fun p hp => (hcase.2 p hp).1) (fun p hp => (hcase.2 p hp).2) ℓw hℓw
      (fun q hq => (hcase.1 q hq).1) Bw (fun q => (hcase.1 q.val q.property).2)
      V R hV hR N hN hlowerP hupperP hrealFreq hrealFreq' Z hZ hproduct
      (cutoff (n + 1)) hVfreq hfv hfv' hs₀ hs₁ hwidth hEa hQinv' hshortw hlonga hBw hmin hratio

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedNonanchorProductDiagonal.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
universe u
open Filter
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem eventual_selected_nonanchor_product_diagonal {I : Type u} [Fintype I]
    (role : I → CopyScheduleRole) (n Ar Kr : ℕ)
    (s C S H z α βw γs βa γw c : ℝ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hS : 1 ≤ S) (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hα : 0 < α) (hαw : α < βw) (hsw : γs < βw)
    (hαa : α < βa) (hwa : γw < βa) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (size : I → ℕ) (Smax : ℕ)
      (_hSmax : 1 ≤ Smax) (_hsize : ∀ i, size i ≤ Smax)
      (M : ℝ) (_hm : 0 ≤ M) (_hmL : M ≤ z * L) (_hSm : (Smax : ℝ) ≤ s * (1 + M))
      (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
      (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (_hrange : ∀ j ≤ n + 1, ∀ r ∈ ranges j, r.atoms.length ≤ Ar)
      (_hcount : ∀ j ≤ n + 1, (ranges j).length ≤ Kr)
      (ψ : 𝓢(ℝ, ℂ)) (_hreal : ∀ y, conj (ψ y) = ψ y)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (_hX : 0 < X) (_hXlo : 1 < X * lo)
      (_hu : ∀ j ≤ n + 1, ∀ a b, role a = .pivot j → role b = .pivot j → a = b),
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let FP := WordFourierParameters.uniform (n + 1) (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
    ∀ (m : ℕ) (bulk : Fin m ↪ (Σ a, Fin (size a))) (hbulk : ∀ i, ρ (bulk i) = .word)
      (_hχ : ∀ e ∈ cellPreservingMatchings (selectedBulkLabel ρ (n + 1) m bulk hbulk) \
        selectedAnchorMatchingSet ρ (n + 1) m bulk hbulk,
        ∀ i, χ (copyScheduleOrigin (n + 1) (e i).val) = χ (copyScheduleOrigin (n + 1) i.val))
      (small large : Fin (n + 1) → (Σ a, Fin (size a)))
      (_hsmall : ∀ j, ρ (small j) = .anchor j) (_hlarge : ∀ j, ρ (large j) = .anchor j)
      (_hp : ∀ j < n + 1, ρ (pivot j) = .pivot j)
      (P : Finset ℕ) (_hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
      (Q₀ : (Σ i, Fin (size i)) → Finset ℕ) (_hQP : ∀ i, Q₀ i ⊆ P)
      (_hQmass : ∀ i, 0 < ∑ q ∈ Q₀ i, (q : ℝ)⁻¹)
      (_hχsmall : ∀ j q, q ∈ Q₀ (small j) → χ (small j) q ^ 2 ≠ 1)
      (_hχword : ∀ i q, q ∈ Q₀ (bulk i) → χ (bulk i) q ^ 2 ≠ 1)
      (ℓs ℓw : ℝ) (_hℓs : 0 < ℓs) (_hℓw : 0 < ℓw) (Bs Bw Aw Ew Aa Ea : ℕ)
      (_hAw : 0 < Aw) (_hAa : 0 < Aa)
      (_hsmallrange : ∀ j q, q ∈ Q₀ (small j) → ℓs ≤ (q : ℝ) ∧ q ≤ Bs)
      (_hwordrange : ∀ i p, p ∈ Q₀ (bulk i) →
        (ℓw ≤ (p : ℝ) ∧ p ≤ Bw) ∧ (2 * Aw ≤ p ∧ p ≤ Ew))
      (_hlargerange : ∀ j p, p ∈ Q₀ (large j) → 2 * Aa ≤ p ∧ p ≤ Ea)
      (V R : ℝ) (_hV : 0 < V) (_hR : 3 ≤ R) (a b : ℕ) (_ha : 0 < a) (_hb : (b : ℝ) ≤ R) (gap : ℝ)
      (_hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (_hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
      (productLower : ℝ) (_hproductLower : 0 < productLower)
      (_hgap : Real.exp gap * (b : ℝ) ≤ productLower)
      (_hproduct : ConstituentHProductLower role size (n + 1) childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) productLower)
      (cutoff : ℕ → ℕ) (_hcutoff : Monotone cutoff)
      (_hVfreq : (cutoff (n + 1) : ℝ) ≤ Real.exp (C * (1 + M)))
      (_hs₀ : SchwartzMap.seminorm ℝ 0 0 FP.profile ≤ S)
      (_hs₁ : SchwartzMap.seminorm ℝ 0 1 FP.profile ≤ S)
      (_hwidth : ∀ i, FP.upper i - FP.lower i ≤ Real.exp (C * (1 + M)))
      (_hEw : ((Nat.log 2 Ew + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)))
      (_hEa : ((Nat.log 2 Ea + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)))
      (_hQinv : ∀ i, (∑ q ∈ Q₀ i, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + M)))
      (_hshorts : Real.exp (c * Real.exp (α * L)) ≤ ℓs)
      (_hshortw : Real.exp (c * Real.exp (α * L)) ≤ ℓw)
      (_hlongw : Real.exp (Real.exp (βw * L)) ≤ (Aw : ℝ))
      (_hlonga : Real.exp (Real.exp (βa * L)) ≤ (Aa : ℝ))
      (_hBs : (Bs : ℝ) ≤ Real.exp (Real.exp (γs * L)))
      (_hBw : (Bw : ℝ) ≤ Real.exp (Real.exp (γw * L)))
      (_hmin : ∀ p ∈ P, Real.exp (c * Real.exp (α * L)) ≤ (p : ℝ))
      (_hratio : Real.log R / V ≤ Real.exp (H * (1 + M)))
      (_hprimefreq : ∀ p ∈ P, cutoff (n + 1) < p),
    let Sbad := cellPreservingMatchings (selectedBulkLabel ρ (n + 1) m bulk hbulk) \
      selectedAnchorMatchingSet ρ (n + 1) m bulk hbulk
    (∑ N ∈ Finset.Icc a b,
      (constituentMatchingFamily role size χ κ pivot (n + 1) P hprime Q₀ childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) (scheduledFrequencyHistory cutoff (n + 1)) Sbad N).re) ≤
      Real.exp (-gap) * ((Sbad.card : ℝ) *
        (Fintype.card (ScheduledFrequencyIndex cutoff (n + 1)) : ℝ) ^ 2 *
        (∏ h : CopyScheduleH ρ (n + 1),
          (∑ p ∈ Q₀ (copyScheduleOrigin (n + 1) h.val), (p : ℝ)⁻¹)⁻¹)) *
        Real.exp (-(c / 32) * Real.exp (α * L)) := by
  filter_upwards [eventual_selected_supported_pair_decay role n Ar Kr
    s C S H z α βw γs βa γw c hs hC hS hH hz hα hαw hsw hαa hwa hc] with L hdec
  intro size Smax hSmax hsize M hm hmL hSm χ κ pivot hκ childBound pivotBound ranges
    hrange hcount ψ hreal X lo hi hlo hhi hX hXlo hu ρ FP m bulk hbulk hχ small large hsmall hlarge
    hp P hP hprime Q₀ hQP hQmass hχsmall hχword ℓs ℓw hℓs hℓw Bs Bw Aw Ew Aa Ea hAw hAa
    hsmallrange hwordrange hlargerange V R hV hR a b ha hb gap hlowerP hupperP productLower hproductLower hgap hproduct
    cutoff hcutoff hVfreq hs₀ hs₁ hwidth hEw hEa hQinv hshorts hshortw hlongw hlonga hBs hBw
    hmin hratio hprimefreq Sbad
  apply constituentMatchingFamily_interval_pair_product role size χ κ pivot (n + 1) P hprime Q₀
    childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
    (scheduledFrequencyHistory cutoff (n + 1)) Sbad a b ha gap
    (Real.exp (-(c / 32) * Real.exp (α * L))) (Real.exp_nonneg _) productLower hproductLower hgap
  intro N hN e he d d' _
  have hinv := selected_nonanchor_symm ρ (n + 1) m bulk hbulk e he
  have hNr : (N : ℝ) ≤ R := (Nat.cast_le.mpr (Finset.mem_Icc.mp hN).2).trans hb
  have hh := hdec size Smax hSmax hsize M hm hmL hSm χ κ pivot hκ e.symm (hχ _ hinv)
    childBound pivotBound ranges hrange hcount ψ hreal X lo hi hlo hhi hX hXlo hu
    m bulk hbulk hinv small large hsmall hlarge hp P hP hprime Q₀ hQP hQmass hχsmall hχword
    ℓs ℓw hℓs hℓw Bs Bw Aw Ew Aa Ea hAw hAa hsmallrange hwordrange hlargerange
    V R hV hR N hNr hlowerP hupperP productLower hproductLower hproduct cutoff hcutoff hVfreq hs₀ hs₁ hwidth hEw hEa hQinv
    hshorts hshortw hlongw hlonga hBs hBw hmin hratio hprimefreq d d'
  simpa only [constituentOriginalMatchedPair, Equiv.symm_symm, Sum.elim_inl, Sum.elim_inr,
    finite_univ_canonical] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedNonanchorProductDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
universe u
open Filter
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem eventual_selected_nonanchor_product_decay {I : Type u} [Fintype I]
    (role : I → CopyScheduleRole) (n Ar Kr : ℕ)
    (s C S H z α βw γs βa γw c T : ℝ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hS : 1 ≤ S) (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hα : 0 < α) (hαw : α < βw) (hsw : γs < βw)
    (hαa : α < βa) (hwa : γw < βa) (hc : 0 < c) (hT : 0 ≤ T) :
    ∀ᶠ L : ℝ in atTop, ∀ (size : I → ℕ) (Smax : ℕ)
      (_hSmax : 1 ≤ Smax) (_hsize : ∀ i, size i ≤ Smax)
      (M : ℝ) (_hm : 0 ≤ M) (_hmL : M ≤ z * L) (_hSm : (Smax : ℝ) ≤ s * (1 + M))
      (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
      (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (_hrange : ∀ j ≤ n + 1, ∀ r ∈ ranges j, r.atoms.length ≤ Ar)
      (_hcount : ∀ j ≤ n + 1, (ranges j).length ≤ Kr)
      (ψ : 𝓢(ℝ, ℂ)) (_hreal : ∀ y, conj (ψ y) = ψ y)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (_hX : 0 < X) (_hXlo : 1 < X * lo)
      (_hu : ∀ j ≤ n + 1, ∀ a b, role a = .pivot j → role b = .pivot j → a = b),
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let FP := WordFourierParameters.uniform (n + 1) (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
    ∀ (m : ℕ) (bulk : Fin m ↪ (Σ a, Fin (size a))) (hbulk : ∀ i, ρ (bulk i) = .word)
      (_hχ : ∀ e ∈ cellPreservingMatchings (selectedBulkLabel ρ (n + 1) m bulk hbulk) \
        selectedAnchorMatchingSet ρ (n + 1) m bulk hbulk,
        ∀ i, χ (copyScheduleOrigin (n + 1) (e i).val) = χ (copyScheduleOrigin (n + 1) i.val))
      (small large : Fin (n + 1) → (Σ a, Fin (size a)))
      (_hsmall : ∀ j, ρ (small j) = .anchor j) (_hlarge : ∀ j, ρ (large j) = .anchor j)
      (_hp : ∀ j < n + 1, ρ (pivot j) = .pivot j)
      (P : Finset ℕ) (_hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
      (Q₀ : (Σ i, Fin (size i)) → Finset ℕ) (_hQP : ∀ i, Q₀ i ⊆ P)
      (_hQmass : ∀ i, 0 < ∑ q ∈ Q₀ i, (q : ℝ)⁻¹)
      (_hχsmall : ∀ j q, q ∈ Q₀ (small j) → χ (small j) q ^ 2 ≠ 1)
      (_hχword : ∀ i q, q ∈ Q₀ (bulk i) → χ (bulk i) q ^ 2 ≠ 1)
      (ℓs ℓw : ℝ) (_hℓs : 0 < ℓs) (_hℓw : 0 < ℓw) (Bs Bw Aw Ew Aa Ea : ℕ)
      (_hAw : 0 < Aw) (_hAa : 0 < Aa)
      (_hsmallrange : ∀ j q, q ∈ Q₀ (small j) → ℓs ≤ (q : ℝ) ∧ q ≤ Bs)
      (_hwordrange : ∀ i p, p ∈ Q₀ (bulk i) →
        (ℓw ≤ (p : ℝ) ∧ p ≤ Bw) ∧ (2 * Aw ≤ p ∧ p ≤ Ew))
      (_hlargerange : ∀ j p, p ∈ Q₀ (large j) → 2 * Aa ≤ p ∧ p ≤ Ea)
      (V R : ℝ) (_hV : 0 < V) (_hR : 3 ≤ R) (a b : ℕ) (_ha : 0 < a) (_hb : (b : ℝ) ≤ R) (gap : ℝ)
      (_hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (_hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
      (productLower : ℝ) (_hproductLower : 0 < productLower)
      (_hgap : Real.exp gap * (b : ℝ) ≤ productLower)
      (_hproduct : ConstituentHProductLower role size (n + 1) childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) productLower)
      (cutoff : ℕ → ℕ) (_hcutoff : Monotone cutoff)
      (_hVfreq : (cutoff (n + 1) : ℝ) ≤ Real.exp (C * (1 + M)))
      (_hs₀ : SchwartzMap.seminorm ℝ 0 0 FP.profile ≤ S)
      (_hs₁ : SchwartzMap.seminorm ℝ 0 1 FP.profile ≤ S)
      (_hwidth : ∀ i, FP.upper i - FP.lower i ≤ Real.exp (C * (1 + M)))
      (_hEw : ((Nat.log 2 Ew + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)))
      (_hEa : ((Nat.log 2 Ea + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)))
      (_hQinv : ∀ i, (∑ q ∈ Q₀ i, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + M)))
      (_hshorts : Real.exp (c * Real.exp (α * L)) ≤ ℓs)
      (_hshortw : Real.exp (c * Real.exp (α * L)) ≤ ℓw)
      (_hlongw : Real.exp (Real.exp (βw * L)) ≤ (Aw : ℝ))
      (_hlonga : Real.exp (Real.exp (βa * L)) ≤ (Aa : ℝ))
      (_hBs : (Bs : ℝ) ≤ Real.exp (Real.exp (γs * L)))
      (_hBw : (Bw : ℝ) ≤ Real.exp (Real.exp (γw * L)))
      (_hmin : ∀ p ∈ P, Real.exp (c * Real.exp (α * L)) ≤ (p : ℝ))
      (_hratio : Real.log R / V ≤ Real.exp (H * (1 + M)))
      (_hprimefreq : ∀ p ∈ P, cutoff (n + 1) < p),
    let Sbad := cellPreservingMatchings (selectedBulkLabel ρ (n + 1) m bulk hbulk) \
      selectedAnchorMatchingSet ρ (n + 1) m bulk hbulk
    (∑ N ∈ Finset.Icc a b,
      (constituentMatchingFamily role size χ κ pivot (n + 1) P hprime Q₀ childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) (scheduledFrequencyHistory cutoff (n + 1)) Sbad N).re) ≤
      Real.exp (-gap) * Real.exp (-T * M) := by
  filter_upwards [eventual_selected_nonanchor_product_diagonal role n Ar Kr
      s C S H z α βw γs βa γw c hs hC hS hH hz hα hαw hsw hαa hwa hc,
    eventual_constituent_matching_error role (n + 1) s C H T z α (c / 32)
      hs hC hH hT hz hα (by positivity)] with L hdiag herr
  intro size Smax hSmax hsize M hm hmL hSm χ κ pivot hκ childBound pivotBound ranges
    hrange hcount ψ hreal X lo hi hlo hhi hX hXlo hu ρ FP m bulk hbulk hχ small large hsmall hlarge
    hp P hP hprime Q₀ hQP hQmass hχsmall hχword ℓs ℓw hℓs hℓw Bs Bw Aw Ew Aa Ea hAw hAa
    hsmallrange hwordrange hlargerange V R hV hR a b ha hb gap hlowerP hupperP productLower hproductLower hgap hproduct
    cutoff hcutoff hVfreq hs₀ hs₁ hwidth hEw hEa hQinv hshorts hshortw hlongw hlonga hBs hBw
    hmin hratio hprimefreq Sbad
  have hd := hdiag size Smax hSmax hsize M hm hmL hSm χ κ pivot hκ childBound pivotBound ranges
    hrange hcount ψ hreal X lo hi hlo hhi hX hXlo hu m bulk hbulk hχ small large hsmall hlarge
    hp P hP hprime Q₀ hQP hQmass hχsmall hχword ℓs ℓw hℓs hℓw Bs Bw Aw Ew Aa Ea hAw hAa
    hsmallrange hwordrange hlargerange V R hV hR a b ha hb gap hlowerP hupperP productLower hproductLower hgap hproduct
    cutoff hcutoff hVfreq hs₀ hs₁ hwidth hEw hEa hQinv hshorts hshortw hlongw hlonga hBs hBw
    hmin hratio hprimefreq
  have he := herr size Smax hsize M hm hmL hSm cutoff hcutoff hVfreq Sbad Q₀ hQinv
  apply hd.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)

end Ostmann

end OAI

end
