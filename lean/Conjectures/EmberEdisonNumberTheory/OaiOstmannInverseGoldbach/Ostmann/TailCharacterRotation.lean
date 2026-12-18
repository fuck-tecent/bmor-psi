import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RegularMultiplierNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCollision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticPrimitivePoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterUniformEndpoint
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterAmbientPrimeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveCharacterLifts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAmplifiedMoment
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSelectedPrior

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AffineKernelBias.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem quadraticPrimeMean_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℂ) :
    quadraticPrimeMean P e 0 = 0 := by
  unfold quadraticPrimeMean
  have hz : (∑ p ∈ P, e p * (jacobiSym 0 p : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [jacobiSym.zero_left (hP p hp).one_lt, Int.cast_zero, mul_zero]
  rw [hz, zero_div]

theorem exists_affine_kernel_assignment (S : Finset ℤ) (m : ℕ) (h : ℤ)
    (hnon : ∀ x ∈ S, (m : ℤ) * x - h ≠ 0) :
    ∃ (kernel : ℤ → ℤ) (root : ℤ → ℕ), ∀ x ∈ S,
      kernel x ≠ 0 ∧ 0 < root x ∧ Squarefree (kernel x).natAbs ∧
      kernel x * (root x : ℤ) ^ 2 = (m : ℤ) * x - h := by
  have hex (x : ℤ) : ∃ (u : ℤ) (t : ℕ), x ∈ S →
      u ≠ 0 ∧ 0 < t ∧ Squarefree u.natAbs ∧ u * (t : ℤ) ^ 2 = (m : ℤ) * x - h := by
    by_cases hx : x ∈ S
    · obtain ⟨u, t, hu⟩ := exists_signed_squarefree_decomposition ((m : ℤ) * x - h) (hnon x hx)
      exact ⟨u, t, fun _ => hu⟩
    · exact ⟨0, 0, fun hh => (hx hh).elim⟩
  choose kernel root hh using hex
  exact ⟨kernel, root, hh⟩

theorem kernel_root_log_bound (u x : ℤ) (t : ℕ) (Y : ℝ)
    (hu : u ≠ 0) (ht : 0 < t) (heq : u * (t : ℤ) ^ 2 = x)
    (hx : |(x : ℝ)| ≤ Real.exp Y) : Real.log (t : ℝ) ≤ Y := by
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have heqR : (u : ℝ) * (t : ℝ) ^ 2 = x := by exact_mod_cast heq
  have habs : |(u : ℝ)| * (t : ℝ) ^ 2 = |(x : ℝ)| := by
    rw [← heqR, abs_mul, abs_pow]
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)]
  have htA : (t : ℝ) ≤ |(x : ℝ)| := by nlinarith [sq_nonneg ((t : ℝ) - 1)]
  exact (Real.log_le_iff_le_exp (by exact_mod_cast ht)).mpr (htA.trans hx)

theorem kernel_prime_divisor_loss (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (t : ℕ) (ht : 0 < t) (T Y c : ℝ) (hT : 0 < T) (hcard : 0 < P.card)
    (hlogp : ∀ p ∈ P, T ≤ Real.log (p : ℝ)) (hlogt : Real.log (t : ℝ) ≤ Y)
    (hsize : 2 * Y ≤ c * P.card * T) :
    2 * ((P.filter fun p => p ∣ t).card : ℝ) / P.card ≤ c := by
  have hc : (0 : ℝ) < P.card := by exact_mod_cast hcard
  have hh := (prime_divisors_card_log_le P t ht hP T hlogp).trans hlogt
  apply (div_le_iff₀ hc).mpr
  apply (mul_le_mul_iff_left₀ hT).mp
  nlinarith only [hh, hsize]

theorem exists_biased_affine_kernels (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : Finset ℤ) (m : ℕ) (h : ℤ) (e : ℕ → ℂ) (c T Y : ℝ)
    (hc : 0 < c) (hT : 0 < T) (hcard : 0 < P.card) (he : ∀ p ∈ P, ‖e p‖ ≤ 1)
    (hlogp : ∀ p ∈ P, T ≤ Real.log (p : ℝ))
    (hsize : 2 * Y ≤ (c / 2) * P.card * T)
    (hbound : ∀ x ∈ S, |(((m : ℤ) * x - h : ℤ) : ℝ)| ≤ Real.exp Y)
    (hbias : ∀ x ∈ S, c ≤ ‖quadraticPrimeMean P e ((m : ℤ) * x - h)‖) :
    ∃ (kernel : ℤ → ℤ) (root : ℤ → ℕ), ∀ x ∈ S,
      kernel x ≠ 0 ∧ 0 < root x ∧ Squarefree (kernel x).natAbs ∧
      kernel x * (root x : ℤ) ^ 2 = (m : ℤ) * x - h ∧
      c / 2 ≤ ‖quadraticPrimeMean P e (kernel x)‖ := by
  have hnon (x : ℤ) (hx : x ∈ S) : (m : ℤ) * x - h ≠ 0 := by
    intro hz
    have hh := hbias x hx
    rw [hz, quadraticPrimeMean_zero P hP e, norm_zero] at hh
    linarith
  obtain ⟨kernel, root, hkr⟩ := exists_affine_kernel_assignment S m h hnon
  refine ⟨kernel, root, ?_⟩
  intro x hx
  obtain ⟨hu, ht, hsf, hEq⟩ := hkr x hx
  refine ⟨hu, ht, hsf, hEq, ?_⟩
  apply quadratic_kernel_bias_lower P e hP he (kernel x) ((m : ℤ) * x - h) (root x) hEq
    (c / 2) (c / 2)
  · have hh := hbias x hx
    linarith
  · exact kernel_prime_divisor_loss P hP (root x) ht T Y (c / 2) hT hcard hlogp
      (kernel_root_log_bound _ _ _ Y hu ht hEq (hbound x hx)) hsize

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AffineKernelCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem eventual_affine_kernel_count (sieve : PublishedQuadraticLargeSieve)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ (L J : ℝ) (P : Finset ℕ) (r Z M m : ℕ)
      (h : ℤ) (e : ℕ → ℂ) (S : Finset ℤ),
      T ^ (3 / 2 : ℝ) ≤ L → 2 ≤ r → (r : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      0 < J → Real.exp T ≤ Cpop * T * J →
      J * Real.exp (-T / (r - 1 : ℕ)) ≤ P.card →
      Real.exp (3 * T / 5) ≤ P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ Z → 1 ≤ M → M ≤ Z ^ r → ((Z : ℝ) ^ r) ≤ Real.exp (2 * L) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      (∀ p ∈ P, ‖e p‖ ≤ 1) → (∀ p ∈ P, T ≤ Real.log (p : ℝ)) →
      4 * L ≤ (c / 2) * P.card * T →
      (∀ x ∈ S, |(m : ℤ) * x - h| ≤ M) →
      (∀ x ∈ S, c ≤ ‖quadraticPrimeMean P e ((m : ℤ) * x - h)‖) →
      ∃ (kernel : ℤ → ℤ) (root : ℤ → ℕ),
        ((S.image kernel).card : ℝ) ≤ Real.exp (3 * ε * L) ∧
        ∀ x ∈ S, kernel x ≠ 0 ∧ 0 < root x ∧ Squarefree (kernel x).natAbs ∧
          kernel x * (root x : ℤ) ^ 2 = (m : ℤ) * x - h ∧
          c / 2 ≤ ‖quadraticPrimeMean P e (kernel x)‖ := by
  filter_upwards [eventual_kernel_count_from_commonCenter sieve Cpop hCpop ε (c / 2) hε (by positivity),
    eventually_ge_atTop (1 : ℝ)] with T hcount hT
  intro L J P r Z M m h e S hL hr hrU hJ hpop hcenter hsize hZU hZ hM hMS hS
    hP hodd hPZ he hlogp hdiscard hbound hbias
  have hcard : 0 < P.card := by
    have hh := (Real.exp_pos (3 * T / 5)).trans_le hsize
    exact_mod_cast hh
  have hMexp : (M : ℝ) ≤ Real.exp (2 * L) := (by exact_mod_cast hMS : (M : ℝ) ≤ (Z : ℝ) ^ r).trans hS
  have hb (x : ℤ) (hx : x ∈ S) : |(((m : ℤ) * x - h : ℤ) : ℝ)| ≤ Real.exp (2 * L) := by
    have hh : |(((m : ℤ) * x - h : ℤ) : ℝ)| ≤ M := by exact_mod_cast hbound x hx
    exact hh.trans hMexp
  obtain ⟨kernel, root, hkr⟩ := exists_biased_affine_kernels P hP S m h e c T (2 * L)
    hc (by linarith) hcard he hlogp (by linarith) hb hbias
  refine ⟨kernel, root, ?_, hkr⟩
  apply hcount L J P r Z M e (S.image kernel) hL hr hrU hJ hpop hcenter hsize hZU
    hZ hM hMS hS hP hodd hPZ he
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hu, ht, hsf, heq, _⟩ := hkr x hx
    exact signed_kernel_mem_range hu ht hsf heq (hbound x hx)
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact (hkr x hx).2.2.2.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterConstructedEndpointContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem eventual_constructed_character_endpoint_contradiction (n : ℕ)
    (a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε c₀ δ β : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hz : 1 < z)
    (hCmass : 0 < Cmass) (hCtotal : 0 ≤ Ctotal) (hc : 1 ≤ c)
    (hs : 0 < s) (hγ : 0 < γ) (hH : 0 ≤ H) (hα : 0 < α)
    (hgapInitial : 2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
      (Aend + 2 * Bword + 1) + 2) ≤ B) (hB : 0 ≤ B)
    (hB₁ : 0 ≤ B₁) (hB₁eq : B₁ = Aend + 2 * Bword + 3)
    (hBstrong : 2 * B₁ + 5 ≤ B) (hBpos : 1 ≤ B) (ha1 : a ≤ 1)
    (hβg : 0 < βg) (hγw : 0 ≤ γw) (hαw : α < βw) (hsw : γs < βw)
    (hαa : α < βa) (hwa : γw < βa) (hwg : γw ≤ βg)
    (hβw : βw < νw) (hβa : βa < νa) (hε : 0 < ε)
    (hbudgetAll : 4 * Cmass *
      (characterTargetLabelBound c₀ δ (n + 1) + (n + 2) + (n + 2) : ℕ) ≤ z)
    (hgapFinal : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (hentropy : (βg + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + ε) +
      (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1)
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hβ : 0 ≤ β) (hβgap : β < βg)
    (hβmass : β + 1 ≤ Cmass)
    (hcover : characterCellCoveringError c₀ δ (n + 1) ≤ c)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ x, 0 ≤ (ψ x).re) (hreal : ∀ x, (ψ x).im = 0)
    (heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v)
    (hψK : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    ∀ᶠ L : ℝ in atTop,
    let m := ⌊z * L⌋₊
    ∀ (Ulate τ bmax : ℝ) (P U T₀ : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime)
      (Q : Fin (m + 1) → Finset ℕ),
    α * L ≤ Ulate → Ulate ≤ β * L → Ulate ≤ Real.log τ →
    Real.log τ ≤ Ulate + 2 * ((n + 1 : ℕ) : ℝ) / 10000 → 0 < τ →
    Q 0 = T₀ → (∀ i : Fin m, Q i.succ = U) → (∀ i, Q i ⊆ P) →
    a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
    (∑ p : P, (p : ℝ)⁻¹) ≤ Ctotal * L →
    (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
    (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
    Disjoint U T₀ → (m : ℝ) * bmax ≤ τ →
    (∀ p ∈ T₀, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ) →
    (∀ p ∈ U, Real.log (p : ℝ) ≤ bmax) →
    ∀ (l h : ℝ),
    (∀ p ∈ U, l < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ h) →
    h ≤ Ulate → ∀ u : Fin (n + 1) × Bool → ℝ,
    (∀ j, u j ≤ β * L) → (∀ j, u j + 1 ≤ l ∨ h ≤ u j) →
    (∀ j, u (j, false) + 1 ≤ γs * L) → (∀ j, νa * L ≤ u (j, true)) →
    (∀ j, 3 * Real.exp (u (j, false)) + 3 * Real.exp (u (j, true)) ≤ 4 * τ) →
    ∀ (F₀ : ℕ → ℂ) (ac : ∀ j, CharacterAnchorCell P F₀ c₀ δ (u j))
      (bin : Fin (⌊4 * τ⌋₊ + 1)), τ / 2 ≤ (bin.val : ℝ) →
    (bin.val : ℝ) ≤ 4 * τ → 0 < bin.val →
    ∀ w : ∀ j, CharacterTargetWord P F₀ c₀ δ Ulate (n + 1)
      (characterConstructedTargets (n + 1) bin.val
        (1000 * (4 : ℝ) ^ (n + 1) * τ) B z m (fun j => (ac j).index) j),
    (∀ j, 0 < (w j).indices.length) →
    ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
    ∀ (center : ∀ p : ℕ, ZMod p) (E : Finset ℕ) (ρ : ℝ),
    Real.sqrt (Real.exp (1000 * (4 : ℝ) ^ (n + 1) * τ)) *
      Real.exp (-Aend * m) ≤ E.card →
    Real.exp (-Bword * m) ≤ ρ →
    (∀ x ∈ E, s ≤ (ψ ((x : ℝ) / Real.exp (1000 * (4 : ℝ) ^ (n + 1) * τ))).re) →
    (∀ x ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
      (fun _ p => χ p ((x : ZMod p) - center p))
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) bin‖) →
    (∀ x ∈ E, ∀ v i, γ ≤
      ‖∑ p : P, (primeSubsetPrior P (characterPrimeCells w (characterAnchorCells ac) v i) p : ℂ) *
        χ p ((x : ZMod p) - center p)‖) →
    False := by
  let N := characterTargetLabelBound c₀ δ (n + 1)
  let Bnb := N + (n + 2) + (n + 2)
  have hend := eventual_uniform_character_endpoint_contradiction n N Bnb
    a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε
    ha hb hz hCmass hCtotal hc hs hγ hH hα hgapInitial hB hB₁ hB₁eq hBstrong hBpos
    ha1 hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudgetAll hgapFinal hentropy
    ψ hψ hreal heven hψK hsupp
  have htarget := eventual_constructed_character_target_cutoff (n + 1) (by omega)
    B z α β βg c hB hz.le hα hβ hβgap (by linarith)
  filter_upwards [hend, htarget, eventual_character_length_bounds z hz,
    eventually_ge_atTop (5 * ((n + 1 : ℕ) : ℝ) - Real.log (δ * c₀ / 32))]
    with L hend htarget hlength hmasscut
  intro m Ulate τ bmax P U T₀ hP Q hUL hUβ hUτ hτU hτ hzero hsucc hQP hbulk htop
    htotal hPrange hUrange hUT hsize htoplog hbulklog l h hUlog hUlate u hu husep hsmall
    hbig huτ F₀ ac bin hbinlo hbinhi hbinpos w hlen χ hχ center E ρ hE hρ hsE hword hmean
  let r := fun j => (w (some j)).indices.length
  let f := (w none).indices.length
  let R := characterPrimeCells w (characterAnchorCells ac)
  let nc := Fintype.card (Σ v, Fin (characterCellSize r f v))
  have hcounts := character_constructed_counts w
  have hbudgets := character_constructed_mass_budgets w Cmass z hCmass.le hbudgetAll
  have hRmass : ∀ v i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹ := by
    intro v i
    have hh := constructed_character_cells_mass w ac hc₀ hδ β L hUβ hu hmasscut v i
    exact (Real.exp_le_exp.mpr (by nlinarith only [hβmass, hlength.1.le])).trans hh
  have haRanges := constructed_character_anchor_ranges hP w ac L γs νa hsmall hbig
  have hprod := character_selected_product_intervals w (fun j b => (ac (j, b)).index)
    bin.val hc₀ hδ
  let idx := characterCellIndex (fun j => (w (some j)).indices)
    (fun j b => (ac (j, b)).index) (w none).indices
  let lo := fun v : Σ v, Fin (characterCellSize r f v) => primeCellLower (idx v.1 v.2)
  let hi := fun v : Σ v, Fin (characterCellSize r f v) => primeCellUpper (idx v.1 v.2)
  have haτ (j) : ((ac (j, false)).index : ℝ) + (ac (j, true)).index ≤ 4 * τ :=
    by linarith [(ac (j, false)).upper, (ac (j, true)).upper, huτ j]
  have hT := htarget Ulate τ bin.val m (fun j b => (ac (j, b)).index)
    hUL hUβ hUτ hτU hτ hlength.2.2.2.1 hbinlo hbinhi haτ
  have hnc : nc ≤ Bnb := hcounts.2.2.1.trans (by dsimp [Bnb, N]; omega)
  let EZ := E.image (fun x : ℕ => (x : ℤ))
  have hcard : EZ.card = E.card := Finset.card_image_of_injective _ Int.ofNat_injective
  apply hend nc hnc r f (fun j => hlen (some j)) hcounts.1 hcounts.2.1
    hcounts.2.2.2 hbudgets.2 (Fintype.equivFin _)
    (1000 * (4 : ℝ) ^ (n + 1) * τ) τ bmax P U T₀ hP Q R
    (by positivity) hzero hsucc hQP
    (characterPrimeCells_subset w (characterAnchorCells ac) (fun j => (ac j).cell_subset))
    hbulk htop hRmass htotal hPrange hUrange hUT
    (constructed_character_cells_bulk_disjoint w ac U l h hUlog hUlate husep)
    haRanges.1 haRanges.2 hsize htoplog hbulklog lo hi
    (constructed_character_cells_prime_bounds w ac hP)
    (fun j b => ((ac (j, b)).index : ℝ)) bin hbinpos hT
    (fun v => (Real.exp_le_exp.mpr (sub_le_sub_left hcover _)).trans (hprod v).1)
    (fun v => (hprod v).2.trans (Real.exp_le_exp.mpr (add_le_add_right hcover _)))
    χ hχ center EZ ρ (by rwa [hcard]) hρ
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [Int.cast_natCast] using hsE y hy
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [Int.cast_natCast] using hword y hy
  · intro x hx v i
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [Int.cast_natCast] using hmean y hy v i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterTestedShellContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem PublishedProgressionInput.eventual_tested_character_shell_contradiction
    (P0 : PublishedProgressionInput) (c₀ δ : ℝ) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 20000 ≤ n + 1 →
      C₀ ≤ Real.exp (((n + 1 : ℕ) : ℝ) / 10000) →
    ∀
    (a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε β Ccode A : ℝ)
    (_ha : 0 < a) (_hb : 0 < b) (_hz : 1 < z)
    (_hCmass : 0 < Cmass) (_hCtotal : 0 ≤ Ctotal) (_hc : 1 ≤ c)
    (_hs : 0 < s) (_hγ : 0 < γ) (_hH : 0 ≤ H) (_hα : 0 < α)
    (_hgapInitial : 2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
      (Aend + 2 * Bword + 1) + 2) ≤ B) (_hB : 0 ≤ B)
    (_hB₁ : 0 ≤ B₁) (_hB₁eq : B₁ = Aend + 2 * Bword + 3)
    (_hBstrong : 2 * B₁ + 5 ≤ B) (_hBpos : 1 ≤ B) (_ha1 : a ≤ 1)
    (_hβg : 0 < βg) (_hγw : 0 ≤ γw) (_hαw : α < βw) (_hsw : γs < βw)
    (_hαa : α < βa) (_hwa : γw < βa) (_hwg : γw ≤ βg)
    (_hβw : βw < νw) (_hβa : βa < νa) (_hε : 0 < ε)
    (_hbudgetAll : 4 * Cmass *
      (characterTargetLabelBound c₀ δ (n + 1) + (n + 2) + (n + 2) : ℕ) ≤ z)
    (_hgapFinal : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (_hentropy : (βg + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + ε) +
      (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1)
    (_hβ : 0 ≤ β) (_hβgap : β < βg)
    (_hβmass : β + 1 ≤ Cmass)
    (_hcover : characterCellCoveringError c₀ δ (n + 1) ≤ c)
    (_hCcode : 0 ≤ Ccode) (_hArate : A + (β + 1) + 4 * Ccode + 4 ≤ Aend)
    (_hBrate : (β + 1) - 2 * Real.log δ ≤ Bword) (_hγδ : γ ≤ δ / 2)
    (ψ : 𝓢(ℝ, ℂ)) (_hψ : ∀ x, 0 ≤ (ψ x).re) (_hreal : ∀ x, (ψ x).im = 0)
    (_heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v)
    (_hψK : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (_hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0),
    ∀ᶠ L : ℝ in atTop,
    let m := ⌊z * L⌋₊
    ∀ (Ulate τ bmax : ℝ) (P U T₀ : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime)
      (Q : Fin (m + 1) → Finset ℕ) (D : ℕ),
    α * L ≤ Ulate → Ulate ≤ β * L → Ulate ≤ Real.log τ →
    Real.log τ ≤ Ulate + 2 * ((n + 1 : ℕ) : ℝ) / 10000 → 0 < τ → 2 ≤ τ →
    Q 0 = T₀ → (∀ i : Fin m, Q i.succ = U) → (∀ i, Q i ⊆ P) →
    a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
    (∑ p : P, (p : ℝ)⁻¹) ≤ Ctotal * L →
    (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
    (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
    Disjoint U T₀ → (m : ℝ) * bmax ≤ τ →
    (∀ p ∈ T₀, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ) →
    (∀ p ∈ U, Real.log (p : ℝ) ≤ bmax) →
    ∀ (l h : ℝ),
    (∀ p ∈ U, l < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ h) →
    h ≤ Ulate →
    (D + 1 : ℕ) ≤ Real.exp (Ccode * L) → 5 * (n + 1) ≤ D →
    (∀ p ∈ P, primeLogIndex p ≤ D) →
    (∀ u v : ℝ, Ulate ≤ u → v ≤ Ulate + 5 * (n + 1) →
      ((n + 1 : ℕ) : ℝ) / 10000 ≤ v - u →
      ∃ j : ℕ, u ≤ Ulate + j ∧ Ulate + j + 1 ≤ v ∧
        c₀ ≤ ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹) →
    ∀ u : Fin (n + 1) × Bool → ℝ,
    (∀ j, α * L ≤ u j ∧ u j ≤ β * L) → (∀ j, u j + 1 ≤ l ∨ h ≤ u j) →
    (∀ j, u (j, false) + 1 ≤ γs * L) → (∀ j, νa * L ≤ u (j, true)) →
    (∀ j, 3 * Real.exp (u (j, false)) + 3 * Real.exp (u (j, true)) ≤ 4 * τ) →
    (∀ j, c₀ ≤ ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) →
    ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
    ∀ (center : ∀ p : ℕ, ZMod p) (ζ : ℂ), ‖ζ‖ = 1 →
    ∀ E : Finset ℕ,
    Real.sqrt (Real.exp (1000 * (4 : ℝ) ^ (n + 1) * τ)) *
      Real.exp (-A * m) ≤ E.card →
    (∀ x ∈ E, s ≤ (ψ ((x : ℝ) / Real.exp (1000 * (4 : ℝ) ^ (n + 1) * τ))).re) →
    (∀ x ∈ E, ∀ i, δ ≤ ‖∑ p : P, (primeSubsetPrior P (Q i) p : ℂ) *
      χ p ((x : ZMod p) - center p)‖) →
    (∀ x ∈ E, ∀ j : ℕ, j ≤ 5 * (n + 1) →
      c₀ ≤ ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹ →
      (∀ p ∈ loglogShell P (Ulate + j),
        Real.log (p : ℝ) ≤ (1000 * (4 : ℝ) ^ (n + 1) * τ) / 4) →
      δ * (∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹) ≤
        ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹ *
          (ζ * χ p ((x : ZMod p) - center p)).re) →
    (∀ x ∈ E, ∀ j, δ * (∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) ≤
      ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹ * (ζ * χ p ((x : ZMod p) - center p)).re) →
    False := by
  obtain ⟨C₀, hC₀, hconstruct⟩ := P0.constructed_binned_character_priors c₀ δ hc₀ hδ hδ1
  refine ⟨C₀, hC₀, ?_⟩
  intro n hn hC₀n a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε
    β Ccode A ha hb hz hCmass hCtotal hc hs hγ hH hα hgapInitial hB hB₁ hB₁eq hBstrong
    hBpos ha1 hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudgetAll hgapFinal hentropy
    hβ hβgap hβmass hcover hCcode hArate hBrate hγδ ψ hψ hreal heven hψK hsupp
  have hsize : ((characterTargetLabelBound c₀ δ (n + 1) + (n + 2) + (n + 2) : ℕ) : ℝ) ≤ z := by
    have hnonneg := Nat.cast_nonneg (α := ℝ)
      (characterTargetLabelBound c₀ δ (n + 1) + (n + 2) + (n + 2))
    have hmul := mul_nonneg (show 0 ≤ 4 * Cmass - 1 by linarith only [hβmass, hβ]) hnonneg
    nlinarith only [hmul, hbudgetAll]
  have hchoose := hconstruct (n + 1) hn hC₀n B z α β Ccode hB hz.le hα hβ hCcode hsize
  have hfalse := eventual_constructed_character_endpoint_contradiction n
    a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε c₀ δ β
    ha hb hz hCmass hCtotal hc hs hγ hH hα hgapInitial hB hB₁ hB₁eq hBstrong hBpos ha1
    hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudgetAll hgapFinal hentropy
    hc₀ hδ hβ hβgap hβmass hcover ψ hψ hreal heven hψK hsupp
  filter_upwards [hchoose, hfalse, eventual_character_length_bounds z hz] with L hchoose hfalse hlength
  intro m Ulate τ bmax P U T₀ hP Q D hUL hUβ hUτ hτU hτ hτ2 hzero hsucc hQP hbulk htop
    htotal hPrange hUrange hUT hsizeτ htoplog hbulklog l h hUlog hUlate hD hkD hPD hrich
    u hu husep hsmall hbig huτ hmass χ hχ center ζ hζ E hE hsE hwordMean htest hmean
  have hEne : E.Nonempty := by
    apply Finset.card_pos.mp
    have hp : (0 : ℝ) < E.card :=
      (mul_pos (Real.sqrt_pos.2 (Real.exp_pos _)) (Real.exp_pos _)).trans_le hE
    exact_mod_cast hp
  obtain ⟨bin, hbinlo, hbinhi, hbinpos, x₀, hx₀, ac, w, hlen, S, hSE, hSne,
    hScard, hsub, hprob, hmass', hmeans, hword⟩ :=
    hchoose Ulate τ m D hUL hUβ hUτ hτU hτ hτ2 hlength.2.2.2.1 hlength.2.2.2.2
      hlength.2.1 hlength.2.2.1 hD hkD P
      (fun x p => χ p ((x : ZMod p) - center p)) ζ E hEne hP hPD hζ
      (fun _ _ p _ => (χ p).norm_le_one _)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hrich) htest bmax U T₀ Q hzero hsucc hsizeτ
      htoplog hbulklog hwordMean u hu huτ hmass hmean
      (Real.exp (1000 * (4 : ℝ) ^ (n + 1) * τ)) A (Real.exp_pos _) hE
  apply hfalse Ulate τ bmax P U T₀ hP Q hUL hUβ hUτ hτU hτ hzero hsucc hQP hbulk htop
    htotal hPrange hUrange hUT hsizeτ htoplog hbulklog l h hUlog hUlate u
    (fun j => (hu j).2) husep hsmall hbig huτ
    (fun p => ζ * χ p ((x₀ : ZMod p) - center p)) ac bin hbinlo hbinhi hbinpos w hlen
    χ hχ center S (Real.exp (-Bword * m))
  · exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hArate, Nat.cast_nonneg (α := ℝ) m]))
      (Real.sqrt_nonneg _)).trans hScard
  · exact le_rfl
  · exact fun x hx => hsE x (hSE hx)
  · intro x hx
    exact (Real.exp_le_exp.mpr (by nlinarith only [hBrate, Nat.cast_nonneg (α := ℝ) m])).trans
      (hword x hx)
  · intro x hx v i
    exact hγδ.trans (hmeans x hx v i)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterTailShellContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem PublishedProgressionInput.eventual_tail_character_shell_contradiction
    (P0 : PublishedProgressionInput)
    (hsize : PublishedSummandSizeBound) {CM : ℝ} (hM : MertensLowerBound CM)
    {Aset Bset : Set ℕ} (hAset : Aset.Infinite) (hBset : Bset.Infinite)
    (hsum : EventuallyPrimeSumset Aset Bset) (N₀ : ℕ)
    (hN₀ : ∀ p, p.Prime → Disjoint (tailResidues Aset N₀ p) (negTailResidues Bset N₀ p)) (c₀ δ : ℝ) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 20000 ≤ n + 1 →
      C₀ ≤ Real.exp (((n + 1 : ℕ) : ℝ) / 10000) →
    ∀
    (a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε β Ccode A : ℝ)
    (_ha : 0 < a) (_hb : 0 < b) (_hz : 1 < z)
    (_hCmass : 0 < Cmass) (_hCtotal : 0 ≤ Ctotal) (_hc : 1 ≤ c)
    (_hs : 0 < s) (_hγ : 0 < γ) (_hH : 0 ≤ H) (_hα : 0 < α)
    (_hgapInitial : 2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
      (Aend + 2 * Bword + 1) + 2) ≤ B) (_hB : 0 ≤ B)
    (_hB₁ : 0 ≤ B₁) (_hB₁eq : B₁ = Aend + 2 * Bword + 3)
    (_hBstrong : 2 * B₁ + 5 ≤ B) (_hBpos : 1 ≤ B) (_ha1 : a ≤ 1)
    (_hβg : 0 < βg) (_hγw : 0 ≤ γw) (_hαw : α < βw) (_hsw : γs < βw)
    (_hαa : α < βa) (_hwa : γw < βa) (_hwg : γw ≤ βg)
    (_hβw : βw < νw) (_hβa : βa < νa) (_hε : 0 < ε)
    (_hbudgetAll : 4 * Cmass *
      (characterTargetLabelBound c₀ δ (n + 1) + (n + 2) + (n + 2) : ℕ) ≤ z)
    (_hgapFinal : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (_hentropy : (βg + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + ε) +
      (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1)
    (_hβ : 0 ≤ β) (_hβgap : β < βg)
    (_hβmass : β + 1 ≤ Cmass)
    (_hcover : characterCellCoveringError c₀ δ (n + 1) ≤ c)
    (_hCcode : 0 ≤ Ccode) (_hArate : A + (β + 1) + 4 * Ccode + 4 ≤ Aend)
    (_hBrate : (β + 1) - 2 * Real.log δ ≤ Bword) (_hγδ : γ ≤ δ / 2)
    (_hAtail : 3 * β + 1 ≤ A) (_hcb : c₀ ≤ b)
    (ψ : 𝓢(ℝ, ℂ)) (_hψ : ∀ x, 0 ≤ (ψ x).re) (_hreal : ∀ x, (ψ x).im = 0)
    (_heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v)
    (_hψK : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (_hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (_hψlower : ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ (ψ t).re),
    ∀ᶠ L : ℝ in atTop,
    let m := ⌊z * L⌋₊
    ∀ (Ulate τ bmax : ℝ) (P U T₀ : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime)
      (Q : Fin (m + 1) → Finset ℕ) (D : ℕ),
    α * L ≤ Ulate → Ulate ≤ β * L → Ulate ≤ Real.log τ →
    Real.log τ ≤ Ulate + 2 * ((n + 1 : ℕ) : ℝ) / 10000 → 0 < τ → 2 ≤ τ →
    Q 0 = T₀ → (∀ i : Fin m, Q i.succ = U) → (∀ i, Q i ⊆ P) →
    a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
    (∑ p : P, (p : ℝ)⁻¹) ≤ Ctotal * L →
    (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
    (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
    Disjoint U T₀ → (m : ℝ) * bmax ≤ τ →
    (∀ p ∈ T₀, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ) →
    (∀ p ∈ U, Real.log (p : ℝ) ≤ bmax) →
    ∀ (l h : ℝ),
    (∀ p ∈ U, l < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ h) →
    h ≤ Ulate →
    (D + 1 : ℕ) ≤ Real.exp (Ccode * L) → 5 * (n + 1) ≤ D →
    (∀ p ∈ P, primeLogIndex p ≤ D) →
    (∀ u v : ℝ, Ulate ≤ u → v ≤ Ulate + 5 * (n + 1) →
      ((n + 1 : ℕ) : ℝ) / 10000 ≤ v - u →
      ∃ j : ℕ, u ≤ Ulate + j ∧ Ulate + j + 1 ≤ v ∧
        c₀ ≤ ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹) →
    ∀ u : Fin (n + 1) × Bool → ℝ,
    (∀ j, α * L ≤ u j ∧ u j ≤ β * L) → (∀ j, u j + 1 ≤ l ∨ h ≤ u j) →
    (∀ j, u (j, false) + 1 ≤ γs * L) → (∀ j, νa * L ≤ u (j, true)) →
    (∀ j, 3 * Real.exp (u (j, false)) + 3 * Real.exp (u (j, true)) ≤ 4 * τ) →
    (∀ j, c₀ ≤ ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) →
    ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
    ∀ (center : ∀ p : ℕ, ZMod p) (ζ : ℂ), ‖ζ‖ = 1 →
    ∀ X : ℕ, (X : ℝ) = Real.exp (1000 * (4 : ℝ) ^ (n + 1) * τ) →
    (∀ p ∈ P, 2 * δ ≤ residueTestMean (tailSupport Aset N₀ p)
      (realTranslatedCharacterTest χ center ζ p)) → False := by
  obtain ⟨C₀, hC₀, htested⟩ := P0.eventual_tested_character_shell_contradiction c₀ δ hc₀ hδ hδ1
  refine ⟨C₀, hC₀, ?_⟩
  intro n hn hC₀n a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε
    β Ccode A ha hb hz hCmass hCtotal hc hs hγ hH hα hgapInitial hB hB₁ hB₁eq hBstrong
    hBpos ha1 hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudgetAll hgapFinal hentropy
    hβ hβgap hβmass hcover hCcode hArate hBrate hγδ hAtail hcb ψ hψ hreal heven hψK hsupp hψlower
  let Ck : ℝ := 1000 * (4 : ℝ) ^ (n + 1)
  let Dlog : ℝ := Real.log Ck + 2 * ((n + 1 : ℕ) : ℝ) / 10000
  have hCk : 0 < Ck := by dsimp [Ck]; positivity
  obtain ⟨atail, hatail, L₀, t₀, htail⟩ := eventual_typical_character_shells hsize hM hAset hBset
    hsum N₀ hN₀ (n + 1) α β Dlog (2 * δ) c₀ hα (by positivity) hc₀
  have hcontra := htested n hn hC₀n a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K
    βg βw γs βa γw νw νa ε β Ccode A ha hb hz hCmass hCtotal hc hs hγ hH hα hgapInitial hB
    hB₁ hB₁eq hBstrong hBpos ha1 hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudgetAll
    hgapFinal hentropy hβ hβgap hβmass hcover hCcode hArate hBrate hγδ ψ hψ hreal heven hψK hsupp
  have htlarge : ∀ᶠ L : ℝ in atTop, t₀ ≤ Ck * Real.exp (α * L) :=
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα)).const_mul_atTop hCk).eventually
      (eventually_ge_atTop t₀)
  have hbulklarge : ∀ᶠ L : ℝ in atTop, c₀ ≤ a * L :=
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop c₀)
  filter_upwards [hcontra, eventual_character_tail_count_rate atail β Dlog hatail hβ,
    eventual_character_length_bounds z hz, htlarge, hbulklarge, eventually_ge_atTop L₀]
    with L hcontra hrate hlength htlarge hbulklarge hL₀
  intro m Ulate τ bmax P U T₀ hP Q D hUL hUβ hUτ hτU hτ hτ2 hzero hsucc hQP hbulk htop
    htotal hPrange hUrange hUT hsizeτ htoplog hbulklog l h hUlog hUlate hD hkD hPD hrich
    u hu husep hsmall hbig huτ hmass χ hχ center ζ hζ X hX href
  let T : ℝ := Ck * τ
  have hT : 0 < T := mul_pos hCk hτ
  have hτlo : Real.exp (α * L) ≤ τ :=
    (Real.exp_le_exp.mpr (hUL.trans hUτ)).trans_eq (Real.exp_log hτ)
  have ht₀ : t₀ ≤ T := htlarge.trans (mul_le_mul_of_nonneg_left hτlo hCk.le)
  have hlogT : Real.log T ≤ β * L + Dlog := by
    rw [show T = Ck * τ from rfl, Real.log_mul hCk.ne' hτ.ne']
    dsimp only [Dlog]
    linarith only [hUβ, hτU]
  have hscale : 4 * τ ≤ T / 4 := by
    have hp : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_right hp hτ.le
    dsimp [T, Ck]
    nlinarith only [hh, hτ]
  have hUP : U ⊆ P := by
    have hmpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 1) hlength.2.1
    simpa only [hsucc] using hQP (Fin.succ ⟨0, hmpos⟩)
  have hTP : T₀ ⊆ P := by simpa only [hzero] using hQP 0
  have hmin (p : ℕ) (hp : p ∈ P) : Real.exp (α * L) ≤ Real.log (p : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (hP p hp).pos)).mpr (hPrange p hp).1
  have hUcut : ∀ p ∈ U, Real.log (p : ℝ) ≤ T / 4 := by
    intro p hp
    have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP p (hUP hp)).one_le)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hlength.2.1
    have hh := mul_le_mul_of_nonneg_right hm1 hlog0
    have hh' := mul_le_mul_of_nonneg_left (hbulklog p hp) (Nat.cast_nonneg (α := ℝ) m)
    have hτp : Real.log (p : ℝ) ≤ τ := by nlinarith only [hh, hh', hsizeτ]
    exact hτp.trans (by linarith only [hscale, hτ])
  have hTcut : ∀ p ∈ T₀, Real.log (p : ℝ) ≤ T / 4 := by
    intro p hp
    exact (htoplog p hp).2.trans (by linarith only [hscale, hτ])
  have hucut : ∀ j p, p ∈ loglogShell P (u j) → Real.log (p : ℝ) ≤ T / 4 := by
    rintro ⟨j, b⟩ p hp
    have hh := (character_top_shell_log_bounds P hP (u (j, b)) p hp).2
    have ha' := huτ j
    cases b <;> apply hh.trans <;>
      linarith only [ha', hscale, Real.exp_pos (u (j, false)), Real.exp_pos (u (j, true))]
  obtain ⟨E, hEtail, hEcard, hgood⟩ := htail L T hL₀ ht₀ hlogT X hX P U T₀ Ulate u χ center ζ
    hζ hP hmin hUP hTP (hbulklarge.trans hbulk) (hcb.trans htop) hmass hUcut hTcut hucut href
  have hcount := hrate m T E hlength.2.2.1 hT hlogT hEcard
  have hEA : Real.sqrt (Real.exp T) * Real.exp (-A * m) ≤ E.card := by
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hAtail, Nat.cast_nonneg (α := ℝ) m]))
      (Real.sqrt_nonneg _)).trans hcount
  have hsE : ∀ x ∈ E, s ≤ (ψ ((x : ℝ) / Real.exp T)).re := by
    intro x hx
    have hxX := ((mem_summandTail Aset _ _ x).mp (hEtail hx)).2.2
    have hxR : (x : ℝ) ≤ Real.exp T := by rw [← hX]; exact_mod_cast hxX
    exact hψlower _ ⟨div_nonneg (Nat.cast_nonneg x) (Real.exp_nonneg T),
      (div_le_one (Real.exp_pos T)).mpr hxR⟩
  have hgood' := hgood
  simp only [show 2 * δ / 2 = δ by ring] at hgood'
  apply hcontra Ulate τ bmax P U T₀ hP Q D hUL hUβ hUτ hτU hτ hτ2 hzero hsucc hQP hbulk htop
    htotal hPrange hUrange hUT hsizeτ htoplog hbulklog l h hUlog hUlate hD hkD hPD hrich u hu
    husep hsmall hbig huτ hmass χ hχ center ζ hζ E hEA hsE
  · intro x hx i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [hzero] using (hgood' x hx).2.1
    · simpa only [hsucc] using (hgood' x hx).1
  · exact fun x hx => (hgood' x hx).2.2.2
  · exact fun x hx => (hgood' x hx).2.2.1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TailCharacterRotation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def translatedTailCharacterMean (A : Set ℕ) (N : ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (center : ∀ p : ℕ, ZMod p) (p : ℕ) : ℂ :=
  (∑ r ∈ tailSupport A N p, χ p ((r : ZMod p) - center p)) /
    ((tailSupport A N p).card : ℂ)

theorem realTranslatedCharacterTest_mean (A : Set ℕ) (N : ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (center : ∀ p : ℕ, ZMod p) (ζ : ℂ) (p : ℕ) :
    residueTestMean (tailSupport A N p) (realTranslatedCharacterTest χ center ζ p) =
      (ζ * translatedTailCharacterMean A N χ center p).re := by
  unfold residueTestMean realTranslatedCharacterTest translatedTailCharacterMean
  rw [← mul_div_assoc]
  simp_rw [Finset.mul_sum]
  rw [show ((tailSupport A N p).card : ℂ) = (((tailSupport A N p).card : ℝ) : ℂ) by simp,
    Complex.div_ofReal_re]
  simp only [Complex.re_sum]

theorem common_positive_tail_character_rotation (A : Set ℕ) (N : ℕ) (P : Finset ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (center : ∀ p : ℕ, ZMod p) (δ : ℝ)
    (hm : ∀ p ∈ P, δ ≤ ‖translatedTailCharacterMean A N χ center p‖) :
    ∃ ζ : ℂ, ∃ E : Finset ℕ, ‖ζ‖ = 1 ∧ E ⊆ P ∧
      (∑ p ∈ P, (p : ℝ)⁻¹) / 4 ≤ ∑ p ∈ E, (p : ℝ)⁻¹ ∧
      ∀ p ∈ E, δ / 2 ≤ residueTestMean (tailSupport A N p)
        (realTranslatedCharacterTest χ center ζ p) := by
  obtain ⟨ζ, E, hζ, hEP, hmass, hmean⟩ := common_positive_character_rotation P
    (translatedTailCharacterMean A N χ center) δ hm
  exact ⟨ζ, E, hζ, hEP, hmass, fun p hp => by
    rw [realTranslatedCharacterTest_mean]
    exact hmean p hp⟩

end Ostmann

end OAI

end
