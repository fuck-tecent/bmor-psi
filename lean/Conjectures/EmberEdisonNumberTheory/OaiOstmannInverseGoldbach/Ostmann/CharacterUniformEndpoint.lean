import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterAmbientPrimeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterNearZeroUnique
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RegularMultiplierNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeFamilyCard
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLeftGrowth

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterDiagonalDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem character_nonanchor_gap_small (n : ℕ) (B B₁ z m C : ℝ)
    (hm : 0 ≤ m) (hz : 1 ≤ z) (hC : 2 * C ≤ m)
    (hB : 2 * B₁ + 5 ≤ B) :
    Real.exp (-(characterPivotGap B z m n - 2 * C)) ≤
      Real.exp (-(2 * B₁ + 4) * (2 ^ n : ℕ) * m) := by
  apply Real.exp_le_exp.mpr
  have hgap := character_diagonal_gap_reserve n B z m C hm hC
  have hlog := Real.log_nonneg hz
  have hscale : 0 ≤ (2 ^ n : ℕ) * m := mul_nonneg (Nat.cast_nonneg _) hm
  have hcoef : 2 * B₁ + 4 ≤ B + 20 * Real.log z - 1 := by linarith
  have hh := mul_le_mul_of_nonneg_right hcoef hscale
  nlinarith only [hgap, hh]

theorem eventual_character_diagonal_decay (k n Bnb N : ℕ) (hn : n < k)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ x, conj (ψ x) = ψ x)
    (K B B₁ z c a b Cmass α βg βw γs βa γw νw νa ε : ℝ)
    (hB : 1 ≤ B) (hBstrong : 2 * B₁ + 5 ≤ B) (hz : 1 ≤ z) (hc : 1 ≤ c)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hCmass : 0 < Cmass)
    (hα : 0 < α) (hβg : 0 < βg) (hγw : 0 ≤ γw)
    (hαw : α < βw) (hsw : γs < βw) (hαa : α < βa)
    (hwa : γw < βa) (hwg : γw ≤ βg) (hβw : βw < νw) (hβa : βa < νa)
    (hε : 0 < ε) (hbudget : 4 * Cmass * Bnb ≤ z)
    (hgap : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∃ M₀ : ℝ, ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, M₀ ≤ (m : ℝ) → L ≤ m →
      (m : ℝ) ≤ z * L → z * L ≤ 2 * m →
      ∀ (r : Fin k → ℕ) (f : ℕ) (hr : ∀ j, 0 < r j),
      1 + ((∑ j, r j) + 2 * k) ≤ Bnb → (∀ j, r j ≤ N) → f ≤ N →
      ∀ (P U : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
        (Q : Fin (m + 1) → Finset ℕ)
        (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ),
      (∀ i : Fin m, Q i.succ = U) → Disjoint U (Q 0) →
      (∀ v i, Disjoint U (R v i)) →
      (∀ i, Q i ⊆ P) → (∀ v i, R v i ⊆ P) →
      b ≤ ∑ p ∈ Q 0, (p : ℝ)⁻¹ → a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ →
      (∀ v i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹) →
      (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
      (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
      (∀ j p, p ∈ R (.inr (.inl (j, false))) ⟨0, by change 0 < 1; omega⟩ →
        (p : ℝ) ≤ Real.exp (Real.exp (γs * L))) →
      (∀ j p, p ∈ R (.inr (.inl (j, true))) ⟨0, by change 0 < 1; omega⟩ →
        Real.exp (Real.exp (νa * L)) ≤ p) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (J : ℕ), 0 < J → ∀ (anchor : Fin k → Bool → ℝ) (F logX : ℝ), 0 < logX →
      let Δ := characterBaseGap B z m
      let T := characterPivotTarget k J (fun j => anchor j false + anchor j true)
        (fun j => characterPivotGap B z m j.val)
      T ⟨n, hn⟩ + c ≤ Real.exp (βg * L) →
      ∀ lower upper : CharacterCell k → ℕ,
      (∀ v, Real.exp (characterLogCenter J T anchor F (true, some v) - c) ≤ lower v) →
      (∀ v, (upper v : ℝ) ≤ Real.exp (characterLogCenter J T anchor F (true, some v) + c)) →
      ∀ center : ∀ p : ℕ, ZMod p,
      let lo := initialWordAtomLower J lower
      let hi := initialWordAtomUpper J upper
      let χ₀ := signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
      let V := naturalTransferCutoff Δ m
      let cap := characterPivotCap T (characterRangeError k c)
      scheduledConstituentDiagonal (characterRole k) (characterSize m r f) χ₀
        (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr) P hP
        (characterFullPrimeCells m r f Q R) lo hi V cap
        (scheduleFourierLeaf (characterRole k) ψ (Real.exp logX)
          (Real.exp (Δ - (Fintype.card (CharacterRole k) : ℝ) * c))
          (Real.exp (Δ + (Fintype.card (CharacterRole k) : ℝ) * c))) center
        (characterPivotAtom ⟨n, hn⟩) n ≤
        Real.exp (-(2 * B₁ + 3) * (2 ^ n : ℕ) * m) := by
  obtain ⟨M₀, hA⟩ := eventual_character_anchor_decay k n Bnb hn ψ K B B₁ z c a b
    Cmass α γw ε hB hz hc ha ha1 hb hCmass hα hγw hε hbudget hgap hψ
  have hdec := fun (d : ℕ) (hd : d + 1 < k) =>
    eventual_character_nonanchor_decay k d N hd ψ hreal B z c Cmass α βg βw γs βa γw νw νa
      hB hz hc hCmass hα hβg hαw hsw hαa hwa hwg hβw hβa
  have hdecAll := eventually_all.mpr (fun d : Fin k =>
    eventually_all.mpr (fun hd : d.val + 1 < k => hdec d hd))
  refine ⟨max M₀ (max 1 (max ((Fintype.card (CharacterRole k) : ℝ) * c)
    (2 * characterRangeError k c))), ?_⟩
  filter_upwards [hA, hdecAll, eventual_full_character_mass_floor a b Cmass ha hb hCmass,
    eventual_natural_cutoff_below_primes k (B + 20 * Real.log z) z α 1
      (by linarith [Real.log_nonneg hz]) (by linarith) hα (by norm_num)]
    with L hA hD hmass hlarge
  intro m hM hLm hmL hLm₂ r f hr hnb hrN hf P U hP Q R hQU htop hdis hQP hRP
    htopmass hbulk hRmass hPrange hUrange hsmall hbig χ hχ J hJ anchor F logX hlogX
    Δ T hT lower upper hlo hhi center lo hi χ₀ V cap
  let leaf := scheduleFourierLeaf (characterRole k) ψ (Real.exp logX)
    (Real.exp (Δ - (Fintype.card (CharacterRole k) : ℝ) * c))
    (Real.exp (Δ + (Fintype.card (CharacterRole k) : ℝ) * c))
  have hM₀ : M₀ ≤ (m : ℝ) := (le_max_left _ _).trans hM
  have hm : (1 : ℝ) ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hCm : (Fintype.card (CharacterRole k) : ℝ) * c ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hC : 2 * characterRangeError k c ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hA' := hA m hM₀ hLm hmL hLm₂ r f hr hnb P U hP Q R hQU hQP hRP
    htopmass hbulk hRmass (fun p hp => (hPrange p hp).1)
    (fun p hp => (hUrange p hp).2) J hJ anchor F logX hlogX lower upper hlo hhi χ
  have hlarge' : ∀ p ∈ P, V n < p := by
    intro p hp
    exact hlarge m hm hmL p (by simpa only [one_mul] using (hPrange p hp).1) n hn.le
  cases n with
  | zero =>
    have he := character_literal_diagonal_zero m r f Q U R hQU htop hdis χ₀
      (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr) P hP J hJ
      lower upper V cap leaf center (characterPivotAtom ⟨0, hn⟩) hlarge'
    dsimp only at he hA' ⊢
    rw [he]
    apply hA'.trans
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [hm]
  | succ d =>
    have hmass' := hmass k m r f Q R htopmass
      (fun i => by rw [hQU]; exact hbulk) hRmass
    have hD' := hD ⟨d, by omega⟩ hn m hm hLm hmL hCm r f hr hrN hf P hP
      (characterFullPrimeCells m r f Q R)
      (characterFullPrimeCells_subset m r f P Q R hQP hRP) hmass' hPrange
      hsmall (fun i p hp => by
        rw [characterFullPrimeCells_bulk, hQU] at hp
        exact hUrange p hp) hbig χ hχ J hJ anchor F logX hlogX hT lower upper hlo hhi
    have he := character_literal_diagonal_split m r f (d + 1) Q U R hQU htop hdis χ₀
      (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr) P hP J hJ
      lower upper V cap leaf center (characterPivotAtom ⟨d + 1, hn⟩) hlarge'
    dsimp only at he hA' hD' ⊢
    rw [he]
    exact character_diagonal_sum_small _ _ B₁ m (d + 1) hm hA'
      (hD'.trans (character_nonanchor_gap_small (d + 1) B B₁ z m
        (characterRangeError k c) (by linarith) hz hC hBstrong))
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterFinalContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem eventual_character_final_contradiction (n N : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ x, conj (ψ x) = ψ x)
    (K B B₁ z c Cmass α βg βw γs νw ε : ℝ)
    (hB : 1 ≤ B) (hB₁ : 0 ≤ B₁) (hz : 1 ≤ z) (hc : 1 ≤ c)
    (hCmass : 0 < Cmass) (hα : 0 < α) (hβg : 0 < βg)
    (hαw : α < βw) (hsw : γs < βw) (hβw : βw < νw) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (hentropy : (βg + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + ε) +
      (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1) :
    ∃ M₀ : ℝ, ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, M₀ ≤ (m : ℝ) →
      L ≤ m → (m : ℝ) ≤ z * L →
      ∀ (r : Fin (n + 1) → ℕ) (f : ℕ) (hr : ∀ j, 0 < r j),
      (∀ j, r j ≤ N) → f ≤ N →
      ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
        (Q : (Σ v, Fin (characterSize m r f v)) → Finset ℕ),
      (∀ i, Q i ⊆ P) →
      (∀ i, Real.exp (-Cmass * L) ≤ ∑ p ∈ Q i, (p : ℝ)⁻¹) →
      (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
      (∀ j p, p ∈ Q (characterAnchor m r f j false) →
        (p : ℝ) ≤ Real.exp (Real.exp (γs * L))) →
      (∀ i p, p ∈ Q (characterBulk m r f i) → Real.exp (Real.exp (νw * L)) ≤ p) →
      (∀ i : Fin m, 1 ≤ ∑ p ∈ Q (characterBulk m r f i), (p : ℝ)⁻¹) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (J : ℕ) (lower upper : CharacterCell (n + 1) → ℕ) (logX : ℝ), 0 < logX →
      let Δ := characterBaseGap B z m
      let lo := initialWordAtomLower J lower
      let hi := initialWordAtomUpper J upper
      let χ₀ := signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
      let V := naturalTransferCutoff Δ m
      ∀ (cap : ℕ → ℕ) (center : ∀ p : ℕ, ZMod p),
      Real.exp (-B₁ * (2 ^ (n + 1) : ℝ) * m) ≤
        ‖scheduledConstituentAmplitude (characterRole (n + 1)) (characterSize m r f) χ₀
          (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr) P hP Q lo hi V cap
          (scheduleFourierLeaf (characterRole (n + 1)) ψ (Real.exp logX)
            (Real.exp (Δ - (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))
            (Real.exp (Δ + (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))) center (n + 1)‖ →
      False := by
  let d := B + 20 * Real.log z
  let C₀ := (Fintype.card (CharacterRole (n + 1)) : ℝ) * c
  let D := (2 : ℝ) ^ (n + 1) * d + 2 * (4 : ℝ) ^ (n + 1)
  let C := max D (d + 1)
  let C₁ := βg + Real.log ((Real.log 2)⁻¹ + 1)
  let H := Cmass + βg + α + Real.log ((Real.log 2)⁻¹ + 1) + 2
  let S := max 1 (max (SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)))
    (SchwartzMap.seminorm ℝ 0 1 (𝓕 ψ : 𝓢(ℝ, ℂ))))
  have hz0 : 0 < z := by linarith
  have hd1 : 1 ≤ d := by dsimp [d]; linarith [Real.log_nonneg hz]
  have hd : 0 ≤ d := by linarith
  have hC : 0 ≤ C := (by dsimp [D]; positivity : (0 : ℝ) ≤ D).trans (le_max_left _ _)
  have hlc : 0 ≤ Real.log ((Real.log 2)⁻¹ + 1) := by
    have hh : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
    exact Real.log_nonneg (by linarith)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; linarith
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hHm : Cmass ≤ H := by dsimp [H]; linarith
  have hHdy : βg + Real.log ((Real.log 2)⁻¹ + 1) ≤ H := by dsimp [H]; linarith
  have hHratio : βg - α ≤ H := by dsimp [H]; linarith
  obtain ⟨M₁, hcontra⟩ := selected_natural_final_contradiction (characterRole (n + 1)) n 1
    (3 ^ (n + 1) * Fintype.card (CharacterRole (n + 1))) ((N : ℝ) + 2) C S H z
    α βw γs 1 (by positivity) hC (le_max_left _ _) hH hz0.le hα hαw hsw (by norm_num)
    ψ hreal C₀ K d ε hd hε B₁ (C₁ + max (Real.log 3) 0 + ε) hB₁
    (by exact hentropy) hψ
  refine ⟨max M₁ (max 1 C₀), ?_⟩
  filter_upwards [hcontra,
    eventual_character_band_lower βw νw (hα.trans (hαw.trans hβw)) hβw,
    eventual_natural_cutoff_below_primes (n + 1) d z α 1 hd hz0.le hα (by norm_num),
    eventual_character_energy_prime_range (n + 1) ((2 ^ (n + 2) - 1) * (n + 3))
      d z α βg hd hz0.le hα hβg.le,
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hβg)).eventually
      (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with L hcontra hAw hlarge hdyadic hRthree hL
  intro m hM hLM hmL r f hr hrN hf P hP Q hQP hmass hPrange hsmall hword hbulk
    χ hχ J lower upper logX hlogX Δ lo hi χ₀ V cap center hamp
  have hm : (1 : ℝ) ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM₁ : M₁ ≤ (m : ℝ) := (le_max_left _ _).trans hM
  have hCm : C₀ ≤ (m : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have hms : 0 < m := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  let i : Fin m := ⟨0, hms⟩
  have hpos (i) : 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹ := (Real.exp_pos _).trans_le (hmass i)
  have hPne : P.Nonempty := by
    have hne : Q (characterTop m r f) ≠ ∅ := by
      intro he
      have hh := hpos (characterTop m r f)
      simp only [he, Finset.sum_empty, lt_self_iff_false] at hh
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact ⟨q, hQP _ hq⟩
  let A := ⌈Real.exp (Real.exp (βw * L))⌉₊
  let E := ⌊Real.exp (Real.exp (βg * L))⌋₊
  let Bq := ⌊Real.exp (Real.exp (γs * L))⌋₊
  let ℓ := Real.exp (Real.exp (α * L))
  let Rmax := Real.exp (Real.exp (βg * L))
  have hE : (E : ℝ) ≤ Rmax := Nat.floor_le (Real.exp_nonneg _)
  have hWB := character_initial_window_bounds d C₀ m hd1 hm (by dsimp [C₀]; positivity) hCm
  change 1 ≤ Real.exp (Δ - C₀) ∧ Real.exp (Δ - C₀) ≤ Real.exp (Δ + C₀) ∧
    Real.exp (Δ + C₀) - Real.exp (Δ - C₀) ≤ Real.exp ((d + 1) * m) at hWB
  have hXlo : 1 < Real.exp logX * Real.exp (Δ - C₀) := by
    have he := Real.one_lt_exp_iff.mpr hlogX
    have hlo := hWB.1
    nlinarith only [he, hlo]
  have huniq : ∀ j < n + 1, ∀ u v, characterRole (n + 1) u = .pivot j →
      characterRole (n + 1) v = .pivot j → u = v := by
    intro j hj u v hu hv
    exact (characterPivotAtom_unique ⟨j, hj⟩ u hu).trans (characterPivotAtom_unique ⟨j, hj⟩ v hv).symm
  have hcounts := character_interval_complexity (n + 1) (n + 1) le_rfl lo hi
  have hfreq : (V (n + 1) : ℝ) ≤ Real.exp (C * (m : ℝ)) := by
    apply (naturalTransferCutoff_linear_bound (n + 1) (n + 1) d m le_rfl hd hm).trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hwidth : ∀ j, (WordFourierParameters.uniform (n + 1) (𝓕 ψ : 𝓢(ℝ, ℂ))
      (Real.exp logX) (Real.exp (Δ - C₀)) (Real.exp (Δ + C₀)) hWB.1 hWB.2.1).upper j -
      (WordFourierParameters.uniform (n + 1) (𝓕 ψ : 𝓢(ℝ, ℂ))
      (Real.exp logX) (Real.exp (Δ - C₀)) (Real.exp (Δ + C₀)) hWB.1 hWB.2.1).lower j ≤
        Real.exp (C * (1 + (m : ℝ))) := by
    intro j
    apply hWB.2.2.trans
    apply Real.exp_le_exp.mpr
    have hdC := le_max_right D (d + 1)
    nlinarith only [hdC, hC, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨h, JJ, hmod, hrange, hJJ⟩ := hdyadic (m : ℝ) hm hmL (Q (characterBulk m r f i))
    (fun q hq => hPrange q (hQP _ hq))
  exact hcontra (characterSize m r f) (m + N + 1) (by omega)
    (characterSize_le (n + 1) m N r f hrN hf) m hM₁ (Nat.cast_nonneg _) hmL
    (characterSize_linear_bound m N) χ₀ (fun i => primeGaussMultiplier (χ₀ i))
    (fun i p => (primeGaussMultiplier_norm _ _).le) (characterPivot m r f hr) V cap
    (atomIntervalRanges (characterRole (n + 1)) lo hi) hcounts.1 hcounts.2
    (Real.exp logX) (Real.exp (Δ - C₀)) (Real.exp (Δ + C₀)) hWB.1 hWB.2.1
    (Real.exp_pos _) hXlo huniq m (characterBulk m r f) (characterBulk_role m r f)
    (fun j => characterAnchor m r f j false) (fun j => rfl)
    (fun j hj => characterPivot_role m r f hr j hj) P hPne hP Q hQP hpos
    A E Bq hAw.1 ℓ (Real.exp (α * L)) Rmax (Real.exp_pos _) (Real.exp_pos _)
    (by
      have hh : 2 ≤ Real.exp (βg * L) := by simpa only [Function.comp_apply, id_eq] using hRthree
      have he := Real.add_one_le_exp (Real.exp (βg * L))
      linarith)
    (fun j q hq => hχ q (hQP _ hq))
    (fun j q hq => ⟨(hPrange q (hQP _ hq)).1, Nat.le_floor (hsmall j q hq)⟩)
    (fun j q hq => ⟨hAw.2.2 q (hword j q hq), Nat.le_floor (hPrange q (hQP _ hq)).2⟩)
    (fun q hq => (Real.le_log_iff_exp_le (by exact_mod_cast (hP q hq).pos)).mpr (hPrange q hq).1)
    (fun q hq => (hPrange q hq).2) hfreq
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hwidth
    (character_prime_band_dyadic_budget E βg L m H hβg.le hL hLM hHdy hH hE)
    (fun i => (harmonic_mass_inv_energy_budget (Q i) Cmass L m hCmass.le hLM (hmass i)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hHm (by linarith))))
    (by simp only [one_mul]; exact le_rfl) hAw.2.1 (Nat.floor_le (Real.exp_nonneg _))
    (fun q hq => by simpa only [one_mul] using (hPrange q hq).1)
    (character_prime_band_log_ratio α βg L m H (by linarith) hLM hβg.le hHratio hH)
    (fun q hq => hlarge _ hm hmL q (by simpa only [one_mul] using (hPrange q hq).1) _ le_rfl)
    (characterBulk m r f i) rfl le_rfl h JJ (hmod (n + 1) le_rfl) hrange
    1 C₁ (by norm_num) hL (hbulk i) hJJ center rfl hLM hC₁
    (by simp only [div_one]; exact le_rfl) hamp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterIterationContradiction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem eventual_character_iteration_contradiction (n N Bnb : ℕ)
    (r : Fin (n + 1) → ℕ) (f : ℕ) (hr : ∀ j, 0 < r j)
    (hrN : ∀ j, r j ≤ N) (hf : f ≤ N)
    (hnb : 1 + ((∑ j, r j) + 2 * (n + 1)) ≤ Bnb)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ x, conj (ψ x) = ψ x)
    (K B B₁ z c a b Cmass α βg βw γs βa γw νw νa ε : ℝ)
    (hB : 1 ≤ B) (hBstrong : 2 * B₁ + 5 ≤ B) (hB₁ : 0 ≤ B₁)
    (hz : 1 < z) (hc : 1 ≤ c) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hCmass : 0 < Cmass) (hα : 0 < α) (hβg : 0 < βg) (hγw : 0 ≤ γw)
    (hαw : α < βw) (hsw : γs < βw) (hαa : α < βa)
    (hwa : γw < βa) (hwg : γw ≤ βg) (hβw : βw < νw) (hβa : βa < νa)
    (hε : 0 < ε) (hbudget : 4 * Cmass * Bnb ≤ z)
    (hpivot : Cmass * (∑ j, (r j : ℝ)) ≤ z / 4)
    (hgap : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (hentropy : (βg + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + ε) +
      (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1) :
    ∀ᶠ L : ℝ in atTop,
      let m := ⌊z * L⌋₊
      ∀ (P U : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
        (Q : Fin (m + 1) → Finset ℕ)
        (R : (v : CharacterCell (n + 1)) → Fin (characterCellSize r f v) → Finset ℕ),
      (∀ i : Fin m, Q i.succ = U) → Disjoint U (Q 0) →
      (∀ v i, Disjoint U (R v i)) →
      (∀ i, Q i ⊆ P) → (∀ v i, R v i ⊆ P) →
      b ≤ ∑ p ∈ Q 0, (p : ℝ)⁻¹ → a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ →
      (∀ v i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹) →
      (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
      (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
      (∀ j p, p ∈ R (.inr (.inl (j, false))) ⟨0, by change 0 < 1; omega⟩ →
        (p : ℝ) ≤ Real.exp (Real.exp (γs * L))) →
      (∀ j p, p ∈ R (.inr (.inl (j, true))) ⟨0, by change 0 < 1; omega⟩ →
        Real.exp (Real.exp (νa * L)) ≤ p) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (J : ℕ), 0 < J → ∀ (anchor : Fin (n + 1) → Bool → ℝ) (F logX : ℝ), 0 < logX →
      let Δ := characterBaseGap B z m
      let T := characterPivotTarget (n + 1) J (fun j => anchor j false + anchor j true)
        (fun j => characterPivotGap B z m j.val)
      (∀ j, T j + c ≤ Real.exp (βg * L)) →
      ∀ cellLo cellHi : (Σ v, Fin (characterSize m r f v)) → ℕ,
      (∀ i p, p ∈ characterFullPrimeCells m r f Q R i →
        cellLo i ≤ p ∧ p ≤ cellHi i) →
      (∀ v, Real.exp (characterLogCenter J T anchor F (true, some v) - c) ≤
        ∏ i, cellLo ⟨(true, some v), i⟩) →
      (∀ v, (∏ i, cellHi ⟨(true, some v), i⟩ : ℕ) ≤
        Real.exp (characterLogCenter J T anchor F (true, some v) + c)) →
      ∀ center : ∀ p : ℕ, ZMod p,
      let lo := initialWordAtomLower J (fun v => ∏ i, cellLo ⟨(true, some v), i⟩)
      let hi := initialWordAtomUpper J (fun v => ∏ i, cellHi ⟨(true, some v), i⟩)
      let χ₀ := signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
      let V := naturalTransferCutoff Δ m
      let cap := characterPivotCap T (characterRangeError (n + 1) c)
      Real.exp (-(B₁ - 1) * m) ≤
        ‖scheduledConstituentAmplitude (characterRole (n + 1)) (characterSize m r f) χ₀
          (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr) P hP
          (characterFullPrimeCells m r f Q R) lo hi V cap
          (scheduleFourierLeaf (characterRole (n + 1)) ψ (Real.exp logX)
            (Real.exp (Δ - (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))
            (Real.exp (Δ + (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))) center 0‖ → False := by
  have hz0 : 0 < z := by linarith
  have hdiag := fun j : Fin (n + 1) => eventual_character_diagonal_decay (n + 1) j.val Bnb N
    j.isLt ψ hreal K B B₁ z c a b Cmass α βg βw γs βa γw νw νa ε hB hBstrong hz.le hc
    ha ha1 hb hCmass hα hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudget hgap hψ
  choose M hM using hdiag
  have hall := eventually_all.mpr hM
  have hthreshold := eventually_all.mpr (fun j => eventual_character_length_ge z (M j) hz0)
  obtain ⟨Mf, hfinal⟩ := eventual_character_final_contradiction n N ψ hreal K B B₁ z c
    Cmass α βg βw γs νw ε hB hB₁ hz.le hc hCmass hα hβg hαw hsw hβw hε hψ hentropy
  filter_upwards [hall, hthreshold, hfinal, eventual_character_length_ge z Mf hz0,
    eventual_character_length_bounds z hz,
    eventual_character_atom_iteration (n + 1) r f hr B (B₁ - 1) z c Cmass (by linarith) hz.le hc
      hCmass.le hpivot,
    eventual_full_character_mass_floor a b Cmass ha hb hCmass,
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (1 : ℝ)),
    eventual_natural_cutoff_below_primes (n + 1) (B + 20 * Real.log z) z α 1
      (by linarith [Real.log_nonneg hz.le]) hz0.le hα (by norm_num)]
    with L hd hth hfina hMf hlength hiter hmass haL hlarge
  intro m P U hP Q R hQU htop hdis hQP hRP htopmass hbulk hRmass hPrange hUrange
    hsmall hbig χ hχ J hJ anchor F logX hlogX Δ T hT cellLo cellHi hcell hlo hhi
    center lo hi χ₀ V cap hinit
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hlength.2.1
  have hLm : L ≤ (m : ℝ) := hlength.2.2.1
  have hmL : (m : ℝ) ≤ z * L := hlength.2.2.2.1
  have hLm₂ : z * L ≤ 2 * m := hlength.2.2.2.2
  have hQall := characterFullPrimeCells_subset m r f P Q R hQP hRP
  have hmassall := hmass (n + 1) m r f Q R htopmass
    (fun i => by rw [hQU]; exact hbulk) hRmass
  have hpos (i) : (∑ p ∈ characterFullPrimeCells m r f Q R i, (p : ℝ)⁻¹) ≠ 0 :=
    ne_of_gt ((Real.exp_pos _).trans_le (hmassall i))
  have hlargeall (p : ℕ) (hp : p ∈ P) : V (n + 1) < p :=
    hlarge m hm hmL p (by simpa only [one_mul] using (hPrange p hp).1) (n + 1) le_rfl
  have hdiagonal (j : ℕ) (hj : j < n + 1) :=
    hd ⟨j, hj⟩ m (hth ⟨j, hj⟩) hLm hmL hLm₂ r f hr hnb hrN hf P U hP Q R
      hQU htop hdis hQP hRP htopmass hbulk hRmass hPrange hUrange hsmall hbig χ hχ
      J hJ anchor F logX hlogX (hT ⟨j, hj⟩)
      (fun v => ∏ i, cellLo ⟨(true, some v), i⟩)
      (fun v => ∏ i, cellHi ⟨(true, some v), i⟩) hlo hhi center
  have htransfer := hiter J hJ anchor F cellLo cellHi χ₀
    (fun i => primeGaussMultiplier (χ₀ i)) P hP (characterFullPrimeCells m r f Q R)
    (scheduleFourierLeaf (characterRole (n + 1)) ψ (Real.exp logX)
      (Real.exp (Δ - (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))
      (Real.exp (Δ + (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))) center
    (fun _ _ _ => (primeGaussMultiplier_norm _ _).le) hQall hpos hcell hlo hhi
    (fun j i => harmonic_mass_inv_le_exp _ Cmass L (hRmass (.inl j) i))
    hlargeall hinit (by
      intro j hj
      simpa only [sub_add_cancel, characterPivotRole_eq hj, Nat.cast_pow, Nat.cast_ofNat]
        using hdiagonal j hj)
  have hlast := hfina m hMf hLm hmL r f hr hrN hf P hP
    (characterFullPrimeCells m r f Q R) hQall hmassall hPrange hsmall
    (fun i p hp => by
      rw [characterFullPrimeCells_bulk, hQU] at hp
      exact (hUrange p hp).1)
    (fun i => by
      rw [characterFullPrimeCells_bulk, hQU]
      exact haL.trans hbulk) χ hχ J
    (fun v => ∏ i, cellLo ⟨(true, some v), i⟩)
    (fun v => ∏ i, cellHi ⟨(true, some v), i⟩) logX hlogX cap center
  apply hlast
  simpa only [sub_add_cancel] using htransfer

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterUniformIteration.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem eventual_uniform_character_iteration_contradiction (n N Bnb : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ x, conj (ψ x) = ψ x)
    (K B B₁ z c a b Cmass α βg βw γs βa γw νw νa ε : ℝ)
    (hB : 1 ≤ B) (hBstrong : 2 * B₁ + 5 ≤ B) (hB₁ : 0 ≤ B₁)
    (hz : 1 < z) (hc : 1 ≤ c) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hCmass : 0 < Cmass) (hα : 0 < α) (hβg : 0 < βg) (hγw : 0 ≤ γw)
    (hαw : α < βw) (hsw : γs < βw) (hαa : α < βa)
    (hwa : γw < βa) (hwg : γw ≤ βg) (hβw : βw < νw) (hβa : βa < νa)
    (hε : 0 < ε) (hbudget : 4 * Cmass * Bnb ≤ z)
    (hgap : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (hentropy : (βg + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + ε) +
      (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (r : Fin (n + 1) → ℕ) (f : ℕ),
      (∀ j, r j ≤ N) → f ≤ N → ∀ (hr : ∀ j, 0 < r j),
      1 + ((∑ j, r j) + 2 * (n + 1)) ≤ Bnb →
      Cmass * (∑ j, (r j : ℝ)) ≤ z / 4 →
      let m := ⌊z * L⌋₊
      ∀ (P U : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
        (Q : Fin (m + 1) → Finset ℕ)
        (R : (v : CharacterCell (n + 1)) → Fin (characterCellSize r f v) → Finset ℕ),
      (∀ i : Fin m, Q i.succ = U) → Disjoint U (Q 0) →
      (∀ v i, Disjoint U (R v i)) →
      (∀ i, Q i ⊆ P) → (∀ v i, R v i ⊆ P) →
      b ≤ ∑ p ∈ Q 0, (p : ℝ)⁻¹ → a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ →
      (∀ v i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹) →
      (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
      (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
      (∀ j p, p ∈ R (.inr (.inl (j, false))) ⟨0, by change 0 < 1; omega⟩ →
        (p : ℝ) ≤ Real.exp (Real.exp (γs * L))) →
      (∀ j p, p ∈ R (.inr (.inl (j, true))) ⟨0, by change 0 < 1; omega⟩ →
        Real.exp (Real.exp (νa * L)) ≤ p) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (J : ℕ), 0 < J → ∀ (anchor : Fin (n + 1) → Bool → ℝ) (F logX : ℝ), 0 < logX →
      let Δ := characterBaseGap B z m
      let T := characterPivotTarget (n + 1) J (fun j => anchor j false + anchor j true)
        (fun j => characterPivotGap B z m j.val)
      (∀ j, T j + c ≤ Real.exp (βg * L)) →
      ∀ cellLo cellHi : (Σ v, Fin (characterSize m r f v)) → ℕ,
      (∀ i p, p ∈ characterFullPrimeCells m r f Q R i →
        cellLo i ≤ p ∧ p ≤ cellHi i) →
      (∀ v, Real.exp (characterLogCenter J T anchor F (true, some v) - c) ≤
        ∏ i, cellLo ⟨(true, some v), i⟩) →
      (∀ v, (∏ i, cellHi ⟨(true, some v), i⟩ : ℕ) ≤
        Real.exp (characterLogCenter J T anchor F (true, some v) + c)) →
      ∀ center : ∀ p : ℕ, ZMod p,
      let lo := initialWordAtomLower J (fun v => ∏ i, cellLo ⟨(true, some v), i⟩)
      let hi := initialWordAtomUpper J (fun v => ∏ i, cellHi ⟨(true, some v), i⟩)
      let χ₀ := signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
      let V := naturalTransferCutoff Δ m
      let cap := characterPivotCap T (characterRangeError (n + 1) c)
      Real.exp (-(B₁ - 1) * m) ≤
        ‖scheduledConstituentAmplitude (characterRole (n + 1)) (characterSize m r f) χ₀
          (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr) P hP
          (characterFullPrimeCells m r f Q R) lo hi V cap
          (scheduleFourierLeaf (characterRole (n + 1)) ψ (Real.exp logX)
            (Real.exp (Δ - (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))
            (Real.exp (Δ + (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))) center 0‖ → False := by
  let F (r : Fin (n + 1) → ℕ) (f : ℕ) (L : ℝ) : Prop := ∀ (hr : ∀ j, 0 < r j),
      1 + ((∑ j, r j) + 2 * (n + 1)) ≤ Bnb →
      Cmass * (∑ j, (r j : ℝ)) ≤ z / 4 →
      let m := ⌊z * L⌋₊
      ∀ (P U : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
        (Q : Fin (m + 1) → Finset ℕ)
        (R : (v : CharacterCell (n + 1)) → Fin (characterCellSize r f v) → Finset ℕ),
      (∀ i : Fin m, Q i.succ = U) → Disjoint U (Q 0) →
      (∀ v i, Disjoint U (R v i)) →
      (∀ i, Q i ⊆ P) → (∀ v i, R v i ⊆ P) →
      b ≤ ∑ p ∈ Q 0, (p : ℝ)⁻¹ → a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ →
      (∀ v i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹) →
      (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
      (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
      (∀ j p, p ∈ R (.inr (.inl (j, false))) ⟨0, by change 0 < 1; omega⟩ →
        (p : ℝ) ≤ Real.exp (Real.exp (γs * L))) →
      (∀ j p, p ∈ R (.inr (.inl (j, true))) ⟨0, by change 0 < 1; omega⟩ →
        Real.exp (Real.exp (νa * L)) ≤ p) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (J : ℕ), 0 < J → ∀ (anchor : Fin (n + 1) → Bool → ℝ) (F logX : ℝ), 0 < logX →
      let Δ := characterBaseGap B z m
      let T := characterPivotTarget (n + 1) J (fun j => anchor j false + anchor j true)
        (fun j => characterPivotGap B z m j.val)
      (∀ j, T j + c ≤ Real.exp (βg * L)) →
      ∀ cellLo cellHi : (Σ v, Fin (characterSize m r f v)) → ℕ,
      (∀ i p, p ∈ characterFullPrimeCells m r f Q R i →
        cellLo i ≤ p ∧ p ≤ cellHi i) →
      (∀ v, Real.exp (characterLogCenter J T anchor F (true, some v) - c) ≤
        ∏ i, cellLo ⟨(true, some v), i⟩) →
      (∀ v, (∏ i, cellHi ⟨(true, some v), i⟩ : ℕ) ≤
        Real.exp (characterLogCenter J T anchor F (true, some v) + c)) →
      ∀ center : ∀ p : ℕ, ZMod p,
      let lo := initialWordAtomLower J (fun v => ∏ i, cellLo ⟨(true, some v), i⟩)
      let hi := initialWordAtomUpper J (fun v => ∏ i, cellHi ⟨(true, some v), i⟩)
      let χ₀ := signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
      let V := naturalTransferCutoff Δ m
      let cap := characterPivotCap T (characterRangeError (n + 1) c)
      Real.exp (-(B₁ - 1) * m) ≤
        ‖scheduledConstituentAmplitude (characterRole (n + 1)) (characterSize m r f) χ₀
          (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr) P hP
          (characterFullPrimeCells m r f Q R) lo hi V cap
          (scheduleFourierLeaf (characterRole (n + 1)) ψ (Real.exp logX)
            (Real.exp (Δ - (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))
            (Real.exp (Δ + (Fintype.card (CharacterRole (n + 1)) : ℝ) * c))) center 0‖ → False
  have hF (r : Fin (n + 1) → ℕ) (f : ℕ) (hrN : ∀ j, r j ≤ N) (hf : f ≤ N) :
      ∀ᶠ L : ℝ in atTop, F r f L := by
    by_cases hr : ∀ j, 0 < r j
    · by_cases hnb : 1 + ((∑ j, r j) + 2 * (n + 1)) ≤ Bnb
      · by_cases hpivot : Cmass * (∑ j, (r j : ℝ)) ≤ z / 4
        · have hh := eventual_character_iteration_contradiction n N Bnb r f hr hrN hf hnb
            ψ hreal K B B₁ z c a b Cmass α βg βw γs βa γw νw νa ε hB hBstrong hB₁
            hz hc ha ha1 hb hCmass hα hβg hγw hαw hsw hαa hwa hwg hβw hβa hε
            hbudget hpivot hgap hψ hentropy
          filter_upwards [hh] with L hL
          intro hr' _ _
          exact hL
        · exact Filter.Eventually.of_forall (fun L _ _ hp => (hpivot hp).elim)
      · exact Filter.Eventually.of_forall (fun L _ hn => (hnb hn).elim)
    · exact Filter.Eventually.of_forall (fun L hr' => (hr hr').elim)
  have hall := eventually_all.mpr (fun rr : Fin (n + 1) → Fin (N + 1) =>
    eventually_all.mpr (fun ff : Fin (N + 1) =>
      hF (fun j => (rr j).val) ff.val (fun j => Nat.le_of_lt_succ (rr j).isLt)
        (Nat.le_of_lt_succ ff.isLt)))
  filter_upwards [hall] with L hL r f hrN hf
  exact hL (fun j => ⟨r j, Nat.lt_succ_of_le (hrN j)⟩) ⟨f, Nat.lt_succ_of_le hf⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterWordAmplitudeLower.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem character_word_amplitude_lower (k m nc : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (cell : (Σ v, Fin (characterCellSize r f v)) ≃ Fin nc)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin (m + 1) → Finset ℕ) (R : Fin nc → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P) (hR : ∀ i, R i ⊆ P)
    (hQmass : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (hRmass : ∀ i, (∑ p ∈ R i, (p : ℝ)⁻¹) ≠ 0)
    (cellLo cellHi : (Σ v, Fin (characterCellSize r f v)) → ℕ)
    (hcell : ∀ i p, p ∈ R (cell i) → cellLo i ≤ p ∧ p ≤ cellHi i)
    (logX Δ τ c : ℝ) (hc : 1 ≤ c) (T : Fin k → ℝ) (a : Fin k → Bool → ℝ)
    (b : Fin (⌊4 * τ⌋₊ + 1))
    (hlo : ∀ v, Real.exp (characterLogCenter b.val T a
      (characterFillerTarget logX Δ b.val T a) (true, some v) - c) ≤ ∏ i, cellLo ⟨v, i⟩)
    (hhi : ∀ v, (∏ i, cellHi ⟨v, i⟩ : ℕ) ≤ Real.exp (characterLogCenter b.val T a
      (characterFillerTarget logX Δ b.val T a) (true, some v) + c))
    (hbin : ∀ y : Fin (((m + 1) + nc) + ((m + 1) + nc)) → P,
      productPrior (fun i => primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y ≠ 0 →
      (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).1.1 i : ℝ)) ≤ 4 * τ ∧
      (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).2.1 i : ℝ)) ≤ 4 * τ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (t : ∀ p : ℕ, ZMod p) (E : Finset ℤ) (ψ : 𝓢(ℝ, ℂ))
    (s ρ γ H : ℝ) (hs : ∀ x, 0 ≤ (ψ x).re) (hreal : ∀ x, (ψ x).im = 0)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hH : 0 ≤ H)
    (hE : ∀ x ∈ E, s ≤ (ψ ((x : ℝ) / Real.exp logX)).re)
    (hword : ∀ x ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
      (fun _ p => χ p ((x : ZMod p) - t p))
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) b‖)
    (hmean : ∀ x ∈ E, ∀ i, γ ≤
      ‖∑ p : P, (primeSubsetPrior P (R i) p : ℂ) * χ p ((x : ZMod p) - t p)‖)
    (N : ℕ) (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ p ∈ P, H * Real.exp (Δ + (Fintype.card (CharacterRole k) : ℝ) * c) < p)
    (hN : H * Real.exp (Δ + (Fintype.card (CharacterRole k) : ℝ) * c) ≤ N) :
    let C := (Fintype.card (CharacterRole k) : ℝ) * c
    ((E.card : ℝ) * (s * ρ ^ 2 * γ ^ (2 * nc)) -
      Real.sqrt (Real.exp logX) * (‖𝓕 ψ 0‖ *
        (∏ i, (∑ p ∈ Fin.append (Fin.append Q R) (Fin.append Q R) i, (p : ℝ)⁻¹)⁻¹) *
        ((((m + 1) + nc) + ((m + 1) + nc) : ℕ) : ℝ) ^ (((m + 1) + nc) + ((m + 1) + nc)) *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - (Δ - C) / 2))) / Real.sqrt (Real.exp logX) ≤
      ‖wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
        (fun i => primeSubsetPrior P (R i)) χ t ψ (Real.exp logX) N
        (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) b‖ := by
  intro C
  have hwin := character_original_product_window k m nc r f cell P hP Q R cellLo cellHi
    hcell logX Δ τ c hc T a b hlo hhi hbin
  apply prime_word_fixed_bin_amplitude_norm (m + 1) nc (Nat.succ_pos _) P hP Q R hQ hR
    hQmass hRmass χ hχ t E ψ (Real.exp logX) (Real.exp_pos _)
    (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) b s ρ γ hρ hγ hs hreal hE
    hword hmean H (Real.exp (Δ + C)) (Δ - C) (Real.exp_pos _) N hsupp hsmall
  · intro x hx
    have hu := (div_le_iff₀ (Real.exp_pos logX)).mp (hwin x hx).2
    simpa only [C, mul_comm] using hu
  · intro x hx
    have hl := (le_div_iff₀ (Real.exp_pos logX)).mp (hwin x hx).1
    simpa only [C, mul_comm] using hl
  · intro x hx
    have hu := (div_le_iff₀ (Real.exp_pos _)).mp (hwin x hx).2
    have hm := mul_le_mul_of_nonneg_left hu hH
    have hn := mul_le_mul_of_nonneg_right hN (Real.exp_nonneg logX)
    simpa only [Nat.cast_prod] using (show H * (∏ i, (x i : ℝ)) ≤ N * Real.exp logX by
      nlinarith only [hm, hn])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterInitialRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform


theorem eventual_character_initial_rate (k nc : ℕ)
    (a b z Cmass Ctotal Aend Bword B_D c s γ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hz : 1 ≤ z)
    (hCmass : 0 ≤ Cmass) (hCtotal : 0 ≤ Ctotal) (hc : 1 ≤ c)
    (hs : 0 < s) (hγ : 0 < γ) (hbudget : 4 * nc * Cmass ≤ z)
    (hgap : 2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
      (Aend + 2 * Bword + 1) + 2) ≤ B_D) (ψ : 𝓢(ℝ, ℂ)) :
    ∀ᶠ m : ℕ in atTop, ∀ (r : Fin k → ℕ) (f : ℕ)
      (cell : (Σ v, Fin (characterCellSize r f v)) ≃ Fin nc)
      (L logX τ : ℝ), 0 < L → (m : ℝ) ≤ z * L → z * L ≤ 2 * m →
      ∀ (P B T₀ : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (Q : Fin (m + 1) → Finset ℕ) (R : Fin nc → Finset ℕ),
      Q 0 = T₀ → (∀ i : Fin m, Q i.succ = B) →
      (∀ i, Q i ⊆ P) → (∀ i, R i ⊆ P) →
      a * L ≤ ∑ p ∈ B, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
      (∀ i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R i, (p : ℝ)⁻¹) →
      (∑ p : P, (p : ℝ)⁻¹) ≤ Ctotal * L →
      ∀ (cellLo cellHi : (Σ v, Fin (characterCellSize r f v)) → ℕ),
      (∀ i p, p ∈ R (cell i) → cellLo i ≤ p ∧ p ≤ cellHi i) →
      ∀ (T : Fin k → ℝ) (anchor : Fin k → Bool → ℝ)
        (bin : Fin (⌊4 * τ⌋₊ + 1)),
      let Δ := (B_D + 20 * Real.log z) * m
      let C := (Fintype.card (CharacterRole k) : ℝ) * c
      (∀ v, Real.exp (characterLogCenter bin.val T anchor
        (characterFillerTarget logX Δ bin.val T anchor) (true, some v) - c) ≤
          ∏ i, cellLo ⟨v, i⟩) →
      (∀ v, (∏ i, cellHi ⟨v, i⟩ : ℕ) ≤ Real.exp (characterLogCenter bin.val T anchor
        (characterFillerTarget logX Δ bin.val T anchor) (true, some v) + c)) →
      (∀ y : Fin (((m + 1) + nc) + ((m + 1) + nc)) → P,
        productPrior (fun i => primeSubsetPrior P
          (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y ≠ 0 →
        (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).1.1 i : ℝ)) ≤ 4 * τ ∧
        (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).2.1 i : ℝ)) ≤ 4 * τ) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ≠ 1) →
      ∀ (t : ∀ p : ℕ, ZMod p) (E : Finset ℤ) (ρ H : ℝ),
      Real.sqrt (Real.exp logX) * Real.exp (-Aend * m) ≤ E.card →
      Real.exp (-Bword * m) ≤ ρ →
      (∀ x, 0 ≤ (ψ x).re) → (∀ x, (ψ x).im = 0) → 0 ≤ H →
      (∀ x ∈ E, s ≤ (ψ ((x : ℝ) / Real.exp logX)).re) →
      (∀ x ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
        (fun _ p => χ p ((x : ZMod p) - t p))
        (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) bin‖) →
      (∀ x ∈ E, ∀ i, γ ≤
        ‖∑ p : P, (primeSubsetPrior P (R i) p : ℂ) * χ p ((x : ZMod p) - t p)‖) →
      ∀ N : ℕ, (∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) →
      (∀ p ∈ P, H * Real.exp (Δ + C) < p) → H * Real.exp (Δ + C) ≤ N →
      Real.exp (-(Aend + 2 * Bword + 2) * m) ≤
        ‖wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
          (fun i => primeSubsetPrior P (R i)) χ t ψ (Real.exp logX) N
          (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) bin‖ := by
  let B₀ := Aend + 2 * Bword + 1
  let C := (Fintype.card (CharacterRole k) : ℝ) * c
  filter_upwards [eventual_character_repeat_rate nc a b z Cmass Ctotal B₀ B_D C
      ha hb hz hCmass hCtotal hbudget hgap ψ,
    eventual_fixed_bin_endpoint_rate nc s γ Aend Bword hs hγ,
    eventually_ge_atTop (1 : ℕ)] with m hrepeat hend hm
  intro r f cell L logX τ hL hmL hLm P B T₀ hP Q R hzero hsucc hQP hRP hB hT hR hPmass
    cellLo cellHi hcell T anchor bin Δ C' hlo hhi hbin χ hχ t E ρ H hE hρ hψ hreal hH
    hsE hword hmean N hsupp hsmall hN
  have hQpos (i : Fin (m + 1)) : 0 < ∑ p ∈ Q i, (p : ℝ)⁻¹ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hzero]
      exact hb.trans_le hT
    · rw [hsucc]
      exact (mul_pos ha hL).trans_le hB
  have hRpos (i : Fin nc) : 0 < ∑ p ∈ R i, (p : ℝ)⁻¹ :=
    (Real.exp_pos _).trans_le (hR i)
  have hraw := character_word_amplitude_lower k m nc r f cell P hP Q R hQP hRP
    (fun i => (hQpos i).ne') (fun i => (hRpos i).ne') cellLo cellHi hcell logX Δ τ c hc
    T anchor bin hlo hhi hbin χ hχ t E ψ s ρ γ H hψ hreal
    ((Real.exp_pos _).le.trans hρ) hγ.le hH hsE hword hmean N hsupp hsmall hN
  have hroot : 0 < Real.sqrt (Real.exp logX) := Real.sqrt_pos.mpr (Real.exp_pos _)
  have hmain := hend ((E.card : ℝ) / Real.sqrt (Real.exp logX)) ρ
    ((le_div_iff₀ hroot).mpr (by simpa only [mul_comm] using hE)) hρ
  have herr := hrepeat L (Cmass * L) hL hmL hLm P B T₀ Q R hzero hsucc hB hT
    (by simpa only [neg_mul] using hR) le_rfl hPmass
  have hraw' : (E.card : ℝ) / Real.sqrt (Real.exp logX) *
      (s * ρ ^ 2 * γ ^ (2 * nc)) - wordRepeatFactor P Q R ψ (Δ - C') ≤
      ‖wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
        (fun i => primeSubsetPrior P (R i)) χ t ψ (Real.exp logX) N
        (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) bin‖ := by
    convert hraw using 1
    dsimp only [wordRepeatFactor]
    field_simp
    ring
  have he : B₀ + 1 = Aend + 2 * Bword + 2 := by dsimp [B₀]; ring
  simpa only [he] using initial_amplitude_uniform_lower _ _ _ B₀ m hm hmain herr hraw'

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterScheduledInitialRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem eventual_character_scheduled_initial_rate (k nc : ℕ)
    (a b z Cmass Ctotal Aend Bword B c s γ H α : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hz : 1 < z)
    (hCmass : 0 ≤ Cmass) (hCtotal : 0 ≤ Ctotal) (hc : 1 ≤ c)
    (hs : 0 < s) (hγ : 0 < γ) (hH : 0 ≤ H) (hα : 0 < α)
    (hbudget : 4 * nc * Cmass ≤ z)
    (hgap : 2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
      (Aend + 2 * Bword + 1) + 2) ≤ B) (hB : 0 ≤ B)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ x, 0 ≤ (ψ x).re) (hreal : ∀ x, (ψ x).im = 0)
    (heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    ∀ᶠ L : ℝ in atTop,
    let m := ⌊z * L⌋₊
    ∀ (r : Fin k → ℕ) (f : ℕ)
      (_cell : (Σ v, Fin (characterCellSize r f v)) ≃ Fin nc)
      (logX τ bmax : ℝ) (P U T₀ : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (Q : Fin (m + 1) → Finset ℕ)
      (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ),
    Q 0 = T₀ → (∀ i : Fin m, Q i.succ = U) →
    (∀ i, Q i ⊆ P) → (∀ v i, R v i ⊆ P) →
    a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
    (∀ v i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹) →
    (∑ p : P, (p : ℝ)⁻¹) ≤ Ctotal * L →
    (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p) →
    (m : ℝ) * bmax ≤ τ →
    (∀ p ∈ T₀, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ) →
    (∀ p ∈ U, Real.log (p : ℝ) ≤ bmax) →
    ∀ (cellLo cellHi : (Σ v, Fin (characterCellSize r f v)) → ℕ),
    (∀ v i p, p ∈ R v i → cellLo ⟨v, i⟩ ≤ p ∧ p ≤ cellHi ⟨v, i⟩) →
    ∀ (anchor : Fin k → Bool → ℝ) (bin : Fin (⌊4 * τ⌋₊ + 1)),
    let Δ := characterBaseGap B z m
    let T := characterPivotTarget k bin.val (fun j => anchor j false + anchor j true)
      (fun j => characterPivotGap B z m j.val)
    let F := characterFillerTarget logX Δ bin.val T anchor
    (∀ v, Real.exp (characterLogCenter bin.val T anchor F (true, some v) - c) ≤
      ∏ i, cellLo ⟨v, i⟩) →
    (∀ v, (∏ i, cellHi ⟨v, i⟩ : ℕ) ≤
      Real.exp (characterLogCenter bin.val T anchor F (true, some v) + c)) →
    ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ≠ 1) →
    ∀ (center : ∀ p : ℕ, ZMod p) (E : Finset ℤ) (ρ : ℝ),
    Real.sqrt (Real.exp logX) * Real.exp (-Aend * m) ≤ E.card →
    Real.exp (-Bword * m) ≤ ρ →
    (∀ x ∈ E, s ≤ (ψ ((x : ℝ) / Real.exp logX)).re) →
    (∀ x ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
      (fun _ p => χ p ((x : ZMod p) - center p))
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) bin‖) →
    (∀ x ∈ E, ∀ v i, γ ≤
      ‖∑ p : P, (primeSubsetPrior P (R v i) p : ℂ) * χ p ((x : ZMod p) - center p)‖) →
    ∀ pivot : ℕ → (Σ v, Fin (characterSize m r f v)),
    let V := naturalTransferCutoff Δ m
    let cap := characterPivotCap T (characterRangeError k c)
    let lo := initialWordAtomLower bin.val (fun v => ∏ i, cellLo ⟨v, i⟩)
    let hi := initialWordAtomUpper bin.val (fun v => ∏ i, cellHi ⟨v, i⟩)
    let χ₀ := signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
    Real.exp (-(Aend + 2 * Bword + 2) * m) ≤
      ‖scheduledConstituentAmplitude (characterRole k) (characterSize m r f) χ₀
        (fun i => primeGaussMultiplier (χ₀ i)) pivot P hP
        (characterFullPrimeCells m r f Q R) lo hi V cap
        (scheduleFourierLeaf (characterRole k) ψ (Real.exp logX)
          (Real.exp (Δ - (Fintype.card (CharacterRole k) : ℝ) * c))
          (Real.exp (Δ + (Fintype.card (CharacterRole k) : ℝ) * c))) center 0‖ := by
  have hrate := eventual_character_initial_rate k nc a b z Cmass Ctotal Aend Bword B c s γ
    ha hb hz.le hCmass hCtotal hc hs hγ hbudget hgap ψ
  have hd : 0 ≤ B + 20 * Real.log z := by linarith [Real.log_nonneg hz.le]
  filter_upwards [eventually_bulkCount z (by linarith) _ hrate,
    eventual_character_poisson_window z (B + 20 * Real.log z)
      ((Fintype.card (CharacterRole k) : ℝ) * c) H α hz.le hd hH hα,
    eventual_character_length_bounds z hz] with L hrate hwindow hlength
  intro m r f cell logX τ bmax P U T₀ hP Q R hzero hsucc hQP hRP hbulk htop hR htotal
    hPlower hsize htoplog hbulklog cellLo cellHi hcell anchor bin Δ T F hlo hhi χ hχ
    center E ρ hE hρ hsE hword hmean pivot V cap lo hi χ₀
  let Rflat : Fin nc → Finset ℕ := fun j => R (cell.symm j).1 (cell.symm j).2
  have hRf (i) : Rflat (cell i) = R i.1 i.2 := by
    dsimp only [Rflat]
    rw [cell.symm_apply_apply]
  have hcell' (i) (p) (hp : p ∈ Rflat (cell i)) : cellLo i ≤ p ∧ p ≤ cellHi i := by
    rw [hRf] at hp
    exact hcell i.1 i.2 p hp
  have hbin := character_initial_word_support m nc P U T₀ Q Rflat hP hzero hsucc bmax τ
    hsize htoplog hbulklog
  have hraw := hrate r f cell L logX τ hlength.1 hlength.2.2.2.1 hlength.2.2.2.2
    P U T₀ hP Q Rflat hzero hsucc hQP (fun j => hRP _ _) hbulk htop
    (fun j => hR _ _) htotal cellLo cellHi hcell' T anchor bin hlo hhi hbin χ hχ center E ρ H
    hE hρ hψ hreal hH hsE hword (fun x hx j => hmean x hx _ _) (V 0) hsupp
    (fun p hp => hwindow.2 p (hPlower p hp)) hwindow.1
  have he := character_initial_scheduled_amplitude k m nc r f cell P hP Q Rflat
    cellLo cellHi hcell' χ hχ pivot center ψ heven logX Δ τ c hc T anchor V cap bin
    hlo hhi hbin
  have hRcell : (fun v i => Rflat (cell ⟨v, i⟩)) = R := by
    funext v i
    exact hRf ⟨v, i⟩
  rw [hRcell] at he
  exact he.symm ▸ hraw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterEndpointContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem eventual_character_endpoint_contradiction (n N Bnb nc : ℕ)
    (a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hz : 1 < z)
    (hCmass : 0 < Cmass) (hCtotal : 0 ≤ Ctotal) (hc : 1 ≤ c)
    (hs : 0 < s) (hγ : 0 < γ) (hH : 0 ≤ H) (hα : 0 < α)
    (hbudget : 4 * nc * Cmass ≤ z)
    (hgapInitial : 2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
      (Aend + 2 * Bword + 1) + 2) ≤ B) (hB : 0 ≤ B)
    (hB₁ : 0 ≤ B₁) (hB₁eq : B₁ = Aend + 2 * Bword + 3)
    (hBstrong : 2 * B₁ + 5 ≤ B) (hBpos : 1 ≤ B) (ha1 : a ≤ 1)
    (hβg : 0 < βg) (hγw : 0 ≤ γw) (hαw : α < βw) (hsw : γs < βw)
    (hαa : α < βa) (hwa : γw < βa) (hwg : γw ≤ βg)
    (hβw : βw < νw) (hβa : βa < νa) (hε : 0 < ε)
    (hbudgetAll : 4 * Cmass * Bnb ≤ z)
    (hgapFinal : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (hentropy : (βg + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + ε) +
      (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ x, 0 ≤ (ψ x).re) (hreal : ∀ x, (ψ x).im = 0)
    (heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v)
    (hψK : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    ∀ᶠ L : ℝ in atTop,
    let m := ⌊z * L⌋₊
    ∀ (r : Fin (n + 1) → ℕ) (f : ℕ) (hr : ∀ j, 0 < r j),
    (∀ j, r j ≤ N) → f ≤ N →
    1 + ((∑ j, r j) + 2 * (n + 1)) ≤ Bnb →
    Cmass * (∑ j, (r j : ℝ)) ≤ z / 4 →
    ∀ (_cell : (Σ v, Fin (characterCellSize r f v)) ≃ Fin nc)
      (logX τ bmax : ℝ) (P U T₀ : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (Q : Fin (m + 1) → Finset ℕ)
      (R : (v : CharacterCell (n + 1)) → Fin (characterCellSize r f v) → Finset ℕ),
    0 < logX → Q 0 = T₀ → (∀ i : Fin m, Q i.succ = U) →
    (∀ i, Q i ⊆ P) → (∀ v i, R v i ⊆ P) →
    a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
    (∀ v i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹) →
    (∑ p : P, (p : ℝ)⁻¹) ≤ Ctotal * L →
    (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
    (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
    Disjoint U T₀ → (∀ v i, Disjoint U (R v i)) →
    (∀ j p, p ∈ R (.inr (.inl (j, false))) ⟨0, by change 0 < 1; omega⟩ →
      (p : ℝ) ≤ Real.exp (Real.exp (γs * L))) →
    (∀ j p, p ∈ R (.inr (.inl (j, true))) ⟨0, by change 0 < 1; omega⟩ →
      Real.exp (Real.exp (νa * L)) ≤ p) →
    (m : ℝ) * bmax ≤ τ →
    (∀ p ∈ T₀, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ) →
    (∀ p ∈ U, Real.log (p : ℝ) ≤ bmax) →
    ∀ (cellLo cellHi : (Σ v, Fin (characterCellSize r f v)) → ℕ),
    (∀ v i p, p ∈ R v i → cellLo ⟨v, i⟩ ≤ p ∧ p ≤ cellHi ⟨v, i⟩) →
    ∀ (anchor : Fin (n + 1) → Bool → ℝ) (bin : Fin (⌊4 * τ⌋₊ + 1)), 0 < bin.val →
    let Δ := characterBaseGap B z m
    let T := characterPivotTarget (n + 1) bin.val (fun j => anchor j false + anchor j true)
      (fun j => characterPivotGap B z m j.val)
    let F := characterFillerTarget logX Δ bin.val T anchor
    (∀ j, T j + c ≤ Real.exp (βg * L)) →
    (∀ v, Real.exp (characterLogCenter bin.val T anchor F (true, some v) - c) ≤
      ∏ i, cellLo ⟨v, i⟩) →
    (∀ v, (∏ i, cellHi ⟨v, i⟩ : ℕ) ≤
      Real.exp (characterLogCenter bin.val T anchor F (true, some v) + c)) →
    ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
    ∀ (center : ∀ p : ℕ, ZMod p) (E : Finset ℤ) (ρ : ℝ),
    Real.sqrt (Real.exp logX) * Real.exp (-Aend * m) ≤ E.card →
    Real.exp (-Bword * m) ≤ ρ →
    (∀ x ∈ E, s ≤ (ψ ((x : ℝ) / Real.exp logX)).re) →
    (∀ x ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
      (fun _ p => χ p ((x : ZMod p) - center p))
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) bin‖) →
    (∀ x ∈ E, ∀ v i, γ ≤
      ‖∑ p : P, (primeSubsetPrior P (R v i) p : ℂ) * χ p ((x : ZMod p) - center p)‖) →
    False := by
  have hconj (x : ℝ) : conj (ψ x) = ψ x := by
    apply Complex.ext <;> simp [hreal x]
  have hstart := eventual_character_scheduled_initial_rate (n + 1) nc a b z Cmass Ctotal
    Aend Bword B c s γ H α ha hb hz hCmass.le hCtotal hc hs hγ hH hα hbudget
    hgapInitial hB ψ hψ hreal heven hsupp
  have hfinish := eventual_uniform_character_iteration_contradiction n N Bnb ψ hconj
    K B B₁ z c a b Cmass α βg βw γs βa γw νw νa ε hBpos hBstrong hB₁ hz hc
    ha ha1 hb hCmass hα hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudgetAll
    hgapFinal hψK hentropy
  filter_upwards [hstart, hfinish] with L hstart hfinish
  intro m r f hr hrN hf hnb hpivot cell logX τ bmax P U T₀ hP Q R
    hlogX hzero hsucc hQP hRP hbulk htop hR htotal hPrange hUrange hUT hUR hsmall hbig
    hsize htoplog hbulklog cellLo cellHi hcell anchor bin hbinpos Δ T F hT hlo hhi
    χ hχ center E ρ hE hρ hsE hword hmean
  have hχ' (p : ℕ) (hp : p ∈ P) : χ p ≠ 1 := by
    intro he
    exact hχ p hp (by rw [he, one_pow])
  have hinit := hstart r f cell logX τ bmax P U T₀ hP Q R hzero hsucc hQP hRP hbulk htop
    hR htotal (fun p hp => (hPrange p hp).1) hsize htoplog hbulklog cellLo cellHi hcell
    anchor bin hlo hhi χ hχ' center E ρ hE hρ hsE hword hmean (characterPivot m r f hr)
  let L₀ := characterLiftCellBound m r f 0 cellLo
  let H₀ := characterLiftCellBound m r f (P.sup id) cellHi
  have hcell' := characterLiftCellBound_support m r f P Q R hQP cellLo cellHi hcell
  have hlo' (v : CharacterCell (n + 1)) :
      Real.exp (characterLogCenter bin.val T anchor F (true, some v) - c) ≤
        ∏ i, L₀ ⟨(true, some v), i⟩ := hlo v
  have hhi' (v : CharacterCell (n + 1)) :
      (∏ i, H₀ ⟨(true, some v), i⟩ : ℕ) ≤
        Real.exp (characterLogCenter bin.val T anchor F (true, some v) + c) := hhi v
  apply hfinish r f hrN hf hr hnb hpivot P U hP Q R hsucc
    (by simpa only [hzero] using hUT) hUR hQP hRP (by simpa only [hzero] using htop)
    hbulk hR hPrange hUrange hsmall hbig χ hχ bin.val hbinpos anchor F logX hlogX hT
    L₀ H₀ hcell' hlo' hhi' center
  have hcoef : B₁ - 1 = Aend + 2 * Bword + 2 := by linarith only [hB₁eq]
  rw [hcoef]
  exact hinit

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterUniformEndpoint.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem eventual_uniform_character_endpoint_contradiction (n N Bnb : ℕ)
    (a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε : ℝ)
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
    (hbudgetAll : 4 * Cmass * Bnb ≤ z)
    (hgapFinal : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (hentropy : (βg + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + ε) +
      (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ x, 0 ≤ (ψ x).re) (hreal : ∀ x, (ψ x).im = 0)
    (heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v)
    (hψK : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    ∀ᶠ L : ℝ in atTop, ∀ nc : ℕ, nc ≤ Bnb →
    let m := ⌊z * L⌋₊
    ∀ (r : Fin (n + 1) → ℕ) (f : ℕ) (hr : ∀ j, 0 < r j),
    (∀ j, r j ≤ N) → f ≤ N →
    1 + ((∑ j, r j) + 2 * (n + 1)) ≤ Bnb →
    Cmass * (∑ j, (r j : ℝ)) ≤ z / 4 →
    ∀ (_cell : (Σ v, Fin (characterCellSize r f v)) ≃ Fin nc)
      (logX τ bmax : ℝ) (P U T₀ : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (Q : Fin (m + 1) → Finset ℕ)
      (R : (v : CharacterCell (n + 1)) → Fin (characterCellSize r f v) → Finset ℕ),
    0 < logX → Q 0 = T₀ → (∀ i : Fin m, Q i.succ = U) →
    (∀ i, Q i ⊆ P) → (∀ v i, R v i ⊆ P) →
    a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
    (∀ v i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹) →
    (∑ p : P, (p : ℝ)⁻¹) ≤ Ctotal * L →
    (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
    (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
    Disjoint U T₀ → (∀ v i, Disjoint U (R v i)) →
    (∀ j p, p ∈ R (.inr (.inl (j, false))) ⟨0, by change 0 < 1; omega⟩ →
      (p : ℝ) ≤ Real.exp (Real.exp (γs * L))) →
    (∀ j p, p ∈ R (.inr (.inl (j, true))) ⟨0, by change 0 < 1; omega⟩ →
      Real.exp (Real.exp (νa * L)) ≤ p) →
    (m : ℝ) * bmax ≤ τ →
    (∀ p ∈ T₀, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ) →
    (∀ p ∈ U, Real.log (p : ℝ) ≤ bmax) →
    ∀ (cellLo cellHi : (Σ v, Fin (characterCellSize r f v)) → ℕ),
    (∀ v i p, p ∈ R v i → cellLo ⟨v, i⟩ ≤ p ∧ p ≤ cellHi ⟨v, i⟩) →
    ∀ (anchor : Fin (n + 1) → Bool → ℝ) (bin : Fin (⌊4 * τ⌋₊ + 1)), 0 < bin.val →
    let Δ := characterBaseGap B z m
    let T := characterPivotTarget (n + 1) bin.val (fun j => anchor j false + anchor j true)
      (fun j => characterPivotGap B z m j.val)
    let F := characterFillerTarget logX Δ bin.val T anchor
    (∀ j, T j + c ≤ Real.exp (βg * L)) →
    (∀ v, Real.exp (characterLogCenter bin.val T anchor F (true, some v) - c) ≤
      ∏ i, cellLo ⟨v, i⟩) →
    (∀ v, (∏ i, cellHi ⟨v, i⟩ : ℕ) ≤
      Real.exp (characterLogCenter bin.val T anchor F (true, some v) + c)) →
    ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
    ∀ (center : ∀ p : ℕ, ZMod p) (E : Finset ℤ) (ρ : ℝ),
    Real.sqrt (Real.exp logX) * Real.exp (-Aend * m) ≤ E.card →
    Real.exp (-Bword * m) ≤ ρ →
    (∀ x ∈ E, s ≤ (ψ ((x : ℝ) / Real.exp logX)).re) →
    (∀ x ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
      (fun _ p => χ p ((x : ZMod p) - center p))
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) bin‖) →
    (∀ x ∈ E, ∀ v i, γ ≤
      ‖∑ p : P, (primeSubsetPrior P (R v i) p : ℂ) * χ p ((x : ZMod p) - center p)‖) →
    False := by
  have hbudget (i : Fin (Bnb + 1)) : 4 * (i.val : ℝ) * Cmass ≤ z := by
    have hi : (i.val : ℝ) ≤ Bnb := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hh := mul_le_mul_of_nonneg_left hi (show 0 ≤ 4 * Cmass by positivity)
    nlinarith only [hh, hbudgetAll]
  have hall := eventually_all.mpr (fun i : Fin (Bnb + 1) =>
    eventual_character_endpoint_contradiction n N Bnb i.val
      a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε
      ha hb hz hCmass hCtotal hc hs hγ hH hα (hbudget i) hgapInitial hB hB₁ hB₁eq
      hBstrong hBpos ha1 hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudgetAll
      hgapFinal hentropy ψ hψ hreal heven hψK hsupp)
  filter_upwards [hall] with L hL nc hnc
  exact hL ⟨nc, Nat.lt_succ_of_le hnc⟩

end Ostmann

end OAI

end
