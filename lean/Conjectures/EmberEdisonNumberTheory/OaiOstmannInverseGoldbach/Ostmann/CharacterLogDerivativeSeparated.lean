import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BalancedHalfInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterAmbientPrimeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLeftGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailCharacterRotation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PositiveFourierCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityWeightedCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterNearZeroUnique
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedPairIntegral

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterBandGeometry.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

noncomputable def characterBandPoint (α β : ℝ) (q i : ℕ) : ℝ :=
  α + i * ((β - α) / q)

theorem characterBandPoint_strictMono (α β : ℝ) (q : ℕ) (hαβ : α < β) (hq : 0 < q) :
    StrictMono (characterBandPoint α β q) := by
  intro i j hij
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hijR : (i : ℝ) < j := by exact_mod_cast hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right hijR (div_pos (sub_pos.mpr hαβ) hqR)) α

theorem characterBandPoint_bounds (α β : ℝ) (q i : ℕ)
    (hαβ : α < β) (hq : 0 < q) (hi : i ≤ q) :
    α ≤ characterBandPoint α β q i ∧ characterBandPoint α β q i ≤ β := by
  have hmono := (characterBandPoint_strictMono α β q hαβ hq).monotone
  have hzero : characterBandPoint α β q 0 = α := by simp [characterBandPoint]
  have hlast : characterBandPoint α β q q = β := by
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
    unfold characterBandPoint
    field_simp
    ring
  exact ⟨by simpa only [hzero] using hmono (Nat.zero_le i),
    by simpa only [hlast] using hmono hi⟩


theorem character_three_band_margins (α β : ℝ) (q : ℕ) (hα : 0 < α) (hαβ : α < β)
    (hq : 0 < q) (i j k : Fin q) (hij : i.val + 1 < j.val) (hjk : j.val + 1 < k.val) :
    let γs := characterBandPoint α β q (i.val + 1)
    let νw := characterBandPoint α β q j.val
    let γw := characterBandPoint α β q (j.val + 1)
    let νa := characterBandPoint α β q k.val
    let βw := (γs + νw) / 2
    let βa := (γw + νa) / 2
    0 < α / 2 ∧ α / 2 < βw ∧ γs < βw ∧ βw < νw ∧
      α / 2 < βa ∧ γw < βa ∧ βa < νa ∧
      0 ≤ γw ∧ γw ≤ β + 1 ∧ νa < β + 1 := by
  intro γs νw γw νa βw βa
  have hmono := characterBandPoint_strictMono α β q hαβ hq
  have hsmall : γs < νw := hmono hij
  have hlarge : γw < νa := hmono hjk
  have hγs := (characterBandPoint_bounds α β q (i.val + 1) hαβ hq (by omega)).1
  have hγw := characterBandPoint_bounds α β q (j.val + 1) hαβ hq (by omega)
  have hνa := (characterBandPoint_bounds α β q k.val hαβ hq (by omega)).2
  dsimp only [βw, βa]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith [hγw.1],
    by linarith [hγw.2], by linarith⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterSelectedShellGeometry.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

@[simp] theorem characterBandPoint_succ (α β : ℝ) (q i : ℕ) :
    characterBandPoint α β q (i + 1) = characterBandPoint α β q i + (β - α) / q := by
  unfold characterBandPoint
  push_cast
  ring

theorem eventual_character_selected_shell_geometry (α β z : ℝ) (hα : 0 < α)
    (hαβ : α < β) (hz : 0 ≤ z) (q n : ℕ) (hq : 0 < q) (hn : 20000 ≤ n)
    (i j k : Fin q) (hij : i.val + 1 < j.val) (hjk : j.val + 1 < k.val) :
    let γs := characterBandPoint α β q (i.val + 1)
    let γw := characterBandPoint α β q (j.val + 1)
    let νa := characterBandPoint α β q k.val
    ∀ᶠ L : ℝ in atTop, ∀ us Ulate v : ℝ,
      characterBandPoint α β q i.val * L ≤ us → us + 1 ≤ γs * L →
      νa * L ≤ Ulate →
      Ulate + 5 * n ≤ characterBandPoint α β q (k.val + 1) * L →
      Ulate + (n : ℝ) / 10000 ≤ v → v + 1 ≤ Ulate + 2 * (n : ℝ) / 10000 →
      2 ≤ v ∧ us + 2 ≤ v ∧
      α * L ≤ us ∧ α * L ≤ v ∧ us ≤ β * L ∧ v ≤ β * L ∧
      α * L ≤ Ulate ∧ Ulate ≤ β * L ∧
      Ulate ≤ Real.log (characterRoundedTau n v) ∧
      Real.log (characterRoundedTau n v) ≤ Ulate + 2 * (n : ℝ) / 10000 ∧
      3 * Real.exp us + 3 * Real.exp v ≤ 4 * characterRoundedTau n v ∧
      ∀ m : ℕ, (m : ℝ) ≤ z * L → m * Real.exp (γw * L) ≤ characterRoundedTau n v := by
  intro γs γw νa
  have hmono := characterBandPoint_strictMono α β q hαβ hq
  have hgap : γs < νa := hmono (by omega)
  have hwgap : γw < νa := hmono hjk
  have hνapos : 0 < νa := hα.trans_le
    (characterBandPoint_bounds α β q k.val hαβ hq (by omega)).1
  have hUβ := (characterBandPoint_bounds α β q (k.val + 1) hαβ hq (by omega)).2
  have husα := (characterBandPoint_bounds α β q i.val hαβ hq (by omega)).1
  have hγsβ := (characterBandPoint_bounds α β q (i.val + 1) hαβ hq (by omega)).2
  have hνaα := (characterBandPoint_bounds α β q k.val hαβ hq (by omega)).1
  have hnR : (20000 : ℝ) ≤ n := by exact_mod_cast hn
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (tendsto_id.const_mul_atTop hνapos).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop (sub_pos.mpr hgap)).eventually (eventually_ge_atTop 2),
    eventual_character_top_dominates_bulk z γw νa hz hwgap] with L hL hvlarge hsep hbulk
  intro us Ulate v huslo hushi hUlo hUhi hvlo hvhi
  simp only [id_eq] at hvlarge hsep
  have hv2 : 2 ≤ v := by linarith only [hvlarge, hUlo, hvlo, hnR]
  have hUs : us + 2 ≤ v := by nlinarith only [hushi, hUlo, hvlo, hsep, hnR]
  have hUv : Ulate + 1 ≤ v := by linarith only [hvlo, hnR]
  have hdata := character_rounded_endpoint_bounds n v Ulate hv2 hUv
  have hUupper : Ulate ≤ β * L := by
    have hh := mul_le_mul_of_nonneg_right hUβ hL
    nlinarith only [hh, hUhi, hnR]
  have hvupper : v ≤ β * L := by
    have hh := mul_le_mul_of_nonneg_right hUβ hL
    nlinarith only [hh, hUhi, hvhi, hnR]
  have huslower : α * L ≤ us := (mul_le_mul_of_nonneg_right husα hL).trans huslo
  have hUlower : α * L ≤ Ulate := (mul_le_mul_of_nonneg_right hνaα hL).trans hUlo
  have hvlower : α * L ≤ v := by linarith only [hUlower, hvlo, hnR]
  have husupper : us ≤ β * L := by
    have hh := mul_le_mul_of_nonneg_right hγsβ hL
    linarith only [hh, hushi]
  have hτlo := hdata.2.2.2.2.2.1
  have hτhi := hdata.2.2.2.2.2.2.1
  refine ⟨hv2, hUs, huslower, hvlower, husupper, hvupper, hUlower, hUupper,
    hτlo, hτhi.trans (by linarith only [hvhi]),
    character_rounded_anchor_pair n v Ulate us hv2 hUv hUs, ?_⟩
  intro m hm
  have hτpos : 0 < characterRoundedTau n v := by linarith only [hdata.2.2.1]
  have hh := hbulk m (Real.log (characterRoundedTau n v)) hm (hUlo.trans hτlo)
  rwa [Real.exp_log hτpos] at hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterConcreteBandContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem PublishedProgressionInput.concrete_character_band_contradiction
    (P0 : PublishedProgressionInput)
    (hsize : PublishedSummandSizeBound) {CM : ℝ} (hM : MertensEstimate CM)
    {Aset Bset : Set ℕ} (hAset : Aset.Infinite) (hBset : Bset.Infinite)
    (hsum : EventuallyPrimeSumset Aset Bset) (N₀ : ℕ)
    (hN₀ : ∀ p, p.Prime → Disjoint (tailResidues Aset N₀ p) (negTailResidues Bset N₀ p))
    (α β c₀ δ : ℝ) (hα : 0 < α) (hαβ : α < β) (hc₀ : 0 < c₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let Ctotal := (Real.exp 1 + 1) * (β - α + 1)
    let Aend := 8 * β + 10
    let Bword := β + 1 - 2 * Real.log δ
    let B₁ := Aend + 2 * Bword + 3
    let Cdy := β + Real.log ((Real.log 2)⁻¹ + 1)
    let Cfinal := β + 1 + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + 1
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (q n : ℕ), 0 < q → 20000 ≤ n + 1 →
      C₀ ≤ Real.exp (((n + 1 : ℕ) : ℝ) / 10000) →
      ∀ (i j k : Fin q), i.val + 1 < j.val → j.val + 1 < k.val →
      ∀ (a z B : ℝ), 0 < a → a ≤ 1 → 1 < z → 1 ≤ B → 2 * B₁ + 5 ≤ B →
      2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
        (Aend + 2 * Bword + 1) + 2) ≤ B →
      2 * B₁ + (Cdy / a + max (Real.log 3) 0 + 1) + Real.log 2 + 6 ≤ B + 20 * Real.log a →
      Cfinal + (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1 →
      4 * (β + 1) * (characterTargetLabelBound c₀ δ (n + 1) + (n + 2) + (n + 2) : ℕ) ≤ z →
      ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L) →
      let γs := characterBandPoint α β q (i.val + 1)
      let νw := characterBandPoint α β q j.val
      let γw := characterBandPoint α β q (j.val + 1)
      let νa := characterBandPoint α β q k.val
      a * L ≤ weightedIntervalMass P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
        (νw * L) (γw * L) →
      ∀ us Ulate v : ℝ, characterBandPoint α β q i.val * L ≤ us → us + 1 ≤ γs * L →
      νa * L ≤ Ulate → Ulate + 5 * (n + 1) ≤ characterBandPoint α β q (k.val + 1) * L →
      Ulate + ((n + 1 : ℕ) : ℝ) / 10000 ≤ v → v + 1 ≤ Ulate + 2 * ((n + 1 : ℕ) : ℝ) / 10000 →
      c₀ ≤ ∑ p ∈ loglogShell P us, (p : ℝ)⁻¹ → c₀ ≤ ∑ p ∈ loglogShell P v, (p : ℝ)⁻¹ →
      (∀ x y : ℝ, Ulate ≤ x → y ≤ Ulate + 5 * (n + 1) →
        ((n + 1 : ℕ) : ℝ) / 10000 ≤ y - x →
        ∃ t : ℕ, x ≤ Ulate + t ∧ Ulate + t + 1 ≤ y ∧
          c₀ ≤ ∑ p ∈ loglogShell P (Ulate + t), (p : ℝ)⁻¹) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (center : ∀ p : ℕ, ZMod p) (ζ : ℂ), ‖ζ‖ = 1 →
      (∀ p ∈ P, 2 * δ ≤ residueTestMean (tailSupport Aset N₀ p)
        (realTranslatedCharacterTest χ center ζ p)) → False := by
  intro Ctotal Aend Bword B₁ Cdy Cfinal
  obtain ⟨s, ψ, hs, hconj, hψ, hlower, hsupp, heven⟩ := exists_positive_even_fourier_cutoff
  have hreal (x) : (ψ x).im = 0 := by
    have hh := congrArg Complex.im (hconj x)
    simp only [Complex.conj_im] at hh
    linarith only [hh]
  let Kψ := SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ))
  have hψK : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp Kψ := by
    have hh := Real.add_one_le_exp Kψ
    linarith only [hh]
  obtain ⟨C₀, hC₀, htail⟩ := P0.eventual_tail_character_shell_contradiction
    hsize hM.lower hAset hBset hsum N₀ hN₀ c₀ δ hc₀ hδ hδ1
  refine ⟨C₀, hC₀, ?_⟩
  intro q n hq hn hC₀n i j k hij hjk a z B ha ha1 hz hB hstrong hrepeat hanchor hentropy hbudget
  let γs := characterBandPoint α β q (i.val + 1)
  let νw := characterBandPoint α β q j.val
  let γw := characterBandPoint α β q (j.val + 1)
  let νa := characterBandPoint α β q k.val
  let βw := (γs + νw) / 2
  let βa := (γw + νa) / 2
  have hmargins := character_three_band_margins α β q hα hαβ hq i j k hij hjk
  rcases hmargins with ⟨hαhalf, hαw, hsw, hβw, hαa, hwa, hβa, hγw0, hγwg, hνag⟩
  have hγwβ := (characterBandPoint_bounds α β q (j.val + 1) hαβ hq (by omega)).2
  have hβ : 0 < β := hα.trans hαβ
  have hword : 0 ≤ Bword := by
    have hh := Real.log_nonpos hδ.le hδ1
    dsimp only [Bword]
    linarith only [hh, hβ]
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, Aend]; linarith only [hword, hβ]
  have hCtotal : 0 ≤ Ctotal := by dsimp [Ctotal]; positivity
  have hcover : 1 ≤ characterCellCoveringError c₀ δ (n + 1) :=
    (characterCellCoveringError_gt_one c₀ δ (n + 1) hc₀ hδ).le
  have hfinal : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + 1) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a := by
    have hh := div_le_div_of_nonneg_right
      (show γw + Real.log ((Real.log 2)⁻¹ + 1) ≤ Cdy by dsimp [Cdy]; linarith only [hγwβ]) ha.le
    linarith only [hh, hanchor]
  have hcut := htail n hn hC₀n a c₀ z (β + 1) Ctotal Aend Bword B B₁
    (characterCellCoveringError c₀ δ (n + 1)) s (δ / 2) 9 (α / 2) Kψ
    (β + 1) βw γs βa γw νw νa 1 β (β + 1) (3 * β + 1)
    ha hc₀ hz (by linarith only [hβ]) hCtotal hcover hs (by positivity) (by norm_num)
    (by positivity) hrepeat (by linarith only [hB]) hB₁ rfl hstrong hB ha1
    (by linarith only [hβ]) hγw0 hαw hsw hαa hwa hγwg hβw hβa (by norm_num)
    hbudget hfinal hentropy hβ.le (lt_add_one β) le_rfl le_rfl (by linarith only [hβ])
    (by change 3 * β + 1 + (β + 1) + 4 * (β + 1) + 4 ≤ 8 * β + 10; linarith only [])
    le_rfl le_rfl le_rfl le_rfl
    ψ hψ hreal heven hψK (by simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using hsupp) hlower
  have hgeom := eventual_character_selected_shell_geometry α β z hα hαβ (by linarith only [hz])
    q (n + 1) hq hn i j k hij hjk
  filter_upwards [hcut, hgeom, eventual_character_prime_total hM α β hα hαβ,
    eventual_character_index_cutoff β hβ (n + 1), eventually_ge_atTop (0 : ℝ)]
    with L hcut hgeom htotal hindex hL
  intro P hP hrange γs' νw' γw' νa' hbulk us Ulate v huslo hushi hUlo hUhi hvlo hvhi hsmallmass htopmass
    hrich χ hχ center ζ hζ href
  let m := ⌊z * L⌋₊
  let U : Finset ℕ := P.filter (fun p : ℕ => νw * L < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ γw * L)
  let T₀ := loglogShell P v
  let Q : Fin (m + 1) → Finset ℕ := Fin.cases T₀ (fun _ => U)
  let τ := characterRoundedTau (n + 1) v
  have hg := hgeom us Ulate v huslo hushi hUlo (by simpa only [Nat.cast_add, Nat.cast_one] using hUhi) hvlo hvhi
  rcases hg with ⟨hv2, husv, hαus, hαv, hβus, hβv, hαU, hβU, hUτ, hτU, hpair, hwordsize⟩
  have hround := character_rounded_endpoint_bounds (n + 1) v Ulate hv2 (by
    have hnR : (20000 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hn
    linarith only [hvlo, hnR])
  have hτpos : 0 < τ := by linarith only [hround.2.2.1]
  have hUP : U ⊆ P := Finset.filter_subset _ _
  have hTP : T₀ ⊆ P := Finset.filter_subset _ _
  have hUrange : ∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (γw * L)) := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    exact ⟨prime_of_loglog_lower p (hP p hh.1) _ hh.2.1.le,
      prime_of_loglog_upper p (hP p hh.1) _ hh.2.2⟩
  have hUlog : ∀ p ∈ U, νw * L < Real.log (Real.log (p : ℝ)) ∧
      Real.log (Real.log (p : ℝ)) ≤ γw * L := fun _ hp => (Finset.mem_filter.mp hp).2
  have hUT : Disjoint U T₀ := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    have hu := (hUlog p hp).2
    have hv := (Finset.mem_filter.mp ht).2.1
    have hgap := (characterBandPoint_strictMono α β q hαβ hq hjk).le
    have hh := mul_le_mul_of_nonneg_right hgap hL
    linarith only [hu, hv, hh, hUlo, hvlo, Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hQsub (i : Fin (m + 1)) : Q i ⊆ P := by exact Fin.cases hTP (fun _ => hUP) i
  have hbulklog (p : ℕ) (hp : p ∈ U) : Real.log (p : ℝ) ≤ Real.exp (γw * L) :=
    (Real.log_le_iff_le_exp (Real.log_pos (by exact_mod_cast (hP p (hUP hp)).one_lt))).mp (hUlog p hp).2
  let u : Fin (n + 1) × Bool → ℝ := fun j => if j.2 then v else us
  refine hcut Ulate τ (Real.exp (γw * L)) P U T₀ hP Q (characterIndexCutoff β L)
    (by nlinarith only [hαU, mul_nonneg hα.le hL])
    hβU hUτ hτU
    hτpos hround.2.2.1 rfl (fun _ => rfl) hQsub hbulk htopmass (htotal P hP hrange)
    (character_ambient_prime_ranges α β L hα hL P hP hrange) hUrange hUT
    (hwordsize _ (Nat.floor_le (by positivity)))
    (character_rounded_top_shell (n + 1) v Ulate hv2 (by
      have hnR : (20000 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hn
      linarith only [hvlo, hnR]) P hP) hbulklog
    (νw * L) (γw * L) hUlog (by
      have hh := mul_le_mul_of_nonneg_right (characterBandPoint_strictMono α β q hαβ hq hjk).le hL
      exact hh.trans hUlo)
    hindex.2 hindex.1 (fun p hp => primeLogIndex_le_characterIndexCutoff β L p (hP p hp) (hrange p hp).2)
    hrich u ?_ ?_ ?_ ?_ ?_ ?_ χ hχ center ζ hζ
    (characterRoundedEndpoint (n + 1) v) hround.2.1 href
  · rintro ⟨j, b⟩
    cases b <;> simp only [u, Bool.false_eq_true, ↓reduceIte]
    · constructor
      · nlinarith only [hαus, mul_nonneg hα.le hL]
      · exact hβus
    · constructor
      · nlinarith only [hαv, mul_nonneg hα.le hL]
      · exact hβv
  · rintro ⟨j, b⟩
    cases b
    · left
      change us + 1 ≤ νw * L
      exact hushi.trans (mul_le_mul_of_nonneg_right
        (characterBandPoint_strictMono α β q hαβ hq hij).le hL)
    · right
      change γw * L ≤ v
      have hh := mul_le_mul_of_nonneg_right (characterBandPoint_strictMono α β q hαβ hq hjk).le hL
      nlinarith only [hh, hUlo, hvlo, Nat.cast_nonneg (α := ℝ) (n + 1)]
  · exact fun _ => hushi
  · intro j
    change νa * L ≤ v
    nlinarith only [hUlo, hvlo, Nat.cast_nonneg (α := ℝ) (n + 1)]
  · exact fun _ => hpair
  · rintro ⟨j, b⟩
    cases b
    · exact hsmallmass
    · exact htopmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLogarithmicSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_logDeriv_logarithmic_separation : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ) (δ : ℝ),
      1 / 2 ≤ s.re → s.re ≤ 2 → 0 < δ →
      (∀ i : ℕ, δ ≤ ‖s - (actualCharacterZeros χ).zeros i‖) →
      ‖logDeriv χ.L s‖ ≤
        C * (Real.log χ.modulus + Real.log (|s.im| + 2) + 1) * (1 + δ⁻¹) := by
  obtain ⟨C0, hC0, hright⟩ := character_logDeriv_right_uniform_bound
  obtain ⟨B0, hB0, hzeros⟩ := exists_character_zero_sum_log_bound
  obtain ⟨B1, hB1, hgamma⟩ := characterGamma_logarithmic_half_strip
  obtain ⟨B2, hB2, hinv⟩ := characterGammaInverse_logarithmic_half_strip
  let D := C0 + B0 + B1 + B2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨5 * D, by positivity, ?_⟩
  intro χ s δ hs hs2 hδ hsep
  let w : ℂ := 2 + (s.im : ℂ) * I
  have hw : w.re = 2 := by simp [w]
  have hwi : w.im = s.im := by simp [w]
  have hshift : ‖w - s‖ ≤ 2 := by
    have he : w - s = ((2 - s.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [w]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hdiff := completed_logDeriv_difference_bound χ s w 2 δ
    (by norm_num) hδ hw hshift hsep
  have hcne : χ.completed s ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := actualCharacterZeros_complete χ s ((χ.completed_zero_iff s).mp hz)
    have hh := hsep i
    rw [hi, sub_self, norm_zero] at hh
    linarith
  have hL : χ.L s ≠ 0 := by
    rw [χ.L_eq_completed_mul_all]
    exact mul_ne_zero hcne (χ.gammaInverse_ne_zero s (by linarith))
  have hcw := χ.completed_logDeriv_eq_add w (by linarith)
  have hls := χ.logDeriv_L_eq_completed_add s hL
  have hzsum := hzeros χ w (by linarith) (by linarith)
  have hr := hright χ w hw.ge
  have hgw := hgamma χ w (by linarith) (by linarith)
  have hgs := hinv χ s hs hs2
  rw [hwi] at hzsum hgw
  have hz : characterRealZeroSum χ w ≤
      C0 + (1 / 2) * Real.log χ.modulus + B0 * Real.log (|s.im| + 2) := by
    have hh := (Complex.re_le_norm (logDeriv χ.L w)).trans hr
    linarith
  have hbound : ‖logDeriv χ.L s‖ ≤
      (2 * (1 + 2 / δ)) *
        (C0 + (1 / 2) * Real.log χ.modulus + B0 * Real.log (|s.im| + 2)) +
          C0 + (B1 + B2) * Real.log (|s.im| + 2) := by
    have hc := norm_le_norm_sub_add (logDeriv χ.completed s) (logDeriv χ.completed w)
    have hwbound : ‖logDeriv χ.completed w‖ ≤ C0 + B1 * Real.log (|s.im| + 2) := by
      rw [hcw]
      exact (norm_add_le _ _).trans (add_le_add hr hgw)
    have hsbound : ‖logDeriv χ.L s‖ ≤ ‖logDeriv χ.completed s‖ +
        ‖logDeriv χ.gammaInverse s‖ := by rw [hls]; exact norm_add_le _ _
    have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left hz (by positivity))
    linarith
  let H := Real.log (|s.im| + 2)
  let L := Real.log χ.modulus + H + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have hH : 0 ≤ H := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hD0 : C0 ≤ D := by dsimp [D]; linarith
  have hDhalf : 1 / 2 ≤ D := by dsimp [D]; linarith
  have hDB0 : B0 ≤ D := by dsimp [D]; linarith
  have hDB12 : B1 + B2 ≤ D := by dsimp [D]; linarith
  have hbase : C0 + (1 / 2) * Real.log χ.modulus + B0 * H ≤ D * L := by
    have h1 := mul_le_mul_of_nonneg_right hDhalf hq
    have h2 := mul_le_mul_of_nonneg_right hDB0 hH
    dsimp [L]
    nlinarith
  have hrest : C0 + (B1 + B2) * H ≤ D * L := by
    have hh := mul_le_mul_of_nonneg_right hDB12 hH
    have hnon := mul_nonneg hD.le hq
    dsimp [L]
    nlinarith
  have hcost : 2 * (1 + 2 / δ) ≤ 4 * (1 + δ⁻¹) := by
    simp only [div_eq_mul_inv]
    linarith
  have hrest' : D * L ≤ D * L * (1 + δ⁻¹) := by
    have hh := mul_nonneg (mul_nonneg hD.le hLpos.le) (inv_nonneg.mpr hδ.le)
    nlinarith
  calc
    _ ≤ (2 * (1 + 2 / δ)) * (C0 + (1 / 2) * Real.log χ.modulus + B0 * H) +
        (C0 + (B1 + B2) * H) := by simpa only [H, add_assoc] using hbound
    _ ≤ (2 * (1 + 2 / δ)) * (D * L) + D * L :=
      (add_le_add) (mul_le_mul_of_nonneg_left hbase (by positivity)) hrest
    _ ≤ (4 * (1 + δ⁻¹)) * (D * L) + D * L * (1 + δ⁻¹) :=
      (add_le_add) (mul_le_mul_of_nonneg_right hcost (by positivity)) hrest'
    _ = _ := by dsimp [L, H]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterBandSelection.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem exists_character_band_selection {C : ℝ} (hM : MertensEstimate C)
    (α β c : ℝ) (hα : 0 < α) (hαβ : α < β) (hc : 0 < c) :
    ∃ q : ℕ, 0 < q ∧ ∃ H : ℕ, ∀ K : ℕ, 1 ≤ K →
      4 ≤ (1 / 10000 : ℝ) * K →
      64 * (Real.exp 1 + 1) ≤ (c / (2 * (β - α))) * (1 / 10000 : ℝ) * K →
      ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      c * L ≤ weightedIntervalMass P (fun p => Real.log (Real.log p))
        (fun p => (p : ℝ)⁻¹) (α * L) (β * L) →
      let width := ((β - α) / q) * L
      ∃ i j k : Fin q, i.val + 1 < j.val ∧ j.val + 1 < k.val ∧
        c * L / (2 * q) ≤ weightedIntervalMass P (fun p => Real.log (Real.log p))
          (fun p => (p : ℝ)⁻¹) (characterBandPoint α β q j.val * L)
          (characterBandPoint α β q j.val * L + width) ∧
        ∃ us : ℝ, characterBandPoint α β q i.val * L ≤ us ∧
          us + 1 ≤ characterBandPoint α β q i.val * L + width ∧
          c / (32 * (β - α)) ≤ ∑ p ∈ loglogShell P us, (p : ℝ)⁻¹ ∧
        ∃ h : ℕ, h ≤ H ∧ ∃ U : ℝ,
          characterBandPoint α β q k.val * L ≤ U ∧
          U + 5 * (K * 200000 ^ h : ℕ) ≤ characterBandPoint α β q k.val * L + width ∧
          ∀ u v : ℝ, U ≤ u → v ≤ U + 5 * (K * 200000 ^ h : ℕ) →
            ((K * 200000 ^ h : ℕ) : ℝ) / 10000 ≤ v - u →
            ∃ t : ℕ, u ≤ U + t ∧ U + t + 1 ≤ v ∧
              c / (32 * (β - α)) ≤ ∑ p ∈ loglogShell P (U + t), (p : ℝ)⁻¹ := by
  obtain ⟨q, hq, hbands⟩ := exists_three_prime_bands hM α β c hα hαβ hc
  let d := c / (2 * (β - α))
  have hd : 0 < d := by dsimp [d]; positivity
  let A := Real.exp 1 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨H, hr⟩ := exists_rich_prime_grid_block hM 200000 (by norm_num)
    d (1 / 10000) hd (by norm_num) (by norm_num)
  refine ⟨q, hq, H, ?_⟩
  intro K hK hKε hKA
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hw : 0 < (β - α) / q := div_pos (sub_pos.mpr hαβ) hqR
  have hwidth := tendsto_id.const_mul_atTop hw
  have hstart := tendsto_id.const_mul_atTop hα
  filter_upwards [hbands, eventually_gt_atTop (0 : ℝ),
    hstart.eventually (eventually_ge_atTop (max C 0)),
    hwidth.eventually (eventually_ge_atTop 4),
    hwidth.eventually (eventually_ge_atTop (8 * A / d)),
    hwidth.eventually (eventually_gt_atTop (2 * A * (5 * K * (200000 : ℝ) ^ H + 1) / d))]
    with L hbands hL hstart hwidth4 hwidthmass hwidthlarge
  intro P hP hmass width
  obtain ⟨i, j, k, hij, hjk, hm⟩ := hbands P hP hmass
  have hwidth4' : 4 ≤ width := hwidth4
  have hwidth0 : 0 ≤ width := le_trans (by norm_num) hwidth4
  have hwidthmass' : 8 * A ≤ d * width := by
    have hh := (div_le_iff₀ hd).mp hwidthmass
    exact hh.trans_eq (mul_comm _ _)
  have hlarge : 2 * A * (5 * K * (200000 : ℝ) ^ H + 1) < d * width := by
    have hh := (div_lt_iff₀ hd).mp hwidthlarge
    exact hh.trans_eq (mul_comm _ _)
  have he : d * width = c * L / (2 * q) := by
    dsimp [d, width]
    field_simp [ne_of_gt (sub_pos.mpr hαβ), ne_of_gt hqR]
  have hcell (t : Fin q) (ht : t ∈ ({i, j, k} : Finset (Fin q))) :
      d * width ≤ weightedIntervalMass P (fun p => Real.log (Real.log p))
        (fun p => (p : ℝ)⁻¹) (characterBandPoint α β q t.val * L)
          (characterBandPoint α β q t.val * L + width) := by
    rw [he]
    convert hm t ht using 2 <;> dsimp [characterBandPoint, width] <;> ring
  have hbase (t : Fin q) : max C 0 ≤ characterBandPoint α β q t.val * L := by
    exact hstart.trans (mul_le_mul_of_nonneg_right
      (characterBandPoint_bounds α β q t.val hαβ hq (by omega)).1 hL.le)
  let ai := characterBandPoint α β q i.val * L
  let ak := characterBandPoint α β q k.val * L
  let φ := weightedCDF P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
  have hmono : Monotone φ := weightedCDF_mono _ _ _ (by intros; positivity)
  have hsmall : d * width ≤ φ (ai + width) - φ ai := by
    rw [weightedCDF_sub _ _ _ ai (ai + width) (by linarith only [hwidth0])]
    exact hcell i (by simp)
  obtain ⟨s, hslo, hshi, hsmass⟩ := exists_rich_grid_shell φ hmono ai A d ai (ai + width)
    hA hd.le le_rfl (by linarith only [hwidth4']) (by linarith only [hwidthmass'])
    (fun a ha => by
      rw [weightedCDF_sub _ _ _ a (a + 1) (by linarith)]
      exact prime_loglog_unit_mass_upper hM P hP a ((hbase i).trans ha))
    (by simpa only [add_sub_cancel_left] using hsmall)
  obtain ⟨h, U, hh, hUlo, hUhi, hrich⟩ := hr K hK hKε hKA P hP ak width (hbase k)
    hwidth0 hlarge (hcell k (by simp))
  have hcost : c / (32 * (β - α)) = d / 16 := by
    dsimp [d]
    field_simp [ne_of_gt (sub_pos.mpr hαβ)]
    ring
  refine ⟨i, j, k, hij, hjk, ?_, ai + s, hslo, hshi, ?_, h, hh, U, hUlo, ?_, ?_⟩
  · rw [← he]
    exact hcell j (by simp)
  · rw [weightedCDF_sub _ _ _ (ai + s) (ai + s + 1) (by linarith)] at hsmass
    rw [hcost]
    exact (by linarith only [hd] : d / 16 ≤ d / 2).trans hsmass
  · simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hUhi
  · intro u v hu hv hlen
    obtain ⟨t, htlo, hthi, htmass⟩ := hrich u v hu
      (by simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hv)
      (by
        convert hlen using 1
        push_cast
        ring)
    refine ⟨t, htlo, hthi, ?_⟩
    rw [hcost]
    exact htmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterPositiveMassExclusion.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem PublishedProgressionInput.eventual_positive_character_mass_exclusion
    (P0 : PublishedProgressionInput)
    (hsize : PublishedSummandSizeBound) {CM : ℝ} (hM : MertensEstimate CM)
    {Aset Bset : Set ℕ} (hAset : Aset.Infinite) (hBset : Bset.Infinite)
    (hsum : EventuallyPrimeSumset Aset Bset) (N₀ : ℕ)
    (hN₀ : ∀ p, p.Prime → Disjoint (tailResidues Aset N₀ p) (negTailResidues Bset N₀ p))
    (α β c δ : ℝ) (hα : 0 < α) (hαβ : α < β) (hc : 0 < c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L) →
      c * L ≤ ∑ p ∈ P, (p : ℝ)⁻¹ →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (center : ∀ p : ℕ, ZMod p) (ζ : ℂ), ‖ζ‖ = 1 →
      (∀ p ∈ P, 2 * δ ≤ residueTestMean (tailSupport Aset N₀ p)
        (realTranslatedCharacterTest χ center ζ p)) → False := by
  classical
  obtain ⟨q, hq, H, hselect⟩ := exists_character_band_selection hM α β c hα hαβ hc
  let c₀ := c / (32 * (β - α))
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let a := min (c / (2 * q)) 1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha1 : a ≤ 1 := min_le_right _ _
  obtain ⟨C₀, hC₀, hconcrete⟩ := P0.concrete_character_band_contradiction
    hsize hM hAset hBset hsum N₀ hN₀ α β c₀ δ hα hαβ hc₀ hδ hδ1
  obtain ⟨Kmin, hKmin⟩ := exists_nat_ge
    (max 40000 (64 * (Real.exp 1 + 1) * 10000 / (c / (2 * (β - α)))))
  have hdensity : 0 < c / (2 * (β - α)) := by positivity
  have hβ : 0 < β := hα.trans hαβ
  obtain ⟨_, _, B, hB, hstrong, hrepeat, hanchor, K, hKminK, hKlarge, hdepth⟩ :=
    exists_character_fixed_parameters a β c₀ δ ((Real.exp 1 + 1) * (β - α + 1)) C₀
      hβ hc₀ hδ hδ1 hC₀ Kmin
  have hKminR : (Kmin : ℝ) ≤ K := by exact_mod_cast hKminK
  have hK40000 : (40000 : ℝ) ≤ K := (le_max_left _ _).trans (hKmin.trans hKminR)
  have hKε : 4 ≤ (1 / 10000 : ℝ) * K := by linarith only [hK40000]
  have hKmass : 64 * (Real.exp 1 + 1) ≤ (c / (2 * (β - α))) * (1 / 10000 : ℝ) * K := by
    have hh := (le_max_right _ _).trans (hKmin.trans hKminR)
    have hh' := (div_le_iff₀ hdensity).mp hh
    nlinarith only [hh']
  let Triple := {t : Fin q × Fin q × Fin q // t.1.val + 1 < t.2.1.val ∧ t.2.1.val + 1 < t.2.2.val}
  have hfinite (h : Fin (H + 1)) (t : Triple) := by
    let d := K * 200000 ^ h.val
    have hKd : K ≤ d := Nat.le_mul_of_pos_right K (pow_pos (by decide) _)
    have hd1 : 1 ≤ d := by omega
    have hdn : d - 1 + 1 = d := Nat.sub_add_cancel hd1
    obtain ⟨hz, hC, hentropy, hbudget⟩ := hdepth d hKd
    have hdlarge : 20000 ≤ d - 1 + 1 := by omega
    exact hconcrete q (d - 1) hq hdlarge (by simpa only [hdn] using hC)
      t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2
      a (cellRoleScale d) B ha ha1 hz hB hstrong hrepeat hanchor hentropy
      (by simpa only [hdn, show d - 1 + 2 = d + 1 by omega] using hbudget)
  have hall := eventually_all.mpr (fun h : Fin (H + 1) =>
    eventually_all.mpr (fun t : Triple => hfinite h t))
  filter_upwards [hall, hselect K (by omega) hKε hKmass, eventually_ge_atTop (0 : ℝ)]
    with L hall hselect hL
  intro P hP hrange hmass χ hχ center ζ hζ href
  have hmass' : c * L ≤ weightedIntervalMass P (fun p => Real.log (Real.log p))
      (fun p => (p : ℝ)⁻¹) (α * L) (β * L) := by
    convert hmass using 1
    unfold weightedIntervalMass
    rw [Finset.filter_eq_self.mpr hrange]
  obtain ⟨i, j, k, hij, hjk, hbulk, us, huslo, hushi, hsmall, h, hh, U, hUlo, hUhi, hrich⟩ :=
    hselect P hP hmass'
  let d := K * 200000 ^ h
  have hd1 : 1 ≤ d := by
    have hKd : K ≤ d := Nat.le_mul_of_pos_right K (pow_pos (by decide) _)
    omega
  have hdn : d - 1 + 1 = d := Nat.sub_add_cancel hd1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  obtain ⟨v, hvlo, hvhi, hvmass⟩ := hrich
    (U + (d : ℝ) / 10000) (U + 2 * (d : ℝ) / 10000)
    (by linarith only [hdpos]) (by linarith only [hdpos]) (by linarith only [])
  have hpoint (x : ℕ) : characterBandPoint α β q x * L + ((β - α) / q) * L =
      characterBandPoint α β q (x + 1) * L := by
    rw [characterBandPoint_succ]
    ring
  have hbulk' : a * L ≤ weightedIntervalMass P (fun p => Real.log (Real.log p))
      (fun p => (p : ℝ)⁻¹) (characterBandPoint α β q j.val * L)
        (characterBandPoint α β q (j.val + 1) * L) := by
    have hle := mul_le_mul_of_nonneg_right (min_le_left (c / (2 * q)) 1) hL
    have he : c / (2 * q) * L = c * L / (2 * q) := by ring
    rw [he] at hle
    exact hle.trans (by simpa only [hpoint] using hbulk)
  have hcut := hall ⟨h, by omega⟩ ⟨(i, j, k), hij, hjk⟩
  dsimp only [hfinite] at hcut
  have hdnK : K * 200000 ^ h - 1 + 1 = K * 200000 ^ h := hdn
  have hcastK : ((K * 200000 ^ h - 1 : ℕ) : ℝ) + 1 = (K * 200000 ^ h : ℕ) := by
    exact_mod_cast hdnK
  simp only [hdnK, hcastK] at hcut
  refine hcut P hP hrange hbulk' us U (U + v) huslo ?_ hUlo ?_ hvlo hvhi hsmall hvmass
    hrich χ hχ center ζ hζ href
  · simpa only [hpoint] using hushi
  · simpa only [hpoint] using hUhi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterHigherBias.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def translatedResidueCharacterMean (A : Set ℕ) (N p : ℕ)
    (χ : DirichletCharacter ℂ p) (t : ZMod p) : ℂ :=
  (∑ r ∈ tailSupport A N p, χ ((r : ZMod p) - t)) / ((tailSupport A N p).card : ℂ)

theorem translatedResidueCharacterMean_norm_le_one (A : Set ℕ) (N p : ℕ)
    (χ : DirichletCharacter ℂ p) (t : ZMod p) :
    ‖translatedResidueCharacterMean A N p χ t‖ ≤ 1 := by
  unfold translatedResidueCharacterMean
  rw [norm_div, Complex.norm_natCast]
  have hs : ‖∑ r ∈ tailSupport A N p, χ ((r : ZMod p) - t)‖ ≤ (tailSupport A N p).card := by
    calc
      _ ≤ ∑ r ∈ tailSupport A N p, ‖χ ((r : ZMod p) - t)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ tailSupport A N p, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => χ.norm_le_one _)
      _ = _ := by simp
  exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans (div_self_le_one _)

noncomputable def higherCharacterBias (A : Set ℕ) (N p : ℕ) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ χ : DirichletCharacter ℂ p, χ ^ 2 ≠ 1 ∧
    ∃ t : ZMod p, r = ‖translatedResidueCharacterMean A N p χ t‖})

theorem higherCharacterBias_nonneg (A : Set ℕ) (N p : ℕ) : 0 ≤ higherCharacterBias A N p := by
  apply le_csSup _ (Set.mem_insert 0 _)
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨χ, _, t, rfl⟩)
  · norm_num
  · exact translatedResidueCharacterMean_norm_le_one A N p χ t

theorem higherCharacterBias_le_one (A : Set ℕ) (N p : ℕ) : higherCharacterBias A N p ≤ 1 := by
  apply csSup_le (Set.insert_nonempty 0 _)
  rintro r (rfl | ⟨χ, _, t, rfl⟩)
  · norm_num
  · exact translatedResidueCharacterMean_norm_le_one A N p χ t

theorem higherCharacterBias_witness (A : Set ℕ) (N p : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : δ < higherCharacterBias A N p) :
    ∃ χ : DirichletCharacter ℂ p, χ ^ 2 ≠ 1 ∧
      ∃ t : ZMod p, δ < ‖translatedResidueCharacterMean A N p χ t‖ := by
  obtain ⟨r, hr, hδr⟩ := exists_lt_of_lt_csSup (Set.insert_nonempty 0 _) h
  rcases hr with rfl | ⟨χ, hχ, t, rfl⟩
  · exact (not_lt_of_ge hδ hδr).elim
  · exact ⟨χ, hχ, t, hδr⟩

theorem PublishedProgressionInput.eventual_large_character_bias_mass
    (P0 : PublishedProgressionInput)
    (hsize : PublishedSummandSizeBound) {CM : ℝ} (hM : MertensEstimate CM)
    {Aset Bset : Set ℕ} (hAset : Aset.Infinite) (hBset : Bset.Infinite)
    (hsum : EventuallyPrimeSumset Aset Bset) (N₀ : ℕ)
    (hN₀ : ∀ p, p.Prime → Disjoint (tailResidues Aset N₀ p) (negTailResidues Bset N₀ p))
    (α β c δ : ℝ) (hα : 0 < α) (hαβ : α < β) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L) →
      (∀ p ∈ P, δ < higherCharacterBias Aset N₀ p) →
      (∑ p ∈ P, (p : ℝ)⁻¹) < c * L := by
  classical
  let ε := min (δ / 4) 1
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεδ : 2 * ε ≤ δ / 2 := by
    have hh := min_le_left (δ / 4) (1 : ℝ)
    change 2 * min (δ / 4) 1 ≤ δ / 2
    linarith only [hh]
  have hcut := P0.eventual_positive_character_mass_exclusion hsize hM hAset hBset hsum N₀ hN₀
    α β (c / 4) ε hα hαβ (by positivity) hε hε1
  filter_upwards [hcut] with L hcut P hP hrange hbias
  by_contra hm
  have hmass : c * L ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := le_of_not_gt hm
  have hchoice : ∀ p : ℕ, ∃ χ : DirichletCharacter ℂ p, ∃ t : ZMod p,
      p ∈ P → χ ^ 2 ≠ 1 ∧ δ < ‖translatedResidueCharacterMean Aset N₀ p χ t‖ := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨χ, hχ, t, ht⟩ := higherCharacterBias_witness Aset N₀ p hδ.le (hbias p hp)
      exact ⟨χ, t, fun _ => ⟨hχ, ht⟩⟩
    · exact ⟨1, 0, fun hh => (hp hh).elim⟩
  choose χ center hchoice using hchoice
  obtain ⟨ζ, E, hζ, hEP, hEmass, href⟩ := common_positive_tail_character_rotation Aset N₀ P χ center δ
    (fun p hp => (hchoice p hp).2.le)
  apply hcut E (fun p hp => hP p (hEP hp)) (fun p hp => hrange p (hEP hp))
    (by nlinarith only [hmass, hEmass]) χ (fun p hp => (hchoice p (hEP hp)).1) center ζ hζ
  exact fun p hp => hεδ.trans (href p hp)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/HigherCharacterDecorrelation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators Topology

noncomputable def closedLogLogPrimeBand (α β L : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊Real.exp (Real.exp (β * L))⌋₊).filter
    (fun p => α * L ≤ Real.log (Real.log (p : ℝ)))

theorem mem_closedLogLogPrimeBand_iff (α β L : ℝ) (p : ℕ) :
    p ∈ closedLogLogPrimeBand α β L ↔ p.Prime ∧
      α * L ≤ Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L := by
  simp only [closedLogLogPrimeBand, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hp, hprime⟩, hlo⟩
    refine ⟨hprime, hlo, ?_⟩
    have hpp : (p : ℝ) ≤ Real.exp (Real.exp (β * L)) :=
      (by exact_mod_cast hp : (p : ℝ) ≤ ⌊Real.exp (Real.exp (β * L))⌋₊).trans
        (Nat.floor_le (Real.exp_nonneg _))
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hprime.one_lt
    apply (Real.log_le_iff_le_exp (Real.log_pos hp1)).mpr
    exact (Real.log_le_iff_le_exp hp0).mpr hpp
  · rintro ⟨hprime, hlo, hhi⟩
    exact ⟨⟨Nat.le_floor (prime_of_loglog_upper p hprime _ hhi), hprime⟩, hlo⟩

noncomputable def higherCharacterBandMass (A : Set ℕ) (N : ℕ) (α β L : ℝ) : ℝ :=
  ∑ p ∈ closedLogLogPrimeBand α β L, (p : ℝ)⁻¹ * higherCharacterBias A N p

theorem PublishedProgressionInput.eventual_higher_character_mass_bound
    (P0 : PublishedProgressionInput)
    (hsize : PublishedSummandSizeBound) {CM : ℝ} (hM : MertensEstimate CM)
    {Aset Bset : Set ℕ} (hAset : Aset.Infinite) (hBset : Bset.Infinite)
    (hsum : EventuallyPrimeSumset Aset Bset) (N₀ : ℕ)
    (hN₀ : ∀ p, p.Prime → Disjoint (tailResidues Aset N₀ p) (negTailResidues Bset N₀ p))
    (α β ε : ℝ) (hα : 0 < α) (hαβ : α < β) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L ≤ Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L) →
      (∑ p ∈ P, (p : ℝ)⁻¹ * higherCharacterBias Aset N₀ p) ≤ ε * L := by
  classical
  let C := (Real.exp 1 + 1) * (β - α / 2 + 1)
  have hαhalf : 0 < α / 2 := by positivity
  have hhalfβ : α / 2 < β := by linarith only [hα, hαβ]
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := ε / (2 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hexc := P0.eventual_large_character_bias_mass hsize hM hAset hBset hsum N₀ hN₀
    (α / 2) β (ε / 2) δ hαhalf hhalfβ (by positivity) hδ
  filter_upwards [hexc, eventual_character_prime_total hM (α / 2) β hαhalf hhalfβ,
    eventually_gt_atTop (0 : ℝ)] with L hexc htotal hL P hP hrange
  have hrange' (p : ℕ) (hp : p ∈ P) : (α / 2) * L < Real.log (Real.log (p : ℝ)) ∧
      Real.log (Real.log (p : ℝ)) ≤ β * L := by
    refine ⟨?_, (hrange p hp).2⟩
    have hh : (α / 2) * L < α * L := mul_lt_mul_of_pos_right (by linarith only [hα]) hL
    exact hh.trans_le (hrange p hp).1
  let E := P.filter (fun p => δ < higherCharacterBias Aset N₀ p)
  have hEmass : (∑ p ∈ E, (p : ℝ)⁻¹) < (ε / 2) * L :=
    hexc E (fun p hp => hP p (Finset.mem_filter.mp hp).1)
      (fun p hp => hrange' p (Finset.mem_filter.mp hp).1)
      (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hPmass : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ C * L := by
    have hh := htotal P hP hrange'
    rw [Finset.sum_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹)] at hh
    exact hh
  have hpoint (p : ℕ) (hp : p ∈ P) :
      (p : ℝ)⁻¹ * higherCharacterBias Aset N₀ p ≤
        (p : ℝ)⁻¹ * δ + if p ∈ E then (p : ℝ)⁻¹ else 0 := by
    by_cases he : p ∈ E
    · rw [ite_eq_left he]
      have hh := mul_le_mul_of_nonneg_left (higherCharacterBias_le_one Aset N₀ p)
        (show 0 ≤ (p : ℝ)⁻¹ by positivity)
      have hpos : 0 ≤ (p : ℝ)⁻¹ * δ := by positivity
      simpa only [mul_one] using hh.trans (le_add_of_nonneg_left hpos)
    · rw [ite_eq_right he, add_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_of_not_gt (fun hh => he (Finset.mem_filter.mpr ⟨hp, hh⟩))
  have hsum := Finset.sum_le_sum hpoint
  have hEsum : (∑ p ∈ P, if p ∈ E then (p : ℝ)⁻¹ else 0) = ∑ p ∈ E, (p : ℝ)⁻¹ := by
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp only [E, Finset.mem_filter, and_self_left]
  rw [Finset.sum_add_distrib, hEsum, ← Finset.sum_mul] at hsum
  have hδC : C * δ = ε / 2 := by dsimp [δ]; field_simp
  have hsmall := mul_le_mul_of_nonneg_right hPmass hδ.le
  have heq : C * L * δ = (ε / 2) * L := by rw [mul_right_comm, hδC]
  rw [heq] at hsmall
  linarith only [hsum, hsmall, hEmass]


theorem PublishedProgressionInput.higher_character_decorrelation
    (P0 : PublishedProgressionInput)
    (hsize : PublishedSummandSizeBound) {CM : ℝ} (hM : MertensEstimate CM)
    {Aset Bset : Set ℕ} (hAset : Aset.Infinite) (hBset : Bset.Infinite)
    (hsum : EventuallyPrimeSumset Aset Bset) (N₀ : ℕ)
    (hN₀ : ∀ p, p.Prime → Disjoint (tailResidues Aset N₀ p) (negTailResidues Bset N₀ p))
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    (fun L => higherCharacterBandMass Aset N₀ α β L) =o[atTop] (fun L : ℝ => L) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [P0.eventual_higher_character_mass_bound hsize hM hAset hBset hsum N₀ hN₀
    α β ε hα hαβ hε, eventually_ge_atTop (0 : ℝ)] with L hbound hL
  have hnonneg : 0 ≤ higherCharacterBandMass Aset N₀ α β L :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (by positivity) (higherCharacterBias_nonneg _ _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs, abs_of_nonneg hL]
  exact hbound _ (fun p hp => ((mem_closedLogLogPrimeBand_iff α β L p).mp hp).1)
    (fun p hp => ((mem_closedLogLogPrimeBand_iff α β L p).mp hp).2)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLogDerivativeLocal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem characterZeroPolynomial_logDeriv (χ : PrimitiveComplexCharacter) (S : Finset ℂ)
    (s : ℂ) (hs : s ∉ S) :
    logDeriv (characterZeroPolynomial χ S) s =
      ∑ z ∈ S, (analyticOrderNatAt χ.L z : ℂ) / (s - z) := by
  change logDeriv (fun w => ∏ z ∈ S, (w - z) ^ analyticOrderNatAt χ.L z) s = _
  rw [logDeriv_fun_prod]
  · apply Finset.sum_congr rfl
    intro z hz
    have hp := logDeriv_fun_pow (f := fun w : ℂ => w - z) (x := s)
      (differentiableAt_id.sub_const z) (analyticOrderNatAt χ.L z)
    rw [hp]
    simp [logDeriv_apply, div_eq_mul_inv]
  · intro z hz
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hs (he ▸ hz)))
  · intro z _
    exact (differentiableAt_id.sub_const z).pow _


theorem character_logDeriv_local_error (χ : PrimitiveComplexCharacter) (t M : ℝ)
    (hM : 1 ≤ M)
    (hbound : ∀ z ∈ closedBall (characterZeroCenter t) (11 / 4 : ℝ), ‖χ.L z‖ ≤ M)
    (s : ℂ) (hs : ‖s - characterZeroCenter t‖ ≤ 5 / 2)
    (hszero : s ∉ characterContourZeros χ t) :
    ‖logDeriv χ.L s -
      ∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℂ) / (s - z)‖ ≤
      1312 * (Real.log (3 * M) +
        (∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℝ)) * Real.log 21 + 1) := by
  obtain ⟨g, hg, he, hgne⟩ := character_contour_quotient_exists χ t
  let c := characterZeroCenter t
  let A := Real.log (3 * M) +
    (∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℝ)) * Real.log 21 + 1
  have hA : 0 < A := by
    have hlog : 0 ≤ Real.log (3 * M) := Real.log_nonneg (by linarith)
    have h21 : 0 ≤ Real.log 21 := Real.log_nonneg (by norm_num)
    dsimp [A]
    positivity
  have hball (w : ℂ) (hw : w ∈ ball 0 (21 / 8 : ℝ)) :
      w + c ∈ closedBall c (21 / 8 : ℝ) := by
    simpa only [mem_closedBall, mem_ball, dist_zero_right, dist_eq_norm, add_sub_cancel_right, sub_zero]
      using (mem_ball_iff_norm.mp hw).le
  have hq := logDeriv_norm_le_contour_disk (fun w => g (w + c)) A hA
    (fun w _ => (hg (w + c)).comp (f := fun u : ℂ => u + c) (x := w) (by fun_prop))
    (fun w hw => hgne _ (hball w hw)) (fun w hw => ?_) (s - c) hs
  · have hsball : s ∈ closedBall c (21 / 8 : ℝ) := by
      rw [mem_closedBall, dist_eq_norm]
      linarith
    have hshift : logDeriv (fun w => g (w + c)) (s - c) = logDeriv g s := by
      change logDeriv (g ∘ (fun w => w + c)) (s - c) = _
      have hh := logDeriv_comp (f := g) (g := fun w : ℂ => w + c) (x := s - c)
        ((hg _).differentiableAt) (differentiableAt_id.add_const c)
      simpa using hh
    rw [hshift] at hq
    have hf : χ.L = fun w => characterZeroPolynomial χ (characterContourZeros χ t) w * g w :=
      funext he
    have hsplit : logDeriv χ.L s = logDeriv (characterZeroPolynomial χ (characterContourZeros χ t)) s + logDeriv g s := by
      rw [hf]
      exact logDeriv_fun_mul s
        (characterZeroPolynomial_ne_zero χ _ s hszero) (hgne s hsball)
        ((characterZeroPolynomial_analytic χ _ s).differentiableAt) ((hg s).differentiableAt)
    rw [hsplit, characterZeroPolynomial_logDeriv χ _ s hszero]
    simpa only [A, add_sub_cancel_left] using hq
  · have hh := character_contour_quotient_log_bound χ t M hM hbound g hg he hgne
      (w + c) (hball w hw)
    simpa only [zero_add, A, c] using hh.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLogDerivativeSeparated.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric
open scoped BigOperators

theorem character_logDeriv_separated_bound (χ : PrimitiveComplexCharacter) (t M δ : ℝ)
    (hM : 1 ≤ M) (hδ : 0 < δ)
    (hbound : ∀ z ∈ closedBall (characterZeroCenter t) (11 / 4 : ℝ), ‖χ.L z‖ ≤ M)
    (s : ℂ) (hs : ‖s - characterZeroCenter t‖ ≤ 5 / 2)
    (hsep : ∀ z ∈ characterContourZeros χ t, δ ≤ ‖s - z‖) :
    ‖logDeriv χ.L s‖ ≤
      1312 * (Real.log (3 * M) +
        (∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℝ)) * Real.log 21 + 1) +
      (∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℝ)) / δ := by
  have hsnot : s ∉ characterContourZeros χ t := by
    intro h
    have hh := hsep s h
    simp only [sub_self, norm_zero] at hh
    linarith
  have he := character_logDeriv_local_error χ t M hM hbound s hs hsnot
  have hsum : ‖∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℂ) / (s - z)‖ ≤
      (∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℝ)) / δ := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro z hz
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ (hsep z hz)
  have ht := norm_le_norm_sub_add (logDeriv χ.L s)
    (∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℂ) / (s - z))
  exact ht.trans (add_le_add he hsum)

end Ostmann

end OAI

end
