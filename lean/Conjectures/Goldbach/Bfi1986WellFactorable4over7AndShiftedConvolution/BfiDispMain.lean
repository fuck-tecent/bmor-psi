import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispDelta2

/-!
Layer 2B2 (`BfiDispMain`):
Unconditional pure-log-power clearance of the Stage-1 dispersion main-term difference
`M_1 - M_3` (`mainTermDiffSumBfi`) for Part 1 (BFI 1986, level `4/7 - ε`, ZERO `X^η` loss):
1. Induced-character orthogonality `modEq_mul_sub_totient_eq_sum_chars`,
2. AM-GM congruence sum bound `sum_modEq_mul_le`,
3. Complete clearance `main_term_diff_bound_bfi`:
   - `g > ⌊L⌋₊`: elementary trivial bound via `sum_modEq_mul_le` (saves `L^(3/4)`),
   - `2 ≤ g ≤ ⌊L⌋₊`, `1 < q ≤ ⌊L⌋₊`: `sw_coprime_char_sum_le_log` (saves `L^3`),
   - `2 ≤ g ≤ ⌊L⌋₊`, `⌊L⌋₊ < q ≤ D₂ * g`: dyadic `mult_large_sieve_bilinear_Icc` (saves `L`).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Induced-character orthogonality and AM-GM congruence bound -/

theorem changeLevel_natCast_of_coprime {d m n : ℕ} [NeZero d] [NeZero m]
    (hm : d ∣ m) (hcop : Nat.Coprime n m) (ψ : DirichletCharacter ℂ d) :
    DirichletCharacter.changeLevel hm ψ (n : ZMod m) = ψ (n : ZMod d) := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n m).mpr hcop
  rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd _ hm, hu, ZMod.cast_natCast hm]

/-- Exact character orthogonality for `1_{k₁ ≡ k₂ [MOD d * g]} - (φ(d)/φ(d*g)) 1_{k₁ ≡ k₂ [MOD d]}`
whenever `(k₁, d * g) = 1` and `(k₂, d * g) = 1`: all characters induced from `d` (including `1`) cancel! -/
theorem modEq_mul_sub_totient_eq_sum_chars {d g k₁ k₂ : ℕ} (hd : 1 ≤ d) (hg : 1 ≤ g)
    (hc₁ : Nat.Coprime k₁ (d * g)) (hc₂ : Nat.Coprime k₂ (d * g)) :
    letI : NeZero (d * g) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    let S_diff : Finset (DirichletCharacter ℂ (d * g)) :=
      (Finset.univ : Finset (DirichletCharacter ℂ (d * g))) \
        (Finset.univ : Finset (DirichletCharacter ℂ d)).image
          (DirichletCharacter.changeLevel (dvd_mul_right d g))
    ((if k₁ % (d * g) = k₂ % (d * g) then (1 : ℂ) else 0) -
      ((Nat.totient d : ℂ) / (Nat.totient (d * g) : ℂ)) *
        (if k₁ % d = k₂ % d then (1 : ℂ) else 0)) =
    (1 / (Nat.totient (d * g) : ℂ)) *
      ∑ χ ∈ S_diff, χ (k₁ : ZMod (d * g)) * starRingEnd ℂ (χ (k₂ : ZMod (d * g))) := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero (d * g) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hphid_ne : (Nat.totient d : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  have hphidg_ne : (Nat.totient (d * g) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hd hg)).ne'
  have hsum_mod : ∀ (m : ℕ) [NeZero m], Nat.Coprime k₁ m → Nat.Coprime k₂ m →
      (if k₁ % m = k₂ % m then (Nat.totient m : ℂ) else 0) =
      ∑ χ : DirichletCharacter ℂ m, χ (k₁ : ZMod m) * starRingEnd ℂ (χ (k₂ : ZMod m)) := by
    intro m _ h1 h2
    obtain ⟨u₁, hu₁⟩ := (ZMod.isUnit_iff_coprime k₁ m).mpr h1
    obtain ⟨u₂, hu₂⟩ := (ZMod.isUnit_iff_coprime k₂ m).mpr h2
    have h := sum_dirichletChar_mul_conj_eq (q := m) u₁ u₂
    rw [hu₁, hu₂] at h; rw [h]
    have hiff : u₁ = u₂ ↔ k₁ % m = k₂ % m := by
      constructor
      · intro heq; subst heq
        exact (ZMod.natCast_eq_natCast_iff k₁ k₂ m).mp (hu₁.symm.trans hu₂)
      · intro hm
        exact Units.ext (hu₁.trans (((ZMod.natCast_eq_natCast_iff k₁ k₂ m).mpr hm).trans hu₂.symm))
    by_cases hmod : k₁ % m = k₂ % m
    · rw [ite_eq_left hmod, ite_eq_left (hiff.mpr hmod)]
    · rw [ite_eq_right hmod, ite_eq_right (mt hiff.mp hmod)]
  have hdg := hsum_mod (d * g) hc₁ hc₂
  have hd_eq := hsum_mod d (hc₁.coprime_dvd_right (dvd_mul_right d g)) (hc₂.coprime_dvd_right (dvd_mul_right d g))
  let img := (Finset.univ : Finset (DirichletCharacter ℂ d)).image
    (DirichletCharacter.changeLevel (R := ℂ) (dvd_mul_right d g))
  have himg_sum :
      ∑ χ ∈ img, χ (k₁ : ZMod (d * g)) * starRingEnd ℂ (χ (k₂ : ZMod (d * g))) =
      ∑ ψ : DirichletCharacter ℂ d, ψ (k₁ : ZMod d) * starRingEnd ℂ (ψ (k₂ : ZMod d)) := by
    dsimp only [img]
    rw [Finset.sum_image (fun _ _ _ _ h => DirichletCharacter.changeLevel_injective (dvd_mul_right d g) h)]
    exact Finset.sum_congr rfl fun ψ _ => by
      rw [changeLevel_natCast_of_coprime (dvd_mul_right d g) hc₁ ψ,
        changeLevel_natCast_of_coprime (dvd_mul_right d g) hc₂ ψ]
  have hsdiff :
      ∑ χ ∈ Finset.univ \ img, χ (k₁ : ZMod (d * g)) * starRingEnd ℂ (χ (k₂ : ZMod (d * g))) =
      (∑ χ : DirichletCharacter ℂ (d * g), χ (k₁ : ZMod (d * g)) * starRingEnd ℂ (χ (k₂ : ZMod (d * g)))) -
      (∑ χ ∈ img, χ (k₁ : ZMod (d * g)) * starRingEnd ℂ (χ (k₂ : ZMod (d * g)))) := by
    have h := Finset.sum_sdiff (s₁ := img) (s₂ := (Finset.univ : Finset (DirichletCharacter ℂ (d * g))))
      (Finset.subset_univ img)
      (f := fun χ => χ (k₁ : ZMod (d * g)) * starRingEnd ℂ (χ (k₂ : ZMod (d * g))))
    linear_combination h
  change _ = (1 / (Nat.totient (d * g) : ℂ)) * ∑ χ ∈ Finset.univ \ img, _
  rw [hsdiff, himg_sum, ← hdg, ← hd_eq]
  have hmod_d : k₁ % (d * g) = k₂ % (d * g) → k₁ % d = k₂ % d :=
    fun h => Nat.ModEq.of_dvd (dvd_mul_right d g) h
  by_cases hdg_m : k₁ % (d * g) = k₂ % (d * g)
  · have hd_m := hmod_d hdg_m
    simp only [hdg_m, hd_m, ↓reduceIte]; field_simp [hphid_ne, hphidg_ne]
  · by_cases hd_m : k₁ % d = k₂ % d
    · simp only [hdg_m, hd_m, ↓reduceIte]; field_simp [hphid_ne, hphidg_ne]; ring
    · simp only [hdg_m, hd_m, ↓reduceIte]; ring

/-- AM-GM bound on congruent pairs `(k₁, k₂) ∈ Icc K₁ K₂ × Icc K₁ K₂` with `k₁ ≡ k₂ [MOD m]`. -/
private theorem sum_modEq_mul_le {K₁ K₂ m : ℕ} (hK : K₁ ≤ K₂) (hK₂ : K₂ ≤ 2 * K₁) (hm : 1 ≤ m)
    (β : ℕ → ℂ) :
    ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m),
      ‖β k₁‖ * ‖β k₂‖ ≤
    ((K₁ : ℝ) / (m : ℝ) + 1) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ham : ∀ k₁ k₂ : ℕ, ‖β k₁‖ * ‖β k₂‖ ≤ (1 / 2 : ℝ) * (‖β k₁‖ ^ 2 + ‖β k₂‖ ^ 2) := fun k₁ k₂ => by
    nlinarith [sq_nonneg (‖β k₁‖ - ‖β k₂‖)]
  have h1 : ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m),
        ‖β k₁‖ * ‖β k₂‖ ≤
      (1 / 2 : ℝ) * (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m), ‖β k₁‖ ^ 2) +
      (1 / 2 : ℝ) * (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m), ‖β k₂‖ ^ 2) := by
    have hsplit : ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m),
          (1 / 2 : ℝ) * (‖β k₁‖ ^ 2 + ‖β k₂‖ ^ 2) =
        (1 / 2 : ℝ) * (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m), ‖β k₁‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m), ‖β k₂‖ ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hsplit]
    exact Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => ham k₁ k₂
  have hsym : ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m), ‖β k₂‖ ^ 2 =
      ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m), ‖β k₁‖ ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₁ _ => by
      by_cases h : k₁ % m = k₂ % m
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [hsym] at h1
  have hcard : ∀ k₁ : ℕ, (((Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m)).card : ℝ) ≤
      (K₁ : ℝ) / (m : ℝ) + 1 := by
    intro k₁
    have hfilt : (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m) =
        (Finset.Icc K₁ K₂).filter (fun k₂ : ℕ => ((m : ℤ) ∣ ((k₂ : ℤ) - (k₁ : ℤ)))) := by
      ext k₂; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hI, hmod⟩; refine ⟨hI, Int.modEq_iff_dvd.mp ?_⟩
        exact_mod_cast hmod
      · rintro ⟨hI, hdvd⟩; refine ⟨hI, ?_⟩
        exact_mod_cast Int.modEq_iff_dvd.mpr hdvd
    rw [hfilt]
    have hc := (card_Icc_filter_int_dvd_le K₁ K₂ m (k₁ : ℤ) hm).trans
      (Nat.add_le_add_right (Nat.div_le_div_right (by omega : K₂ - K₁ ≤ K₁)) 1)
    calc (((Finset.Icc K₁ K₂).filter (fun k₂ : ℕ => ((m : ℤ) ∣ ((k₂ : ℤ) - (k₁ : ℤ))))).card : ℝ)
        ≤ ((K₁ / m + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ (K₁ : ℝ) / (m : ℝ) + 1 := by
          push_cast; linarith only [(le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self K₁ m :
            ((K₁ / m : ℕ) : ℝ) * (m : ℝ) ≤ (K₁ : ℝ))]
  have h2 : ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ _k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m), ‖β k₁‖ ^ 2 ≤
      ((K₁ : ℝ) / (m : ℝ) + 1) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₁ _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard k₁) (sq_nonneg _)
  linarith only [h1, h2]

/-! ### 2. `M_1 - M_3` definition and complete unconditional bound `main_term_diff_bound_bfi` -/

/-- Exact normalized Stage-1 main-term difference `(M_1 - M_3) / (M_1 * Φ̂(0))` for 2-fold BFI `4/7 - ε`. -/
def mainTermDiffSumBfi (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
    let g := Nat.gcd r₁ r₂
    ((γr r₁ * γr r₂ * ((g : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
      ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
          β k₁ * starRingEnd ℂ (β k₂) *
            ((if k₁ % (d * g) = k₂ % (d * g) then (1 : ℂ) else 0) -
              ((Nat.totient d : ℂ) / (Nat.totient (d * g) : ℂ)) *
                (if k₁ % d = k₂ % d then (1 : ℂ) else 0))

set_option maxHeartbeats 2800000 in
/-- Core explicit bound on `mainTermDiffSumBfi` (ZERO `X^η` loss!):
splits `g = gcd(r₁, r₂) ≥ 2` at `G_sw = ⌊L⌋₊`, using elementary AM-GM for `g > G_sw`,
`sw_coprime_char_sum_le_log` for `g ≤ G_sw, q ≤ G_sw`, and `mult_large_sieve_bilinear_Icc`
for `g ≤ G_sw, q > G_sw`. -/
private lemma mainTermDiffSumBfi_explicit_bound {a : ℤ} {X K₁ K₂ D₁ D₂ R₁ R₂ : ℕ}
    {ε L C_q : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hX_exp : Real.exp 2000 ≤ (X : ℝ))
    (hL1 : 1 ≤ L) (hL_sq_small : L ^ 2 ≤ (X : ℝ) ^ (ε / 10))
    (hCq1 : 1 ≤ C_q)
    (hTauQ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_q * (n : ℝ) ^ ((1 : ℝ) / 4))
    (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hK₂ : K₂ ≤ 2 * K₁) (hK₂X : K₂ ≤ X)
    (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) (hD₂ : D₂ ≤ 2 * D₁)
    (hR₁ : 1 ≤ R₁) (hR : R₁ ≤ R₂) (hR₂ : R₂ ≤ 2 * R₁) (hR₂X : R₂ ≤ X)
    (hD_hi : (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10))
    {β : ℕ → ℂ} {γr : ℕ → ℝ}
    (hβ_tau : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2)
    (hβ_sw : HasLogSW K₁ L β)
    (hγr : ∀ r, |γr r| ≤ 1) :
    let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
    let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
    ‖mainTermDiffSumBfi Dset Rset γr K₁ K₂ β‖ ≤
      (64 * C_q + 36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) *
        (1 + Real.log (X : ℝ)) ^ 21 / L ^ ((3 : ℝ) / 4) := by
  intro Dset Rset
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hX2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (2000 : ℝ)]
    exact_mod_cast this
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have h1logX : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
  have hLpos : 0 < L := by linarith
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hL_le_eps : L ≤ (X : ℝ) ^ (ε / 10) := (le_self_pow₀ hL1 (by decide : 2 ≠ 0)).trans hL_sq_small
  have hL_le_X : L ≤ (X : ℝ) := hL_le_eps.trans
    ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _))
  have hD₂X : D₂ ≤ X := by
    have h1 : (D₂ : ℝ) ≤ (K₁ : ℝ) := hD_hi.trans (div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow hX1 (by positivity)))
    have h2 : (K₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hK.trans hK₂X
    exact_mod_cast h1.trans h2
  have hL2_β : ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2 ≤ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 := by
    have hK₂1 : 1 ≤ K₂ := hK₁.trans hK
    have hlogK : Real.log (K₂ : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hK₂1) (by exact_mod_cast hK₂X)
    have hlogK_nn : 0 ≤ Real.log (K₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hK₂1)
    have hsubK : Finset.Icc K₁ K₂ ⊆ Finset.Icc 1 K₂ := fun k hk =>
      Finset.mem_Icc.mpr ⟨hK₁.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩
    calc ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2
        ≤ ∑ k ∈ Finset.Icc K₁ K₂, (k.divisors.card : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun k hk => ?_
          calc ‖β k‖ ^ 2 ≤ ((k.divisors.card : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hβ_tau k hk) 2
            _ = (k.divisors.card : ℝ) ^ 4 := by ring
      _ ≤ ∑ k ∈ Finset.Icc 1 K₂, (k.divisors.card : ℝ) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubK fun _ _ _ => by positivity
      _ ≤ (K₂ : ℝ) * (1 + Real.log (K₂ : ℝ)) ^ 16 := by
          simpa [show (2 : ℕ) ^ 4 = 16 by decide] using sum_divisors_card_pow_le 4 K₂ hK₂1
      _ ≤ (2 * (K₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 :=
          mul_le_mul (by exact_mod_cast hK₂) (pow_le_pow_left₀ (by linarith) (by linarith) 16) (by positivity) (by positivity)
  set G_sw : ℕ := ⌊L⌋₊
  have hGsw1 : 1 ≤ G_sw := Nat.le_floor hL1
  have hGsw_le : (G_sw : ℝ) ≤ L := Nat.floor_le hLpos.le
  have hGsw_gt : L < ((G_sw + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one L
  -- Define each term `term d r₁ r₂` and group `g = gcd r₁ r₂ ≥ 2` into `g > G_sw` (Tail) and `2 ≤ g ≤ G_sw` (Main).
  let innerSum : ℕ → ℕ → ℕ → ℂ := fun d r₁ r₂ =>
    let g := Nat.gcd r₁ r₂
    ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
      ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
        β k₁ * starRingEnd ℂ (β k₂) *
          ((if k₁ % (d * g) = k₂ % (d * g) then (1 : ℂ) else 0) -
            ((Nat.totient d : ℂ) / (Nat.totient (d * g) : ℂ)) *
              (if k₁ % d = k₂ % d then (1 : ℂ) else 0))
  have hinner_g1 : ∀ d ∈ Dset, ∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset, Nat.gcd r₁ r₂ = 1 → innerSum d r₁ r₂ = 0 := by
    intro d hd _ _ _ _ hg1
    have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hphid : (Nat.totient d : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
    dsimp only [innerSum]
    rw [hg1, mul_one, div_self hphid]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp
  have htri_all :
      ‖mainTermDiffSumBfi Dset Rset γr K₁ K₂ β‖ ≤
      ∑ g ∈ (Finset.Icc 2 R₂).filter (fun g => Odd g),
        ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) *
          ∑ d ∈ Dset,
            ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
              ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g),
                ‖innerSum d r₁ r₂‖ := by
    unfold mainTermDiffSumBfi
    have htri1 :
        ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) * innerSum d r₁ r₂‖ ≤
        ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          if 2 ≤ Nat.gcd r₁ r₂ then
            ((Nat.gcd r₁ r₂ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) * ‖innerSum d r₁ r₂‖
          else 0 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
      have hd_ge : (D₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hr₁_ge : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).1
      have hr₂_ge : (R₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).1
      have hr₁_pos : 0 < r₁ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).1; omega
      have hg_pos : 1 ≤ Nat.gcd r₁ r₂ := Nat.gcd_pos_of_pos_left r₂ hr₁_pos
      by_cases hg2 : 2 ≤ Nat.gcd r₁ r₂
      · rw [ite_eq_left hg2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ (Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ)) by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hγ1 : |γr r₁| * |γr r₂| ≤ 1 :=
          (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hden : (D₁ : ℝ) * (R₁ : ℝ) ^ 2 ≤ (d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) := by
          rw [sq, ← mul_assoc]; exact mul_le_mul (mul_le_mul hd_ge hr₁_ge (by positivity) (by positivity)) hr₂_ge (by positivity) (by positivity)
        have hdiv : (Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ)) ≤
            (Nat.gcd r₁ r₂ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
        exact (mul_le_mul hγ1 hdiv (by positivity) zero_le_one).trans_eq (one_mul _)
      · have hg1 : Nat.gcd r₁ r₂ = 1 := by omega
        rw [ite_eq_right hg2, hinner_g1 d hd r₁ hr₁ r₂ hr₂ hg1, mul_zero, norm_zero]
    refine htri1.trans_eq ?_
    -- Fiberwise group `(r₁, r₂)` by `g = Nat.gcd r₁ r₂ ∈ (Icc 2 R₂).filter Odd`.
    have hfib : ∀ d ∈ Dset,
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (if 2 ≤ Nat.gcd r₁ r₂ then ((Nat.gcd r₁ r₂ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) * ‖innerSum d r₁ r₂‖ else 0) =
        ∑ g ∈ (Finset.Icc 2 R₂).filter (fun g => Odd g),
          ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) *
            ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
              ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖ := by
      intro d _
      have h1 : ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            (if 2 ≤ Nat.gcd r₁ r₂ then ((Nat.gcd r₁ r₂ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) * ‖innerSum d r₁ r₂‖ else 0) =
          ∑ p ∈ (Rset ×ˢ Rset).filter (fun p => 2 ≤ Nat.gcd p.1 p.2),
            ((Nat.gcd p.1 p.2 : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) * ‖innerSum d p.1 p.2‖ := by
        symm; rw [Finset.sum_filter, Finset.sum_product]
      rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.Icc 2 R₂).filter (fun g => Odd g))
        (g := fun p : ℕ × ℕ => Nat.gcd p.1 p.2) (by
          intro p hp
          obtain ⟨hpP, hg2⟩ := Finset.mem_filter.mp hp
          obtain ⟨hr1, _⟩ := Finset.mem_product.mp hpP
          have hr1_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hr1).1
          have hr1_odd := (Finset.mem_filter.mp hr1).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg2, (Nat.gcd_le_left p.2 (by omega)).trans hr1_I.2⟩,
            hr1_odd.of_dvd_nat (Nat.gcd_dvd_left p.1 p.2)⟩)]
      refine Finset.sum_congr rfl fun g hg_mem => ?_
      have hg2 : 2 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg_mem).1).1
      have hset : ((Rset ×ˢ Rset).filter (fun p => 2 ≤ Nat.gcd p.1 p.2)).filter (fun p => Nat.gcd p.1 p.2 = g) =
          ((Rset.filter (fun r => g ∣ r)).sigma (fun r₁ => Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g))).map
            ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by cases h; rfl⟩ := by
        ext ⟨r₁, r₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, _⟩, hg⟩
          exact ⟨r₁, r₂, ⟨⟨h1, hg ▸ Nat.gcd_dvd_left r₁ r₂⟩, ⟨h2, hg ▸ Nat.gcd_dvd_right r₁ r₂, hg⟩⟩, rfl⟩
        · rintro ⟨a, b, ⟨⟨h1, _⟩, ⟨h2, _, hg⟩⟩, h⟩
          cases h
          exact ⟨⟨⟨h1, h2⟩, hg ▸ hg2⟩, hg⟩
      rw [hset, Finset.sum_map, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
      have hge := (Finset.mem_filter.mp hr₂).2.2
      show ((Nat.gcd r₁ r₂ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) * ‖innerSum d r₁ r₂‖ = _
      rw [hge]
    rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => by rw [← Finset.mul_sum]
  -- Split `g ∈ (Icc 2 R₂).filter Odd` at `g ≤ G_sw` vs `¬ g ≤ G_sw`.
  let Gset := (Finset.Icc 2 R₂).filter (fun g => Odd g)
  have hcard_R_dvd : ∀ g : ℕ, 1 ≤ g → ((Rset.filter (fun r => g ∣ r)).card : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) := by
    intro g hg1
    have hsub : Rset.filter (fun r => g ∣ r) ⊆ (Finset.Icc 1 (R₂ / g)).image (fun s => g * s) := by
      intro r hr
      obtain ⟨hrR, ⟨s, rfl⟩⟩ := Finset.mem_filter.mp hr
      have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hrR).1
      refine Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos s with rfl | hs
        · omega
        · exact hs
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by rw [mul_comm]; exact hrI.2)
    have hc : (Rset.filter (fun r => g ∣ r)).card ≤ R₂ / g :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
    exact (by exact_mod_cast hc : _ ≤ ((R₂ / g : ℕ) : ℝ)).trans
      ((Nat.cast_div_le : ((R₂ / g : ℕ) : ℝ) ≤ (R₂ : ℝ) / (g : ℝ)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hR₂) (by positivity)))
  -- Part 1: Tail `g > G_sw` via AM-GM `sum_modEq_mul_le` (ZERO `X^η`, ZERO character sums!).
  have hTail :
      ∑ g ∈ Gset.filter (fun g => ¬ g ≤ G_sw),
        ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) *
          ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
            ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖ ≤
      64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 17 / L ^ ((3 : ℝ) / 4) := by
    have hinner_triv : ∀ g ∈ Gset, ∀ d ∈ Dset, ∀ r₁ ∈ Rset.filter (fun r => g ∣ r),
        ∀ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g),
        ‖innerSum d r₁ r₂‖ ≤
          (4 * ((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) + 4 * (K₁ : ℝ)) *
            (1 + Real.log (X : ℝ)) ^ 16 := by
      intro g hg d hd r₁ _ r₂ hr₂
      have hg1 : 1 ≤ g := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1; omega
      have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hd_ge : (D₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hgcd_eq : Nat.gcd r₁ r₂ = g := (Finset.mem_filter.mp hr₂).2.2
      have hphi_ratio : (Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ) ≤ (g.divisors.card : ℝ) / (g : ℝ) := by
        have hphidg_pos : (0 : ℝ) < (Nat.totient (d * g) : ℝ) :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hd1 hg1))
        have hphig_pos : (0 : ℝ) < (Nat.totient g : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hg1)
        have h1 : (Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ) ≤ 1 / (Nat.totient g : ℝ) := by
          rw [div_le_div_iff₀ hphidg_pos hphig_pos, one_mul]
          exact_mod_cast totient_mul_ge_mul_totient d g
        exact h1.trans (inv_totient_le_divisors_div hg1)
      have hbound_mod : ∀ m : ℕ, 1 ≤ m →
          ‖∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              β k₁ * starRingEnd ℂ (β k₂) * (if k₁ % m = k₂ % m then (1 : ℂ) else 0)‖ ≤
          ((K₁ : ℝ) / (m : ℝ) + 1) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) := by
        intro m hm
        calc _ ≤ ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                  ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                    ‖β k₁ * starRingEnd ℂ (β k₂) * (if k₁ % m = k₂ % m then (1 : ℂ) else 0)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
          _ ≤ ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ % m = k₂ % m),
                ‖β k₁‖ * ‖β k₂‖ := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (Finset.sum_le_sum fun k₁ _ => ?_)
              have h1 : ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                    ‖β k₁ * starRingEnd ℂ (β k₂) * (if k₁ % m = k₂ % m then (1 : ℂ) else 0)‖ ≤
                  ∑ k₂ ∈ Finset.Icc K₁ K₂, if k₁ % m = k₂ % m then ‖β k₁‖ * ‖β k₂‖ else 0 := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _).trans_eq ?_
                refine Finset.sum_congr rfl fun k₂ _ => ?_
                by_cases h : k₁ % m = k₂ % m
                · rw [ite_eq_left h, ite_eq_left h, mul_one, norm_mul, RCLike.norm_conj]
                · rw [ite_eq_right h, ite_eq_right h, mul_zero, norm_zero]
              rw [← Finset.sum_filter] at h1
              exact h1
          _ ≤ ((K₁ : ℝ) / (m : ℝ) + 1) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ^ 2 := sum_modEq_mul_le hK hK₂ hm β
          _ ≤ ((K₁ : ℝ) / (m : ℝ) + 1) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) :=
              mul_le_mul_of_nonneg_left hL2_β (by positivity)
      dsimp only [innerSum]; rw [hgcd_eq]
      have hsplit :
          (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
           ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
             β k₁ * starRingEnd ℂ (β k₂) *
               ((if k₁ % (d * g) = k₂ % (d * g) then (1 : ℂ) else 0) -
                ((Nat.totient d : ℂ) / (Nat.totient (d * g) : ℂ)) * (if k₁ % d = k₂ % d then (1 : ℂ) else 0))) =
          (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
           ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
             β k₁ * starRingEnd ℂ (β k₂) * (if k₁ % (d * g) = k₂ % (d * g) then (1 : ℂ) else 0)) -
          ((Nat.totient d : ℂ) / (Nat.totient (d * g) : ℂ)) *
          (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
           ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
             β k₁ * starRingEnd ℂ (β k₂) * (if k₁ % d = k₂ % d then (1 : ℂ) else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k₂ _ => by ring
      rw [hsplit]
      have h1 := hbound_mod (d * g) (Nat.mul_pos hd1 hg1)
      have h2 := hbound_mod d hd1
      have htri := norm_sub_le
        (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
         ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
           β k₁ * starRingEnd ℂ (β k₂) * (if k₁ % (d * g) = k₂ % (d * g) then (1 : ℂ) else 0))
        (((Nat.totient d : ℂ) / (Nat.totient (d * g) : ℂ)) *
         ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
         ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
           β k₁ * starRingEnd ℂ (β k₂) * (if k₁ % d = k₂ % d then (1 : ℂ) else 0))
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast] at htri
      have htaug1 : (1 : ℝ) ≤ (g.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have hdg_le : (K₁ : ℝ) / ((d * g : ℕ) : ℝ) ≤ ((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) / (D₁ : ℝ)) := by
        rw [Nat.cast_mul]
        have h1' : (K₁ : ℝ) / ((d : ℝ) * (g : ℝ)) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_right hd_ge (Nat.cast_nonneg g))
        have h2' : (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ)) = (1 / (g : ℝ)) * ((K₁ : ℝ) / (D₁ : ℝ)) := by ring
        rw [h2'] at h1'
        exact h1'.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right htaug1 (Nat.cast_nonneg g)) (by positivity))
      have hd_le : (K₁ : ℝ) / (d : ℝ) ≤ (K₁ : ℝ) / (D₁ : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD₁_pos hd_ge
      have hphi_le1 : (Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ) ≤ 1 := by
        have h1' : Nat.totient d ≤ Nat.totient (d * g) := by
          have := totient_mul_ge_mul_totient d g
          have hgphi : 1 ≤ Nat.totient g := Nat.totient_pos.mpr hg1
          nlinarith
        exact (div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hd1 hg1)))).mpr (by exact_mod_cast h1')
      have hterm2 : (Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ) *
          (((K₁ : ℝ) / (d : ℝ) + 1) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16)) ≤
          (((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) / (D₁ : ℝ)) + 1) *
            (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) := by
        have hA : ((Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ)) * ((K₁ : ℝ) / (d : ℝ)) ≤
            ((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) / (D₁ : ℝ)) :=
          mul_le_mul hphi_ratio hd_le (by positivity) (by positivity)
        have hB : ((Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ)) * 1 ≤ 1 := by linarith only [hphi_le1]
        have hC : ((Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ)) * ((K₁ : ℝ) / (d : ℝ) + 1) ≤
            ((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) / (D₁ : ℝ)) + 1 := by
          linarith only [hA, hB, show ((Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ)) * ((K₁ : ℝ) / (d : ℝ) + 1) =
            ((Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ)) * ((K₁ : ℝ) / (d : ℝ)) +
            ((Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ)) * 1 by ring]
        calc _ = (((Nat.totient d : ℝ) / (Nat.totient (d * g) : ℝ)) * ((K₁ : ℝ) / (d : ℝ) + 1)) *
                  (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
      have hterm1 : ((K₁ : ℝ) / ((d * g : ℕ) : ℝ) + 1) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) ≤
          (((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) / (D₁ : ℝ)) + 1) *
            (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) :=
        mul_le_mul_of_nonneg_right (by linarith only [hdg_le]) (by positivity)
      have hsum12 := htri.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
      linarith only [hsum12, hterm1, hterm2,
        show (((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) / (D₁ : ℝ)) + 1) *
            (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) +
          (((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) / (D₁ : ℝ)) + 1) *
            (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) =
          (4 * ((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) + 4 * (K₁ : ℝ)) *
            (1 + Real.log (X : ℝ)) ^ 16 by ring]
    have hDcard : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
      have hc : Dset.card ≤ 2 * D₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast hc
    have hterm_g : ∀ g ∈ Gset.filter (fun g => ¬ g ≤ G_sw),
        ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) *
          ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
            ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖ ≤
        (1 / (g : ℝ)) * (64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4)) := by
      intro g hg
      have hgG := (Finset.mem_filter.mp hg).1
      have hg_gt : G_sw < g := by have := (Finset.mem_filter.mp hg).2; omega
      have hg_gt_L : L < (g : ℝ) := hGsw_gt.trans_le (by exact_mod_cast (by omega : G_sw + 1 ≤ g))
      have hg1 : 1 ≤ g := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hgG).1).1; omega
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      have htau_div : (g.divisors.card : ℝ) / (g : ℝ) ≤ C_q / L ^ ((3 : ℝ) / 4) := by
        have h1 : (g : ℝ) ^ ((1 : ℝ) / 4) / (g : ℝ) = 1 / (g : ℝ) ^ ((3 : ℝ) / 4) := by
          have hmul : (g : ℝ) ^ ((1 : ℝ) / 4) * (g : ℝ) ^ ((3 : ℝ) / 4) = (g : ℝ) := by
            rw [← Real.rpow_add hg_pos]; norm_num
          field_simp [hg_pos.ne', (Real.rpow_pos_of_pos hg_pos _).ne']; linarith only [hmul]
        calc (g.divisors.card : ℝ) / (g : ℝ) ≤ (C_q * (g : ℝ) ^ ((1 : ℝ) / 4)) / (g : ℝ) :=
              div_le_div_of_nonneg_right (hTauQ g hg1) hg_pos.le
          _ = C_q * ((g : ℝ) ^ ((1 : ℝ) / 4) / (g : ℝ)) := by ring
          _ = C_q / (g : ℝ) ^ ((3 : ℝ) / 4) := by rw [h1]; ring
          _ ≤ C_q / L ^ ((3 : ℝ) / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity)
              (Real.rpow_le_rpow hLpos.le hg_gt_L.le (by norm_num))
      have hK_over_L : (K₁ : ℝ) ≤ ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4) := by
        have hD1_le : (D₁ : ℝ) ≤ (K₁ : ℝ) / L ^ ((3 : ℝ) / 4) := by
          have hL34 : L ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ (ε / 10) :=
            ((Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)).trans_eq (Real.rpow_one L)).trans hL_le_eps
          exact ((by exact_mod_cast hD : (D₁ : ℝ) ≤ (D₂ : ℝ)).trans hD_hi).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg K₁) (by positivity) hL34)
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _), le_div_iff₀ hD₁_pos]
        have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)).mp hD1_le
        calc (K₁ : ℝ) * L ^ ((3 : ℝ) / 4) * (D₁ : ℝ) = (K₁ : ℝ) * ((D₁ : ℝ) * L ^ ((3 : ℝ) / 4)) := by ring
          _ ≤ (K₁ : ℝ) * (K₁ : ℝ) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K₁)
          _ = (K₁ : ℝ) ^ 2 := by ring
      have hsum_dr :
          ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
            ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖ ≤
          (2 * (D₁ : ℝ)) * ((2 * (R₁ : ℝ) / (g : ℝ)) * (2 * (R₁ : ℝ) / (g : ℝ))) *
            (8 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4)) := by
        have hB_le : (4 * ((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) + 4 * (K₁ : ℝ)) *
              (1 + Real.log (X : ℝ)) ^ 16 ≤
            8 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4) := by
          have hA : 4 * ((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) ≤
              4 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4) := by
            calc _ ≤ 4 * (C_q / L ^ ((3 : ℝ) / 4)) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) := by gcongr
              _ = _ := by ring
          have hB : 4 * (K₁ : ℝ) ≤ 4 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4) := by
            calc 4 * (K₁ : ℝ) ≤ 4 * (((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4)) :=
                  mul_le_mul_of_nonneg_left hK_over_L (by norm_num)
              _ = 1 * (4 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4)) := by ring
              _ ≤ C_q * (4 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4)) :=
                  mul_le_mul_of_nonneg_right hCq1 (by positivity)
              _ = 4 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4) := by ring
          have hS : 4 * ((g.divisors.card : ℝ) / (g : ℝ)) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) + 4 * (K₁ : ℝ) ≤
              8 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4) := by
            linarith only [hA, hB, show 4 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4) +
              4 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4) =
              8 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / L ^ ((3 : ℝ) / 4) by ring]
          exact (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (by ring)
        let B_g : ℝ := 8 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4)
        calc ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
              ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖
            ≤ ∑ _d ∈ Dset, ∑ _r₁ ∈ Rset.filter (fun r => g ∣ r),
                ∑ _r₂ ∈ Rset.filter (fun r => g ∣ r), B_g := by
              refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r₁ hr₁ => ?_
              have hsub2 : Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g) ⊆ Rset.filter (fun r => g ∣ r) :=
                fun r hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
              exact (Finset.sum_le_sum fun r₂ hr₂ => (hinner_triv g hgG d hd r₁ hr₁ r₂ hr₂).trans hB_le).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity)
          _ = (Dset.card : ℝ) * (((Rset.filter (fun r => g ∣ r)).card : ℝ) *
                ((Rset.filter (fun r => g ∣ r)).card : ℝ)) * B_g := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * (D₁ : ℝ)) * ((2 * (R₁ : ℝ) / (g : ℝ)) * (2 * (R₁ : ℝ) / (g : ℝ))) * B_g := by
              have hR := hcard_R_dvd g hg1
              have hBnn : 0 ≤ B_g := by dsimp only [B_g]; positivity
              gcongr
      calc ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) * _
          ≤ ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) *
              ((2 * (D₁ : ℝ)) * ((2 * (R₁ : ℝ) / (g : ℝ)) * (2 * (R₁ : ℝ) / (g : ℝ))) *
                (8 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_left hsum_dr (by positivity)
        _ = (1 / (g : ℝ)) * (64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4)) := by
            field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']; ring
    have hsub_g : Gset.filter (fun g => ¬ g ≤ G_sw) ⊆ Finset.Icc 1 R₂ := fun g hg =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).1; omega,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).2⟩
    have hharm : ∑ g ∈ Finset.Icc 1 R₂, (1 : ℝ) / (g : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      have hR₂1 : 1 ≤ R₂ := hR₁.trans hR
      have hlogR : Real.log (R₂ : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hR₂1) (by exact_mod_cast hR₂X)
      exact (harmonic_sum_le_one_add_log hR₂1).trans (by linarith only [hlogR])
    calc ∑ g ∈ Gset.filter (fun g => ¬ g ≤ G_sw), _
        ≤ ∑ g ∈ Gset.filter (fun g => ¬ g ≤ G_sw),
            (1 / (g : ℝ)) * (64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4)) :=
          Finset.sum_le_sum hterm_g
      _ ≤ ∑ g ∈ Finset.Icc 1 R₂,
            (1 / (g : ℝ)) * (64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_g fun _ _ _ => by positivity
      _ = (∑ g ∈ Finset.Icc 1 R₂, (1 : ℝ) / (g : ℝ)) *
            (64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + Real.log (X : ℝ)) *
            (64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 / L ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = 64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 17 / L ^ ((3 : ℝ) / 4) := by ring
  -- Part 2: Small `2 ≤ g ≤ G_sw` via `modEq_mul_sub_totient_eq_sum_chars` + 2-zone `q`-split!
  have hSmallG :
      ∑ g ∈ Gset.filter (fun g => g ≤ G_sw),
        ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) *
          ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
            ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖ ≤
      (36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 21 / L := by
    have hD2G_le_X : D₂ * G_sw ≤ X := by
      have h1 : ((D₂ * G_sw : ℕ) : ℝ) ≤ (K₁ : ℝ) := by
        rw [Nat.cast_mul]
        calc (D₂ : ℝ) * (G_sw : ℝ) ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) * L :=
              mul_le_mul hD_hi hGsw_le (Nat.cast_nonneg _) (by positivity)
          _ ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) * (X : ℝ) ^ (ε / 10) :=
              mul_le_mul_of_nonneg_left hL_le_eps (by positivity)
          _ = (K₁ : ℝ) := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hXpos _).ne'
      have h2 : (K₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hK.trans hK₂X
      exact_mod_cast h1.trans h2
    have hfor_g : ∀ g ∈ Gset.filter (fun g => g ≤ G_sw),
        ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) *
          ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
            ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖ ≤
        (1 / (g : ℝ)) * ((36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 20 / L) := by
      intro g hg
      have hgG := (Finset.mem_filter.mp hg).1
      have hg_le_G : g ≤ G_sw := (Finset.mem_filter.mp hg).2
      have hg2 : 2 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hgG).1).1
      have hg_odd : Odd g := (Finset.mem_filter.mp hgG).2
      have hg1 : 1 ≤ g := by omega
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      -- Step 2a: Expand each `‖innerSum d r₁ r₂‖` into primitive characters mod `1 < q ∣ d * g` (`Odd q`).
      let charVal : ℕ → ℕ → ℕ → ℕ → ℝ := fun s₁ s₂ m q =>
        (1 / (Nat.totient q : ℝ)) *
          ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
            ‖∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (m * s₁)), β k₁ * χ₀ (k₁ : ZMod q)‖ *
            ‖∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (m * s₂)),
                starRingEnd ℂ (β k₂) * (starRingEnd ℂ (χ₀ (k₂ : ZMod q)))‖
      have hchar_eq : ∀ s₁ s₂ m q : ℕ,
          charVal s₁ s₂ m q =
          (1 / (Nat.totient q : ℝ)) *
            ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
              ‖∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (m * s₁)), β k₁ * χ₀ (k₁ : ZMod q)‖ *
              ‖∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (m * s₂)), β k₂ * χ₀ (k₂ : ZMod q)‖ := by
        intro s₁ s₂ m q; dsimp only [charVal]; congr 1
        refine Finset.sum_congr rfl fun χ₀ _ => ?_
        congr 1
        have hconj : ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (m * s₂)),
              starRingEnd ℂ (β k₂) * starRingEnd ℂ (χ₀ (k₂ : ZMod q)) =
            starRingEnd ℂ (∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (m * s₂)),
              β k₂ * χ₀ (k₂ : ZMod q)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun k₂ _ => (map_mul _ _ _).symm
        rw [hconj, RCLike.norm_conj]
      have hinner_prim : ∀ d ∈ Dset, ∀ r₁ ∈ Rset.filter (fun r => g ∣ r),
          ∀ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g),
          ‖innerSum d r₁ r₂‖ ≤
          ∑ q ∈ (d * g).divisors.filter (fun q => 1 < q ∧ Odd q),
            (1 / (Nat.totient (d * g / q) : ℝ)) * charVal (r₁ / g) (r₂ / g) (d * g / q) q := by
        intro d hd r₁ hr₁ r₂ hr₂
        have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hd_odd : Odd d := (Finset.mem_filter.mp hd).2.1
        have hdg_odd : Odd (d * g) := hd_odd.mul hg_odd
        have hdg1 : 1 ≤ d * g := Nat.mul_pos hd1 hg1
        have : NeZero d := ⟨by omega⟩
        have : NeZero (d * g) := ⟨by omega⟩
        have hr₁_dvd : g ∣ r₁ := (Finset.mem_filter.mp hr₁).2
        have hr₂_dvd : g ∣ r₂ := (Finset.mem_filter.mp hr₂).2.1
        have hgcd_eq : Nat.gcd r₁ r₂ = g := (Finset.mem_filter.mp hr₂).2.2
        let S_diff : Finset (DirichletCharacter ℂ (d * g)) :=
          (Finset.univ : Finset (DirichletCharacter ℂ (d * g))) \
            (Finset.univ : Finset (DirichletCharacter ℂ d)).image
              (DirichletCharacter.changeLevel (dvd_mul_right d g))
        have hSdiff_sub : S_diff ⊆ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1) := by
          intro χ hχ
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ χ, fun h1 => ?_⟩
          apply (Finset.mem_sdiff.mp hχ).2
          refine Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, ?_⟩
          rw [map_one, h1]
        have hexp_ch : innerSum d r₁ r₂ =
            (1 / (Nat.totient (d * g) : ℂ)) *
              ∑ χ ∈ S_diff,
                (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)), β k₁ * χ (k₁ : ZMod (d * g))) *
                (∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                  starRingEnd ℂ (β k₂) * starRingEnd ℂ (χ (k₂ : ZMod (d * g)))) := by
          dsimp only [innerSum]; rw [hgcd_eq]
          have hpt : ∀ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
              ∀ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              β k₁ * starRingEnd ℂ (β k₂) *
                ((if k₁ % (d * g) = k₂ % (d * g) then (1 : ℂ) else 0) -
                 ((Nat.totient d : ℂ) / (Nat.totient (d * g) : ℂ)) * (if k₁ % d = k₂ % d then (1 : ℂ) else 0)) =
              (1 / (Nat.totient (d * g) : ℂ)) *
                ∑ χ ∈ S_diff,
                  (β k₁ * χ (k₁ : ZMod (d * g))) *
                  (starRingEnd ℂ (β k₂) * starRingEnd ℂ (χ (k₂ : ZMod (d * g)))) := by
            intro k₁ hk₁ k₂ hk₂
            have hc₁ : Nat.Coprime k₁ (d * g) :=
              (Finset.mem_filter.mp hk₁).2.coprime_dvd_right (mul_dvd_mul_left d hr₁_dvd)
            have hc₂ : Nat.Coprime k₂ (d * g) :=
              (Finset.mem_filter.mp hk₂).2.coprime_dvd_right (mul_dvd_mul_left d hr₂_dvd)
            have h := modEq_mul_sub_totient_eq_sum_chars hd1 hg1 hc₁ hc₂
            rw [h, mul_left_comm, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun χ _ => by ring
          calc ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)), _
              = ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                  (1 / (Nat.totient (d * g) : ℂ)) * ∑ χ ∈ S_diff,
                    (β k₁ * χ (k₁ : ZMod (d * g))) *
                    (starRingEnd ℂ (β k₂) * starRingEnd ℂ (χ (k₂ : ZMod (d * g)))) :=
                Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => hpt k₁ hk₁ k₂ hk₂
            _ = (1 / (Nat.totient (d * g) : ℂ)) * ∑ χ ∈ S_diff,
                  (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)), β k₁ * χ (k₁ : ZMod (d * g))) *
                  (∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                    starRingEnd ℂ (β k₂) * starRingEnd ℂ (χ (k₂ : ZMod (d * g)))) := by
                simp_rw [← Finset.mul_sum]; congr 1
                rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)))]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun χ _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => (Finset.mul_sum _ _ _).symm
        rw [hexp_ch, norm_mul, norm_div, norm_one, Complex.norm_natCast]
        have hprim := norm_sum_subset_nonprincipal_le_sum_prim (d := d * g) (S_sub := S_diff)
          (fun χ hχ => (Finset.mem_filter.mp (hSdiff_sub hχ)).2)
          (f := fun χ =>
            (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)), β k₁ * χ (k₁ : ZMod (d * g))) *
            (∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              starRingEnd ℂ (β k₂) * starRingEnd ℂ (χ (k₂ : ZMod (d * g)))))
          (g := fun q χ₀ =>
            ‖∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k ((d * g / q) * (r₁ / g))), β k₁ * χ₀ (k₁ : ZMod q)‖ *
            ‖∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k ((d * g / q) * (r₂ / g))),
              starRingEnd ℂ (β k₂) * starRingEnd ℂ (χ₀ (k₂ : ZMod q))‖)
          (fun _ _ => by positivity)
          (fun χ _ => by
            have hdvd : χ.conductor ∣ d * g := DirichletCharacter.conductor_dvd_level χ
            have hmul_dg : χ.conductor * (d * g / χ.conductor) = d * g := Nat.mul_div_cancel' hdvd
            have hrew_k : ∀ (r_j : ℕ) (hgdvd : g ∣ r_j) (c_f : ℕ → ℂ) (conj_flag : Bool),
                (∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r_j)),
                  c_f k * (if conj_flag then starRingEnd ℂ (χ (k : ZMod (d * g))) else χ (k : ZMod (d * g)))) =
                ∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k ((d * g / χ.conductor) * (r_j / g))),
                  c_f k * (if conj_flag then starRingEnd ℂ (χ.primitiveCharacter (k : ZMod χ.conductor))
                    else χ.primitiveCharacter (k : ZMod χ.conductor)) := by
              intro r_j hgdvd c_f conj_flag
              have hdrj : d * r_j = χ.conductor * ((d * g / χ.conductor) * (r_j / g)) := by
                calc d * r_j = d * (g * (r_j / g)) := by rw [Nat.mul_div_cancel' hgdvd]
                  _ = (d * g) * (r_j / g) := by ring
                  _ = (χ.conductor * (d * g / χ.conductor)) * (r_j / g) := by rw [hmul_dg]
                  _ = χ.conductor * ((d * g / χ.conductor) * (r_j / g)) := by ring
              rw [Finset.sum_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hcop_iff : Nat.Coprime k (d * r_j) ↔
                  Nat.Coprime k χ.conductor ∧ Nat.Coprime k ((d * g / χ.conductor) * (r_j / g)) := by
                rw [hdrj, Nat.coprime_mul_iff_right]
              by_cases hms : Nat.Coprime k ((d * g / χ.conductor) * (r_j / g))
              · by_cases hkq : Nat.Coprime k χ.conductor
                · have hcop_dr : Nat.Coprime k (d * r_j) := hcop_iff.mpr ⟨hkq, hms⟩
                  have hcop_dg : Nat.Coprime k (d * g) := hcop_dr.coprime_dvd_right (mul_dvd_mul_left d hgdvd)
                  rw [ite_eq_left hcop_dr, ite_eq_left hms, dirichletChar_apply_eq_primitive χ k, ite_eq_left hcop_dg]
                · have hnot : ¬ Nat.Coprime k (d * r_j) := fun h => hkq (hcop_iff.mp h).1
                  have hchi0 : χ.primitiveCharacter (k : ZMod χ.conductor) = 0 :=
                    MulChar.map_nonunit χ.primitiveCharacter (mt (ZMod.isUnit_iff_coprime k χ.conductor).mp hkq)
                  rw [ite_eq_right hnot, ite_eq_left hms, hchi0]
                  cases conj_flag <;> simp
              · have hnot : ¬ Nat.Coprime k (d * r_j) := fun h => hms (hcop_iff.mp h).2
                rw [ite_eq_right hnot, ite_eq_right hms]
            have h1 := hrew_k r₁ hr₁_dvd β false
            have h2 := hrew_k r₂ hr₂_dvd (fun k => starRingEnd ℂ (β k)) true
            simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
            rw [norm_mul, h1, h2])
        have hfilt_odd : (d * g).divisors.filter (fun q => 1 < q) = (d * g).divisors.filter (fun q => 1 < q ∧ Odd q) := by
          ext q; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hq, h1⟩; exact ⟨hq, h1, hdg_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hq)⟩
          · rintro ⟨hq, h1, _⟩; exact ⟨hq, h1⟩
        rw [hfilt_odd] at hprim
        calc (1 / (Nat.totient (d * g) : ℝ)) * ‖_‖
            ≤ (1 / (Nat.totient (d * g) : ℝ)) * ∑ q ∈ (d * g).divisors.filter (fun q => 1 < q ∧ Odd q), _ :=
              mul_le_mul_of_nonneg_left hprim (by positivity)
          _ = ∑ q ∈ (d * g).divisors.filter (fun q => 1 < q ∧ Odd q), (1 / (Nat.totient (d * g) : ℝ)) * _ :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ q ∈ (d * g).divisors.filter (fun q => 1 < q ∧ Odd q),
                (1 / (Nat.totient (d * g / q) : ℝ)) * charVal (r₁ / g) (r₂ / g) (d * g / q) q := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqdvd : q ∣ d * g := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1
              have hqpos : 0 < q := by have := (Finset.mem_filter.mp hq).2.1; omega
              have hmpos : 0 < d * g / q := Nat.div_pos (Nat.le_of_dvd hdg1 hqdvd) hqpos
              have htot : (Nat.totient (d * g / q) : ℝ) * (Nat.totient q : ℝ) ≤ (Nat.totient (d * g) : ℝ) := by
                have h1 := totient_mul_ge_mul_totient (d * g / q) q
                rw [Nat.div_mul_cancel hqdvd] at h1; exact_mod_cast h1
              have hinv : 1 / (Nat.totient (d * g) : ℝ) ≤
                  (1 / (Nat.totient (d * g / q) : ℝ)) * (1 / (Nat.totient q : ℝ)) := by
                rw [one_div_mul_one_div]
                exact one_div_le_one_div_of_le
                  (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hmpos)) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hqpos))) htot
              dsimp only [charVal]; rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ => by positivity)
      -- Step 2b: Swap `d` with `(m = d * g / q, q)` and replace `r₁, r₂` by `s₁ = r₁ / g, s₂ = r₂ / g ∈ Icc 1 (R₂ / g)`!
      let M_max : ℕ := D₂ * g
      have hMmax_leX : M_max ≤ X := (Nat.mul_le_mul_left D₂ hg_le_G).trans hD2G_le_X
      have hMmax1 : 1 ≤ M_max := Nat.mul_pos (hD₁.trans hD) hg1
      have hswap_dm : ∀ s₁ s₂ : ℕ,
          ∑ d ∈ Dset, ∑ q ∈ (d * g).divisors.filter (fun q => 1 < q ∧ Odd q),
            (1 / (Nat.totient (d * g / q) : ℝ)) * charVal s₁ s₂ (d * g / q) q ≤
          ∑ m ∈ Finset.Icc 1 M_max, (1 / (Nat.totient m : ℝ)) *
            ∑ q ∈ (Finset.Icc 2 M_max).filter (fun q => Odd q), charVal s₁ s₂ m q := by
        intro s₁ s₂
        let S_src := Dset.sigma fun d => (d * g).divisors.filter (fun q => 1 < q ∧ Odd q)
        let S_tgt := Finset.Icc 1 M_max ×ˢ (Finset.Icc 2 M_max).filter (fun q => Odd q)
        have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => (x.1 * g / x.2, x.2)) ↑S_src := by
          rintro ⟨d₁, q₁⟩ hx₁ ⟨d₂, q₂⟩ hx₂ heq
          rcases Prod.mk.inj heq with ⟨hm, rfl⟩
          have h1 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1)
          have h2 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1)
          have hdg_eq : d₁ * g = d₂ * g := by rw [← h1, ← h2, hm]
          have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hg1 hdg_eq
          subst hd_eq; rfl
        have hsub : S_src.image (fun x : Σ _ : ℕ, ℕ => (x.1 * g / x.2, x.2)) ⊆ S_tgt := by
          intro p hp
          obtain ⟨⟨d, q⟩, hx, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hdS, hqF⟩ := Finset.mem_sigma.mp hx
          have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hdS).1
          have hqdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hqF).1
          have hqgt1 := (Finset.mem_filter.mp hqF).2.1
          have hqodd := (Finset.mem_filter.mp hqF).2.2
          have hdg1 : 1 ≤ d * g := Nat.mul_pos (hD₁.trans hdI.1) hg1
          have hdg_le : d * g ≤ M_max := Nat.mul_le_mul_right g hdI.2
          exact Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdg1 hqdvd) (by omega), (Nat.div_le_self _ _).trans hdg_le⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqgt1, (Nat.le_of_dvd hdg1 hqdvd).trans hdg_le⟩, hqodd⟩⟩
        calc ∑ d ∈ Dset, ∑ q ∈ (d * g).divisors.filter (fun q => 1 < q ∧ Odd q), _
            = ∑ x ∈ S_src, (1 / (Nat.totient (x.1 * g / x.2) : ℝ)) * charVal s₁ s₂ (x.1 * g / x.2) x.2 := by
              dsimp only [S_src]; rw [Finset.sum_sigma]
          _ = ∑ p ∈ S_src.image (fun x : Σ _ : ℕ, ℕ => (x.1 * g / x.2, x.2)),
                (1 / (Nat.totient p.1 : ℝ)) * charVal s₁ s₂ p.1 p.2 := by
              symm
              exact Finset.sum_image (f := fun p : ℕ × ℕ => (1 / (Nat.totient p.1 : ℝ)) * charVal s₁ s₂ p.1 p.2) hinj
          _ ≤ ∑ p ∈ S_tgt, (1 / (Nat.totient p.1 : ℝ)) * charVal s₁ s₂ p.1 p.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
          _ = ∑ m ∈ Finset.Icc 1 M_max, (1 / (Nat.totient m : ℝ)) *
                ∑ q ∈ (Finset.Icc 2 M_max).filter (fun q => Odd q), charVal s₁ s₂ m q := by
              dsimp only [S_tgt]; rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun m _ => by dsimp only; rw [Finset.mul_sum]
      -- Step 2c: Bound `∑_{q ∈ (Icc 2 M_max).filter Odd} charVal s₁ s₂ m q` in TWO zones (`q ≤ G_sw` and `q > G_sw`).
      have hQ_bound : ∀ s₁ ∈ Finset.Icc 1 (R₂ / g), ∀ s₂ ∈ Finset.Icc 1 (R₂ / g), ∀ m ∈ Finset.Icc 1 M_max,
          ∑ q ∈ (Finset.Icc 2 M_max).filter (fun q => Odd q), charVal s₁ s₂ m q ≤
            (m.divisors.card : ℝ) ^ 2 * (s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
              (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 3) +
            64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 17 / L := by
        intro s₁ hs₁ s₂ hs₂ m hm
        have hs₁1 : 1 ≤ s₁ := (Finset.mem_Icc.mp hs₁).1
        have hs₂1 : 1 ≤ s₂ := (Finset.mem_Icc.mp hs₂).1
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 2 M_max).filter (fun q => Odd q)) (fun q => q ≤ G_sw)]
        refine add_le_add ?_ ?_
        · -- Subcase A: `q ≤ G_sw`, `sw_coprime_char_sum_le_log` on BOTH `k₁` and `k₂`!
          have hq_pt : ∀ q ∈ ((Finset.Icc 2 M_max).filter (fun q => Odd q)).filter (fun q => q ≤ G_sw),
              charVal s₁ s₂ m q ≤
                (m.divisors.card : ℝ) ^ 2 * (s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                  (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 4) := by
            intro q hq
            obtain ⟨hqF, hq_le_sw⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqI, hq_odd⟩ := Finset.mem_filter.mp hqF
            have hqgt1 : 1 < q := by have := (Finset.mem_Icc.mp hqI).1; omega
            have hq_le_L : (q : ℝ) ≤ L := (by exact_mod_cast hq_le_sw : (q : ℝ) ≤ (G_sw : ℝ)).trans hGsw_le
            have : NeZero q := ⟨by omega⟩
            have hcard_prim : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card : ℝ) ≤
                (Nat.totient q : ℝ) := by
              have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ q)) (·.IsPrimitive)
              rw [Finset.card_univ, card_dirichletCharacter_eq_totient_ms] at h1; exact_mod_cast h1
            rw [hchar_eq]
            have htau1 : ((m * s₁).divisors.card : ℝ) ≤ (m.divisors.card : ℝ) * (s₁.divisors.card : ℝ) := by
              exact_mod_cast card_divisors_mul_le m s₁
            have htau2 : ((m * s₂).divisors.card : ℝ) ≤ (m.divisors.card : ℝ) * (s₂.divisors.card : ℝ) := by
              exact_mod_cast card_divisors_mul_le m s₂
            calc (1 / (Nat.totient q : ℝ)) * ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive), _
                ≤ (1 / (Nat.totient q : ℝ)) * ∑ _χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
                    ((((m * s₁).divisors.card : ℝ) * (3 * C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2)) *
                     (((m * s₂).divisors.card : ℝ) * (3 * C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2))) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ₀ hχ₀ => ?_) (by positivity)
                  have hχ_ne : χ₀ ≠ 1 := by
                    intro h1; have hc : χ₀.conductor = q := (Finset.mem_filter.mp hχ₀).2
                    rw [h1, DirichletCharacter.conductor_one] at hc; omega
                  exact mul_le_mul
                    (sw_coprime_char_sum_le_log hX2 hK₁ hK hK₂ hK₂X (Nat.mul_pos hm1 hs₁1) hL1 hCq1 hTauQ
                      hqgt1 hq_odd hq_le_L hβ_tau hβ_sw hχ_ne)
                    (sw_coprime_char_sum_le_log hX2 hK₁ hK hK₂ hK₂X (Nat.mul_pos hm1 hs₂1) hL1 hCq1 hTauQ
                      hqgt1 hq_odd hq_le_L hβ_tau hβ_sw hχ_ne)
                    (norm_nonneg _) (by positivity)
              _ = ((((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card : ℝ) / (Nat.totient q : ℝ)) *
                    (((m * s₁).divisors.card : ℝ) * ((m * s₂).divisors.card : ℝ) *
                      (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 4)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ 1 * (((m.divisors.card : ℝ) * (s₁.divisors.card : ℝ)) * ((m.divisors.card : ℝ) * (s₂.divisors.card : ℝ)) *
                    (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 4)) := by
                  refine mul_le_mul ((div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))).mpr hcard_prim) ?_
                    (by positivity) zero_le_one
                  gcongr
              _ = (m.divisors.card : ℝ) ^ 2 * (s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                    (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 4) := by ring
          have hcard_q : ((((Finset.Icc 2 M_max).filter (fun q => Odd q)).filter (fun q => q ≤ G_sw)).card : ℝ) ≤ L := by
            have hsub : ((Finset.Icc 2 M_max).filter (fun q => Odd q)).filter (fun q => q ≤ G_sw) ⊆ Finset.Icc 1 G_sw :=
              fun q hq => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1; omega,
                (Finset.mem_filter.mp hq).2⟩
            exact (by exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]) : _ ≤ (G_sw : ℝ)).trans hGsw_le
          calc ∑ q ∈ ((Finset.Icc 2 M_max).filter (fun q => Odd q)).filter (fun q => q ≤ G_sw), charVal s₁ s₂ m q
              ≤ ((((Finset.Icc 2 M_max).filter (fun q => Odd q)).filter (fun q => q ≤ G_sw)).card : ℝ) *
                  ((m.divisors.card : ℝ) ^ 2 * (s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                    (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 4)) := by
                exact (Finset.sum_le_sum hq_pt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
            _ ≤ L * ((m.divisors.card : ℝ) ^ 2 * (s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                  (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 4)) :=
                mul_le_mul_of_nonneg_right hcard_q (by positivity)
            _ = (m.divisors.card : ℝ) ^ 2 * (s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                  (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 3) := by field_simp [hLpos.ne']
        · -- Subcase B: `G_sw + 1 ≤ q ≤ M_max`, dyadic `mult_large_sieve_bilinear_Icc`!
          by_cases hnon : G_sw + 1 ≤ M_max
          · have hsub_q : ((Finset.Icc 2 M_max).filter (fun q => Odd q)).filter (fun q => ¬ q ≤ G_sw) ⊆
                Finset.Icc (G_sw + 1) M_max := fun q hq =>
              Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hq).2; omega,
                (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2⟩
            have hdyad := sum_Icc_le_dyadic_cover (A := G_sw + 1) (B := M_max) (by omega) hnon
              (f := charVal s₁ s₂ m) (fun q => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
              (M := 32 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L)
              (fun U₁ U₂ hU₁_ge hU_ord hU₂_le hU₂_M => by
                let β₁ : ℕ → ℂ := fun k => if Nat.Coprime k (m * s₁) then β k else 0
                let β₂ : ℕ → ℂ := fun k => if Nat.Coprime k (m * s₂) then β k else 0
                have hrew_q : ∀ q ∈ Finset.Icc U₁ U₂,
                    charVal s₁ s₂ m q = (1 / (Nat.totient q : ℝ)) *
                      ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
                        ‖∑ k ∈ Finset.Icc K₁ K₂, β₁ k * χ₀ (k : ZMod q)‖ *
                        ‖∑ k ∈ Finset.Icc K₁ K₂, β₂ k * χ₀ (k : ZMod q)‖ := by
                  intro q _; rw [hchar_eq]; congr 1
                  refine Finset.sum_congr rfl fun χ₀ _ => ?_
                  congr 1
                  · rw [Finset.sum_filter]; congr 1
                    refine Finset.sum_congr rfl fun k _ => by
                      dsimp only [β₁]; split_ifs
                      · rfl
                      · simp
                  · rw [Finset.sum_filter]; congr 1
                    refine Finset.sum_congr rfl fun k _ => by
                      dsimp only [β₂]; split_ifs
                      · rfl
                      · simp
                rw [Finset.sum_congr rfl hrew_q]
                have hLS := mult_large_sieve_bilinear_Icc hK hK (by omega : 1 ≤ U₁) hU_ord β₁ β₂
                have hL2_1 : ∑ k ∈ Finset.Icc K₁ K₂, ‖β₁ k‖ ^ 2 ≤ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 :=
                  (Finset.sum_le_sum fun k _ => by
                    dsimp only [β₁]; split_ifs
                    · exact le_rfl
                    · simp).trans hL2_β
                have hL2_2 : ∑ k ∈ Finset.Icc K₁ K₂, ‖β₂ k‖ ^ 2 ≤ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 :=
                  (Finset.sum_le_sum fun k _ => by
                    dsimp only [β₂]; split_ifs
                    · exact le_rfl
                    · simp).trans hL2_β
                have hKdiff : ((K₂ - K₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2 ≤ (K₁ : ℝ) + 8 * (U₁ : ℝ) ^ 2 := by
                  have h1 : ((K₂ - K₁ : ℕ) : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast (by omega : K₂ - K₁ ≤ K₁)
                  have h2 : (U₂ : ℝ) ^ 2 ≤ 4 * (U₁ : ℝ) ^ 2 := by
                    have := pow_le_pow_left₀ (Nat.cast_nonneg U₂) (by exact_mod_cast hU₂_le : (U₂ : ℝ) ≤ 2 * (U₁ : ℝ)) 2
                    linarith [show (2 * (U₁ : ℝ)) ^ 2 = 4 * (U₁ : ℝ) ^ 2 by ring]
                  linarith only [h1, h2]
                have hU₁_gt_L : L < (U₁ : ℝ) := hGsw_gt.trans_le (by exact_mod_cast hU₁_ge)
                have hU₁_pos : (0 : ℝ) < (U₁ : ℝ) := lt_trans hLpos hU₁_gt_L
                have hU₁_hi : (U₁ : ℝ) ≤ (K₁ : ℝ) / L := by
                  have h1 : (U₁ : ℝ) ≤ (D₂ : ℝ) * (g : ℝ) := by
                    have : U₁ ≤ D₂ * g := hU_ord.trans hU₂_M; exact_mod_cast this
                  have h2 : (D₂ : ℝ) * (g : ℝ) ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) * L :=
                    mul_le_mul hD_hi ((by exact_mod_cast hg_le_G : (g : ℝ) ≤ (G_sw : ℝ)).trans hGsw_le)
                      (Nat.cast_nonneg g) (by positivity)
                  have h3 : ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) * L ≤ (K₁ : ℝ) / L := by
                    rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hXpos _) hLpos]
                    calc (K₁ : ℝ) * L * L = (K₁ : ℝ) * L ^ 2 := by ring
                      _ ≤ (K₁ : ℝ) * (X : ℝ) ^ (ε / 10) := mul_le_mul_of_nonneg_left hL_sq_small (Nat.cast_nonneg K₁)
                  exact h1.trans (h2.trans h3)
                have hsq_b :
                    Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β₁ k‖ ^ 2) *
                    Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β₂ k‖ ^ 2) ≤
                    ((K₁ : ℝ) + 8 * (U₁ : ℝ) ^ 2) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) := by
                  have h1 : Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β₁ k‖ ^ 2) ≤
                      Real.sqrt (((K₁ : ℝ) + 8 * (U₁ : ℝ) ^ 2) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16)) :=
                    Real.sqrt_le_sqrt (mul_le_mul hKdiff hL2_1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
                  have h2 : Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β₂ k‖ ^ 2) ≤
                      Real.sqrt (((K₁ : ℝ) + 8 * (U₁ : ℝ) ^ 2) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16)) :=
                    Real.sqrt_le_sqrt (mul_le_mul hKdiff hL2_2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
                  exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
                    (Real.mul_self_sqrt (by positivity))
                calc _ ≤ (1 / (U₁ : ℝ)) * (((K₁ : ℝ) + 8 * (U₁ : ℝ) ^ 2) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16)) :=
                      (hLS.trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hsq_b (by positivity))
                  _ = 2 * ((K₁ : ℝ) ^ 2 / (U₁ : ℝ) + 8 * (U₁ : ℝ) * (K₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 := by
                      field_simp [hU₁_pos.ne']
                  _ ≤ 2 * ((K₁ : ℝ) ^ 2 / L + 8 * ((K₁ : ℝ) / L) * (K₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 := by
                      have hA : (K₁ : ℝ) ^ 2 / (U₁ : ℝ) ≤ (K₁ : ℝ) ^ 2 / L :=
                        div_le_div_of_nonneg_left (sq_nonneg _) hLpos hU₁_gt_L.le
                      gcongr
                  _ ≤ 32 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L := by
                      have hnn : 0 ≤ (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L := by positivity
                      linarith only [hnn, show 2 * ((K₁ : ℝ) ^ 2 / L + 8 * ((K₁ : ℝ) / L) * (K₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 =
                        18 * ((K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) by ring,
                        show 32 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L =
                        32 * ((K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) by ring])
            have hlog_dyad : ((Nat.log 2 (M_max / (G_sw + 1)) + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
              have h1 : 1 ≤ M_max / (G_sw + 1) := Nat.div_pos hnon (by omega)
              have h2 : M_max / (G_sw + 1) ≤ X := (Nat.div_le_self _ _).trans hMmax_leX
              refine (natLog2_add_one_le_two_one_add_log h1).trans ?_
              have h1R : (0 : ℝ) < ((M_max / (G_sw + 1) : ℕ) : ℝ) := by exact_mod_cast h1
              have h2R : ((M_max / (G_sw + 1) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
              linarith only [Real.log_le_log h1R h2R]
            calc ∑ q ∈ ((Finset.Icc 2 M_max).filter (fun q => Odd q)).filter (fun q => ¬ q ≤ G_sw), charVal s₁ s₂ m q
                ≤ ∑ q ∈ Finset.Icc (G_sw + 1) M_max, charVal s₁ s₂ m q :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun _ _ _ =>
                    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
              _ ≤ (2 * (1 + Real.log (X : ℝ))) * (32 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) :=
                  hdyad.trans (mul_le_mul_of_nonneg_right hlog_dyad (by positivity))
              _ = 64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 17 / L := by ring
          · have hemp : ((Finset.Icc 2 M_max).filter (fun q => Odd q)).filter (fun q => ¬ q ≤ G_sw) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro q hq
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
              have := (Finset.mem_filter.mp hq).2; omega
            rw [hemp, Finset.sum_empty]; positivity
      -- Step 2d: Sum over `m ∈ Icc 1 M_max`, then over `s₁, s₂ ∈ Icc 1 (R₂ / g)`!
      have hlogM_le : Real.log (M_max : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hMmax1) (by exact_mod_cast hMmax_leX)
      have hlogM_nn : 0 ≤ Real.log (M_max : ℝ) := Real.log_nonneg (by exact_mod_cast hMmax1)
      have hsum_m2 : ∑ m ∈ Finset.Icc 1 M_max, (m.divisors.card : ℝ) ^ 2 / (Nat.totient m : ℝ) ≤
          (1 + Real.log (X : ℝ)) ^ 8 :=
        (sum_divisors_sq_div_totient_le hMmax1).trans (pow_le_pow_left₀ (by linarith) (by linarith) 8)
      have hsum_m0 : ∑ m ∈ Finset.Icc 1 M_max, (1 : ℝ) / (Nat.totient m : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
        (sum_inv_totient_le hMmax1).trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      have hsum_s_bound : ∀ s₁ ∈ Finset.Icc 1 (R₂ / g), ∀ s₂ ∈ Finset.Icc 1 (R₂ / g),
          ∑ m ∈ Finset.Icc 1 M_max, (1 / (Nat.totient m : ℝ)) *
            ∑ q ∈ (Finset.Icc 2 M_max).filter (fun q => Odd q), charVal s₁ s₂ m q ≤
          (s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
            (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) +
          64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 19 / L := by
        intro s₁ hs₁ s₂ hs₂
        have hL13 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by decide)
        calc ∑ m ∈ Finset.Icc 1 M_max, (1 / (Nat.totient m : ℝ)) *
              ∑ q ∈ (Finset.Icc 2 M_max).filter (fun q => Odd q), charVal s₁ s₂ m q
            ≤ ∑ m ∈ Finset.Icc 1 M_max,
                (((m.divisors.card : ℝ) ^ 2 / (Nat.totient m : ℝ)) *
                  ((s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                    (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 3)) +
                 (1 / (Nat.totient m : ℝ)) * (64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 17 / L)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have h1 := mul_le_mul_of_nonneg_left (hQ_bound s₁ hs₁ s₂ hs₂ m hm)
                (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient m : ℝ))
              linarith only [h1, show (1 / (Nat.totient m : ℝ)) *
                ((m.divisors.card : ℝ) ^ 2 * (s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                  (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 3) +
                  64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 17 / L) =
                ((m.divisors.card : ℝ) ^ 2 / (Nat.totient m : ℝ)) *
                  ((s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                    (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 3)) +
                (1 / (Nat.totient m : ℝ)) * (64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 17 / L) by ring]
          _ = (∑ m ∈ Finset.Icc 1 M_max, (m.divisors.card : ℝ) ^ 2 / (Nat.totient m : ℝ)) *
                ((s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                  (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 3)) +
              (∑ m ∈ Finset.Icc 1 M_max, (1 : ℝ) / (Nat.totient m : ℝ)) *
                (64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 17 / L) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          _ ≤ (1 + Real.log (X : ℝ)) ^ 8 *
                ((s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                  (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L)) +
              (1 + Real.log (X : ℝ)) ^ 2 * (64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 17 / L) := by
              have hA : 9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 3 ≤
                  9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 / L :=
                div_le_div_of_nonneg_left (by positivity) hLpos hL13
              exact add_le_add (mul_le_mul hsum_m2 (mul_le_mul_of_nonneg_left hA (by positivity))
                (by positivity) (by positivity))
                (mul_le_mul_of_nonneg_right hsum_m0 (by positivity))
          _ = _ := by ring
      -- Step 2e: Map `(r₁, r₂)` injectively to `(r₁ / g, r₂ / g) ∈ Icc 1 (R₂ / g) ×ˢ Icc 1 (R₂ / g)`.
      have hmap_r :
          ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
            ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖ ≤
          ∑ s₁ ∈ Finset.Icc 1 (R₂ / g), ∑ s₂ ∈ Finset.Icc 1 (R₂ / g),
            ((s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
              (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) +
             64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 19 / L) := by
        have h1 :
            ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
              ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖ ≤
            ∑ r₁ ∈ Rset.filter (fun r => g ∣ r), ∑ r₂ ∈ Rset.filter (fun r => g ∣ r),
              ∑ d ∈ Dset, ∑ q ∈ (d * g).divisors.filter (fun q => 1 < q ∧ Odd q),
                (1 / (Nat.totient (d * g / q) : ℝ)) * charVal (r₁ / g) (r₂ / g) (d * g / q) q := by
          have hsub2 : ∀ r₁, Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g) ⊆ Rset.filter (fun r => g ∣ r) :=
            fun _ _ hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
          calc ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
                ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖
              ≤ ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r), ∑ r₂ ∈ Rset.filter (fun r => g ∣ r),
                  ∑ q ∈ (d * g).divisors.filter (fun q => 1 < q ∧ Odd q),
                    (1 / (Nat.totient (d * g / q) : ℝ)) * charVal (r₁ / g) (r₂ / g) (d * g / q) q :=
                Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r₁ hr₁ =>
                  (Finset.sum_le_sum fun r₂ hr₂ => hinner_prim d hd r₁ hr₁ r₂ hr₂).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg (hsub2 r₁) fun _ _ _ =>
                      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
                        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
            _ = ∑ r₁ ∈ Rset.filter (fun r => g ∣ r), ∑ r₂ ∈ Rset.filter (fun r => g ∣ r),
                  ∑ d ∈ Dset, _ := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
        have hinj_r : Set.InjOn (fun r : ℕ => r / g) ↑(Rset.filter (fun r => g ∣ r)) := by
          intro r₁ h1 r₂ h2 heq
          have h1' := Nat.div_mul_cancel (Finset.mem_filter.mp h1).2
          have h2' := Nat.div_mul_cancel (Finset.mem_filter.mp h2).2
          dsimp only at heq
          rw [← h1', ← h2', heq]
        have hsub_r : (Rset.filter (fun r => g ∣ r)).image (fun r => r / g) ⊆ Finset.Icc 1 (R₂ / g) := by
          intro s hs
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hrR, hg_dvd⟩ := Finset.mem_filter.mp hr
          have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hrR).1
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg1, Nat.div_le_div_right hrI.2⟩
        let G_s : ℕ → ℕ → ℝ := fun s₁ s₂ =>
          ∑ d ∈ Dset, ∑ q ∈ (d * g).divisors.filter (fun q => 1 < q ∧ Odd q),
            (1 / (Nat.totient (d * g / q) : ℝ)) * charVal s₁ s₂ (d * g / q) q
        have hGs_nn : ∀ s₁ s₂, 0 ≤ G_s s₁ s₂ := fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        calc ∑ d ∈ Dset, _ ≤ ∑ r₁ ∈ Rset.filter (fun r => g ∣ r), ∑ r₂ ∈ Rset.filter (fun r => g ∣ r), G_s (r₁ / g) (r₂ / g) := h1
          _ = ∑ s₁ ∈ (Rset.filter (fun r => g ∣ r)).image (fun r => r / g),
                ∑ s₂ ∈ (Rset.filter (fun r => g ∣ r)).image (fun r => r / g), G_s s₁ s₂ := by
              rw [Finset.sum_image hinj_r]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_image hinj_r).symm
          _ ≤ ∑ s₁ ∈ Finset.Icc 1 (R₂ / g), ∑ s₂ ∈ Finset.Icc 1 (R₂ / g), G_s s₁ s₂ :=
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ => Finset.sum_nonneg fun _ _ => hGs_nn _ _).trans
                (Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ => hGs_nn _ _)
          _ ≤ ∑ s₁ ∈ Finset.Icc 1 (R₂ / g), ∑ s₂ ∈ Finset.Icc 1 (R₂ / g),
                ((s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                  (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) +
                 64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 19 / L) :=
              Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₂ hs₂ =>
                (hswap_dm s₁ s₂).trans (hsum_s_bound s₁ hs₁ s₂ hs₂)
      by_cases hRg0 : R₂ / g = 0
      · have hemp : Finset.Icc 1 (R₂ / g) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty] at hmap_r
        exact (mul_le_mul_of_nonneg_left hmap_r (by positivity)).trans (by rw [mul_zero]; positivity)
      · have hRg1 : 1 ≤ R₂ / g := Nat.one_le_iff_ne_zero.mpr hRg0
        have hRgX : R₂ / g ≤ X := (Nat.div_le_self R₂ g).trans hR₂X
        have hRg_le : ((R₂ / g : ℕ) : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) :=
          (Nat.cast_div_le : ((R₂ / g : ℕ) : ℝ) ≤ (R₂ : ℝ) / (g : ℝ)).trans
            (div_le_div_of_nonneg_right (by exact_mod_cast hR₂) hg_pos.le)
        have hsum_tau_s : ∑ s ∈ Finset.Icc 1 (R₂ / g), (s.divisors.card : ℝ) ≤
            (2 * (R₁ : ℝ) / (g : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
          have h1 : ∑ s ∈ Finset.Icc 1 (R₂ / g), (s.divisors.card : ℝ) ≤
              ((R₂ / g : ℕ) : ℝ) * (1 + Real.log ((R₂ / g : ℕ) : ℝ)) ^ 2 := by
            simpa [show (2 : ℕ) ^ 1 = 2 by decide] using sum_divisors_card_pow_le 1 (R₂ / g) hRg1
          have hlog_le : Real.log ((R₂ / g : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hRg1) (by exact_mod_cast hRgX)
          have hlog_nn : 0 ≤ Real.log ((R₂ / g : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hRg1)
          exact h1.trans (mul_le_mul hRg_le (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (by positivity))
        have hsum_s_eval :
            ∑ s₁ ∈ Finset.Icc 1 (R₂ / g), ∑ s₂ ∈ Finset.Icc 1 (R₂ / g),
              ((s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) +
               64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 19 / L) ≤
            (4 * (R₁ : ℝ) ^ 2 / (g : ℝ) ^ 2) *
              ((9 * C_q ^ 4 + 64) * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 20 / L) := by
          have hrew :
              ∑ s₁ ∈ Finset.Icc 1 (R₂ / g), ∑ s₂ ∈ Finset.Icc 1 (R₂ / g),
                ((s₁.divisors.card : ℝ) * (s₂.divisors.card : ℝ) *
                  (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) +
                 64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 19 / L) =
              (∑ s ∈ Finset.Icc 1 (R₂ / g), (s.divisors.card : ℝ)) ^ 2 *
                (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) +
              ((R₂ / g : ℕ) : ℝ) ^ 2 * (64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 19 / L) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            congr 1
            · rw [sq (∑ s ∈ Finset.Icc 1 (R₂ / g), (s.divisors.card : ℝ)), Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s₁ _ => ?_
              rw [Finset.sum_mul]
            · ring
          rw [hrew]
          have hA : (∑ s ∈ Finset.Icc 1 (R₂ / g), (s.divisors.card : ℝ)) ^ 2 ≤
              (4 * (R₁ : ℝ) ^ 2 / (g : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 4 := by
            have := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum_tau_s 2
            linarith only [this, show ((2 * (R₁ : ℝ) / (g : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2) ^ 2 =
              (4 * (R₁ : ℝ) ^ 2 / (g : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 4 by ring]
          have hB : ((R₂ / g : ℕ) : ℝ) ^ 2 ≤ 4 * (R₁ : ℝ) ^ 2 / (g : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg _) hRg_le 2
            linarith only [this, show (2 * (R₁ : ℝ) / (g : ℝ)) ^ 2 = 4 * (R₁ : ℝ) ^ 2 / (g : ℝ) ^ 2 by ring]
          have hp19 : (1 + Real.log (X : ℝ)) ^ 19 ≤ (1 + Real.log (X : ℝ)) ^ 20 := pow_le_pow_right₀ h1logX (by decide)
          calc _ ≤ ((4 * (R₁ : ℝ) ^ 2 / (g : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ 4) *
                    (9 * C_q ^ 4 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 16 / L) +
                  (4 * (R₁ : ℝ) ^ 2 / (g : ℝ) ^ 2) * (64 * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 20 / L) := by gcongr
            _ = (4 * (R₁ : ℝ) ^ 2 / (g : ℝ) ^ 2) *
                  ((9 * C_q ^ 4 + 64) * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 20 / L) := by ring
        calc ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) * _
            ≤ ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) *
                ((4 * (R₁ : ℝ) ^ 2 / (g : ℝ) ^ 2) *
                  ((9 * C_q ^ 4 + 64) * (K₁ : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 20 / L)) :=
              mul_le_mul_of_nonneg_left (hmap_r.trans hsum_s_eval) (by positivity)
          _ = (1 / (g : ℝ)) * ((36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 20 / L) := by
              field_simp [hD₁_pos.ne', hR₁_pos.ne', hg_pos.ne']; ring
    have hsub_g : Gset.filter (fun g => g ≤ G_sw) ⊆ Finset.Icc 1 R₂ := fun g hg =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).1; omega,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).2⟩
    have hharm : ∑ g ∈ Finset.Icc 1 R₂, (1 : ℝ) / (g : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      have hR₂1 : 1 ≤ R₂ := hR₁.trans hR
      have hlogR : Real.log (R₂ : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hR₂1) (by exact_mod_cast hR₂X)
      exact (harmonic_sum_le_one_add_log hR₂1).trans (by linarith only [hlogR])
    calc ∑ g ∈ Gset.filter (fun g => g ≤ G_sw), _
        ≤ ∑ g ∈ Gset.filter (fun g => g ≤ G_sw),
            (1 / (g : ℝ)) * ((36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 20 / L) :=
          Finset.sum_le_sum hfor_g
      _ ≤ ∑ g ∈ Finset.Icc 1 R₂,
            (1 / (g : ℝ)) * ((36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 20 / L) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_g fun _ _ _ => by positivity
      _ = (∑ g ∈ Finset.Icc 1 R₂, (1 : ℝ) / (g : ℝ)) *
            ((36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 20 / L) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + Real.log (X : ℝ)) *
            ((36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 20 / L) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = (36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 21 / L := by ring
  -- Step 3: Combine `hTail` and `hSmallG`!
  have hL34 : L ^ ((3 : ℝ) / 4) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)).trans_eq (Real.rpow_one L)
  have hTail' : 64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 17 / L ^ ((3 : ℝ) / 4) ≤
      64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 21 / L ^ ((3 : ℝ) / 4) := by
    have hp17 : (1 + Real.log (X : ℝ)) ^ 17 ≤ (1 + Real.log (X : ℝ)) ^ 21 := pow_le_pow_right₀ h1logX (by decide)
    gcongr
  have hSmallG' : (36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 21 / L ≤
      (36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 21 / L ^ ((3 : ℝ) / 4) :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos _) hL34
  have hsplit_G :
      ∑ g ∈ Gset, ((g : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) *
        ∑ d ∈ Dset, ∑ r₁ ∈ Rset.filter (fun r => g ∣ r),
          ∑ r₂ ∈ Rset.filter (fun r => g ∣ r ∧ Nat.gcd r₁ r = g), ‖innerSum d r₁ r₂‖ =
      (∑ g ∈ Gset.filter (fun g => g ≤ G_sw), _) + (∑ g ∈ Gset.filter (fun g => ¬ g ≤ G_sw), _) :=
    (Finset.sum_filter_add_sum_filter_not Gset (fun g => g ≤ G_sw) _).symm
  rw [hsplit_G] at htri_all
  linarith only [htri_all, hTail, hSmallG, hTail', hSmallG',
    show (36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 21 / L ^ ((3 : ℝ) / 4) +
      64 * C_q * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 21 / L ^ ((3 : ℝ) / 4) =
      (64 * C_q + 36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) *
        (1 + Real.log (X : ℝ)) ^ 21 / L ^ ((3 : ℝ) / 4) by ring]

/-- Complete unconditional clearance of Stage-1 main-term difference `M_1 - M_3` (ZERO `X^η` loss!):
for ANY `A_mt ≥ 1` and `B_L ≥ 2 * A_mt + 40`,
`‖mainTermDiffSumBfi Dset Rset γr K₁ K₂ β‖ ≤ (K₁^2 / D₁) / (Real.log X)^A_mt`. -/
theorem main_term_diff_bound_bfi (a : ℤ) (ε A_mt B_L : ℝ)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hA : 1 ≤ A_mt) (hBL : 2 * A_mt + 40 ≤ B_L) :
    ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
      ∀ (X K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
        X₀ ≤ (X : ℝ) →
        1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ → K₂ ≤ X →
        1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
        1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ → R₂ ≤ X →
        (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
        ∀ (β : ℕ → ℂ) (γr : ℕ → ℝ),
          (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
          HasLogSW K₁ ((Real.log (X : ℝ)) ^ B_L) β →
          (∀ r, |γr r| ≤ 1) →
          ‖mainTermDiffSumBfi
              ((Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs))
              ((Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs))
              γr K₁ K₂ β‖ ≤
            ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ A_mt := by
  obtain ⟨C_q, hCq1, hTauQ⟩ := exists_const_tau_le_rpow_quarter
  let K_c : ℝ := (64 * C_q + 36 * C_q ^ 4 + 256) * (2 : ℝ) ^ (21 : ℕ)
  have hBL_pos : 0 < B_L := by linarith
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp (max 2000 K_c) ≤ x ∧ ((Real.log x) ^ B_L) ^ 2 ≤ x ^ (ε / 10) := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (2 * B_L) ≤ x ^ (ε / 10) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (2 * B_L) (show (0 : ℝ) < ε / 10 by positivity)).bound zero_lt_one
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2)] with x hx hxe
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
      have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog (2 * B_L)),
        Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le (ε / 10)), one_mul] at hx
      exact hx
    filter_upwards [eventually_ge_atTop (Real.exp (max 2000 K_c)), h1] with x h0 h1'
    have hlog_pos : 0 < Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) h0; rw [Real.log_exp] at this; linarith [le_max_left 2000 K_c]
    have hsq : ((Real.log x) ^ B_L) ^ 2 = (Real.log x) ^ (2 * B_L) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]; congr 1; push_cast; ring
    exact ⟨h0, hsq ▸ h1'⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 2000), le_max_right _ _, ?_⟩
  intro X K₁ K₂ D₁ D₂ R₁ R₂ hX hK₁ hK hK₂ hK₂X hD₁ hD hD₂ hR₁ hR hR₂ hR₂X hD_hi β γr hβ_tau hβ_sw hγr
  obtain ⟨hX_expKc, hL_sq⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hX_expKc
  have hlogX_ge : max 2000 K_c ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp (max 2000 K_c)]; exact Real.log_le_log (Real.exp_pos _) hX_expKc
  have hlogX_2000 : 2000 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogX_ge
  have hlogX_Kc : K_c ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_2000]
  have hL1 : 1 ≤ (Real.log (X : ℝ)) ^ B_L := Real.one_le_rpow (by linarith only [hlogX_2000]) hBL_pos.le
  have hmain := mainTermDiffSumBfi_explicit_bound (a := a) hε hε_le hX_exp hL1 hL_sq hCq1 hTauQ
    hK₁ hK hK₂ hK₂X hD₁ hD hD₂ hR₁ hR hR₂ hR₂X hD_hi hβ_tau hβ_sw hγr
  have h1l21 : (1 + Real.log (X : ℝ)) ^ 21 ≤ (2 : ℝ) ^ (21 : ℕ) * (Real.log (X : ℝ)) ^ (21 : ℕ) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [hlogX_2000]) (by linarith only [hlogX_2000]) 21
  have hL34_eq : ((Real.log (X : ℝ)) ^ B_L) ^ ((3 : ℝ) / 4) = (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4 * B_L) := by
    rw [← Real.rpow_mul hlogX_pos.le]; congr 1; ring
  have hpow_dom : K_c * (Real.log (X : ℝ)) ^ (21 : ℕ) * (Real.log (X : ℝ)) ^ A_mt ≤
      (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4 * B_L) := by
    calc K_c * (Real.log (X : ℝ)) ^ (21 : ℕ) * (Real.log (X : ℝ)) ^ A_mt
        ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (21 : ℕ) * (Real.log (X : ℝ)) ^ A_mt := by gcongr
      _ = (Real.log (X : ℝ)) ^ (A_mt + 22) := by
          rw [show A_mt + 22 = 1 + ((21 : ℕ) : ℝ) + A_mt by push_cast; ring,
            Real.rpow_add hlogX_pos, Real.rpow_add hlogX_pos, Real.rpow_one, Real.rpow_natCast]
      _ ≤ (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4 * B_L) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_2000]) (by linarith only [hA, hBL])
  refine hmain.trans ?_
  rw [hL34_eq]
  calc (64 * C_q + 36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 21 /
          (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4 * B_L)
      ≤ (64 * C_q + 36 * C_q ^ 4 + 256) * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) *
          ((2 : ℝ) ^ (21 : ℕ) * (Real.log (X : ℝ)) ^ (21 : ℕ)) / (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4 * B_L) := by gcongr
    _ = (K₁ : ℝ) ^ 2 / (D₁ : ℝ) *
          (K_c * (Real.log (X : ℝ)) ^ (21 : ℕ) / (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4 * B_L)) := by
          dsimp only [K_c]; ring
    _ ≤ ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 / (Real.log (X : ℝ)) ^ A_mt) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos _) (Real.rpow_pos_of_pos hlogX_pos _), one_mul]
          exact hpow_dom
    _ = ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ A_mt := by ring

end
end Bfi47
