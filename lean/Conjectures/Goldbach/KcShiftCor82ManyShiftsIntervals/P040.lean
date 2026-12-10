import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.ChowlaHadicMomentTransfer

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Herm.
Source SHA256 67d1ede708d8acdbadcd1c0d399a9411743ff6b2d0bc07008f7ac060fa3df792; Git blob 70eb1825fe8861b80a98480d5229960af50c7815.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# The transition with the weight `h(a) conj(h(b))` is Hermitian

Forked from `H_min_conj_symm` (Minor/Red/Common.lean) and `KA_herm` (Minor/Red/Excision.lean)
of KcTargetThm26BilinearV2 (main), with the shift `N : ℤ` and the weight `h`.
-/

namespace KcShiftTII
namespace C2Red

lemma Hmin_conj_symm {x : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ} {Y : ℕ}
    (hψ_even : ∀ u, ψ (-u) = ψ u) (t : ℤ) (a b : ℕ) :
    Hmin x N ψ A₀ Y (-t) b a = star (Hmin x N ψ A₀ Y t a b) := by
  unfold Hmin
  by_cases hH : N ∣ t
  · have hHneg : N ∣ (-t) := dvd_neg.mpr hH
    simp only [hHneg, hH, ↓reduceIte]
    have hψ_eq : ψ (((-t : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))) = ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) := by
      rw [Int.cast_neg, neg_div, hψ_even]
    have hdiv_neg : (-t) / N = -(t / N) := Int.neg_ediv_of_dvd hH
    have hconj :
        (starRingEnd ℂ) (MeasureTheory.integral
            (MeasureTheory.volume.restrict (minorArcs (Real.log x) A₀ Y))
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))) =
          MeasureTheory.integral (MeasureTheory.volume.restrict (minorArcs (Real.log x) A₀ Y))
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              ((((-t) / N - (a : ℤ) + (b : ℤ)) : ℤ) : ℂ))) := by
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
      dsimp only
      rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_mul]
      simp only [Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, hdiv_neg]
      congr 1; push_cast; ring
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hψ_eq, hconj]
  · have hHneg : ¬ (N ∣ (-t)) := fun h => hH (dvd_neg.mp h)
    simp only [hHneg, hH, ↓reduceIte, star_zero]

lemma KA_herm {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ}
    {J D Y g : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u) (u u' : (ℕ × ℕ) × ℕ) :
    KA x N k lam η ψ A₀ h J D Y g u' u = star (KA x N k lam η ψ A₀ h J D Y g u u') := by
  classical
  unfold KA KT
  by_cases hg : goodState x N k lam D Y u.2 (rFib N g u.1) ∧
      goodState x N k lam D Y u'.2 (rFib N g u'.1)
  · have hg' : goodState x N k lam D Y u'.2 (rFib N g u'.1) ∧
        goodState x N k lam D Y u.2 (rFib N g u.1) := ⟨hg.2, hg.1⟩
    simp only [hg, and_self, ↓reduceIte]
    set d := Nat.gcd u.2 u'.2
    have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
    set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
      simp only [detv]; ring
    simp only [hd_symm, hdet_symm]
    by_cases hcond : u.2 / d ∈ AY x N k lam Y ∧ u'.2 / d ∈ AY x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
        (d : ℤ) ∣ detv
    · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
      simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hneg_dvd,
        and_self, ↓reduceIte]
      have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := Int.neg_ediv_of_dvd hcond.2.2.2.2
      rw [hdiv_neg, Hmin_conj_symm hψ_even (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
      simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    · have hcond' : ¬ (u'.2 / d ∈ AY x N k lam Y ∧ u.2 / d ∈ AY x N k lam Y ∧ D ≤ d ∧
          d < 2 * D ∧ (d : ℤ) ∣ (-detv)) := by
        intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
      simp only [hcond, hcond', ↓reduceIte, star_zero]
  · have hg' : ¬ (goodState x N k lam D Y u'.2 (rFib N g u'.1) ∧
        goodState x N k lam D Y u.2 (rFib N g u.1)) := fun h => hg ⟨h.2, h.1⟩
    simp only [hg, hg', ↓reduceIte, star_zero]

end C2Red
end KcShiftTII

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface.
Source SHA256 b0ceaa80da5b153e9593b986be8da3859e9f087d331499295c96ca7a5d96d48e; Git blob 3c58950a65d1affbbdf373b54bce43bc2f656d40.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-!
# Interface of the minor-arc reduction (prop34h_of_blocks), blocks 2 and 3

Block 2 (`Lem93ShiftStmt`): the dyadic decomposition of Lemma 9.3 / (5.2) at the shift with the
weight `h`: the primitive minor-arc sum `SminPrim` equals `Σ_D (V²/D) pairTD D` up to
`O(V² X Y L^(-E))`.  The endpoint vector is `fD` with `star ∘ α`, so that
`star (fD u) * KT u u' * fD u'` carries `α m * star (α r) * β n * star (β s)`.

Block 3 (`SDSumStmt`): the second half of (I.10.5): with
`s_D = κ_J #C_D / (D Y)`, `C_D` the products `c ≤ 8 D Y` of `J + 1` marks with `D Y M₁ ≤ c b`,
one has `Σ_D s_D^(1 - 1/(2R)) ≤ C` over the dyadic scales.
-/

namespace KcShiftTII
namespace C2Red

open Classical

/-- The dyadic scales `D = 2^r`, `exp(J λ₁)/2 ≤ D ≤ (4Y)^(2J)`. -/
noncomputable def DyadicR (x ι : ℝ) (lam : ℕ → ℝ) (Y : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 ((4 * Y) ^ (2 * Jpar x ι)) + 1)).filter
    (fun r => Real.exp ((Jpar x ι : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ))

/-- `pairT` at the scale `D`, as in `MinBadShiftStmt`, with the endpoint vector of `star ∘ α`. -/
noncomputable def pairTD (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (h : ℕ → ℂ) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          KT x N k lam η ψ A₀ h (Jpar x ι) D Y u u' *
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u'

/-- The primitive part of `Q^min_Y` (3.6), with rough `m, r` and the weight `h(a) conj(h(b))`. -/
noncomputable def SminPrim (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ : ℝ)
    (h : ℕ → ℂ) (a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) : ℂ :=
  ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
    ∑ m ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ r ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n then
        ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
      else 0

/-- Block 2: Lemma 9.3 at the shift with the weight `h`, summed over the dyadic scales. -/
def Lem93ShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Block 1 (owner KSC2R): (3.3) to (3.6) at the shift with the weight `h`: `Q_Y - Q^maj_Y` is
the primitive minor-arc sum up to `O(V² X Y L^(-E))`; to be proved from Lem32, Lem35, Lem36. -/
def ExciseShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- The products of `J + 1` marks counted in `s_D`. -/
noncomputable def CsetD (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (8 * D * Y)).filter (fun c => isProdCard x N k lam (J + 1) c ∧ D * Y * M₁ ≤ c * b)

/-- Block 3: the second half of (I.10.5) with Hölder's inequality over the scales. -/
def SDSumStmt : Prop :=
  ∀ (θ₂ ι ϱ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    2 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ Y M₁ b : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty → 1 ≤ M₁ → b ≤ 2 * M₁ →
    ∑ r ∈ DyadicR x ι lam Y,
      (kappaJ x N k lam (Jpar x ι) *
          ((CsetD x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ C'

end C2Red
end KcShiftTII

end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.NormF.
Source SHA256 ad06cb1aa6ef8b316db51610ede6d05822e2f659d4e5acaf7bae48561172f915; Git blob dca6e3b2688ca6ebc044f0792026ee8249f08596.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-!
# The norm of the endpoint vector (first half of (I.10.5))

`Σ_g Σ_{u ∈ states of g} |f_D(u)|² ≤ A² B² · #I_M · #I_N · #C`, where `I_M` are the rough `m` in
`(a, b]`, `I_N` the `n ∈ (c₂, d₂]` with `β n ≠ 0`, and `C` the products `c ≤ 8 D Y` of `J + 1`
marks with `c b ≥ D Y M₁`: a state with `f_D ≠ 0` is determined by `(c, m, n)`, its position
being `(c m, n)`, and its fibre by the position, which is prime to `N`.
-/

namespace KcShiftTII
namespace C2Red

open Finset Classical

lemma mem_stateSet_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    {u : (ℕ × ℕ) × ℕ} :
    u ∈ stateSet x N k lam J D Y M₁ M₂ g ↔
      u.1 ∈ (boxD D Y M₁ M₂).filter (inFiber N g) ∧ u.2 ∈ u.1.1.divisors ∧
        u.2 ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) u.2 := by
  classical
  unfold stateSet
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, hv, c, hc, rfl⟩; exact ⟨hv, hc.1, hc.2⟩
  · rintro ⟨hv, hc1, hc2⟩; exact ⟨u.1, hv, u.2, ⟨hc1, hc2⟩, rfl⟩

theorem normSq_fD_le {x ζ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ a b c₂ d₂ : ℕ}
    {α β : ℕ → ℂ} {A B : ℝ} (hN : N ≠ 0) (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ n, ‖β n‖ ≤ B)
    (hcop : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, fD x ζ a b c₂ d₂ α β u ≠ 0 →
      Nat.Coprime u.1.1 N.natAbs) :
    (∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g,
        ‖fD x ζ a b c₂ d₂ α β u‖ ^ 2) ≤
      A ^ 2 * B ^ 2 *
        ((((Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))).card
          : ℕ) : ℝ) *
        ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) *
        ((((Finset.Icc 1 (8 * D * Y)).filter (fun c => isProdCard x N k lam (J + 1) c ∧
          D * Y * M₁ ≤ c * b)).card : ℕ) : ℝ) := by
  classical
  set f := fD x ζ a b c₂ d₂ α β
  set S := fun g => stateSet x N k lam J D Y M₁ M₂ g
  set Im := (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
  set In := (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)
  set Cs := (Finset.Icc 1 (8 * D * Y)).filter (fun c => isProdCard x N k lam (J + 1) c ∧
    D * Y * M₁ ≤ c * b)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hα 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hβ 0)
  set Act := (Finset.range N.natAbs).sigma (fun g => (S g).filter (fun u => f u ≠ 0))
  have hfval : ∀ u, f u ≠ 0 → (u.1.1 / u.2) ∈ Im ∧ u.1.2 ∈ Finset.Ioc c₂ d₂ ∧
      f u = α (u.1.1 / u.2) * β u.1.2 := by
    intro u hu
    simp only [f, fD] at hu ⊢
    split_ifs at hu ⊢ with hc
    · exact ⟨hc.1, hc.2, rfl⟩
    · exact absurd rfl hu
  have hsum : (∑ g ∈ Finset.range N.natAbs, ∑ u ∈ S g, ‖f u‖ ^ 2) =
      ∑ p ∈ Act, ‖f p.2‖ ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs with h
    · rfl
    · push Not at h; rw [h, norm_zero]; ring
  have hle : ∀ p ∈ Act, ‖f p.2‖ ^ 2 ≤ A ^ 2 * B ^ 2 := by
    intro p hp
    have hp2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    obtain ⟨_, _, he⟩ := hfval p.2 hp2
    rw [he, norm_mul, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hα _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hβ _) 2) (by positivity) (by positivity)
  have hmap : ∀ p ∈ Act, (p.2.2, p.2.1.1 / p.2.2, p.2.1.2) ∈ Cs ×ˢ Im ×ˢ In := by
    intro p hp
    obtain ⟨hg, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨huS, hne⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hm, hn, he⟩ := hfval p.2 hne
    obtain ⟨hv, hdiv, hc8, hpc⟩ := mem_stateSet_iff.mp huS
    have hbox := (Finset.mem_filter.mp hv).1
    unfold boxD at hbox
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hbox
    have hcpos : 0 < p.2.2 := Nat.pos_of_mem_divisors hdiv
    have hdvd : p.2.2 ∣ p.2.1.1 := Nat.dvd_of_mem_divisors hdiv
    have hmb : p.2.1.1 / p.2.2 ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨hm, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcpos, hc8⟩, hpc, ?_⟩
      calc D * Y * M₁ ≤ p.2.1.1 := hbox.1.1
        _ = p.2.2 * (p.2.1.1 / p.2.2) := (Nat.mul_div_cancel' hdvd).symm
        _ ≤ p.2.2 * b := Nat.mul_le_mul_left _ hmb
    · refine Finset.mem_filter.mpr ⟨hn, ?_⟩
      intro h0; apply hne; rw [he, h0, mul_zero]
  have hinj : Set.InjOn (fun p : (_ : ℕ) × ((ℕ × ℕ) × ℕ) => (p.2.2, p.2.1.1 / p.2.2, p.2.1.2))
      (Act : Set ((_ : ℕ) × ((ℕ × ℕ) × ℕ))) := by
    intro p hp q hq hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hc, hm, hn⟩ := hpq
    obtain ⟨hgp, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hgq, hq2⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hpS, hpne⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hqS, hqne⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hvp, hdp, _, _⟩ := mem_stateSet_iff.mp hpS
    obtain ⟨hvq, hdq, _, _⟩ := mem_stateSet_iff.mp hqS
    have hx : p.2.1.1 = q.2.1.1 := by
      calc p.2.1.1 = p.2.2 * (p.2.1.1 / p.2.2) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdp)).symm
        _ = q.2.2 * (q.2.1.1 / q.2.2) := by rw [hm, hc]
        _ = q.2.1.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdq)
    have hu : p.2 = q.2 := Prod.ext (Prod.ext hx hn) hc
    have hcp := hcop p.1 p.2 hpS hpne
    have hfp := (Finset.mem_filter.mp hvp).2.1
    have hfq := (Finset.mem_filter.mp hvq).2.1
    rw [hu] at hfp
    have hd : N ∣ ((q.1 : ℤ) - (p.1 : ℤ)) * (q.2.1.1 : ℤ) := by
      have := dvd_sub hfp hfq
      have e : ((q.2.1.2 : ℤ) - (p.1 : ℤ) * (q.2.1.1 : ℤ)) -
          ((q.2.1.2 : ℤ) - (q.1 : ℤ) * (q.2.1.1 : ℤ)) = ((q.1 : ℤ) - (p.1 : ℤ)) * (q.2.1.1 : ℤ) := by
        ring
      rwa [e] at this
    have hcop' : IsCoprime N (q.2.1.1 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      rw [hu] at hcp
      simpa [Int.gcd, Int.natAbs_natCast] using hcp
    have hd2 : N ∣ (q.1 : ℤ) - (p.1 : ℤ) := hcop'.dvd_of_dvd_mul_right hd
    have hlp := Finset.mem_range.mp hgp
    have hlq := Finset.mem_range.mp hgq
    have hg : p.1 = q.1 := by
      obtain ⟨t, ht⟩ := hd2
      have hNa : (N.natAbs : ℤ) = |N| := Int.natCast_natAbs N
      have hlt : |(q.1 : ℤ) - (p.1 : ℤ)| < |N| := by
        rw [← hNa, abs_lt]; constructor <;> omega
      rw [ht, abs_mul] at hlt
      have ht0 : t = 0 := by
        by_contra h0
        have : 1 ≤ |t| := Int.one_le_abs h0
        have hN0 : 0 < |N| := abs_pos.mpr hN
        nlinarith
      rw [ht0, mul_zero, sub_eq_zero] at ht
      exact_mod_cast ht.symm
    exact Sigma.ext hg (heq_of_eq hu)
  rw [hsum]
  calc ∑ p ∈ Act, ‖f p.2‖ ^ 2 ≤ ∑ _p ∈ Act, A ^ 2 * B ^ 2 := Finset.sum_le_sum hle
    _ = (Act.card : ℝ) * (A ^ 2 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Cs ×ˢ Im ×ˢ In).card : ℝ) * (A ^ 2 * B ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := Finset.card_le_card_of_injOn _ hmap hinj
        exact_mod_cast this
    _ = _ := by
        rw [Finset.card_product, Finset.card_product]; push_cast; ring

end C2Red
end KcShiftTII

end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.RelCoord.
Source SHA256 f94c460b4ea8da2b7ab5305453c85c78aa6dc69f909386519e5fdda8ba34f843; Git blob e2d834aba3406063c28e96e0884e90834d71d2d8.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-!
# Relative coordinates in a fibre, and the count of interacting positions (Lemma 5.1)

For a position `v = (x₁, y₁)` of the fibre `g` (`N ∣ y₁ - g x₁`, `z₁ = (y₁ - g x₁) / N` prime to
`x₁`) we fix `x̂, ẑ` with `x₁ ẑ - z₁ x̂ = 1` and `0 ≤ x̂ < x₁`.  A position `u = (x, y)` of the fibre,
`z = (y - g x) / N`, gets the relative vector `w(u) = (ẑ x - x̂ z, x₁ z - z₁ x)`.  Then
`det(u, u') = N det(w(u), w(u'))`, `w₁ + r w₂ = x / x₁` with `r = x̂ / x₁ ∈ [0, 1)`, `w(v) = (1, 0)`,
and `w` is injective on the fibre.  With Lemma 5.1 this bounds the number of endpoints of chains
of length `2R` from `v` by `2^23 R H`.
-/

namespace KcShiftTII
namespace C2Red

/-- The completion of a primitive vector of the fibre. -/
lemma exists_completion (x₁ z₁ : ℤ) (hx : 0 < x₁) (hg : Int.gcd x₁ z₁ = 1) :
    ∃ xh zh : ℤ, x₁ * zh - z₁ * xh = 1 ∧ 0 ≤ xh ∧ xh < x₁ := by
  have hb := Int.gcd_eq_gcd_ab x₁ z₁
  rw [hg] at hb
  set s := Int.gcdA x₁ z₁
  set t := Int.gcdB x₁ z₁
  -- 1 = x₁ s + z₁ t ; take xh0 = -t, zh0 = s
  set q := (-t) / x₁
  refine ⟨(-t) % x₁, s - q * z₁, ?_, Int.emod_nonneg _ hx.ne', Int.emod_lt_of_pos _ hx⟩
  have : (-t) % x₁ = -t - x₁ * q := Int.emod_def (-t) x₁
  rw [this]
  push_cast at hb
  linear_combination -hb

/-- The relative vector. -/
def relVec (x₁ z₁ xh zh : ℤ) (x z : ℤ) : ℤ × ℤ := (zh * x - xh * z, x₁ * z - z₁ * x)

lemma relVec_det (x₁ z₁ xh zh : ℤ) (h1 : x₁ * zh - z₁ * xh = 1) (x z x' z' : ℤ) :
    (relVec x₁ z₁ xh zh x z).1 * (relVec x₁ z₁ xh zh x' z').2 -
      (relVec x₁ z₁ xh zh x z).2 * (relVec x₁ z₁ xh zh x' z').1 = x * z' - z * x' := by
  simp only [relVec]
  linear_combination (x * z' - z * x') * h1

lemma relVec_tau (x₁ z₁ xh zh : ℤ) (hx : x₁ ≠ 0) (h1 : x₁ * zh - z₁ * xh = 1) (x z : ℤ) :
    ((relVec x₁ z₁ xh zh x z).1 : ℝ) + ((xh : ℝ) / (x₁ : ℝ)) * ((relVec x₁ z₁ xh zh x z).2 : ℝ) =
      (x : ℝ) / (x₁ : ℝ) := by
  have hx' : (x₁ : ℝ) ≠ 0 := by exact_mod_cast hx
  have h1' : (x₁ : ℝ) * (zh : ℝ) - (z₁ : ℝ) * (xh : ℝ) = 1 := by exact_mod_cast h1
  simp only [relVec]; push_cast
  field_simp
  linear_combination (x : ℝ) * h1'

lemma relVec_base (x₁ z₁ xh zh : ℤ) (h1 : x₁ * zh - z₁ * xh = 1) :
    relVec x₁ z₁ xh zh x₁ z₁ = (1, 0) := by
  simp only [relVec, Prod.mk.injEq]
  constructor
  · linear_combination h1
  · ring

lemma relVec_inj (x₁ z₁ xh zh : ℤ) (h1 : x₁ * zh - z₁ * xh = 1) {x z x' z' : ℤ}
    (h : relVec x₁ z₁ xh zh x z = relVec x₁ z₁ xh zh x' z') : x = x' ∧ z = z' := by
  simp only [relVec, Prod.mk.injEq] at h
  obtain ⟨ha, hb⟩ := h
  constructor
  · linear_combination x₁ * ha + xh * hb - (x - x') * h1
  · linear_combination z₁ * ha + zh * hb - (z - z') * h1

/-- The fibre coordinate `z = (y - g x) / N`. -/
def zco (N : ℤ) (g : ℕ) (u : ℕ × ℕ) : ℤ := ((u.2 : ℤ) - (g : ℤ) * (u.1 : ℤ)) / N

lemma det_eq_N_mul (N : ℤ) (g : ℕ) (u u' : ℕ × ℕ)
    (hu : N ∣ (u.2 : ℤ) - (g : ℤ) * (u.1 : ℤ)) (hu' : N ∣ (u'.2 : ℤ) - (g : ℤ) * (u'.1 : ℤ)) :
    (u.1 : ℤ) * (u'.2 : ℤ) - (u.2 : ℤ) * (u'.1 : ℤ) =
      N * ((u.1 : ℤ) * zco N g u' - zco N g u * (u'.1 : ℤ)) := by
  have e1 : (u.2 : ℤ) = (g : ℤ) * (u.1 : ℤ) + N * zco N g u := by
    simp only [zco]; rw [Int.mul_ediv_cancel' hu]; ring
  have e2 : (u'.2 : ℤ) = (g : ℤ) * (u'.1 : ℤ) + N * zco N g u' := by
    simp only [zco]; rw [Int.mul_ediv_cancel' hu']; ring
  rw [e1, e2]; ring

/-- The count of interacting positions: endpoints of chains of length `2R` from `v` whose
consecutive determinants are less than `10 H |N|` in modulus, all first coordinates in `[U, 16U]`. -/
theorem chain_endpoints_card_le (h51 : Lem51Stmt) (N : ℤ) (hN : N ≠ 0) (g : ℕ) (H R U : ℕ)
    (hH : 1 ≤ H) (hR : 1 ≤ R) (hU : 1 ≤ U) (v : ℕ × ℕ) (hv : inFiber N g v)
    (T : Finset (ℕ × ℕ))
    (hT : ∀ v' ∈ T, ∃ ch : ℕ → ℕ × ℕ, ch 0 = v ∧ ch (2 * R) = v' ∧
      (∀ i, i ≤ 2 * R → U ≤ (ch i).1 ∧ (ch i).1 ≤ 16 * U ∧
        N ∣ ((ch i).2 : ℤ) - (g : ℤ) * ((ch i).1 : ℤ)) ∧
      (∀ i, i < 2 * R → |((ch i).1 : ℤ) * ((ch (i + 1)).2 : ℤ) - ((ch i).2 : ℤ) * ((ch (i + 1)).1 : ℤ)|
        < 10 * (H : ℤ) * |N|)) :
    (T.card : ℝ) ≤ 2 ^ 23 * (R : ℝ) * (H : ℝ) := by
  classical
  by_cases hTe : T = ∅
  · rw [hTe]; simp; positivity
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
  obtain ⟨ch₀, hc0, _, hpos₀, _⟩ := hT v₀ hv₀
  have hvU : U ≤ v.1 ∧ v.1 ≤ 16 * U := by
    have := hpos₀ 0 (Nat.zero_le _); rw [hc0] at this; exact ⟨this.1, this.2.1⟩
  have hx₁ : (0 : ℤ) < (v.1 : ℤ) := by exact_mod_cast (by omega : 0 < v.1)
  obtain ⟨xh, zh, h1, hxh0, hxh1⟩ := exists_completion (v.1 : ℤ) (zco N g v) hx₁ hv.2
  set r : ℝ := (xh : ℝ) / ((v.1 : ℤ) : ℝ) with hr
  have hx₁r : (0 : ℝ) < ((v.1 : ℤ) : ℝ) := by exact_mod_cast hx₁
  have hr0 : 0 ≤ r := div_nonneg (by exact_mod_cast hxh0) hx₁r.le
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hx₁r]; exact_mod_cast hxh1
  let W : ℕ × ℕ → ℤ × ℤ := fun u => relVec (v.1 : ℤ) (zco N g v) xh zh (u.1 : ℤ) (zco N g u)
  set B : ℤ := 2 ^ 18 * (R : ℤ) * (H : ℤ)
  set B' : ℤ := 2 ^ 17 * (R : ℤ) * (H : ℤ)
  set F := ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B') B').filter
          (fun w : ℤ × ℤ => (1 : ℝ) / 16 ≤ ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ∧
            ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ≤ 16)) with hF
  have hmaps : ∀ v' ∈ T, W v' ∈ F := by
    intro v' hv'
    obtain ⟨ch, hc0, hcR, hpos, hdet⟩ := hT v' hv'
    let w : ℕ → ℤ × ℤ := fun i => W (ch i)
    have hw0 : w 0 = (1, 0) := by
      show W (ch 0) = (1, 0)
      rw [hc0]; exact relVec_base _ _ _ _ h1
    have htau : ∀ i, i ≤ 2 * R → ((w i).1 : ℝ) + r * ((w i).2 : ℝ) = ((ch i).1 : ℝ) / (v.1 : ℝ) := by
      intro i _
      have := relVec_tau (v.1 : ℤ) (zco N g v) xh zh hx₁.ne' h1 ((ch i).1 : ℤ) (zco N g (ch i))
      simpa [w, W, hr] using this
    have hτ : ∀ i, i ≤ 2 * R → 1 / 16 ≤ ((w i).1 : ℝ) + r * ((w i).2 : ℝ) ∧
        ((w i).1 : ℝ) + r * ((w i).2 : ℝ) ≤ (16 : ℝ) := by
      intro i hi
      rw [htau i hi]
      obtain ⟨a1, a2, _⟩ := hpos i hi
      have hv1 : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast (by omega : 0 < v.1)
      have ha1 : (U : ℝ) ≤ ((ch i).1 : ℝ) := by exact_mod_cast a1
      have ha2 : ((ch i).1 : ℝ) ≤ 16 * (U : ℝ) := by exact_mod_cast a2
      have hb1 : (U : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hvU.1
      have hb2 : (v.1 : ℝ) ≤ 16 * (U : ℝ) := by exact_mod_cast hvU.2
      have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
      constructor
      · rw [le_div_iff₀ hv1]; nlinarith
      · rw [div_le_iff₀ hv1]; nlinarith
    have hdetw : ∀ i, i < 2 * R →
        |(w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1| < 10 * (H : ℤ) := by
      intro i hi
      have hd := hdet i hi
      have hNi := (hpos i hi.le).2.2
      have hNi' := (hpos (i + 1) hi).2.2
      rw [det_eq_N_mul N g _ _ hNi hNi', abs_mul] at hd
      have hrel := relVec_det (v.1 : ℤ) (zco N g v) xh zh h1 ((ch i).1 : ℤ) (zco N g (ch i))
        ((ch (i + 1)).1 : ℤ) (zco N g (ch (i + 1)))
      show |(W (ch i)).1 * (W (ch (i + 1))).2 - (W (ch i)).2 * (W (ch (i + 1))).1| < _
      simp only [W]; rw [hrel]
      have hNpos : 0 < |N| := abs_pos.mpr hN
      have : |N| * |((ch i).1 : ℤ) * zco N g (ch (i + 1)) - zco N g (ch i) * ((ch (i + 1)).1 : ℤ)|
          < |N| * (10 * (H : ℤ)) := by linarith
      exact lt_of_mul_lt_mul_left this hNpos.le
    have hb := h51.1 H r hH hr0 hr1 (2 * R) w hw0 hτ hdetw (2 * R) le_rfl
    have hwR : w (2 * R) = W v' := by show W (ch (2 * R)) = W v'; rw [hcR]
    rw [hwR] at hb
    obtain ⟨hb2, hb1⟩ := hb
    have hR' : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
    have hH' : (1 : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
    have e2 : |(W v').2| ≤ B' := by
      have : (2 : ℤ) ^ 16 * ((2 * R : ℕ) : ℤ) * (H : ℤ) = B' := by
        simp only [B']; push_cast; ring
      rw [← this]; exact hb2
    have hRH : (1 : ℤ) ≤ (R : ℤ) * (H : ℤ) := by nlinarith
    have e1 : |(W v').1| ≤ B := by
      have : (16 : ℤ) + B' ≤ B := by simp only [B, B']; nlinarith
      linarith
    rw [hF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨abs_le.mp e1, abs_le.mp e2⟩, ?_⟩
    have := hτ (2 * R) le_rfl
    rw [hwR] at this
    exact this
  have hinj : Set.InjOn W T := by
    intro u hu u' hu' huu
    obtain ⟨ch, _, hcR, hpos, _⟩ := hT u hu
    obtain ⟨ch', _, hcR', hpos', _⟩ := hT u' hu'
    have hNu : N ∣ (u.2 : ℤ) - (g : ℤ) * (u.1 : ℤ) := by
      have := (hpos (2 * R) le_rfl).2.2; rwa [hcR] at this
    have hNu' : N ∣ (u'.2 : ℤ) - (g : ℤ) * (u'.1 : ℤ) := by
      have := (hpos' (2 * R) le_rfl).2.2; rwa [hcR'] at this
    obtain ⟨ex, ez⟩ := relVec_inj _ _ _ _ h1 huu
    have hx : u.1 = u'.1 := by exact_mod_cast ex
    have e1 : (u.2 : ℤ) = (g : ℤ) * (u.1 : ℤ) + N * zco N g u := by
      simp only [zco]; rw [Int.mul_ediv_cancel' hNu]; ring
    have e2 : (u'.2 : ℤ) = (g : ℤ) * (u'.1 : ℤ) + N * zco N g u' := by
      simp only [zco]; rw [Int.mul_ediv_cancel' hNu']; ring
    have hy : (u.2 : ℤ) = (u'.2 : ℤ) := by rw [e1, e2, ez, ex]
    exact Prod.ext hx (by exact_mod_cast hy)
  have hcard : T.card ≤ F.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun w hw => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hmaps u hu)
  have hF' := h51.2 H R r hH hR hr0 hr1
  calc (T.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := hF'

end C2Red
end KcShiftTII

end SourcePart004

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Transfer.Defs.
Source SHA256 14eb8adbbdf952e32e686f8c7b6a11a75a7c9602ebe69c0dcb3233fffd396309; Git blob 207daa0abbbc4d009b8da9b5612bd7902f6004dd.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart005

/-!
Block H-C2 (Proposition 5.4 of the fixed-shift paper, averaging over the base points):
mirror definitions.

Forked from KcTargetThm26BilinearV2/Minor/Transfer/Defs.lean (namespace KcThm26.MT), itself
forked from the verified module Conjectures.Goldbach.ChowlaHadicMomentTransfer (namespace
ChowlaMT).  Changes: the shift is a fixed nonzero integer `N` of either sign (the fibres run
over `range (natAbs N)`), the scale is `L = log x`, every edge carries the weight
`h(a) conj(h(b))`, and the position box has the radius `Wpar R D Y = 2^18 R D Y`.

The mirror definitions are definitionally equal to the frozen ones of TypeII/Defs.lean; the
only exception is `Region`, which is parametrised by the real number `a` of the sheared box:
the base points see the box with `a = N` (the basis of the fibre lattice has determinant `-N`),
and so does the frozen model moment (TypeII/Defs v3).
-/

namespace KcShiftMTS

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset rho Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree)

/-- all free parameters of the frozen statement -/
structure Prm where
  θ₂ : ℝ
  ι : ℝ
  ϱ : ℝ
  δ : ℝ
  A₀ : ℝ
  k : ℕ
  η : ℝ → ℝ
  ψ : ℝ → ℝ
  x : ℝ
  N : ℤ
  lam : ℕ → ℝ
  M : ℕ
  N₀ : ℕ
  Y : ℕ
  D : ℕ
  h : ℕ → ℂ

noncomputable section

variable (P : Prm)

/-! ## 0. Mirror definitions -/

def Lg : ℝ := Real.log P.x
def JJ : ℕ := KcShiftTII.Jpar P.x P.ι
def RR : ℕ := KcShiftTII.Rpar P.x P.ϱ

def P_i (i : Fin P.k) : Finset ℕ := KcShiftTII.markSet P.x P.N P.k P.lam i

def V_i (i : Fin P.k) : ℝ := ∑ p ∈ P_i P i, (1 : ℝ) / (p : ℝ)

def Vp : ℝ := KcShiftTII.Vmass P.x P.N P.k P.lam

abbrev isProdCard (m c : ℕ) : Prop :=
  ∃ S : Fin P.k → Finset ℕ, (∀ i, S i ∈ (P_i P i).powersetCard m) ∧
    c = ∏ i, ∏ p ∈ S i, p

def A_Y : Finset ℕ := KcShiftTII.AY P.x P.N P.k P.lam P.Y

def m_arc : Set ℝ := KcShiftTII.minorArcs (Lg P) P.A₀ P.Y

def H_min (t : ℤ) (a b : ℕ) : ℂ := KcShiftTII.Hmin P.x P.N P.ψ P.A₀ P.Y t a b

def H_min_rel (u : ℤ) (a b : ℕ) : ℂ := KcShiftTII.HminRel P.x P.ψ P.A₀ P.Y u a b

def κ_J : ℝ := ((Nat.factorial (JJ P + 1) : ℝ) ^ P.k) / (Vp P ^ (JJ P + 1))

def B_D : Finset (ℕ × ℕ) :=
  Finset.Icc (P.D * P.Y * P.M) (16 * P.D * P.Y * P.M) ×ˢ Finset.Icc P.N₀ (2 * P.N₀)

abbrev inFiber (α : ℕ) (v : ℕ × ℕ) : Prop :=
  P.N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
    Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / P.N) = 1

def S_fiber (α : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((B_D P).filter (inFiber P α)).biUnion (fun v =>
    (v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c)).image
      (fun c => (v, c)))

def r_fib (α : ℕ) (v : ℕ × ℕ) : ℝ :=
  (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / P.N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)

abbrev isProdOn (U : Finset (Fin P.k)) (n : ℕ) : Prop :=
  ∃ f : Fin P.k → ℕ, (∀ i ∈ U, f i ∈ P_i P i) ∧ n = ∏ i ∈ U, f i

abbrev goodState (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D),
    ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I : Finset (Fin P.k), ∀ hI : I.Nonempty,
    let i_star := I.max' hI
    let lam_star := P.lam ((i_star : ℕ) + 1)
    let Z_set := (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter
      (isProdOn P (I.erase i_star))
    let T_set := (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter
      (isProdOn P (Finset.univ \ I))
    let V_out := ∏ i ∈ Finset.univ \ I, ∑ p ∈ P_i P i, (1 : ℝ) / (p : ℝ)
    let D_sub := (c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)).image
      (fun b => c / b)
    let badT := fun (Tf : ℕ) =>
      ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
        d₁ * Z₁ ≠ d₂ * Z₂ ∧
        distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
          100 * Real.exp (-lam_star)
    ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))

def K_T (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ A_Y P ∧ a ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ detv then
    (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
      P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) * P.h a * star (P.h b) *
      H_min P (detv / (d : ℤ)) a b
  else 0

def K_A (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if goodState P u.2 (r_fib P α u.1) ∧ goodState P u'.2 (r_fib P α u'.1) then K_T P u u' else 0

def A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun α m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ S_fiber P α, K_A P α u w * prev w u')
    m

def T_R : ℂ :=
  ∑ α ∈ Finset.range P.N.natAbs, ∑ v ∈ (B_D P).filter (inFiber P α), (κ_J P : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        A_pow P α (2 * RR P) (v, c) (v, c')

/-- the paper radius `2^18 R H` -/
def W_bound : ℤ := KcShiftTII.Wpar (RR P) P.D P.Y

def C_set : Finset ℕ := (Finset.Icc 1 (8 * P.D * P.Y)).filter (isProdCard P (JJ P + 1))

/-- the frozen model moment -/
def M_R (s t₀ r : ℝ) : ℂ :=
  KcShiftTII.MR P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) (RR P) P.D P.Y P.M P.N₀ (W_bound P)
    s t₀ r

def avgM : ℂ :=
  ((6 / Real.pi ^ 2 : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
      (fun s : ℝ =>
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
          (fun t₀ : ℝ =>
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
              (fun r : ℝ => M_R P s t₀ r)))

/-! ## 1. Auxiliary definitions for the proof -/

/-- the normalisation `A = D Y M` -/
def Areal : ℝ := (P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ)

/-- the denominator `b = U M₂` of the sheared box -/
def bden : ℝ := ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)

/-- primitive relative vectors in the window -/
def primW : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(W_bound P)) (W_bound P)) ×ˢ (Finset.Icc (-(W_bound P)) (W_bound P))).filter
    (fun w => Int.gcd w.1 w.2 = 1)

/-- relative states (independent of `(s, t₀, r)`) -/
def WC : Finset ((ℤ × ℤ) × ℕ) := primW P ×ˢ C_set P

/-- the validLoop predicate of `M_R` -/
abbrev validLoop (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
  (γ ⟨2 * RR P, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
  (∀ j : Fin (2 * RR P),
    let u := γ j.castSucc
    let u' := γ j.succ
    let d := Nat.gcd u.2 u'.2
    (u.2 / d) ∈ A_Y P ∧ (u'.2 / d) ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧
    (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
  (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * RR P + 1) => (γ j).2.primeFactors),
    ∀ j₁ j₂ : Fin (2 * RR P + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
      (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))

/-- the set of all valid relative loops -/
def Gam : Finset (Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => WC P)).filter (validLoop P)

/-- one step condition of a relative walk -/
abbrev stepCond (u u' : (ℤ × ℤ) × ℕ) : Prop :=
  (u.2 / Nat.gcd u.2 u'.2) ∈ A_Y P ∧ (u'.2 / Nat.gcd u.2 u'.2) ∈ A_Y P ∧
    P.D ≤ Nat.gcd u.2 u'.2 ∧ Nat.gcd u.2 u'.2 < 2 * P.D ∧
    (Nat.gcd u.2 u'.2 : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)

/-- the edge factor of `M_R` -/
def relEdge (u u' : (ℤ × ℤ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
  (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
    P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) * P.h a * star (P.h b) *
    H_min_rel P ((-detw) / (d : ℤ)) a b

/-- the weight of a relative loop (without the local density) -/
def wt (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℂ :=
  (κ_J P : ℂ) * ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ)

/-- the region of `(s, t₀, r)` in which the loop `γ` contributes, for the sheared box with
parameter `a` (`a = N`, the box seen by the base points and by the frozen model) -/
def Region (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∀ j, q ∈ boxSet a (bden P) (γ j).1 ∧ goodState P (γ j).2 (r_rel (γ j).1 q.2.2)}

/-- base triples `(α, x, y)` -/
def Base : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range P.N.natAbs ×ˢ B_D P).filter (fun t => inFiber P t.1 t.2)

def zOf (t : ℕ × ℕ × ℕ) : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / P.N

def x0Of (t : ℕ × ℕ × ℕ) : ℕ := (((zOf P t : ℤ) : ZMod t.2.1)⁻¹).val

def kOf (t : ℕ × ℕ × ℕ) : ℤ := (zOf P t * (x0Of P t : ℤ) - 1) / (t.2.1 : ℤ)

/-- the lattice basis map `w ↦ w.1 v + w.2 g`, `g = (x₀, α x₀ + N k)` -/
def vtx (t : ℕ × ℕ × ℕ) (w : ℤ × ℤ) : ℤ × ℤ :=
  (w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ),
   w.1 * (t.2.2 : ℤ) + w.2 * ((t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t))

/-- the coordinates `(s, t₀, r)` of a base triple -/
def phi (t : ℕ × ℕ × ℕ) : ℝ × ℝ × ℝ :=
  ((t.2.1 : ℝ) / Areal P, (t.2.2 : ℝ) / (P.N₀ : ℝ), r_fib P t.1 t.2)

/-- base triples satisfying the line congruences of `γ` -/
def Xg (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Base P).filter (fun t => ∀ p ∈ Pset γ,
    (p : ℤ) ∣ apOf γ p * (t.2.1 : ℤ) + bpOf γ p * (x0Of P t : ℤ))

/-- the lattice count attached to `γ`, for the sheared box `a` -/
def cnt (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℕ :=
  ((Xg P γ).filter (fun t => phi P t ∈ Region P a γ)).card

/-- fiber walks based at `t` -/
def FW (t : ℕ × ℕ × ℕ) : Finset (Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P t.1)).filter
    (fun γ' => (γ' 0).1 = t.2 ∧ (γ' (Fin.last (2 * RR P))).1 = t.2)

def walkWt (t : ℕ × ℕ × ℕ) (γ' : Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) : ℂ :=
  ∏ j : Fin (2 * RR P), K_A P t.1 (γ' j.castSucc) (γ' j.succ)

def liftWalk (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ :=
  fun j => (toNat2 (vtx P t (γ j).1), (γ j).2)

abbrev condT (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  phi P t ∈ Region P (P.N : ℝ) γ ∧ ∀ j, ((γ j).2 : ℤ) ∣ (vtx P t (γ j).1).1

/-- the one-dimensional goodState set, relaxed where `ℓ < 1/16` -/
def goodSet (w : ℤ × ℤ) (c : ℕ) : Set ℝ :=
  {r | 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) → goodState P c (r_rel w r)}

/-! size functions -/

/-- a bound for all products of marks -/
def Ymax : ℝ := Real.exp (2 * (P.k : ℝ) * (Lg P) ^ P.θ₂)

def TB1 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) +
    2 ^ P.k * (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3

def TB2 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) + 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2

def XB : ℝ :=
  (2 * (RR P : ℝ) + 1) *
    (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))))

def NminB : ℝ := 32 * (W_bound P : ℝ) + 32

def WtB : ℝ :=
  ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k * (30 : ℝ) ^ (P.k * (JJ P + 1)) *
    ((30 : ℝ) ^ P.k) ^ (2 * RR P)

/-- the exponent `σ` of the size scale, strictly between `ϱ + θ₂` and `1` -/
def sig : ℝ := (1 + P.ϱ + P.θ₂) / 2

def Lam : ℝ := Real.exp ((Lg P) ^ (sig P))

end

/-- the hypotheses on the parameters -/
structure Hyp (P : Prm) : Prop where
  hθ0 : 0 < P.θ₂
  hθ1 : P.θ₂ < 1 / 2
  hι : 0 < P.ι
  hϱι : P.θ₂ + P.ι < P.ϱ
  hϱ1 : P.ϱ < 1 - P.θ₂
  hδ0 : 0 < P.δ
  hδ1 : P.δ ≤ 1 / 2
  hA₀ : 0 < P.A₀
  hk : 1 ≤ P.k
  hη : ∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1
  hψ : ∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1
  hψ5 : ∀ u, 5 ≤ |u| → P.ψ u = 0
  hh : ∀ a, ‖P.h a‖ ≤ 1
  hx : 3 ≤ P.x
  hN0 : P.N ≠ 0
  hNmark : (P.N.natAbs : ℝ) < Real.exp (P.lam 1)
  hlam1 : 2 * Real.log (Real.log P.x) ≤ P.lam 1
  hlamk : P.lam P.k ≤ Real.log P.x ^ P.θ₂
  hlam7 : ∀ i : ℕ, 1 ≤ i → i < P.k → 7 * P.lam i ≤ P.lam (i + 1)
  hM : P.x ^ P.δ ≤ (P.M : ℝ)
  hN : P.x ^ P.δ ≤ (P.N₀ : ℝ)
  hNMN : (P.N.natAbs : ℝ) ≤ (P.M : ℝ) * (P.N₀ : ℝ)
  hY1 : 1 ≤ P.Y
  hAY : (A_Y P).Nonempty
  hD1 : 1 ≤ P.D
  hDhi : P.D ≤ (4 * P.Y) ^ (2 * JJ P)

/-! ## 2. The mirror definitions agree with the frozen ones -/

section Bridge

variable (P : Prm)

theorem S_fiber_eq (g : ℕ) : KcShiftTII.stateSet P.x P.N P.k P.lam (JJ P) P.D P.Y P.M P.N₀ g = S_fiber P g := by
  unfold KcShiftTII.stateSet S_fiber
  congr
theorem kappa_eq : KcShiftTII.kappaJ P.x P.N P.k P.lam (JJ P) = κ_J P := rfl
theorem K_T_eq (u u' : (ℕ × ℕ) × ℕ) : KcShiftTII.KT P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y u u' = K_T P u u' := rfl
theorem K_A_eq (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) : KcShiftTII.KA P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y g u u' = K_A P g u u' := by
  unfold KcShiftTII.KA K_A
  rw [K_T_eq]
  congr
theorem A_pow_eq (g m : ℕ) : KcShiftTII.Apow P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y P.M P.N₀ g m = A_pow P g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext u u'
    show ∑ w ∈ KcShiftTII.stateSet P.x P.N P.k P.lam (JJ P) P.D P.Y P.M P.N₀ g,
        KcShiftTII.KA P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y g u w *
          KcShiftTII.Apow P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y P.M P.N₀ g m w u' =
      ∑ w ∈ S_fiber P g, K_A P g u w * A_pow P g m w u'
    rw [S_fiber_eq, ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [K_A_eq]
theorem T_R_eq : KcShiftTII.TR P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) (RR P) P.D P.Y P.M P.N₀ = T_R P := by
  unfold KcShiftTII.TR T_R
  simp only [A_pow_eq, kappa_eq]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr (by congr) fun v _ => ?_
  congr 1
end Bridge

end KcShiftMTS

end SourcePart005

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Struct.
Source SHA256 3e7c5cabb4bd528395d065890f39d11234e232168b411b0994b4d89da52d459e; Git blob dc5703ffe9fc0b2c864387e1af92409242ce8a12.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart006

/-! Structure of the set `A` at the shift (adapted from KTb,
KcTargetThm114SupShortIntervals/Sec10/Bilinear/Struct.lean, to the mark sets of TypeII/Defs).
For `lam 1 > 0` and `7 lam i ≤ lam (i+1)` the mark sets are pairwise disjoint, every `a ∈ A`
is the product of its marks, `∑_{a ∈ S} 1/a ≤ V` for `S ⊆ A`, every prime factor of `a` is at
most `exp (2 lam k)`, and `a ≤ exp (2 ∑ lam)`. -/

namespace KcShiftTII.F

open Finset
open Classical

variable {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}

/-- The mark of `a` in the `i`-th interval. -/
noncomputable def pr (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) (i : Fin k) : ℕ :=
  ∑ p ∈ a.primeFactors.filter (fun p => p ∈ markSet x N k lam i), p

/-- `lam 1 > 0` and the growth `7 lam i ≤ lam (i+1)`. -/
def Adm (k : ℕ) (lam : ℕ → ℝ) : Prop :=
  0 < lam 1 ∧ ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)

theorem lam_pos (h : Adm k lam) : ∀ i : ℕ, 1 ≤ i → i ≤ k → 0 < lam i := by
  intro i hi hik
  induction i, hi using Nat.le_induction with
  | base => exact h.1
  | succ j hj ih =>
    have h1 := ih (by omega)
    have h2 := h.2 j hj (by omega)
    linarith

theorem lam_mono (h : Adm k lam) : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 7 * lam i ≤ lam j := by
  intro i j hi hij hjk
  induction j, hij using Nat.le_induction with
  | base => exact h.2 i hi (by omega)
  | succ j hj ih =>
    have h1 := ih (by omega)
    have h2 := h.2 j (by omega) (by omega)
    have h3 := lam_pos h j (by omega) (by omega)
    linarith

theorem lam_le_top (h : Adm k lam) : ∀ i : ℕ, 1 ≤ i → i ≤ k → lam i ≤ lam k := by
  intro i hi hik
  rcases lt_or_eq_of_le hik with hlt | heq
  · have h1 := lam_mono h i k hi hlt le_rfl
    have h2 := lam_pos h i hi hik
    linarith
  · rw [heq]

theorem markSet_disjoint (h : Adm k lam) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSet x N k lam i) (markSet x N k lam j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have key : ∀ i j : Fin k, (i : ℕ) < j → p ∈ markSet x N k lam i →
      p ∈ markSet x N k lam j → False := by
    intro i j hlt hi hj
    simp only [markSet, Finset.mem_filter] at hi hj
    have hm := lam_mono h ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
    have hp := lam_pos h ((i : ℕ) + 1) (by omega) (by omega)
    have h1 : Real.exp (2 * lam ((i : ℕ) + 1)) < Real.exp (lam ((j : ℕ) + 1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [hi.2.2.2, hj.2.2.1]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact key i j hlt hpi hpj
  · exact key j i hlt hpj hpi

theorem filter_eq_singleton {a : ℕ} (ha : InA x N k lam a) (i : Fin k) :
    a.primeFactors.filter (fun p => p ∈ markSet x N k lam i) = {pr x N k lam a i} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (ha.2.2 i)
  rw [hy]
  simp [pr, hy]

theorem pr_mem_primeFactors {a : ℕ} (ha : InA x N k lam a) (i : Fin k) :
    pr x N k lam a i ∈ a.primeFactors := by
  have h := filter_eq_singleton ha i
  have : pr x N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSet x N k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).1

theorem pr_mem_markSet {a : ℕ} (ha : InA x N k lam a) (i : Fin k) :
    pr x N k lam a i ∈ markSet x N k lam i := by
  have h := filter_eq_singleton ha i
  have : pr x N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSet x N k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).2

theorem pr_injective (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    Function.Injective (pr x N k lam a) := by
  intro i j hij
  by_contra hne
  have h1 := pr_mem_markSet ha i
  have h2 := pr_mem_markSet ha j
  rw [hij] at h1
  exact Finset.disjoint_left.mp (markSet_disjoint (x := x) (N := N) h hne) h1 h2

theorem primeFactors_eq_image (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    a.primeFactors = Finset.univ.image (pr x N k lam a) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact pr_mem_primeFactors ha i
  · rw [ha.2.1, Finset.card_image_of_injective _ (pr_injective h ha), Finset.card_univ,
      Fintype.card_fin]

theorem eq_prod_pr (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    a = ∏ i : Fin k, pr x N k lam a i := by
  have h1 := Nat.prod_primeFactors_of_squarefree ha.1
  rw [primeFactors_eq_image h ha,
    Finset.prod_image (fun i _ j _ hij => pr_injective h ha hij)] at h1
  exact h1.symm

theorem prVec_injOn (h : Adm k lam) :
    Set.InjOn (fun a => fun i : Fin k => pr x N k lam a i) {a | InA x N k lam a} := by
  intro a ha b hb hab
  have hab' : ∀ i, pr x N k lam a i = pr x N k lam b i := fun i => congrFun hab i
  rw [eq_prod_pr h ha, eq_prod_pr h hb]
  exact Finset.prod_congr rfl (fun i _ => hab' i)

theorem sum_prod_le (h : Adm k lam) (S : Finset ℕ) (hS : ∀ a ∈ S, InA x N k lam a)
    (g : Fin k → ℕ → ℝ) (hg : ∀ i p, 0 ≤ g i p) :
    ∑ a ∈ S, ∏ i : Fin k, g i (pr x N k lam a i) ≤
      ∏ i : Fin k, ∑ p ∈ markSet x N k lam i, g i p := by
  rw [Finset.prod_univ_sum]
  have hinj : Set.InjOn (fun a => fun i : Fin k => pr x N k lam a i) (S : Set ℕ) :=
    fun a ha b hb hab => prVec_injOn h (hS a ha) (hS b hb) hab
  rw [← Finset.sum_image (f := fun y : Fin k → ℕ => ∏ i : Fin k, g i (y i)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hy
    rw [Fintype.mem_piFinset]
    intro i
    exact pr_mem_markSet (hS a haS) i
  · intro y _ _
    exact Finset.prod_nonneg (fun i _ => hg i (y i))

/-- `∑_{a ∈ S} 1/a ≤ V`. -/
theorem sum_inv_le_V (h : Adm k lam) (S : Finset ℕ) (hS : ∀ a ∈ S, InA x N k lam a) :
    ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ Vmass x N k lam := by
  have e : ∀ a ∈ S, (1 : ℝ) / (a : ℝ) = ∏ i : Fin k, (1 : ℝ) / (pr x N k lam a i : ℝ) := by
    intro a ha
    conv_lhs => rw [eq_prod_pr h (hS a ha)]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl e]
  exact sum_prod_le h S hS (fun _ p => (1 : ℝ) / (p : ℝ)) (fun _ p => by positivity)

/-- Every prime factor of `a ∈ A` is at most `exp (2 lam k)`. -/
theorem primeFactor_le (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) {p : ℕ}
    (hp : p ∈ a.primeFactors) : (p : ℝ) ≤ Real.exp (2 * lam k) := by
  rw [primeFactors_eq_image h ha] at hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  have hm := pr_mem_markSet ha i
  simp only [markSet, Finset.mem_filter] at hm
  refine le_trans hm.2.2.2 (Real.exp_le_exp.mpr ?_)
  have := lam_le_top h ((i : ℕ) + 1) (by omega) (by omega)
  linarith

/-- `a ≤ exp (2 ∑_i lam (i+1))`. -/
theorem le_exp_Lam (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    (a : ℝ) ≤ Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := by
  conv_lhs => rw [eq_prod_pr h ha]
  push_cast
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  have hm := pr_mem_markSet ha i
  simp only [markSet, Finset.mem_filter] at hm
  exact hm.2.2.2

/-- `a ≤ exp (2 k lam k)`. -/
theorem le_exp_top (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := by
  refine le_trans (le_exp_Lam h ha) (Real.exp_le_exp.mpr ?_)
  have hs : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ ∑ _i : Fin k, lam k :=
    Finset.sum_le_sum (fun i _ => lam_le_top h ((i : ℕ) + 1) (by omega) (by omega))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

/-- Coprimality of a rough `m` with `a ∈ A`, when `exp (2 lam k) < minFac m`. -/
theorem coprime_of_rough (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) {m : ℕ}
    (hm : Real.exp (2 * lam k) < (m.minFac : ℝ)) : Nat.Coprime m a := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpa
  have hpf : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.1.ne_zero⟩
  have h1 := primeFactor_le h ha hpf
  have h2 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
  have h3 : (m.minFac : ℝ) ≤ p := by exact_mod_cast h2
  linarith

end KcShiftTII.F

end SourcePart006

