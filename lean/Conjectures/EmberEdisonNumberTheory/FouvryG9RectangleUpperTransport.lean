import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9LongCoefficient
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9FiniteTransport
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9IntegerFibre
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9RectangleSieve
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuPrereqWFExternalFamily
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuPrereqWFExternalParameters

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.FouvryG9RectangleUpperTransport :
    (∀ (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPN : ∀ p ∈ P, p.Coprime N) {Q η z H : ℝ} (hQ : 0 ≤ Q) (hD : 2 ≤ MathlibNt.SieveTheory.LiLiuPrereqWF.externalInternalLevel Q η) (hη : 0 < η) (hηu : η < 1/8) (hcut : ∀ p ∈ P, (p : ℝ) < z) (hH : 0 ≤ H) (hr : ∀ d ∈ Finset.Icc 1 ⌊Q⌋₊, |MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.bilinearDiscrepancy (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9LongProducts N ρ k) (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RectanglePrimeSupport N ρ k) (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9LongAlpha N ρ k) (MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RectangleBeta N) N d| ≤ H/d.totient), let U := MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9LongProducts N ρ k; let V := MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RectanglePrimeSupport N ρ k; let α := MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9LongAlpha N ρ k; let β := MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RectangleBeta N; let D := MathlibNt.SieveTheory.LiLiuPrereqWF.externalInternalLevel Q η; MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RectangleSifted N ρ k P ≤ (∑ t ∈ MathlibNt.SieveTheory.LiLiuPrereqWF.externalTags true P D η z, ∑ d ∈ (P.prod id).divisors, MathlibNt.SieveTheory.LiLiuPrereqWF.externalTerm true P D η z t d * MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.g9IntegerFibreCenter U V α β d) + (∑ t ∈ MathlibNt.SieveTheory.LiLiuPrereqWF.externalTags true P D η z, |MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.signedError U V (Finset.Ioc 0 ⌊Q⌋₊) α β (fun d => MathlibNt.SieveTheory.LiLiuPrereqWF.externalTerm true P D η z t d) N|) + ((MathlibNt.SieveTheory.LiLiuPrereqWF.externalTags true P D η z).card : ℝ)*H*(4/D^(η^2))*(1+Real.log (⌊Q⌋₊ : ℕ))^2) := by
  exact MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9Rectangle_upper_transport
