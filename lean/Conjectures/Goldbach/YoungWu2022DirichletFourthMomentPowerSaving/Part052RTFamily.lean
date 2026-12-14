import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part005RTPower
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part048AspectLogDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part011RTRelations
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part018RTEigen
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D08
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part026RedB05

-- RTFamily. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
namespace YoungWu.Angle.Heat.Hecke

open Erdos287.HolomorphicSieve CongruenceSubgroup RamanujanPeterssonGeneral

variable {w p : ℕ}

lemma rt_scale_mul (w a b : ℕ) :
    traceScale w (a*b) = traceScale w a * traceScale w b := by
  unfold traceScale
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

lemma rt_scale_square (hw : 2 ≤ w) (hp : p.Prime) :
    (p : ℂ) ^ (((2*w : ℕ) : ℤ) - 1) = (traceScale w p : ℂ) ^ 2 := by
  have e : (p : ℝ) ^ (2*w-1 : ℕ) = (traceScale w p) ^ 2 := by
    rw [← traceScale_sq p hp.pos, sq p, rt_scale_mul, sq]
  rw [show ((2*w:ℕ):ℤ) - 1 = ((2*w-1:ℕ):ℤ) by omega, zpow_natCast]
  exact_mod_cast e

theorem rt_family_eigen (H : Family w) (i : H.index) (hp : p.Prime) :
    IsHeckeEigenformAt (N := 1) (k := ((2*w:ℕ):ℤ))
      (H.forms i) p ((traceScale w p * H.lam i p : ℝ) : ℂ) := by
  intro n
  change qCoefficient (H.forms i) (p*n) +
      (if p ∣ n then (p : ℂ)^(((2*w:ℕ):ℤ)-1) * qCoefficient (H.forms i) (n/p) else 0) =
    ((traceScale w p * H.lam i p : ℝ) : ℂ) * qCoefficient (H.forms i) n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [cusp_const]
  rw [H.fourier, H.fourier, H.fourier, rt_scale_mul, rt_scale_square H.weight_ge hp]
  have h := congrArg (fun x : ℝ => (x : ℂ)) (lam_prime H i hp hn)
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd] at h ⊢
    have he := rt_scale_mul w p (n/p)
    rw [Nat.mul_div_cancel' hd] at he
    rw [he]
    push_cast at h ⊢
    linear_combination (traceScale w p : ℂ)^2 * (traceScale w (n/p) : ℂ) * h
  · rw [ite_eq_right hd] at h ⊢
    push_cast at h ⊢
    linear_combination (traceScale w p : ℂ) * (traceScale w n : ℂ) * h

theorem rt_family_has_eigen (H : Family w) (i : H.index) (hp : p.Prime) :
    ∃ f : CuspForm (Gamma0 1) (((2*w-2:ℕ):ℤ)+2), f ≠ 0 ∧
      IsHeckeEigenformAt (N := 1) f p ((traceScale w p * H.lam i p : ℝ) : ℂ) := by
  have hw := H.weight_ge
  rw [show ((2*w-2:ℕ):ℤ)+2 = ((2*w:ℕ):ℤ) by omega]
  refine ⟨H.forms i, ?_, rt_family_eigen H i hp⟩
  intro h
  have he := q_one H i
  rw [h, qCoefficient_zero] at he
  exact zero_ne_one he

theorem rt_lam_le (H : Family w) (i : H.index) (hp : p.Prime) {α β : ℂ}
    (hs : α + β = ((traceScale w p * H.lam i p : ℝ) : ℂ))
    (ha : ‖α‖^2 ≤ (p : ℝ)^((2*w-2)+1)) (hb : ‖β‖^2 ≤ (p : ℝ)^((2*w-2)+1)) :
    |H.lam i p| ≤ 2 := by
  have hw := H.weight_ge
  have hpos : 0 < traceScale w p := by
    have := hp.pos
    unfold traceScale
    positivity
  have hsq : (p : ℝ)^((2*w-2)+1) = traceScale w p ^ 2 := by
    rw [show 2*w-2+1 = 2*w-1 by omega, ← traceScale_sq p hp.pos, sq p, rt_scale_mul, sq]
  rw [hsq] at ha hb
  have h := (norm_add_le α β).trans (add_le_add
    (le_of_sq_le_sq ha hpos.le) (le_of_sq_le_sq hb hpos.le))
  rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hpos, ← mul_two] at h
  exact le_of_mul_le_mul_left h hpos

end YoungWu.Angle.Heat.Hecke
end

-- RTFinal. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
section

namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset CongruenceSubgroup

theorem ellSum_of_power_trace (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (w : ℕ) (hw : Even w) (hw0 : 0 < w) (n : ℕ) (hn : 1 ≤ n)
    (S : Multiset ℂ) (hS : LinearMap.trace ℂ (VMod 1 w)
      (heckeSeq (opV 1 w (pzT p)) (opV 1 w (Dalg p w)) p ((w : ℤ) + 2) n) =
        (S.map (· ^ n)).sum) :
    (ellSum (GaloisField p n) (fun W => symTrace w (traceFrob W) (p ^ n)) : ℂ) =
      -(variableChangeCard (p ^ n) : ℂ) * ((S.map (· ^ n)).sum / 2 + 1) := by
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p n hn0
  have hchar : ringChar (GaloisField p n) = p := ringChar.eq (GaloisField p n) p
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have ht := trace_heckeSeq_one p hp5 w hw hw0 n hn
  rw [hS] at ht
  have key : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
      (symTrace w t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) =
      -(S.map (· ^ n)).sum - 2 := by linear_combination ht
  have e : (ellSum (GaloisField p n) (fun W => (symTrace w (traceFrob W) (p ^ n) : ℂ))) =
      ((ellSum (GaloisField p n) (fun W => symTrace w (traceFrob W) (p ^ n)) : ℤ) : ℂ) := by
    simp [ellSum, Int.cast_sum]
  have e2 := shortSum_eq_sum_traceCount (F := GaloisField p n) (fun a => symTrace w a (p ^ n))
  rw [e, ellSum_eq_shortSum h2 h3 (fun a => symTrace w a (p ^ n))]
  rw [e2, hcard]
  have hq : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  have hC : ∀ t : ℤ, (traceCount (GaloisField p n) t : ℂ) =
      (((p : ℂ) ^ n - 1) / 2) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) := by
    intro t
    have := traceCount_eq_hurwitzP p hp5 n hn t
    have h' := congrArg (fun x : ℚ => (x : ℂ)) this
    push_cast at h' ⊢
    exact h'
  push_cast
  simp_rw [hC]
  have : ∀ t ∈ Finset.Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n),
      ((p : ℂ) ^ n - 1) / 2 * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) *
        (symTrace w t (p ^ n) : ℂ) = ((p : ℂ) ^ n - 1) / 2 *
        ((symTrace w t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ)) :=
    fun t _ => by ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have key' := key
  rw [key']
  simp only [variableChangeCard]
  push_cast [Nat.cast_sub hq]
  ring

theorem ellSum_of_eigen (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (w : ℕ) (hw : Even w) (hw0 : 0 < w)
    (f : CuspForm (Gamma0 1) ((w:ℤ)+2)) (γ : ℂ) (hf : f ≠ 0)
    (he : IsHeckeEigenformAt (N := 1) f p γ) :
    ∃ S : Multiset ℂ, ∃ α β : ℂ, α ∈ S ∧ β ∈ S ∧ α + β = γ ∧ α * β = (p:ℂ)^(w+1) ∧
      ∀ n : ℕ, 1 ≤ n →
        (ellSum (GaloisField p n) (fun W => symTrace w (traceFrob W) (p ^ n)) : ℂ) =
          -(variableChangeCard (p ^ n) : ℂ) * ((S.map (· ^ n)).sum / 2 + 1) := by
  have hpN : ¬ p ∣ 1 := (Fact.out : p.Prime).not_dvd_one
  haveI := finiteDimensional_VMod 1 w
  obtain ⟨v, hv, hT, hD⟩ := exists_eigen_opV 1 w hw p hpN f γ hf he
  obtain ⟨S, hS, α, β, heq, hprod, hsub⟩ := exists_multiset_trace_heckeSeq
    (opV 1 w (pzT p)) (opV 1 w (Dalg p w)) (commute_opV 1 w hw p hpN) p ((w:ℤ)+2)
    γ v hv hT hD
  rw [show (w:ℤ) + 2 - 1 = ((w+1:ℕ):ℤ) by omega, zpow_natCast] at hprod
  have hle : ({α, β} : Multiset ℂ) ⊆ S := Multiset.subset_of_le hsub
  exact ⟨S, α, β, hle (by simp), hle (by simp), heq, hprod,
    fun n hn => ellSum_of_power_trace p hp5 w hw hw0 n hn S (hS n)⟩

end RamanujanPeterssonGeneral
end

section
namespace YoungWu.Angle.Heat.Hecke

theorem rt_lam_bound {w p : ℕ} (H : Family w) (i : H.index)
    (hp : p.Prime) (hlarge : 1344 ≤ p) : |H.lam i p| ≤ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hl := H.weight_ge
  have hw : Even (2*w-2) := ⟨w-1, by omega⟩
  have hw0 : 0 < 2*w-2 := by omega
  obtain ⟨f,hf,he⟩ := rt_family_has_eigen H i hp
  obtain ⟨S,α,β,ha,hb,hs,_,e⟩ :=
    RamanujanPeterssonGeneral.ellSum_of_eigen p (by omega) (2*w-2) hw hw0 f _ hf he
  exact rt_lam_le H i hp hs
    (R67.yw_root_bound p hlarge (2*w-2) hw hw0 S e ha)
    (R67.yw_root_bound p hlarge (2*w-2) hw hw0 S e hb)

end YoungWu.Angle.Heat.Hecke
end
end
