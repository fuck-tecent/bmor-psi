import Mathlib
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.LinearCombination.Lemmas

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_03_01
namespace Erdos634.Geometry.A1Pos

open Set

theorem not_subsingleton_of_mem_Ioo {a b c d y : ℝ} (hcd : c < d) (hy : y ∈ Ioo a b)
    (hy2 : y ∈ Icc c d) (hsub : (Icc a b ∩ Icc c d).Subsingleton) : False := by
  have hyin : y ∈ Icc a b ∩ Icc c d := ⟨Ioo_subset_Icc_self hy, hy2⟩
  rcases lt_or_eq_of_le hy2.2 with hyd | hyd
  · have hmin : y < min b d := lt_min hy.2 hyd
    have hz : (y + min b d) / 2 ∈ Icc a b ∩ Icc c d := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [hy.1]
      · linarith [min_le_left b d]
      · linarith [hy2.1]
      · linarith [min_le_right b d]
    have := hsub hz hyin
    linarith
  · have hcy : c < y := hyd ▸ hcd
    have hmax : max a c < y := max_lt hy.1 hcy
    have hz : (max a c + y) / 2 ∈ Icc a b ∩ Icc c d := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [le_max_left a c]
      · linarith [hy.2]
      · linarith [le_max_right a c]
      · linarith [hy2.2]
    have := hsub hz hyin
    linarith

theorem endpoint_of_subsingleton {a b c d y : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : (Icc a b ∩ Icc c d).Subsingleton) (h1 : y ∈ Icc a b) (h2 : y ∈ Icc c d) :
    (y = a ∨ y = b) ∧ (y = c ∨ y = d) := by
  constructor
  · by_contra h
    push Not at h
    exact not_subsingleton_of_mem_Ioo hcd
      ⟨lt_of_le_of_ne h1.1 (Ne.symm h.1), lt_of_le_of_ne h1.2 h.2⟩ h2 hsub
  · by_contra h
    push Not at h
    rw [inter_comm] at hsub
    exact not_subsingleton_of_mem_Ioo hab
      ⟨lt_of_le_of_ne h2.1 (Ne.symm h.1), lt_of_le_of_ne h2.2 h.2⟩ h1 hsub

variable {ι Q : Type*}

def chainUnion (S : Finset ι) (a b : ι → ℝ) : Set ℝ := ⋃ e ∈ S, Icc (a e) (b e)

theorem isClosed_chainUnion (S : Finset ι) (a b : ι → ℝ) : IsClosed (chainUnion S a b) :=
  S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc

theorem isCompact_chainUnion (S : Finset ι) (a b : ι → ℝ) : IsCompact (chainUnion S a b) :=
  S.finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc

structure IsChain (S : Finset ι) (a b : ι → ℝ) (φ : ℝ → Q) : Prop where
  lt : ∀ e ∈ S, a e < b e
  disj : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → (Icc (a e) (b e) ∩ Icc (a e') (b e')).Subsingleton
  cls : ∀ e ∈ S, φ (a e) = φ (b e)

theorem anchor {S : Finset ι} {a b : ι → ℝ} {φ : ℝ → Q} (hS : IsChain S a b φ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ chainUnion S a b) :
    ∃ p ≤ t₀, Icc p t₀ ⊆ chainUnion S a b ∧
      (∀ p', p' ≤ t₀ → Icc p' t₀ ⊆ chainUnion S a b → p ≤ p') ∧
      ∀ e ∈ S, t₀ ∈ Icc (a e) (b e) → φ (a e) = φ p := by
  classical
  set U := chainUnion S a b with hU
  set C := connectedComponentIn U t₀ with hC
  have hUc : IsClosed U := isClosed_chainUnion S a b
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have ht₀C : t₀ ∈ C := mem_connectedComponentIn ht₀
  have hCU : C ⊆ U := connectedComponentIn_subset U t₀
  have hCclosed : IsClosed C := by
    have hcl : closure C ⊆ C :=
      hCpre.closure.subset_connectedComponentIn (subset_closure ht₀C)
        (closure_minimal hCU hUc)
    exact closure_subset_iff_isClosed.mp hcl
  have hCbdd : BddBelow C := ((isCompact_chainUnion S a b).bddBelow).mono hCU
  have hCne : C.Nonempty := ⟨t₀, ht₀C⟩
  set p := sInf C with hp
  have hpC : p ∈ C := hCclosed.csInf_mem hCne hCbdd
  have hpt : p ≤ t₀ := csInf_le hCbdd ht₀C
  
  have hsubC : ∀ s : Set ℝ, IsPreconnected s → s ⊆ U → ∀ y ∈ s, y ∈ C → s ⊆ C := by
    intro s hs hsU y hys hyC
    have := hs.subset_connectedComponentIn hys hsU
    rwa [← connectedComponentIn_eq hyC] at this
  have hIcc : Icc p t₀ ⊆ C := hCpre.Icc_subset hpC ht₀C
  refine ⟨p, hpt, hIcc.trans hCU, ?_, ?_⟩
  · intro p' hp' hsub
    have : Icc p' t₀ ⊆ C :=
      hsubC _ isPreconnected_Icc hsub t₀ ⟨hp', le_rfl⟩ ht₀C
    exact csInf_le hCbdd (this ⟨le_rfl, hp'⟩)
  
  obtain ⟨e₀, he₀S, hpe₀⟩ : ∃ e ∈ S, p ∈ Icc (a e) (b e) := by
    have := hCU hpC
    simp only [hU, chainUnion, mem_iUnion] at this
    obtain ⟨e, he, hpe⟩ := this
    exact ⟨e, he, hpe⟩
  have hae₀ : a e₀ = p := by
    have hsub : Icc (a e₀) (b e₀) ⊆ C := by
      refine hsubC _ isPreconnected_Icc ?_ p hpe₀ hpC
      intro z hz
      simp only [hU, chainUnion, mem_iUnion]
      exact ⟨e₀, he₀S, hz⟩
    have h1 : p ≤ a e₀ := csInf_le hCbdd (hsub ⟨le_rfl, (hS.lt e₀ he₀S).le⟩)
    exact le_antisymm hpe₀.1 h1
  
  intro e heS he₀
  by_contra hbad
  let G : Set ℝ := ⋃ e' ∈ S.filter (fun e' => φ (a e') = φ p), Icc (a e') (b e')
  let B : Set ℝ := ⋃ e' ∈ S.filter (fun e' => φ (a e') ≠ φ p), Icc (a e') (b e')
  have hGc : IsClosed G := (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_Icc
  have hBc : IsClosed B := (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_Icc
  have hcov : C ⊆ G ∪ B := by
    intro z hz
    have := hCU hz
    simp only [hU, chainUnion, mem_iUnion] at this
    obtain ⟨e', he', hz'⟩ := this
    by_cases hg : φ (a e') = φ p
    · left
      exact mem_biUnion (Finset.mem_filter.mpr ⟨he', hg⟩) hz'
    · right
      exact mem_biUnion (Finset.mem_filter.mpr ⟨he', hg⟩) hz'
  have hG : (C ∩ G).Nonempty :=
    ⟨p, hpC, mem_biUnion (Finset.mem_filter.mpr ⟨he₀S, by rw [hae₀]⟩) hpe₀⟩
  have hB : (C ∩ B).Nonempty :=
    ⟨t₀, ht₀C, mem_biUnion (Finset.mem_filter.mpr ⟨heS, hbad⟩) he₀⟩
  obtain ⟨y, -, hyG, hyB⟩ := isPreconnected_closed_iff.mp hCpre G B hGc hBc hcov hG hB
  obtain ⟨e₁, he₁, hy₁⟩ := mem_iUnion₂.mp hyG
  obtain ⟨e₂, he₂, hy₂⟩ := mem_iUnion₂.mp hyB
  rw [Finset.mem_filter] at he₁ he₂
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    exact he₂.2 he₁.2
  obtain ⟨hy1, hy2⟩ := endpoint_of_subsingleton (hS.lt e₁ he₁.1) (hS.lt e₂ he₂.1)
    (hS.disj e₁ he₁.1 e₂ he₂.1 hne) hy₁ hy₂
  have hφ1 : φ y = φ (a e₁) := by
    rcases hy1 with h | h
    · rw [h]
    · rw [h, hS.cls e₁ he₁.1]
  have hφ2 : φ y = φ (a e₂) := by
    rcases hy2 with h | h
    · rw [h]
    · rw [h, hS.cls e₂ he₂.1]
  exact he₂.2 (hφ2.symm.trans (hφ1.trans he₁.2))

theorem class_eq {S T : Finset ι} {a b : ι → ℝ} {φ : ℝ → Q} (hS : IsChain S a b φ)
    (hT : IsChain T a b φ) {t₀ : ℝ}
    (htr₁ : ∀ p < t₀, Icc p t₀ ⊆ chainUnion S a b → Icc p t₀ ⊆ chainUnion T a b)
    (htr₂ : ∀ p < t₀, Icc p t₀ ⊆ chainUnion T a b → Icc p t₀ ⊆ chainUnion S a b)
    {e e' : ι} (he : e ∈ S ∨ e ∈ T) (he' : e' ∈ S ∨ e' ∈ T)
    (h0 : t₀ ∈ Icc (a e) (b e)) (h0' : t₀ ∈ Icc (a e') (b e')) :
    φ (a e) = φ (a e') := by
  have memU : ∀ {R : Finset ι} {g : ι}, g ∈ R → t₀ ∈ Icc (a g) (b g) → t₀ ∈ chainUnion R a b :=
    fun hg h => mem_biUnion hg h
  
  have key : t₀ ∈ chainUnion S a b → t₀ ∈ chainUnion T a b →
      ∃ p, (∀ g ∈ S, t₀ ∈ Icc (a g) (b g) → φ (a g) = φ p) ∧
        (∀ g ∈ T, t₀ ∈ Icc (a g) (b g) → φ (a g) = φ p) := by
    intro hs ht
    obtain ⟨p, hp, hpU, hpmin, hpcls⟩ := anchor hS hs
    obtain ⟨q, hq, hqU, hqmin, hqcls⟩ := anchor hT ht
    have hqp : q ≤ p := by
      rcases lt_or_eq_of_le hp with h | h
      · exact hqmin p hp (htr₁ p h hpU)
      · rw [h]; exact hq
    have hpq : p ≤ q := by
      rcases lt_or_eq_of_le hq with h | h
      · exact hpmin q hq (htr₂ q h hqU)
      · rw [h]; exact hp
    have heq : p = q := le_antisymm hpq hqp
    exact ⟨p, hpcls, fun g hg h => by rw [hqcls g hg h, heq]⟩
  rcases he with he | he <;> rcases he' with he' | he'
  · obtain ⟨p, -, -, -, hcls⟩ := anchor hS (memU he h0)
    rw [hcls e he h0, hcls e' he' h0']
  · obtain ⟨p, h1, h2⟩ := key (memU he h0) (memU he' h0')
    rw [h1 e he h0, h2 e' he' h0']
  · obtain ⟨p, h1, h2⟩ := key (memU he' h0') (memU he h0)
    rw [h2 e he h0, h1 e' he' h0']
  · obtain ⟨p, -, -, -, hcls⟩ := anchor hT (memU he h0)
    rw [hcls e he h0, hcls e' he' h0']

end Erdos634.Geometry.A1Pos
end PackMod_03_01

section PackMod_03_02
namespace Erdos634.SideNoB

variable {e f b P Q R : ℕ}

theorem f_dvd_Q (hco : Nat.Coprime e f) (hb : b + e * e = f * f)
    (hwalk : P * (e * f) + Q * b + R * (f * f) = f * f * f) : f ∣ Q := by
  
  have h1 : f ∣ Q * b := by
    have hA : f ∣ P * (e * f) := ⟨P * e, by ring⟩
    have hB : f ∣ R * (f * f) := ⟨R * f, by ring⟩
    have hC : f ∣ P * (e * f) + Q * b + R * (f * f) := by rw [hwalk]; exact ⟨f * f, by ring⟩
    have h4 : f ∣ P * (e * f) + Q * b := by simpa using Nat.dvd_sub hC hB
    simpa using Nat.dvd_sub h4 hA
  
  have h2 : f ∣ Q * (e * e) := by
    have hsum : Q * b + Q * (e * e) = Q * (f * f) := by rw [← Nat.mul_add, hb]
    have hqf : f ∣ Q * (f * f) := ⟨Q * f, by ring⟩
    rw [← hsum] at hqf
    simpa using Nat.dvd_sub hqf h1
  
  have hcop : Nat.Coprime f (e * e) :=
    (Nat.coprime_comm.mp hco).mul_right (Nat.coprime_comm.mp hco)
  exact hcop.dvd_of_dvd_mul_right h2

theorem side_no_b (hco : Nat.Coprime e f)
    (hb : b + e * e = f * f)
    (hwalk : P * (e * f) + Q * b + R * (f * f) = f * f * f)
    (hgamma : 1 ≤ R) (hthin : e * e < f) : Q = 0 := by
  by_contra hQ
  have hQpos : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ
  have hfQ : f ∣ Q := f_dvd_Q hco hb hwalk
  have hQf : f ≤ Q := Nat.le_of_dvd (by omega) hfQ
  have hbterm : f * b ≤ Q * b := Nat.mul_le_mul_right b hQf
  have hcterm : f * f ≤ R * (f * f) := Nat.le_mul_of_pos_left _ (by omega)
  have hfb : f * b + f * (e * e) = f * f * f := by
    calc f * b + f * (e * e) = f * (b + e * e) := by ring
      _ = f * (f * f) := by rw [hb]
      _ = f * f * f := by ring
  have hgap : f * (e * e) < f * f := Nat.mul_lt_mul_of_pos_left hthin (by omega)
  omega

theorem star_identity {q t : ℕ} (hb : b + e * e = f * f) (hf : 0 < f)
    (hQ : Q = f * q) (hq : q = t + 1)
    (hwalk : P * (e * f) + Q * b + R * (f * f) = f * f * f) :
    t * b + R * f + P * e = e * e := by
  subst hQ; subst hq
  have hcancel : f * (P * e + (t + 1) * b + R * f) = f * (f * f) := by
    have hassoc : f * (f * f) = f * f * f := by ring
    rw [hassoc, ← hwalk]; ring
  have hdiv : P * e + (t + 1) * b + R * f = f * f := Nat.eq_of_mul_eq_mul_left hf hcancel
  have hexp : (t + 1) * b = t * b + b := by ring
  omega

theorem side_no_b_uncond (hco : Nat.Coprime e f) (hef : e < f)
    (hb : b + e * e = f * f)
    (hwalk : P * (e * f) + Q * b + R * (f * f) = f * f * f)
    (hgamma : 1 ≤ R) : Q = 0 := by
  have hf : 0 < f := by omega
  have he : 0 < e ∨ e = 0 := by omega
  by_contra hQ0
  obtain ⟨q, hq⟩ := f_dvd_Q hco hb hwalk
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exfalso; rw [h, Nat.mul_zero] at hq; exact hQ0 hq
    · exact h
  obtain ⟨t, ht⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  have hstar : t * b + R * f + P * e = e * e := star_identity hb hf hq ht hwalk
  have hepos : 0 < e := by
    rcases he with h | h
    · exact h
    · exfalso; subst h; simp at hstar; omega
  
  have hdvd : e ∣ t * f + R := by
    have h1 : e ∣ t * b + R * f := by
      have hsub : t * b + R * f = e * e - P * e := by omega
      rw [hsub]; exact Nat.dvd_sub ⟨e, by ring⟩ ⟨P, by ring⟩
    have h2 : f * (t * f + R) = (t * b + R * f) + t * (e * e) := by
      calc f * (t * f + R) = t * (f * f) + R * f := by ring
        _ = t * (b + e * e) + R * f := by rw [hb]
        _ = (t * b + R * f) + t * (e * e) := by ring
    have h3 : e ∣ f * (t * f + R) := by rw [h2]; exact Nat.dvd_add h1 ⟨t * e, by ring⟩
    exact hco.dvd_of_dvd_mul_left h3
  obtain ⟨k, hk⟩ := hdvd
  
  have hkey : f * (t * f + R) + P * e = e * e * (t + 1) := by
    calc f * (t * f + R) + P * e = t * (f * f) + R * f + P * e := by ring
      _ = t * (b + e * e) + R * f + P * e := by rw [hb]
      _ = (t * b + R * f + P * e) + t * (e * e) := by ring
      _ = e * e + t * (e * e) := by rw [hstar]
      _ = e * e * (t + 1) := by ring
  have hbound : f * k ≤ e * (t + 1) := by
    have h5 : e * (f * k) ≤ e * (e * (t + 1)) := by
      rw [hk] at hkey
      calc e * (f * k) ≤ f * (e * k) + P * e := by nlinarith
        _ = e * e * (t + 1) := hkey
        _ = e * (e * (t + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h5 hepos
  
  have hkt : k ≤ t := by
    by_contra hcon
    have h1 : t + 1 ≤ k := by omega
    have h2 : f * (t + 1) ≤ f * k := Nat.mul_le_mul_left f h1
    have h3 : e * (t + 1) < f * (t + 1) := Nat.mul_lt_mul_of_pos_right hef (by omega)
    omega
  
  have h6 : e * k ≤ e * t := Nat.mul_le_mul_left e hkt
  have h7 : e * t ≤ f * t := Nat.mul_le_mul_right t (le_of_lt hef)
  have h8 : f * t = t * f := by ring
  omega

theorem side_no_b_e_one {f b P Q R : ℕ} (hf : 2 ≤ f)
    (hb : b + 1 * 1 = f * f)
    (hwalk : P * (1 * f) + Q * b + R * (f * f) = f * f * f)
    (hgamma : 1 ≤ R) : Q = 0 :=
  side_no_b (Nat.coprime_one_left f) hb hwalk hgamma (by omega)

theorem p_le_f_sub_two {f p R : ℕ} (hR : R + p = f) (h2 : 2 ≤ R) : p ≤ f - 2 := by omega

theorem side_no_a_f2 {p R : ℕ} (hR : R + p = 2) (h2 : 2 ≤ R) : p = 0 := by omega

theorem f3_p_eq_one {p R : ℕ} (hR : R + p = 3) (h2 : 2 ≤ R) (hp : 1 ≤ p) : p = 1 := by omega

theorem side_quantized {e f x z : ℕ} (hf : 1 ≤ f) (hco : Nat.Coprime e f)
    (h : x * e + z * f = f * f) : f ∣ x := by
  have hd : f ∣ x * e := by
    have h2 : f ∣ z * f := ⟨z, Nat.mul_comm z f⟩
    have h3 : f ∣ f * f := ⟨f, rfl⟩
    have h5 : f * f - z * f = x * e := by omega
    have h6 := Nat.dvd_sub h3 h2
    rwa [h5] at h6
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_comm.mp hco)) hd

theorem side_a_quantized {e f P Q R : ℕ} (hco : Nat.Coprime e f) (hef : e < f)
    (b : ℕ) (hb : b + e * e = f * f)
    (hwalk : P * (e * f) + Q * b + R * (f * f) = f * f * f)
    (hgamma : 1 ≤ R) : f ∣ P := by
  have hf : 0 < f := by omega
  have hQ0 : Q = 0 := side_no_b_uncond hco hef hb hwalk hgamma
  subst hQ0
  simp only [Nat.zero_mul, Nat.add_zero] at hwalk
  have hkey : f * (P * e + R * f) = f * (f * f) := by
    have h1 : f * (P * e + R * f) = P * (e * f) + R * (f * f) := by ring
    rw [h1, hwalk]; ring
  have hred : P * e + R * f = f * f := Nat.eq_of_mul_eq_mul_left hf hkey
  exact side_quantized hf hco hred

theorem c_corner_forces_side_a {f p : ℕ} (hf : 1 ≤ f) (hPpos : 0 < f * p) : 1 ≤ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp at hPpos
  · exact hp

end Erdos634.SideNoB
end PackMod_03_02

section PackMod_03_03
namespace PgramTiling22
abbrev Z15 := Int × Int
abbrev Pt := Int × Int × Int × Int
def zmul (u v : Z15) : Z15 := (u.1*v.1 + 15*u.2*v.2, u.1*v.2 + u.2*v.1)
def zsub (u v : Z15) : Z15 := (u.1 - v.1, u.2 - v.2)
def zadd (u v : Z15) : Z15 := (u.1 + v.1, u.2 + v.2)
def znonneg (z : Z15) : Bool :=
  if 0 <= z.1 then (if 0 <= z.2 then true else 15*z.2*z.2 <= z.1*z.1)
  else (if z.2 < 0 then false else z.1*z.1 <= 15*z.2*z.2)
def znonpos (z : Z15) : Bool := znonneg (-z.1, -z.2)
def zpos (z : Z15) : Bool := !(znonpos z)
def px (p : Pt) : Z15 := (p.1, p.2.1)
def py (p : Pt) : Z15 := (p.2.2.1, p.2.2.2)
def cross (o a b : Pt) : Z15 :=
  zsub (zmul (zsub (px a) (px o)) (zsub (py b) (py o))) (zmul (zsub (py a) (py o)) (zsub (px b) (px o)))
def dist2 (p q : Pt) : Z15 :=
  zadd (zmul (zsub (px q) (px p)) (zsub (px q) (px p))) (zmul (zsub (py q) (py p)) (zsub (py q) (py p)))
abbrev Tri := Pt × Pt × Pt
def t1 (t : Tri) : Pt := t.1
def t2 (t : Tri) : Pt := t.2.1
def t3 (t : Tri) : Pt := t.2.2
def congOK (t : Tri) : Bool :=
  let d1 := dist2 (t1 t) (t2 t); let d2 := dist2 (t2 t) (t3 t); let d3 := dist2 (t3 t) (t1 t)
  let s : List Z15 := [d1, d2, d3]
  s.contains ((64:Int),(0:Int)) && s.contains ((144:Int),(0:Int)) && s.contains ((256:Int),(0:Int))
  && d1.2 == 0 && d2.2 == 0 && d3.2 == 0 && (d1.1 + d2.1 + d3.1 == 464)
def q1 : Pt := (0,0,0,0)
def q2 : Pt := (44,0,0,0)
def q3 : Pt := (66,0,0,6)
def q4 : Pt := (22,0,0,6)
def insideOK (t : Tri) : Bool :=
  zpos (cross (t1 t) (t2 t) (t3 t)) &&
  [t1 t, t2 t, t3 t].all (fun v =>
    znonneg (cross q1 q2 v) && znonneg (cross q2 q3 v) &&
    znonneg (cross q3 q4 v) && znonneg (cross q4 q1 v))
def sepBy (P Q : Pt) (A B : Tri) : Bool :=
  let sA := [t1 A, t2 A, t3 A].map (fun v => cross P Q v)
  let sB := [t1 B, t2 B, t3 B].map (fun v => cross P Q v)
  (sA.all znonneg && sB.all znonpos) || (sA.all znonpos && sB.all znonneg)
def edgeOf (t : Tri) (e : Nat) : Pt × Pt :=
  if e == 0 then (t1 t, t2 t) else if e == 1 then (t2 t, t3 t) else (t3 t, t1 t)
def area2 (t : Tri) : Z15 := cross (t1 t) (t2 t) (t3 t)

def area2target : Z15 := ((0:Int), (528:Int))
def tiles : List Tri := [
  ((0,0,0,0), (8,0,0,0), (11,0,0,3)),
  ((8,0,0,0), (16,0,0,0), (19,0,0,3)),
  ((8,0,0,0), (19,0,0,3), (11,0,0,3)),
  ((16,0,0,0), (28,0,0,0), (30,0,0,2)),
  ((16,0,0,0), (23,0,0,1), (20,0,0,4)),
  ((28,0,0,0), (36,0,0,0), (39,0,0,3)),
  ((28,0,0,0), (39,0,0,3), (31,0,0,3)),
  ((36,0,0,0), (44,0,0,0), (47,0,0,3)),
  ((36,0,0,0), (47,0,0,3), (39,0,0,3)),
  ((44,0,0,0), (55,0,0,3), (47,0,0,3)),
  ((23,0,0,1), (30,0,0,2), (27,0,0,5)),
  ((23,0,0,1), (27,0,0,5), (20,0,0,4)),
  ((30,0,0,2), (34,0,0,6), (27,0,0,5)),
  ((11,0,0,3), (19,0,0,3), (22,0,0,6)),
  ((31,0,0,3), (39,0,0,3), (42,0,0,6)),
  ((31,0,0,3), (42,0,0,6), (34,0,0,6)),
  ((39,0,0,3), (47,0,0,3), (50,0,0,6)),
  ((39,0,0,3), (50,0,0,6), (42,0,0,6)),
  ((47,0,0,3), (55,0,0,3), (58,0,0,6)),
  ((47,0,0,3), (58,0,0,6), (50,0,0,6)),
  ((55,0,0,3), (66,0,0,6), (58,0,0,6)),
  ((20,0,0,4), (34,0,0,6), (22,0,0,6))
]
def wit : List (Bool × Nat) := [
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,0), (false,2), (true,0), (true,0), (true,0), (true,0), (true,0),
  (true,0), (false,2), (true,0), (true,1), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,0), (true,1),
  (true,2), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,2), (true,2), (true,2), (true,1), (true,1),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,0), (true,1), (true,0), (true,0), (true,0), (true,1),
  (true,1), (true,1), (true,2), (true,1), (true,1), (true,1), (true,1), (true,0), (true,1), (true,0), (true,1), (true,2),
  (true,1), (true,1), (true,1), (true,2), (true,2), (true,2), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1),
  (true,1), (true,1), (true,2), (true,0), (true,0), (true,0), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1),
  (true,0), (true,1), (true,0), (true,0), (true,0), (true,1), (true,2), (true,1), (true,2), (true,2), (true,2), (true,2),
  (true,2), (true,2), (true,2), (true,2), (true,1), (true,1), (true,1), (true,2), (true,0), (true,2), (true,2), (true,2),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,0), (true,1), (true,0), (true,1), (true,2), (true,2), (true,2),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,1), (true,2),
  (true,1), (true,1), (true,1), (true,1), (true,0), (true,1), (true,0), (false,0), (true,0), (false,1), (true,0), (true,0),
  (true,0), (true,0), (true,0), (true,0), (true,0), (true,1), (true,2), (true,0), (true,0), (true,0), (true,0), (true,0),
  (true,0), (true,0), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,1), (true,2),
  (true,1), (true,1), (true,1), (true,1), (true,1), (true,2), (true,0), (true,0), (true,0), (true,0), (true,0), (true,2),
  (true,2), (true,1), (true,1), (true,1), (true,2), (true,0), (true,0), (true,0), (true,2), (true,2), (true,1), (true,2),
  (true,0), (true,2), (true,2)
]
def pairSep (A B : Tri) (w : Bool × Nat) : Bool :=
  let pq := edgeOf (if w.1 then A else B) w.2
  sepBy pq.1 pq.2 A B
def checkPairs : List Tri → List (Bool × Nat) → Bool
  | [], ws => ws.isEmpty
  | t :: rest, ws =>
      let n := rest.length
      (ws.take n).length == n
      && (List.zip rest (ws.take n)).all (fun (u, w) => pairSep t u w)
      && checkPairs rest (ws.drop n)
def zsum (l : List Z15) : Z15 := l.foldl zadd ((0:Int),(0:Int))
def checkAll : Bool :=
  tiles.length == 22 && tiles.all congOK && tiles.all insideOK
  && checkPairs tiles wit && zsum (tiles.map area2) == area2target
set_option maxRecDepth 8192 in
theorem pgram22_certificate : checkAll = true := by decide
end PgramTiling22
end PackMod_03_03

section PackMod_03_04
namespace Erdos634.StripRigid

theorem no_tower_fills (e f M i j : ℤ) (he : 1 ≤ e) (hf : 0 < f)
    (hcop : IsCoprime e f) (hj : 1 ≤ j) (hi : 0 ≤ i) (hM : M ≤ f - 2)
    (hflush : j * f + i * e = M * e) : False := by
  have hdvd : e ∣ j := hcop.dvd_of_dvd_mul_right ⟨M - i, by linarith⟩
  obtain ⟨j', rfl⟩ := hdvd
  have he0 : (e : ℤ) ≠ 0 := by omega
  have hj'1 : 1 ≤ j' := by nlinarith
  have hkey : j' * f + i = M := by
    have : e * (j' * f + i) = e * M := by ring_nf; ring_nf at hflush; linarith
    exact mul_left_cancel₀ he0 this
  nlinarith

theorem no_band_tower (e f M i : ℤ) (he : 1 ≤ e) (hf : 0 < f) (hcop : IsCoprime e f)
    (hi : 0 ≤ i) (hM : M ≤ f - 2) (hflush : f + i * e = M * e) : False :=
  no_tower_fills e f M i 1 he hf hcop le_rfl hi hM (by linarith)

theorem no_strip_tower (e f M j : ℤ) (he : 1 ≤ e) (hf : 0 < f) (hcop : IsCoprime e f)
    (hj : 1 ≤ j) (hM : M ≤ f - 2) (hflush : j * f = M * e) : False :=
  no_tower_fills e f M 0 j he hf hcop hj le_rfl hM (by linarith)

theorem shift_num (e f : ℤ) :
    (e * f) ^ 2 + (f ^ 2) ^ 2 - (f ^ 2 - e ^ 2) ^ 2 = e ^ 2 * (3 * f ^ 2 - e ^ 2) := by ring

theorem shift_over_a (e f : ℤ) :
    f * (e * (3 * f ^ 2 - e ^ 2)) = (3 * f ^ 2 - e ^ 2) * (e * f) := by ring

theorem shift_gt_two_a (e f : ℤ) (he : 0 < e) (hef : e < f) :
    2 * (e * f) * f < e * (3 * f ^ 2 - e ^ 2) := by
  have hf : 0 < f := lt_trans he hef
  have h2 : e ^ 2 < f ^ 2 := by nlinarith
  nlinarith [mul_pos he (sub_pos.mpr h2)]

theorem shift_lt_three_a (e f : ℤ) (he : 0 < e) :
    e * (3 * f ^ 2 - e ^ 2) < 3 * (e * f) * f := by nlinarith

theorem reflected_crosses_mast (e f j : ℤ) (he : 0 < e) (hef : e < f) (hj : 1 ≤ j) (hj2 : j ≤ 2) :
    j * (e * f) * f < e * (3 * f ^ 2 - e ^ 2) := by
  have hf : 0 < f := lt_trans he hef
  have hA : (0:ℤ) < (e * f) * f := by positivity
  have h := shift_gt_two_a e f he hef
  nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ 2 - j) hA.le]

theorem reflected_overlaps_predecessor (e f : ℤ) (he : 0 < e) (hef : e < f) :
    (e * f) * f < e * (3 * f ^ 2 - e ^ 2) - (e * f) * f := by
  have h := shift_gt_two_a e f he hef
  linarith

theorem strip_rigid (e f : ℤ) (he : 0 < e) (hef : e < f) :
    (∀ j : ℤ, 1 ≤ j → j ≤ 2 → j * (e * f) * f < e * (3 * f ^ 2 - e ^ 2))
      ∧ (e * f) * f < e * (3 * f ^ 2 - e ^ 2) - (e * f) * f :=
  ⟨fun j hj hj2 => reflected_crosses_mast e f j he hef hj hj2,
   reflected_overlaps_predecessor e f he hef⟩

theorem strip_top_length (e f : ℤ) : f * (e * f) = e * f ^ 2 := by ring

theorem strip_count (f : ℤ) : f + f = 2 * f := by ring

theorem reflected_apex_abscissa (e f j x y : ℝ) (he : 0 < e) (hf : 0 < f)
    (h1 : (x - (j - 1) * (e * f)) ^ 2 + y ^ 2 = (f ^ 2 - e ^ 2) ^ 2)
    (h2 : (x - j * (e * f)) ^ 2 + y ^ 2 = (f ^ 2) ^ 2) :
    2 * f * x = e * ((2 * j - 3) * f ^ 2 + e ^ 2) := by
  have hx : e * (2 * f * x) = e * (e * ((2 * j - 3) * f ^ 2 + e ^ 2)) := by
    linear_combination h1 - h2
  exact mul_left_cancel₀ (ne_of_gt he) hx

theorem mast_condition_doubled (e f j x : ℝ) (he : 0 < e) (hf : 0 < f)
    (hx : 2 * f * x = e * ((2 * j - 3) * f ^ 2 + e ^ 2)) :
    x < 0 ↔ 2 * j * (e * f) * f < e * (3 * f ^ 2 - e ^ 2) := by
  constructor
  · intro h
    nlinarith [mul_pos (by linarith : (0:ℝ) < 2 * f) (neg_pos.mpr h)]
  · intro h
    nlinarith [mul_pos he hf]

theorem mast_excludes_position_one (e f x y : ℝ) (he : 0 < e) (hef : e < f)
    (h1 : (x - (1 - 1) * (e * f)) ^ 2 + y ^ 2 = (f ^ 2 - e ^ 2) ^ 2)
    (h2 : (x - 1 * (e * f)) ^ 2 + y ^ 2 = (f ^ 2) ^ 2) :
    x < 0 := by
  have hf : 0 < f := lt_trans he hef
  have hx := reflected_apex_abscissa e f 1 x y he hf h1 h2
  nlinarith [mul_pos he he, mul_pos he hf]

theorem reflected_apex_beyond_half_edge (e f j x : ℝ) (he : 0 < e) (hef : e < f) (hj : 2 ≤ j)
    (hx : 2 * f * x = e * ((2 * j - 3) * f ^ 2 + e ^ 2)) :
    (e * f) / 2 < x := by
  have hf : 0 < f := lt_trans he hef
  have key : 2 * f * (x - e * f / 2) = e * (f ^ 2 * (2 * j - 4)) + e ^ 3 := by
    linear_combination hx
  have h1 : 0 ≤ e * (f ^ 2 * (2 * j - 4)) :=
    mul_nonneg he.le (mul_nonneg (by positivity) (by linarith))
  have h2 : (0:ℝ) < e ^ 3 := by positivity
  by_contra hc
  push_neg at hc
  have : 2 * f * (x - e * f / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

theorem apex_step_is_one_edge (e f j x x' : ℝ) (hf : 0 < f)
    (hx : 2 * f * x = e * ((2 * j - 3) * f ^ 2 + e ^ 2))
    (hx' : 2 * f * x' = e * ((2 * (j + 1) - 3) * f ^ 2 + e ^ 2)) :
    x' - x = e * f := by
  have h : 2 * f * (x' - x) = 2 * f * (e * f) := by ring_nf; ring_nf at hx hx'; linarith
  exact mul_left_cancel₀ (by positivity : (2:ℝ) * f ≠ 0) h

theorem mast_reach_exactly_one (e f j : ℤ) (he : 0 < e) (hef : e < f) (hj : 1 ≤ j) :
    (2 * j * (e * f) * f < e * (3 * f ^ 2 - e ^ 2)) ↔ j = 1 := by
  have hf : 0 < f := lt_trans he hef
  constructor
  · intro h
    by_contra hne
    have hj2 : 2 ≤ j := by omega
    have h1 : (1:ℤ) ≤ 2 * j - 3 := by omega
    have hff : (0:ℤ) < f ^ 2 := by positivity
    have hle : f ^ 2 ≤ (2 * j - 3) * f ^ 2 := le_mul_of_one_le_left hff.le h1
    have hee : (0:ℤ) < e ^ 2 := by positivity
    have hpos : 0 < e * ((2 * j - 3) * f ^ 2 + e ^ 2) := mul_pos he (by linarith)
    have heq : e * ((2 * j - 3) * f ^ 2 + e ^ 2)
        = 2 * j * (e * f) * f - e * (3 * f ^ 2 - e ^ 2) := by ring
    linarith [heq ▸ hpos]
  · rintro rfl
    have hsq : e ^ 2 < f ^ 2 := by nlinarith
    nlinarith [mul_pos he (sub_pos.mpr hsq)]

theorem member_witness_191 :
    ∃ x y : ℝ,
      (x - (1 - 1) * ((1:ℝ) * 8)) ^ 2 + y ^ 2 = ((8:ℝ) ^ 2 - 1 ^ 2) ^ 2
      ∧ (x - 1 * ((1:ℝ) * 8)) ^ 2 + y ^ 2 = ((8:ℝ) ^ 2) ^ 2
      ∧ x < 0 ∧ 0 < y := by
  refine ⟨-63/16, Real.sqrt (3969 * 255 / 256), ?_, ?_, by norm_num, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · exact Real.sqrt_pos.mpr (by norm_num)

theorem layer_induction (U : ℕ → Prop) (base : U 0) (step : ∀ j, U j → U (j + 1)) :
    ∀ j, U j := fun j => Nat.rec base step j

end Erdos634.StripRigid
end PackMod_03_04

section PackMod_03_05
namespace Erdos634.WallStraddle

theorem residue_mod_f (na nb nc e f L : ℤ)
    (h : L = na * (e * f) + nb * (f ^ 2 - e ^ 2) + nc * f ^ 2) :
    f ∣ (L + nb * e ^ 2) :=
  ⟨na * e + nb * f + nc * f, by rw [h]; ring⟩

theorem residue_mod_e (na nb nc e f L : ℤ)
    (h : L = na * (e * f) + nb * (f ^ 2 - e ^ 2) + nc * f ^ 2) :
    e ∣ (L - (nb + nc) * f ^ 2) :=
  ⟨na * f - nb * e, by rw [h]; ring⟩

theorem no_single_straddler (K n : ℤ) (h1 : 0 < K - n) (h2 : K - n < 1) : False := by omega

theorem two_straddlers (s j : ℤ) (h1 : 1 ≤ j) (h2 : j ≤ s - 1) : 2 ≤ s := by omega

theorem chain_bound (C W m k : ℤ) (hm : 0 < m) (h : (C - 1) * m ≤ W) (hk : W < k * m) :
    C ≤ k := by nlinarith

theorem chain_bound_east_3_7 (C : ℤ) (h : (C - 1) * 21 ≤ 120) : C ≤ 6 := by omega

theorem chain_bound_east_5_6 (C : ℤ) (h : (C - 1) * 11 ≤ 55) : C ≤ 6 := by omega

theorem chain_bound_west_3_7 (C : ℤ) (h : (C - 1) * 21 ≤ 280) : C ≤ 14 := by omega

theorem multiplier_closure (m k N₀ : ℤ) : (m * k) ^ 2 * N₀ = k ^ 2 * (m ^ 2 * N₀) := by ring

theorem counts_1_2 : (4:ℤ) ^ 2 * 11 = 176 ∧ (6:ℤ) ^ 2 * 11 = 396 ∧ (9:ℤ) ^ 2 * 11 = 891 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem skeleton_44 : (2*2:ℤ)^2 + (1*2)^2 + 2*3*2^2 = 44 := by norm_num

theorem Q3_eq_neg_b (e f : ℤ) : -e * (-e) - f ^ 2 * 1 = -(f ^ 2 - e ^ 2) := by ring

theorem Q_step_mod_f (Qk Qk1 e f : ℤ) (h : Qk1 = -e * Qk - f ^ 2 * Qk) :
    f ∣ (Qk1 + e * Qk) :=
  ⟨-(f * Qk), by rw [h]; ring⟩

theorem b_counts_congruent (f L n1 n2 : ℤ) (h1 : f ∣ L + n1) (h2 : f ∣ L + n2) : f ∣ (n1 - n2) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 - k2, by linarith⟩

theorem b_asymmetric_forces_long_wall (f L n1 : ℤ) (hf : 3 ≤ f) (hn : 1 ≤ n1)
    (hdvd : f ∣ n1) (hlen : n1 * (f ^ 2 - 1) ≤ L) : f ^ 3 - f ≤ L := by
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 ≤ k := by nlinarith
  have hn1f : f ≤ n1 := by nlinarith
  have hpos : (0:ℤ) ≤ f ^ 2 - 1 := by nlinarith
  have hmul : f * (f ^ 2 - 1) ≤ n1 * (f ^ 2 - 1) := mul_le_mul_of_nonneg_right hn1f hpos
  nlinarith [hlen, hmul]

theorem long_wall_exceeds_width (f : ℤ) (hf : 4 ≤ f) : 3 * f ^ 2 - 1 < f ^ 3 - f := by nlinarith

theorem b_on_both_sides_or_neither (f L n1 n2 : ℤ) (hf : 4 ≤ f)
    (h1 : f ∣ L + n1) (h2 : f ∣ L + n2)
    (hwidth : L ≤ 3 * f ^ 2 - 1) (hn0 : 0 ≤ n2)
    (hlen : n1 * (f ^ 2 - 1) ≤ L) (hn : 1 ≤ n1) : 1 ≤ n2 := by
  by_contra h
  push_neg at h
  have hn2 : n2 = 0 := by omega
  subst hn2
  have hdvd : f ∣ n1 := by simpa using b_counts_congruent f L n1 0 h1 h2
  have hlong := b_asymmetric_forces_long_wall f L n1 (by omega) hn hdvd hlen
  have := long_wall_exceeds_width f hf
  omega

theorem b_count_le_three (f L n : ℤ) (hf : 2 ≤ f) (hL : L ≤ 3 * f ^ 2 - 1)
    (hfit : n * (f ^ 2 - 1) ≤ L) (hn : 0 ≤ n) : n ≤ 3 := by
  by_contra h
  push_neg at h
  have h4 : 4 ≤ n := by omega
  have hpos : (0:ℤ) ≤ f ^ 2 - 1 := by nlinarith
  have : 4 * (f ^ 2 - 1) ≤ n * (f ^ 2 - 1) := by nlinarith
  nlinarith [hfit, hL, this]

theorem b_counts_equal_horizontal (f L n1 n2 : ℤ) (hf : 4 ≤ f)
    (hL : L ≤ 3 * f ^ 2 - 1)
    (h1 : n1 * (f ^ 2 - 1) ≤ L) (h2 : n2 * (f ^ 2 - 1) ≤ L)
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (hcong : f ∣ (n1 - n2)) : n1 = n2 := by
  have b1 := b_count_le_three f L n1 (by omega) hL h1 hn1
  have b2 := b_count_le_three f L n2 (by omega) hL h2 hn2
  obtain ⟨k, hk⟩ := hcong
  rcases lt_trichotomy k 0 with hkn | hk0 | hkp
  · exfalso; nlinarith
  · subst hk0; simp at hk; omega
  · exfalso; nlinarith

private theorem b_count_le_three' (f L n : ℤ) (hf : 2 ≤ f) (hL : L ≤ 3 * f ^ 2 - 1)
    (hfit : n * (f ^ 2 - 1) ≤ L) (hn : 0 ≤ n) : n ≤ 3 := by
  by_contra h
  push_neg at h
  have h4 : 4 ≤ n := by omega
  have hpos : (0:ℤ) ≤ f ^ 2 - 1 := by nlinarith
  have : 4 * (f ^ 2 - 1) ≤ n * (f ^ 2 - 1) := by nlinarith
  nlinarith [hfit, hL, this]

theorem prefix_b_counts_equal (f x k1 k2 : ℤ) (hf : 4 ≤ f)
    (hx : x ≤ 3 * f ^ 2 - 1)
    (h1 : f ∣ x + k1) (h2 : f ∣ x + k2)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (b1 : k1 * (f ^ 2 - 1) ≤ x) (b2 : k2 * (f ^ 2 - 1) ≤ x) : k1 = k2 := by
  have t1 := b_count_le_three' f x k1 (by omega) hx b1 hk1
  have t2 := b_count_le_three' f x k2 (by omega) hx b2 hk2
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have hd : f ∣ (k1 - k2) := ⟨u - v, by linarith⟩
  obtain ⟨w, hw⟩ := hd
  rcases lt_trichotomy w 0 with hn | h0 | hp
  · exfalso; nlinarith
  · subst h0; simp at hw; omega
  · exfalso; nlinarith

theorem b_pairs_at_common_junctions
    (kNear kFar : ℤ → ℤ) (p q : ℤ)
    (agreeP : kNear p = kFar p) (agreeQ : kNear q = kFar q)
    (nearGainsOne : kNear q = kNear p + 1) :
    kFar q = kFar p + 1 := by
  rw [← agreeP, ← agreeQ]; exact nearGainsOne

theorem bb_eq_aaa_junctions :
    ({0, 3, 6} : Finset ℕ) ≠ {0, 2, 4, 6} ∧ (3 : ℕ) ∈ ({0, 3, 6} : Finset ℕ) ∧
      (3 : ℕ) ∉ ({0, 2, 4, 6} : Finset ℕ) := by
  refine ⟨?_, by decide, by decide⟩
  intro h
  have : (3 : ℕ) ∈ ({0, 2, 4, 6} : Finset ℕ) := h ▸ (by decide : (3:ℕ) ∈ ({0,3,6} : Finset ℕ))
  revert this; decide

theorem bb_eq_aaa_iff (e f : ℤ) (he : 0 < e) (hf : 0 < f) :
    2 * (f ^ 2 - e ^ 2) = 3 * (e * f) ↔ f = 2 * e := by
  constructor
  · intro h
    have hfac : (2 * f + e) * (f - 2 * e) = 0 := by linarith [h]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · omega
    · omega
  · intro h; subst h; ring

end Erdos634.WallStraddle

namespace Erdos634.WallStraddle

theorem region_count (e f : ℤ) :
    f ^ 2 + e ^ 2 + 2 * (f ^ 2 - e ^ 2) = 3 * f ^ 2 - e ^ 2 := by ring

theorem middle_base (e f : ℤ) :
    e * (3 * f ^ 2 - e ^ 2) - 2 * (e * f ^ 2) = e * (f ^ 2 - e ^ 2) := by ring

theorem middle_even (e f : ℤ) : ∃ k : ℤ, 2 * (f ^ 2 - e ^ 2) = 2 * k := ⟨f ^ 2 - e ^ 2, rfl⟩

end Erdos634.WallStraddle
end PackMod_03_05

section PackMod_03_06
namespace Erdos634.BaseBetaWalkArith

theorem eq_zero_of_dvd_of_lt (f x : ℤ) (hf : 0 < f) (hd : f ∣ x) (h0 : 0 ≤ x) (h1 : x < f) :
    x = 0 := by
  obtain ⟨s, hs⟩ := hd
  rcases lt_trichotomy s 0 with h | h | h
  · exfalso
    have hle : f * s ≤ f * (-1) := mul_le_mul_of_nonneg_left (by omega) hf.le
    linarith [hs, hle]
  · rw [h, mul_zero] at hs; exact hs
  · exfalso
    have hle : f * 1 ≤ f * s := mul_le_mul_of_nonneg_left (by omega) hf.le
    linarith [hs, hle]

theorem equal_side_no_b (e f b na nb nc : ℤ)
    (he : 1 ≤ e) (hef : e < f) (hcop : IsCoprime e f)
    (hb : b + e ^ 2 = f ^ 2) (hthin : 2 * e ^ 2 < f ^ 2)
    (hna : 0 ≤ na) (hnb : 0 ≤ nb) (hnc : 1 ≤ nc)
    (hwalk : na * (e * f) + nb * b + nc * f ^ 2 = f ^ 3) :
    nb = 0 := by
  have hf0 : (0 : ℤ) < f := by linarith
  have hbpos : 0 < b := by nlinarith
  have hnaef : 0 ≤ na * (e * f) := mul_nonneg hna (by positivity)
  have hncf : f ^ 2 ≤ nc * f ^ 2 := le_mul_of_one_le_left (by positivity) hnc
  
  have hdvd : f ∣ nb := by
    have hmul : f ∣ nb * e ^ 2 :=
      ⟨na * e + nb * f + nc * f - f ^ 2, by linear_combination nb * hb - hwalk⟩
    exact ((hcop.symm).pow_right).dvd_of_dvd_mul_right hmul
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : 0 ≤ t := by
    by_contra h
    push_neg at h
    have hneg : f * t < 0 := mul_neg_of_pos_of_neg hf0 h
    linarith [ht, hnb]
  
  have ht1 : t ≤ 1 := by
    by_contra h
    push_neg at h
    have hge : 0 ≤ b * f * (t - 2) := mul_nonneg (mul_nonneg hbpos.le hf0.le) (by omega)
    have hstep : nb * b - 2 * f * b = b * f * (t - 2) := by rw [ht]; ring
    have hbig : 2 * f * b ≤ nb * b := by linarith
    have hbe : b = f ^ 2 - e ^ 2 := by linarith
    rw [hbe] at hbig
    have hmulthin : 2 * f * e ^ 2 < f * f ^ 2 := by nlinarith [hthin, hf0]
    nlinarith [hwalk, hbig, hnaef, hncf, hmulthin]
  
  have hteq : t = 0 := by
    by_contra h
    have ht1' : t = 1 := by omega
    have hnbf : nb = f := by rw [ht, ht1']; ring
    rw [hnbf] at hwalk
    have hcancel : f * (na * e + nc * f) = f * e ^ 2 := by linear_combination hwalk - f * hb
    have hdiv : na * e + nc * f = e ^ 2 := mul_left_cancel₀ (ne_of_gt hf0) hcancel
    have hncf0 : 0 ≤ nc * f := mul_nonneg (by omega) hf0.le
    have hnale : na ≤ e := by nlinarith [hdiv, hncf0, he]
    have hd : f ∣ e * (e - na) := ⟨nc, by linear_combination -hdiv⟩
    have hfe : f ∣ (e - na) := (hcop.symm).dvd_of_dvd_mul_left hd
    have hz : e - na = 0 := eq_zero_of_dvd_of_lt f (e - na) hf0 hfe (by omega) (by omega)
    have hnaeq : na = e := by omega
    rw [hnaeq] at hdiv
    have hzero : nc * f = 0 := by linear_combination hdiv
    have hpos : 0 < nc * f := mul_pos (by omega) hf0
    omega
  rw [ht, hteq]; ring

theorem equal_side_shape (e f k na nc : ℤ)
    (he : 1 ≤ e) (hef : e < f) (hk : na = f * k)
    (hwalk : na * (e * f) + nc * f ^ 2 = f ^ 3) :
    nc = f - k * e := by
  have hf0 : (0 : ℤ) < f := by linarith
  rw [hk] at hwalk
  have hcancel : f ^ 2 * nc = f ^ 2 * (f - k * e) := by linear_combination hwalk
  exact mul_left_cancel₀ (by positivity) hcancel

theorem base_b_count (e f b na nb nc : ℤ)
    (he : 1 ≤ e) (hef : e < f) (hcop : IsCoprime e f)
    (hb : b + e ^ 2 = f ^ 2) (hvthin : 2 * e * f + e ^ 2 < f ^ 2)
    (hna : 0 ≤ na) (hnb : 0 ≤ nb) (hnc : 1 ≤ nc)
    (hwalk : na * (e * f) + nb * b + nc * f ^ 2 = e * (3 * f ^ 2 - e ^ 2)) :
    nb = e := by
  have hf0 : (0 : ℤ) < f := by linarith
  have hbpos : 0 < b := by nlinarith
  have hnaef : 0 ≤ na * (e * f) := mul_nonneg hna (by positivity)
  have hncf : f ^ 2 ≤ nc * f ^ 2 := le_mul_of_one_le_left (by positivity) hnc
  have hdvd : f ∣ (nb - e) * e ^ 2 :=
    ⟨na * e + nb * f + nc * f - 3 * e * f, by linear_combination nb * hb - hwalk⟩
  obtain ⟨t, ht⟩ := ((hcop.symm).pow_right).dvd_of_dvd_mul_right hdvd
  have ht0 : t = 0 := by
    rcases lt_trichotomy t 0 with h | h | h
    · exfalso
      have hle : f * t ≤ f * (-1) := mul_le_mul_of_nonneg_left (by omega) hf0.le
      linarith [ht, hnb, hef]
    · exact h
    · exfalso
      have hle : f * 1 ≤ f * t := mul_le_mul_of_nonneg_left (by omega) hf0.le
      have hnbge : e + f ≤ nb := by linarith [ht, hle]
      have hstep : nb * b - (e + f) * b = b * (nb - e - f) := by ring
      have hge : 0 ≤ b * (nb - e - f) := mul_nonneg hbpos.le (by linarith)
      have hbig : (e + f) * b ≤ nb * b := by linarith
      have hbe : b = f ^ 2 - e ^ 2 := by linarith
      rw [hbe] at hbig
      have hmul : f * (2 * e * f + e ^ 2) < f * f ^ 2 := by nlinarith [hvthin, hf0]
      nlinarith [hwalk, hbig, hnaef, hncf, hmul]
  rw [ht0, mul_zero] at ht
  linarith [ht]

theorem base_shape (e f l na nc b : ℤ) (he : 1 ≤ e) (hef : e < f)
    (hb : b + e ^ 2 = f ^ 2) (hl : na = f * l)
    (hwalk : na * (e * f) + e * b + nc * f ^ 2 = e * (3 * f ^ 2 - e ^ 2)) :
    nc = e * (2 - l) := by
  have hf0 : (0:ℤ) < f := by linarith
  rw [hl] at hwalk
  have hcancel : f * (f * l * e + nc * f) = f * (f * (2 * e)) := by
    have hbe : b = f ^ 2 - e ^ 2 := by linarith
    rw [hbe] at hwalk
    ring_nf
    ring_nf at hwalk
    linarith
  have h1 := mul_left_cancel₀ (ne_of_gt hf0) hcancel
  have h2 : f * nc = f * (e * (2 - l)) := by ring_nf; ring_nf at h1; linarith
  exact mul_left_cancel₀ (ne_of_gt hf0) h2

theorem base_shape_ell_le_one (e f l na nc b : ℤ) (he : 1 ≤ e) (hef : e < f)
    (hb : b + e ^ 2 = f ^ 2) (hl : na = f * l)
    (hwalk : na * (e * f) + e * b + nc * f ^ 2 = e * (3 * f ^ 2 - e ^ 2))
    (hnc1 : 1 ≤ nc) : l ≤ 1 := by
  have hshape := base_shape e f l na nc b he hef hb hl hwalk
  nlinarith [hshape, hnc1, he]

end Erdos634.BaseBetaWalkArith
end PackMod_03_06

section PackMod_03_07
open scoped BigOperators
open DirichletCharacter

namespace Erdos634.LemmaSG

variable {n : ℕ} [NeZero n]

theorem val_neg_one (χ : DirichletCharacter ℂ n) : χ (-1) = 1 ∨ χ (-1) = -1 :=
  χ.even_or_odd

theorem parity_sum (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (g : ZMod n) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ (-1) = ε), 2 * χ g =
      (∑ χ : DirichletCharacter ℂ n, χ g) + ε * ∑ χ : DirichletCharacter ℂ n, χ (-g) := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have hm : χ (-g) = χ (-1) * χ g := by rw [← map_mul]; ring_nf
  rw [hm]
  rcases val_neg_one χ with h | h <;> rcases hε with rfl | rfl <;> simp [h]
  all_goals first | (intro hh; norm_num at hh) | ring

theorem S_zero {g : ZMod n} (hg : g ≠ 1) : ∑ χ : DirichletCharacter ℂ n, χ g = 0 :=
  sum_characters_eq_zero ℂ hg

theorem lemmaG_odd_general (h3 : (-1 : ZMod n) ≠ 1) {g : ZMod n} (hg : IsUnit g) (c : ℂ)
    (hc : ∀ χ : DirichletCharacter ℂ n, χ.Odd → χ g = c) : g = 1 ∨ g = -1 := by
  by_contra hne
  push_neg at hne
  have h1 : -g ≠ 1 := fun h => hne.2 (by rw [← neg_neg g, h])
  have hs := parity_sum (-1) (Or.inr rfl) g
  rw [S_zero hne.1, S_zero h1, mul_zero, add_zero] at hs
  obtain ⟨χ₀, hχ₀⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ h3
  have ho : χ₀ (-1) = -1 := (val_neg_one χ₀).resolve_left hχ₀
  have hc0 : c ≠ 0 := by
    rw [← hc χ₀ ho]
    intro h0
    have := χ₀.unit_norm_eq_one hg.unit
    rw [IsUnit.unit_spec, h0, norm_zero] at this
    exact zero_ne_one this
  rw [Finset.sum_congr rfl (fun χ hχ => by rw [hc χ (Finset.mem_filter.mp hχ).2]),
    Finset.sum_const, nsmul_eq_mul] at hs
  have hmem : χ₀ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ (-1) = -1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩
  have hcard : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ (-1) = -1)).card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨χ₀, hmem⟩).ne'
  exact mul_ne_zero hcard (mul_ne_zero two_ne_zero hc0) hs

theorem lemmaG_even_general (h3 : (-1 : ZMod n) ≠ 1) (hφ : 6 ≤ n.totient) {g : ZMod n}
    (hg : IsUnit g) (c : ℂ) (hc : ∀ χ : DirichletCharacter ℂ n, χ.Even → χ ≠ 1 → χ g = c) :
    g = 1 ∨ g = -1 := by
  by_contra hne
  push_neg at hne
  have h1 : -g ≠ 1 := fun h => hne.2 (by rw [← neg_neg g, h])
  set E := Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ (-1) = 1) with hE
  
  have hcount := parity_sum 1 (Or.inl rfl) (1 : ZMod n)
  rw [← hE, sum_characters_eq, S_zero (by rwa [ne_eq] : -(1 : ZMod n) ≠ 1)] at hcount
  simp only [map_one, mul_one, if_true, Finset.sum_const, nsmul_eq_mul] at hcount
  
  have hs := parity_sum 1 (Or.inl rfl) g
  rw [← hE, S_zero hne.1, S_zero h1, mul_zero, add_zero, ← Finset.mul_sum] at hs
  have hs' : ∑ χ ∈ E, χ g = 0 := by
    rcases mul_eq_zero.mp hs with h | h
    · norm_num at h
    · exact h
  have h1E : (1 : DirichletCharacter ℂ n) ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, MulChar.one_apply isUnit_one.neg⟩
  rw [← Finset.add_sum_erase _ _ h1E, MulChar.one_apply hg,
    Finset.sum_congr rfl (fun χ hχ => by
      rw [hc χ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hχ)).2
        (Finset.ne_of_mem_erase hχ)]),
    Finset.sum_const, nsmul_eq_mul] at hs'
  
  have hEcard : 3 ≤ E.card := by
    have : ((2 * E.card : ℕ) : ℂ) = (n.totient : ℂ) := by push_cast; linear_combination hcount
    have := Nat.cast_injective this
    omega
  have hEr : 2 ≤ (E.erase 1).card := by rw [Finset.card_erase_of_mem h1E]; omega
  obtain ⟨χ₁, hχ₁⟩ := Finset.card_pos.mp (by omega : 0 < (E.erase 1).card)
  have hnc : ‖c‖ = 1 := by
    rw [← hc χ₁ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hχ₁)).2 (Finset.ne_of_mem_erase hχ₁)]
    have := χ₁.unit_norm_eq_one hg.unit
    rwa [IsUnit.unit_spec] at this
  have heq : ((E.erase 1).card : ℂ) * c = -1 := by linear_combination hs'
  have hn := congrArg norm heq
  rw [norm_mul, hnc, mul_one, norm_neg, norm_one, Complex.norm_natCast] at hn
  have : ((E.erase 1).card : ℝ) ≥ 2 := by exact_mod_cast hEr
  linarith

theorem lemmaG_prime_odd {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) {g : ZMod p} (hg : IsUnit g) (c : ℂ)
    (hc : ∀ χ : DirichletCharacter ℂ p, χ.Odd → χ g = c) : g = 1 ∨ g = -1 := by
  refine lemmaG_odd_general ?_ hg c hc
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = -1 + 1 := by rw [h]
          _ = 0 := by ring
    rw [Nat.cast_ofNat]; linear_combination this
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem lemmaG_prime_even {p : ℕ} [hpp : Fact p.Prime] (hp : 7 ≤ p) {g : ZMod p} (hg : IsUnit g)
    (c : ℂ) (hc : ∀ χ : DirichletCharacter ℂ p, χ.Even → χ ≠ 1 → χ g = c) : g = 1 ∨ g = -1 := by
  refine lemmaG_even_general ?_ ?_ hg c hc
  · intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = -1 + 1 := by rw [h]
          _ = 0 := by ring
      rw [Nat.cast_ofNat]; linear_combination this
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  · rw [Nat.totient_prime hpp.out]; omega

theorem control_p5 : IsUnit (2 : ZMod 5) ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1 := by
  refine ⟨?_, by decide, by decide⟩
  exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩

theorem witness_p7 : (1 : ZMod 7) = 1 ∨ (1 : ZMod 7) = -1 :=
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  lemmaG_prime_odd (le_refl 7) isUnit_one 1 (fun χ _ => map_one χ)

end Erdos634.LemmaSG
end PackMod_03_07

section PackMod_03_08
namespace Erdos634.Contiguity

open MeasureTheory Set

theorem closed_full_measure_eq {a b : ℝ} (hab : a < b) (S : Set ℝ)
    (hclosed : IsClosed S) (hsub : S ⊆ Icc a b)
    (hvol : volume S = volume (Icc a b)) : S = Icc a b := by
  have hfin : volume (Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hSfin : volume S ≠ ⊤ := by rw [hvol]; exact hfin
  
  have hdiff : volume (Icc a b \ S) = 0 := by
    rw [measure_diff hsub hclosed.measurableSet.nullMeasurableSet hSfin, hvol]
    simp
  
  have hopen : IsOpen (Ioo a b \ S) := isOpen_Ioo.sdiff hclosed
  have hnull : volume (Ioo a b \ S) = 0 :=
    measure_mono_null (diff_subset_diff_left Ioo_subset_Icc_self) hdiff
  have hempty : Ioo a b \ S = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
    have : 0 < volume (Ioo a b \ S) :=
      hopen.measure_pos volume ⟨x, hx⟩
    exact absurd hnull (ne_of_gt this)
  
  have hIoo : Ioo a b ⊆ S := by
    intro x hx
    by_contra hcon
    exact absurd (mem_empty_iff_false x |>.mp (hempty ▸ ⟨hx, hcon⟩)) not_false
  have hIcc : Icc a b ⊆ S := by
    have := closure_mono hIoo
    rwa [closure_Ioo (ne_of_lt hab), hclosed.closure_eq] at this
  exact subset_antisymm hsub hIcc

theorem no_gap_between {a b : ℝ} (hab : a < b) (S : Set ℝ)
    (hclosed : IsClosed S) (hsub : S ⊆ Icc a b)
    (hvol : volume S = volume (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) : x ∈ S := by
  rw [closed_full_measure_eq hab S hclosed hsub hvol]; exact hx

theorem finite_union_closed {ι : Type*} (s : Finset ι) (E : ι → Set ℝ)
    (h : ∀ i ∈ s, IsClosed (E i)) : IsClosed (⋃ i ∈ s, E i) :=
  Set.Finite.isClosed_biUnion s.finite_toSet h

theorem distinct_left_endpoints {p q r s : ℝ} (hpq : p < q) (hrs : r < s)
    (hdisj : Ioo p q ∩ Ioo r s = ∅) : p ≠ r := by
  intro hpr
  subst hpr
  have hmin : p < min q s := lt_min hpq hrs
  obtain ⟨x, hx1, hx2⟩ := exists_between hmin
  have hxq : x ∈ Ioo p q := ⟨hx1, lt_of_lt_of_le hx2 (min_le_left _ _)⟩
  have hxs : x ∈ Ioo p s := ⟨hx1, lt_of_lt_of_le hx2 (min_le_right _ _)⟩
  exact absurd (hdisj ▸ Set.mem_inter hxq hxs) (Set.notMem_empty x)

theorem gap_forces_meet {a b q r : ℝ} (S : Set ℝ) (hcov : Icc a b ⊆ S)
    (hqr : q < r) (hsub : Ioo q r ⊆ Icc a b) (huncov : Ioo q r ∩ S = ∅) : False := by
  obtain ⟨x, hx1, hx2⟩ := exists_between hqr
  have hx : x ∈ Ioo q r := ⟨hx1, hx2⟩
  exact absurd (huncov ▸ Set.mem_inter hx (hcov (hsub hx))) (Set.notMem_empty x)

noncomputable def sortedPositions {ι : Type*} (chain : Finset ι) (pos : ι → ℝ) : List ℝ :=
  open Classical in (chain.image pos).sort

theorem sortedPositions_length {ι : Type*} [DecidableEq ι] (chain : Finset ι) (pos : ι → ℝ)
    (hinj : Set.InjOn pos chain) :
    (sortedPositions chain pos).length = chain.card := by
  classical
  rw [sortedPositions, Finset.length_sort, Finset.card_image_of_injOn hinj]

theorem sortedPositions_sorted {ι : Type*} (chain : Finset ι) (pos : ι → ℝ) :
    (sortedPositions chain pos).SortedLT := by
  classical
  exact Finset.sortedLT_sort _

theorem mem_sortedPositions {ι : Type*} [DecidableEq ι] (chain : Finset ι) (pos : ι → ℝ)
    {i : ι} (hi : i ∈ chain) : pos i ∈ sortedPositions chain pos := by
  classical
  rw [sortedPositions, Finset.mem_sort]
  exact Finset.mem_image_of_mem pos hi

theorem exists_of_mem_sortedPositions {ι : Type*} [DecidableEq ι] (chain : Finset ι) (pos : ι → ℝ)
    {p : ℝ} (hp : p ∈ sortedPositions chain pos) : ∃ i, i ∈ chain ∧ pos i = p := by
  classical
  rw [sortedPositions, Finset.mem_sort, Finset.mem_image] at hp
  obtain ⟨i, hi, hip⟩ := hp
  exact ⟨i, hi, hip⟩

open Classical in

noncomputable def orderedChain {ι : Type*} [Inhabited ι] (chain : Finset ι) (pos : ι → ℝ) :
    List ι :=
  (sortedPositions chain pos).map fun p =>
    if h : ∃ i, i ∈ chain ∧ pos i = p then h.choose else default

theorem orderedChain_length {ι : Type*} [Inhabited ι] [DecidableEq ι]
    (chain : Finset ι) (pos : ι → ℝ) (hinj : Set.InjOn pos chain) :
    (orderedChain chain pos).length = chain.card := by
  classical
  rw [orderedChain, List.length_map, sortedPositions_length chain pos hinj]

theorem orderedChain_mem {ι : Type*} [Inhabited ι] [DecidableEq ι]
    (chain : Finset ι) (pos : ι → ℝ) {i : ι} (hi : i ∈ orderedChain chain pos) :
    i ∈ chain := by
  classical
  rw [orderedChain, List.mem_map] at hi
  obtain ⟨p, hp, hip⟩ := hi
  have hex : ∃ j, j ∈ chain ∧ pos j = p := exists_of_mem_sortedPositions chain pos hp
  rw [dif_pos hex] at hip
  exact hip ▸ hex.choose_spec.1

theorem null_inter_of_add_le (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfin : volume (A ∪ B) ≠ ⊤) (hle : volume A + volume B ≤ volume (A ∪ B)) :
    volume (A ∩ B) = 0 := by
  have hid := measure_union_add_inter (μ := volume) A hB
  
  have hchain : volume (A ∪ B) + volume (A ∩ B) ≤ volume (A ∪ B) := by
    rw [hid]; exact hle
  have h0 : volume (A ∪ B) + volume (A ∩ B) ≤ volume (A ∪ B) + 0 := by simpa using hchain
  have heq : volume (A ∪ B) + volume (A ∩ B) = volume (A ∪ B) + 0 :=
    le_antisymm h0 (by simp)
  exact (ENNReal.add_right_inj hfin).mp heq

theorem disjoint_interiors_of_null_inter {p q r s : ℝ}
    (h : volume (Ioo p q ∩ Ioo r s) = 0) : Ioo p q ∩ Ioo r s = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  have hopen : IsOpen (Ioo p q ∩ Ioo r s) := isOpen_Ioo.inter isOpen_Ioo
  have : 0 < volume (Ioo p q ∩ Ioo r s) := hopen.measure_pos volume ⟨x, hx⟩
  exact absurd h (ne_of_gt this)

end Erdos634.Contiguity
end PackMod_03_08

section PackMod_03_09
namespace Erdos634.InvariantCore

open Finset

theorem sum_antisym_of_involution {D : Type*} [Fintype D]
    (neg : D → D) (hinv : Function.Involutive neg)
    (L f : D → ℤ) (hL : ∀ d, L (neg d) = L d) (hf : ∀ d, f (neg d) = - f d) :
    ∑ d, L d * f d = 0 := by
  have hre : ∑ d, L (neg d) * f (neg d) = ∑ d, L d * f d :=
    Equiv.sum_comp hinv.toPerm (fun d => L d * f d)
  have hneg : ∑ d, L (neg d) * f (neg d) = - ∑ d, L d * f d := by
    have hterm : ∀ d : D, L (neg d) * f (neg d) = -(L d * f d) := by
      intro d; rw [hL d, hf d]; ring
    calc ∑ d, L (neg d) * f (neg d) = ∑ d, -(L d * f d) :=
          Finset.sum_congr rfl (fun d _ => hterm d)
      _ = - ∑ d, L d * f d := by simp
  have h2 : ∑ d, L d * f d = - ∑ d, L d * f d := hre.symm.trans hneg
  linarith

theorem cancellation_core {D : Type*} [Fintype D]
    (neg : D → D) (hinv : Function.Involutive neg)
    (Lint Lbd f : D → ℤ)
    (hLint : ∀ d, Lint (neg d) = Lint d) (hf : ∀ d, f (neg d) = - f d) :
    ∑ d, (Lint d + Lbd d) * f d = ∑ d, Lbd d * f d := by
  have hzero : ∑ d, Lint d * f d = 0 :=
    sum_antisym_of_involution neg hinv Lint f hLint hf
  have hsplit : ∑ d, (Lint d + Lbd d) * f d = (∑ d, Lint d * f d) + ∑ d, Lbd d * f d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro d _; ring
  rw [hsplit, hzero, zero_add]

theorem sum_antisym_of_involution_real {D : Type*} [Fintype D]
    (neg : D → D) (hinv : Function.Involutive neg)
    (L f : D → ℝ) (hL : ∀ d, L (neg d) = L d) (hf : ∀ d, f (neg d) = - f d) :
    ∑ d, L d * f d = 0 := by
  have hre : ∑ d, L (neg d) * f (neg d) = ∑ d, L d * f d :=
    Equiv.sum_comp hinv.toPerm (fun d => L d * f d)
  have hneg : ∑ d, L (neg d) * f (neg d) = - ∑ d, L d * f d := by
    have hterm : ∀ d : D, L (neg d) * f (neg d) = -(L d * f d) := by
      intro d; rw [hL d, hf d]; ring
    calc ∑ d, L (neg d) * f (neg d) = ∑ d, -(L d * f d) :=
          Finset.sum_congr rfl (fun d _ => hterm d)
      _ = - ∑ d, L d * f d := by simp
  have h2 : ∑ d, L d * f d = - ∑ d, L d * f d := hre.symm.trans hneg
  linarith

theorem cancellation_core_real {D : Type*} [Fintype D]
    (neg : D → D) (hinv : Function.Involutive neg)
    (Lint Lbd f : D → ℝ)
    (hLint : ∀ d, Lint (neg d) = Lint d) (hf : ∀ d, f (neg d) = - f d) :
    ∑ d, (Lint d + Lbd d) * f d = ∑ d, Lbd d * f d := by
  have hzero : ∑ d, Lint d * f d = 0 :=
    sum_antisym_of_involution_real neg hinv Lint f hLint hf
  have hsplit : ∑ d, (Lint d + Lbd d) * f d = (∑ d, Lint d * f d) + ∑ d, Lbd d * f d := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  rw [hsplit, hzero, zero_add]

def ε (j : ℤ) : ℤ := if Even j then 1 else -1

theorem ε_eq_one_or (j : ℤ) : ε j = 1 ∨ ε j = -1 := by
  unfold ε; split <;> simp

theorem sign_shift_two (j : ℤ) : ε (j + 2) = ε j := by
  unfold ε
  have h : Even (j + 2) ↔ Even j := by
    constructor <;> intro hh <;> [skip; skip] <;>
      · rcases hh with ⟨k, hk⟩
        first
        | exact ⟨k - 1, by omega⟩
        | exact ⟨k + 1, by omega⟩
  simp only [h]

theorem sign_shift_three (j : ℤ) : ε (j + 3) = - ε j := by
  unfold ε
  by_cases hh : Even j
  · have hodd : ¬ Even (j + 3) := by
      rcases hh with ⟨k, hk⟩
      rintro ⟨m, hm⟩; omega
    simp [hh, hodd]
  · have hev : Even (j + 3) := by
      rcases Int.not_even_iff_odd.mp hh with ⟨k, hk⟩
      exact ⟨k + 2, by omega⟩
    simp [hh, hev]

theorem tile_value_core (a b c j₀ : ℤ) :
    ε j₀ * c + ε (j₀ + 2) * a + ε (j₀ + 3) * b = ε j₀ * (c + a - b) := by
  rw [sign_shift_two, sign_shift_three]; ring

theorem tile_value_pm (a b c j₀ : ℤ) :
    ε j₀ * c + ε (j₀ + 2) * a + ε (j₀ + 3) * b = (c + a - b) ∨
    ε j₀ * c + ε (j₀ + 2) * a + ε (j₀ + 3) * b = -(c + a - b) := by
  rw [tile_value_core]
  rcases ε_eq_one_or j₀ with h | h <;> rw [h] <;> [left; right] <;> ring

theorem tile_value_rotation (a b c j₀ n : ℤ) :
    ε (j₀ + n) * (c + a - b) = ε n * (ε j₀ * (c + a - b)) := by
  have hmul : ε (j₀ + n) = ε n * ε j₀ := by
    unfold ε
    by_cases h1 : Even j₀ <;> by_cases h2 : Even n
    · have : Even (j₀ + n) := h1.add h2
      simp [h1, h2, this]
    · have : ¬ Even (j₀ + n) := by
        rcases h1 with ⟨k, hk⟩
        rcases Int.not_even_iff_odd.mp h2 with ⟨m, hm⟩
        rintro ⟨p, hp⟩; omega
      simp [h1, h2, this]
    · have : ¬ Even (j₀ + n) := by
        rcases Int.not_even_iff_odd.mp h1 with ⟨k, hk⟩
        rcases h2 with ⟨m, hm⟩
        rintro ⟨p, hp⟩; omega
      simp [h1, h2, this]
    · have : Even (j₀ + n) := by
        rcases Int.not_even_iff_odd.mp h1 with ⟨k, hk⟩
        rcases Int.not_even_iff_odd.mp h2 with ⟨m, hm⟩
        exact ⟨k + m + 1, by omega⟩
      simp [h1, h2, this]
  rw [hmul]; ring

theorem tile_value_reflection (v : ℤ) : -(-v) = v := neg_neg v

theorem integrality_parity (N : ℕ) (sgn : Fin N → ℤ) (hs : ∀ i, sgn i = 1 ∨ sgn i = -1) :
    (2 : ℤ) ∣ (∑ i, sgn i) - (N : ℤ) := by
  have hsum : ∑ i : Fin N, (sgn i - 1) = (∑ i, sgn i) - (N : ℤ) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [← hsum]
  refine Finset.dvd_sum ?_
  intro i _
  rcases hs i with h | h <;> rw [h] <;> decide

end Erdos634.InvariantCore
end PackMod_03_09

section PackMod_03_10
namespace Erdos634.Interface

inductive Edge | a | b | c
deriving DecidableEq, Repr

structure BaseBeta (e f m : Nat) where
  
  P : Nat
  Q : Nat
  R : Nat
  
  P' : Nat
  Q' : Nat
  R' : Nat
  
  walk_base : P * (e * f) + Q * (f * f - e * e) + R * (f * f) = m * (e * (3 * f * f - e * e))
  
  walk_side : P' * (e * f) + Q' * (f * f - e * e) + R' * (f * f) = m * (f * f * f)
  
  gamma_trap : 1 ≤ R'
  
  corner_flanks : Edge × Edge
  corner_ac : corner_flanks = (Edge.a, Edge.c) ∨ corner_flanks = (Edge.c, Edge.a)
  
  base_b_count : m = 1 → Q = e

theorem side_walk_of_Q'_eq (e f m : Nat) (D : BaseBeta e f m) (q : Nat) (hq : D.Q' = f * q) :
    D.P' * (e * f) + (f * q) * (f * f - e * e) + D.R' * (f * f) = m * (f * f * f) := by
  rw [← hq]
  exact D.walk_side

theorem side_no_b_1_2 (D : BaseBeta 1 2 1) : D.Q' = 0 := by
  have h := D.walk_side
  have hr := D.gamma_trap
  simp at h
  omega

theorem side_no_b_1_3 (D : BaseBeta 1 3 1) : D.Q' = 0 := by
  have h := D.walk_side
  have hr := D.gamma_trap
  simp at h
  omega

theorem side_no_b_1_4 (D : BaseBeta 1 4 1) : D.Q' = 0 := by
  have h := D.walk_side
  have hr := D.gamma_trap
  simp at h
  omega

theorem base_reduced_1_2 (D : BaseBeta 1 2 1) : D.P * 2 + D.R * 4 = 8 := by
  have h := D.walk_base
  have hq := D.base_b_count rfl
  simp [hq] at h
  omega

theorem base_trichotomy_1_2 (D : BaseBeta 1 2 1) :
    (D.P = 4 ∧ D.R = 0) ∨ (D.P = 2 ∧ D.R = 1) ∨ (D.P = 0 ∧ D.R = 2) := by
  have h := base_reduced_1_2 D
  omega

theorem base_trichotomy_1_3 (D : BaseBeta 1 3 1) :
    (D.P = 6 ∧ D.R = 0) ∨ (D.P = 3 ∧ D.R = 1) ∨ (D.P = 0 ∧ D.R = 2) := by
  have h := D.walk_base
  have hq := D.base_b_count rfl
  simp [hq] at h
  omega

theorem base_trichotomy_1_4 (D : BaseBeta 1 4 1) :
    (D.P = 8 ∧ D.R = 0) ∨ (D.P = 4 ∧ D.R = 1) ∨ (D.P = 0 ∧ D.R = 2) := by
  have h := D.walk_base
  have hq := D.base_b_count rfl
  simp [hq] at h
  omega

theorem partner_unique_1_2 (x y z : Nat) (h : x * 2 + y * 3 + z * 4 = 3) :
    x = 0 ∧ y = 1 ∧ z = 0 := by omega

theorem partner_unique_1_3 (x y z : Nat) (h : x * 3 + y * 8 + z * 9 = 8) :
    x = 0 ∧ y = 1 ∧ z = 0 := by omega

theorem partner_unique_1_4 (x y z : Nat) (h : x * 4 + y * 15 + z * 16 = 15) :
    x = 0 ∧ y = 1 ∧ z = 0 := by omega

theorem partner_unique_2_3 (x y z : Nat) (h : x * 6 + y * 5 + z * 9 = 5) :
    x = 0 ∧ y = 1 ∧ z = 0 := by omega

theorem kite_overflow : (2*2 - 3 : Int) = 1 ∧ (2*1 - 2 : Int) = 0 := by decide

theorem no_two_gamma (x y : Nat) : ¬ (x + 2*2 = 3 ∧ y + 2*2 = 2) := by omega

theorem surplus_middle (f t : Int) : t * (-f) = -(t * f) := Int.mul_neg t f

theorem no_small_mismatch (f t dQ : Int) (hf : 0 < f) (h : dQ = -(t * f))
    (hlt : dQ < f) (hgt : -f < dQ) : dQ = 0 := by
  by_cases ht1 : 1 ≤ t
  · have hb : 1 * f ≤ t * f := Int.mul_le_mul_of_nonneg_right ht1 (Int.le_of_lt hf)
    omega
  · by_cases ht2 : t ≤ -1
    · have hb : t * f ≤ (-1) * f := Int.mul_le_mul_of_nonneg_right ht2 (Int.le_of_lt hf)
      omega
    · have ht0 : t = 0 := by omega
      subst ht0
      omega

inductive Corner | alpha | beta | gamma
deriving DecidableEq, Repr

def flanks : Corner → Edge × Edge
  | Corner.alpha => (Edge.b, Edge.c)
  | Corner.beta  => (Edge.a, Edge.c)
  | Corner.gamma => (Edge.a, Edge.b)

theorem beta_has_no_b_flank : (flanks Corner.beta).1 ≠ Edge.b ∧ (flanks Corner.beta).2 ≠ Edge.b := by
  decide

theorem flanks_omit_opposite :
    (flanks Corner.alpha).1 ≠ Edge.a ∧ (flanks Corner.alpha).2 ≠ Edge.a ∧
    (flanks Corner.beta).1 ≠ Edge.b ∧ (flanks Corner.beta).2 ≠ Edge.b ∧
    (flanks Corner.gamma).1 ≠ Edge.c ∧ (flanks Corner.gamma).2 ≠ Edge.c := by decide

theorem pentagon_consumer (a b c s x y z : Nat) (hs : 0 < s) (ha : s < a) (hb : s < b) (hc : s < c)
    (h : x * a + y * b + z * c = s) : False := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy
      rcases Nat.eq_zero_or_pos z with hz | hz
      · subst hz; omega
      · have : c ≤ z * c := Nat.le_mul_of_pos_left _ hz
        omega
    · have : b ≤ y * b := Nat.le_mul_of_pos_left _ hy
      omega
  · have : a ≤ x * a := Nat.le_mul_of_pos_left _ hx
    omega

theorem walk_from_chain (a b c L P Q R : Nat) (h : P * a + Q * b + R * c = L) :
    P * a + Q * b + R * c = L := h

end Erdos634.Interface
end PackMod_03_10

section PackMod_03_11
namespace Erdos634.Rationality

variable {R : Type*} [CommRing R]

theorem prod_eq (a b c P : R) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (P * (c - a - b)) * (P * (c + a + b)) = -(P ^ 2 * (a * b)) := by
  have h : (c - a - b) * (c + a + b) = c ^ 2 - (a + b) ^ 2 := by ring
  calc (P * (c - a - b)) * (P * (c + a + b))
      = P ^ 2 * ((c - a - b) * (c + a + b)) := by ring
    _ = P ^ 2 * (c ^ 2 - (a + b) ^ 2) := by rw [h]
    _ = -(P ^ 2 * (a * b)) := by rw [hc]; ring

theorem sum_eq (a b c P : R) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    P ^ 2 * (b * (a + 2 * b)) + (P * (c - a - b)) * (P * (c + a + b)) = 2 * (P ^ 2 * b ^ 2) := by
  rw [prod_eq a b c P hc]; ring

theorem ratio_ab (a b c P : R) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    a * (P ^ 2 * (b * (a + 2 * b)) + (P * (c - a - b)) * (P * (c + a + b)))
      = b * (-(2 : R) * ((P * (c - a - b)) * (P * (c + a + b)))) := by
  rw [sum_eq a b c P hc, prod_eq a b c P hc]; ring

theorem ratio_c (a b c P : R) :
    c * ((P * (c + a + b)) - (P * (c - a - b))) = (a + b) * ((P * (c - a - b)) + (P * (c + a + b))) := by
  ring

theorem ratios_rational (a b c P : ℝ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hb : b ≠ 0) (hP : P ≠ 0) (hab : a + b ≠ 0) :
    a / b = -(2 : ℝ) * ((P * (c - a - b)) * (P * (c + a + b))) /
              (P ^ 2 * (b * (a + 2 * b)) + (P * (c - a - b)) * (P * (c + a + b)))
    ∧ c / (a + b) = ((P * (c - a - b)) + (P * (c + a + b))) /
              ((P * (c + a + b)) - (P * (c - a - b))) := by
  have hsum : P ^ 2 * (b * (a + 2 * b)) + (P * (c - a - b)) * (P * (c + a + b))
      = 2 * (P ^ 2 * b ^ 2) := sum_eq a b c P hc
  have hden1 : P ^ 2 * (b * (a + 2 * b)) + (P * (c - a - b)) * (P * (c + a + b)) ≠ 0 := by
    rw [hsum]; positivity
  have hden2 : (P * (c + a + b)) - (P * (c - a - b)) ≠ 0 := by
    have h : (P * (c + a + b)) - (P * (c - a - b)) = 2 * P * (a + b) := by ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hP) hab
  constructor
  · rw [div_eq_div_iff hb hden1]
    linear_combination ratio_ab a b c P hc
  · rw [div_eq_div_iff hab hden2]
    linear_combination ratio_c a b c P

theorem tile_rational (a b c P : ℝ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hb : b ≠ 0) (hP : P ≠ 0) (hab : a + b ≠ 0)
    (nN nA nB : ℤ)
    (hN : (nN : ℝ) = P ^ 2 * (b * (a + 2 * b)))
    (hA : (nA : ℝ) = P * (c - a - b))
    (hB : (nB : ℝ) = P * (c + a + b)) :
    ∃ q r : ℚ, a = (q : ℝ) * b ∧ c = (r : ℝ) * b := by
  have hsum : P ^ 2 * (b * (a + 2 * b)) + (P * (c - a - b)) * (P * (c + a + b))
      = 2 * (P ^ 2 * b ^ 2) := sum_eq a b c P hc
  
  have hD1R : ((nN + nA * nB : ℤ) : ℝ) = 2 * (P ^ 2 * b ^ 2) := by
    push_cast [hN, hA, hB]; linarith [hsum]
  have hD1 : (nN + nA * nB : ℤ) ≠ 0 := by
    intro h
    rw [h] at hD1R
    have hpos : (0 : ℝ) < 2 * (P ^ 2 * b ^ 2) := by positivity
    push_cast at hD1R; linarith
  have hD2R : ((nB - nA : ℤ) : ℝ) = 2 * P * (a + b) := by push_cast [hA, hB]; ring
  have hD2 : (nB - nA : ℤ) ≠ 0 := by
    intro h
    rw [h] at hD2R
    push_cast at hD2R
    exact (mul_ne_zero (mul_ne_zero (two_ne_zero (α := ℝ)) hP) hab) hD2R.symm
  have hD1' : ((nN + nA * nB : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD1
  have hD2' : ((nB - nA : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD2
  set q : ℚ := (-2 * nA * nB : ℤ) / (nN + nA * nB : ℤ) with hq
  have hqR : (q : ℝ) = ((-2 * nA * nB : ℤ) : ℝ) / ((nN + nA * nB : ℤ) : ℝ) := by
    rw [hq]; push_cast; ring
  
  have ha : a = (q : ℝ) * b := by
    have hkey : a * ((nN : ℝ) + nA * nB) = b * (-2 * ((nA : ℝ) * nB)) := by
      rw [hN, hA, hB]; linear_combination ratio_ab a b c P hc
    rw [hqR]
    field_simp
    push_cast at hkey ⊢
    linarith [hkey]
  
  refine ⟨q, ((nA + nB : ℤ) : ℚ) / ((nB - nA : ℤ) : ℚ) * (q + 1), ha, ?_⟩
  have hkeyc : c * ((nB : ℝ) - nA) = (a + b) * ((nA : ℝ) + nB) := by
    rw [hA, hB]; linear_combination ratio_c a b c P
  have habq : a + b = ((q : ℝ) + 1) * b := by rw [ha]; ring
  rw [habq] at hkeyc
  have hd : ((nB : ℝ) - nA) ≠ 0 := by
    have h := hD2'; push_cast at h; exact h
  have hr : (((((nA + nB : ℤ) : ℚ) / ((nB - nA : ℤ) : ℚ)) * (q + 1) : ℚ) : ℝ)
      = (((nA : ℝ) + nB) * ((q : ℝ) + 1)) / ((nB : ℝ) - nA) := by
    push_cast; field_simp
  rw [hr, div_mul_eq_mul_div, eq_div_iff hd]
  linear_combination hkeyc

end Erdos634.Rationality
end PackMod_03_11

section PackMod_03_12
namespace Erdos634.BaseBetaE1

open Real

theorem tile_alpha_irrational (e f : ℕ) (he : 1 ≤ e) (hef : e < f) (α : ℝ)
    (hsin : Real.sin (α / 2) = (e : ℝ) / (2 * (f : ℝ))) :
    ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi := by
  rintro ⟨r, hr⟩
  
  have hhalf : ∃ s : ℚ, α / 2 = (s : ℝ) * Real.pi := ⟨r / 2, by rw [hr]; push_cast; ring⟩
  have hrat : ∃ q : ℚ, Real.sin (α / 2) = (q : ℝ) :=
    ⟨(e : ℚ) / (2 * (f : ℚ)), by rw [hsin]; push_cast; ring⟩
  have hmem := niven_sin hhalf hrat
  rw [hsin] at hmem
  
  have hf0 : (0 : ℝ) < (f : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le he (le_of_lt hef)
  have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hpos : 0 < (e : ℝ) / (2 * (f : ℝ)) := by positivity
  have hlt : (e : ℝ) / (2 * (f : ℝ)) < 1 / 2 := by
    have hef' : (e : ℝ) < (f : ℝ) := by exact_mod_cast hef
    have h2f : (0 : ℝ) < 2 * (f : ℝ) := by positivity
    have key : (e : ℝ) / (2 * (f : ℝ)) * (2 * (f : ℝ)) = (e : ℝ) :=
      div_mul_cancel₀ _ (ne_of_gt h2f)
    nlinarith [key, hef', h2f]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h
  · rw [h] at hpos; linarith
  · rw [h] at hpos; linarith
  · rw [h] at hpos; linarith
  · rw [h] at hlt; linarith
  · rw [h] at hlt; linarith

theorem vertex_pi (x y z : ℕ) (h1 : y + z = 2) (h2 : 2 * x + z = 3 * y) :
    (x = 3 ∧ y = 2 ∧ z = 0) ∨ (x = 1 ∧ y = 1 ∧ z = 1) := by omega

theorem vertex_beta_corner (x y z : ℕ) (h1 : y + z = 1) (h2 : 2 * x + z + 3 = 3 * y) :
    x = 0 ∧ y = 1 ∧ z = 0 := by omega

theorem vertex_apex (x y z : ℕ) (h1 : y + z = 0) (h2 : 2 * x + z = 3 * y + 6) :
    x = 3 ∧ y = 0 ∧ z = 0 := by omega

theorem base_composition_e1 (f P Q R B : ℕ) (hf : 2 ≤ f) (hR : 2 ≤ R)
    (hB : B + 1 = f ^ 2)
    (h : P * f + Q * B + R * f ^ 2 + 1 = 3 * f ^ 2) :
    P = 0 ∧ Q = 1 ∧ R = 2 := by
  have hf2 : 4 ≤ f ^ 2 := by nlinarith [hf]
  
  have hR2 : R = 2 := by
    by_contra hne
    have hR3 : 3 ≤ R := by omega
    have : 3 * f ^ 2 ≤ R * f ^ 2 := Nat.mul_le_mul_right _ hR3
    omega
  subst hR2
  
  have hkey : P * f + Q * B = B := by omega
  
  have hQ2 : Q ≤ 1 := by
    by_contra hne
    have hQ : 2 ≤ Q := by omega
    have : 2 * B ≤ Q * B := Nat.mul_le_mul_right _ hQ
    omega
  
  have hQ1 : Q = 1 := by
    rcases Nat.eq_zero_or_pos Q with h0 | h1
    · exfalso
      subst h0
      simp only [Nat.zero_mul, Nat.add_zero] at hkey
      
      have hff : P * f + 1 = f * f := by rw [pow_two] at hB; omega
      have hd1 : f ∣ P * f := dvd_mul_left f P
      have hd2 : f ∣ P * f + 1 := by rw [hff]; exact dvd_mul_right f f
      have hone : f ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
      have := Nat.le_of_dvd one_pos hone
      omega
    · omega
  subst hQ1
  have hPf : P * f = 0 := by omega
  rcases Nat.mul_eq_zero.mp hPf with h | h
  · exact ⟨h, rfl, rfl⟩
  · omega

theorem direction_free (α : ℝ) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (n k : ℤ) (hn : n ≠ 0) :
    (n : ℝ) * (α / 2 + Real.pi / 2) ≠ (k : ℝ) * Real.pi := by
  intro h
  apply hirr
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  
  have key : (n : ℝ) * α = (2 * (k : ℝ) - (n : ℝ)) * Real.pi := by linarith
  refine ⟨((2 * k - n : ℤ) : ℚ) / ((n : ℤ) : ℚ), ?_⟩
  push_cast
  field_simp
  linarith [key]

theorem colouring_well_defined (e f : ℕ) (he : 1 ≤ e) (hef : e < f) (α : ℝ)
    (hsin : Real.sin (α / 2) = (e : ℝ) / (2 * (f : ℝ))) (n k : ℤ) (hn : n ≠ 0) :
    (n : ℝ) * (α / 2 + Real.pi / 2) ≠ (k : ℝ) * Real.pi :=
  direction_free α (tile_alpha_irrational e f he hef α hsin) n k hn

end Erdos634.BaseBetaE1
end PackMod_03_12

section PackMod_03_13
open Set Real

namespace Erdos634.Wedge

def polarBox (θ : ℝ) : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) θ

noncomputable def sector (θ : ℝ) : Set (ℝ × ℝ) := polarCoord.symm '' polarBox θ

theorem symm_apply (r φ : ℝ) : polarCoord.symm (r, φ) = (r * Real.cos φ, r * Real.sin φ) := rfl

theorem sector_subset_halfplanes {θ : ℝ} (hπ : θ < Real.pi) :
    sector θ ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
             ∩ {p : ℝ × ℝ | 0 < p.2}
             ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2} := by
  rintro _ ⟨⟨r, φ⟩, ⟨hr, hφ⟩, rfl⟩
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hφ0, hφθ⟩ := hφ
  have hφπ : φ < Real.pi := lt_trans hφθ hπ
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [symm_apply]
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · 
    have : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      have := Real.sin_sq_add_cos_sq φ
      nlinarith [this]
    rw [this]
    nlinarith
  · 
    exact mul_pos hr0 hsinφ
  · 
    have hexp : Real.sin θ * (r * Real.cos φ) - Real.cos θ * (r * Real.sin φ)
        = r * Real.sin (θ - φ) := by
      rw [Real.sin_sub]; ring
    rw [hexp]
    have : 0 < Real.sin (θ - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact mul_pos hr0 this

theorem pos_of_sin_pos {x : ℝ} (hlo : -Real.pi < x) (hs : 0 < Real.sin x) : 0 < x := by
  by_contra h
  simp only [not_lt] at h
  have : Real.sin x ≤ 0 := by
    rcases eq_or_lt_of_le h with rfl | hneg
    · simp
    · have h1 : 0 < -x := by linarith
      have h2 : -x < Real.pi := by linarith
      have := Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [Real.sin_neg] at this; linarith
  linarith

theorem halfplanes_subset_sector {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
      ∩ {p : ℝ × ℝ | 0 < p.2}
      ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2} ⊆ sector θ := by
  rintro p ⟨⟨hball, hy⟩, hwedge⟩
  simp only [Set.mem_setOf_eq] at hball hy hwedge
  
  have hsrc : p ∈ polarCoord.source := Or.inr (by simpa using ne_of_gt hy)
  set q := polarCoord p with hq
  have hinv : polarCoord.symm q = p := polarCoord.left_inv hsrc
  have hqt : q ∈ polarCoord.target := polarCoord.map_source hsrc
  obtain ⟨hr, hφ⟩ := hqt
  simp only [Set.mem_Ioi] at hr
  simp only [Set.mem_Ioo] at hφ
  
  have hp1 : p.1 = q.1 * Real.cos q.2 := by rw [← hinv]; rfl
  have hp2 : p.2 = q.1 * Real.sin q.2 := by rw [← hinv]; rfl
  
  have hsinφ : 0 < Real.sin q.2 := by
    by_contra h
    simp only [not_lt] at h
    rw [hp2] at hy
    nlinarith
  have hφpos : 0 < q.2 := pos_of_sin_pos hφ.1 hsinφ
  
  have hkey : Real.sin θ * p.1 - Real.cos θ * p.2 = q.1 * Real.sin (θ - q.2) := by
    rw [hp1, hp2, Real.sin_sub]; ring
  have hsinsub : 0 < Real.sin (θ - q.2) := by
    by_contra h
    simp only [not_lt] at h
    rw [hkey] at hwedge
    nlinarith
  have hφθ : q.2 < θ := by
    have := pos_of_sin_pos (by linarith [hφ.2]) hsinsub
    linarith
  
  have hrad : q.1 < 1 := by
    have hsq : q.1 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [hp1, hp2]; nlinarith [Real.sin_sq_add_cos_sq q.2]
    nlinarith
  exact ⟨q, ⟨⟨hr, hrad⟩, ⟨hφpos, hφθ⟩⟩, hinv⟩

theorem sector_eq_halfplanes {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    sector θ = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
             ∩ {p : ℝ × ℝ | 0 < p.2}
             ∩ {p : ℝ × ℝ | 0 < Real.sin θ * p.1 - Real.cos θ * p.2} :=
  Set.Subset.antisymm (sector_subset_halfplanes hπ) (halfplanes_subset_sector h0 hπ)

end Erdos634.Wedge
end PackMod_03_13

section PackMod_03_14
namespace Erdos634.CLayerRigid

theorem offset_pos (e f : ℤ) (he : 1 ≤ e) (hef : e < f) :
    0 < e ^ 2 * (3 * f ^ 2 - e ^ 2) := by
  have hf : 0 < f := lt_trans (by omega) hef
  have h2 : (0:ℤ) < e ^ 2 := by positivity
  have h3 : (0:ℤ) < 3 * f ^ 2 - e ^ 2 := by nlinarith
  exact mul_pos h2 h3

theorem offset_lt_two (e f : ℤ) (he : 1 ≤ e) (hef : e < f) :
    e ^ 2 * (3 * f ^ 2 - e ^ 2) < 2 * f ^ 4 := by
  have hf : 0 < f := lt_trans (by omega) hef
  have hv : e ^ 2 < f ^ 2 := by nlinarith
  nlinarith [mul_pos (show (0:ℤ) < 2 * f ^ 2 - e ^ 2 by nlinarith)
                     (show (0:ℤ) < f ^ 2 - e ^ 2 by nlinarith)]

theorem offset_ne_one (e f : ℤ) (he : 1 ≤ e) (hef : e < f) (hcop : IsCoprime e f) :
    e ^ 2 * (3 * f ^ 2 - e ^ 2) ≠ f ^ 4 := by
  intro hEq
  have hf : 0 < f := lt_trans (by omega) hef
  have hdvd : e ^ 2 ∣ f ^ 4 := ⟨3 * f ^ 2 - e ^ 2, hEq.symm⟩
  have hcop2 : IsCoprime (e ^ 2) (f ^ 4) := (hcop.pow (m := 2) (n := 4))
  have hunit : IsUnit (e ^ 2) := hcop2.isUnit_of_dvd' (dvd_refl _) hdvd
  have he1 : e = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> nlinarith
  subst he1
  have hf2 : 2 ≤ f := by omega
  have hX : (4:ℤ) ≤ f ^ 2 := by nlinarith
  nlinarith [hX, sq_nonneg (f ^ 2 - 3)]

theorem left_gap_not_tiles (e f n : ℤ) (he : 1 ≤ e) (hef : e < f) (hcop : IsCoprime e f)
    (hn : 0 ≤ n) : n * f ^ 4 ≠ f ^ 4 - e ^ 2 * (3 * f ^ 2 - e ^ 2) := by
  intro hEq
  have hf : 0 < f := lt_trans (by omega) hef
  have hf4 : (0:ℤ) < f ^ 4 := by positivity
  have hpos := offset_pos e f he hef
  have hne := offset_ne_one e f he hef hcop
  rcases eq_or_lt_of_le hn with h | h
  · rw [← h] at hEq; exact hne (by linarith)
  · have h1 : 1 ≤ n := h
    nlinarith

theorem mixed_gap_not_tiles (e f n : ℤ) (he : 1 ≤ e) (hef : e < f) (hcop : IsCoprime e f)
    (hn : 0 ≤ n) : n * f ^ 4 ≠ 2 * f ^ 4 - e ^ 2 * (3 * f ^ 2 - e ^ 2) := by
  intro hEq
  have hf : 0 < f := lt_trans (by omega) hef
  have hf4 : (0:ℤ) < f ^ 4 := by positivity
  have hpos := offset_pos e f he hef
  have hlt := offset_lt_two e f he hef
  have hne := offset_ne_one e f he hef hcop
  rcases eq_or_lt_of_le hn with h | h
  · rw [← h] at hEq; linarith
  · rcases eq_or_lt_of_le (show (1:ℤ) ≤ n from h) with h1 | h1
    · rw [← h1] at hEq; exact hne (by linarith)
    · have h2 : (2:ℤ) ≤ n := h1
      nlinarith

theorem reverse_gap_not_tiles (e f n : ℤ) (he : 1 ≤ e) (hef : e < f) (hcop : IsCoprime e f)
    (hn : 0 ≤ n) : n * f ^ 4 ≠ e ^ 2 * (3 * f ^ 2 - e ^ 2) := by
  intro hEq
  have hf : 0 < f := lt_trans (by omega) hef
  have hf4 : (0:ℤ) < f ^ 4 := by positivity
  have hpos := offset_pos e f he hef
  have hlt := offset_lt_two e f he hef
  have hne := offset_ne_one e f he hef hcop
  rcases eq_or_lt_of_le hn with h | h
  · rw [← h] at hEq; linarith
  · rcases eq_or_lt_of_le (show (1:ℤ) ≤ n from h) with h1 | h1
    · rw [← h1] at hEq; exact hne (by linarith)
    · have h2 : (2:ℤ) ≤ n := h1
      nlinarith

theorem c_layer_rigid (e f : ℤ) (he : 1 ≤ e) (hef : e < f) (hcop : IsCoprime e f) :
    (∀ n : ℤ, 0 ≤ n → n * f ^ 4 ≠ f ^ 4 - e ^ 2 * (3 * f ^ 2 - e ^ 2))
      ∧ (∀ n : ℤ, 0 ≤ n → n * f ^ 4 ≠ 2 * f ^ 4 - e ^ 2 * (3 * f ^ 2 - e ^ 2))
      ∧ (∀ n : ℤ, 0 ≤ n → n * f ^ 4 ≠ e ^ 2 * (3 * f ^ 2 - e ^ 2)) :=
  ⟨fun n hn => left_gap_not_tiles e f n he hef hcop hn,
   fun n hn => mixed_gap_not_tiles e f n he hef hcop hn,
   fun n hn => reverse_gap_not_tiles e f n he hef hcop hn⟩

end Erdos634.CLayerRigid
end PackMod_03_14

section PackMod_03_15
namespace Erdos634.IsoAlpha

theorem isoalpha_X_forces (e f M X : ℕ) (hcop : Nat.Coprime e f)
    (hX : X * (2 * f + e) = M * ((f + e) * f ^ 2)) : (2 * f + e) ∣ M := by
  have hgef : Nat.gcd e f = 1 := hcop
  have hcop1 : Nat.Coprime (2 * f + e) f := by
    by_contra h
    obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpe : p ∣ e := (Nat.dvd_add_right (hp2.mul_left 2)).mp hp1
    have hg : p ∣ Nat.gcd e f := Nat.dvd_gcd hpe hp2
    rw [hgef, Nat.dvd_one] at hg
    exact hp.one_lt.ne' hg
  have hcop2 : Nat.Coprime (2 * f + e) (f + e) := by
    by_contra h
    obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hsplit : 2 * f + e = (f + e) + f := by ring
    rw [hsplit] at hp1
    have hpf : p ∣ f := (Nat.dvd_add_right hp2).mp hp1
    have hpe : p ∣ e := (Nat.dvd_add_right hpf).mp hp2
    have hg : p ∣ Nat.gcd e f := Nat.dvd_gcd hpe hpf
    rw [hgef, Nat.dvd_one] at hg
    exact hp.one_lt.ne' hg
  have hdvd : (2 * f + e) ∣ M * ((f + e) * f ^ 2) := ⟨X, by rw [← hX]; ring⟩
  exact (hcop2.mul_right (hcop1.pow_right 2)).dvd_of_dvd_mul_right hdvd

theorem isoalpha_not_prime (N e d m : ℕ) (hN : N.Prime) (he : 1 ≤ e) (hd : 1 ≤ d)
    (hcop : Nat.Coprime e (e + d))
    (heq : N * d = m ^ 2 * ((2 * e + d) * (e ^ 2 + 4 * e * d + 2 * d ^ 2))) : False := by
  set Q := e ^ 2 + 4 * e * d + 2 * d ^ 2 with hQdef
  have hged : Nat.gcd e (e + d) = 1 := hcop
  
  have hdQ : Nat.gcd d Q = 1 := by
    by_contra h
    obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hQr : Q = d * (4 * e + 2 * d) + e ^ 2 := by rw [hQdef]; ring
    rw [hQr] at hp2
    have hpe2 : p ∣ e ^ 2 := (Nat.dvd_add_right (hp1.mul_right _)).mp hp2
    have hpe : p ∣ e := hp.dvd_of_dvd_pow hpe2
    have hped : p ∣ e + d := Nat.dvd_add hpe hp1
    have hg : p ∣ Nat.gcd e (e + d) := Nat.dvd_gcd hpe hped
    rw [hged, Nat.dvd_one] at hg
    exact hp.one_lt.ne' hg
  
  have hQ7 : 7 ≤ Q := by rw [hQdef]; nlinarith [he, hd]
  have hqp : (Nat.minFac Q).Prime := Nat.minFac_prime (by omega)
  have hqQ : Nat.minFac Q ∣ Q := Nat.minFac_dvd Q
  have hqNd : Nat.minFac Q ∣ N * d := by
    rw [heq]
    exact Dvd.dvd.mul_left (hqQ.mul_left (2 * e + d)) (m ^ 2)
  have hqnd : ¬ Nat.minFac Q ∣ d := by
    intro h
    have hg : Nat.minFac Q ∣ Nat.gcd d Q := Nat.dvd_gcd h hqQ
    rw [hdQ, Nat.dvd_one] at hg
    exact hqp.one_lt.ne' hg
  have hqN : Nat.minFac Q ∣ N := by
    rcases (Nat.Prime.dvd_mul hqp).mp hqNd with h | h
    · exact h
    · exact absurd h hqnd
  have hNQ : N ∣ Q := (Nat.prime_dvd_prime_iff_eq hqp hN).mp hqN ▸ hqQ
  obtain ⟨Q1, hQ1eq⟩ := hNQ
  
  have hcancel : N * d = N * (m ^ 2 * ((2 * e + d) * Q1)) := by
    rw [heq, hQ1eq]; ring
  have hdval : d = m ^ 2 * ((2 * e + d) * Q1) := Nat.eq_of_mul_eq_mul_left hN.pos hcancel
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hdval; omega
    · exact h
  have hQ1p : 1 ≤ Q1 := by
    rcases Nat.eq_zero_or_pos Q1 with rfl | h
    · simp at hdval; omega
    · exact h
  have hge : 2 * e + d ≤ d := by
    calc 2 * e + d = (2 * e + d) * 1 := by ring
    _ ≤ (2 * e + d) * (m ^ 2 * Q1) := by
        exact Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
    _ = m ^ 2 * ((2 * e + d) * Q1) := by ring
    _ = d := hdval.symm
  omega

end Erdos634.IsoAlpha
end PackMod_03_15

section PackMod_03_16
open MeasureTheory Set

namespace Erdos634.SectorArea

def polarBox (θ : ℝ) : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) θ

noncomputable def sector (θ : ℝ) : Set (ℝ × ℝ) := polarCoord.symm '' polarBox θ

theorem polarBox_subset_target {θ : ℝ} (hθ' : θ < Real.pi) :
    polarBox θ ⊆ polarCoord.target := by
  rintro ⟨r, φ⟩ ⟨⟨hr0, hr1⟩, hφ0, hφθ⟩
  exact ⟨hr0, by linarith [Real.pi_pos], by linarith⟩

theorem lintegral_id_Ioo : ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1/2) := by
  have hmeas : MeasurableSet (Ioo (0:ℝ) 1) := measurableSet_Ioo
  have hint : IntegrableOn (fun r : ℝ => r) (Ioo (0:ℝ) 1) :=
    (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun r : ℝ => r := by
    filter_upwards [ae_restrict_mem hmeas] with r hr using le_of_lt hr.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_id]
  norm_num

theorem lintegral_jacobian {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ p in polarBox θ, ENNReal.ofReal p.1 = ENNReal.ofReal (θ / 2) := by
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (polarBox θ)
      = ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) θ))) := by
    rw [Measure.prod_restrict, polarBox, ← Measure.volume_eq_prod]
  rw [hprod, MeasureTheory.lintegral_prod _ (by fun_prop)]
  have hinner : ∀ r : ℝ, ∫⁻ _ in Ioo (0:ℝ) θ, ENNReal.ofReal r
      = ENNReal.ofReal r * ENNReal.ofReal θ := by
    intro r
    rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo]
    congr 1
    rw [ENNReal.ofReal_eq_ofReal_iff (by linarith) hθ]
    ring
  simp_rw [hinner]
  rw [MeasureTheory.lintegral_mul_const _ (by fun_prop), lintegral_id_Ioo,
      ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem volume_sector {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < Real.pi) :
    volume (sector θ) = ENNReal.ofReal (θ / 2) := by
  have hsub := polarBox_subset_target hθ'
  have hboxOpen : IsOpen (polarBox θ) := isOpen_Ioo.prod isOpen_Ioo
  have hbox : MeasurableSet (polarBox θ) := hboxOpen.measurableSet
  have hsec : MeasurableSet (sector θ) :=
    (OpenPartialHomeomorph.isOpen_image_symm_of_subset_target polarCoord hboxOpen hsub).measurableSet
  have key := lintegral_comp_polarCoord_symm ((sector θ).indicator (fun _ => (1 : ENNReal)))
  rw [lintegral_indicator hsec, setLIntegral_one] at key
  have hpt : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (sector θ).indicator (fun _ => (1 : ENNReal)) (polarCoord.symm p)
        = (polarBox θ).indicator (fun q => ENNReal.ofReal q.1) p := by
    intro p hp
    by_cases hpb : p ∈ polarBox θ
    · have hmem : polarCoord.symm p ∈ sector θ := mem_image_of_mem _ hpb
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hpb, smul_eq_mul, mul_one]
    · have hnot : polarCoord.symm p ∉ sector θ := by
        rintro ⟨q, hq, hqp⟩
        exact hpb (polarCoord.symm.injOn (hsub hq) hp hqp ▸ hq)
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hpb, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt,
    setLIntegral_indicator hbox, Set.inter_eq_self_of_subset_left hsub,
    lintegral_jacobian hθ] at key
  exact key.symm

end Erdos634.SectorArea
end PackMod_03_16

section PackMod_03_17
open scoped Classical

namespace Erdos634.Draft.R8CompositeArg

private lemma prime_not_split (N x r s : ℕ) (hN : N.Prime)
    (hx : 0 < x) (hr : 0 < r) (hs : 0 < s)
    (hcop : Nat.Coprime r s)
    (heq : N * s ^ 2 = (x * s + r) * (2 * x * s + r)) : False := by
  
  have hs_dvd_r2 : s ∣ r ^ 2 := by
    have hZ : (s : ℤ) ∣ (r : ℤ) ^ 2 := by
      have heqZ : (N : ℤ) * s ^ 2 = (x * s + r) * (2 * x * s + r) := by exact_mod_cast heq
      have hdvd : (s : ℤ) ∣ (↑x * ↑s + ↑r) * (2 * ↑x * ↑s + ↑r) := by
        rw [← heqZ]; exact ⟨N * s, by push_cast; ring⟩
      have heq2 : (↑x * ↑s + ↑r) * (2 * ↑x * ↑s + ↑r) =
          (r : ℤ) ^ 2 + s * (2 * x ^ 2 * s + 3 * x * r) := by push_cast; ring
      rw [heq2] at hdvd
      have h2 : (s : ℤ) ∣ (s : ℤ) * (2 * x ^ 2 * s + 3 * x * r) := dvd_mul_right _ _
      have h3 := dvd_sub hdvd h2
      rwa [show (r : ℤ) ^ 2 + (s : ℤ) * (2 * ↑x ^ 2 * ↑s + 3 * ↑x * ↑r) -
          (s : ℤ) * (2 * ↑x ^ 2 * ↑s + 3 * ↑x * ↑r) = (r : ℤ) ^ 2 from by ring] at h3
    exact_mod_cast hZ
  
  have hs1 : s = 1 := by
    have hcop2 : Nat.Coprime s (r ^ 2) := hcop.symm.pow_right 2
    have hs_dvd1 : s ∣ 1 := by
      have h := Nat.dvd_gcd (dvd_refl s) hs_dvd_r2
      rwa [hcop2] at h
    exact Nat.le_antisymm (Nat.le_of_dvd one_pos hs_dvd1) hs
  
  subst hs1
  simp at heq
  have hA : 2 ≤ x + r := by omega
  have hAdvd : x + r ∣ N := ⟨2 * x + r, heq⟩
  rcases hN.eq_one_or_self_of_dvd (x + r) hAdvd with h1 | hNeq
  · omega
  · have hB : 3 ≤ 2 * x + r := by omega
    have : N * (2 * x + r) = N * 1 :=
      calc N * (2 * x + r) = (x + r) * (2 * x + r) := by rw [← hNeq]
        _ = N * 1 := by linarith [heq]
    have := Nat.eq_of_mul_eq_mul_left hN.pos this
    omega

theorem no_prime_F4_form (N : ℕ) (hN : N.Prime) (x : ℕ) (hx : 0 < x) (y : ℚ) (hy : 0 < y) :
    (N : ℚ) ≠ (↑x + y) * (2 * ↑x + y) := by
  intro heq
  have hnum_pos : 0 < y.num := Rat.num_pos.mpr hy
  have hden_pos : 0 < y.den := y.pos
  
  have hZ : (N : ℤ) * y.den ^ 2 = (↑x * ↑y.den + y.num) * (2 * ↑x * ↑y.den + y.num) := by
    have hd_ne : (y.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hyd : y * (y.den : ℚ) = y.num := by exact_mod_cast Rat.mul_den_eq_num y
    have hQ : (N : ℚ) * y.den ^ 2 = (↑x * ↑y.den + y.num) * (2 * ↑x * ↑y.den + y.num) := by
      calc (N : ℚ) * y.den ^ 2
          = ((↑x + y) * (2 * ↑x + y)) * y.den ^ 2 := by rw [← heq]
        _ = (↑x * ↑y.den + y * ↑y.den) * (2 * ↑x * ↑y.den + y * ↑y.den) := by ring
        _ = (↑x * ↑y.den + ↑y.num) * (2 * ↑x * ↑y.den + ↑y.num) := by rw [hyd]
    exact_mod_cast hQ
  
  have hnn : (y.num.natAbs : ℤ) = y.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have hNeq_nat : N * y.den ^ 2 = (x * y.den + y.num.natAbs) * (2 * x * y.den + y.num.natAbs) := by
    have hZ' : (N : ℤ) * y.den ^ 2 =
        (↑x * ↑y.den + ↑y.num.natAbs) * (2 * ↑x * ↑y.den + ↑y.num.natAbs) := by
      rw [hnn]; exact hZ
    exact_mod_cast hZ'
  
  exact prime_not_split N x y.num.natAbs y.den hN hx
    (by simp [Nat.pos_iff_ne_zero, ne_of_gt hnum_pos])
    hden_pos y.reduced hNeq_nat

end Erdos634.Draft.R8CompositeArg
end PackMod_03_17

section PackMod_03_18
namespace Erdos634.SupportFace

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_convexHull_max (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Finset E)
    (hle : ∀ v ∈ s, f v ≤ c) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hfx : f x = c) :
    x ∈ convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) := by
  classical
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hw1, hcm⟩ := hx
  have hcomb : ∑ v ∈ s, w v • v = x := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1]; rfl
  
  have hdef : ∑ v ∈ s, w v * (c - f v) = 0 := by
    have hfsum : ∑ v ∈ s, w v * f v = c := by
      have : f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * f v := by
        rw [map_sum]; simp [map_smul, smul_eq_mul]
      rw [hcomb] at this; rw [← this, hfx]
    calc ∑ v ∈ s, w v * (c - f v)
        = (∑ v ∈ s, w v) * c - ∑ v ∈ s, w v * f v := by
          rw [Finset.sum_mul]; rw [← Finset.sum_sub_distrib]; ring_nf
          exact Finset.sum_congr rfl (fun v _ => by ring)
      _ = 0 := by rw [hw1, hfsum]; ring
  
  have hterm : ∀ v ∈ s, w v * (c - f v) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hdef
    intro v hv
    exact mul_nonneg (hw0 v hv) (by linarith [hle v hv])
  
  have hsupp : ∀ v ∈ s, w v ≠ 0 → f v = c := by
    intro v hv hne
    rcases mul_eq_zero.mp (hterm v hv) with h | h
    · exact absurd h hne
    · linarith
  
  have hzero : ∀ v ∈ s, v ∉ s.filter (fun v => f v = c) → w v = 0 := by
    intro v hv hnot
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hv, hsupp v hv hne⟩)
  have hsub : s.filter (fun v => f v = c) ⊆ s := Finset.filter_subset _ _
  have hsum1 : ∑ v ∈ s.filter (fun v => f v = c), w v = 1 := by
    rw [Finset.sum_subset hsub hzero]; exact hw1
  rw [Finset.convexHull_eq]
  refine ⟨w, ?_, hsum1, ?_⟩
  · intro v hv; exact hw0 v (Finset.mem_filter.mp hv).1
  · rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    have : ∑ v ∈ s.filter (fun v => f v = c), w v • id v = ∑ v ∈ s, w v • v := by
      refine Finset.sum_subset hsub ?_
      intro v hv hnot; simp [hzero v hv hnot]
    rw [this]; exact hcomb

theorem contact_eq_face (f : E →ₗ[ℝ] ℝ) (c : ℝ) (s : Finset E)
    (hle : ∀ v ∈ s, f v ≤ c) :
    {x ∈ convexHull ℝ (s : Set E) | f x = c}
      = convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    exact mem_convexHull_max f c s hle hx hfx
  · intro hx
    have hsub : ((s.filter (fun v => f v = c) : Finset E) : Set E) ⊆ (s : Set E) := by
      intro v hv; exact (Finset.mem_filter.mp hv).1
    refine ⟨convexHull_mono hsub hx, ?_⟩
    
    have : convexHull ℝ ((s.filter (fun v => f v = c) : Finset E) : Set E) ⊆ {y | f y = c} := by
      refine convexHull_min ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro a ha b hb ta tb hta htb htab
        simp only [Set.mem_setOf_eq] at *
        rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul]
        linear_combination c * htab
    exact this hx

end Erdos634.SupportFace
end PackMod_03_18

section PackMod_03_19
open scoped Classical

namespace Erdos634.Row14

def NotRat (s : ℝ) : Prop := ¬ ∃ q : ℚ, s = (q : ℝ)

theorem rat_coeff_unique {s : ℝ} (hs : NotRat s) (r c0 : ℚ)
    (heq : (r : ℝ) * s + (c0 : ℝ) = 0) : r = 0 ∧ c0 = 0 := by
  by_cases hr : r = 0
  · refine ⟨hr, ?_⟩
    subst hr
    have h0 : (c0 : ℝ) = 0 := by simpa using heq
    exact_mod_cast h0
  · exfalso
    apply hs
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    have hsr : s * (r : ℝ) = -(c0 : ℝ) := by nlinarith [heq]
    refine ⟨-c0 / r, ?_⟩
    have hseq : s = -(c0 : ℝ) / (r : ℝ) := by
      rw [eq_div_iff hr']; linarith [hsr]
    rw [hseq]; push_cast; ring

theorem nonneg_sum_forces_zero {b : ℝ} (hb : 0 < b) (nb nc : ℕ)
    (heq : (nb : ℝ) * b + (nc : ℝ) = 0) : nb = 0 ∧ nc = 0 := by
  have hnb0 : (0:ℝ) ≤ (nb : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) hb.le
  have hnc0 : (0:ℝ) ≤ (nc : ℝ) := Nat.cast_nonneg _
  have h1 : (nb : ℝ) * b = 0 := by linarith
  have h2 : (nc : ℝ) = 0 := by linarith
  have hnb : (nb : ℝ) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hb.ne'
  exact ⟨by exact_mod_cast hnb, by exact_mod_cast h2⟩

def rCoeff (na M : ℤ) (T : ℚ) : ℚ := (na : ℚ) - (M : ℚ) * (1 - T) / T

def c0Coeff (nb nc : ℕ) (T : ℚ) : ℚ := (nb : ℚ) * (1 - T) + (nc : ℚ)

theorem row14_word_to_std_form (s t : ℝ) (T : ℚ) (ht : t = (T : ℝ)) (ht0 : T ≠ 0)
    (na M : ℤ) (nb nc : ℕ)
    (hword : (na : ℝ) * s + (nb : ℝ) * (1 - t) + (nc : ℝ) = (M : ℝ) * (1 - t) / t * s) :
    (rCoeff na M T : ℝ) * s + (c0Coeff nb nc T : ℝ) = 0 := by
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast ht0
  have key : ((na : ℝ) - (M : ℝ) * (1 - t) / t) * s + ((nb : ℝ) * (1 - t) + (nc : ℝ)) = 0 := by
    linear_combination hword
  have hcast : (rCoeff na M T : ℝ) = (na : ℝ) - (M : ℝ) * (1 - t) / t := by
    unfold rCoeff; rw [ht]; push_cast; ring
  have hcast0 : (c0Coeff nb nc T : ℝ) = (nb : ℝ) * (1 - t) + (nc : ℝ) := by
    unfold c0Coeff; rw [ht]; push_cast; ring
  rw [hcast, hcast0]; exact key

theorem row14_rational (s t : ℝ) (T : ℚ) (ht : t = (T : ℝ)) (ht0 : T ≠ 0)
    (ht1 : (0:ℝ) < 1 - t) (na M : ℤ) (nb nc : ℕ)
    (hword : (na : ℝ) * s + (nb : ℝ) * (1 - t) + (nc : ℝ) = (M : ℝ) * (1 - t) / t * s)
    (hF4 : 1 ≤ nc) : ¬ NotRat s := by
  intro hs
  have hstd := row14_word_to_std_form s t T ht ht0 na M nb nc hword
  obtain ⟨_, hc0⟩ := rat_coeff_unique hs (rCoeff na M T) (c0Coeff nb nc T) hstd
  have ht1' : (0:ℝ) < 1 - (T:ℝ) := ht ▸ ht1
  have hc0' : (nb : ℝ) * (1 - (T:ℝ)) + (nc : ℝ) = 0 := by
    have : (c0Coeff nb nc T : ℝ) = 0 := by exact_mod_cast hc0
    unfold c0Coeff at this; push_cast at this; linarith
  have hz := nonneg_sum_forces_zero (b := (1 - (T:ℝ))) ht1' nb nc hc0'
  omega

theorem row14_witness_s_half :
    ((1:ℤ) : ℝ) * (1/2 : ℝ) + ((0:ℕ):ℝ) * (1 - (1/4:ℝ)) + ((1:ℕ):ℝ)
        = ((1:ℤ):ℝ) * (1 - (1/4:ℝ)) / (1/4:ℝ) * (1/2 : ℝ)
    ∧ (1:ℕ) ≤ (1:ℕ) := by
  constructor
  · norm_num
  · exact le_refl 1

end Erdos634.Row14
end PackMod_03_19

section PackMod_03_20
open scoped Classical

namespace Erdos634.F1AlgebraReal

theorem F1_num_real (a b c : ℝ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (2 * a + b - c) * (2 * a + b + c) = 3 * a * (a + b) := by
  linear_combination -hc

theorem XY_eq_real (a b c : ℝ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (c + a - b) * (c + b - a) = 3 * (a * b) := by
  linear_combination hc

theorem F1_Ma_real (a b c k Ma : ℝ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) (ha : a ≠ 0)
    (hMa : Ma * (c + a - b) = k * (2 * a + b - c)) :
    Ma * b = k * (c - a) := by
  have h3a : (3 : ℝ) * a ≠ 0 := by simpa using ha
  refine mul_left_cancel₀ h3a ?_
  have e1 : (3 * a) * (Ma * b) = Ma * ((c + a - b) * (c + b - a)) := by
    rw [XY_eq_real a b c hc]; ring
  have e2 : (3 * a) * (k * (c - a)) = k * ((2 * a + b - c) * (c + b - a)) := by
    linear_combination k * hc
  rw [e1, e2, ← mul_assoc, hMa, mul_assoc]

theorem F1_Mb_real (a b c k Mb : ℝ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) (ha : a ≠ 0)
    (hMb : Mb * (c + b - a) = k * (2 * a + b + c)) :
    Mb * b = k * (c + a) := by
  have h3a : (3 : ℝ) * a ≠ 0 := by simpa using ha
  refine mul_left_cancel₀ h3a ?_
  have e1 : (3 * a) * (Mb * b) = Mb * ((c + b - a) * (c + a - b)) := by
    rw [show (c + b - a) * (c + a - b) = (c + a - b) * (c + b - a) by ring, XY_eq_real a b c hc]
    ring
  have e2 : (3 * a) * (k * (c + a)) = k * ((2 * a + b + c) * (c + a - b)) := by
    linear_combination (-k) * hc
  rw [e1, e2, ← mul_assoc, hMb, mul_assoc]

theorem F1_product_real (a b c k N Ma Mb : ℝ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hN : N * b = k ^ 2 * (a + b))
    (hMa : Ma * (c + a - b) = k * (2 * a + b - c))
    (hMb : Mb * (c + b - a) = k * (2 * a + b + c)) :
    Ma * Mb = N := by
  have e1 := F1_Ma_real a b c k Ma hc ha hMa
  have e2 := F1_Mb_real a b c k Mb hc ha hMb
  have key : (Ma * Mb) * (b * b) = N * (b * b) :=
    calc (Ma * Mb) * (b * b) = (Ma * b) * (Mb * b) := by ring
      _ = (k * (c - a)) * (k * (c + a)) := by rw [e1, e2]
      _ = k ^ 2 * (a + b) * b := by linear_combination (k ^ 2) * hc
      _ = (N * b) * b := by rw [hN]
      _ = N * (b * b) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hb hb) key

theorem F1_ratio_real (a b c k Ma Mb : ℝ) (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hMa : Ma * (c + a - b) = k * (2 * a + b - c))
    (hMb : Mb * (c + b - a) = k * (2 * a + b + c)) :
    Mb * (c - a) = Ma * (c + a) := by
  have e1 := F1_Ma_real a b c k Ma hc ha hMa
  have e2 := F1_Mb_real a b c k Mb hc ha hMb
  refine mul_right_cancel₀ hb ?_
  calc Mb * (c - a) * b = (Mb * b) * (c - a) := by ring
    _ = (k * (c + a)) * (c - a) := by rw [e2]
    _ = (k * (c - a)) * (c + a) := by ring
    _ = (Ma * b) * (c + a) := by rw [e1]
    _ = Ma * (c + a) * b := by ring

theorem F1_pin_real (a c N : ℝ) (h : N * (c - a) = 1 * (c + a)) :
    c * (N - 1) = a * (N + 1) := by
  linear_combination h

end Erdos634.F1AlgebraReal
end PackMod_03_20

section PackMod_03_21
namespace Erdos634.SegmentDense

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def par (x b : E) (t : ℝ) : E := (1 - t) • x + t • b

private theorem par_mem_segment {x b : E} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    par x b t ∈ segment ℝ x b := by
  rw [segment_eq_image]
  exact ⟨t, ht, rfl⟩

private theorem par_dist {x b : E} (t : ℝ) : ‖par x b t - x‖ = |t| * ‖b - x‖ := by
  have : par x b t - x = t • (b - x) := by
    simp only [par, smul_sub, sub_smul, one_smul]; abel
  rw [this, norm_smul, Real.norm_eq_abs]

private theorem par_injOn {x b : E} (hxb : x ≠ b) : Function.Injective (par x b) := by
  intro s t hst
  have h : (s - t) • (b - x) = 0 := by
    have : par x b s - par x b t = (s - t) • (b - x) := by
      simp only [par, smul_sub, sub_smul, one_smul]; abel
    rw [← this, hst, sub_self]
  rcases smul_eq_zero.mp h with h1 | h2
  · linarith [sub_eq_zero.mp (by linarith [h1] : s - t = 0)]
  · exact absurd (sub_eq_zero.mp h2).symm hxb

theorem subset_closure_diff_finite {a b : E} (hab : a ≠ b) {F : Set E} (hF : F.Finite) :
    segment ℝ a b ⊆ closure (segment ℝ a b \ F) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  
  obtain ⟨p, hp, hxp⟩ : ∃ p, p ∈ ({a, b} : Set E) ∧ x ≠ p := by
    by_cases h : x = a
    · exact ⟨b, by simp, by rw [h]; exact hab⟩
    · exact ⟨a, by simp, h⟩
  have hpmem : p ∈ segment ℝ a b := by
    rcases hp with h | h
    · rw [h]; exact left_mem_segment ℝ a b
    · rw [h]; exact right_mem_segment ℝ a b
  have hseg : segment ℝ x p ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset hx hpmem
  have hnorm : 0 < ‖p - x‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr (Ne.symm hxp)
  set δ : ℝ := min 1 (ε / (2 * ‖p - x‖)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  
  have hinf : (Set.Ioo (0:ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have himg : ((par x p) '' Set.Ioo (0:ℝ) δ).Infinite :=
    hinf.image ((par_injOn hxp).injOn)
  obtain ⟨y, hy, hyF⟩ := (himg.diff hF).nonempty
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨par x p t, ⟨hseg (par_mem_segment ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) (min_le_left _ _)⟩), hyF⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, par_dist, abs_of_pos ht.1]
  have h1 : t < ε / (2 * ‖p - x‖) := lt_of_lt_of_le ht.2 (min_le_right _ _)
  calc t * ‖p - x‖ < (ε / (2 * ‖p - x‖)) * ‖p - x‖ := by
        exact mul_lt_mul_of_pos_right h1 hnorm
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end Erdos634.SegmentDense
end PackMod_03_21

section PackMod_03_22
open scoped Classical

namespace Erdos634.Row15

noncomputable def g (x : ℝ) : ℝ := (2 - x ^ 2) * (3 - x ^ 2)

noncomputable def k (x : ℝ) : ℝ := g x * (1 + x) / (2 + x)

theorem k_minus_four_thirds (x : ℝ) (hx : x ≠ -2) :
    k x - 4 / 3 = (x - 1) * (3 * x ^ 4 + 6 * x ^ 3 - 9 * x ^ 2 - 24 * x - 10) / (3 * (2 + x)) := by
  unfold k g
  have h2 : (2 : ℝ) + x ≠ 0 := by intro h; apply hx; linarith
  field_simp
  ring

theorem quartic_neg_on_Icc (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 2) :
    3 * x ^ 4 + 6 * x ^ 3 - 9 * x ^ 2 - 24 * x - 10 < 0 := by
  nlinarith [sq_nonneg x, sq_nonneg (x - 3/2), mul_nonneg hx0 hx0,
    mul_nonneg (mul_nonneg hx0 hx0) hx0, mul_nonneg (mul_nonneg hx0 hx0) (mul_nonneg hx0 hx0),
    mul_nonneg hx0 (sub_nonneg.mpr hx1), mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.mpr hx1)]

theorem k_gt_four_thirds_on_unit (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : k s > 4 / 3 := by
  have hs2 : s ≠ -2 := by linarith
  have hid := k_minus_four_thirds s hs2
  have hq : 3 * s ^ 4 + 6 * s ^ 3 - 9 * s ^ 2 - 24 * s - 10 < 0 :=
    quartic_neg_on_Icc s hs0.le (by linarith)
  have hnum : (s - 1) * (3 * s ^ 4 + 6 * s ^ 3 - 9 * s ^ 2 - 24 * s - 10) > 0 :=
    mul_pos_of_neg_of_neg (by linarith) hq
  have hden : (3:ℝ) * (2 + s) > 0 := by linarith
  have : (s - 1) * (3 * s ^ 4 + 6 * s ^ 3 - 9 * s ^ 2 - 24 * s - 10) / (3 * (2 + s)) > 0 :=
    div_pos hnum hden
  linarith [hid ▸ this]

theorem k_lt_four_thirds_gt_one (v : ℝ) (hv1 : 1 < v) (hv2 : v ≤ 3 / 2) : k v < 4 / 3 := by
  have hv2' : v ≠ -2 := by linarith
  have hid := k_minus_four_thirds v hv2'
  have hq : 3 * v ^ 4 + 6 * v ^ 3 - 9 * v ^ 2 - 24 * v - 10 < 0 :=
    quartic_neg_on_Icc v (by linarith) hv2
  have hnum : (v - 1) * (3 * v ^ 4 + 6 * v ^ 3 - 9 * v ^ 2 - 24 * v - 10) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hq
  have hden : (3:ℝ) * (2 + v) > 0 := by linarith
  have : (v - 1) * (3 * v ^ 4 + 6 * v ^ 3 - 9 * v ^ 2 - 24 * v - 10) / (3 * (2 + v)) < 0 :=
    div_neg_of_neg_of_pos hnum hden
  linarith [hid ▸ this]

theorem k_s_ne_k_v (s v : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hv1 : 1 < v) (hv2 : v ≤ 3 / 2) :
    k v < k s := by
  have h1 := k_gt_four_thirds_on_unit s hs0 hs1
  have h2 := k_lt_four_thirds_gt_one v hv1 hv2
  linarith

end Erdos634.Row15
end PackMod_03_22

section PackMod_03_23
namespace Erdos634.Draft.RWArith

theorem w_arith {N : ℕ} {e f S : ℤ} (hN : N.Prime) (hN5 : 5 ≤ N)
    (he : 0 < e) (hef : e < f) (hcop : IsCoprime e f) (hS : 0 < S)
    (hEq : (N : ℤ) * e ^ 2 = S ^ 2 * (2 * f ^ 2 - e ^ 2)) :
    (N : ℤ) = 2 * f ^ 2 - e ^ 2 ∧ S = e := by
  have hNp : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN.pos
  have hN5' : (5 : ℤ) ≤ N := by exact_mod_cast hN5
  set g : ℤ := 2 * f ^ 2 - e ^ 2 with hg
  have hgpos : e ^ 2 < g := by nlinarith
  have hdvd : (N : ℤ) ∣ S ^ 2 * g := ⟨e ^ 2, hEq.symm⟩
  rcases hNp.dvd_or_dvd hdvd with h | h
  · exfalso
    obtain ⟨S', hS'⟩ := hNp.dvd_of_dvd_pow h
    have hS'pos : 0 < S' := by
      by_contra hle; push Not at hle; nlinarith
    have h1 : e ^ 2 = N * S' ^ 2 * g := by
      have : (N : ℤ) * e ^ 2 = N * (N * S' ^ 2 * g) := by rw [hEq, hS']; ring
      exact mul_left_cancel₀ hN0.ne' this
    nlinarith [sq_nonneg S', mul_pos hN0 (pow_pos hS'pos 2), mul_pos (mul_pos hN0 (pow_pos hS'pos 2)) (lt_of_le_of_lt (sq_nonneg e) hgpos)]
  · obtain ⟨g', hg'⟩ := h
    have h1 : e ^ 2 = S ^ 2 * g' := by
      have : (N : ℤ) * e ^ 2 = N * (S ^ 2 * g') := by rw [hEq, hg']; ring
      exact mul_left_cancel₀ hN0.ne' this
    have hSe : S ∣ e := by
      have : S ^ 2 ∣ e ^ 2 := ⟨g', h1⟩
      exact (Int.pow_dvd_pow_iff (by norm_num)).mp this
    obtain ⟨t, ht⟩ := hSe
    have ht0 : 0 < t := by
      by_contra hle; push Not at hle; nlinarith
    have hgt : g' = t ^ 2 := by
      have : S ^ 2 * g' = S ^ 2 * t ^ 2 := by rw [← h1, ht]; ring
      exact mul_left_cancel₀ (pow_pos hS 2).ne' this
    have h2f : 2 * f ^ 2 = t ^ 2 * (N + S ^ 2) := by
      have : 2 * f ^ 2 = g + e ^ 2 := by rw [hg]; ring
      rw [this, hg', hgt, ht]; ring
    have hcopt : IsCoprime t f := hcop.of_isCoprime_of_dvd_left ⟨S, by rw [ht]; ring⟩
    have hcopt2 : IsCoprime (t ^ 2) (f ^ 2) := hcopt.pow
    have hdiv : t ^ 2 ∣ 2 * f ^ 2 := ⟨N + S ^ 2, h2f⟩
    have hdiv2 : t ^ 2 ∣ 2 := hcopt2.dvd_of_dvd_mul_right hdiv
    have ht1 : t = 1 := by
      have : t ^ 2 ≤ 2 := Int.le_of_dvd (by norm_num) hdiv2
      nlinarith
    subst ht1
    refine ⟨?_, by rw [ht]; ring⟩
    rw [hg', hgt]; ring

end Erdos634.Draft.RWArith
end PackMod_03_23

section PackMod_03_24
namespace Erdos634.BaseCountsE1

theorem small_multiple {f m k : ℤ} (hf : 0 < f) (h : f * k = m) (hm : -f < m) (hm' : m < f) :
    m = 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have : f * k ≤ -f := by nlinarith
    omega
  · omega
  · have : f ≤ f * k := by nlinarith
    omega

theorem base_counts (f na nb nc : ℤ) (hf : 3 ≤ f)
    (hna : 0 ≤ na) (hnb : 0 ≤ nb) (hnc : 0 ≤ nc)
    (heq : na * f + nb * (f ^ 2 - 1) + nc * f ^ 2 = 3 * f ^ 2 - 1) :
    nb = 1 ∧ ((na = 0 ∧ nc = 2) ∨ (na = f ∧ nc = 1) ∨ (na = 2 * f ∧ nc = 0)) := by
  have hf0 : (0:ℤ) < f := by linarith
  have hsq : 9 ≤ f ^ 2 := by nlinarith
  have hnb_le : nb ≤ 3 := by nlinarith [sq_nonneg f, hna, hnc]
  have hdvd : f * (na + nb * f + nc * f - 3 * f) = nb - 1 := by linear_combination heq
  have hnb1 : nb = 1 := by
    have := small_multiple hf0 hdvd (by omega) (by omega)
    omega
  subst hnb1
  refine ⟨rfl, ?_⟩
  have hrest : na + nc * f = 2 * f := by
    have h : f * (na + nc * f - 2 * f) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp h with h0 | h0
    · linarith
    · linarith
  have hnc2 : nc ≤ 2 := by nlinarith
  interval_cases nc
  · right; right; constructor <;> linarith
  · right; left; constructor <;> linarith
  · left; constructor <;> linarith

theorem no_b_in_three (isB : Fin 3 → Prop) [DecidablePred isB]
    (hb : ∃ i, isB i) (h0 : ¬ isB 0) (h1 : ¬ isB 1) (h2 : ¬ isB 2) : False := by
  obtain ⟨i, hi⟩ := hb
  fin_cases i
  · exact h0 hi
  · exact h1 hi
  · exact h2 hi

theorem base_counts_corner (f na nb nc : ℤ) (hf : 3 ≤ f)
    (hna : 0 ≤ na) (hnb : 0 ≤ nb) (hnc : 0 ≤ nc)
    (heq : na * f + nb * (f ^ 2 - 1) + nc * f ^ 2 = 3 * f ^ 2 - 1)
    (hcorner : nc = 2 → False) :
    nb = 1 ∧ ((na = f ∧ nc = 1) ∨ (na = 2 * f ∧ nc = 0)) := by
  obtain ⟨hb, hcases⟩ := base_counts f na nb nc hf hna hnb hnc heq
  refine ⟨hb, ?_⟩
  rcases hcases with ⟨_, h2⟩ | h | h
  · exact absurd h2 (fun h => hcorner h)
  · exact Or.inl h
  · exact Or.inr h

end Erdos634.BaseCountsE1
end PackMod_03_24

