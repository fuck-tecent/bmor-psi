import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part04
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part21
import Conjectures.Erdos.P634.Part22
import Conjectures.Erdos.P634.Part25
import Conjectures.Erdos.P634.Part54
import Conjectures.Erdos.P634.Part55
import Conjectures.Erdos.P634.Part56
import Conjectures.Erdos.P634.Part57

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

section PackMod_58_01
open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.TheoremPConditional (IrrPi)
open Erdos634.Draft.F1AlgebraPin (f1_pin_mu_of_prime)
open Erdos634.Draft.F1IrrationalRatio (f1_b_over_c_irrational)
open Erdos634.Draft.F1BEdgeBoundary (f1_tile_b_unique)
open Erdos634.Draft.F1SideWord (f1_total_b_count)
open Erdos634.Row14 (NotRat rat_coeff_unique)

namespace Erdos634.Draft.F1TprimeExtract

private instance : Fact (Module.finrank ℝ Plane = 2) := by exact ⟨by simp⟩

private lemma fin3_ne_complement (x y : Fin 3) (h : x ≠ y) : x = y + 1 ∨ x = y + 2 := by
  fin_cases x <;> fin_cases y <;> simp_all (config := { decide := true })

private lemma sum_three_filter {ι : Type*} (s : Finset ι) (len : ι → ℝ) (a b c : ℝ)
    (hab : b ≠ a) (h : ∀ e ∈ s, len e = a ∨ len e = b ∨ len e = c) :
    ((s.filter fun e => len e = a).card : ℝ) * a +
    (s.filter fun e => len e = b).card * b +
    (s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card * c =
    ∑ e ∈ s, len e := by
  
  have hfilt : s.filter (fun e => len e = b) =
      s.filter (fun e => ¬ len e = a ∧ len e = b) := by
    ext e; simp only [Finset.mem_filter]
    exact ⟨fun ⟨he, hb⟩ => ⟨he, fun ha => hab (ha.symm ▸ hb ▸ rfl), hb⟩,
           fun ⟨he, _, hb⟩ => ⟨he, hb⟩⟩
  rw [hfilt]
  have hsplit1 := Finset.sum_filter_add_sum_filter_not s (fun e => len e = a) len
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    (s.filter fun e => ¬ len e = a) (fun e => len e = b) len
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hA : ∑ e ∈ s.filter (fun e => len e = a), len e =
      ((s.filter fun e => len e = a).card : ℝ) * a := by
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
        Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ len e = b), len e =
      ((s.filter fun e => ¬ len e = a ∧ len e = b).card : ℝ) * b := by
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2.2),
        Finset.sum_const, nsmul_eq_mul]
  have hC : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ ¬ len e = b), len e =
      ((s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card : ℝ) * c := by
    rw [Finset.sum_congr rfl (fun e he => ?_), Finset.sum_const, nsmul_eq_mul]
    rcases h e (Finset.mem_filter.mp he).1 with h' | h' | h'
    · exact absurd h' (Finset.mem_filter.mp he).2.1
    · exact absurd h' (Finset.mem_filter.mp he).2.2
    · exact h'
  linarith [hsplit1, hsplit2, hA, hB, hC]

private lemma f1_b_ne_a {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ) (hμ : 0 < μ) (hN : N.Prime) :
    b ≠ a := by
  obtain ⟨-, hc0, ha0, -⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨hpin, -⟩ := f1_pin_mu_of_prime D hirr hm hF1 hμ hN
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  intro heq
  exact (f1_b_over_c_irrational D hirr hm hF1 hμ hN) ⟨((N : ℤ) - 1 : ℤ) / ((N : ℤ) + 1 : ℤ), by
    rw [heq]; push_cast; field_simp [hN1pos.ne']; linarith⟩

private lemma f1_a_ne_c {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ) (hμ : 0 < μ) (hN : N.Prime) :
    a ≠ c := by
  obtain ⟨-, hc0, ha0, -⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨hpin, -⟩ := f1_pin_mu_of_prime D hirr hm hF1 hμ hN
  intro heq
  
  rw [← heq] at hpin
  have := mul_left_cancel₀ ha0.ne' (by linarith : a * ((N : ℝ) - 1) = a * ((N : ℝ) + 1))
  linarith

private lemma tile_a_edge_unique {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ) (hμ : 0 < μ) (hN : N.Prime)
    (i : Fin N) (k₁ k₂ : Fin 3)
    (hk₁ : dist ((D.tile i).pts k₁) ((D.tile i).pts (k₁+1)) = a)
    (hk₂ : dist ((D.tile i).pts k₂) ((D.tile i).pts (k₂+1)) = a) :
    k₁ = k₂ := by
  
  have ha_ne_b : a ≠ b := (f1_b_ne_a D hirr hm hF1 hμ hN).symm
  have ha_ne_c : a ≠ c := f1_a_ne_c D hirr hm hF1 hμ hN
  obtain ⟨σ', hσ'⟩ := (D.tiles_congruent i).exists_perm
  obtain ⟨σ_m, hm0a, hm0s, hm1a, hm1s, hm2a, hm2s⟩ := hm
  
  have hk1_fin : (k₁ : Fin 3) + 2 + 1 = k₁ := by fin_cases k₁ <;> decide
  have hk1_fin2 : (k₁ : Fin 3) + 2 + 2 = k₁ + 1 := by fin_cases k₁ <;> decide
  have hk2_fin : (k₂ : Fin 3) + 2 + 1 = k₂ := by fin_cases k₂ <;> decide
  have hk2_fin2 : (k₂ : Fin 3) + 2 + 2 = k₂ + 1 := by fin_cases k₂ <;> decide
  have hoppk₁ : (D.tile i).oppLen (k₁ + 2) = a := by
    simp only [Tri.oppLen, hk1_fin, hk1_fin2]; exact hk₁
  have hoppk₂ : (D.tile i).oppLen (k₂ + 2) = a := by
    simp only [Tri.oppLen, hk2_fin, hk2_fin2]; exact hk₂
  have hmodel_k₁ : D.model.oppLen (σ' (k₁ + 2)) = a := by
    rw [← (hσ' (k₁ + 2)).2]; exact hoppk₁
  have hmodel_k₂ : D.model.oppLen (σ' (k₂ + 2)) = a := by
    rw [← (hσ' (k₂ + 2)).2]; exact hoppk₂
  have hσ_k₁ : σ' (k₁ + 2) = σ_m 0 := by
    obtain ⟨j, hj⟩ := σ_m.surjective (σ' (k₁ + 2))
    fin_cases j
    · exact hj.symm
    · exfalso; rw [← hj] at hmodel_k₁; simp only [] at hmodel_k₁
      exact absurd (hm1s.symm.trans hmodel_k₁) ha_ne_b.symm
    · exfalso; rw [← hj] at hmodel_k₁; simp only [] at hmodel_k₁
      exact absurd (hm2s.symm.trans hmodel_k₁) ha_ne_c.symm
  have hσ_k₂ : σ' (k₂ + 2) = σ_m 0 := by
    obtain ⟨j, hj⟩ := σ_m.surjective (σ' (k₂ + 2))
    fin_cases j
    · exact hj.symm
    · exfalso; rw [← hj] at hmodel_k₂; simp only [] at hmodel_k₂
      exact absurd (hm1s.symm.trans hmodel_k₂) ha_ne_b.symm
    · exfalso; rw [← hj] at hmodel_k₂; simp only [] at hmodel_k₂
      exact absurd (hm2s.symm.trans hmodel_k₂) ha_ne_c.symm
  have := σ'.injective (hσ_k₁.trans hσ_k₂.symm)
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all (config := { decide := true })

set_option maxHeartbeats 800000 in
theorem f1_Tprime_K2_proved {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ) (hμ : 0 < μ) (hN : N.Prime)
    (σ : Equiv.Perm (Fin 3))
    (hside_eq : dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) = μ * (a + b))
    (hQzero : ∀ P Q R : ℕ,
        (P : ℝ) * a + (Q : ℝ) * b + (R : ℝ) * c =
          dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) → Q = 0)
    (hword : ∀ P R : ℕ,
        (P : ℝ) * a + (R : ℝ) * c =
          dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) →
        P = 1 ∧ R = 1) :
    ∃ (i' : Fin N) (X : Plane),
      (D.tile i').localAngle X = 2 * Real.pi / 3 ∧
      ∃ j₂ : Fin 3, j₂ ≠ σ 2 + 1 ∧
        X ∈ D.target.edge (σ 2 + 1) ∧
        X ∈ D.target.edge j₂ := by
  obtain ⟨-, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  have habc : ∀ (j : Fin N) (k : Fin 3),
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = a ∨
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = b ∨
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = c := by
    intro j k
    obtain ⟨m, hm_eq⟩ := D.eLen_mem ⟨j, k⟩
    have hdef : D.eLen ⟨j, k⟩ = dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) := rfl
    rw [← hdef, hm_eq]
    obtain ⟨σ_m, -, ha_op, -, hb_op, -, hc_op⟩ := hm
    obtain ⟨i, rfl⟩ := σ_m.surjective m
    fin_cases i <;> simp only []
    · exact Or.inl ha_op
    · exact Or.inr (Or.inl hb_op)
    · exact Or.inr (Or.inr hc_op)
  
  obtain ⟨partV, hcovV, -, hsumV⟩ := D.toDissection.side_walk (σ 2 + 1)
  obtain ⟨P_V, Q_V, R_V, hPQRV, _⟩ := sum_three_values partV
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    a b c (fun e _ => habc e.1 e.2)
  
  have hfin21 : (σ 2 + 1 : Fin 3) + 1 = σ 2 + 2 :=
    (show ∀ x : Fin 3, (x + 1 : Fin 3) + 1 = x + 2 from by decide) (σ 2)
  have hwordV : (P_V : ℝ) * a + (Q_V : ℝ) * b + (R_V : ℝ) * c =
      dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) := by
    rw [← hfin21]; linarith [hPQRV, hsumV]
  have hQV0 : Q_V = 0 := hQzero P_V Q_V R_V hwordV
  have hPR_eq : (P_V : ℝ) * a + (R_V : ℝ) * c =
      dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) := by
    have h : (Q_V : ℝ) = 0 := by exact_mod_cast hQV0
    simpa only [h, zero_mul, add_zero] using hwordV
  obtain ⟨hPV1, -⟩ := hword P_V R_V hPR_eq
  
  
  
  
  
  have hpin : c * ((N : ℝ) - 1) = a * ((N : ℝ) + 1) :=
    (f1_pin_mu_of_prime D hirr hm hF1 hμ hN).1
  have hac_lt : a < c := by
    have hNp1 : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have hmul : c * ((N:ℝ) - 1) < c * ((N:ℝ) + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hc0
    rw [hpin] at hmul
    exact lt_of_mul_lt_mul_right hmul hNp1.le
  have hfiltA_pos : 0 < (partV.filter fun e =>
      dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = a).card := by
    by_contra h_neg
    push_neg at h_neg
    have h_empty : (partV.filter fun e =>
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = a) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have h_non_a : ∀ e ∈ partV,
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ≠ a := by
      intro e he heq
      have hpos : 0 < (partV.filter fun e =>
          dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = a).card :=
        Finset.card_pos.mpr ⟨e, by simp only [Finset.mem_filter]; exact ⟨he, heq⟩⟩
      omega
    have h_bc : ∀ e ∈ partV,
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b ∨
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = c := by
      intro e he
      rcases habc e.1 e.2 with ha | hb | hc
      · exact absurd ha (h_non_a e he)
      · exact Or.inl hb
      · exact Or.inr hc
    
    obtain ⟨P_n, Q_n, R_n, hsum_n, _⟩ := sum_three_values partV
        (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
        b c c (fun e he => by
          rcases h_bc e he with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h))
    
    
    have hsum_eq : (P_n : ℝ) * b + (Q_n : ℝ) * c + (R_n : ℝ) * c =
        (P_V : ℝ) * a + (Q_V : ℝ) * b + (R_V : ℝ) * c := by
      linarith [hsum_n, hPQRV]
    
    have hPn0 : P_n = 0 := by
      apply hQzero 0 P_n (Q_n + R_n)
      have hPV1' : (P_V:ℝ) = 1 := by exact_mod_cast hPV1
      have hQV0' : (Q_V:ℝ) = 0 := by exact_mod_cast hQV0
      have hbc_eq : (P_n:ℝ)*b + (Q_n:ℝ)*c + (R_n:ℝ)*c = dist (D.target.pts (σ 2 + 1))
          (D.target.pts (σ 2 + 2)) := by linarith [hsum_eq, hPR_eq]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, add_mul]; linarith
    
    have hcnt_c : ((Q_n + R_n : ℕ) : ℝ) * c = a + (R_V : ℝ) * c := by
      have hPn0' : (P_n:ℝ) = 0 := by exact_mod_cast hPn0
      have hPV1' : (P_V:ℝ) = 1 := by exact_mod_cast hPV1
      have hQV0' : (Q_V:ℝ) = 0 := by exact_mod_cast hQV0
      have hQRc : (Q_n:ℝ)*c + (R_n:ℝ)*c = a + (R_V:ℝ)*c := by
        have h := hsum_eq
        rw [hPn0', zero_mul, zero_add, hPV1', one_mul, hQV0', zero_mul, add_zero] at h
        exact h
      calc ((Q_n + R_n : ℕ) : ℝ) * c
          = (Q_n : ℝ) * c + (R_n : ℝ) * c := by push_cast; ring
        _ = a + (R_V : ℝ) * c := hQRc
    
    have hcnt_nat : R_V < Q_n + R_n := by
      have : (R_V:ℝ) < ((Q_n + R_n : ℕ) : ℝ) := by apply lt_of_mul_lt_mul_right _ hc0.le; linarith only [hcnt_c, ha0]
      exact_mod_cast this
    
    have hge1 : (1 : ℝ) ≤ ((Q_n + R_n : ℕ) : ℝ) - (R_V : ℝ) := by
      have h := Nat.succ_le_iff.mpr hcnt_nat
      have h' : (R_V : ℝ) + 1 ≤ ((Q_n + R_n : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    
    linarith only [mul_le_mul_of_nonneg_right hge1 hc0.le, hcnt_c, hac_lt]
  obtain ⟨⟨i', k_a'⟩, hmem_a'⟩ := Finset.card_pos.mp hfiltA_pos
  have hka_a : dist ((D.tile i').pts k_a') ((D.tile i').pts (k_a' + 1)) = a :=
    (Finset.mem_filter.mp hmem_a').2
  have hka_in_partV : (i', k_a') ∈ partV := (Finset.mem_filter.mp hmem_a').1
  
  
  have hm_copy := hm
  obtain ⟨σ', hσ'⟩ := (D.tiles_congruent i').exists_perm
  obtain ⟨σ_m, hm0a, hm0s, hm1a, hm1s, hm2a, hm2s⟩ := hm
  let k_γ := σ'.symm (σ_m 2)
  have hangle_γ : (D.tile i').angleAt k_γ = 2 * Real.pi / 3 := by
    have h := (hσ' k_γ).1
    rw [show σ' k_γ = σ_m 2 from by simp [k_γ, Equiv.apply_symm_apply]] at h
    rw [h, hm2a]
  let X := (D.tile i').pts k_γ
  have hlocalAngle : (D.tile i').localAngle X = 2 * Real.pi / 3 := by
    simp only [X, Tri.localAngle_vertex]; exact hangle_γ
  
  let j_a := σ'.symm (σ_m 0)
  have hopp_a : (D.tile i').oppLen j_a = a := by
    have h := (hσ' j_a).2
    rw [show σ' j_a = σ_m 0 from by simp [j_a, Equiv.apply_symm_apply]] at h
    rw [h, hm0s]
  have hka''_a : dist ((D.tile i').pts (j_a+1)) ((D.tile i').pts (j_a+2)) = a := by
    simp only [Tri.oppLen] at hopp_a; exact hopp_a
  have hka_eq : k_a' = j_a + 1 :=
    tile_a_edge_unique D hirr hm_copy hF1 hμ hN i' k_a' (j_a+1) hka_a
      (by rw [show (j_a + 1 : Fin 3) + 1 = j_a + 2 from
              (show ∀ x : Fin 3, (x + 1) + 1 = x + 2 from by decide) j_a]; exact hka''_a)
  have hjγ_ne_ja : k_γ ≠ j_a := by
    simp only [k_γ, j_a]; intro h
    exact absurd (σ_m.injective (σ'.symm.injective h)) (by decide)
  have hkγ_endpoint_a : k_γ = k_a' ∨ k_γ = k_a' + 1 := by
    rcases fin3_ne_complement k_γ j_a hjγ_ne_ja with h | h
    · left; rw [hka_eq, ← h]
    · right; rw [hka_eq, h]
      exact (show ∀ x : Fin 3, x + 2 = (x + 1) + 1 from by decide) j_a
  have hX_in_edge_a : X ∈ (D.tile i').edge k_a' := by
    rcases hkγ_endpoint_a with h | h
    · have hXeq : X = (D.tile i').pts k_a' := by simp [X, h]
      rw [hXeq]; exact left_mem_segment ℝ _ _
    · have hXeq : X = (D.tile i').pts (k_a' + 1) := by simp [X, h]
      rw [hXeq]; exact right_mem_segment ℝ _ _
  have hX_in_targetV : X ∈ D.target.edge (σ 2 + 1) := by
    apply (hcovV ▸ Set.subset_biUnion_of_mem hka_in_partV)
    exact hX_in_edge_a
  
  let j_b := σ'.symm (σ_m 1)
  have hopp_b : (D.tile i').oppLen j_b = b := by
    have h := (hσ' j_b).2
    rw [show σ' j_b = σ_m 1 from by simp [j_b, Equiv.apply_symm_apply]] at h
    rw [h, hm1s]
  have hkb''_b : dist ((D.tile i').pts (j_b+1)) ((D.tile i').pts (j_b+2)) = b := by
    simp only [Tri.oppLen] at hopp_b; exact hopp_b
  obtain ⟨k_bU, hkbU_b, hkbU_uniq⟩ := f1_tile_b_unique D hirr hm_copy hF1 hμ hN i'
  have hkb_eq : j_b + 1 = k_bU :=
    hkbU_uniq (j_b+1) (by
      have hfin : (j_b + 1 : Fin 3) + 1 = j_b + 2 :=
        (show ∀ x : Fin 3, (x + 1) + 1 = x + 2 from by decide) j_b
      simp only [hfin]; exact hkb''_b)
  obtain ⟨partA, hcovA, -, hsumA⟩ := D.toDissection.side_walk (σ 2)
  obtain ⟨partB, hcovB, -, hsumB⟩ := D.toDissection.side_walk (σ 2 + 2)
  
  
  
  have hbedge_located : (i', k_bU) ∈ partA ∨ (i', k_bU) ∈ partB := by
    
    have hbci := f1_b_over_c_irrational D hirr hm_copy hF1 hμ hN
    have hbc_notrat : NotRat (b / c) := by
      intro ⟨q, hq⟩; apply hbci
      exact ⟨q, by rw [div_eq_iff hc0.ne'] at hq; linarith⟩
    have hN1pos : (N : ℝ) + 1 ≠ 0 := by positivity
    have ha_val : a = c * ((N : ℝ) - 1) / ((N : ℝ) + 1) := by
      field_simp [hN1pos]; linarith [hpin]
    have hQ_uniq : ∀ (Pq1 Qq1 Rq1 Pq2 Qq2 Rq2 : ℕ) (L : ℝ),
        (Pq1 : ℝ) * a + Qq1 * b + Rq1 * c = L →
        (Pq2 : ℝ) * a + Qq2 * b + Rq2 * c = L → Qq1 = Qq2 := by
      intro Pq1 Qq1 Rq1 Pq2 Qq2 Rq2 L h1 h2
      have hdiff : ((Qq1 : ℝ) - Qq2) * b +
          ((Rq1 : ℝ) - Rq2) * c =
          ((Pq2 : ℝ) - Pq1) * c * ((N : ℝ) - 1) / ((N : ℝ) + 1) := by
        rw [ha_val] at h1 h2; field_simp [hN1pos] at h1 h2 ⊢; linarith
      have hdiv : ((Qq1 : ℝ) - Qq2) * (b / c) =
          ((Pq2 : ℝ) - Pq1) * ((N : ℝ) - 1) / ((N : ℝ) + 1) - ((Rq1 : ℝ) - Rq2) := by
        field_simp [hc0.ne', hN1pos] at hdiff ⊢; linarith
      set rQ : ℚ := (((Qq1 : ℤ) - Qq2 : ℤ) : ℚ)
      set c0K : ℚ := -(((Pq2 : ℤ) - Pq1 : ℤ) : ℚ) * (((N : ℤ) - 1 : ℤ) : ℚ) /
          (((N : ℤ) + 1 : ℤ) : ℚ) + (((Rq1 : ℤ) - Rq2 : ℤ) : ℚ)
      have hrQ_cast : (rQ : ℝ) = ((Qq1 : ℝ) - Qq2) := by
        simp only [rQ]; push_cast; ring
      have hN1ne : ((N : ℝ) + 1) ≠ 0 := by linarith
      have hc0K_cast : (c0K : ℝ) = -((Pq2 : ℝ) - Pq1) * ((N : ℝ) - 1) /
          ((N : ℝ) + 1) + ((Rq1 : ℝ) - Rq2) := by
        simp only [c0K]; push_cast; field_simp [hN1ne]
      have heq_rat : (rQ : ℝ) * (b / c) + (c0K : ℝ) = 0 := by
        rw [hrQ_cast, hc0K_cast]; linear_combination hdiv
      have hrQ_zero := (rat_coeff_unique hbc_notrat rQ c0K heq_rat).1
      have : (Qq1 : ℤ) - Qq2 = 0 := by
        have := hrQ_zero
        simp only [rQ] at this
        exact_mod_cast this
      omega
    
    obtain ⟨PA, QA, RA, hA_eq, _⟩ := sum_three_values partA
        (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) a b c
        (fun e _ => habc e.1 e.2)
    obtain ⟨PB, QB, RB, hB_eq, _⟩ := sum_three_values partB
        (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) a b c
        (fun e _ => habc e.1 e.2)
    have hfin22 : (σ 2 + 2 : Fin 3) + 1 = σ 2 + 3 :=
      (show ∀ x : Fin 3, (x + 2 : Fin 3) + 1 = x + 3 from by decide) (σ 2)
    have hA_side : (PA : ℝ) * a + QA * b + RA * c =
        dist (D.target.pts (σ 2)) (D.target.pts (σ 2 + 1)) := by linarith [hA_eq, hsumA]
    have hB_side : (PB : ℝ) * a + QB * b + RB * c =
        dist (D.target.pts (σ 2 + 2)) (D.target.pts (σ 2 + 3)) := by
      linarith [hB_eq, hfin22 ▸ hsumB]
    
    have hQAB : QA + QB = N := by
      obtain ⟨P0, Q0, R0, P1, Q1, R1, P2, Q2, R2, hs0, hs1, hs2, hQtot⟩ :=
        f1_total_b_count D hirr hm_copy hF1 hμ hN
      
      have hs2' : (P2 : ℝ) * a + Q2 * b + R2 * c =
          dist (D.target.pts 2) (D.target.pts 0) := hs2
      
      have h_σ2_cases : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by
        have hv : (σ 2).val = 0 ∨ (σ 2).val = 1 ∨ (σ 2).val = 2 := by
          have := (σ 2).isLt; omega
        rcases hv with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases h_σ2_cases with h_σ2 | h_σ2 | h_σ2
      · 
        have hA0 : (PA : ℝ) * a + QA * b + RA * c =
            dist (D.target.pts 0) (D.target.pts 1) := by
          simp only [h_σ2, show (0 : Fin 3) + 1 = 1 from by decide] at hA_side; exact hA_side
        have hB2 : (PB : ℝ) * a + QB * b + RB * c =
            dist (D.target.pts 2) (D.target.pts 0) := by
          simp only [h_σ2, show (0 : Fin 3) + 2 = 2 from by decide,
                     show (0 : Fin 3) + 2 + 1 = 0 from by decide] at hB_side
          exact hB_side
        have hV1 : (P_V : ℝ) * a + Q_V * b + R_V * c =
            dist (D.target.pts 1) (D.target.pts 2) := by
          simp only [h_σ2, show (0 : Fin 3) + 1 = 1 from by decide,
                     show (0 : Fin 3) + 1 + 1 = 2 from by decide] at hwordV
          exact hwordV
        have hQA0 : QA = Q0 := hQ_uniq PA QA RA P0 Q0 R0 _ hA0 hs0
        have hQB2 : QB = Q2 := hQ_uniq PB QB RB P2 Q2 R2 _ hB2 hs2'
        have hQV1 : Q_V = Q1 := hQ_uniq P_V Q_V R_V P1 Q1 R1 _ hV1 hs1
        omega
      · 
        have hA1 : (PA : ℝ) * a + QA * b + RA * c =
            dist (D.target.pts 1) (D.target.pts 2) := by
          simp only [h_σ2, show (1 : Fin 3) + 1 = 2 from by decide] at hA_side; exact hA_side
        have hB0 : (PB : ℝ) * a + QB * b + RB * c =
            dist (D.target.pts 0) (D.target.pts 1) := by
          simp only [h_σ2, show (1 : Fin 3) + 2 = 0 from by decide,
                     show (1 : Fin 3) + 2 + 1 = 1 from by decide] at hB_side
          exact hB_side
        have hV2 : (P_V : ℝ) * a + Q_V * b + R_V * c =
            dist (D.target.pts 2) (D.target.pts 0) := by
          simp only [h_σ2, show (1 : Fin 3) + 1 = 2 from by decide,
                     show (1 : Fin 3) + 1 + 1 = 0 from by decide] at hwordV
          exact hwordV
        have hQA1 : QA = Q1 := hQ_uniq PA QA RA P1 Q1 R1 _ hA1 hs1
        have hQB0 : QB = Q0 := hQ_uniq PB QB RB P0 Q0 R0 _ hB0 hs0
        have hQV2 : Q_V = Q2 := hQ_uniq P_V Q_V R_V P2 Q2 R2 _ hV2 hs2'
        omega
      · 
        have hA2 : (PA : ℝ) * a + QA * b + RA * c =
            dist (D.target.pts 2) (D.target.pts 0) := by
          simp only [h_σ2, show (2 : Fin 3) + 1 = 0 from by decide] at hA_side; exact hA_side
        have hB1 : (PB : ℝ) * a + QB * b + RB * c =
            dist (D.target.pts 1) (D.target.pts 2) := by
          simp only [h_σ2, show (2 : Fin 3) + 2 = 1 from by decide,
                     show (2 : Fin 3) + 2 + 1 = 2 from by decide] at hB_side
          exact hB_side
        have hV0 : (P_V : ℝ) * a + Q_V * b + R_V * c =
            dist (D.target.pts 0) (D.target.pts 1) := by
          simp only [h_σ2, show (2 : Fin 3) + 1 = 0 from by decide,
                     show (2 : Fin 3) + 1 + 1 = 1 from by decide] at hwordV
          exact hwordV
        have hQA2 : QA = Q2 := hQ_uniq PA QA RA P2 Q2 R2 _ hA2 hs2'
        have hQB1 : QB = Q1 := hQ_uniq PB QB RB P1 Q1 R1 _ hB1 hs1
        have hQV0' : Q_V = Q0 := hQ_uniq P_V Q_V R_V P0 Q0 R0 _ hV0 hs0
        omega
    
    
    
    have hba : b ≠ a := f1_b_ne_a D hirr hm_copy hF1 hμ hN
    
    have hbA_eq : (partA.filter fun e =>
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b).card = QA := by
      apply hQ_uniq
          ((partA.filter fun e =>
            dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = a).card)
          ((partA.filter fun e =>
            dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b).card)
          ((partA.filter fun e =>
            ¬ dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = a ∧
            ¬ dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b).card)
          PA QA RA (dist (D.target.pts (σ 2)) (D.target.pts (σ 2 + 1)))
      · linarith [sum_three_filter partA
            (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) a b c
            hba (fun e _ => habc e.1 e.2), hsumA]
      · exact hA_side
    have hbB_eq : (partB.filter fun e =>
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b).card = QB := by
      have hsumB' : ∑ e ∈ partB, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) =
          dist (D.target.pts (σ 2 + 2)) (D.target.pts (σ 2 + 3)) := hfin22 ▸ hsumB
      apply hQ_uniq
          ((partB.filter fun e =>
            dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = a).card)
          ((partB.filter fun e =>
            dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b).card)
          ((partB.filter fun e =>
            ¬ dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = a ∧
            ¬ dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b).card)
          PB QB RB (dist (D.target.pts (σ 2 + 2)) (D.target.pts (σ 2 + 3)))
      · linarith [sum_three_filter partB
            (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) a b c
            hba (fun e _ => habc e.1 e.2), hsumB']
      · exact hB_side
    
    
    let bAB := (partA ∪ partB).filter fun e =>
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b
    
    
    
    
    have hinj : ∀ e1 ∈ bAB, ∀ e2 ∈ bAB, e1.1 = e2.1 → e1 = e2 := by
      intro ⟨i1, k1⟩ he1 ⟨i2, k2⟩ he2 heq
      simp only at heq; subst heq
      simp only [Finset.mem_filter, Finset.mem_union, bAB] at he1 he2
      have hb1 : dist ((D.tile i1).pts k1) ((D.tile i1).pts (k1 + 1)) = b := he1.2
      have hb2 : dist ((D.tile i1).pts k2) ((D.tile i1).pts (k2 + 1)) = b := he2.2
      obtain ⟨_, _, huniq⟩ := f1_tile_b_unique D hirr hm_copy hF1 hμ hN i1
      congr 1; exact (huniq k1 hb1).trans (huniq k2 hb2).symm
    
    have hbAB_card : bAB.card = N := by
      
      
      have hdisj : Disjoint partA partB := by
        rw [Finset.disjoint_left]
        intro e heA heB
        
        have hsubA : (D.tile e.1).edge e.2 ⊆
            segment ℝ (D.target.pts (σ 2)) (D.target.pts (σ 2 + 1)) := by
          intro y hy; rw [← hcovA]; exact Set.mem_iUnion₂.mpr ⟨e, heA, hy⟩
        
        have hsubB : (D.tile e.1).edge e.2 ⊆
            segment ℝ (D.target.pts (σ 2 + 2)) (D.target.pts ((σ 2 + 2) + 1)) := by
          intro y hy; rw [← hcovB]; exact Set.mem_iUnion₂.mpr ⟨e, heB, hy⟩
        
        have hσ_add3 : (σ 2 + 2 : Fin 3) + 1 = σ 2 :=
          (show ∀ x : Fin 3, (x + 2 : Fin 3) + 1 = x from by decide) (σ 2)
        
        have hpt0_in_A : (D.tile e.1).pts e.2 ∈ D.target.edge (σ 2) :=
          hsubA (left_mem_segment ℝ _ _)
        have hpt0_in_B : (D.tile e.1).pts e.2 ∈ D.target.edge (σ 2 + 2) :=
          hsubB (left_mem_segment ℝ _ _)
        have hpt1_in_A : (D.tile e.1).pts (e.2 + 1) ∈ D.target.edge (σ 2) :=
          hsubA (right_mem_segment ℝ _ _)
        have hpt1_in_B : (D.tile e.1).pts (e.2 + 1) ∈ D.target.edge (σ 2 + 2) :=
          hsubB (right_mem_segment ℝ _ _)
        
        
        
        
        have hedge_eq : D.target.edge ((σ 2 + 2 : Fin 3) + 1) = D.target.edge (σ 2) := by
          congr 1
        have hpt0_corner : (D.tile e.1).pts e.2 = D.target.pts ((σ 2 + 2 : Fin 3) + 1) := by
          have h0A' : (D.tile e.1).pts e.2 ∈ D.target.edge ((σ 2 + 2 : Fin 3) + 1) := by
            rw [hedge_eq]; exact hpt0_in_A
          exact tri_adjacent_edges_inter_vertex D.target (σ 2 + 2) hpt0_in_B h0A'
        have hpt1_corner : (D.tile e.1).pts (e.2 + 1) = D.target.pts ((σ 2 + 2 : Fin 3) + 1) := by
          have h1A' : (D.tile e.1).pts (e.2 + 1) ∈ D.target.edge ((σ 2 + 2 : Fin 3) + 1) := by
            rw [hedge_eq]; exact hpt1_in_A
          exact tri_adjacent_edges_inter_vertex D.target (σ 2 + 2) hpt1_in_B h1A'
        
        have hpts_eq : (D.tile e.1).pts e.2 = (D.tile e.1).pts (e.2 + 1) :=
          hpt0_corner.trans hpt1_corner.symm
        have hlen_pos : 0 < dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
          rcases habc e.1 e.2 with h | h | h <;> linarith [ha0, hb0, hc0, h.symm.le]
        exact absurd (hpts_eq ▸ dist_self ((D.tile e.1).pts e.2)) (ne_of_gt hlen_pos)
      have hcard_split : bAB.card = (partA.filter fun e =>
            dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b).card +
          (partB.filter fun e =>
            dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b).card := by
        rw [show bAB = (partA.filter fun e =>
              dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b) ∪
            (partB.filter fun e =>
              dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b) from
          Finset.filter_union _ _ _]
        apply Finset.card_union_of_disjoint
        apply Finset.disjoint_filter_filter
        exact hdisj
      omega
    
    have himg_full : bAB.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hinj_on : Set.InjOn Prod.fst (bAB : Set (Fin N × Fin 3)) :=
        fun e1 he1 e2 he2 h => hinj e1 (Finset.mem_coe.mp he1) e2 (Finset.mem_coe.mp he2) h
      rw [Finset.card_image_of_injOn hinj_on, hbAB_card]
      simp only [Fintype.card_fin]
    
    have hi'_in_img : i' ∈ bAB.image Prod.fst := by
      rw [himg_full]; exact Finset.mem_univ i'
    obtain ⟨⟨itile, ktile⟩, hmem, hitile_eq⟩ := Finset.mem_image.mp hi'_in_img
    have hitile_eq' : itile = i' := hitile_eq
    have hktile_b : dist ((D.tile itile).pts ktile) ((D.tile itile).pts (ktile + 1)) = b :=
      (Finset.mem_filter.mp hmem).2
    have hk''_eq : ktile = k_bU := by
      obtain ⟨_, _, huniq'⟩ := f1_tile_b_unique D hirr hm_copy hF1 hμ hN itile
      exact (huniq' ktile hktile_b).trans
        (huniq' k_bU (hitile_eq' ▸ hkbU_b)).symm
    rw [hk''_eq] at hmem
    rw [hitile_eq'] at hmem
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hmem).1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  
  have hjγ_ne_jb : k_γ ≠ j_b := by
    simp only [k_γ, j_b]; intro h
    exact absurd (σ_m.injective (σ'.symm.injective h)) (by decide)
  have hkγ_endpoint_b : k_γ = k_bU ∨ k_γ = k_bU + 1 := by
    rw [← hkb_eq]
    rcases fin3_ne_complement k_γ j_b hjγ_ne_jb with h | h
    · left; exact h
    · right; rw [h]
      exact (show ∀ x : Fin 3, x + 2 = (x + 1) + 1 from by decide) j_b
  have hX_in_edge_b : X ∈ (D.tile i').edge k_bU := by
    rcases hkγ_endpoint_b with h | h
    · 
      have hXval : X = (D.tile i').pts k_bU := congrArg (D.tile i').pts h
      have hedge : (D.tile i').edge k_bU =
          segment ℝ ((D.tile i').pts k_bU) ((D.tile i').pts (k_bU + 1)) := rfl
      exact hXval ▸ hedge.symm ▸ left_mem_segment ℝ _ _
    · 
      have hXval : X = (D.tile i').pts (k_bU + 1) := congrArg (D.tile i').pts h
      have hedge : (D.tile i').edge k_bU =
          segment ℝ ((D.tile i').pts k_bU) ((D.tile i').pts (k_bU + 1)) := rfl
      exact hXval ▸ hedge.symm ▸ right_mem_segment ℝ _ _
  rcases hbedge_located with h | h
  · exact ⟨i', X, hlocalAngle, σ 2,
      (show ∀ x : Fin 3, x ≠ x + 1 from by decide) (σ 2),
      hX_in_targetV, (hcovA ▸ Set.subset_biUnion_of_mem h) hX_in_edge_b⟩
  · exact ⟨i', X, hlocalAngle, σ 2 + 2,
      (show ∀ x : Fin 3, x + 2 ≠ x + 1 from by decide) (σ 2),
      hX_in_targetV, (hcovB ▸ Set.subset_biUnion_of_mem h) hX_in_edge_b⟩

end Erdos634.Draft.F1TprimeExtract
end PackMod_58_01

section PackMod_58_02
open scoped Classical

namespace Erdos634.Draft.ISUMain

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.ISUReduce
  Erdos634.Draft.ISUCore Erdos634.Draft.LemmaCFinal

theorem sin_inj_aux (A B : ℝ) (hA : 0 < A) (hAB : A + B < Real.pi) (hlt : A < B)
    (h : Real.sin A = Real.sin B) : False := by
  by_cases hB : B ≤ Real.pi / 2
  · exact absurd h (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hB hlt).ne
  · push Not at hB
    have h1 : A < Real.pi - B := by linarith
    have h2 : Real.pi - B ≤ Real.pi / 2 := by linarith
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h2 h1
    rw [Real.sin_pi_sub] at this
    exact absurd h this.ne

theorem sin_inj (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi)
    (h : Real.sin A = Real.sin B) : A = B := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact sin_inj_aux A B hA hAB hlt h
  · exact sin_inj_aux B A hB (by linarith) hgt h.symm

theorem angleAt_eq_of_oppLen_eq (T : Tri) (i j : Fin 3) (hij : i ≠ j)
    (h : T.oppLen i = T.oppLen j) : T.angleAt i = T.angleAt j := by
  have hL : 0 < T.oppLen i := T.oppLen_pos i
  have hs := T.lawSin i j
  rw [← h] at hs
  have hsin : Real.sin (T.angleAt i) = Real.sin (T.angleAt j) :=
    mul_right_cancel₀ hL.ne' hs
  have h3 : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hki, hkj⟩ := h3 i j hij
  have hsum := sum3 (fun m => T.angleAt m) i j k hij (Ne.symm hki) (Ne.symm hkj)
  rw [T.angleAt_sum] at hsum
  exact sin_inj _ _ (T.angleAt_pos' i) (T.angleAt_pos' j)
    (by linarith [T.angleAt_pos' k]) hsin

theorem oppLen_eq_of_equilateral {N : ℕ} (D : CongruentDissection N) (hE : Equilateral D) :
    ∀ i j : Fin 3, D.target.oppLen i = D.target.oppLen j := by
  intro i j
  have hs := D.target.lawSin i j
  have hi : D.target.angleAt i = Real.pi / 3 := hE i
  have hj : D.target.angleAt j = Real.pi / 3 := hE j
  rw [hi, hj] at hs
  have : 0 < Real.sin (Real.pi / 3) := by rw [Real.sin_pi_div_three]; positivity
  exact (mul_left_cancel₀ this.ne' hs).symm

theorem thmIso_unrestricted_angles {N : ℕ} (D : CongruentDissection N) (hN : N.Prime)
    {α a b c : ℝ} (hα : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j)
    (hne : ¬ Equilateral D) : False := by
  obtain ⟨α', a', b', c', hα', hm', hshape⟩ := iso_to_isoTP D hα hm hiso hne
  exact thmIsoCore N D hN α' a' b' c' hα' hm' hshape

theorem thmIso_unrestricted {N : ℕ} (D : CongruentDissection N) (hN : N.Prime)
    {α a b c : ℝ} (hα : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.oppLen i = D.target.oppLen j)
    (hne : ¬ ∀ i j : Fin 3, D.target.oppLen i = D.target.oppLen j) : False := by
  obtain ⟨i, j, hij, h⟩ := hiso
  exact thmIso_unrestricted_angles D hN hα hm ⟨i, j, hij, angleAt_eq_of_oppLen_eq _ i j hij h⟩
    (fun hE => hne (oppLen_eq_of_equilateral D hE))

theorem thmIso_unrestricted_statement :
    ∀ (N : ℕ) (D : CongruentDissection N), N.Prime →
      ∀ α a b c : ℝ, IrrPi α → D.model.TwoPiThreeData α a b c →
        (∃ i j : Fin 3, i ≠ j ∧ D.target.oppLen i = D.target.oppLen j) →
        (¬ ∀ i j : Fin 3, D.target.oppLen i = D.target.oppLen j) → False :=
  fun _ D hN _ _ _ _ hα hm hiso hne => thmIso_unrestricted D hN hα hm hiso hne

end Erdos634.Draft.ISUMain
end PackMod_58_02

section PackMod_58_03
open scoped Classical
open Erdos634.Draft.TheoremPConditional

namespace Erdos634.Geometry

open Erdos634.TilePlacement (corner_multiplicities)
open Erdos634.Geometry.Dissection (congruentDissection_localAngle_mem)

private instance : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩

theorem f1_v3_corner_filling {α : ℝ} (hirr : IrrPi α) (p q r s : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * (Real.pi / 3 - α) +
            (r : ℝ) * (2 * Real.pi / 3) + (s : ℝ) * Real.pi = 2 * Real.pi / 3 - α) :
    r = 0 := by
  
  
  obtain ⟨hA, hB⟩ := angle_indep hirr
    (3 * ((p : ℤ) - q + 1)) ((q : ℤ) + 2 * r + 3 * s - 2)
    (by push_cast; linarith [hsum, show (3 : ℝ) * (Real.pi / 3) = Real.pi from by ring])
  omega

theorem f1_no_gamma_at_corners {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ) :
    ∀ (k : Fin 3) (i : Fin N),
      (D.tile i).localAngle (D.target.pts k) ≠ 2 * Real.pi / 3 := by
  
  obtain ⟨-, hgrid⟩ := hF1
  obtain ⟨σ, hα_eq, -, hπ3_eq, -, h2π3α_eq, -⟩ := hgrid
  intro k i hki
  
  have hvals : ∀ j, (D.tile j).localAngle (D.target.pts k) ∈
      ({α, Real.pi / 3 - α, 2 * Real.pi / 3, Real.pi, 0} : Finset ℝ) :=
    fun j => f1_localAngle_mem D hm k j
  
  have hmeq := corner_multiplicities D.toDissection
    α (Real.pi / 3 - α) (2 * Real.pi / 3)
    (irrPi_ne_beta hirr) (irrPi_ne_twoThirdsPi hirr) (irrPi_ne_pi hirr) (irrPi_ne_zero hirr)
    (irrPi_beta_ne_gamma hirr) (irrPi_beta_ne_pi hirr) (irrPi_beta_ne_zero hirr)
    twoThirdsPi_ne_pi twoThirdsPi_ne_zero Real.pi_ne_zero k hvals
  
  set nα  := ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = α} : Finset (Fin N)).card
  set nβ  := ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = Real.pi / 3 - α}
               : Finset (Fin N)).card
  set nγ  := ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = 2 * Real.pi / 3}
               : Finset (Fin N)).card
  set nπ  := ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card
  
  have hi_mem : i ∈ ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = 2 * Real.pi / 3}
                      : Finset (Fin N)) := by simpa using hki
  have hnγ_pos : 0 < nγ := Finset.card_pos.mpr ⟨i, hi_mem⟩
  
  
  
  
  
  
  
  
  
  have hcov : k = σ 0 ∨ k = σ 1 ∨ k = σ 2 := by
    have : Function.Surjective σ := σ.surjective
    obtain ⟨j, hj⟩ := this k
    fin_cases j <;> simp_all
  rcases hcov with rfl | rfl | rfl
  · 
    have hcorner : cornerAngle (D.target.pts (σ 0 + 1)) (D.target.pts (σ 0))
        (D.target.pts (σ 0 + 2)) = α := by
      show D.target.angleAt (σ 0) = α; rw [hα_eq]; push_cast; ring
    rw [hcorner] at hmeq
    obtain ⟨-, -, h3, -⟩ := f1_corner_single_tile hirr nα nβ nγ nπ (by push_cast at hmeq ⊢; linarith)
    omega
  · 
    have hcorner : cornerAngle (D.target.pts (σ 1 + 1)) (D.target.pts (σ 1))
        (D.target.pts (σ 1 + 2)) = Real.pi / 3 := by
      show D.target.angleAt (σ 1) = Real.pi / 3; rw [hπ3_eq]; push_cast; ring
    rw [hcorner] at hmeq
    obtain ⟨-, -, h3, -⟩ := f1_v2_corner_filling hirr nα nβ nγ nπ (by push_cast at hmeq ⊢; linarith)
    omega
  · 
    have hcorner : cornerAngle (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2))
        (D.target.pts (σ 2 + 2)) = 2 * Real.pi / 3 - α := by
      show D.target.angleAt (σ 2) = 2 * Real.pi / 3 - α; rw [h2π3α_eq]; push_cast; ring
    rw [hcorner] at hmeq
    have h3 := f1_v3_corner_filling hirr nα nβ nγ nπ (by push_cast at hmeq ⊢; linarith)
    omega

end Erdos634.Geometry
end PackMod_58_03

section PackMod_58_04
open scoped Classical

namespace Erdos634.Draft.R8F2Contradiction

open Erdos634.Geometry
open Erdos634.Row8Arith
open Erdos634.Draft.R8F2AreaFormula (F2_area_formula)
open Erdos634.Draft.R8CompositeArg (no_prime_F4_form)

private lemma c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hl := T.lawCos_perm σ
  rw [ha, hb, hc, hγ, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hl
  linarith

private lemma F2_factor_alpha {ν a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (a - b - c) * (c + a - b) = -(3 * ν * a * b) := by linear_combination -ν * hc2

private lemma F2_factor_beta {ν a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    -(ν * (a - b + c)) * (c + b - a) = -(3 * ν * a * b) := by linear_combination -ν * hc2

private lemma flux_eq_neg3ab {ν a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (c ^ 2 - a * (a + 2 * b) - b * (2 * a + b)) = -(3 * ν * a * b) := by
  linear_combination ν * hc2

private lemma f2_N_eq {N : ℕ} {a b c ν : ℝ} {δ z : ℤ}
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hNreal : (N : ℝ) = ν ^ 2 * (a + 2 * b) * (2 * a + b))
    (hδ : (δ : ℝ) = ν * (a - b)) (hz : (z : ℝ) = ν * c) :
    (N : ℤ) = 3 * z ^ 2 - δ ^ 2 := by
  have hR : (N : ℝ) = 3 * (z : ℝ) ^ 2 - (δ : ℝ) ^ 2 := by
    rw [hδ, hz, hNreal]; linear_combination -3 * ν ^ 2 * hc2
  exact_mod_cast hR

private lemma f2_delta_zero_False {N : ℕ} (hN : N.Prime) (hN3 : 3 < N)
    {z : ℤ} (hNeq : (N : ℤ) = 3 * z ^ 2) : False := by
  have h3 : (3 : ℤ) ∣ (N : ℤ) := ⟨z ^ 2, hNeq⟩
  have : 3 ∣ N := by exact_mod_cast h3
  rcases hN.eq_one_or_self_of_dvd 3 this with h | h <;> omega

private lemma toNat_pos_of_pos {k : ℤ} (hk : 0 < k) : 0 < k.toNat := by
  have h : 0 < (k.toNat : ℤ) := by rw [Int.toNat_of_nonneg hk.le]; exact hk
  exact_mod_cast h

private lemma toNat_cast_real {k : ℤ} (hk : 0 < k) : (k.toNat : ℝ) = (k : ℝ) := by
  have h : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
  exact_mod_cast h

private lemma f2_wQ_pos {N : ℕ} (hN : N.Prime)
    {a b ν : ℝ} (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hNreal : (N : ℝ) = ν ^ 2 * (a + 2 * b) * (2 * a + b))
    {δ : ℤ} (hδ : (δ : ℝ) = ν * (a - b)) (hδ_pos : 0 < δ)
    (w_q : ℚ) (hw : (w_q : ℝ) = ν * (a + b)) : False := by
  
  set y_q : ℚ := (w_q - (δ : ℚ)) / 2
  have hy_R : (y_q : ℝ) = ν * b := by
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    have : (y_q : ℝ) * 2 = ν * b * 2 := by
      push_cast [y_q]; field_simp; linarith [hw, hδ]
    linarith
  have hy_pos : 0 < y_q := by
    have : (0 : ℝ) < (y_q : ℝ) := by rw [hy_R]; exact mul_pos hν hb
    exact_mod_cast this
  
  have hdn_R : (δ.toNat : ℝ) = ν * (a - b) := by
    rw [toNat_cast_real hδ_pos]; exact hδ
  have hdn_pos : 0 < δ.toNat := toNat_pos_of_pos hδ_pos
  
  have hNq : (N : ℚ) = ((δ.toNat : ℚ) + 3 * y_q) * (2 * (δ.toNat : ℚ) + 3 * y_q) := by
    have hNR : (N : ℝ) = ((δ.toNat : ℝ) + 3 * (y_q : ℝ)) * (2 * (δ.toNat : ℝ) + 3 * (y_q : ℝ)) := by
      rw [hy_R, hdn_R, hNreal]; ring
    exact_mod_cast show ((N : ℚ) : ℝ) =
        (((δ.toNat : ℚ) + 3 * y_q) * (2 * (δ.toNat : ℚ) + 3 * y_q) : ℚ) by
      push_cast; linarith [hNR]
  exact no_prime_F4_form N hN δ.toNat hdn_pos (3 * y_q) (by positivity) hNq

private lemma f2_wQ_neg {N : ℕ} (hN : N.Prime)
    {a b ν : ℝ} (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hNreal : (N : ℝ) = ν ^ 2 * (a + 2 * b) * (2 * a + b))
    {δ : ℤ} (hδ : (δ : ℝ) = ν * (a - b)) (hδ_neg : δ < 0)
    (w_q : ℚ) (hw : (w_q : ℝ) = ν * (a + b)) : False := by
  
  set x_q : ℚ := (w_q + (δ : ℚ)) / 2
  have hx_R : (x_q : ℝ) = ν * a := by
    have : (x_q : ℝ) * 2 = ν * a * 2 := by push_cast [x_q]; field_simp; linarith [hw, hδ]
    linarith
  have hx_pos : 0 < x_q := by
    have : (0 : ℝ) < (x_q : ℝ) := by rw [hx_R]; exact mul_pos hν ha
    exact_mod_cast this
  set δ' := -δ
  have hδ'_pos : 0 < δ' := by omega
  have hd'n_pos : 0 < δ'.toNat := toNat_pos_of_pos hδ'_pos
  have hd'n_R : (δ'.toNat : ℝ) = ν * (b - a) := by
    rw [toNat_cast_real hδ'_pos]
    simp only [δ']; push_cast; linarith [hδ]
  have hNq : (N : ℚ) = ((δ'.toNat : ℚ) + 3 * x_q) * (2 * (δ'.toNat : ℚ) + 3 * x_q) := by
    have hNR : (N : ℝ) = ((δ'.toNat : ℝ) + 3 * (x_q : ℝ)) * (2 * (δ'.toNat : ℝ) + 3 * (x_q : ℝ)) := by
      rw [hx_R, hd'n_R, hNreal]; ring
    exact_mod_cast show ((N : ℚ) : ℝ) =
        (((δ'.toNat : ℚ) + 3 * x_q) * (2 * (δ'.toNat : ℚ) + 3 * x_q) : ℚ) by
      push_cast; linarith [hNR]
  exact no_prime_F4_form N hN δ'.toNat hd'n_pos (3 * x_q) (by positivity) hNq

private lemma f2_w_rational {N : ℕ} (D : CongruentDissection N) {α a b c ν : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F2Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    {δ : ℤ} (hδ : (δ : ℝ) = ν * (a - b)) (hδ0 : δ ≠ 0)
    {z : ℤ} (hz : (z : ℝ) = ν * c) :
    ∃ w_q : ℚ, (w_q : ℝ) = ν * (a + b) := by
  obtain ⟨σ_m, -, hm_a, -, hm_b, -, hm_c⟩ := hm
  obtain ⟨-, hgrid⟩ := ht
  obtain ⟨τ, -, ht0, -, ht1, -, -⟩ := hgrid
  
  have hc2_nuv : (ν * a) ^ 2 + (ν * a) * (ν * b) + (ν * b) ^ 2 = (z : ℝ) ^ 2 := by
    rw [hz]; linear_combination -ν ^ 2 * hc2
  
  have hδ_uv : (δ : ℝ) = ν * a - ν * b := by linarith [hδ]
  rcases lt_or_gt_of_ne (show (δ : ℝ) ≠ 0 by exact_mod_cast hδ0) with hδ_neg | hδ_pos
  · 
    obtain ⟨na, nb, nc, hwalk⟩ := D.side_word σ_m hm_a hm_b hm_c (τ 0)
    have hwalkR : (na : ℝ) * a + nb * b + nc * c = ν * (a * (a + 2 * b)) :=
      hwalk.symm.trans ht0
    
    have h5 : (na : ℝ) * (ν * a) + nb * (ν * b) + nc * (z : ℝ) =
        (ν * a) * (ν * a + 2 * (ν * b)) := by
      rw [hz]; linear_combination ν * hwalkR
    
    have hW_eq : ((na : ℝ) + nb - (δ : ℝ)) * (ν * (a + b)) =
        2 * (z : ℝ) ^ 2 - (δ : ℝ) ^ 2 - ((na : ℝ) - nb) * (δ : ℝ) - 2 * nc * (z : ℝ) := by
      rw [show ν * (a + b) = ν * a + ν * b from by ring, hδ_uv]
      linear_combination 2 * h5 + 2 * hc2_nuv
    have hδ_neg_int : δ < 0 := by exact_mod_cast hδ_neg
    have hden_pos : (0 : ℤ) < (na : ℤ) + nb - δ := by
      have h1 : (0 : ℤ) ≤ (na : ℤ) := Int.natCast_nonneg na
      have h2 : (0 : ℤ) ≤ (nb : ℤ) := Int.natCast_nonneg nb
      omega
    set num_z : ℤ := 2 * z ^ 2 - δ ^ 2 - ((na : ℤ) - nb) * δ - 2 * nc * z
    set den_z : ℤ := (na : ℤ) + nb - δ
    refine ⟨(num_z : ℚ) / (den_z : ℚ), ?_⟩
    have hden_ne_r : (den_z : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hW' : (den_z : ℝ) * (ν * (a + b)) = (num_z : ℝ) := by
      simp only [den_z, num_z]; push_cast; linarith [hW_eq]
    simp only [Rat.cast_div, Rat.cast_intCast]
    rw [div_eq_iff hden_ne_r]; linear_combination -hW'
  · 
    obtain ⟨na, nb, nc, hwalk⟩ := D.side_word σ_m hm_a hm_b hm_c (τ 1)
    have hwalkR : (na : ℝ) * a + nb * b + nc * c = ν * (b * (2 * a + b)) :=
      hwalk.symm.trans ht1
    have h5 : (na : ℝ) * (ν * a) + nb * (ν * b) + nc * (z : ℝ) =
        (ν * b) * (2 * (ν * a) + (ν * b)) := by
      rw [hz]; linear_combination ν * hwalkR
    
    have hW_eq : ((na : ℝ) + nb + (δ : ℝ)) * (ν * (a + b)) =
        2 * (z : ℝ) ^ 2 - (δ : ℝ) ^ 2 - ((na : ℝ) - nb) * (δ : ℝ) - 2 * nc * (z : ℝ) := by
      rw [show ν * (a + b) = ν * a + ν * b from by ring, hδ_uv]
      linear_combination 2 * h5 + 2 * hc2_nuv
    have hδ_pos_int : (0 : ℤ) < δ := by exact_mod_cast hδ_pos
    have hden_pos : (0 : ℤ) < (na : ℤ) + nb + δ := by
      have h1 : (0 : ℤ) ≤ (na : ℤ) := Int.natCast_nonneg na
      have h2 : (0 : ℤ) ≤ (nb : ℤ) := Int.natCast_nonneg nb
      omega
    set num_z : ℤ := 2 * z ^ 2 - δ ^ 2 - ((na : ℤ) - nb) * δ - 2 * nc * z
    set den_z : ℤ := (na : ℤ) + nb + δ
    refine ⟨(num_z : ℚ) / (den_z : ℚ), ?_⟩
    have hden_ne_r : (den_z : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hW' : (den_z : ℝ) * (ν * (a + b)) = (num_z : ℝ) := by
      simp only [den_z, num_z]; push_cast; linarith [hW_eq]
    simp only [Rat.cast_div, Rat.cast_intCast]
    rw [div_eq_iff hden_ne_r]; linear_combination -hW'

private lemma f2_core {N : ℕ} (D : CongruentDissection N) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F2Data α a b c ν)
    (hN : N.Prime)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hNreal : (N : ℝ) = ν ^ 2 * (a + 2 * b) * (2 * a + b))
    (δ : ℤ) (hδ : (δ : ℝ) = ν * (a - b))
    (z : ℤ) (hz : (z : ℝ) = ν * c) : False := by
  by_cases hδ0 : δ = 0
  · 
    have hab : a = b := by
      have h0 : (δ : ℝ) = 0 := by exact_mod_cast hδ0
      have heq : ν * (a - b) = 0 := by linarith [hδ, h0]
      have := mul_eq_zero.mp heq
      rcases this with h | h
      · exact absurd h hν.ne'
      · linarith
    obtain ⟨σ, hA, hoA, hB, hoB, -, -⟩ := hm
    have hσ01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have hopeq : D.model.oppLen (σ 0) = D.model.oppLen (σ 1) := by rw [hoA, hoB, hab]
    have hangle_eq := Erdos634.Draft.ISUMain.angleAt_eq_of_oppLen_eq D.model (σ 0) (σ 1) hσ01 hopeq
    rw [hA, hB] at hangle_eq
    have hα6 : α = Real.pi / 6 := by linarith
    exact hα ⟨1/6, by rw [hα6]; push_cast; ring⟩
  · obtain ⟨w_q, hw⟩ := f2_w_rational D hm ht ha hb hν hc2 hδ hδ0 hz
    rcases lt_trichotomy δ 0 with hn | h0 | hp
    · exact f2_wQ_neg hN ha hb hν hNreal hδ hn w_q hw
    · exact absurd h0 hδ0
    · exact f2_wQ_pos hN ha hb hν hNreal hδ hp w_q hw

theorem f2_prime_contradiction {N : ℕ} (D : CongruentDissection N)
    {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F2Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hN : N.Prime) (hN3 : 3 < N) : False := by
  obtain ⟨-, hc0, -, -⟩ := cos_alpha_of_TwoPiThree D.model hm
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := c_sq D.model hm
  have hNreal : (N : ℝ) = ν ^ 2 * (a + 2 * b) * (2 * a + b) :=
    F2_area_formula D hm ht ha hb hν
  obtain ⟨Mα, Mβ, hpar_α, hpar_β, hflux_α, hflux_β⟩ := Paper.cor_int D hα hm
  have hW_α := Row8.lemmaW_F2_alpha D.target hα ht
  have hW_β := Row8.lemmaW_F2_beta D.target hα ht
  have hdiv_α : 0 < c + a - b := divisor_alpha_pos hc2 ha hb hc0
  have hdiv_β : 0 < c + b - a := divisor_beta_pos hc2 ha hb hc0
  
  set V : ℝ := ν * (c ^ 2 - a * (a + 2 * b) - b * (2 * a + b))
  have hV : V = -(3 * ν * a * b) := flux_eq_neg3ab hc2
  have hfact_α : ν * (a - b - c) * (c + a - b) = V := by rw [hV]; exact F2_factor_alpha hc2
  have hfact_β : -(ν * (a - b + c)) * (c + b - a) = V := by rw [hV]; exact F2_factor_beta hc2
  
  have hN_odd : ¬ (2 : ℤ) ∣ (N : ℤ) := by
    intro hdvd
    have : N = 2 := (hN.eq_one_or_self_of_dvd 2 (by exact_mod_cast hdvd) |>.resolve_left
      (by omega)).symm
    omega
  
  have hMα_odd : ¬ (2 : ℤ) ∣ Mα := fun h => hN_odd (by
    have := Int.dvd_sub hpar_α h; simp at this; exact this)
  have hMβ_odd : ¬ (2 : ℤ) ∣ Mβ := fun h => hN_odd (by
    have := Int.dvd_sub hpar_β h; simp at this; exact this)
  
  have hsum_even : (2 : ℤ) ∣ Mα + Mβ := by omega
  have hdiff_even : (2 : ℤ) ∣ Mα - Mβ := by omega
  obtain ⟨d, hd⟩ := hdiff_even  
  obtain ⟨s, hs⟩ := hsum_even   
  
  rcases hW_α with hα_pos | hα_neg <;> rcases hW_β with hβ_pos | hβ_neg
  · 
    
    have hMα_eq : (Mα : ℝ) * (c + a - b) = ν * (a - b - c) * (c + a - b) := by
      have hV : (Mα : ℝ) * (c + a - b) = V := hflux_α.symm.trans hα_pos
      linarith [hfact_α]
    have hMβ_eq : (Mβ : ℝ) * (c + b - a) = -(ν * (a - b + c)) * (c + b - a) := by
      have hV : (Mβ : ℝ) * (c + b - a) = V := hflux_β.symm.trans hβ_pos
      linarith [hfact_β]
    have hMα_val : (Mα : ℝ) = ν * (a - b - c) := mul_right_cancel₀ hdiv_α.ne' hMα_eq
    have hMβ_val : (Mβ : ℝ) = -(ν * (a - b + c)) := mul_right_cancel₀ hdiv_β.ne' hMβ_eq
    
    have h2d : (d : ℝ) = ν * (a - b) := by
      have : (Mα - Mβ : ℝ) = 2 * d := by exact_mod_cast hd
      rw [hMα_val, hMβ_val] at this; linarith
    have h2s : (-s : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      rw [hMα_val, hMβ_val] at this; push_cast; linarith
    exact f2_core D hα hm ht hN ha hb hν hc2 hNreal d h2d (-s) (by push_cast; linarith [h2s])
  · 
    
    have hMα_eq : (Mα : ℝ) * (c + a - b) = ν * (a - b - c) * (c + a - b) := by
      have hV : (Mα : ℝ) * (c + a - b) = V := hflux_α.symm.trans hα_pos
      linarith [hfact_α]
    have hMβ_neg_eq : (Mβ : ℝ) * (c + b - a) = ν * (a - b + c) * (c + b - a) := by
      have hMβV : (Mβ : ℝ) * (c + b - a) = -V := hflux_β.symm.trans hβ_neg
      have hfact : ν * (a - b + c) * (c + b - a) = -V := by linarith [hfact_β]
      linarith [hMβV, hfact]
    have hMα_val : (Mα : ℝ) = ν * (a - b - c) := mul_right_cancel₀ hdiv_α.ne' hMα_eq
    have hMβ_val : (Mβ : ℝ) = ν * (a - b + c) := mul_right_cancel₀ hdiv_β.ne' hMβ_neg_eq
    
    have h2d : (-d : ℝ) = ν * c := by
      have : (Mα - Mβ : ℝ) = 2 * d := by exact_mod_cast hd
      rw [hMα_val, hMβ_val] at this; push_cast; linarith
    have h2s : (s : ℝ) = ν * (a - b) := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      rw [hMα_val, hMβ_val] at this; linarith
    exact f2_core D hα hm ht hN ha hb hν hc2 hNreal s h2s (-d) (by push_cast; linarith [h2d])
  · 
    
    have hMα_neg_eq : (Mα : ℝ) * (c + a - b) = -(ν * (a - b - c)) * (c + a - b) := by
      have hMαV : (Mα : ℝ) * (c + a - b) = -V := hflux_α.symm.trans hα_neg
      have hfact : -(ν * (a - b - c)) * (c + a - b) = -V := by linarith [hfact_α]
      linarith [hMαV, hfact]
    have hMβ_eq : (Mβ : ℝ) * (c + b - a) = -(ν * (a - b + c)) * (c + b - a) := by
      have hV : (Mβ : ℝ) * (c + b - a) = V := hflux_β.symm.trans hβ_pos
      linarith [hfact_β]
    have hMα_val : (Mα : ℝ) = -(ν * (a - b - c)) := mul_right_cancel₀ hdiv_α.ne' hMα_neg_eq
    have hMβ_val : (Mβ : ℝ) = -(ν * (a - b + c)) := mul_right_cancel₀ hdiv_β.ne' hMβ_eq
    
    have h2d : (d : ℝ) = ν * c := by
      have : (Mα - Mβ : ℝ) = 2 * d := by exact_mod_cast hd
      rw [hMα_val, hMβ_val] at this; linarith
    have h2s : (-s : ℝ) = ν * (a - b) := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      rw [hMα_val, hMβ_val] at this; push_cast; linarith
    exact f2_core D hα hm ht hN ha hb hν hc2 hNreal (-s) (by push_cast; linarith [h2s]) d h2d
  · 
    
    have hMα_neg_eq : (Mα : ℝ) * (c + a - b) = -(ν * (a - b - c)) * (c + a - b) := by
      have hMαV : (Mα : ℝ) * (c + a - b) = -V := hflux_α.symm.trans hα_neg
      have hfact : -(ν * (a - b - c)) * (c + a - b) = -V := by linarith [hfact_α]
      linarith [hMαV, hfact]
    have hMβ_neg_eq : (Mβ : ℝ) * (c + b - a) = ν * (a - b + c) * (c + b - a) := by
      have hMβV : (Mβ : ℝ) * (c + b - a) = -V := hflux_β.symm.trans hβ_neg
      have hfact : ν * (a - b + c) * (c + b - a) = -V := by linarith [hfact_β]
      linarith [hMβV, hfact]
    have hMα_val : (Mα : ℝ) = -(ν * (a - b - c)) := mul_right_cancel₀ hdiv_α.ne' hMα_neg_eq
    have hMβ_val : (Mβ : ℝ) = ν * (a - b + c) := mul_right_cancel₀ hdiv_β.ne' hMβ_neg_eq
    
    have h2d : (-d : ℝ) = ν * (a - b) := by
      have : (Mα - Mβ : ℝ) = 2 * d := by exact_mod_cast hd
      rw [hMα_val, hMβ_val] at this; push_cast; linarith
    have h2s : (s : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      rw [hMα_val, hMβ_val] at this; linarith
    exact f2_core D hα hm ht hN ha hb hν hc2 hNreal (-d) (by push_cast; linarith [h2d]) s h2s

theorem f2_any_prime_contradiction {N : ℕ} (D : CongruentDissection N)
    {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F2Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hN : N.Prime) (hN2 : N ≠ 2) : False := by
  by_cases hN3 : 3 < N
  · exact f2_prime_contradiction D hα hm ht ha hb hν hN hN3
  · 
    have hN3eq : N = 3 := by have h2 : 2 ≤ N := hN.two_le; omega
    subst hN3eq
    
    obtain ⟨-, hc0, -, -⟩ := cos_alpha_of_TwoPiThree D.model hm
    have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := c_sq D.model hm
    have hNreal : (3 : ℝ) = ν ^ 2 * (a + 2 * b) * (2 * a + b) :=
      F2_area_formula D hm ht ha hb hν
    obtain ⟨Mα, Mβ, hpar_α, hpar_β, hflux_α, hflux_β⟩ := Paper.cor_int D hα hm
    have hW_α := Row8.lemmaW_F2_alpha D.target hα ht
    have hW_β := Row8.lemmaW_F2_beta D.target hα ht
    have hdiv_α : 0 < c + a - b := divisor_alpha_pos hc2 ha hb hc0
    have hdiv_β : 0 < c + b - a := divisor_beta_pos hc2 ha hb hc0
    set V : ℝ := ν * (c ^ 2 - a * (a + 2 * b) - b * (2 * a + b))
    have hV : V = -(3 * ν * a * b) := flux_eq_neg3ab hc2
    have hfact_α : ν * (a - b - c) * (c + a - b) = V := by rw [hV]; exact F2_factor_alpha hc2
    have hfact_β : -(ν * (a - b + c)) * (c + b - a) = V := by rw [hV]; exact F2_factor_beta hc2
    have hN_odd : ¬ (2 : ℤ) ∣ (3 : ℤ) := by decide
    have hMα_odd : ¬ (2 : ℤ) ∣ Mα := fun h => hN_odd (by
      have := Int.dvd_sub hpar_α h; simp at this)
    have hMβ_odd : ¬ (2 : ℤ) ∣ Mβ := fun h => hN_odd (by
      have := Int.dvd_sub hpar_β h; simp at this)
    have hsum_even : (2 : ℤ) ∣ Mα + Mβ := by omega
    have hdiff_even : (2 : ℤ) ∣ Mα - Mβ := by omega
    obtain ⟨d, hd⟩ := hdiff_even
    obtain ⟨s, hs⟩ := hsum_even
    have hN3p : (3 : ℕ).Prime := by decide
    rcases hW_α with hα_pos | hα_neg <;> rcases hW_β with hβ_pos | hβ_neg
    · have hMα_val : (Mα : ℝ) = ν * (a - b - c) :=
        mul_right_cancel₀ hdiv_α.ne' (by linarith [hflux_α.symm.trans hα_pos, hfact_α])
      have hMβ_val : (Mβ : ℝ) = -(ν * (a - b + c)) :=
        mul_right_cancel₀ hdiv_β.ne' (by linarith [hflux_β.symm.trans hβ_pos, hfact_β])
      have h2d : (d : ℝ) = ν * (a - b) := by
        have : (Mα - Mβ : ℝ) = 2 * d := by exact_mod_cast hd
        rw [hMα_val, hMβ_val] at this; linarith
      have h2s : (-s : ℝ) = ν * c := by
        have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
        rw [hMα_val, hMβ_val] at this; push_cast; linarith
      exact f2_core D hα hm ht hN3p ha hb hν hc2
        hNreal d h2d (-s) (by push_cast; linarith [h2s])
    · have hMα_val : (Mα : ℝ) = ν * (a - b - c) :=
        mul_right_cancel₀ hdiv_α.ne' (by linarith [hflux_α.symm.trans hα_pos, hfact_α])
      have hMβ_val : (Mβ : ℝ) = ν * (a - b + c) :=
        mul_right_cancel₀ hdiv_β.ne' (by
          have hV' : (Mβ : ℝ) * (c + b - a) = -V := hflux_β.symm.trans hβ_neg
          have : ν * (a - b + c) * (c + b - a) = -V := by linarith [hfact_β]
          linarith [hV', this])
      have h2d : (-d : ℝ) = ν * c := by
        have : (Mα - Mβ : ℝ) = 2 * d := by exact_mod_cast hd
        rw [hMα_val, hMβ_val] at this; push_cast; linarith
      have h2s : (s : ℝ) = ν * (a - b) := by
        have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
        rw [hMα_val, hMβ_val] at this; linarith
      exact f2_core D hα hm ht hN3p ha hb hν hc2
        hNreal s h2s (-d) (by push_cast; linarith [h2d])
    · have hMα_val : (Mα : ℝ) = -(ν * (a - b - c)) :=
        mul_right_cancel₀ hdiv_α.ne' (by
          have hV' : (Mα : ℝ) * (c + a - b) = -V := hflux_α.symm.trans hα_neg
          have : -(ν * (a - b - c)) * (c + a - b) = -V := by linarith [hfact_α]
          linarith [hV', this])
      have hMβ_val : (Mβ : ℝ) = -(ν * (a - b + c)) :=
        mul_right_cancel₀ hdiv_β.ne' (by linarith [hflux_β.symm.trans hβ_pos, hfact_β])
      have h2d : (d : ℝ) = ν * c := by
        have : (Mα - Mβ : ℝ) = 2 * d := by exact_mod_cast hd
        rw [hMα_val, hMβ_val] at this; linarith
      have h2s : (-s : ℝ) = ν * (a - b) := by
        have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
        rw [hMα_val, hMβ_val] at this; push_cast; linarith
      exact f2_core D hα hm ht hN3p ha hb hν hc2
        hNreal (-s) (by push_cast; linarith [h2s]) d h2d
    · have hMα_val : (Mα : ℝ) = -(ν * (a - b - c)) :=
        mul_right_cancel₀ hdiv_α.ne' (by
          have hV' : (Mα : ℝ) * (c + a - b) = -V := hflux_α.symm.trans hα_neg
          have : -(ν * (a - b - c)) * (c + a - b) = -V := by linarith [hfact_α]
          linarith [hV', this])
      have hMβ_val : (Mβ : ℝ) = ν * (a - b + c) :=
        mul_right_cancel₀ hdiv_β.ne' (by
          have hV' : (Mβ : ℝ) * (c + b - a) = -V := hflux_β.symm.trans hβ_neg
          have : ν * (a - b + c) * (c + b - a) = -V := by linarith [hfact_β]
          linarith [hV', this])
      have h2d : (-d : ℝ) = ν * (a - b) := by
        have : (Mα - Mβ : ℝ) = 2 * d := by exact_mod_cast hd
        rw [hMα_val, hMβ_val] at this; push_cast; linarith
      have h2s : (s : ℝ) = ν * c := by
        have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
        rw [hMα_val, hMβ_val] at this; linarith
      exact f2_core D hα hm ht hN3p ha hb hν hc2
        hNreal (-d) (by push_cast; linarith [h2d]) s h2s

end Erdos634.Draft.R8F2Contradiction
end PackMod_58_04

section PackMod_58_05
open scoped Classical
open Erdos634.Draft.TheoremPConditional

namespace Erdos634.Geometry

private instance : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩

theorem f1_k2_contradiction {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ)
    
    (i : Fin N) (X : Plane)
    (hγ : (D.tile i).localAngle X = 2 * Real.pi / 3)
    
    (j₁ j₂ : Fin 3) (hj : j₁ ≠ j₂)
    (hX1 : X ∈ D.target.edge j₁)
    (hX2 : X ∈ D.target.edge j₂) :
    False := by
  
  
  
  have hno := f1_no_gamma_at_corners D hirr hm hF1
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all (config := { decide := true }) <;>
  { first
    | { 
        have hX := tri_adjacent_edges_inter_vertex D.target _ hX1 hX2
        exact hno _ i (hX ▸ hγ) }
    | { 
        have hX := tri_adjacent_edges_inter_vertex D.target _ hX2 hX1
        exact hno _ i (hX ▸ hγ) } }

end Erdos634.Geometry
end PackMod_58_05

section PackMod_58_06
open scoped Classical

namespace Erdos634.Draft.R8F2to4Bridge

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional
open A1Field (sin_angle_pos)

private lemma key_sin_F2 (α : ℝ) :
    Real.sin α + 2 * Real.sin (Real.pi / 3 - α) =
    2 * Real.sin (Real.pi / 3) * Real.cos α := by
  rw [Real.sin_sub (Real.pi / 3) α, Real.cos_pi_div_three]; ring

private lemma key_sin_F2b (α : ℝ) :
    Real.sin (Real.pi / 3 - α) + 2 * Real.sin α =
    2 * Real.sin (Real.pi / 3) * Real.cos (Real.pi / 3 - α) := by
  rw [Real.sin_sub (Real.pi / 3) α, Real.cos_sub (Real.pi / 3) α, Real.cos_pi_div_three]
  have h_s3_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num : (3 : ℝ) ≥ 0)]; norm_num
  linear_combination -2 * Real.sin α * h_s3_sq

private lemma sin_two_pi3_eq (α : ℝ) :
    Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
  rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]

theorem f2_data_of_shape {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : TgtAngles D (2 * α) (2 * (Real.pi / 3 - α)) (α + (Real.pi / 3 - α))) :
    ∃ ν > 0, D.target.F2Data α a b c ν := by
  
  have htN : TgtAngles D (2 * α) (2 * (Real.pi / 3 - α)) (Real.pi / 3) := by
    obtain ⟨σt, h0, h1, h2⟩ := ht; exact ⟨σt, h0, h1, by linarith⟩
  
  obtain ⟨_, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨σm, hα0m, ham, hβ1m, hbm, hγ2m, hcm⟩ := hm
  obtain ⟨σ, ht0, ht1, ht2⟩ := htN
  
  have hm02 := D.model.lawSin (σm 0) (σm 2)
  rw [hα0m, hγ2m, ham, hcm] at hm02
  have hm02' : Real.sin α * c = Real.sin (Real.pi / 3) * a := by
    rwa [sin_two_pi3_eq α] at hm02
  
  have hm12 := D.model.lawSin (σm 1) (σm 2)
  rw [hβ1m, hγ2m, hbm, hcm] at hm12
  have hm12' : Real.sin (Real.pi / 3 - α) * c = Real.sin (Real.pi / 3) * b := by
    rwa [sin_two_pi3_eq α] at hm12
  
  have hsin_π3 : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  
  have hoppL2_pos : 0 < D.target.oppLen (σ 2) := D.target.oppLen_pos (σ 2)
  refine ⟨D.target.oppLen (σ 2) / c ^ 2, by positivity, by positivity, ?_⟩
  
  have ha_sq : Real.sin α ^ 2 * c ^ 2 = Real.sin (Real.pi / 3) ^ 2 * a ^ 2 := by
    linear_combination (Real.sin α * c + Real.sin (Real.pi / 3) * a) * hm02'
  have hab : Real.sin α * Real.sin (Real.pi / 3 - α) * c ^ 2 =
      Real.sin (Real.pi / 3) ^ 2 * (a * b) := by
    linear_combination Real.sin (Real.pi / 3 - α) * c * hm02' +
      Real.sin (Real.pi / 3) * a * hm12'
  have hb_sq : Real.sin (Real.pi / 3 - α) ^ 2 * c ^ 2 =
      Real.sin (Real.pi / 3) ^ 2 * b ^ 2 := by
    linear_combination (Real.sin (Real.pi / 3 - α) * c + Real.sin (Real.pi / 3) * b) * hm12'
  
  have hmul : 2 * Real.sin (Real.pi / 3) * Real.sin α * Real.cos α * c ^ 2 =
      Real.sin (Real.pi / 3) ^ 2 * (a * (a + 2 * b)) := by
    linear_combination (-c ^ 2 * Real.sin α) * key_sin_F2 α + ha_sq + 2 * hab
  have hmain0 : Real.sin (Real.pi / 3) * (a * (a + 2 * b)) =
      2 * Real.sin α * Real.cos α * c ^ 2 :=
    mul_left_cancel₀ hsin_π3.ne'
      (show Real.sin (Real.pi / 3) * (Real.sin (Real.pi / 3) * (a * (a + 2 * b))) =
          Real.sin (Real.pi / 3) * (2 * Real.sin α * Real.cos α * c ^ 2) by
        linear_combination -hmul)
  
  have hmul_b : 2 * Real.sin (Real.pi / 3) * Real.sin (Real.pi / 3 - α) *
      Real.cos (Real.pi / 3 - α) * c ^ 2 =
      Real.sin (Real.pi / 3) ^ 2 * (b * (2 * a + b)) := by
    linear_combination (-c ^ 2 * Real.sin (Real.pi / 3 - α)) * key_sin_F2b α + hb_sq + 2 * hab
  have hmain1 : Real.sin (Real.pi / 3) * (b * (2 * a + b)) =
      2 * Real.sin (Real.pi / 3 - α) * Real.cos (Real.pi / 3 - α) * c ^ 2 :=
    mul_left_cancel₀ hsin_π3.ne'
      (show Real.sin (Real.pi / 3) * (Real.sin (Real.pi / 3) * (b * (2 * a + b))) =
          Real.sin (Real.pi / 3) * (2 * Real.sin (Real.pi / 3 - α) *
            Real.cos (Real.pi / 3 - α) * c ^ 2) by
        linear_combination -hmul_b)
  
  have ht02 := D.target.lawSin (σ 0) (σ 2)
  rw [ht0, ht2] at ht02
  have ht02' : 2 * Real.sin α * Real.cos α * D.target.oppLen (σ 2) =
      Real.sin (Real.pi / 3) * D.target.oppLen (σ 0) := by
    rwa [Real.sin_two_mul] at ht02
  have ht12 := D.target.lawSin (σ 1) (σ 2)
  rw [ht1, ht2] at ht12
  have ht12' : 2 * Real.sin (Real.pi / 3 - α) * Real.cos (Real.pi / 3 - α) *
      D.target.oppLen (σ 2) = Real.sin (Real.pi / 3) * D.target.oppLen (σ 1) := by
    rwa [Real.sin_two_mul] at ht12
  
  have hkey0 : D.target.oppLen (σ 0) * c ^ 2 =
      D.target.oppLen (σ 2) * (a * (a + 2 * b)) :=
    mul_left_cancel₀ hsin_π3.ne' (by
      have h1 : Real.sin (Real.pi / 3) * (D.target.oppLen (σ 0) * c ^ 2) =
          2 * Real.sin α * Real.cos α * c ^ 2 * D.target.oppLen (σ 2) := by
        linear_combination -c ^ 2 * ht02'
      have h2 : Real.sin (Real.pi / 3) * (D.target.oppLen (σ 2) * (a * (a + 2 * b))) =
          2 * Real.sin α * Real.cos α * c ^ 2 * D.target.oppLen (σ 2) := by
        linear_combination D.target.oppLen (σ 2) * hmain0
      linarith)
  have hside0 : D.target.oppLen (σ 0) = D.target.oppLen (σ 2) / c ^ 2 * (a * (a + 2 * b)) := by
    field_simp [show c ^ 2 ≠ 0 from by positivity]; linarith [hkey0]
  
  have hkey1 : D.target.oppLen (σ 1) * c ^ 2 =
      D.target.oppLen (σ 2) * (b * (2 * a + b)) :=
    mul_left_cancel₀ hsin_π3.ne' (by
      have h1 : Real.sin (Real.pi / 3) * (D.target.oppLen (σ 1) * c ^ 2) =
          2 * Real.sin (Real.pi / 3 - α) * Real.cos (Real.pi / 3 - α) * c ^ 2 *
            D.target.oppLen (σ 2) := by
        linear_combination -c ^ 2 * ht12'
      have h2 : Real.sin (Real.pi / 3) * (D.target.oppLen (σ 2) * (b * (2 * a + b))) =
          2 * Real.sin (Real.pi / 3 - α) * Real.cos (Real.pi / 3 - α) * c ^ 2 *
            D.target.oppLen (σ 2) := by
        linear_combination D.target.oppLen (σ 2) * hmain1
      linarith)
  have hside1 : D.target.oppLen (σ 1) = D.target.oppLen (σ 2) / c ^ 2 * (b * (2 * a + b)) := by
    field_simp [show c ^ 2 ≠ 0 from by positivity]; linarith [hkey1]
  
  have hside2 : D.target.oppLen (σ 2) = D.target.oppLen (σ 2) / c ^ 2 * c ^ 2 :=
    (div_mul_cancel₀ _ (show c ^ 2 ≠ 0 from by positivity)).symm
  
  exact ⟨σ,
    by rw [ht0]; push_cast; ring,
    hside0,
    by rw [ht1]; push_cast; ring,
    hside1,
    by rw [ht2]; push_cast; ring,
    hside2⟩

private lemma key_sin_F3 (α a b c : ℝ)
    (ha_sq : Real.sin α ^ 2 * c ^ 2 = Real.sin (Real.pi / 3) ^ 2 * a ^ 2)
    (h_s3_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    Real.sin (3 * (Real.pi / 3 - α)) * c ^ 2 = 3 * Real.sin α * b * (a + b) := by
  have hstep : Real.sin (3 * (Real.pi / 3 - α)) = 3 * Real.sin α - 4 * Real.sin α ^ 3 := by
    rw [show 3 * (Real.pi / 3 - α) = Real.pi - 3 * α by ring, Real.sin_pi_sub, Real.sin_three_mul]
  rw [hstep]
  linear_combination 3 * Real.sin α * hc2 + (-4 * Real.sin α) * ha_sq +
    (-4 * Real.sin α * a ^ 2) * h_s3_sq

theorem f3_data_of_shape {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : TgtAngles D α (2 * α) (3 * (Real.pi / 3 - α))) :
    ∃ ν > 0, D.target.F3Data α a b c ν := by
  obtain ⟨hcos, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨σm, hα0m, ham, hβ1m, hbm, hγ2m, hcm⟩ := hm
  obtain ⟨σ, ht0, ht1, ht2⟩ := ht
  have hm02 := D.model.lawSin (σm 0) (σm 2)
  rw [hα0m, hγ2m, ham, hcm] at hm02
  have hm02' : Real.sin α * c = Real.sin (Real.pi / 3) * a := by
    rwa [sin_two_pi3_eq α] at hm02
  have hsin_π3 : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_α : 0 < Real.sin α := by apply pos_of_mul_pos_left (b := c) _ hc0.le; rw [hm02']; exact mul_pos hsin_π3 ha0
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
    have hlc := D.model.lawCos_perm σm
    rw [ham, hbm, hcm, hγ2m,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
    linarith
  have ha_sq : Real.sin α ^ 2 * c ^ 2 = Real.sin (Real.pi / 3) ^ 2 * a ^ 2 := by
    linear_combination (Real.sin α * c + Real.sin (Real.pi / 3) * a) * hm02'
  have h_s3_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num : (3 : ℝ) ≥ 0)]; norm_num
  have hcos' : 2 * Real.cos α * c = a + 2 * b := by
    have hcos2 := hcos
    field_simp [show (2 : ℝ) * c ≠ 0 from by positivity] at hcos2; linarith
  have hoppL0_pos : 0 < D.target.oppLen (σ 0) := D.target.oppLen_pos (σ 0)
  refine ⟨D.target.oppLen (σ 0) / c ^ 2, by positivity, by positivity, ?_⟩
  have hside0 : D.target.oppLen (σ 0) = D.target.oppLen (σ 0) / c ^ 2 * c ^ 2 :=
    (div_mul_cancel₀ _ (show c ^ 2 ≠ 0 from by positivity)).symm
  
  have ht01 := D.target.lawSin (σ 0) (σ 1)
  rw [ht0, ht1, Real.sin_two_mul] at ht01
  have hkey1 : D.target.oppLen (σ 1) * c = D.target.oppLen (σ 0) * (a + 2 * b) :=
    mul_left_cancel₀ hsin_α.ne' (by
      linear_combination c * ht01 + Real.sin α * D.target.oppLen (σ 0) * hcos')
  have hside1 : D.target.oppLen (σ 1) = D.target.oppLen (σ 0) / c ^ 2 * (c * (a + 2 * b)) := by
    have h : D.target.oppLen (σ 1) * c ^ 2 = D.target.oppLen (σ 0) * (c * (a + 2 * b)) := by
      linear_combination c * hkey1
    field_simp [show c ^ 2 ≠ 0 from by positivity]; linarith [h]
  
  have ht02 := D.target.lawSin (σ 0) (σ 2)
  rw [ht0, ht2] at ht02
  have hkeysin := key_sin_F3 α a b c ha_sq h_s3_sq hc2
  have hkey2 : D.target.oppLen (σ 2) * c ^ 2 =
      D.target.oppLen (σ 0) * (3 * b * (a + b)) :=
    mul_left_cancel₀ hsin_α.ne' (by
      have h1 : Real.sin α * (D.target.oppLen (σ 2) * c ^ 2) =
          Real.sin (3 * (Real.pi / 3 - α)) * D.target.oppLen (σ 0) * c ^ 2 := by
        linear_combination c ^ 2 * ht02
      have h2 : Real.sin (3 * (Real.pi / 3 - α)) * D.target.oppLen (σ 0) * c ^ 2 =
          Real.sin α * (D.target.oppLen (σ 0) * (3 * b * (a + b))) := by
        linear_combination D.target.oppLen (σ 0) * hkeysin
      linarith)
  have hside2 : D.target.oppLen (σ 2) = D.target.oppLen (σ 0) / c ^ 2 * (3 * b * (a + b)) := by
    field_simp [show c ^ 2 ≠ 0 from by positivity]; linarith [hkey2]
  exact ⟨σ,
    by rw [ht0]; push_cast; ring,
    hside0,
    by rw [ht1]; push_cast; ring,
    hside1,
    by rw [ht2]; push_cast; ring,
    by linarith [hside2]⟩

theorem f3prime_data_of_shape {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : TgtAngles D (Real.pi / 3 - α) (2 * (Real.pi / 3 - α)) (3 * α)) :
    ∃ ν > 0, D.target.F3PrimeData α a b c ν := by
  obtain ⟨hcos, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨σm, hα0m, ham, hβ1m, hbm, hγ2m, hcm⟩ := hm
  obtain ⟨σ, ht0, ht1, ht2⟩ := ht
  
  have hm12 := D.model.lawSin (σm 1) (σm 2)
  rw [hβ1m, hγ2m, hbm, hcm] at hm12
  have hm12' : Real.sin (Real.pi / 3 - α) * c = Real.sin (Real.pi / 3) * b := by
    rwa [sin_two_pi3_eq (Real.pi / 3 - α)] at hm12
  
  have hm02 := D.model.lawSin (σm 0) (σm 2)
  rw [hα0m, hγ2m, ham, hcm] at hm02
  have hm02' : Real.sin α * c = Real.sin (Real.pi / 3) * a := by
    rwa [sin_two_pi3_eq α] at hm02
  have hsin_π3 : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_β : 0 < Real.sin (Real.pi / 3 - α) := by apply pos_of_mul_pos_left (b := c) _ hc0.le; rw [hm12']; exact mul_pos hsin_π3 hb0
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
    have hlc := D.model.lawCos_perm σm
    rw [ham, hbm, hcm, hγ2m,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
    linarith
  have hb_sq : Real.sin (Real.pi / 3 - α) ^ 2 * c ^ 2 = Real.sin (Real.pi / 3) ^ 2 * b ^ 2 := by
    linear_combination (Real.sin (Real.pi / 3 - α) * c + Real.sin (Real.pi / 3) * b) * hm12'
  have h_s3_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num : (3 : ℝ) ≥ 0)]; norm_num
  
  have hcos_β : 2 * Real.cos (Real.pi / 3 - α) * c = 2 * a + b := by
    rw [Real.cos_sub (Real.pi / 3) α, Real.cos_pi_div_three]
    have hcos' : 2 * Real.cos α * c = a + 2 * b := by
      field_simp [show (2 : ℝ) * c ≠ 0 from by positivity] at hcos; linarith
    linear_combination (1 / 2 : ℝ) * hcos' + 2 * Real.sin (Real.pi / 3) * hm02' + 2 * a * h_s3_sq
  have hoppL0_pos : 0 < D.target.oppLen (σ 0) := D.target.oppLen_pos (σ 0)
  refine ⟨D.target.oppLen (σ 0) / c ^ 2, by positivity, by positivity, ?_⟩
  have hside0 : D.target.oppLen (σ 0) = D.target.oppLen (σ 0) / c ^ 2 * c ^ 2 :=
    (div_mul_cancel₀ _ (show c ^ 2 ≠ 0 from by positivity)).symm
  
  have ht01 := D.target.lawSin (σ 0) (σ 1)
  rw [ht0, ht1, Real.sin_two_mul] at ht01
  have hkey1 : D.target.oppLen (σ 1) * c = D.target.oppLen (σ 0) * (2 * a + b) :=
    mul_left_cancel₀ hsin_β.ne' (by
      linear_combination c * ht01 + Real.sin (Real.pi / 3 - α) * D.target.oppLen (σ 0) * hcos_β)
  have hside1 : D.target.oppLen (σ 1) = D.target.oppLen (σ 0) / c ^ 2 * (c * (2 * a + b)) := by
    have h : D.target.oppLen (σ 1) * c ^ 2 = D.target.oppLen (σ 0) * (c * (2 * a + b)) := by
      linear_combination c * hkey1
    field_simp [show c ^ 2 ≠ 0 from by positivity]; linarith [h]
  
  have ht02 := D.target.lawSin (σ 0) (σ 2)
  rw [ht0, ht2] at ht02
  have hkeysin := key_sin_F3 (Real.pi / 3 - α) b a c hb_sq h_s3_sq (by linarith [hc2])
  
  have hkeysin' : Real.sin (3 * α) * c ^ 2 = 3 * Real.sin (Real.pi / 3 - α) * a * (a + b) := by
    have := hkeysin; rw [show 3 * (Real.pi / 3 - (Real.pi / 3 - α)) = 3 * α by ring] at this; linarith
  have hkey2 : D.target.oppLen (σ 2) * c ^ 2 =
      D.target.oppLen (σ 0) * (3 * a * (a + b)) :=
    mul_left_cancel₀ hsin_β.ne' (by
      have h1 : Real.sin (Real.pi / 3 - α) * (D.target.oppLen (σ 2) * c ^ 2) =
          Real.sin (3 * α) * D.target.oppLen (σ 0) * c ^ 2 := by
        linear_combination c ^ 2 * ht02
      have h2 : Real.sin (3 * α) * D.target.oppLen (σ 0) * c ^ 2 =
          Real.sin (Real.pi / 3 - α) * (D.target.oppLen (σ 0) * (3 * a * (a + b))) := by
        linear_combination D.target.oppLen (σ 0) * hkeysin'
      linarith)
  have hside2 : D.target.oppLen (σ 2) = D.target.oppLen (σ 0) / c ^ 2 * (3 * a * (a + b)) := by
    field_simp [show c ^ 2 ≠ 0 from by positivity]; linarith [hkey2]
  exact ⟨σ,
    by rw [ht0]; push_cast; ring,
    hside0,
    by rw [ht1]; push_cast; ring,
    hside1,
    by rw [ht2]; push_cast; ring,
    by linarith [hside2]⟩

theorem f4_data_of_shape {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : TgtAngles D α (2 * (Real.pi / 3 - α)) (2 * α + (Real.pi / 3 - α))) :
    ∃ ν > 0, D.target.F4Data α a b c ν := by
  obtain ⟨hcos, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨σm, hα0m, ham, hβ1m, hbm, hγ2m, hcm⟩ := hm
  obtain ⟨σ, ht0, ht1, ht2⟩ := ht
  have hm02 := D.model.lawSin (σm 0) (σm 2)
  rw [hα0m, hγ2m, ham, hcm] at hm02
  have hm02' : Real.sin α * c = Real.sin (Real.pi / 3) * a := by
    rwa [sin_two_pi3_eq α] at hm02
  have hm12 := D.model.lawSin (σm 1) (σm 2)
  rw [hβ1m, hγ2m, hbm, hcm] at hm12
  have hm12' : Real.sin (Real.pi / 3 - α) * c = Real.sin (Real.pi / 3) * b := by
    rwa [sin_two_pi3_eq (Real.pi / 3 - α)] at hm12
  have hsin_π3 : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_α : 0 < Real.sin α := by apply pos_of_mul_pos_left (b := c) _ hc0.le; rw [hm02']; exact mul_pos hsin_π3 ha0
  have hcos' : 2 * Real.cos α * c = a + 2 * b := by
    field_simp [show (2 : ℝ) * c ≠ 0 from by positivity] at hcos; linarith
  have hcos_β : 2 * Real.cos (Real.pi / 3 - α) * c = 2 * a + b := by
    have h_s3_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
      rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num : (3 : ℝ) ≥ 0)]; norm_num
    rw [Real.cos_sub (Real.pi / 3) α, Real.cos_pi_div_three]
    linear_combination (1 / 2 : ℝ) * hcos' + 2 * Real.sin (Real.pi / 3) * hm02' + 2 * a * h_s3_sq
  
  have h_sin_sum : Real.sin (α + Real.pi / 3) * a = Real.sin α * (a + b) := by
    apply mul_left_cancel₀ hc0.ne'
    have key : c * (Real.sin (α + Real.pi / 3) * a) = c * (Real.sin α * (a + b)) := by
      rw [Real.sin_add, Real.cos_pi_div_three]
      linear_combination Real.sin (Real.pi / 3) * a / 2 * hcos' - (a + 2 * b) / 2 * hm02'
    linarith
  have hoppL0_pos : 0 < D.target.oppLen (σ 0) := D.target.oppLen_pos (σ 0)
  refine ⟨D.target.oppLen (σ 0) / (a * c), by positivity, by positivity, ?_⟩
  have hside0 : D.target.oppLen (σ 0) = D.target.oppLen (σ 0) / (a * c) * (a * c) :=
    (div_mul_cancel₀ _ (show a * c ≠ 0 from by positivity)).symm
  
  have ht01 := D.target.lawSin (σ 0) (σ 1)
  rw [ht0, ht1, Real.sin_two_mul] at ht01
  have hkey1 : D.target.oppLen (σ 1) * (a * c) = D.target.oppLen (σ 0) * (b * (2 * a + b)) :=
    mul_left_cancel₀ hsin_π3.ne' (by
      linear_combination -c * D.target.oppLen (σ 1) * hm02' + c ^ 2 * ht01 +
        D.target.oppLen (σ 0) * Real.sin (Real.pi / 3 - α) * c * hcos_β +
        D.target.oppLen (σ 0) * (2 * a + b) * hm12')
  have hside1 : D.target.oppLen (σ 1) = D.target.oppLen (σ 0) / (a * c) * (b * (2 * a + b)) := by
    field_simp [show a ≠ 0 from ha0.ne', show c ≠ 0 from hc0.ne']; linarith [hkey1]
  
  have ht02 := D.target.lawSin (σ 0) (σ 2)
  rw [ht0, ht2, show 2 * α + (Real.pi / 3 - α) = α + Real.pi / 3 by ring] at ht02
  have hkey2 : D.target.oppLen (σ 2) * a = D.target.oppLen (σ 0) * (a + b) :=
    mul_left_cancel₀ hsin_α.ne' (by
      linear_combination a * ht02 + D.target.oppLen (σ 0) * h_sin_sum)
  have hside2 : D.target.oppLen (σ 2) = D.target.oppLen (σ 0) / (a * c) * (c * (a + b)) := by
    field_simp [show a ≠ 0 from ha0.ne', show c ≠ 0 from hc0.ne']; linarith [hkey2]
  exact ⟨σ,
    by rw [ht0]; push_cast; ring,
    hside0,
    by rw [ht1]; push_cast; ring,
    hside1,
    by rw [ht2]; push_cast; ring,
    by linarith [hside2]⟩

theorem f4prime_data_of_shape {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : TgtAngles D (Real.pi / 3 - α) (2 * α) (α + 2 * (Real.pi / 3 - α))) :
    ∃ ν > 0, D.target.F4PrimeData α a b c ν := by
  obtain ⟨hcos, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨σm, hα0m, ham, hβ1m, hbm, hγ2m, hcm⟩ := hm
  obtain ⟨σ, ht0, ht1, ht2⟩ := ht
  have hm02 := D.model.lawSin (σm 0) (σm 2)
  rw [hα0m, hγ2m, ham, hcm] at hm02
  have hm02' : Real.sin α * c = Real.sin (Real.pi / 3) * a := by
    rwa [sin_two_pi3_eq α] at hm02
  have hm12 := D.model.lawSin (σm 1) (σm 2)
  rw [hβ1m, hγ2m, hbm, hcm] at hm12
  have hm12' : Real.sin (Real.pi / 3 - α) * c = Real.sin (Real.pi / 3) * b := by
    rwa [sin_two_pi3_eq (Real.pi / 3 - α)] at hm12
  have hsin_π3 : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_β : 0 < Real.sin (Real.pi / 3 - α) := by apply pos_of_mul_pos_left (b := c) _ hc0.le; rw [hm12']; exact mul_pos hsin_π3 hb0
  have hcos' : 2 * Real.cos α * c = a + 2 * b := by
    field_simp [show (2 : ℝ) * c ≠ 0 from by positivity] at hcos; linarith
  
  have h_sin_sum' : Real.sin (Real.pi / 3 + α) * b = Real.sin (Real.pi / 3 - α) * (a + b) := by
    apply mul_left_cancel₀ hc0.ne'
    have key : c * (Real.sin (Real.pi / 3 + α) * b) = c * (Real.sin (Real.pi / 3 - α) * (a + b)) := by
      rw [Real.sin_add, Real.sin_sub, Real.cos_pi_div_three]
      linear_combination -(Real.sin (Real.pi / 3) * a / 2) * hcos' + (a + 2 * b) / 2 * hm02'
    linarith
  have hoppL0_pos : 0 < D.target.oppLen (σ 0) := D.target.oppLen_pos (σ 0)
  refine ⟨D.target.oppLen (σ 0) / (b * c), by positivity, by positivity, ?_⟩
  have hside0 : D.target.oppLen (σ 0) = D.target.oppLen (σ 0) / (b * c) * (b * c) :=
    (div_mul_cancel₀ _ (show b * c ≠ 0 from by positivity)).symm
  
  have ht01 := D.target.lawSin (σ 0) (σ 1)
  rw [ht0, ht1, Real.sin_two_mul] at ht01
  have hkey1 : D.target.oppLen (σ 1) * (b * c) = D.target.oppLen (σ 0) * (a * (a + 2 * b)) :=
    mul_left_cancel₀ hsin_π3.ne' (by
      linear_combination -c * D.target.oppLen (σ 1) * hm12' + c ^ 2 * ht01 +
        D.target.oppLen (σ 0) * Real.sin α * c * hcos' +
        D.target.oppLen (σ 0) * (a + 2 * b) * hm02')
  have hside1 : D.target.oppLen (σ 1) = D.target.oppLen (σ 0) / (b * c) * (a * (a + 2 * b)) := by
    field_simp [show b ≠ 0 from hb0.ne', show c ≠ 0 from hc0.ne']; linarith [hkey1]
  
  have ht02 := D.target.lawSin (σ 0) (σ 2)
  rw [ht0, ht2, show α + 2 * (Real.pi / 3 - α) = Real.pi - (Real.pi / 3 + α) by ring,
      Real.sin_pi_sub] at ht02
  have hkey2 : D.target.oppLen (σ 2) * b = D.target.oppLen (σ 0) * (a + b) :=
    mul_left_cancel₀ hsin_β.ne' (by
      linear_combination b * ht02 + D.target.oppLen (σ 0) * h_sin_sum')
  have hside2 : D.target.oppLen (σ 2) = D.target.oppLen (σ 0) / (b * c) * (c * (a + b)) := by
    field_simp [show b ≠ 0 from hb0.ne', show c ≠ 0 from hc0.ne']; linarith [hkey2]
  exact ⟨σ,
    by rw [ht0]; push_cast; ring,
    hside0,
    by rw [ht1]; push_cast; ring,
    hside1,
    by rw [ht2]; push_cast; ring,
    by linarith [hside2]⟩

theorem r8_reduction_statement : R8ReductionStatement := by
  intro N D hprime _hmod4 hN3 α a b c hirr hm hshape
  obtain ⟨_, _, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  rcases hshape with hF2 | hF3 | hF3' | hF4 | hF4'
  · obtain ⟨ν, hνpos, hF2data⟩ := f2_data_of_shape D hm hF2
    exact R8F2Contradiction.f2_prime_contradiction D hirr hm hF2data ha0 hb0 hνpos hprime hN3
  · obtain ⟨ν, hνpos, hF3data⟩ := f3_data_of_shape D hm hF3
    exact R8F3Contradiction.f3_prime_contradiction D hirr hm hF3data ha0 hb0 hνpos hprime hN3
  · obtain ⟨ν, hνpos, hF3pdata⟩ := f3prime_data_of_shape D hm hF3'
    exact R8F3PrimeContradiction.f3prime_contradiction D hirr hm hF3pdata ha0 hb0 hνpos hprime hN3
  · obtain ⟨ν, hνpos, hF4data⟩ := f4_data_of_shape D hm hF4
    exact R8F4Contradiction.f4_prime_contradiction D hirr hm hF4data ha0 hb0 hνpos hprime (by linarith)
  · obtain ⟨ν, hνpos, hF4pdata⟩ := f4prime_data_of_shape D hm hF4'
    exact R8F4PrimeContradiction.f4prime_prime_contradiction D hirr hm hF4pdata ha0 hb0 hνpos hprime (by linarith)

end Erdos634.Draft.R8F2to4Bridge
end PackMod_58_06

section PackMod_58_07
open scoped Classical
open Erdos634.Draft.TheoremPConditional

namespace Erdos634.Draft.F1FreeProof

open Erdos634.Geometry
open Erdos634.Draft.F1BEdgeBoundary (f1_V1V2_b_zero)
open Erdos634.Draft.F1TprimeExtract (f1_Tprime_K2_proved)
open Erdos634.Draft.F1AreaIdentity (F1_area_identity)
open Erdos634.Draft.F1AlgebraPin (f1_pin_mu_of_prime)

private instance : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩

theorem f1_V1V2_word_count {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α)
    (hm  : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ)
    (hμ  : 0 < μ)
    (hN  : N.Prime) (h3 : 3 < N) :
    ∃ σ : Equiv.Perm (Fin 3),
      ∀ P R : ℕ,
        (P : ℝ) * a + (R : ℝ) * c =
          dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) →
        P = 1 ∧ R = 1 := by
  
  obtain ⟨-, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  
  obtain ⟨hpin, hmu⟩ := f1_pin_mu_of_prime D hirr hm hF1 hμ hN
  
  have harea : (N : ℝ) * b = μ ^ 2 * (a + b) := F1_area_identity D hm hF1 ha0 hb0 hμ
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  
  have hmu_ab : μ * (a + b) = 2 * (N : ℝ) * c / ((N : ℝ) + 1) :=
    F1BEdgeBoundary.f1_mu_ab_val ha0 hb0 hc0 hμ hpin hmu harea hN1pos
  
  have ha_val : a = c * ((N : ℝ) - 1) / ((N : ℝ) + 1) := by
    field_simp [hN1pos.ne']; linarith
  
  obtain ⟨σ, hside_eq, hQ⟩ := f1_V1V2_b_zero D hirr hm hF1 hμ hN
  refine ⟨σ, fun P R hPR => ?_⟩
  
  
  
  have hNm2 : (N : ℤ) ≥ 5 := by
    have h4 : N ≠ 4 := by intro h; subst h; exact absurd hN (by norm_num)
    have := hN.two_le
    omega
  have hcne : c ≠ 0 := hc0.ne'
  have hN1ne : ((N : ℝ) + 1) ≠ 0 := hN1pos.ne'
  have hPR_eq : (P : ℝ) * ((N : ℝ) - 1) + (R : ℝ) * ((N : ℝ) + 1) = 2 * (N : ℝ) := by
    
    rw [hside_eq, hmu_ab] at hPR  
    rw [ha_val] at hPR
    have : c * ((P : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) + 1) + (R : ℝ)) =
           c * (2 * (N : ℝ) / ((N : ℝ) + 1)) := by
      field_simp [hcne, hN1ne] at hPR ⊢; linarith
    have := mul_left_cancel₀ hcne this
    field_simp [hN1ne] at this ⊢
    linarith
  
  have hN_ge5 : 5 ≤ N := by exact_mod_cast hNm2
  have hN1 : 1 ≤ N := by omega
  have hPR_nat : P * (N - 1) + R * (N + 1) = 2 * N := by
    have hN1cast : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hN1]
    have hN1cast2 : (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    
    have h : (P : ℝ) * ((N - 1 : ℕ) : ℝ) + (R : ℝ) * ((N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) := by
      rw [← hN1cast, ← hN1cast2]; exact hPR_eq
    exact_mod_cast h
  
  have hR_le1 : R ≤ 1 := by nlinarith [Nat.zero_le (P * (N - 1))]
  
  rcases Nat.eq_zero_or_pos R with hR0 | hRpos
  · 
    subst hR0; simp at hPR_nat
    
    have hdvd_2 : (N : ℤ) - 1 ∣ 2 := by
      have heq : ((N : ℤ) - 1) * P = 2 * (N : ℤ) := by
        have : P * (N - 1) = 2 * N := hPR_nat
        exact_mod_cast show (N - 1) * P = 2 * N from by linarith
      have h1 : (N : ℤ) - 1 ∣ ((N : ℤ) - 1) * P := dvd_mul_right _ _
      have h2 : (N : ℤ) - 1 ∣ 2 * ((N : ℤ) - 1) := dvd_mul_left _ _
      have h3 : ((N : ℤ) - 1) * (P : ℤ) - 2 * ((N : ℤ) - 1) = 2 := by linarith
      exact h3 ▸ dvd_sub h1 h2
    have hle : (N : ℤ) - 1 ≤ 2 := Int.le_of_dvd (by omega) hdvd_2
    omega
  · 
    have hR1 : R = 1 := by omega
    subst hR1
    
    have hPN : P * (N - 1) = N - 1 := by omega
    constructor
    · exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N - 1)
        (by rw [one_mul]; exact hPN)
    · rfl

private lemma f1_word_from_bzero {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ) (hμ : 0 < μ) (hN : N.Prime) (h3 : 3 < N)
    (σ : Equiv.Perm (Fin 3))
    (hside_eq : dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) = μ * (a + b)) :
    ∀ P R : ℕ, (P : ℝ) * a + (R : ℝ) * c =
      dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) →
    P = 1 ∧ R = 1 := by
  
  obtain ⟨-, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨hpin, hmu⟩ := f1_pin_mu_of_prime D hirr hm hF1 hμ hN
  have harea : (N : ℝ) * b = μ ^ 2 * (a + b) := F1_area_identity D hm hF1 ha0 hb0 hμ
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmu_ab : μ * (a + b) = 2 * (N : ℝ) * c / ((N : ℝ) + 1) :=
    F1BEdgeBoundary.f1_mu_ab_val ha0 hb0 hc0 hμ hpin hmu harea hN1pos
  have ha_val : a = c * ((N : ℝ) - 1) / ((N : ℝ) + 1) := by
    field_simp [hN1pos.ne']; linarith
  intro P R hPR
  rw [hside_eq, hmu_ab] at hPR
  rw [ha_val] at hPR
  have hNm2 : (N : ℤ) ≥ 5 := by
    have h4 : N ≠ 4 := by intro h; subst h; exact absurd hN (by norm_num)
    have := hN.two_le; omega
  have hcne : c ≠ 0 := hc0.ne'
  have hN1ne : ((N : ℝ) + 1) ≠ 0 := hN1pos.ne'
  have hPR_eq : (P : ℝ) * ((N : ℝ) - 1) + (R : ℝ) * ((N : ℝ) + 1) = 2 * (N : ℝ) := by
    have : c * ((P : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) + 1) + (R : ℝ)) =
           c * (2 * (N : ℝ) / ((N : ℝ) + 1)) := by
      field_simp [hcne, hN1ne] at hPR ⊢; linarith
    have := mul_left_cancel₀ hcne this
    field_simp [hN1ne] at this ⊢; linarith
  have hN_ge5 : 5 ≤ N := by exact_mod_cast hNm2
  have hN1 : 1 ≤ N := by omega
  have hPR_nat : P * (N - 1) + R * (N + 1) = 2 * N := by
    have hN1cast : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hN1]
    have hN1cast2 : (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    have h : (P : ℝ) * ((N - 1 : ℕ) : ℝ) + (R : ℝ) * ((N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) := by
      rw [← hN1cast, ← hN1cast2]; exact hPR_eq
    exact_mod_cast h
  have hR_le1 : R ≤ 1 := by nlinarith [Nat.zero_le (P * (N - 1))]
  rcases Nat.eq_zero_or_pos R with hR0 | hRpos
  · subst hR0; simp at hPR_nat
    have hdvd_2 : (N : ℤ) - 1 ∣ 2 := by
      have heq : ((N : ℤ) - 1) * P = 2 * (N : ℤ) := by
        have : P * (N - 1) = 2 * N := hPR_nat
        exact_mod_cast show (N - 1) * P = 2 * N from by linarith
      have h1 : (N : ℤ) - 1 ∣ ((N : ℤ) - 1) * P := dvd_mul_right _ _
      have h2 : (N : ℤ) - 1 ∣ 2 * ((N : ℤ) - 1) := dvd_mul_left _ _
      have h3 : ((N : ℤ) - 1) * (P : ℤ) - 2 * ((N : ℤ) - 1) = 2 := by linarith
      exact h3 ▸ dvd_sub h1 h2
    have hle : (N : ℤ) - 1 ≤ 2 := Int.le_of_dvd (by omega) hdvd_2
    omega
  · have hR1 : R = 1 := by omega
    subst hR1
    have hPN : P * (N - 1) = N - 1 := by omega
    constructor
    · exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N - 1) (by rw [one_mul]; exact hPN)
    · rfl

theorem f1_free_statement : F1FreeStatement := by
  intro N D hN _hN4 h3 α a b c hirr hm hF1shape
  rcases f1_data_of_f1shape D hm hF1shape with ⟨μ, hμ, hF1⟩ | ⟨μ, hμ, hF1'⟩
  · obtain ⟨σ, hside_eq, hQzero⟩ := f1_V1V2_b_zero D hirr hm hF1 hμ hN
    have hword := f1_word_from_bzero D hirr hm hF1 hμ hN h3 σ hside_eq
    obtain ⟨i', X, hγ, j₂, hj_ne, hX1, hX2⟩ :=
      f1_Tprime_K2_proved D hirr hm hF1 hμ hN σ hside_eq hQzero hword
    exact f1_k2_contradiction D hirr hm hF1 i' X hγ (σ 2 + 1) j₂ hj_ne.symm hX1 hX2
  · have hirr' : IrrPi (Real.pi / 3 - α) := by
      intro ⟨q, hq⟩; apply hirr; exact ⟨1/3 - q, by push_cast; linarith⟩
    have hm' : D.model.TwoPiThreeData (Real.pi / 3 - α) b a c :=
      Erdos634.Geometry.twoPiThreeData_swap D.model hm
    obtain ⟨σ, hside_eq, hQzero⟩ := f1_V1V2_b_zero D hirr' hm' hF1' hμ hN
    have hword := f1_word_from_bzero D hirr' hm' hF1' hμ hN h3 σ hside_eq
    obtain ⟨i', X, hγ, j₂, hj_ne, hX1, hX2⟩ :=
      f1_Tprime_K2_proved D hirr' hm' hF1' hμ hN σ hside_eq hQzero hword
    exact f1_k2_contradiction D hirr' hm' hF1' i' X hγ (σ 2 + 1) j₂ hj_ne.symm hX1 hX2

end Erdos634.Draft.F1FreeProof
end PackMod_58_07

section PackMod_58_08
open scoped Classical

namespace Erdos634.Draft.TheoremP6

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional

theorem theoremP_6 :
    ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N → False :=
  theoremP_conditional
    Erdos634.Draft.LemmaCFinal.lemmaCStatement
    Erdos634.Draft.LemmaPProof.lemmaPStatement
    Erdos634.Draft.ThmIsoFull.thmIso
    Erdos634.Draft.F1FreeProof.f1_free_statement
    Erdos634.Draft.R8F2to4Bridge.r8_reduction_statement
    Erdos634.Draft.ScaleBaseBetaFull.scaleBaseBeta
    Erdos634.Geometry.rMinus4
    Erdos634.Draft.RWStatementProof.rwStatement
    Erdos634.Draft.RAStatementProof.raStatement

end Erdos634.Draft.TheoremP6
end PackMod_58_08

