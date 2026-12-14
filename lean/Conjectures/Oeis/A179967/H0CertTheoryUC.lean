import Conjectures.Oeis.A179967.H0CertTheory1

noncomputable section

namespace A179967H0Cert

open List


/-! ### Exact Match of `predUC`, `predV`, `outMassUC`, `outMassV` -/

lemma stepUC_eq_predUC (prev : BST) (lim k : ℕ)
    (hsafe : safeV k = true) (hok : okBound lim k = true) :
    stepUC_fn lim prev (KR k) = predUC prev k := by
  have hlt : k < 134217728 := safeV_lt hsafe
  have hM : smallM (KR k) := KR_small k
  have htk : toKey (KR k) = k := toKey_KR hlt
  have hkeep : keepCond false lim (KR k) := by
    rw [keepCond_iff_ok false lim (by simp) hM]; simp [htk, hok]
  unfold stepUC_fn
  simp only [hkeep, ↓reduceIte]
  unfold safeV at hsafe
  simp only [Bool.and_eq_true, Bool.or_eq_true, blt_iff, beq_iff_eq] at hsafe
  rcases hsafe with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, huv7⟩, huc7⟩, hvu7⟩, hvv7⟩, hvc7⟩, hcu7⟩, hcv7⟩, hcc7⟩
  set M := KR k
  have c00 : M.count (0, 0) = k % 8 := by rw [KR_count]; simp only [Fin.val_zero, mul_zero, add_zero, pow_zero, Nat.div_one]
  have c01 : M.count (0, 1) = (k / 8) % 8 := KR_count k 0 1
  have c02 : M.count (0, 2) = (k / 64) % 8 := KR_count k 0 2
  have c10 : M.count (1, 0) = (k / 512) % 8 := KR_count k 1 0
  have c11 : M.count (1, 1) = (k / 4096) % 8 := KR_count k 1 1
  have c12 : M.count (1, 2) = (k / 32768) % 8 := KR_count k 1 2
  have c20 : M.count (2, 0) = (k / 262144) % 8 := KR_count k 2 0
  have c21 : M.count (2, 1) = (k / 2097152) % 8 := KR_count k 2 1
  have c22 : M.count (2, 2) = k / 16777216 := by rw [← htk]; exact (toKey_div16777216 hM).symm
  have m_iff : ∀ a b : Fin 3, (a, b) ∈ M ↔ M.count (a, b) ≠ 0 := fun a b => by
    rw [← Multiset.count_pos, Nat.pos_iff_ne_zero]
  unfold stR predUC
  dsimp only
  repeat rw [Fin.sum_univ_three]
  have t_ww : (if (2, 2) ∈ M then gPlusU prev (M.erase (2, 2)) else 0) =
      if (k / 16777216 != 0 && k % 8 != 0) = true then prev.get (k - 16777217) else 0 := by
    by_cases h22 : (2, 2) ∈ M
    · rw [ite_eq_left_iff.mpr (fun h => absurd h22 h), gPlusU_erase_val prev hM h22 (by decide), htk, c00]
      have h22' : k / 16777216 ≠ 0 := by rw [← c22]; exact (m_iff 2 2).mp h22
      by_cases h00 : k % 8 = 0
      · simp [h22', h00]
      · simp only [h22', h00, Nat.pos_iff_ne_zero, ne_eq, not_false_eq_true, Bool.and_eq_true, bne_iff_ne, and_self, ↓reduceIte]
        apply congrArg prev.get; refine nat_sub_sub_eq ?_; decide
    · have h22' : k / 16777216 = 0 := by rw [← c22]; exact Classical.not_not.mp (mt (m_iff 2 2).mpr h22)
      simp [h22, h22']
  have t_l0 : (if (0, 2) ∈ M then (M.count (0, 0) + 1) * gPlusU prev (M.erase (0, 2) + {(0, 0)}) else 0) =
      if ((k / 64) % 8 != 0) = true then prev.get (k - 64) * (k % 8 + 1) else 0 := by
    by_cases h02 : (0, 2) ∈ M
    · have h02' : (k / 64) % 8 ≠ 0 := by rw [← c02]; exact (m_iff 0 2).mp h02
      have hm0 : (0, 0) ∈ M.erase (0, 2) + {(0, 0)} := Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
      have her0 : (M.erase (0, 2) + {(0, 0)}).erase (0, 0) = M.erase (0, 2) := by
        rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero]
      have h1 := toKey_erase M (0, 2) h02
      have htk_er : toKey (M.erase (0, 2)) = k - 64 := by
        rw [htk] at h1; dsimp only [Fin.val_zero, Fin.val_two] at h1; exact Nat.eq_sub_of_add_eq h1
      have hsm := smallM_erase hM (0, 2)
      simp only [h02, h02', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, gPlusU, hm0, her0, evalT, hsm, c00, htk_er]
      exact Nat.mul_comm _ _
    · have h02' : (k / 64) % 8 = 0 := by rw [← c02]; exact Classical.not_not.mp (mt (m_iff 0 2).mpr h02)
      simp [h02, h02']
  have t_l1 : (if (1, 2) ∈ M then (M.count (1, 0) + 1) * gPlusU prev (M.erase (1, 2) + {(1, 0)}) else 0) =
      if ((k / 32768) % 8 != 0 && k % 8 != 0) = true then prev.get (k - 32257) * ((k / 512) % 8 + 1) else 0 := by
    by_cases h12 : (1, 2) ∈ M
    · have h12' : (k / 32768) % 8 ≠ 0 := by rw [← c12]; exact (m_iff 1 2).mp h12
      rw [ite_eq_left_iff.mpr (fun h => absurd h12 h), gPlusU_erase_add_val prev hM (1, 0) h12 (by rw [c10]; exact hvu7), htk, c00, c10]
      by_cases h00 : k % 8 = 0
      · simp [h12', h00]
      · simp only [h12', h00, Nat.pos_iff_ne_zero, ne_eq, not_false_eq_true, Bool.and_eq_true, bne_iff_ne, and_self, ↓reduceIte]
        rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_sub_add_sub (ge_of_div_mod_and_mod (by decide) h12' h00) ?_; decide
    · have h12' : (k / 32768) % 8 = 0 := by rw [← c12]; exact Classical.not_not.mp (mt (m_iff 1 2).mpr h12)
      simp [h12, h12']
  have t_l2 : (if (2, 2) ∈ M then (M.count (2, 0) + 1) * gPlusU prev (M.erase (2, 2) + {(2, 0)}) else 0) =
      if (k / 16777216 != 0 && k % 8 != 0) = true then prev.get (k - 16515073) * ((k / 262144) % 8 + 1) else 0 := by
    by_cases h22 : (2, 2) ∈ M
    · have h22' : k / 16777216 ≠ 0 := by rw [← c22]; exact (m_iff 2 2).mp h22
      rw [ite_eq_left_iff.mpr (fun h => absurd h22 h), gPlusU_erase_add_val prev hM (2, 0) h22 (by rw [c20]; exact hcu7), htk, c00, c20]
      by_cases h00 : k % 8 = 0
      · simp [h22', h00]
      · simp only [h22', h00, Nat.pos_iff_ne_zero, ne_eq, not_false_eq_true, Bool.and_eq_true, bne_iff_ne, and_self, ↓reduceIte]
        rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_sub_add_sub (ge_of_div_and_mod (by decide) h22' h00) ?_; decide
    · have h22' : k / 16777216 = 0 := by rw [← c22]; exact Classical.not_not.mp (mt (m_iff 2 2).mpr h22)
      simp [h22, h22']
  have t_r0 : (if (2, 0) ∈ M then (M.count (0, 0) + 1) * gPlusU prev (M.erase (2, 0) + {(0, 0)}) else 0) =
      if ((k / 262144) % 8 != 0) = true then prev.get (k - 262144) * (k % 8 + 1) else 0 := by
    by_cases h20 : (2, 0) ∈ M
    · have h20' : (k / 262144) % 8 ≠ 0 := by rw [← c20]; exact (m_iff 2 0).mp h20
      have hm0 : (0, 0) ∈ M.erase (2, 0) + {(0, 0)} := Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
      have her0 : (M.erase (2, 0) + {(0, 0)}).erase (0, 0) = M.erase (2, 0) := by
        rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero]
      have h1 := toKey_erase M (2, 0) h20
      have htk_er : toKey (M.erase (2, 0)) = k - 262144 := by
        rw [htk] at h1; dsimp only [Fin.val_zero, Fin.val_two] at h1; exact Nat.eq_sub_of_add_eq h1
      have hsm := smallM_erase hM (2, 0)
      simp only [h20, h20', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, gPlusU, hm0, her0, evalT, hsm, c00, htk_er]
      exact Nat.mul_comm _ _
    · have h20' : (k / 262144) % 8 = 0 := by rw [← c20]; exact Classical.not_not.mp (mt (m_iff 2 0).mpr h20)
      simp [h20, h20']
  have t_r1 : (if (2, 1) ∈ M then (M.count (0, 1) + 1) * gPlusU prev (M.erase (2, 1) + {(0, 1)}) else 0) =
      if ((k / 2097152) % 8 != 0 && k % 8 != 0) = true then prev.get (k - 2097145) * ((k / 8) % 8 + 1) else 0 := by
    by_cases h21 : (2, 1) ∈ M
    · have h21' : (k / 2097152) % 8 ≠ 0 := by rw [← c21]; exact (m_iff 2 1).mp h21
      rw [ite_eq_left_iff.mpr (fun h => absurd h21 h), gPlusU_erase_add_val prev hM (0, 1) h21 (by rw [c01]; exact huv7), htk, c00, c01]
      by_cases h00 : k % 8 = 0
      · simp [h21', h00]
      · simp only [h21', h00, Nat.pos_iff_ne_zero, ne_eq, not_false_eq_true, Bool.and_eq_true, bne_iff_ne, and_self, ↓reduceIte]
        rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_sub_add_sub (ge_of_div_mod_and_mod (by decide) h21' h00) ?_; decide
    · have h21' : (k / 2097152) % 8 = 0 := by rw [← c21]; exact Classical.not_not.mp (mt (m_iff 2 1).mpr h21)
      simp [h21, h21']
  have t_r2 : (if (2, 2) ∈ M then (M.count (0, 2) + 1) * gPlusU prev (M.erase (2, 2) + {(0, 2)}) else 0) =
      if (k / 16777216 != 0 && k % 8 != 0) = true then prev.get (k - 16777153) * ((k / 64) % 8 + 1) else 0 := by
    by_cases h22 : (2, 2) ∈ M
    · have h22' : k / 16777216 ≠ 0 := by rw [← c22]; exact (m_iff 2 2).mp h22
      rw [ite_eq_left_iff.mpr (fun h => absurd h22 h), gPlusU_erase_add_val prev hM (0, 2) h22 (by rw [c02]; exact huc7), htk, c00, c02]
      by_cases h00 : k % 8 = 0
      · simp [h22', h00]
      · simp only [h22', h00, Nat.pos_iff_ne_zero, ne_eq, not_false_eq_true, Bool.and_eq_true, bne_iff_ne, and_self, ↓reduceIte]
        rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_sub_add_sub (ge_of_div_and_mod (by decide) h22' h00) ?_; decide
    · have h22' : k / 16777216 = 0 := by rw [← c22]; exact Classical.not_not.mp (mt (m_iff 2 2).mpr h22)
      simp [h22, h22']
  have t_d00 : (if (0, 0) ∈ M then
        let Q := M.erase (0, 0) + {(0, 0)} + {(0, 0)}
        Q.count (0, 0) * (Q.count (0, 0) - if (0 : Fin 3) = 0 ∧ (0 : Fin 3) = 0 then 1 else 0) * gPlusU prev Q
      else 0) = prev.get k * ((k % 8 + 1) * (k % 8)) := by
    by_cases h00 : (0, 0) ∈ M
    · have hQ : M.erase (0, 0) + {(0, 0)} + {(0, 0)} = M + {(0, 0)} := by
        rw [add_comm (M.erase (0, 0)), Multiset.singleton_add, Multiset.cons_erase h00]
      have hm0 : (0, 0) ∈ M + {(0, 0)} := Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
      have her0 : (M + {(0, 0)}).erase (0, 0) = M := by
        rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero]
      simp only [h00, and_self, ↓reduceIte, hQ, gPlusU, hm0, her0, evalT, hM, htk, Multiset.count_add, Multiset.count_singleton_self, c00, Nat.add_sub_cancel]; ring
    · have h00' : k % 8 = 0 := by rw [← c00]; exact Classical.not_not.mp (mt (m_iff 0 0).mpr h00)
      simp [h00, h00']
  have t_diag_r : ∀ b : Fin 3, b ≠ 0 →
      (if (0, b) ∈ M then
        let Q := M.erase (0, b) + {(0, 0)} + {(0, b)}
        Q.count (0, 0) * (Q.count (0, b) - if (0 : Fin 3) = 0 ∧ b = 0 then 1 else 0) * gPlusU prev Q
      else 0) = prev.get k * ((k % 8 + 1) * M.count (0, b)) := by
    intro b hb
    by_cases hmem : (0, b) ∈ M
    · have hQ : M.erase (0, b) + {(0, 0)} + {(0, b)} = M + {(0, 0)} := by
        rw [add_assoc, add_comm ({(0, 0)} : S3), ← add_assoc, add_comm (M.erase (0, b)),
            Multiset.singleton_add, Multiset.cons_erase hmem]
      have hm0 : (0, 0) ∈ M + {(0, 0)} := Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
      have her0 : (M + {(0, 0)}).erase (0, 0) = M := by
        rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero]
      have hne : ((0 : Fin 3), b) ≠ (0, 0) := fun h => hb (Prod.mk.inj h).2
      simp only [hmem, hb, and_false, ↓reduceIte, Nat.sub_zero, hQ, gPlusU, hm0, her0, evalT, hM, htk,
        Multiset.count_add, Multiset.count_singleton_self, Multiset.count_singleton, hne, add_zero, c00]
      ring
    · have hc : M.count (0, b) = 0 := Classical.not_not.mp (mt (m_iff 0 b).mpr hmem)
      simp [hmem, hc]
  have t_diag_l : ∀ a : Fin 3, a ≠ 0 →
      (if (a, 0) ∈ M then
        let Q := M.erase (a, 0) + {(a, 0)} + {(0, 0)}
        Q.count (a, 0) * (Q.count (0, 0) - if a = 0 ∧ (0 : Fin 3) = 0 then 1 else 0) * gPlusU prev Q
      else 0) = prev.get k * ((k % 8 + 1) * M.count (a, 0)) := by
    intro a ha
    by_cases hmem : (a, 0) ∈ M
    · have hQ : M.erase (a, 0) + {(a, 0)} + {(0, 0)} = M + {(0, 0)} := by
        rw [add_comm (M.erase (a, 0)), Multiset.singleton_add, Multiset.cons_erase hmem]
      have hm0 : (0, 0) ∈ M + {(0, 0)} := Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
      have her0 : (M + {(0, 0)}).erase (0, 0) = M := by
        rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero]
      have hne : (a, (0 : Fin 3)) ≠ (0, 0) := fun h => ha (Prod.mk.inj h).1
      simp only [hmem, ha, false_and, ↓reduceIte, Nat.sub_zero, hQ, gPlusU, hm0, her0, evalT, hM, htk,
        Multiset.count_add, Multiset.count_singleton_self, Multiset.count_singleton, hne, add_zero, c00]
      ring
    · have hc : M.count (a, 0) = 0 := Classical.not_not.mp (mt (m_iff a 0).mpr hmem)
      simp [hmem, hc]
  have t_d11 : (if (1, 1) ∈ M then
        let Q := M.erase (1, 1) + {(1, 0)} + {(0, 1)}
        Q.count (1, 0) * (Q.count (0, 1) - if (1 : Fin 3) = 0 ∧ (1 : Fin 3) = 0 then 1 else 0) * gPlusU prev Q
      else 0) = if ((k / 4096) % 8 != 0 && k % 8 != 0) = true then prev.get (k - 3577) * (((k / 512) % 8 + 1) * ((k / 8) % 8 + 1)) else 0 := by
    by_cases h11 : (1, 1) ∈ M
    · have h11' : (k / 4096) % 8 ≠ 0 := by rw [← c11]; exact (m_iff 1 1).mp h11
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd h11 h), gPlusU_erase_add2_val prev hM (1, 0) (0, 1) h11 (by rw [c10]; exact hvu7) (by rw [c01]; exact huv7), htk]
      simp only [Multiset.count_add, Multiset.count_erase_of_ne (by decide : ((1 : Fin 3), (0 : Fin 3)) ≠ (1, 1)),
        Multiset.count_erase_of_ne (by decide : ((0 : Fin 3), (1 : Fin 3)) ≠ (1, 1)), Multiset.count_singleton, c10, c01, c00]
      by_cases h00 : k % 8 = 0
      · simp [h11', h00]
      · simp only [h11', h00, Nat.pos_iff_ne_zero, ne_eq, not_false_eq_true, Bool.and_eq_true, bne_iff_ne, and_self, ↓reduceIte,
          show ((1 : Fin 3), (0 : Fin 3)) = (0, 1) ↔ False by decide,
          show ((0 : Fin 3), (1 : Fin 3)) = (1, 0) ↔ False by decide,
          show ((1 : Fin 3) = 0) ↔ False by decide, and_false, false_and, add_zero, Nat.sub_zero]
        rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_sub_add2_sub (ge_of_div_mod_and_mod (by decide) h11' h00) ?_; decide
    · have h11' : (k / 4096) % 8 = 0 := by rw [← c11]; exact Classical.not_not.mp (mt (m_iff 1 1).mpr h11)
      simp [h11, h11']
  have t_d12 : (if (1, 2) ∈ M then
        let Q := M.erase (1, 2) + {(1, 0)} + {(0, 2)}
        Q.count (1, 0) * (Q.count (0, 2) - if (1 : Fin 3) = 0 ∧ (2 : Fin 3) = 0 then 1 else 0) * gPlusU prev Q
      else 0) = if ((k / 32768) % 8 != 0 && k % 8 != 0) = true then prev.get (k - 32193) * (((k / 512) % 8 + 1) * ((k / 64) % 8 + 1)) else 0 := by
    by_cases h12 : (1, 2) ∈ M
    · have h12' : (k / 32768) % 8 ≠ 0 := by rw [← c12]; exact (m_iff 1 2).mp h12
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd h12 h), gPlusU_erase_add2_val prev hM (1, 0) (0, 2) h12 (by rw [c10]; exact hvu7) (by rw [c02]; exact huc7), htk]
      simp only [Multiset.count_add, Multiset.count_erase_of_ne (by decide : ((1 : Fin 3), (0 : Fin 3)) ≠ (1, 2)),
        Multiset.count_erase_of_ne (by decide : ((0 : Fin 3), (2 : Fin 3)) ≠ (1, 2)), Multiset.count_singleton, c10, c02, c00]
      by_cases h00 : k % 8 = 0
      · simp [h12', h00]
      · simp only [h12', h00, Nat.pos_iff_ne_zero, ne_eq, not_false_eq_true, Bool.and_eq_true, bne_iff_ne, and_self, ↓reduceIte,
          show ((1 : Fin 3), (0 : Fin 3)) = (0, 2) ↔ False by decide,
          show ((0 : Fin 3), (2 : Fin 3)) = (1, 0) ↔ False by decide,
          show ((1 : Fin 3) = 0) ↔ False by decide, and_false, false_and, add_zero, Nat.sub_zero]
        rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_sub_add2_sub (ge_of_div_mod_and_mod (by decide) h12' h00) ?_; decide
    · have h12' : (k / 32768) % 8 = 0 := by rw [← c12]; exact Classical.not_not.mp (mt (m_iff 1 2).mpr h12)
      simp [h12, h12']
  have t_d21 : (if (2, 1) ∈ M then
        let Q := M.erase (2, 1) + {(2, 0)} + {(0, 1)}
        Q.count (2, 0) * (Q.count (0, 1) - if (2 : Fin 3) = 0 ∧ (1 : Fin 3) = 0 then 1 else 0) * gPlusU prev Q
      else 0) = if ((k / 2097152) % 8 != 0 && k % 8 != 0) = true then prev.get (k - 1835001) * (((k / 262144) % 8 + 1) * ((k / 8) % 8 + 1)) else 0 := by
    by_cases h21 : (2, 1) ∈ M
    · have h21' : (k / 2097152) % 8 ≠ 0 := by rw [← c21]; exact (m_iff 2 1).mp h21
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd h21 h), gPlusU_erase_add2_val prev hM (2, 0) (0, 1) h21 (by rw [c20]; exact hcu7) (by rw [c01]; exact huv7), htk]
      simp only [Multiset.count_add, Multiset.count_erase_of_ne (by decide : ((2 : Fin 3), (0 : Fin 3)) ≠ (2, 1)),
        Multiset.count_erase_of_ne (by decide : ((0 : Fin 3), (1 : Fin 3)) ≠ (2, 1)), Multiset.count_singleton, c20, c01, c00]
      by_cases h00 : k % 8 = 0
      · simp [h21', h00]
      · simp only [h21', h00, Nat.pos_iff_ne_zero, ne_eq, not_false_eq_true, Bool.and_eq_true, bne_iff_ne, and_self, ↓reduceIte,
          show ((2 : Fin 3), (0 : Fin 3)) = (0, 1) ↔ False by decide,
          show ((0 : Fin 3), (1 : Fin 3)) = (2, 0) ↔ False by decide,
          show ((2 : Fin 3) = 0) ↔ False by decide, and_false, false_and, add_zero, Nat.sub_zero]
        rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_sub_add2_sub (ge_of_div_mod_and_mod (by decide) h21' h00) ?_; decide
    · have h21' : (k / 2097152) % 8 = 0 := by rw [← c21]; exact Classical.not_not.mp (mt (m_iff 2 1).mpr h21)
      simp [h21, h21']
  have t_d22 : (if (2, 2) ∈ M then
        let Q := M.erase (2, 2) + {(2, 0)} + {(0, 2)}
        Q.count (2, 0) * (Q.count (0, 2) - if (2 : Fin 3) = 0 ∧ (2 : Fin 3) = 0 then 1 else 0) * gPlusU prev Q
      else 0) = if (k / 16777216 != 0 && k % 8 != 0) = true then prev.get (k - 16515009) * (((k / 262144) % 8 + 1) * ((k / 64) % 8 + 1)) else 0 := by
    by_cases h22 : (2, 2) ∈ M
    · have h22' : k / 16777216 ≠ 0 := by rw [← c22]; exact (m_iff 2 2).mp h22
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd h22 h), gPlusU_erase_add2_val prev hM (2, 0) (0, 2) h22 (by rw [c20]; exact hcu7) (by rw [c02]; exact huc7), htk]
      simp only [Multiset.count_add, Multiset.count_erase_of_ne (by decide : ((2 : Fin 3), (0 : Fin 3)) ≠ (2, 2)),
        Multiset.count_erase_of_ne (by decide : ((0 : Fin 3), (2 : Fin 3)) ≠ (2, 2)), Multiset.count_singleton, c20, c02, c00]
      by_cases h00 : k % 8 = 0
      · simp [h22', h00]
      · simp only [h22', h00, Nat.pos_iff_ne_zero, ne_eq, not_false_eq_true, Bool.and_eq_true, bne_iff_ne, and_self, ↓reduceIte,
          show ((2 : Fin 3), (0 : Fin 3)) = (0, 2) ↔ False by decide,
          show ((0 : Fin 3), (2 : Fin 3)) = (2, 0) ↔ False by decide,
          show ((2 : Fin 3) = 0) ↔ False by decide, and_false, false_and, add_zero, Nat.sub_zero]
        rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_sub_add2_sub (ge_of_div_and_mod (by decide) h22' h00) ?_; decide
    · have h22' : k / 16777216 = 0 := by rw [← c22]; exact Classical.not_not.mp (mt (m_iff 2 2).mpr h22)
      simp [h22, h22']
  have t_d01 := t_diag_r 1 (by decide)
  have t_d02 := t_diag_r 2 (by decide)
  have t_d10 := t_diag_l 1 (by decide)
  have t_d20 := t_diag_l 2 (by decide)
  rw [t_ww, t_l0, t_l1, t_l2, t_r0, t_r1, t_r2, t_d00, t_d01, t_d02, t_d10, t_d20, t_d11, t_d12, t_d21, t_d22, c01, c02, c10, c20]
  ring

lemma forwardMass_uc_lin (lim k : ℕ) (hsafe : safeUC k = true) :
    let M := KR k + {(0, 0)}
    let k1 := k + 1
    (if keepCond false lim (M + {(2, 2)}) then 1 else 0) +
    (∑ a : Fin 3, if (a, 0) ∈ M ∧ keepCond false lim (M.erase (a, 0) + {(a, 2)}) then M.count (a, 0) else 0) +
    (∑ b : Fin 3, if (0, b) ∈ M ∧ keepCond false lim (M.erase (0, b) + {(2, b)}) then M.count (0, b) else 0) =
      (if okBound lim (k1 + 16777216) = true then 1 else 0) +
      (if okBound lim (k1 + 63) = true then k1 % 8 else 0) +
      (if (((k1 / 512) % 8 != 0) && okBound lim (k1 + 32256)) = true then (k1 / 512) % 8 else 0) +
      (if (((k1 / 262144) % 8 != 0) && okBound lim (k1 + 16515072)) = true then (k1 / 262144) % 8 else 0) +
      (if okBound lim (k1 + 262143) = true then k1 % 8 else 0) +
      (if (((k1 / 8) % 8 != 0) && okBound lim (k1 + 2097144)) = true then (k1 / 8) % 8 else 0) +
      (if (((k1 / 64) % 8 != 0) && okBound lim (k1 + 16777152)) = true then (k1 / 64) % 8 else 0) := by
  dsimp only
  unfold safeUC at hsafe
  simp only [Bool.and_eq_true, blt_iff] at hsafe
  rcases hsafe with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, huu7⟩, _⟩, huc7⟩, _⟩, _⟩, hvc7⟩, hcu7⟩, hcv7⟩, hcc7⟩
  have hsd := succ_digits hlt huu7
  rcases hsd with ⟨sd0, _, sd2, _, _, sd5, sd6, sd7, sd8⟩
  have hM0 : smallM (KR k) := KR_small k
  have htk0 : toKey (KR k) = k := toKey_KR hlt
  have hM : smallM (KR k + {(0, 0)}) := smallM_add_singleton hM0 (by simpa [KR_count] using huu7)
  have htk : toKey (KR k + {(0, 0)}) = k + 1 := by rw [toKey_add_singleton, htk0]; simp
  set M := KR k + {(0, 0)}
  have hM_eq : M = KR (k + 1) := by rw [← htk, KR_toKey hM]
  have c00 : M.count (0, 0) = (k + 1) % 8 := by rw [hM_eq, KR_count]; simp only [Fin.val_zero, mul_zero, add_zero, pow_zero, Nat.div_one]
  have c01 : M.count (0, 1) = ((k + 1) / 8) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 0 1
  have c02 : M.count (0, 2) = ((k + 1) / 64) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 0 2
  have c10 : M.count (1, 0) = ((k + 1) / 512) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 1 0
  have c12 : M.count (1, 2) = ((k + 1) / 32768) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 1 2
  have c20 : M.count (2, 0) = ((k + 1) / 262144) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 2 0
  have c21 : M.count (2, 1) = ((k + 1) / 2097152) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 2 1
  have c22 : M.count (2, 2) = (k + 1) / 16777216 := by rw [← htk]; exact (toKey_div16777216 hM).symm
  have m_iff : ∀ a b : Fin 3, (a, b) ∈ M ↔ M.count (a, b) ≠ 0 := fun a b => by
    rw [← Multiset.count_pos, Nat.pos_iff_ne_zero]
  have hm00 : (0, 0) ∈ M := (m_iff 0 0).mpr (by rw [c00, sd0]; exact Nat.succ_ne_zero _)
  repeat rw [Fin.sum_univ_three]
  have t1 : (if keepCond false lim (M + {(2, 2)}) then 1 else 0) =
      if okBound lim (k + 1 + 16777216) = true then 1 else 0 := by
    have hsm := smallM_add_singleton hM (by rw [c22, sd8]; exact hcc7)
    have hkc := keepCond_iff_ok false lim (by simp) hsm
    rw [toKey_add_singleton, htk] at hkc; dsimp only [Fin.val_two] at hkc; norm_num only at hkc
    simp only [hkc, Bool.false_eq_true, ↓reduceIte]
  have t2 : (if (0, 0) ∈ M ∧ keepCond false lim (M.erase (0, 0) + {(0, 2)}) then M.count (0, 0) else 0) =
      if okBound lim (k + 1 + 63) = true then (k + 1) % 8 else 0 := by
    have hkc := keepCond_erase_add_iff false lim (by simp) hM (0, 2) hm00 (by rw [c02, sd2]; exact huc7)
    have hk : k + 1 - 1 + 64 = k + 1 + 63 := nat_sub_add_add (Nat.le_add_left 1 k) (by decide)
    rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
    simp only [hm00, hkc, c00, true_and, Bool.false_eq_true, ↓reduceIte]
  have t3 : (if (1, 0) ∈ M ∧ keepCond false lim (M.erase (1, 0) + {(1, 2)}) then M.count (1, 0) else 0) =
      if (((k + 1) / 512) % 8 != 0 && okBound lim (k + 1 + 32256)) = true then ((k + 1) / 512) % 8 else 0 := by
    by_cases h : (1, 0) ∈ M
    · have h' : ((k + 1) / 512) % 8 ≠ 0 := by rw [← c10]; exact (m_iff 1 0).mp h
      have hkc := keepCond_erase_add_iff false lim (by simp) hM (1, 2) h (by rw [c12, sd5]; exact hvc7)
      have hk : k + 1 - 512 + 32768 = k + 1 + 32256 := nat_sub_add_add (ge_of_div_mod_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c10, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte]
    · have h' : ((k + 1) / 512) % 8 = 0 := by rw [← c10]; exact Classical.not_not.mp (mt (m_iff 1 0).mpr h)
      simp only [h, h', false_and, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have t4 : (if (2, 0) ∈ M ∧ keepCond false lim (M.erase (2, 0) + {(2, 2)}) then M.count (2, 0) else 0) =
      if (((k + 1) / 262144) % 8 != 0 && okBound lim (k + 1 + 16515072)) = true then ((k + 1) / 262144) % 8 else 0 := by
    by_cases h : (2, 0) ∈ M
    · have h' : ((k + 1) / 262144) % 8 ≠ 0 := by rw [← c20]; exact (m_iff 2 0).mp h
      have hkc := keepCond_erase_add_iff false lim (by simp) hM (2, 2) h (by rw [c22, sd8]; exact hcc7)
      have hk : k + 1 - 262144 + 16777216 = k + 1 + 16515072 := nat_sub_add_add (ge_of_div_mod_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c20, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte]
    · have h' : ((k + 1) / 262144) % 8 = 0 := by rw [← c20]; exact Classical.not_not.mp (mt (m_iff 2 0).mpr h)
      simp only [h, h', false_and, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have t5 : (if (0, 0) ∈ M ∧ keepCond false lim (M.erase (0, 0) + {(2, 0)}) then M.count (0, 0) else 0) =
      if okBound lim (k + 1 + 262143) = true then (k + 1) % 8 else 0 := by
    have hkc := keepCond_erase_add_iff false lim (by simp) hM (2, 0) hm00 (by rw [c20, sd6]; exact hcu7)
    have hk : k + 1 - 1 + 262144 = k + 1 + 262143 := nat_sub_add_add (Nat.le_add_left 1 k) (by decide)
    rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
    simp only [hm00, hkc, c00, true_and, Bool.false_eq_true, ↓reduceIte]
  have t6 : (if (0, 1) ∈ M ∧ keepCond false lim (M.erase (0, 1) + {(2, 1)}) then M.count (0, 1) else 0) =
      if (((k + 1) / 8) % 8 != 0 && okBound lim (k + 1 + 2097144)) = true then ((k + 1) / 8) % 8 else 0 := by
    by_cases h : (0, 1) ∈ M
    · have h' : ((k + 1) / 8) % 8 ≠ 0 := by rw [← c01]; exact (m_iff 0 1).mp h
      have hkc := keepCond_erase_add_iff false lim (by simp) hM (2, 1) h (by rw [c21, sd7]; exact hcv7)
      have hk : k + 1 - 8 + 2097152 = k + 1 + 2097144 := nat_sub_add_add (ge_of_div_mod_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c01, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte]
    · have h' : ((k + 1) / 8) % 8 = 0 := by rw [← c01]; exact Classical.not_not.mp (mt (m_iff 0 1).mpr h)
      simp only [h, h', false_and, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have t7 : (if (0, 2) ∈ M ∧ keepCond false lim (M.erase (0, 2) + {(2, 2)}) then M.count (0, 2) else 0) =
      if (((k + 1) / 64) % 8 != 0 && okBound lim (k + 1 + 16777152)) = true then ((k + 1) / 64) % 8 else 0 := by
    by_cases h : (0, 2) ∈ M
    · have h' : ((k + 1) / 64) % 8 ≠ 0 := by rw [← c02]; exact (m_iff 0 2).mp h
      have hkc := keepCond_erase_add_iff false lim (by simp) hM (2, 2) h (by rw [c22, sd8]; exact hcc7)
      have hk : k + 1 - 64 + 16777216 = k + 1 + 16777152 := nat_sub_add_add (ge_of_div_mod_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c02, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte]
    · have h' : ((k + 1) / 64) % 8 = 0 := by rw [← c02]; exact Classical.not_not.mp (mt (m_iff 0 2).mpr h)
      simp only [h, h', false_and, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [t1, t2, t3, t4, t5, t6, t7]
  ring

lemma forwardMass_uc_quad (lim k : ℕ) (hsafe : safeUC k = true) :
    let M := KR k + {(0, 0)}
    let k1 := k + 1
    let uu := k1 % 8
    let uv := (k1 / 8) % 8
    let uc := (k1 / 64) % 8
    let vu := (k1 / 512) % 8
    let cu := (k1 / 262144) % 8
    let diag := uu * ((uu - 1) + uv + uc + vu + cu)
    (∑ a : Fin 3, ∑ b : Fin 3,
      if (a, 0) ∈ M ∧ (0, b) ∈ M.erase (a, 0) ∧ keepCond false lim ((M.erase (a, 0)).erase (0, b) + {(a, b)}) then
        M.count (a, 0) * (M.count (0, b) - if a = 0 ∧ b = 0 then 1 else 0)
      else 0) =
      (if (diag != 0 && okBound lim k) = true then diag else 0) +
      (if (vu != 0 && uv != 0 && okBound lim (k1 + 3576)) = true then vu * uv else 0) +
      (if (vu != 0 && uc != 0 && okBound lim (k1 + 32192)) = true then vu * uc else 0) +
      (if (cu != 0 && uv != 0 && okBound lim (k1 + 1835000)) = true then cu * uv else 0) +
      (if (cu != 0 && uc != 0 && okBound lim (k1 + 16515008)) = true then cu * uc else 0) := by
  dsimp only
  unfold safeUC at hsafe
  simp only [Bool.and_eq_true, blt_iff] at hsafe
  rcases hsafe with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, huu7⟩, _⟩, _⟩, _⟩, hvv7⟩, hvc7⟩, _⟩, hcv7⟩, hcc7⟩
  have hsd := succ_digits hlt huu7
  rcases hsd with ⟨sd0, _, _, _, sd4, sd5, _, sd7, sd8⟩
  have hM0 : smallM (KR k) := KR_small k
  have htk0 : toKey (KR k) = k := toKey_KR hlt
  have hM : smallM (KR k + {(0, 0)}) := smallM_add_singleton hM0 (by simpa [KR_count] using huu7)
  have htk : toKey (KR k + {(0, 0)}) = k + 1 := by rw [toKey_add_singleton, htk0]; simp
  set M := KR k + {(0, 0)}
  have hM_eq : M = KR (k + 1) := by rw [← htk, KR_toKey hM]
  have c00 : M.count (0, 0) = (k + 1) % 8 := by rw [hM_eq, KR_count]; simp only [Fin.val_zero, mul_zero, add_zero, pow_zero, Nat.div_one]
  have c01 : M.count (0, 1) = ((k + 1) / 8) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 0 1
  have c02 : M.count (0, 2) = ((k + 1) / 64) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 0 2
  have c10 : M.count (1, 0) = ((k + 1) / 512) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 1 0
  have c11 : M.count (1, 1) = ((k + 1) / 4096) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 1 1
  have c12 : M.count (1, 2) = ((k + 1) / 32768) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 1 2
  have c20 : M.count (2, 0) = ((k + 1) / 262144) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 2 0
  have c21 : M.count (2, 1) = ((k + 1) / 2097152) % 8 := by rw [hM_eq]; exact KR_count (k + 1) 2 1
  have c22 : M.count (2, 2) = (k + 1) / 16777216 := by rw [← htk]; exact (toKey_div16777216 hM).symm
  have m_iff : ∀ a b : Fin 3, (a, b) ∈ M ↔ M.count (a, b) ≠ 0 := fun a b => by
    rw [← Multiset.count_pos, Nat.pos_iff_ne_zero]
  have hm00 : (0, 0) ∈ M := (m_iff 0 0).mpr (by rw [c00, sd0]; exact Nat.succ_ne_zero _)
  repeat rw [Fin.sum_univ_three]
  have hkeep_k : keepCond false lim (M.erase (0, 0)) ↔ okBound lim k = true := by
    have her : M.erase (0, 0) = KR k := by
      rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero]
    rw [her, keepCond_iff_ok false lim (by simp) hM0, htk0]; simp
  have td00 : (if (0, 0) ∈ M ∧ (0, 0) ∈ M.erase (0, 0) ∧ keepCond false lim ((M.erase (0, 0)).erase (0, 0) + {(0, 0)}) then
        M.count (0, 0) * (M.count (0, 0) - if (0 : Fin 3) = 0 ∧ (0 : Fin 3) = 0 then 1 else 0) else 0) =
      if okBound lim k = true then ((k + 1) % 8) * (((k + 1) % 8) - 1) else 0 := by
    by_cases h2 : (0, 0) ∈ M.erase (0, 0)
    · have her : (M.erase (0, 0)).erase (0, 0) + {(0, 0)} = M.erase (0, 0) := by
        rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h2]
      simp only [hm00, h2, true_and, her, hkeep_k, c00, ↓reduceIte]
    · have hc1 : M.count (0, 0) = 1 := by
        have hpos : 0 < M.count (0, 0) := Multiset.count_pos.mpr hm00
        have hzero : (M.erase (0, 0)).count (0, 0) = 0 := Multiset.count_eq_zero.mpr h2
        rw [Multiset.count_erase_self] at hzero
        exact Nat.le_antisymm (Nat.le_of_sub_eq_zero hzero) hpos
      simp [hm00, h2, ← c00, hc1]
  have td_r : ∀ b : Fin 3, b ≠ 0 →
      (if (0, 0) ∈ M ∧ (0, b) ∈ M.erase (0, 0) ∧ keepCond false lim ((M.erase (0, 0)).erase (0, b) + {(0, b)}) then
        M.count (0, 0) * (M.count (0, b) - if (0 : Fin 3) = 0 ∧ b = 0 then 1 else 0) else 0) =
      if okBound lim k = true then ((k + 1) % 8) * M.count (0, b) else 0 := by
    intro b hb
    have hne : ((0 : Fin 3), b) ≠ (0, 0) := fun h => hb (Prod.mk.inj h).2
    by_cases h2 : (0, b) ∈ M.erase (0, 0)
    · have her : (M.erase (0, 0)).erase (0, b) + {(0, b)} = M.erase (0, 0) := by
        rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h2]
      simp only [hm00, h2, true_and, her, hkeep_k, hb, and_false, ↓reduceIte, Nat.sub_zero, c00]
    · have hc : M.count (0, b) = 0 := by
        have := Multiset.count_eq_zero.mpr h2
        rwa [Multiset.count_erase_of_ne hne] at this
      simp [hm00, h2, hc]
  have td_l : ∀ a : Fin 3, a ≠ 0 →
      (if (a, 0) ∈ M ∧ (0, 0) ∈ M.erase (a, 0) ∧ keepCond false lim ((M.erase (a, 0)).erase (0, 0) + {(a, 0)}) then
        M.count (a, 0) * (M.count (0, 0) - if a = 0 ∧ (0 : Fin 3) = 0 then 1 else 0) else 0) =
      if okBound lim k = true then ((k + 1) % 8) * M.count (a, 0) else 0 := by
    intro a ha
    have hne : (a, (0 : Fin 3)) ≠ (0, 0) := fun h => ha (Prod.mk.inj h).1
    by_cases h1 : (a, 0) ∈ M
    · have h2 : (0, 0) ∈ M.erase (a, 0) := by
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne (Ne.symm hne)]
        exact Multiset.count_pos.mpr hm00
      have her : (M.erase (a, 0)).erase (0, 0) + {(a, 0)} = M.erase (0, 0) := by
        rw [Multiset.erase_comm, add_comm, Multiset.singleton_add,
            Multiset.cons_erase (by rw [← Multiset.count_pos, Multiset.count_erase_of_ne hne]; exact Multiset.count_pos.mpr h1)]
      simp only [h1, h2, true_and, her, hkeep_k, ha, false_and, ↓reduceIte, Nat.sub_zero, c00]
      split_ifs <;> ring
    · simp [h1]
  have td11 : (if (1, 0) ∈ M ∧ (0, 1) ∈ M.erase (1, 0) ∧ keepCond false lim ((M.erase (1, 0)).erase (0, 1) + {(1, 1)}) then
        M.count (1, 0) * (M.count (0, 1) - if (1 : Fin 3) = 0 ∧ (1 : Fin 3) = 0 then 1 else 0) else 0) =
      if (((k + 1) / 512) % 8 != 0 && ((k + 1) / 8) % 8 != 0 && okBound lim (k + 1 + 3576)) = true then
        (((k + 1) / 512) % 8) * (((k + 1) / 8) % 8) else 0 := by
    by_cases h1 : (1, 0) ∈ M
    · have h1' : ((k + 1) / 512) % 8 ≠ 0 := by rw [← c10]; exact (m_iff 1 0).mp h1
      have h2_iff : (0, 1) ∈ M.erase (1, 0) ↔ ((k + 1) / 8) % 8 ≠ 0 := by
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne (by decide), c01, Nat.pos_iff_ne_zero]
      by_cases h2 : (0, 1) ∈ M.erase (1, 0)
      · have h2' := h2_iff.mp h2
        have hkc := keepCond_erase2_add_iff false lim (by simp) hM (1, 1) h1 h2 (by rw [c11, sd4]; exact hvv7)
        have hge : 512 + 8 ≤ k + 1 := by
          have := ge_of_two_digits (by decide : 0 < 8) (by decide : 8 * 8 ∣ 512) h2' h1'
          exact Nat.add_comm 8 512 ▸ this
        have hk : k + 1 - 512 - 8 + 4096 = k + 1 + 3576 := nat_sub_sub_add_add hge (by decide)
        rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_one] at hkc; norm_num only at hkc; rw [hk] at hkc
        simp only [h1, h2, h1', h2', hkc, c10, c01, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, false_and,
          show ((1 : Fin 3) = 0) ↔ False by decide]
      · have h2' : ((k + 1) / 8) % 8 = 0 := Classical.not_not.mp (mt h2_iff.mpr h2)
        simp only [h1, h2, h2', false_and, and_false, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have h1' : ((k + 1) / 512) % 8 = 0 := by rw [← c10]; exact Classical.not_not.mp (mt (m_iff 1 0).mpr h1)
      simp only [h1, h1', false_and, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have td12 : (if (1, 0) ∈ M ∧ (0, 2) ∈ M.erase (1, 0) ∧ keepCond false lim ((M.erase (1, 0)).erase (0, 2) + {(1, 2)}) then
        M.count (1, 0) * (M.count (0, 2) - if (1 : Fin 3) = 0 ∧ (2 : Fin 3) = 0 then 1 else 0) else 0) =
      if (((k + 1) / 512) % 8 != 0 && ((k + 1) / 64) % 8 != 0 && okBound lim (k + 1 + 32192)) = true then
        (((k + 1) / 512) % 8) * (((k + 1) / 64) % 8) else 0 := by
    by_cases h1 : (1, 0) ∈ M
    · have h1' : ((k + 1) / 512) % 8 ≠ 0 := by rw [← c10]; exact (m_iff 1 0).mp h1
      have h2_iff : (0, 2) ∈ M.erase (1, 0) ↔ ((k + 1) / 64) % 8 ≠ 0 := by
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne (by decide), c02, Nat.pos_iff_ne_zero]
      by_cases h2 : (0, 2) ∈ M.erase (1, 0)
      · have h2' := h2_iff.mp h2
        have hkc := keepCond_erase2_add_iff false lim (by simp) hM (1, 2) h1 h2 (by rw [c12, sd5]; exact hvc7)
        have hge : 512 + 64 ≤ k + 1 := by
          have := ge_of_two_digits (by decide : 0 < 64) (by decide : 64 * 8 ∣ 512) h2' h1'
          exact Nat.add_comm 64 512 ▸ this
        have hk : k + 1 - 512 - 64 + 32768 = k + 1 + 32192 := nat_sub_sub_add_add hge (by decide)
        rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
        simp only [h1, h2, h1', h2', hkc, c10, c02, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, false_and,
          show ((1 : Fin 3) = 0) ↔ False by decide]
      · have h2' : ((k + 1) / 64) % 8 = 0 := Classical.not_not.mp (mt h2_iff.mpr h2)
        simp only [h1, h2, h2', false_and, and_false, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have h1' : ((k + 1) / 512) % 8 = 0 := by rw [← c10]; exact Classical.not_not.mp (mt (m_iff 1 0).mpr h1)
      simp only [h1, h1', false_and, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have td21 : (if (2, 0) ∈ M ∧ (0, 1) ∈ M.erase (2, 0) ∧ keepCond false lim ((M.erase (2, 0)).erase (0, 1) + {(2, 1)}) then
        M.count (2, 0) * (M.count (0, 1) - if (2 : Fin 3) = 0 ∧ (1 : Fin 3) = 0 then 1 else 0) else 0) =
      if (((k + 1) / 262144) % 8 != 0 && ((k + 1) / 8) % 8 != 0 && okBound lim (k + 1 + 1835000)) = true then
        (((k + 1) / 262144) % 8) * (((k + 1) / 8) % 8) else 0 := by
    by_cases h1 : (2, 0) ∈ M
    · have h1' : ((k + 1) / 262144) % 8 ≠ 0 := by rw [← c20]; exact (m_iff 2 0).mp h1
      have h2_iff : (0, 1) ∈ M.erase (2, 0) ↔ ((k + 1) / 8) % 8 ≠ 0 := by
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne (by decide), c01, Nat.pos_iff_ne_zero]
      by_cases h2 : (0, 1) ∈ M.erase (2, 0)
      · have h2' := h2_iff.mp h2
        have hkc := keepCond_erase2_add_iff false lim (by simp) hM (2, 1) h1 h2 (by rw [c21, sd7]; exact hcv7)
        have hge : 262144 + 8 ≤ k + 1 := by
          have := ge_of_two_digits (by decide : 0 < 8) (by decide : 8 * 8 ∣ 262144) h2' h1'
          exact Nat.add_comm 8 262144 ▸ this
        have hk : k + 1 - 262144 - 8 + 2097152 = k + 1 + 1835000 := nat_sub_sub_add_add hge (by decide)
        rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
        simp only [h1, h2, h1', h2', hkc, c20, c01, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, false_and,
          show ((2 : Fin 3) = 0) ↔ False by decide]
      · have h2' : ((k + 1) / 8) % 8 = 0 := Classical.not_not.mp (mt h2_iff.mpr h2)
        simp only [h1, h2, h2', false_and, and_false, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have h1' : ((k + 1) / 262144) % 8 = 0 := by rw [← c20]; exact Classical.not_not.mp (mt (m_iff 2 0).mpr h1)
      simp only [h1, h1', false_and, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have td22 : (if (2, 0) ∈ M ∧ (0, 2) ∈ M.erase (2, 0) ∧ keepCond false lim ((M.erase (2, 0)).erase (0, 2) + {(2, 2)}) then
        M.count (2, 0) * (M.count (0, 2) - if (2 : Fin 3) = 0 ∧ (2 : Fin 3) = 0 then 1 else 0) else 0) =
      if (((k + 1) / 262144) % 8 != 0 && ((k + 1) / 64) % 8 != 0 && okBound lim (k + 1 + 16515008)) = true then
        (((k + 1) / 262144) % 8) * (((k + 1) / 64) % 8) else 0 := by
    by_cases h1 : (2, 0) ∈ M
    · have h1' : ((k + 1) / 262144) % 8 ≠ 0 := by rw [← c20]; exact (m_iff 2 0).mp h1
      have h2_iff : (0, 2) ∈ M.erase (2, 0) ↔ ((k + 1) / 64) % 8 ≠ 0 := by
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne (by decide), c02, Nat.pos_iff_ne_zero]
      by_cases h2 : (0, 2) ∈ M.erase (2, 0)
      · have h2' := h2_iff.mp h2
        have hkc := keepCond_erase2_add_iff false lim (by simp) hM (2, 2) h1 h2 (by rw [c22, sd8]; exact hcc7)
        have hge : 262144 + 64 ≤ k + 1 := by
          have := ge_of_two_digits (by decide : 0 < 64) (by decide : 64 * 8 ∣ 262144) h2' h1'
          exact Nat.add_comm 64 262144 ▸ this
        have hk : k + 1 - 262144 - 64 + 16777216 = k + 1 + 16515008 := nat_sub_sub_add_add hge (by decide)
        rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
        simp only [h1, h2, h1', h2', hkc, c20, c02, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, false_and,
          show ((2 : Fin 3) = 0) ↔ False by decide]
      · have h2' : ((k + 1) / 64) % 8 = 0 := Classical.not_not.mp (mt h2_iff.mpr h2)
        simp only [h1, h2, h2', false_and, and_false, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have h1' : ((k + 1) / 262144) % 8 = 0 := by rw [← c20]; exact Classical.not_not.mp (mt (m_iff 2 0).mpr h1)
      simp only [h1, h1', false_and, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have td01 := td_r 1 (by decide)
  have td02 := td_r 2 (by decide)
  have td10 := td_l 1 (by decide)
  have td20 := td_l 2 (by decide)
  rw [td00, td01, td02, td10, td20, td11, td12, td21, td22, c01, c02, c10, c20]
  have hdiag := sum5_mul_ite (okBound lim k) ((k + 1) % 8) ((k + 1) % 8 - 1) ((k + 1) / 8 % 8) ((k + 1) / 64 % 8) ((k + 1) / 512 % 8) ((k + 1) / 262144 % 8)
  linarith only [hdiag]

lemma forwardMass_uc_eq_outMassUC (lim k w : ℕ) (hsafe : safeUC k = true) :
    (if k = revKey k then 1 else 2) * w * forwardMass 0 2 (keepCond false lim) (KR k + {(0, 0)}) =
      outMassUC lim k w := by
  have h_mult : (if k = revKey k then 1 else 2) = (if k == revKey k then 1 else 2) :=
    (canon_mult_eq k).symm
  unfold outMassUC forwardMass
  dsimp only
  rw [← h_mult]
  congr 1
  have hlin := forwardMass_uc_lin lim k hsafe
  have hquad := forwardMass_uc_quad lim k hsafe
  dsimp only at hlin hquad
  rw [hlin, hquad]
  ring

lemma uc_step_sound (prev next : BST) (lim : ℕ)
    (hprev : (BST.checkSortedCanonMass safeUC false 0 false 0 prev).1 = true)
    (hnext : checkSortedMass safeV next (sumOutUC lim prev) = true)
    (hpred : checkPredUC prev lim next = true) :
    ∀ M : S3, evalT next M = stepUC_fn lim prev M := by
  unfold checkSortedMass at hnext
  dsimp only at hnext
  simp only [Bool.and_eq_true, beq_iff_eq] at hnext
  rcases hnext with ⟨hnext_ok, hnext_mass⟩
  have hp_spec := checkSortedCanonMass_spec safeUC prev false 0 false 0 hprev
  have hn_spec := checkSortedCanonMass_spec safeV next false 0 false 0 hnext_ok
  have hpred_spec := checkPredUC_spec prev lim next hpred
  have hp_lt : ∀ q ∈ prev.fullKeys, q < 134217728 :=
    fullKeys_lt (fun _ => safeUC_lt) (fun p hp => (hp_spec.1 p hp).2.2.2)
  have hn_lt : ∀ q ∈ next.fullKeys, q < 134217728 :=
    fullKeys_lt (fun _ => safeV_lt) (fun p hp => (hn_spec.1 p hp).2.2.2)
  let S_g : Finset S3 := prev.fullKeys.image (fun k => KR k + {(0, 0)})
  let S_next : Finset S3 := next.fullKeys.image KR
  have hsupp_g : ∀ N, N ∉ S_g → gPlusU prev N = 0 := by
    intro N hnot
    unfold gPlusU
    by_cases h0 : (0, 0) ∈ N
    · simp only [h0, ↓reduceIte]
      apply evalT_supp_fullKeys prev (fun _ => safeUC_lt) hprev
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
      rw [hkeq, add_comm, Multiset.singleton_add, Multiset.cons_erase h0]
    · simp [h0]
  have hsupp_next := evalT_supp_fullKeys next (fun _ => safeV_lt) hnext_ok
  have hmatch : ∀ M ∈ S_next, stepUC_fn lim prev M = evalT next M := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨q, hq, rfl⟩
    simp only [BST.fullKeys, BST.keys, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨k, ⟨p, hp, rfl⟩, rfl⟩
    · have hps := hn_spec.1 p hp
      have hpr := hpred_spec p hp
      rw [stepUC_eq_predUC prev lim p.1 hps.2.2.2 hpr.1, hpr.2,
          evalT_KR next (safeV_lt hps.2.2.2), BST.get_eq_val next hp hps.2.2.1 (hn_spec.2.1 p hp)]
    · have hps := hn_spec.1 p hp
      have hpr := hpred_spec p hp
      rw [KR_revKey (safeV_lt hps.2.2.2), stepUC_fn_revM, evalT_revM,
          stepUC_eq_predUC prev lim p.1 hps.2.2.2 hpr.1, hpr.2,
          evalT_KR next (safeV_lt hps.2.2.2), BST.get_eq_val next hp hps.2.2.1 (hn_spec.2.1 p hp)]
  have hinj_n : Set.InjOn KR (next.fullKeys : Set ℕ) := by
    intro a ha b hb hab
    have := congrArg toKey hab
    rwa [toKey_KR (hn_lt a ha), toKey_KR (hn_lt b hb)] at this
  have hinj_g : Set.InjOn (fun k => KR k + {(0, 0)}) (prev.fullKeys : Set ℕ) := by
    intro a ha b hb hab
    have her : (KR a + {(0, 0)}).erase (0, 0) = (KR b + {(0, 0)}).erase (0, 0) := congrArg (fun M => M.erase (0, 0)) hab
    simp only [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero] at her
    have := congrArg toKey her
    rwa [toKey_KR (hp_lt a ha), toKey_KR (hp_lt b hb)] at this
  have hsum_next : ∑ M ∈ S_next, evalT next M = (BST.checkSortedCanonMass safeV false 0 false 0 next).2 := by
    rw [Finset.sum_image hinj_n]
    have hcongr : ∑ q ∈ next.fullKeys, evalT next (KR q) = ∑ q ∈ next.fullKeys, next.get q :=
      Finset.sum_congr rfl (fun q hq => evalT_KR next (hn_lt q hq))
    rw [hcongr, sum_fullKeys_eq next (fun p hp => safeV_lt (hn_spec.1 p hp).2.2.2)
        (fun p hp => (hn_spec.1 p hp).2.2.1) hn_spec.2.2.2.1 next.get
        (fun p hp => BST.get_revKey next (safeV_lt (hn_spec.1 p hp).2.2.2)), hn_spec.2.2.2.2]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [BST.get_eq_val next hp (hn_spec.1 p hp).2.2.1 (hn_spec.2.1 p hp)]
  have hsum_prev : ∑ M₀ ∈ S_g, gPlusU prev M₀ * forwardMass 0 2 (keepCond false lim) M₀ = sumOutUC lim prev := by
    rw [Finset.sum_image hinj_g]
    have hcongr : ∑ q ∈ prev.fullKeys, gPlusU prev (KR q + {(0, 0)}) * forwardMass 0 2 (keepCond false lim) (KR q + {(0, 0)}) =
        ∑ q ∈ prev.fullKeys, prev.get q * forwardMass 0 2 (keepCond false lim) (KR q + {(0, 0)}) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hm0 : (0, 0) ∈ KR q + {(0, 0)} := Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
      have her0 : (KR q + {(0, 0)}).erase (0, 0) = KR q := by
        rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero]
      simp only [gPlusU, hm0, her0, ↓reduceIte, evalT_KR prev (hp_lt q hq)]
    rw [hcongr]
    rw [sum_fullKeys_eq prev (fun p hp => safeUC_lt (hp_spec.1 p hp).2.2.2)
        (fun p hp => (hp_spec.1 p hp).2.2.1) hp_spec.2.2.2.1
        (fun q => prev.get q * forwardMass 0 2 (keepCond false lim) (KR q + {(0, 0)}))
        (fun p hp => by
          have hlt := safeUC_lt (hp_spec.1 p hp).2.2.2
          rw [BST.get_revKey prev hlt, KR_revKey hlt]
          have heq : revM (KR p.1) + {(0, 0)} = revM (KR p.1 + {(0, 0)}) := by rw [revM_add, revM_singleton]
          rw [heq, forwardMass_revM 0 2 (keepCond false lim) (keepCond_revM false lim)])]
    rw [sumOutUC_eq_list]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [BST.get_eq_val prev hp (hp_spec.1 p hp).2.2.1 (hp_spec.2.1 p hp), ← mul_assoc]
    exact forwardMass_uc_eq_outMassUC lim p.1 p.2 (hp_spec.1 p hp).2.2.2
  exact step_from_mass_conservation 0 2 (by decide) (keepCond false lim) (gPlusU prev) S_g hsupp_g
    next S_next hsupp_next hmatch (by rw [hsum_next, hnext_mass, hsum_prev])

end A179967H0Cert
