import Conjectures.Oeis.A179967.H0CertTheory1

noncomputable section

namespace A179967H0Cert

open List


lemma stepV_eq_predV (prev : BST) (isLast : Bool) (lim : ℕ) (hlim : isLast = true → lim = 1) (k : ℕ)
    (hsafe : safeFinal k = true)
    (hok : (if isLast then okFinal k else okBound lim k) = true) :
    stepV_fn isLast lim prev (KR k) = predV prev k := by
  have hlt : k < 134217728 := safeFinal_lt hsafe
  have hM : smallM (KR k) := KR_small k
  have htk : toKey (KR k) = k := toKey_KR hlt
  have hkeep : keepCond isLast lim (KR k) := by
    rw [keepCond_iff_ok isLast lim hlim hM]; rw [htk]; exact hok
  unfold stepV_fn
  simp only [hkeep, ↓reduceIte]
  unfold safeFinal at hsafe
  simp only [Bool.and_eq_true, blt_iff] at hsafe
  rcases hsafe with ⟨⟨⟨⟨⟨_, huc7⟩, hvc7⟩, hcu7⟩, hcv7⟩, hcc7⟩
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
  unfold stR predV
  dsimp only
  repeat rw [Fin.sum_univ_three]
  have t_ww : (if (1, 1) ∈ M then evalT prev (M.erase (1, 1)) else 0) =
      if ((k / 4096) % 8 != 0) = true then prev.get (k - 4096) else 0 := by
    by_cases h11 : (1, 1) ∈ M
    · have h11' : (k / 4096) % 8 ≠ 0 := by rw [← c11]; exact (m_iff 1 1).mp h11
      have h1 := toKey_erase M (1, 1) h11
      have htk_er : toKey (M.erase (1, 1)) = k - 4096 := by
        rw [htk] at h1; dsimp only [Fin.val_one] at h1; exact Nat.eq_sub_of_add_eq h1
      have hsm := smallM_erase hM (1, 1)
      simp only [h11, h11', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, evalT, hsm, htk_er]
    · have h11' : (k / 4096) % 8 = 0 := by rw [← c11]; exact Classical.not_not.mp (mt (m_iff 1 1).mpr h11)
      simp [h11, h11']
  have t_l0 : (if (0, 1) ∈ M then (M.count (0, 2) + 1) * evalT prev (M.erase (0, 1) + {(0, 2)}) else 0) =
      if ((k / 8) % 8 != 0) = true then prev.get (k + 56) * ((k / 64) % 8 + 1) else 0 := by
    by_cases h01 : (0, 1) ∈ M
    · have h01' : (k / 8) % 8 ≠ 0 := by rw [← c01]; exact (m_iff 0 1).mp h01
      rw [ite_eq_left_iff.mpr (fun h => absurd h01 h), evalT_erase_add_val prev hM (0, 2) h01 (by rw [c02]; exact huc7), htk, c02]
      simp only [h01', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; rw [Nat.mul_comm]
      apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_add_add (ge_of_div_mod_ne_zero h01') ?_; decide
    · have h01' : (k / 8) % 8 = 0 := by rw [← c01]; exact Classical.not_not.mp (mt (m_iff 0 1).mpr h01)
      simp [h01, h01']
  have t_l1 : (if (1, 1) ∈ M then (M.count (1, 2) + 1) * evalT prev (M.erase (1, 1) + {(1, 2)}) else 0) =
      if ((k / 4096) % 8 != 0) = true then prev.get (k + 28672) * ((k / 32768) % 8 + 1) else 0 := by
    by_cases h11 : (1, 1) ∈ M
    · have h11' : (k / 4096) % 8 ≠ 0 := by rw [← c11]; exact (m_iff 1 1).mp h11
      rw [ite_eq_left_iff.mpr (fun h => absurd h11 h), evalT_erase_add_val prev hM (1, 2) h11 (by rw [c12]; exact hvc7), htk, c12]
      simp only [h11', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; rw [Nat.mul_comm]
      apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_add_add (ge_of_div_mod_ne_zero h11') ?_; decide
    · have h11' : (k / 4096) % 8 = 0 := by rw [← c11]; exact Classical.not_not.mp (mt (m_iff 1 1).mpr h11)
      simp [h11, h11']
  have t_l2 : (if (2, 1) ∈ M then (M.count (2, 2) + 1) * evalT prev (M.erase (2, 1) + {(2, 2)}) else 0) =
      if ((k / 2097152) % 8 != 0) = true then prev.get (k + 14680064) * (k / 16777216 + 1) else 0 := by
    by_cases h21 : (2, 1) ∈ M
    · have h21' : (k / 2097152) % 8 ≠ 0 := by rw [← c21]; exact (m_iff 2 1).mp h21
      rw [ite_eq_left_iff.mpr (fun h => absurd h21 h), evalT_erase_add_val prev hM (2, 2) h21 (by rw [c22]; exact hcc7), htk, c22]
      simp only [h21', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; rw [Nat.mul_comm]
      apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_add_add (ge_of_div_mod_ne_zero h21') ?_; decide
    · have h21' : (k / 2097152) % 8 = 0 := by rw [← c21]; exact Classical.not_not.mp (mt (m_iff 2 1).mpr h21)
      simp [h21, h21']
  have t_r0 : (if (1, 0) ∈ M then (M.count (2, 0) + 1) * evalT prev (M.erase (1, 0) + {(2, 0)}) else 0) =
      if ((k / 512) % 8 != 0) = true then prev.get (k + 261632) * ((k / 262144) % 8 + 1) else 0 := by
    by_cases h10 : (1, 0) ∈ M
    · have h10' : (k / 512) % 8 ≠ 0 := by rw [← c10]; exact (m_iff 1 0).mp h10
      rw [ite_eq_left_iff.mpr (fun h => absurd h10 h), evalT_erase_add_val prev hM (2, 0) h10 (by rw [c20]; exact hcu7), htk, c20]
      simp only [h10', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; rw [Nat.mul_comm]
      apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_add_add (ge_of_div_mod_ne_zero h10') ?_; decide
    · have h10' : (k / 512) % 8 = 0 := by rw [← c10]; exact Classical.not_not.mp (mt (m_iff 1 0).mpr h10)
      simp [h10, h10']
  have t_r1 : (if (1, 1) ∈ M then (M.count (2, 1) + 1) * evalT prev (M.erase (1, 1) + {(2, 1)}) else 0) =
      if ((k / 4096) % 8 != 0) = true then prev.get (k + 2093056) * ((k / 2097152) % 8 + 1) else 0 := by
    by_cases h11 : (1, 1) ∈ M
    · have h11' : (k / 4096) % 8 ≠ 0 := by rw [← c11]; exact (m_iff 1 1).mp h11
      rw [ite_eq_left_iff.mpr (fun h => absurd h11 h), evalT_erase_add_val prev hM (2, 1) h11 (by rw [c21]; exact hcv7), htk, c21]
      simp only [h11', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; rw [Nat.mul_comm]
      apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_add_add (ge_of_div_mod_ne_zero h11') ?_; decide
    · have h11' : (k / 4096) % 8 = 0 := by rw [← c11]; exact Classical.not_not.mp (mt (m_iff 1 1).mpr h11)
      simp [h11, h11']
  have t_r2 : (if (1, 2) ∈ M then (M.count (2, 2) + 1) * evalT prev (M.erase (1, 2) + {(2, 2)}) else 0) =
      if ((k / 32768) % 8 != 0) = true then prev.get (k + 16744448) * (k / 16777216 + 1) else 0 := by
    by_cases h12 : (1, 2) ∈ M
    · have h12' : (k / 32768) % 8 ≠ 0 := by rw [← c12]; exact (m_iff 1 2).mp h12
      rw [ite_eq_left_iff.mpr (fun h => absurd h12 h), evalT_erase_add_val prev hM (2, 2) h12 (by rw [c22]; exact hcc7), htk, c22]
      simp only [h12', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; rw [Nat.mul_comm]
      apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_add_add (ge_of_div_mod_ne_zero h12') ?_; decide
    · have h12' : (k / 32768) % 8 = 0 := by rw [← c12]; exact Classical.not_not.mp (mt (m_iff 1 2).mpr h12)
      simp [h12, h12']
  have hsm_p22 : smallM (M + {(2, 2)}) := smallM_add_singleton hM (by rw [c22]; exact hcc7)
  have htk_p22 : toKey (M + {(2, 2)}) = k + 16777216 := by
    rw [toKey_add_singleton, htk]; norm_num
  have t_d22 : (if (2, 2) ∈ M then
        let Q := M.erase (2, 2) + {(2, 2)} + {(2, 2)}
        Q.count (2, 2) * (Q.count (2, 2) - if (2 : Fin 3) = 2 ∧ (2 : Fin 3) = 2 then 1 else 0) * evalT prev Q
      else 0) = prev.get (k + 16777216) * ((k / 16777216 + 1) * (k / 16777216)) := by
    by_cases h22 : (2, 2) ∈ M
    · have hQ : M.erase (2, 2) + {(2, 2)} + {(2, 2)} = M + {(2, 2)} := by
        rw [add_comm (M.erase (2, 2)), Multiset.singleton_add, Multiset.cons_erase h22]
      simp only [h22, and_self, ↓reduceIte, hQ, evalT, hsm_p22, htk_p22, Multiset.count_add, Multiset.count_singleton_self, c22, Nat.add_sub_cancel]; ring
    · have h22' : k / 16777216 = 0 := by rw [← c22]; exact Classical.not_not.mp (mt (m_iff 2 2).mpr h22)
      simp [h22, h22']
  have t_diag_r : ∀ b : Fin 3, b ≠ 2 →
      (if (2, b) ∈ M then
        let Q := M.erase (2, b) + {(2, 2)} + {(2, b)}
        Q.count (2, 2) * (Q.count (2, b) - if (2 : Fin 3) = 2 ∧ b = 2 then 1 else 0) * evalT prev Q
      else 0) = prev.get (k + 16777216) * ((k / 16777216 + 1) * M.count (2, b)) := by
    intro b hb
    by_cases hmem : (2, b) ∈ M
    · have hQ : M.erase (2, b) + {(2, 2)} + {(2, b)} = M + {(2, 2)} := by
        rw [add_assoc, add_comm ({(2, 2)} : S3), ← add_assoc, add_comm (M.erase (2, b)),
            Multiset.singleton_add, Multiset.cons_erase hmem]
      have hne : ((2 : Fin 3), b) ≠ (2, 2) := fun h => hb (Prod.mk.inj h).2
      simp only [hmem, hb, and_false, ↓reduceIte, Nat.sub_zero, hQ, evalT, hsm_p22, htk_p22,
        Multiset.count_add, Multiset.count_singleton_self, Multiset.count_singleton, hne, add_zero, c22]
      ring
    · have hc : M.count (2, b) = 0 := Classical.not_not.mp (mt (m_iff 2 b).mpr hmem)
      simp [hmem, hc]
  have t_diag_l : ∀ a : Fin 3, a ≠ 2 →
      (if (a, 2) ∈ M then
        let Q := M.erase (a, 2) + {(a, 2)} + {(2, 2)}
        Q.count (a, 2) * (Q.count (2, 2) - if a = 2 ∧ (2 : Fin 3) = 2 then 1 else 0) * evalT prev Q
      else 0) = prev.get (k + 16777216) * ((k / 16777216 + 1) * M.count (a, 2)) := by
    intro a ha
    by_cases hmem : (a, 2) ∈ M
    · have hQ : M.erase (a, 2) + {(a, 2)} + {(2, 2)} = M + {(2, 2)} := by
        rw [add_comm (M.erase (a, 2)), Multiset.singleton_add, Multiset.cons_erase hmem]
      have hne : (a, (2 : Fin 3)) ≠ (2, 2) := fun h => ha (Prod.mk.inj h).1
      simp only [hmem, ha, false_and, ↓reduceIte, Nat.sub_zero, hQ, evalT, hsm_p22, htk_p22,
        Multiset.count_add, Multiset.count_singleton_self, Multiset.count_singleton, hne, add_zero, c22]
      ring
    · have hc : M.count (a, 2) = 0 := Classical.not_not.mp (mt (m_iff a 2).mpr hmem)
      simp [hmem, hc]
  have t_d00 : (if (0, 0) ∈ M then
        let Q := M.erase (0, 0) + {(0, 2)} + {(2, 0)}
        Q.count (0, 2) * (Q.count (2, 0) - if (0 : Fin 3) = 2 ∧ (0 : Fin 3) = 2 then 1 else 0) * evalT prev Q
      else 0) = if (k % 8 != 0) = true then prev.get (k + 262207) * (((k / 64) % 8 + 1) * ((k / 262144) % 8 + 1)) else 0 := by
    by_cases h00 : (0, 0) ∈ M
    · have h00' : k % 8 ≠ 0 := by rw [← c00]; exact (m_iff 0 0).mp h00
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd h00 h), evalT_erase_add2_val prev hM (0, 2) (2, 0) h00 (by rw [c02]; exact huc7) (by rw [c20]; exact hcu7), htk]
      simp only [Multiset.count_add, Multiset.count_erase_of_ne (by decide : ((0 : Fin 3), (2 : Fin 3)) ≠ (0, 0)),
        Multiset.count_erase_of_ne (by decide : ((2 : Fin 3), (0 : Fin 3)) ≠ (0, 0)), Multiset.count_singleton, c02, c20,
        h00', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
        show ((0 : Fin 3), (2 : Fin 3)) = (2, 0) ↔ False by decide,
        show ((2 : Fin 3), (0 : Fin 3)) = (0, 2) ↔ False by decide,
        show ((0 : Fin 3) = 2) ↔ False by decide, and_false, false_and, add_zero, Nat.sub_zero]
      rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get
      have h1 : 1 ≤ k := ge_of_div_mod_ne_zero (by simpa using h00')
      refine nat_sub_add2_add h1 ?_; decide
    · have h00' : k % 8 = 0 := by rw [← c00]; exact Classical.not_not.mp (mt (m_iff 0 0).mpr h00)
      simp [h00, h00']
  have t_d01 : (if (0, 1) ∈ M then
        let Q := M.erase (0, 1) + {(0, 2)} + {(2, 1)}
        Q.count (0, 2) * (Q.count (2, 1) - if (0 : Fin 3) = 2 ∧ (1 : Fin 3) = 2 then 1 else 0) * evalT prev Q
      else 0) = if ((k / 8) % 8 != 0) = true then prev.get (k + 2097208) * (((k / 64) % 8 + 1) * ((k / 2097152) % 8 + 1)) else 0 := by
    by_cases h01 : (0, 1) ∈ M
    · have h01' : (k / 8) % 8 ≠ 0 := by rw [← c01]; exact (m_iff 0 1).mp h01
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd h01 h), evalT_erase_add2_val prev hM (0, 2) (2, 1) h01 (by rw [c02]; exact huc7) (by rw [c21]; exact hcv7), htk]
      simp only [Multiset.count_add, Multiset.count_erase_of_ne (by decide : ((0 : Fin 3), (2 : Fin 3)) ≠ (0, 1)),
        Multiset.count_erase_of_ne (by decide : ((2 : Fin 3), (1 : Fin 3)) ≠ (0, 1)), Multiset.count_singleton, c02, c21,
        h01', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
        show ((0 : Fin 3), (2 : Fin 3)) = (2, 1) ↔ False by decide,
        show ((2 : Fin 3), (1 : Fin 3)) = (0, 2) ↔ False by decide,
        show ((0 : Fin 3) = 2) ↔ False by decide, and_false, false_and, add_zero, Nat.sub_zero]
      rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_add2_add (ge_of_div_mod_ne_zero h01') ?_; decide
    · have h01' : (k / 8) % 8 = 0 := by rw [← c01]; exact Classical.not_not.mp (mt (m_iff 0 1).mpr h01)
      simp [h01, h01']
  have t_d10 : (if (1, 0) ∈ M then
        let Q := M.erase (1, 0) + {(1, 2)} + {(2, 0)}
        Q.count (1, 2) * (Q.count (2, 0) - if (1 : Fin 3) = 2 ∧ (0 : Fin 3) = 2 then 1 else 0) * evalT prev Q
      else 0) = if ((k / 512) % 8 != 0) = true then prev.get (k + 294400) * (((k / 32768) % 8 + 1) * ((k / 262144) % 8 + 1)) else 0 := by
    by_cases h10 : (1, 0) ∈ M
    · have h10' : (k / 512) % 8 ≠ 0 := by rw [← c10]; exact (m_iff 1 0).mp h10
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd h10 h), evalT_erase_add2_val prev hM (1, 2) (2, 0) h10 (by rw [c12]; exact hvc7) (by rw [c20]; exact hcu7), htk]
      simp only [Multiset.count_add, Multiset.count_erase_of_ne (by decide : ((1 : Fin 3), (2 : Fin 3)) ≠ (1, 0)),
        Multiset.count_erase_of_ne (by decide : ((2 : Fin 3), (0 : Fin 3)) ≠ (1, 0)), Multiset.count_singleton, c12, c20,
        h10', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
        show ((1 : Fin 3), (2 : Fin 3)) = (2, 0) ↔ False by decide,
        show ((2 : Fin 3), (0 : Fin 3)) = (1, 2) ↔ False by decide,
        show ((1 : Fin 3) = 2) ↔ False by decide, and_false, false_and, add_zero, Nat.sub_zero]
      rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_add2_add (ge_of_div_mod_ne_zero h10') ?_; decide
    · have h10' : (k / 512) % 8 = 0 := by rw [← c10]; exact Classical.not_not.mp (mt (m_iff 1 0).mpr h10)
      simp [h10, h10']
  have t_d11 : (if (1, 1) ∈ M then
        let Q := M.erase (1, 1) + {(1, 2)} + {(2, 1)}
        Q.count (1, 2) * (Q.count (2, 1) - if (1 : Fin 3) = 2 ∧ (1 : Fin 3) = 2 then 1 else 0) * evalT prev Q
      else 0) = if ((k / 4096) % 8 != 0) = true then prev.get (k + 2125824) * (((k / 32768) % 8 + 1) * ((k / 2097152) % 8 + 1)) else 0 := by
    by_cases h11 : (1, 1) ∈ M
    · have h11' : (k / 4096) % 8 ≠ 0 := by rw [← c11]; exact (m_iff 1 1).mp h11
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd h11 h), evalT_erase_add2_val prev hM (1, 2) (2, 1) h11 (by rw [c12]; exact hvc7) (by rw [c21]; exact hcv7), htk]
      simp only [Multiset.count_add, Multiset.count_erase_of_ne (by decide : ((1 : Fin 3), (2 : Fin 3)) ≠ (1, 1)),
        Multiset.count_erase_of_ne (by decide : ((2 : Fin 3), (1 : Fin 3)) ≠ (1, 1)), Multiset.count_singleton, c12, c21,
        h11', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
        show ((1 : Fin 3), (2 : Fin 3)) = (2, 1) ↔ False by decide,
        show ((2 : Fin 3), (1 : Fin 3)) = (1, 2) ↔ False by decide,
        show ((1 : Fin 3) = 2) ↔ False by decide, and_false, false_and, add_zero, Nat.sub_zero]
      rw [Nat.mul_comm]; apply congrArg (· * _); apply congrArg prev.get; refine nat_sub_add2_add (ge_of_div_mod_ne_zero h11') ?_; decide
    · have h11' : (k / 4096) % 8 = 0 := by rw [← c11]; exact Classical.not_not.mp (mt (m_iff 1 1).mpr h11)
      simp [h11, h11']
  have t_d20 := t_diag_r 0 (by decide)
  have t_d21 := t_diag_r 1 (by decide)
  have t_d02 := t_diag_l 0 (by decide)
  have t_d12 := t_diag_l 1 (by decide)
  rw [t_ww, t_l0, t_l1, t_l2, t_r0, t_r1, t_r2, t_d22, t_d20, t_d21, t_d02, t_d12, t_d00, t_d01, t_d10, t_d11, c02, c12, c20, c21]
  ring

lemma forwardMass_v_eq_outMassV (isLast : Bool) (lim : ℕ) (hlim : isLast = true → lim = 1) (k w : ℕ) (hsafe : safeV k = true) :
    (if k = revKey k then 1 else 2) * w * forwardMass 2 1 (keepCond isLast lim) (KR k) =
      outMassV isLast lim k w := by
  unfold safeV at hsafe
  simp only [Bool.and_eq_true, Bool.or_eq_true, blt_iff, beq_iff_eq] at hsafe
  rcases hsafe with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, huu_or⟩, huv7⟩, huc7⟩, hvu7⟩, hvv7⟩, hvc7⟩, hcu7⟩, hcv7⟩, hcc7⟩
  have hM : smallM (KR k) := KR_small k
  have htk : toKey (KR k) = k := toKey_KR hlt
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
  have h_mult : (if k = revKey k then 1 else 2) = (if k == revKey k then 1 else 2) :=
    (canon_mult_eq k).symm
  unfold outMassV
  dsimp only
  rw [← h_mult]
  congr 1
  let ok := if isLast then okFinal else okBound lim
  unfold forwardMass
  repeat rw [Fin.sum_univ_three]
  have t1 : (if keepCond isLast lim (M + {(1, 1)}) then 1 else 0) =
      if ok (k + 4096) = true then 1 else 0 := by
    have hsm := smallM_add_singleton hM (by rw [c11]; exact hvv7)
    have hkc := keepCond_iff_ok isLast lim hlim hsm
    rw [toKey_add_singleton, htk] at hkc; dsimp only [Fin.val_one] at hkc; norm_num only at hkc
    simp only [hkc]; cases isLast <;> rfl
  have t2 : (if (0, 2) ∈ M ∧ keepCond isLast lim (M.erase (0, 2) + {(0, 1)}) then M.count (0, 2) else 0) =
      if ((k / 64) % 8 != 0 && ok (k - 56)) = true then (k / 64) % 8 else 0 := by
    by_cases h : (0, 2) ∈ M
    · have h' : (k / 64) % 8 ≠ 0 := by rw [← c02]; exact (m_iff 0 2).mp h
      have hkc := keepCond_erase_add_iff isLast lim hlim hM (0, 1) h (by rw [c01]; exact huv7)
      have hk : k - 64 + 8 = k - 56 := nat_sub_add_sub (ge_of_div_mod_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c02, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      cases isLast <;> rfl
    · have h' : (k / 64) % 8 = 0 := by rw [← c02]; exact Classical.not_not.mp (mt (m_iff 0 2).mpr h)
      simp [h, h']
  have t3 : (if (1, 2) ∈ M ∧ keepCond isLast lim (M.erase (1, 2) + {(1, 1)}) then M.count (1, 2) else 0) =
      if ((k / 32768) % 8 != 0 && ok (k - 28672)) = true then (k / 32768) % 8 else 0 := by
    by_cases h : (1, 2) ∈ M
    · have h' : (k / 32768) % 8 ≠ 0 := by rw [← c12]; exact (m_iff 1 2).mp h
      have hkc := keepCond_erase_add_iff isLast lim hlim hM (1, 1) h (by rw [c11]; exact hvv7)
      have hk : k - 32768 + 4096 = k - 28672 := nat_sub_add_sub (ge_of_div_mod_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c12, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      cases isLast <;> rfl
    · have h' : (k / 32768) % 8 = 0 := by rw [← c12]; exact Classical.not_not.mp (mt (m_iff 1 2).mpr h)
      simp [h, h']
  have t4 : (if (2, 2) ∈ M ∧ keepCond isLast lim (M.erase (2, 2) + {(2, 1)}) then M.count (2, 2) else 0) =
      if (k / 16777216 != 0 && ok (k - 14680064)) = true then k / 16777216 else 0 := by
    by_cases h : (2, 2) ∈ M
    · have h' : k / 16777216 ≠ 0 := by rw [← c22]; exact (m_iff 2 2).mp h
      have hkc := keepCond_erase_add_iff isLast lim hlim hM (2, 1) h (by rw [c21]; exact hcv7)
      have hk : k - 16777216 + 2097152 = k - 14680064 := nat_sub_add_sub (ge_of_div_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c22, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      cases isLast <;> rfl
    · have h' : k / 16777216 = 0 := by rw [← c22]; exact Classical.not_not.mp (mt (m_iff 2 2).mpr h)
      simp [h, h']
  have t5 : (if (2, 0) ∈ M ∧ keepCond isLast lim (M.erase (2, 0) + {(1, 0)}) then M.count (2, 0) else 0) =
      if ((k / 262144) % 8 != 0 && ok (k - 261632)) = true then (k / 262144) % 8 else 0 := by
    by_cases h : (2, 0) ∈ M
    · have h' : (k / 262144) % 8 ≠ 0 := by rw [← c20]; exact (m_iff 2 0).mp h
      have hkc := keepCond_erase_add_iff isLast lim hlim hM (1, 0) h (by rw [c10]; exact hvu7)
      have hk : k - 262144 + 512 = k - 261632 := nat_sub_add_sub (ge_of_div_mod_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c20, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      cases isLast <;> rfl
    · have h' : (k / 262144) % 8 = 0 := by rw [← c20]; exact Classical.not_not.mp (mt (m_iff 2 0).mpr h)
      simp [h, h']
  have t6 : (if (2, 1) ∈ M ∧ keepCond isLast lim (M.erase (2, 1) + {(1, 1)}) then M.count (2, 1) else 0) =
      if ((k / 2097152) % 8 != 0 && ok (k - 2093056)) = true then (k / 2097152) % 8 else 0 := by
    by_cases h : (2, 1) ∈ M
    · have h' : (k / 2097152) % 8 ≠ 0 := by rw [← c21]; exact (m_iff 2 1).mp h
      have hkc := keepCond_erase_add_iff isLast lim hlim hM (1, 1) h (by rw [c11]; exact hvv7)
      have hk : k - 2097152 + 4096 = k - 2093056 := nat_sub_add_sub (ge_of_div_mod_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c21, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      cases isLast <;> rfl
    · have h' : (k / 2097152) % 8 = 0 := by rw [← c21]; exact Classical.not_not.mp (mt (m_iff 2 1).mpr h)
      simp [h, h']
  have t7 : (if (2, 2) ∈ M ∧ keepCond isLast lim (M.erase (2, 2) + {(1, 2)}) then M.count (2, 2) else 0) =
      if (k / 16777216 != 0 && ok (k - 16744448)) = true then k / 16777216 else 0 := by
    by_cases h : (2, 2) ∈ M
    · have h' : k / 16777216 ≠ 0 := by rw [← c22]; exact (m_iff 2 2).mp h
      have hkc := keepCond_erase_add_iff isLast lim hlim hM (1, 2) h (by rw [c12]; exact hvc7)
      have hk : k - 16777216 + 32768 = k - 16744448 := nat_sub_add_sub (ge_of_div_ne_zero h') (by decide)
      rw [htk] at hkc; dsimp only [Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
      simp only [h, h', hkc, c22, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      cases isLast <;> rfl
    · have h' : k / 16777216 = 0 := by rw [← c22]; exact Classical.not_not.mp (mt (m_iff 2 2).mpr h)
      simp [h, h']
  have hkeep_er22 : (2, 2) ∈ M → (keepCond isLast lim (M.erase (2, 2)) ↔ ok (k - 16777216) = true) := by
    intro h22
    have hsm := smallM_erase hM (2, 2)
    have h1 := toKey_erase M (2, 2) h22
    rw [keepCond_iff_ok isLast lim hlim hsm]
    have hk : toKey (M.erase (2, 2)) = k - 16777216 := by
      rw [htk] at h1; dsimp only [Fin.val_two] at h1; exact Nat.eq_sub_of_add_eq h1
    cases isLast <;> simp [ok, hk]
  have td22 : (if (2, 2) ∈ M ∧ (2, 2) ∈ M.erase (2, 2) ∧ keepCond isLast lim ((M.erase (2, 2)).erase (2, 2) + {(2, 2)}) then
        M.count (2, 2) * (M.count (2, 2) - if (2 : Fin 3) = 2 ∧ (2 : Fin 3) = 2 then 1 else 0) else 0) =
      if ok (k - 16777216) = true then (k / 16777216) * (k / 16777216 - 1) else 0 := by
    by_cases h1 : (2, 2) ∈ M
    · by_cases h2 : (2, 2) ∈ M.erase (2, 2)
      · have her : (M.erase (2, 2)).erase (2, 2) + {(2, 2)} = M.erase (2, 2) := by
          rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h2]
        simp only [h1, h2, true_and, her, hkeep_er22 h1, c22, ↓reduceIte]
      · have hc : M.count (2, 2) = 1 := by
          have hpos : 0 < M.count (2, 2) := Multiset.count_pos.mpr h1
          have hz : (M.erase (2, 2)).count (2, 2) = 0 := Multiset.count_eq_zero.mpr h2
          rw [Multiset.count_erase_self] at hz
          exact Nat.le_antisymm (Nat.le_of_sub_eq_zero hz) hpos
        simp [h1, h2, ← c22, hc]
    · have hc : k / 16777216 = 0 := by rw [← c22]; exact Multiset.count_eq_zero.mpr h1
      simp [h1, hc]
  have td_r : ∀ b : Fin 3, b ≠ 2 →
      (if (2, 2) ∈ M ∧ (2, b) ∈ M.erase (2, 2) ∧ keepCond isLast lim ((M.erase (2, 2)).erase (2, b) + {(2, b)}) then
        M.count (2, 2) * (M.count (2, b) - if (2 : Fin 3) = 2 ∧ b = 2 then 1 else 0) else 0) =
      if ok (k - 16777216) = true then (k / 16777216) * M.count (2, b) else 0 := by
    intro b hb
    have hne : ((2 : Fin 3), b) ≠ (2, 2) := fun h => hb (Prod.mk.inj h).2
    by_cases h1 : (2, 2) ∈ M
    · by_cases h2 : (2, b) ∈ M.erase (2, 2)
      · have her : (M.erase (2, 2)).erase (2, b) + {(2, b)} = M.erase (2, 2) := by
          rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h2]
        simp only [h1, h2, true_and, her, hkeep_er22 h1, hb, and_false, ↓reduceIte, Nat.sub_zero, c22]
      · have hc : M.count (2, b) = 0 := by
          have := Multiset.count_eq_zero.mpr h2
          rwa [Multiset.count_erase_of_ne hne] at this
        simp [h1, h2, hc]
    · have hc : k / 16777216 = 0 := by rw [← c22]; exact Multiset.count_eq_zero.mpr h1
      simp [h1, hc]
  have td_l : ∀ a : Fin 3, a ≠ 2 →
      (if (a, 2) ∈ M ∧ (2, 2) ∈ M.erase (a, 2) ∧ keepCond isLast lim ((M.erase (a, 2)).erase (2, 2) + {(a, 2)}) then
        M.count (a, 2) * (M.count (2, 2) - if a = 2 ∧ (2 : Fin 3) = 2 then 1 else 0) else 0) =
      if ok (k - 16777216) = true then (k / 16777216) * M.count (a, 2) else 0 := by
    intro a ha
    have hne : (a, (2 : Fin 3)) ≠ (2, 2) := fun h => ha (Prod.mk.inj h).1
    by_cases h1 : (a, 2) ∈ M
    · by_cases h2 : (2, 2) ∈ M.erase (a, 2)
      · have h22 : (2, 2) ∈ M := by
          rw [← Multiset.count_pos] at h2 ⊢
          rwa [Multiset.count_erase_of_ne (Ne.symm hne)] at h2
        have her : (M.erase (a, 2)).erase (2, 2) + {(a, 2)} = M.erase (2, 2) := by
          rw [Multiset.erase_comm, add_comm, Multiset.singleton_add,
              Multiset.cons_erase (by rw [← Multiset.count_pos, Multiset.count_erase_of_ne hne]; exact Multiset.count_pos.mpr h1)]
        simp only [h1, h2, true_and, her, hkeep_er22 h22, ha, false_and, ↓reduceIte, Nat.sub_zero, c22]
        split_ifs <;> ring
      · have hc : k / 16777216 = 0 := by
          have := Multiset.count_eq_zero.mpr h2
          rw [Multiset.count_erase_of_ne (Ne.symm hne), c22] at this; exact this
        simp [h1, h2, hc]
    · simp [h1]
  have td00 : (if (0, 2) ∈ M ∧ (2, 0) ∈ M.erase (0, 2) ∧ keepCond isLast lim ((M.erase (0, 2)).erase (2, 0) + {(0, 0)}) then
        M.count (0, 2) * (M.count (2, 0) - if (0 : Fin 3) = 2 ∧ (0 : Fin 3) = 2 then 1 else 0) else 0) =
      if ((k / 64) % 8 != 0 && (k / 262144) % 8 != 0 && ok (k - 262207)) = true then
        ((k / 64) % 8) * ((k / 262144) % 8) else 0 := by
    by_cases h1 : (0, 2) ∈ M
    · have h1' : (k / 64) % 8 ≠ 0 := by rw [← c02]; exact (m_iff 0 2).mp h1
      have h2_iff : (2, 0) ∈ M.erase (0, 2) ↔ (k / 262144) % 8 ≠ 0 := by
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne (by decide), c20, Nat.pos_iff_ne_zero]
      by_cases h2 : (2, 0) ∈ M.erase (0, 2)
      · have h2' := h2_iff.mp h2
        have huu7 : M.count (0, 0) < 7 := by
          rw [c00]; rcases huu_or with (h' | h') | h'
          · exact h'
          · exact absurd h' h1'
          · exact absurd h' h2'
        have hkc := keepCond_erase2_add_iff isLast lim hlim hM (0, 0) h1 h2 huu7
        have hge : 64 + 262144 ≤ k := ge_of_two_digits (by decide) (by decide) h1' h2'
        have hk : k - 64 - 262144 + 1 = k - 262207 := nat_sub_sub_add_sub hge (by decide)
        rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
        simp only [h1, h2, h1', h2', hkc, c02, c20, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, Nat.sub_zero, false_and,
          show ((0 : Fin 3) = 2) ↔ False by decide]
        cases isLast <;> rfl
      · have h2' : (k / 262144) % 8 = 0 := Classical.not_not.mp (mt h2_iff.mpr h2)
        simp [h1, h2, h2']
    · have h1' : (k / 64) % 8 = 0 := by rw [← c02]; exact Classical.not_not.mp (mt (m_iff 0 2).mpr h1)
      simp [h1, h1']
  have td01 : (if (0, 2) ∈ M ∧ (2, 1) ∈ M.erase (0, 2) ∧ keepCond isLast lim ((M.erase (0, 2)).erase (2, 1) + {(0, 1)}) then
        M.count (0, 2) * (M.count (2, 1) - if (0 : Fin 3) = 2 ∧ (1 : Fin 3) = 2 then 1 else 0) else 0) =
      if ((k / 64) % 8 != 0 && (k / 2097152) % 8 != 0 && ok (k - 2097208)) = true then
        ((k / 64) % 8) * ((k / 2097152) % 8) else 0 := by
    by_cases h1 : (0, 2) ∈ M
    · have h1' : (k / 64) % 8 ≠ 0 := by rw [← c02]; exact (m_iff 0 2).mp h1
      have h2_iff : (2, 1) ∈ M.erase (0, 2) ↔ (k / 2097152) % 8 ≠ 0 := by
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne (by decide), c21, Nat.pos_iff_ne_zero]
      by_cases h2 : (2, 1) ∈ M.erase (0, 2)
      · have h2' := h2_iff.mp h2
        have hkc := keepCond_erase2_add_iff isLast lim hlim hM (0, 1) h1 h2 (by rw [c01]; exact huv7)
        have hge : 64 + 2097152 ≤ k := ge_of_two_digits (by decide) (by decide) h1' h2'
        have hk : k - 64 - 2097152 + 8 = k - 2097208 := nat_sub_sub_add_sub hge (by decide)
        rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
        simp only [h1, h2, h1', h2', hkc, c02, c21, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, Nat.sub_zero, false_and,
          show ((0 : Fin 3) = 2) ↔ False by decide]
        cases isLast <;> rfl
      · have h2' : (k / 2097152) % 8 = 0 := Classical.not_not.mp (mt h2_iff.mpr h2)
        simp [h1, h2, h2']
    · have h1' : (k / 64) % 8 = 0 := by rw [← c02]; exact Classical.not_not.mp (mt (m_iff 0 2).mpr h1)
      simp [h1, h1']
  have td10 : (if (1, 2) ∈ M ∧ (2, 0) ∈ M.erase (1, 2) ∧ keepCond isLast lim ((M.erase (1, 2)).erase (2, 0) + {(1, 0)}) then
        M.count (1, 2) * (M.count (2, 0) - if (1 : Fin 3) = 2 ∧ (0 : Fin 3) = 2 then 1 else 0) else 0) =
      if ((k / 32768) % 8 != 0 && (k / 262144) % 8 != 0 && ok (k - 294400)) = true then
        ((k / 32768) % 8) * ((k / 262144) % 8) else 0 := by
    by_cases h1 : (1, 2) ∈ M
    · have h1' : (k / 32768) % 8 ≠ 0 := by rw [← c12]; exact (m_iff 1 2).mp h1
      have h2_iff : (2, 0) ∈ M.erase (1, 2) ↔ (k / 262144) % 8 ≠ 0 := by
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne (by decide), c20, Nat.pos_iff_ne_zero]
      by_cases h2 : (2, 0) ∈ M.erase (1, 2)
      · have h2' := h2_iff.mp h2
        have hkc := keepCond_erase2_add_iff isLast lim hlim hM (1, 0) h1 h2 (by rw [c10]; exact hvu7)
        have hge : 32768 + 262144 ≤ k := ge_of_two_digits (by decide) (by decide) h1' h2'
        have hk : k - 32768 - 262144 + 512 = k - 294400 := nat_sub_sub_add_sub hge (by decide)
        rw [htk] at hkc; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
        simp only [h1, h2, h1', h2', hkc, c12, c20, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, Nat.sub_zero, false_and,
          show ((1 : Fin 3) = 2) ↔ False by decide]
        cases isLast <;> rfl
      · have h2' : (k / 262144) % 8 = 0 := Classical.not_not.mp (mt h2_iff.mpr h2)
        simp [h1, h2, h2']
    · have h1' : (k / 32768) % 8 = 0 := by rw [← c12]; exact Classical.not_not.mp (mt (m_iff 1 2).mpr h1)
      simp [h1, h1']
  have td11 : (if (1, 2) ∈ M ∧ (2, 1) ∈ M.erase (1, 2) ∧ keepCond isLast lim ((M.erase (1, 2)).erase (2, 1) + {(1, 1)}) then
        M.count (1, 2) * (M.count (2, 1) - if (1 : Fin 3) = 2 ∧ (1 : Fin 3) = 2 then 1 else 0) else 0) =
      if ((k / 32768) % 8 != 0 && (k / 2097152) % 8 != 0 && ok (k - 2125824)) = true then
        ((k / 32768) % 8) * ((k / 2097152) % 8) else 0 := by
    by_cases h1 : (1, 2) ∈ M
    · have h1' : (k / 32768) % 8 ≠ 0 := by rw [← c12]; exact (m_iff 1 2).mp h1
      have h2_iff : (2, 1) ∈ M.erase (1, 2) ↔ (k / 2097152) % 8 ≠ 0 := by
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne (by decide), c21, Nat.pos_iff_ne_zero]
      by_cases h2 : (2, 1) ∈ M.erase (1, 2)
      · have h2' := h2_iff.mp h2
        have hkc := keepCond_erase2_add_iff isLast lim hlim hM (1, 1) h1 h2 (by rw [c11]; exact hvv7)
        have hge : 32768 + 2097152 ≤ k := ge_of_two_digits (by decide) (by decide) h1' h2'
        have hk : k - 32768 - 2097152 + 4096 = k - 2125824 := nat_sub_sub_add_sub hge (by decide)
        rw [htk] at hkc; dsimp only [Fin.val_one, Fin.val_two] at hkc; norm_num only at hkc; rw [hk] at hkc
        simp only [h1, h2, h1', h2', hkc, c12, c21, Bool.and_eq_true, true_and, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, Nat.sub_zero, false_and,
          show ((1 : Fin 3) = 2) ↔ False by decide]
        cases isLast <;> rfl
      · have h2' : (k / 2097152) % 8 = 0 := Classical.not_not.mp (mt h2_iff.mpr h2)
        simp [h1, h2, h2']
    · have h1' : (k / 32768) % 8 = 0 := by rw [← c12]; exact Classical.not_not.mp (mt (m_iff 1 2).mpr h1)
      simp [h1, h1']
  have td20 := td_r 0 (by decide)
  have td21 := td_r 1 (by decide)
  have td02 := td_l 0 (by decide)
  have td12 := td_l 1 (by decide)
  rw [t1, t2, t3, t4, t5, t6, t7, td22, td20, td21, td02, td12, td00, td01, td10, td11, c02, c12, c20, c21]
  have hdiag := sum5_mul_ite_cc (ok (k - 16777216)) (k / 16777216) (k / 16777216 - 1) (k / 262144 % 8) (k / 2097152 % 8) (k / 64 % 8) (k / 32768 % 8)
  dsimp only [ok] at hdiag ⊢
  linarith only [hdiag]

lemma v_step_sound (prev next : BST) (isLast : Bool) (lim : ℕ) (hlim : isLast = true → lim = 1)
    (safeNext : ℕ → Bool)
    (hsafe_imp : ∀ k, safeNext k = true → safeFinal k = true)
    (hprev : (BST.checkSortedCanonMass safeV false 0 false 0 prev).1 = true)
    (hnext : checkSortedMass safeNext next (sumOutV isLast lim prev) = true)
    (hpred : checkPredV prev isLast lim next = true) :
    ∀ M : S3, evalT next M = stepV_fn isLast lim prev M := by
  unfold checkSortedMass at hnext
  dsimp only at hnext
  simp only [Bool.and_eq_true, beq_iff_eq] at hnext
  rcases hnext with ⟨hnext_ok, hnext_mass⟩
  have hp_spec := checkSortedCanonMass_spec safeV prev false 0 false 0 hprev
  have hn_spec := checkSortedCanonMass_spec safeNext next false 0 false 0 hnext_ok
  have hpred_spec := checkPredV_spec prev isLast lim next hpred
  have hsn_lt : ∀ k, safeNext k = true → k < 134217728 := fun k h => safeFinal_lt (hsafe_imp k h)
  have hp_lt : ∀ q ∈ prev.fullKeys, q < 134217728 :=
    fullKeys_lt (fun _ => safeV_lt) (fun p hp => (hp_spec.1 p hp).2.2.2)
  have hn_lt : ∀ q ∈ next.fullKeys, q < 134217728 :=
    fullKeys_lt hsn_lt (fun p hp => (hn_spec.1 p hp).2.2.2)
  let S_g : Finset S3 := prev.fullKeys.image KR
  let S_next : Finset S3 := next.fullKeys.image KR
  have hsupp_g := evalT_supp_fullKeys prev (fun _ => safeV_lt) hprev
  have hsupp_next := evalT_supp_fullKeys next hsn_lt hnext_ok
  have hmatch : ∀ M ∈ S_next, stepV_fn isLast lim prev M = evalT next M := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨q, hq, rfl⟩
    simp only [BST.fullKeys, BST.keys, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨k, ⟨p, hp, rfl⟩, rfl⟩
    · have hps := hn_spec.1 p hp
      have hpr := hpred_spec p hp
      rw [stepV_eq_predV prev isLast lim hlim p.1 (hsafe_imp p.1 hps.2.2.2) hpr.1, hpr.2,
          evalT_KR next (hsn_lt p.1 hps.2.2.2), BST.get_eq_val next hp hps.2.2.1 (hn_spec.2.1 p hp)]
    · have hps := hn_spec.1 p hp
      have hpr := hpred_spec p hp
      rw [KR_revKey (hsn_lt p.1 hps.2.2.2), stepV_fn_revM, evalT_revM,
          stepV_eq_predV prev isLast lim hlim p.1 (hsafe_imp p.1 hps.2.2.2) hpr.1, hpr.2,
          evalT_KR next (hsn_lt p.1 hps.2.2.2), BST.get_eq_val next hp hps.2.2.1 (hn_spec.2.1 p hp)]
  have hinj_n : Set.InjOn KR (next.fullKeys : Set ℕ) := by
    intro a ha b hb hab
    have := congrArg toKey hab
    rwa [toKey_KR (hn_lt a ha), toKey_KR (hn_lt b hb)] at this
  have hinj_g : Set.InjOn KR (prev.fullKeys : Set ℕ) := by
    intro a ha b hb hab
    have := congrArg toKey hab
    rwa [toKey_KR (hp_lt a ha), toKey_KR (hp_lt b hb)] at this
  have hsum_next : ∑ M ∈ S_next, evalT next M = (BST.checkSortedCanonMass safeNext false 0 false 0 next).2 := by
    rw [Finset.sum_image hinj_n]
    have hcongr : ∑ q ∈ next.fullKeys, evalT next (KR q) = ∑ q ∈ next.fullKeys, next.get q :=
      Finset.sum_congr rfl (fun q hq => evalT_KR next (hn_lt q hq))
    rw [hcongr, sum_fullKeys_eq next (fun p hp => hsn_lt p.1 (hn_spec.1 p hp).2.2.2)
        (fun p hp => (hn_spec.1 p hp).2.2.1) hn_spec.2.2.2.1 next.get
        (fun p hp => BST.get_revKey next (hsn_lt p.1 (hn_spec.1 p hp).2.2.2)), hn_spec.2.2.2.2]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [BST.get_eq_val next hp (hn_spec.1 p hp).2.2.1 (hn_spec.2.1 p hp)]
  have hsum_prev : ∑ M₀ ∈ S_g, evalT prev M₀ * forwardMass 2 1 (keepCond isLast lim) M₀ = sumOutV isLast lim prev := by
    rw [Finset.sum_image hinj_g]
    have hcongr : ∑ q ∈ prev.fullKeys, evalT prev (KR q) * forwardMass 2 1 (keepCond isLast lim) (KR q) =
        ∑ q ∈ prev.fullKeys, prev.get q * forwardMass 2 1 (keepCond isLast lim) (KR q) :=
      Finset.sum_congr rfl (fun q hq => by rw [evalT_KR prev (hp_lt q hq)])
    rw [hcongr]
    rw [sum_fullKeys_eq prev (fun p hp => safeV_lt (hp_spec.1 p hp).2.2.2)
        (fun p hp => (hp_spec.1 p hp).2.2.1) hp_spec.2.2.2.1
        (fun q => prev.get q * forwardMass 2 1 (keepCond isLast lim) (KR q))
        (fun p hp => by
          have hlt := safeV_lt (hp_spec.1 p hp).2.2.2
          rw [BST.get_revKey prev hlt, KR_revKey hlt,
              forwardMass_revM 2 1 (keepCond isLast lim) (keepCond_revM isLast lim)])]
    rw [sumOutV_eq_list]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [BST.get_eq_val prev hp (hp_spec.1 p hp).2.2.1 (hp_spec.2.1 p hp), ← mul_assoc]
    exact forwardMass_v_eq_outMassV isLast lim hlim p.1 p.2 (hp_spec.1 p hp).2.2.2
  exact step_from_mass_conservation 2 1 (by decide) (keepCond isLast lim) (evalT prev) S_g hsupp_g
    next S_next hsupp_next hmatch (by rw [hsum_next, hnext_mass, hsum_prev])

end A179967H0Cert
