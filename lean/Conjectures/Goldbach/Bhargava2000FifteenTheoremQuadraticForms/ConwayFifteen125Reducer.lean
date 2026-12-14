import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Children

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

def signedChildMatrix (rb rc k : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 2, 0, rb;
     0, 0, 5, rc;
     0, rb, rc, k]

private theorem centered_mod_five (c : ℤ) :
    ∃ q r : ℤ, c = 5 * q + r ∧ -2 ≤ r ∧ r ≤ 2 := by
  rcases (by omega : (HMod.hMod c 5) = 0 ∨ (HMod.hMod c 5) = 1 ∨ (HMod.hMod c 5) = 2 ∨
      (HMod.hMod c 5) = 3 ∨ (HMod.hMod c 5) = 4) with h | h | h | h | h
  · exact ⟨c / 5, 0, by omega, by omega, by omega⟩
  · exact ⟨c / 5, 1, by omega, by omega, by omega⟩
  · exact ⟨c / 5, 2, by omega, by omega, by omega⟩
  · exact ⟨c / 5 + 1, -2, by omega, by omega, by omega⟩
  · exact ⟨c / 5 + 1, -1, by omega, by omega, by omega⟩

private theorem ternary_not_ten :
    ¬ ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 10 := by
  simpa using (Ankeny125.not_represents_125_form 0 0).1

set_option maxHeartbeats 4000000 in
/-- Normalize the escalation above ⟨1,2,5⟩ into one of the six child families. -/
theorem embeds_child_of_125 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,2,0;0,0,5] Q)
    (h10 : Represents Q 10) :
    ∃ rb rc k : ℕ,
      rb ≤ 1 ∧ rc ≤ 2 ∧ 1 ≤ k ∧ k ≤ 10 ∧
      EmbedsGram (childMatrix rb rc k) Q ∧
      Represents (childMatrix rb rc k) (10 : ℤ) := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 10) h10
  set P' := V' * Q * Matrix.transpose V' with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by
    have h := hblock 0 0
    rw [hV] at h
    simpa using h
  have h01 : P' 0 1 = 0 := by
    have h := hblock 0 1
    rw [hV] at h
    simpa using h
  have h02 : P' 0 2 = 0 := by
    have h := hblock 0 2
    rw [hV] at h
    simpa using h
  have h11 : P' 1 1 = 2 := by
    have h := hblock 1 1
    rw [hV] at h
    simpa using h
  have h12 : P' 1 2 = 0 := by
    have h := hblock 1 2
    rw [hV] at h
    simpa using h
  have h22 : P' 2 2 = 5 := by
    have h := hblock 2 2
    rw [hV] at h
    simpa using h
  have h33 : P' 3 3 = 10 := by simpa using hlast
  have hsym : ∀ i j : Fin 4, P' j i = P' i j := by
    intro i j
    have hh := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using hh
  set a := P' 0 3 with hadef
  set b := P' 1 3 with hbdef
  set c := P' 2 3 with hcdef
  have hPmat : P' = !![1,0,0,a; 0,2,0,b; 0,0,5,c; a,b,c,10] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simpa using h02
    · simp [hadef]
    · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 1]
      simpa using h01
    · simpa using h11
    · simpa using h12
    · simp [hbdef]
    · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 2]
      simpa using h02
    · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl, hsym 1 2]
      simpa using h12
    · simpa using h22
    · simp [hcdef]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 3]
      simp [hadef]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl, hsym 1 3]
      simp [hbdef]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl, hsym 2 3]
      simp [hcdef]
    · simpa using h33
  have hembed₀ : EmbedsGram !![1,0,0,a; 0,2,0,b; 0,0,5,c; a,b,c,10] Q :=
    ⟨V', by rw [← hPmat]⟩
  obtain ⟨qb, rb, hqb, hrb0, hrb1⟩ :
      ∃ q r : ℤ, b = 2 * q + r ∧ 0 ≤ r ∧ r ≤ 1 :=
    ⟨b / 2, (HMod.hMod b 2), by omega, by omega, by omega⟩
  obtain ⟨qc, rc, hqc, hrc0, hrc1⟩ := centered_mod_five c
  rw [hqb, hqc] at hembed₀
  set K : ℤ :=
    10 - a ^ 2 - 2 * qb ^ 2 - 2 * qb * rb -
      5 * qc ^ 2 - 2 * qc * rc with hK
  have hconj₀ := hembed₀.conj
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
  have hUP :
      !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1] *
        !![1,0,0,a; 0,2,0,(2*qb+rb); 0,0,5,(5*qc+rc);
           a,(2*qb+rb),(5*qc+rc),10] *
        Matrix.transpose !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1] =
        signedChildMatrix rb rc K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [signedChildMatrix, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, hK] <;> ring
  rw [hUP] at hconj₀
  have hpsd : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ (signedChildMatrix rb rc K) v := by
    obtain ⟨W, hW⟩ := hconj₀
    intro v
    rw [← hW, Fifteen.evalQ_pullback]
    exact Fifteen.IsPositiveQ.psd hpos _
  have hclean : 0 ≤ 100 * K - 50 * rb ^ 2 - 20 * rc ^ 2 := by
    have hv := hpsd ![0, -5 * rb, -2 * rc, 10]
    simp [signedChildMatrix, evalQ, Fin.sum_univ_four] at hv
    nlinarith
  have hKnonneg : 0 ≤ K := by
    nlinarith [sq_nonneg rb, sq_nonneg rc]
  have hKne : K ≠ 0 := by
    intro hKzero
    have hrbz : rb = 0 := by
      nlinarith [sq_nonneg rb, sq_nonneg rc]
    have hrcz : rc = 0 := by
      nlinarith [sq_nonneg rb, sq_nonneg rc]
    apply ternary_not_ten
    refine ⟨a, qb, qc, ?_⟩
    dsimp [K] at hKzero
    rw [hrbz, hrcz] at hKzero
    nlinarith
  have hKpos : 1 ≤ K := by omega
  have hbterm : 0 ≤ qb * (qb + rb) := by
    by_cases hq : 0 ≤ qb
    · exact mul_nonneg hq (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hcterm : 0 ≤ qc * (5 * qc + 2 * rc) := by
    by_cases hq : 0 ≤ qc
    · by_cases hq0 : qc = 0
      · simp [hq0]
      · exact mul_nonneg hq (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hKten : K ≤ 10 := by
    dsimp [K]
    nlinarith [sq_nonneg a, hbterm, hcterm]
  let rbn := rb.toNat
  let rcn := rc.natAbs
  let kn := K.toNat
  have hrbcast : (rbn : ℤ) = rb := by
    exact Int.natCast_toNat_eq_self.mpr hrb0
  have hKcast : (kn : ℤ) = K := by
    exact Int.natCast_toNat_eq_self.mpr hKnonneg
  have hrbn : rbn ≤ 1 := by omega
  have hrcn : rcn ≤ 2 := by
    rw [← Int.ofNat_le]
    simpa [rcn, Int.natCast_natAbs] using
      (abs_le.mpr ⟨by omega, by omega⟩ : |rc| ≤ (2 : ℤ))
  have hkn1 : 1 ≤ kn := by omega
  have hkn10 : kn ≤ 10 := by omega
  by_cases hrcneg : rc < 0
  · have hrcast : (rcn : ℤ) = -rc := by
      change (rc.natAbs : ℤ) = -rc
      rw [Int.natCast_natAbs, abs_of_neg hrcneg]
    have hemb := hconj₀.conj
      !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1]
    have hflip :
        !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1] *
          signedChildMatrix rb rc K *
          Matrix.transpose !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1] =
          childMatrix rbn rcn kn := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [signedChildMatrix, childMatrix, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_four, hrbcast, hrcast, hKcast]
    rw [hflip] at hemb
    refine ⟨rbn, rcn, kn, hrbn, hrcn, hkn1, hkn10, hemb, ?_⟩
    refine ⟨![a, qb, -qc, 1], ?_⟩
    rw [evalQ_childMatrix]
    unfold childPoly
    rw [hrbcast, hrcast, hKcast]
    dsimp [K]
    ring
  · have hrcnonneg : 0 ≤ rc := by omega
    have hrcast : (rcn : ℤ) = rc := by
      change (rc.natAbs : ℤ) = rc
      rw [Int.natCast_natAbs, abs_of_nonneg hrcnonneg]
    have hmat : signedChildMatrix rb rc K = childMatrix rbn rcn kn := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [signedChildMatrix, childMatrix, hrbcast, hrcast, hKcast]
    have hemb : EmbedsGram (childMatrix rbn rcn kn) Q := by
      rwa [← hmat]
    refine ⟨rbn, rcn, kn, hrbn, hrcn, hkn1, hkn10, hemb, ?_⟩
    refine ⟨![a, qb, qc, 1], ?_⟩
    rw [evalQ_childMatrix]
    unfold childPoly
    rw [hrbcast, hrcast, hKcast]
    dsimp [K]
    ring

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
