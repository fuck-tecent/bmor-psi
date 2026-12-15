import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.CoreAlg
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).

namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux

open scoped Classical

-- ============================================================
-- Soundness of leaf4 QTree (sumQTree)
-- ============================================================
def sumListMask : ℕ → List ℤ → ℤ
  | _, [] => 0
  | m, w :: ws => (if Nat.beq (Nat.land m 1) 0 then 0 else w) + sumListMask (Nat.shiftRight m 1) ws

lemma sumListMask_zero (ws : List ℤ) : sumListMask 0 ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp [sumListMask, ih]

lemma land_two_pow_eq_shr (m k : ℕ) :
    Nat.beq (Nat.land m (2 ^ k)) 0 = Nat.beq (Nat.land (Nat.shiftRight m k) 1) 0 := by
  rw [land_two_pow_zero m k]
  have h0 := land_two_pow_zero (Nat.shiftRight m k) 0
  rw [Nat.pow_zero, testBit_nshr, Nat.add_zero] at h0
  exact h0.symm

lemma sumListMask_take_drop : ∀ (sh m : ℕ) (ws : List ℤ),
    sumListMask m ws =
      sumListMask (Nat.land m (Nat.shiftLeft 1 sh - 1)) (ws.take sh) +
      sumListMask (Nat.shiftRight m sh) (ws.drop sh) := by
  intro sh
  induction sh with
  | zero =>
    intro m ws
    simp [sumListMask]
  | succ sh ih =>
    intro m ws
    cases ws with
    | nil => simp [sumListMask]
    | cons w rest =>
      simp only [List.take_succ_cons, List.drop_succ_cons, sumListMask]
      have hbit0 : Nat.land (Nat.land m (Nat.shiftLeft 1 (sh + 1) - 1)) 1 = Nat.land m 1 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_nland, testBit_nland, testBit_nland, nshl_one, testBit_two_pow_sub_one]
        by_cases hk : k = 0
        · subst hk; simp
        · have h1 : (1 : ℕ).testBit k = false := by
            have : 1 < 2 ^ k := by
              have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            exact Nat.testBit_lt_two_pow this
          rw [h1, Bool.and_false, Bool.and_false]
      have hshr1 : Nat.shiftRight (Nat.land m (Nat.shiftLeft 1 (sh + 1) - 1)) 1 =
          Nat.land (Nat.shiftRight m 1) (Nat.shiftLeft 1 sh - 1) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_nshr, testBit_nland, testBit_nland, testBit_nshr,
            nshl_one, nshl_one, testBit_two_pow_sub_one, testBit_two_pow_sub_one]
        have hlt : (1 + k < sh + 1) ↔ (k < sh) := by omega
        simp [hlt]
      have hshrs : Nat.shiftRight (Nat.shiftRight m 1) sh = Nat.shiftRight m (sh + 1) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_nshr, testBit_nshr, testBit_nshr]
        have : 1 + (sh + k) = (sh + 1) + k := by omega
        rw [this]
      rw [hbit0, hshr1, ih (Nat.shiftRight m 1) rest, hshrs]
      ring

lemma nshr_nshr (m a b : ℕ) : Nat.shiftRight (Nat.shiftRight m a) b = Nat.shiftRight m (a + b) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_nshr, testBit_nshr, testBit_nshr, Nat.add_assoc]

lemma sumQTree_mkLeaf4 (ws : List ℤ) (hlen : ws.length ≤ 4) (m : ℕ) :
    sumQTree m (mkLeaf4 ws) = sumListMask m ws := by
  have hb1 : Nat.beq (Nat.land m 2) 0 = Nat.beq (Nat.land (Nat.shiftRight m 1) 1) 0 :=
    land_two_pow_eq_shr m 1
  have hb2 : Nat.beq (Nat.land m 4) 0 = Nat.beq (Nat.land (Nat.shiftRight (Nat.shiftRight m 1) 1) 1) 0 := by
    rw [nshr_nshr]; exact land_two_pow_eq_shr m 2
  have hb3 : Nat.beq (Nat.land m 8) 0 =
      Nat.beq (Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight m 1) 1) 1) 1) 0 := by
    rw [nshr_nshr, nshr_nshr]; exact land_two_pow_eq_shr m 3
  cases ws with
  | nil => rfl
  | cons w0 r1 =>
    cases r1 with
    | nil => simp only [mkLeaf4, sumQTree, sumListMask, ite_self, add_zero]
    | cons w1 r2 =>
      cases r2 with
      | nil => simp only [mkLeaf4, sumQTree, sumListMask, hb1, ite_self, add_zero]
      | cons w2 r3 =>
        cases r3 with
        | nil => simp only [mkLeaf4, sumQTree, sumListMask, hb1, hb2, ite_self, add_zero]; ring
        | cons w3 r4 =>
          have hr4 : r4 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
          subst hr4
          simp only [mkLeaf4, sumQTree, sumListMask, hb1, hb2, hb3, add_zero]; ring

lemma sumQTree_buildQTree : ∀ (d : ℕ) (ws : List ℤ),
    ws.length ≤ 4 ^ (d + 1) → ∀ (m : ℕ), sumQTree m (buildQTree d ws) = sumListMask m ws := by
  intro d
  induction d with
  | zero =>
    intro ws hlen m
    exact sumQTree_mkLeaf4 ws hlen m
  | succ d ih =>
    intro ws hlen m
    cases ws with
    | nil => rfl
    | cons w0 ws0 =>
      set ws := w0 :: ws0
      change sumQTree m (QTree.node (4 ^ (d + 1)) (Nat.shiftLeft 1 (4 ^ (d + 1)) - 1)
        (buildQTree d (ws.take (4 ^ (d + 1))))
        (buildQTree d ((ws.drop (4 ^ (d + 1))).take (4 ^ (d + 1))))
        (buildQTree d (((ws.drop (4 ^ (d + 1))).drop (4 ^ (d + 1))).take (4 ^ (d + 1))))
        (buildQTree d (((ws.drop (4 ^ (d + 1))).drop (4 ^ (d + 1))).drop (4 ^ (d + 1))))) = sumListMask m ws
      unfold sumQTree; dsimp only
      set sh := 4 ^ (d + 1)
      have hlen0 : (ws.take sh).length ≤ 4 ^ (d + 1) := by simp [sh]
      have hlen1 : ((ws.drop sh).take sh).length ≤ 4 ^ (d + 1) := by simp [sh]
      have hlen2 : (((ws.drop sh).drop sh).take sh).length ≤ 4 ^ (d + 1) := by simp [sh]
      have hlen3 : (((ws.drop sh).drop sh).drop sh).length ≤ 4 ^ (d + 1) := by
        simp only [List.length_drop, sh]
        have hpow : 4 ^ (d + 2) = 4 ^ (d + 1) + 4 ^ (d + 1) + 4 ^ (d + 1) + 4 ^ (d + 1) := by ring
        omega
      have hs0_eq : (match Nat.beq (Nat.land m (Nat.shiftLeft 1 sh - 1)) 0 with
          | true => (0 : ℤ)
          | false => sumQTree (Nat.land m (Nat.shiftLeft 1 sh - 1)) (buildQTree d (ws.take sh))) =
          sumListMask (Nat.land m (Nat.shiftLeft 1 sh - 1)) (ws.take sh) := by
        cases hx : Nat.beq (Nat.land m (Nat.shiftLeft 1 sh - 1)) 0
        · exact ih _ hlen0 _
        · rw [nbeq_true.mp hx, sumListMask_zero]
      have s0 := sumListMask_take_drop sh m ws
      cases hr1 : Nat.beq (Nat.shiftRight m sh) 0
      · dsimp only
        have hs1_eq : (match Nat.beq (Nat.land (Nat.shiftRight m sh) (Nat.shiftLeft 1 sh - 1)) 0 with
            | true => (0 : ℤ)
            | false => sumQTree (Nat.land (Nat.shiftRight m sh) (Nat.shiftLeft 1 sh - 1))
                (buildQTree d ((ws.drop sh).take sh))) =
            sumListMask (Nat.land (Nat.shiftRight m sh) (Nat.shiftLeft 1 sh - 1)) ((ws.drop sh).take sh) := by
          cases hx : Nat.beq (Nat.land (Nat.shiftRight m sh) (Nat.shiftLeft 1 sh - 1)) 0
          · exact ih _ hlen1 _
          · rw [nbeq_true.mp hx, sumListMask_zero]
        have s1 := sumListMask_take_drop sh (Nat.shiftRight m sh) (ws.drop sh)
        cases hr2 : Nat.beq (Nat.shiftRight (Nat.shiftRight m sh) sh) 0
        · dsimp only
          have hs2_eq : (match Nat.beq (Nat.land (Nat.shiftRight (Nat.shiftRight m sh) sh) (Nat.shiftLeft 1 sh - 1)) 0 with
              | true => (0 : ℤ)
              | false => sumQTree (Nat.land (Nat.shiftRight (Nat.shiftRight m sh) sh) (Nat.shiftLeft 1 sh - 1))
                  (buildQTree d (((ws.drop sh).drop sh).take sh))) =
              sumListMask (Nat.land (Nat.shiftRight (Nat.shiftRight m sh) sh) (Nat.shiftLeft 1 sh - 1))
                (((ws.drop sh).drop sh).take sh) := by
            cases hx : Nat.beq (Nat.land (Nat.shiftRight (Nat.shiftRight m sh) sh) (Nat.shiftLeft 1 sh - 1)) 0
            · exact ih _ hlen2 _
            · rw [nbeq_true.mp hx, sumListMask_zero]
          have hs3_eq : (match Nat.beq (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight m sh) sh) sh) 0 with
              | true => (0 : ℤ)
              | false => sumQTree (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight m sh) sh) sh)
                  (buildQTree d (((ws.drop sh).drop sh).drop sh))) =
              sumListMask (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight m sh) sh) sh)
                (((ws.drop sh).drop sh).drop sh) := by
            cases hx : Nat.beq (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight m sh) sh) sh) 0
            · exact ih _ hlen3 _
            · rw [nbeq_true.mp hx, sumListMask_zero]
          have s2 := sumListMask_take_drop sh (Nat.shiftRight (Nat.shiftRight m sh) sh) ((ws.drop sh).drop sh)
          have hbranch : ∀ (a0 b0 c0 e0 a1 b1 c1 e1 : ℤ),
              a0 = a1 → b0 = b1 → c0 = c1 → e0 = e1 → a0 + b0 + c0 + e0 = a1 + b1 + c1 + e1 := by
            intros; omega
          trans (sumListMask (Nat.land m (Nat.shiftLeft 1 sh - 1)) (ws.take sh) +
                 sumListMask (Nat.land (Nat.shiftRight m sh) (Nat.shiftLeft 1 sh - 1)) ((ws.drop sh).take sh) +
                 sumListMask (Nat.land (Nat.shiftRight (Nat.shiftRight m sh) sh) (Nat.shiftLeft 1 sh - 1)) (((ws.drop sh).drop sh).take sh) +
                 sumListMask (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight m sh) sh) sh) (((ws.drop sh).drop sh).drop sh))
          · exact hbranch _ _ _ _ _ _ _ _ hs0_eq hs1_eq hs2_eq hs3_eq
          · rw [s0, s1, s2]; ring
        · dsimp only
          have hbr2 : ∀ (a0 b0 a1 b1 : ℤ), a0 = a1 → b0 = b1 → a0 + b0 = a1 + b1 := by intros; omega
          trans (sumListMask (Nat.land m (Nat.shiftLeft 1 sh - 1)) (ws.take sh) +
                 sumListMask (Nat.land (Nat.shiftRight m sh) (Nat.shiftLeft 1 sh - 1)) ((ws.drop sh).take sh))
          · exact hbr2 _ _ _ _ hs0_eq hs1_eq
          · rw [s0, s1, nbeq_true.mp hr2, sumListMask_zero, add_zero]
      · dsimp only
        rw [s0, nbeq_true.mp hr1, sumListMask_zero, add_zero]
        exact hs0_eq

-- ============================================================
-- Soundness of ZTree
-- ============================================================
lemma mkCoordMasksAux_testBit (j : ℕ) (hj : j < 11) (codes : List ℕ) :
    ∀ (off c1 c2 c3 c4 : ℕ),
      (∀ t ≥ off, c1.testBit t = false ∧ c2.testBit t = false ∧ c3.testBit t = false ∧ c4.testBit t = false) →
      let r := mkCoordMasksAux j codes (2 ^ off) (c1, c2, c3, c4)
      (∀ t < off, r.1.testBit t = c1.testBit t ∧ r.2.1.testBit t = c2.testBit t ∧
                  r.2.2.1.testBit t = c3.testBit t ∧ r.2.2.2.testBit t = c4.testBit t) ∧
      (∀ i (hi : i < codes.length),
        let v := decVecNat (codes[i]'hi) ⟨j, hj⟩
        r.1.testBit (off + i) = decide (v = 1) ∧
        r.2.1.testBit (off + i) = decide (v = 2) ∧
        r.2.2.1.testBit (off + i) = decide (v = 3) ∧
        r.2.2.2.testBit (off + i) = decide (v = 4)) ∧
      (∀ t ≥ off + codes.length, r.1.testBit t = false ∧ r.2.1.testBit t = false ∧
                                 r.2.2.1.testBit t = false ∧ r.2.2.2.testBit t = false) := by
  induction codes with
  | nil =>
    intro off c1 c2 c3 c4 hge
    refine ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun i hi => by simp at hi, fun t ht => hge t (by simpa using ht)⟩
  | cons code rest ih =>
    intro off c1 c2 c3 c4 hge
    have hsh : Nat.shiftLeft (2 ^ off) 1 = 2 ^ (off + 1) := by
      change 2 ^ off <<< 1 = 2 ^ (off + 1)
      rw [Nat.shiftLeft_eq, Nat.pow_one, ← Nat.pow_succ]
    have hv_rng : decVecNat code ⟨j, hj⟩ = 1 ∨ decVecNat code ⟨j, hj⟩ = 2 ∨
        decVecNat code ⟨j, hj⟩ = 3 ∨ decVecNat code ⟨j, hj⟩ = 4 := by
      unfold decVecNat; omega
    have hstep : ∀ (d1 d2 d3 d4 : ℕ),
        (∀ t < off, d1.testBit t = c1.testBit t ∧ d2.testBit t = c2.testBit t ∧
                    d3.testBit t = c3.testBit t ∧ d4.testBit t = c4.testBit t) →
        (d1.testBit off = decide (decVecNat code ⟨j, hj⟩ = 1) ∧
         d2.testBit off = decide (decVecNat code ⟨j, hj⟩ = 2) ∧
         d3.testBit off = decide (decVecNat code ⟨j, hj⟩ = 3) ∧
         d4.testBit off = decide (decVecNat code ⟨j, hj⟩ = 4)) →
        (∀ t ≥ off + 1, d1.testBit t = false ∧ d2.testBit t = false ∧
                        d3.testBit t = false ∧ d4.testBit t = false) →
        let r := mkCoordMasksAux j rest (2 ^ (off + 1)) (d1, d2, d3, d4)
        (∀ t < off, r.1.testBit t = c1.testBit t ∧ r.2.1.testBit t = c2.testBit t ∧
                    r.2.2.1.testBit t = c3.testBit t ∧ r.2.2.2.testBit t = c4.testBit t) ∧
        (∀ i (hi : i < (code :: rest).length),
          let v := decVecNat ((code :: rest)[i]'hi) ⟨j, hj⟩
          r.1.testBit (off + i) = decide (v = 1) ∧
          r.2.1.testBit (off + i) = decide (v = 2) ∧
          r.2.2.1.testBit (off + i) = decide (v = 3) ∧
          r.2.2.2.testBit (off + i) = decide (v = 4)) ∧
        (∀ t ≥ off + (code :: rest).length, r.1.testBit t = false ∧ r.2.1.testBit t = false ∧
                                             r.2.2.1.testBit t = false ∧ r.2.2.2.testBit t = false) := by
      intro d1 d2 d3 d4 hlt hcur hge1
      have ⟨a1, a2, a3⟩ := ih (off + 1) d1 d2 d3 d4 hge1
      refine ⟨fun t ht => ?_, fun i hi => ?_, fun t ht => a3 t (by simp at ht ⊢; omega)⟩
      · have h1 := a1 t (by omega); have h2 := hlt t ht
        exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
      · cases i with
        | zero =>
          have h1 := a1 off (by omega)
          simpa [Nat.add_zero] using ⟨h1.1.trans hcur.1, h1.2.1.trans hcur.2.1,
            h1.2.2.1.trans hcur.2.2.1, h1.2.2.2.trans hcur.2.2.2⟩
        | succ i' =>
          have hi' : i' < rest.length := by simp at hi; omega
          have h2 := a2 i' hi'
          have hadd : off + (i' + 1) = (off + 1) + i' := by omega
          simpa [hadd] using h2
    unfold mkCoordMasksAux; dsimp only; rw [hsh]
    rcases hv_rng with h1 | h2 | h3 | h4
    · have hveq : (code / 4 ^ (10 - j)) % 4 + 1 = 1 := h1
      rw [hveq]; apply hstep
      · intro t ht; simp [show off ≠ t by omega]
      · have hg := hge off le_rfl; simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, h1]
      · intro t ht; have hg := hge t (by omega); simp [show off ≠ t by omega, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]
    · have hveq : (code / 4 ^ (10 - j)) % 4 + 1 = 2 := h2
      rw [hveq]; apply hstep
      · intro t ht; simp [show off ≠ t by omega]
      · have hg := hge off le_rfl; simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, h2]
      · intro t ht; have hg := hge t (by omega); simp [show off ≠ t by omega, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]
    · have hveq : (code / 4 ^ (10 - j)) % 4 + 1 = 3 := h3
      rw [hveq]; apply hstep
      · intro t ht; simp [show off ≠ t by omega]
      · have hg := hge off le_rfl; simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, h3]
      · intro t ht; have hg := hge t (by omega); simp [show off ≠ t by omega, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]
    · have hveq : (code / 4 ^ (10 - j)) % 4 + 1 = 4 := h4
      rw [hveq]; apply hstep
      · intro t ht; simp [show off ≠ t by omega]
      · have hg := hge off le_rfl; simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, h4]
      · intro t ht; have hg := hge t (by omega); simp [show off ≠ t by omega, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]

lemma buildZTree_testBit_gen :
    ∀ (len j : ℕ), j + len = 11 →
      ∀ (m0 m1 m2 m3 m4 : ℕ) (b : ℕ),
        (∀ (t : ℕ) (ht : t < witnessCodes.length),
          let s := (∑ i : Fin 11, if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[t]'ht) i else 0) % 5
          m0.testBit t = decide (s = 0) ∧ m1.testBit t = decide (s = 1) ∧
          m2.testBit t = decide (s = 2) ∧ m3.testBit t = decide (s = 3) ∧
          m4.testBit t = decide (s = 4)) →
        ∀ (t : ℕ) (ht : t < witnessCodes.length),
          (zGet (buildZTree ((List.range' j len).map fun k => mkCoordMasksAux k witnessCodes 1 (0, 0, 0, 0))
            (m0, m1, m2, m3, m4)) (Nat.shiftRight b j)).testBit t =
          decide ((∑ i : Fin 11, if b.testBit i.val then decVecNat (witnessCodes[t]'ht) i else 0) % 5 = 0) := by
  intro len
  induction len with
  | zero =>
    intro j hj m0 m1 m2 m3 m4 b hm t ht
    have hjk : j = 11 := by omega
    subst hjk
    simp only [List.range'_zero, List.map_nil, buildZTree, zGet]
    rw [(hm t ht).1]
    congr 1; congr 1; congr 1
    apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
  | succ len ih =>
    intro j hj m0 m1 m2 m3 m4 b hm t ht
    have hjlt : j < 11 := by omega
    rw [List.range'_succ, List.map_cons, buildZTree, zGet]
    have hland0 : Nat.beq (Nat.land (Nat.shiftRight b j) 1) 0 = !(b.testBit j) := by
      have hl := land_two_pow_zero (Nat.shiftRight b j) 0
      simpa [testBit_nshr, Nat.add_zero] using hl
    rw [hland0]
    have hshr_next : Nat.shiftRight (Nat.shiftRight b j) 1 = Nat.shiftRight b (j + 1) := by
      rw [nshr_nshr]
    rw [hshr_next]
    cases hbj : b.testBit j
    · apply ih (j + 1) (by omega) m0 m1 m2 m3 m4 b _ t ht
      intro u hu
      have hsame : (∑ i : Fin 11, if i.val < j + 1 ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) =
          ∑ i : Fin 11, if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases hij : i.val = j
        · rw [hij, hbj]; simp
        · have hiff : (i.val < j + 1) ↔ (i.val < j) := by omega
          simp [hiff]
      rw [hsame]; exact hm u hu
    · apply ih (j + 1) (by omega) _ _ _ _ _ b _ t ht
      intro u hu
      have hcm := (mkCoordMasksAux_testBit j hjlt witnessCodes 0 0 0 0 0 (by simp)).2.1 u hu
      simp only [Nat.pow_zero, Nat.zero_add] at hcm
      have hcur := hm u hu
      set sPrev := (∑ i : Fin 11, if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) % 5
      set v := decVecNat (witnessCodes[u]'hu) ⟨j, hjlt⟩
      have hsum_step : (∑ i : Fin 11, if i.val < j + 1 ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) =
          (∑ i : Fin 11, if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) + v := by
        have hsplit : ∀ i : Fin 11,
            (if i.val < j + 1 ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) =
            (if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) +
            (if i = ⟨j, hjlt⟩ then decVecNat (witnessCodes[u]'hu) i else 0) := by
          intro i
          by_cases hij : i.val = j
          · have hie : i = ⟨j, hjlt⟩ := Fin.ext hij
            subst hie; simp [hbj]
          · have hne : i ≠ ⟨j, hjlt⟩ := fun h => hij (congrArg Fin.val h)
            have hiff : (i.val < j + 1) ↔ (i.val < j) := by omega
            simp [hne, hiff]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [v]
      have hmod_step : (∑ i : Fin 11, if i.val < j + 1 ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) % 5 =
          (sPrev + v) % 5 := by
        rw [hsum_step]; exact (Nat.mod_add_mod _ 5 v).symm
      rw [hmod_step]
      have hs_lt : sPrev < 5 := Nat.mod_lt _ (by decide)
      have hv1 : 1 ≤ v := by unfold v decVecNat; omega
      have hv4 : v ≤ 4 := by unfold v decVecNat; omega
      simp only [testBit_nlor, testBit_nland, hcur.1, hcur.2.1, hcur.2.2.1, hcur.2.2.2.1, hcur.2.2.2.2,
                 hcm.1, hcm.2.1, hcm.2.2.1, hcm.2.2.2]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (interval_cases sPrev <;> interval_cases v <;> decide)

lemma zGet_zTree_testBit (B : Finset (Fin 11)) (t : ℕ) (ht : t < witnessCodes.length) :
    (zGet zTree (maskOf B)).testBit t =
      decide ((∑ i ∈ B, decVec (witnessCodes[t]'ht) i) = (0 : K5)) := by
  have hrange : List.range 11 = List.range' 0 11 := by decide
  unfold zTree coordMasks
  rw [hrange]
  have hgen := buildZTree_testBit_gen 11 0 (by omega) fullRayMask 0 0 0 0 (maskOf B) (by
    intro u hu
    have h0 : (∑ i : Fin 11, if i.val < 0 ∧ (maskOf B).testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) % 5 = 0 := by
      simp
    rw [h0]
    have hfull : fullRayMask.testBit u = true := by
      unfold fullRayMask; rw [nshl_one, testBit_two_pow_sub_one]; simp [hu]
    simp [hfull]) t ht
  rw [nshr_zero] at hgen
  rw [hgen]
  have hsum : (∑ i ∈ B, decVec (witnessCodes[t]'ht) i) =
      (((∑ i : Fin 11, if (maskOf B).testBit i.val then decVecNat (witnessCodes[t]'ht) i else 0) : ℕ) : K5) := by
    simp_rw [testBit_maskOf, decide_eq_true_eq]
    rw [← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun i : Fin 11 => i ∈ B) = B := by ext x; simp
    rw [hfe, Nat.cast_sum]; rfl
  rw [hsum]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

-- ============================================================
-- Soundness of rot1Mask, revMask, hitMaskRaw, addMask5, accumRotK
-- ============================================================
lemma rot1Mask_maskOf (B : Finset (Fin 11)) :
    rot1Mask (maskOf B) = maskOf (B.image (rotPerm ⟨1, by decide⟩)) := by
  apply Nat.eq_of_testBit_eq; intro k
  unfold rot1Mask
  rw [testBit_nlor, testBit_nland, testBit_nshl, testBit_nshr]
  by_cases hk : k < 11
  · rw [testBit_maskOf _ ⟨k, hk⟩]
    have hfull : (2047 : ℕ).testBit k = true := by
      have : 2047 = 2 ^ 11 - 1 := by decide
      rw [this, testBit_two_pow_sub_one]; simp [hk]
    rw [hfull, Bool.and_true]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [show ¬ (1 ≤ 0) by decide, decide_false, Bool.false_and, Bool.false_or, Nat.add_zero]
      rw [testBit_maskOf B ⟨10, by decide⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨10, by decide⟩, h, Fin.ext (by change (10 + 1) % 11 = 0; decide)⟩
      · rintro ⟨x, hx, hxe⟩
        have hxval : x = ⟨10, by decide⟩ := by
          apply Fin.ext; have hv := congrArg Fin.val hxe; have := x.isLt
          change (x.val + 1) % 11 = 0 at hv; dsimp only; omega
        exact hxval ▸ hx
    · have hge : 11 ≤ 10 + k := by omega
      rw [testBit_maskOf_ge B hge, Bool.or_false]
      have h1k : 1 ≤ k := by omega
      simp only [decide_eq_true h1k, Bool.true_and]
      rw [testBit_maskOf B ⟨k - 1, by omega⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Finset.mem_image]
      constructor
      · intro h
        refine ⟨⟨k - 1, by omega⟩, h, Fin.ext ?_⟩
        change (k - 1 + 1) % 11 = k; omega
      · rintro ⟨x, hx, hxe⟩
        have hxval : x = ⟨k - 1, by omega⟩ := by
          apply Fin.ext; have hv := congrArg Fin.val hxe; have := x.isLt
          change (x.val + 1) % 11 = k at hv; dsimp only; omega
        exact hxval ▸ hx
  · have hfull : (2047 : ℕ).testBit k = false := by
      have : 2047 = 2 ^ 11 - 1 := by decide
      rw [this, testBit_two_pow_sub_one]; simp [show ¬ k < 11 by omega]
    rw [hfull, Bool.and_false, Bool.false_or, testBit_maskOf_ge B (by omega), testBit_maskOf_ge _ (by omega)]

lemma revMask_maskOf (B : Finset (Fin 11)) :
    revMask (maskOf B) = maskOf (B.image revPerm) := by
  have hbit : ∀ i : Fin 11, Nat.beq (Nat.land (maskOf B) (2 ^ i.val)) 0 = !(decide (i ∈ B)) := by
    intro i; rw [land_two_pow_zero, testBit_maskOf]
  have hR : maskOf (B.image revPerm) = ∑ i : Fin 11, if i ∈ B then 2 ^ (revPerm i).val else 0 := by
    unfold maskOf
    rw [Finset.sum_image (fun x _ y _ hxy => revPerm.injective hxy), ← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun i : Fin 11 => i ∈ B) = B := by ext x; simp
    rw [hfe]
  rw [hR, sum_finK]; unfold revMask
  have h0 : Nat.beq (Nat.land (maskOf B) 1) 0 = !(decide ((⟨0, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨0, by decide⟩
  have h1 : Nat.beq (Nat.land (maskOf B) 2) 0 = !(decide ((⟨1, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨1, by decide⟩
  have h2 : Nat.beq (Nat.land (maskOf B) 4) 0 = !(decide ((⟨2, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨2, by decide⟩
  have h3 : Nat.beq (Nat.land (maskOf B) 8) 0 = !(decide ((⟨3, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨3, by decide⟩
  have h4 : Nat.beq (Nat.land (maskOf B) 16) 0 = !(decide ((⟨4, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨4, by decide⟩
  have h5 : Nat.beq (Nat.land (maskOf B) 32) 0 = !(decide ((⟨5, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨5, by decide⟩
  have h6 : Nat.beq (Nat.land (maskOf B) 64) 0 = !(decide ((⟨6, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨6, by decide⟩
  have h7 : Nat.beq (Nat.land (maskOf B) 128) 0 = !(decide ((⟨7, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨7, by decide⟩
  have h8 : Nat.beq (Nat.land (maskOf B) 256) 0 = !(decide ((⟨8, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨8, by decide⟩
  have h9 : Nat.beq (Nat.land (maskOf B) 512) 0 = !(decide ((⟨9, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨9, by decide⟩
  have h10 : Nat.beq (Nat.land (maskOf B) 1024) 0 = !(decide ((⟨10, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨10, by decide⟩
  have hc : ∀ (b : Bool) (x : ℕ), (if (!b) = true then 0 else x) = (if b = true then x else 0) := by
    intro b x; cases b <;> rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  simp only [hc, decide_eq_true_eq]
  rfl

lemma hitMaskRaw_testBit (bs : List (Finset (Fin 11))) (acc : ℕ) (t : ℕ) (ht : t < witnessCodes.length) :
    (hitMaskRaw zTree acc (bs.map maskOf)).testBit t =
      (acc.testBit t && decide (∀ B ∈ bs, (∑ i ∈ B, decVec (witnessCodes[t]'ht) i) = (0 : K5))) := by
  induction bs generalizing acc with
  | nil => simp [hitMaskRaw]
  | cons B rest ih =>
    simp only [List.map_cons, hitMaskRaw, List.mem_cons, forall_eq_or_imp]
    cases hz : Nat.beq (Nat.land acc (zGet zTree (maskOf B))) 0
    · rw [ih, testBit_nland, zGet_zTree_testBit B t ht]
      by_cases h1 : (∑ i ∈ B, decVec (witnessCodes[t]'ht) i) = 0 <;>
      by_cases h2 : ∀ C ∈ rest, (∑ i ∈ C, decVec (witnessCodes[t]'ht) i) = 0 <;>
      simp [h1, h2]
    · have h0 := nbeq_true.mp hz
      have htb := congrArg (fun n => n.testBit t) h0
      rw [testBit_nland, zGet_zTree_testBit B t ht, Nat.zero_testBit] at htb
      rw [Nat.zero_testBit]
      cases ha : acc.testBit t
      · simp
      · rw [ha, Bool.true_and] at htb
        have hne : ¬ (∑ i ∈ B, decVec (witnessCodes[t]'ht) i) = 0 := by
          intro h; simp [h] at htb
        simp [hne]

def bitVal5 (p : ℕ × ℕ × ℕ × ℕ × ℕ) (t : ℕ) : ℕ :=
  (if p.1.testBit t then 1 else 0) +
  2 * (if p.2.1.testBit t then 1 else 0) +
  4 * (if p.2.2.1.testBit t then 1 else 0) +
  8 * (if p.2.2.2.1.testBit t then 1 else 0) +
  16 * (if p.2.2.2.2.testBit t then 1 else 0)

lemma addMask5_bitVal (b0 b1 b2 b3 b4 h t : ℕ) (hlt : bitVal5 (b0, b1, b2, b3, b4) t < 31) :
    bitVal5 (addMask5 b0 b1 b2 b3 b4 h) t =
      bitVal5 (b0, b1, b2, b3, b4) t + (if h.testBit t then 1 else 0) := by
  unfold addMask5
  cases hh : Nat.beq h 0
  · dsimp only
    cases hc0 : Nat.beq (Nat.land b0 h) 0
    · dsimp only
      cases hc1 : Nat.beq (Nat.land b1 (Nat.land b0 h)) 0
      · dsimp only
        simp only [bitVal5, testBit_nlxor, testBit_nland] at hlt ⊢
        cases hb0 : b0.testBit t <;> cases hb1 : b1.testBit t <;> cases hb2 : b2.testBit t <;>
        cases hb3 : b3.testBit t <;> cases hb4 : b4.testBit t <;> cases hhb : h.testBit t <;> simp_all
      · dsimp only
        have hc10 := congrArg (fun n => n.testBit t) (nbeq_true.mp hc1)
        simp only [testBit_nland, Nat.zero_testBit] at hc10
        simp only [bitVal5, testBit_nlxor, testBit_nland] at hlt ⊢
        cases hb0 : b0.testBit t <;> cases hb1 : b1.testBit t <;> cases hhb : h.testBit t <;> simp_all <;> omega
    · dsimp only
      have hc00 := congrArg (fun n => n.testBit t) (nbeq_true.mp hc0)
      simp only [testBit_nland, Nat.zero_testBit] at hc00
      simp only [bitVal5, testBit_nlxor] at hlt ⊢
      cases hb0 : b0.testBit t <;> cases hhb : h.testBit t <;> simp_all; omega
  · dsimp only
    rw [nbeq_true.mp hh, Nat.zero_testBit]; simp

lemma sumListMask5_eq (l : List (ℕ × ℤ)) (f : ℕ → ℕ) :
    ∀ (p : ℕ × ℕ × ℕ × ℕ × ℕ),
      (∀ i (hi : i < l.length), bitVal5 p i = f (l[i]'hi).1) →
      sumListMask p.1 (l.map Prod.snd) +
      2 * sumListMask p.2.1 (l.map Prod.snd) +
      4 * sumListMask p.2.2.1 (l.map Prod.snd) +
      8 * sumListMask p.2.2.2.1 (l.map Prod.snd) +
      16 * sumListMask p.2.2.2.2 (l.map Prod.snd) =
      (l.map fun q => q.2 * (f q.1 : ℤ)).sum := by
  induction l with
  | nil => intro _ _; simp [sumListMask]
  | cons q qs ih =>
    intro p hp
    simp only [List.map_cons, sumListMask, List.sum_cons]
    have h0 := hp 0 (by simp)
    have hbit : ∀ m : ℕ, (if Nat.beq (Nat.land m 1) 0 then (0 : ℤ) else q.2) =
        q.2 * (if m.testBit 0 = true then (1 : ℤ) else 0) := by
      intro m
      have hl := land_two_pow_zero m 0
      rw [Nat.pow_zero] at hl; rw [hl]
      cases m.testBit 0 <;> simp
    rw [hbit p.1, hbit p.2.1, hbit p.2.2.1, hbit p.2.2.2.1, hbit p.2.2.2.2]
    have hih := ih (Nat.shiftRight p.1 1, Nat.shiftRight p.2.1 1, Nat.shiftRight p.2.2.1 1,
                    Nat.shiftRight p.2.2.2.1 1, Nat.shiftRight p.2.2.2.2 1) (by
      intro i hi
      have hsi := hp (i + 1) (by simp; omega)
      simp only [bitVal5, testBit_nshr] at hsi ⊢
      simpa [Nat.add_comm] using hsi)
    have hbv : ((bitVal5 p 0 : ℕ) : ℤ) = (f q.1 : ℤ) := congrArg Nat.cast h0
    simp only [bitVal5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hbv
    have hq_head :
        q.2 * (if p.1.testBit 0 = true then (1 : ℤ) else 0) +
        2 * (q.2 * (if p.2.1.testBit 0 = true then (1 : ℤ) else 0)) +
        4 * (q.2 * (if p.2.2.1.testBit 0 = true then (1 : ℤ) else 0)) +
        8 * (q.2 * (if p.2.2.2.1.testBit 0 = true then (1 : ℤ) else 0)) +
        16 * (q.2 * (if p.2.2.2.2.testBit 0 = true then (1 : ℤ) else 0)) =
        q.2 * (f q.1 : ℤ) := by
      rw [← hbv]; ring
    have hring : ∀ (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℤ),
        (a0 + b0) + 2 * (a1 + b1) + 4 * (a2 + b2) + 8 * (a3 + b3) + 16 * (a4 + b4) =
        (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4) + (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4) := by
      intros; ring
    exact (hring _ _ _ _ _ _ _ _ _ _).trans (congrArg₂ (· + ·) hq_head hih)

lemma accumRotK_bitVal (bs : List (Finset (Fin 11))) :
    ∀ (r : ℕ), r ≤ 11 → ∀ (sh : Fin 11) (acc : ℕ × ℕ × ℕ × ℕ × ℕ) (t : ℕ) (ht : t < witnessCodes.length),
      bitVal5 acc t + r < 31 →
      bitVal5 (accumRotK zTree fullRayMask r ((bs.map fun B => B.image (rotPerm sh)).map maskOf) acc) t =
        bitVal5 acc t +
        ∑ k : Fin 11, if k.val < r then
          (if (∀ B ∈ bs, (∑ i ∈ B, decVec (witnessCodes[t]'ht) (rotPerm ⟨(sh.val + k.val) % 11, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
           then 1 else 0) else 0 := by
  intro r
  induction r with
  | zero => intro _ _ acc t _ _; simp [accumRotK]
  | succ r ih =>
    intro hr sh ⟨b0, b1, b2, b3, b4⟩ t ht hlt
    unfold accumRotK
    have hmap_rot : ((bs.map fun B => B.image (rotPerm sh)).map maskOf).map rot1Mask =
        (bs.map fun B => B.image (rotPerm ⟨(sh.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)).map maskOf := by
      simp only [List.map_map]
      apply List.map_congr_left; intro B _
      simp only [Function.comp_apply, rot1Mask_maskOf, Finset.image_image]
      congr 1; apply Finset.image_congr; intro i _
      apply Fin.ext; change ((i.val + sh.val) % 11 + 1) % 11 = (i.val + (sh.val + 1) % 11) % 11; omega
    rw [hmap_rot]
    set h := hitMaskRaw zTree fullRayMask ((bs.map fun B => B.image (rotPerm sh)).map maskOf)
    have hstep := addMask5_bitVal b0 b1 b2 b3 b4 h t (by omega)
    have hlt' : bitVal5 (addMask5 b0 b1 b2 b3 b4 h) t + r < 31 := by
      rw [hstep]; split_ifs <;> omega
    rw [ih (by omega) ⟨(sh.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ _ t ht hlt', hstep]
    have htb_h : h.testBit t = decide (∀ B ∈ bs, (∑ i ∈ B, decVec (witnessCodes[t]'ht) (rotPerm sh i)) = (0 : K5)) := by
      have htb := hitMaskRaw_testBit (bs.map fun B => B.image (rotPerm sh)) fullRayMask t ht
      have hfull : fullRayMask.testBit t = true := by
        unfold fullRayMask; rw [nshl_one, testBit_two_pow_sub_one]; simp [ht]
      rw [htb, hfull, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor <;> intro hall B hB
      · have := hall B hB; rwa [Finset.sum_image (fun x _ y _ hxy => (rotPerm sh).injective hxy)] at this
      · rw [Finset.sum_image (fun x _ y _ hxy => (rotPerm sh).injective hxy)]; exact hall B hB
    rw [htb_h, Nat.add_assoc]; congr 1
    let F (k : Fin 11) : ℕ :=
      if (∀ B ∈ bs, (∑ i ∈ B, decVec (witnessCodes[t]'ht) (rotPerm ⟨(sh.val + k.val) % 11, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
      then 1 else 0
    have hF0 : (if decide (∀ B ∈ bs, (∑ i ∈ B, decVec (witnessCodes[t]'ht) (rotPerm sh i)) = (0 : K5)) = true then 1 else 0) = F 0 := by
      have hsh0 : (⟨(sh.val + (0 : Fin 11).val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = sh := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt sh.isLt]
      unfold F; rw [hsh0]; simp only [decide_eq_true_eq]
    have hsum_shift : (∑ k : Fin 11, if k.val < r then
        (if (∀ B ∈ bs, (∑ i ∈ B, decVec (witnessCodes[t]'ht) (rotPerm ⟨((sh.val + 1) % 11 + k.val) % 11, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
         then 1 else 0) else 0) =
        ∑ k : Fin 11, if 1 ≤ k.val ∧ k.val < r + 1 then F k else 0 := by
      symm; rw [← Equiv.sum_comp (rotPerm ⟨1, by decide⟩)]; symm
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val < r
      · have h1 : (rotPerm ⟨1, by decide⟩ k).val = k.val + 1 := by
          change (k.val + 1) % 11 = k.val + 1; omega
        have hcond : 1 ≤ (rotPerm ⟨1, by decide⟩ k).val ∧ (rotPerm ⟨1, by decide⟩ k).val < r + 1 := by omega
        simp only [hk, hcond, and_self, ↓reduceIte, F]
        have harg : (⟨((sh.val + 1) % 11 + k.val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) =
            ⟨(sh.val + (rotPerm ⟨1, by decide⟩ k).val) % 11, Nat.mod_lt _ (by decide)⟩ := by
          apply Fin.ext; dsimp only; rw [h1]; omega
        rw [harg]
      · have hnc : ¬ (1 ≤ (rotPerm ⟨1, by decide⟩ k).val ∧ (rotPerm ⟨1, by decide⟩ k).val < r + 1) := by
          change ¬ (1 ≤ (k.val + 1) % 11 ∧ (k.val + 1) % 11 < r + 1); omega
        split_ifs; rfl
    rw [hF0, hsum_shift]
    have hsplit : (∑ k : Fin 11, if k.val < r + 1 then F k else 0) =
        (∑ k : Fin 11, if k = 0 then F k else 0) +
        (∑ k : Fin 11, if 1 ≤ k.val ∧ k.val < r + 1 then F k else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hkpos : 1 ≤ k.val := by have := Fin.val_ne_of_ne hk0; omega
        by_cases hkr : k.val < r + 1 <;> simp [hk0, hkpos, hkr]
    rw [hsplit, Finset.sum_ite_eq']; simp

-- ============================================================
-- Soundness of isCanonSq, prodNz0, checkOnePartRot
-- ============================================================
lemma sumSqMask_eq (bs : List (Finset (Fin 11))) (acc : ℕ) :
    sumSqMask (bs.map maskOf) acc = acc + (bs.map fun B => maskOf B * maskOf B).sum := by
  induction bs generalizing acc with
  | nil => simp [sumSqMask]
  | cons B rest ih =>
    simp only [List.map_cons, sumSqMask, List.sum_cons]
    rw [ih]; omega

lemma hasMask_eq (m0 : ℕ) (ms : List ℕ) :
    hasMask m0 ms = true ↔ m0 ∈ ms := by
  induction ms with
  | nil => simp [hasMask]
  | cons m rest ih =>
    unfold hasMask
    by_cases h : m = m0
    · subst h; simp
    · rw [nbeq_false.mpr h]; simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, Ne.symm h, false_or]

lemma checkCanonRot_true (m0 s2 : ℕ) (bs : List (Finset (Fin 11))) :
    ∀ (r : ℕ), r ≤ 11 → ∀ (sh : Fin 11),
      (∀ k : Fin 11, k.val < r →
        (∃ B ∈ bs, maskOf (B.image (rotPerm ⟨(sh.val + k.val) % 11, Nat.mod_lt _ (by decide)⟩)) = m0) →
        s2 ≤ (bs.map fun B => maskOf (B.image (rotPerm ⟨(sh.val + k.val) % 11, Nat.mod_lt _ (by decide)⟩)) *
          maskOf (B.image (rotPerm ⟨(sh.val + k.val) % 11, Nat.mod_lt _ (by decide)⟩))).sum) →
      checkCanonRot m0 s2 r ((bs.map fun B => B.image (rotPerm sh)).map maskOf) = true := by
  intro r
  induction r with
  | zero => intro _ _ _; rfl
  | succ r ih =>
    intro hr sh hall
    unfold checkCanonRot
    have hcur : (if hasMask m0 ((bs.map fun B => B.image (rotPerm sh)).map maskOf) then
        decide (s2 ≤ sumSqMask ((bs.map fun B => B.image (rotPerm sh)).map maskOf) 0) else true) = true := by
      cases hh : hasMask m0 ((bs.map fun B => B.image (rotPerm sh)).map maskOf)
      · rfl
      · simp only [↓reduceIte]; rw [decide_eq_true_iff, sumSqMask_eq, zero_add]
        have hmem := (hasMask_eq m0 _).mp hh
        simp only [List.mem_map] at hmem
        obtain ⟨B', ⟨B, hB, rfl⟩, hBm⟩ := hmem
        have hsh0 : (⟨(sh.val + (0 : Fin 11).val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = sh := by
          apply Fin.ext; simp [Nat.mod_eq_of_lt sh.isLt]
        have h0 := hall 0 (by omega)
        rw [hsh0] at h0
        simpa only [List.map_map, Function.comp_def] using h0 ⟨B, hB, hBm⟩
    rw [hcur]; dsimp only
    have hmap_rot : ((bs.map fun B => B.image (rotPerm sh)).map maskOf).map rot1Mask =
        (bs.map fun B => B.image (rotPerm ⟨(sh.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)).map maskOf := by
      simp only [List.map_map]
      apply List.map_congr_left; intro B _
      simp only [Function.comp_apply, rot1Mask_maskOf, Finset.image_image]
      congr 1; apply Finset.image_congr; intro i _
      apply Fin.ext; change ((i.val + sh.val) % 11 + 1) % 11 = (i.val + (sh.val + 1) % 11) % 11; omega
    rw [hmap_rot]
    apply ih (by omega)
    intro k hk hex
    have hk1 : (⟨k.val + 1, by omega⟩ : Fin 11).val < r + 1 := by simp; omega
    have harg : (⟨((sh.val + 1) % 11 + k.val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) =
        ⟨(sh.val + (⟨k.val + 1, by omega⟩ : Fin 11).val) % 11, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [harg] at hex ⊢
    exact hall ⟨k.val + 1, by omega⟩ hk1 hex

lemma prodNz0_eq (bs : List (Finset (Fin 11))) (acc : ℤ) :
    prodNz0 (bs.map maskOf) acc = acc * (bs.map fun B => nz0Count B.card).prod := by
  induction bs generalizing acc with
  | nil => simp [prodNz0]
  | cons B rest ih =>
    simp only [List.map_cons, prodNz0, popK_maskOf, List.prod_cons]
    rw [ih]; ring

set_option maxRecDepth 8192 in
lemma witnessWeights_len : witnessWeights.length ≤ 4 ^ (5 + 1) := by decide

lemma checkOnePartRot_unpack (zt : ZTree) (wt : QTree) (full m0 : ℕ) (ms : List ℕ)
    (hc : isCanonSq m0 ms = true)
    (hchk : checkOnePartRot zt wt full m0 ms = true) :
    ∀ q, q = accumRotK zt full 11 (ms.tail.map revMask) (accumRotK zt full 11 ms.tail (0, 0, 0, 0, 0)) →
    C_const * prodNz0 ms 1 +
      4 * ((if Nat.beq q.1 0 then (0 : ℤ) else sumQTree q.1 wt) +
           2 * (if Nat.beq q.2.1 0 then (0 : ℤ) else sumQTree q.2.1 wt) +
           4 * (if Nat.beq q.2.2.1 0 then (0 : ℤ) else sumQTree q.2.2.1 wt) +
           8 * (if Nat.beq q.2.2.2.1 0 then (0 : ℤ) else sumQTree q.2.2.2.1 wt) +
           16 * (if Nat.beq q.2.2.2.2 0 then (0 : ℤ) else sumQTree q.2.2.2.2 wt)) = 0 := by
  intro q hq
  unfold checkOnePartRot at hchk
  rw [hc] at hchk
  dsimp only at hchk
  rw [← hq] at hchk
  rcases q with ⟨b0, b1, b2, b3, b4⟩
  dsimp only at hchk ⊢
  rw [decide_eq_true_iff] at hchk
  have hconv : ∀ (a0 b0' c0 d0 e0 a1 b1' c1 d1 e1 : ℤ),
      a0 = a1 → b0' = b1' → c0 = c1 → d0 = d1 → e0 = e1 →
      C_const * prodNz0 ms 1 + 4 * (a0 + 2 * b0' + 4 * c0 + 8 * d0 + 16 * e0) = 0 →
      C_const * prodNz0 ms 1 + 4 * (a1 + 2 * b1' + 4 * c1 + 8 * d1 + 16 * e1) = 0 := by
    intros; subst_vars; assumption
  exact hconv _ _ _ _ _ _ _ _ _ _
    (by cases Nat.beq b0 0 <;> rfl)
    (by cases Nat.beq b1 0 <;> rfl)
    (by cases Nat.beq b2 0 <;> rfl)
    (by cases Nat.beq b3 0 <;> rfl)
    (by cases Nat.beq b4 0 <;> rfl)
    hchk

lemma checkOnePartRot_sound_gen (zt : ZTree) (wt : QTree) (hzt : zt = zTree) (hwt : wt = wTree)
    (P : Finset (Finset (Fin 11))) (hP : IsPart2 P)
    (m0 : ℕ) (bs : List (Finset (Fin 11))) (hnd : bs.Nodup) (hmem : ∀ B, B ∈ bs ↔ B ∈ P)
    (hcanon : ∀ d : Fin 22, (∃ B ∈ P, maskOf (B.image (dihPerm d)) = m0) →
      (∑ B ∈ P, maskOf B * maskOf B) ≤ ∑ B ∈ P, maskOf (B.image (dihPerm d)) * maskOf (B.image (dihPerm d)))
    (hchk : checkOnePartRot zt wt fullRayMask m0 (bs.map maskOf) = true) :
    (∑ a : Fin 11 → K5, if NZ0 a then yFun a * PartInd P a else (0 : ℤ)) = 0 := by
  have hPeq : P = bs.toFinset := by ext B; rw [List.mem_toFinset, hmem]
  have hsum_sq_eq : ∀ (f : Finset (Fin 11) → ℕ), (bs.map f).sum = ∑ B ∈ P, f B := by
    intro f; rw [hPeq, List.sum_toFinset _ hnd]
  have hcanon_bool : isCanonSq m0 (bs.map maskOf) = true := by
    unfold isCanonSq
    rw [Bool.and_eq_true, sumSqMask_eq, zero_add]
    have hbs1 : bs.map maskOf = (bs.map fun B => B.image (rotPerm 0)).map maskOf := by
      simp only [List.map_map]; apply List.map_congr_left; intro B _
      have hid : B.image (rotPerm 0) = B := by
        ext i; simp only [Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ => by
                 have h0 : rotPerm 0 j = j := Fin.ext (by change (j.val + 0) % 11 = j.val; omega)
                 exact (h0 ▸ hji) ▸ hj,
               fun hi => ⟨i, hi, Fin.ext (by change (i.val + 0) % 11 = i.val; omega)⟩⟩
      simp [hid]
    have hbs2 : (bs.map maskOf).map revMask =
        ((bs.map fun B => B.image revPerm).map fun B => B.image (rotPerm 0)).map maskOf := by
      simp only [List.map_map]; apply List.map_congr_left; intro B _
      simp only [Function.comp_apply, revMask_maskOf]
      have hid : (B.image revPerm).image (rotPerm 0) = B.image revPerm := by
        ext i; simp only [Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ => by
                 have h0 : rotPerm 0 j = j := Fin.ext (by change (j.val + 0) % 11 = j.val; omega)
                 exact (h0 ▸ hji) ▸ hj,
               fun hi => ⟨i, hi, Fin.ext (by change (i.val + 0) % 11 = i.val; omega)⟩⟩
      rw [hid]
    constructor
    · rw [hbs1]
      apply checkCanonRot_true m0 _ bs 11 le_rfl 0
      intro k _ hex
      have hperm : rotPerm ⟨((0 : Fin 11).val + k.val) % 11, Nat.mod_lt _ (by decide)⟩ = dihPerm ⟨k.val, by omega⟩ := by
        unfold dihPerm; simp only [k.isLt, ↓reduceDIte]; apply congrArg rotPerm; apply Fin.ext; simp [Nat.mod_eq_of_lt k.isLt]
      rw [hperm] at hex ⊢
      rw [hsum_sq_eq, hsum_sq_eq]
      obtain ⟨B, hB, hBm⟩ := hex
      exact hcanon ⟨k.val, by omega⟩ ⟨B, (hmem B).mp hB, hBm⟩
    · rw [hbs2]
      apply checkCanonRot_true m0 _ (bs.map fun B => B.image revPerm) 11 le_rfl 0
      intro k _ hex
      let k' : Fin 11 := ⟨(11 - k.val) % 11, Nat.mod_lt _ (by decide)⟩
      have harg : ∀ B : Finset (Fin 11),
          (B.image revPerm).image (rotPerm ⟨((0 : Fin 11).val + k.val) % 11, Nat.mod_lt _ (by decide)⟩) =
          B.image (dihPerm ⟨k'.val + 11, by omega⟩) := by
        intro B; rw [Finset.image_image]; apply Finset.image_congr; intro i _
        unfold dihPerm; simp only [show ¬ (k'.val + 11 < 11) by omega, ↓reduceDIte]
        apply Fin.ext
        simp only [rotPerm, revPerm, rotFun, revFun, Equiv.trans_apply, Equiv.coe_fn_mk, Function.comp_apply, Fin.val_zero, k']
        have := i.isLt; have := k.isLt; omega
      obtain ⟨B', hB', hBm⟩ := hex
      rw [List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      rw [harg B] at hBm
      simp only [List.map_map, Function.comp_def, harg]
      rw [hsum_sq_eq, hsum_sq_eq]
      exact hcanon ⟨k'.val + 11, by omega⟩ ⟨B, (hmem B).mp hB, hBm⟩
  have hchk_u := checkOnePartRot_unpack zt wt fullRayMask m0 (bs.map maskOf) hcanon_bool hchk _ rfl
  rw [prodNz0_eq, one_mul] at hchk_u
  rw [sum_yFun_partInd P hP]
  have hPne : bs ≠ [] := by
    intro he; obtain ⟨B, hBP, _⟩ := hP.2.2 0; have := (hmem B).mpr hBP; rw [he] at this; cases this
  cases hbc : bs with
  | nil => exact (hPne hbc).elim
  | cons B0 tail =>
    subst hbc
    simp only [List.map_cons, List.tail_cons] at hchk_u
    have ht1 : tail.map maskOf = (tail.map fun B => B.image (rotPerm 0)).map maskOf := by
      simp only [List.map_map]; apply List.map_congr_left; intro B _
      have hid : B.image (rotPerm 0) = B := by
        ext i; simp only [Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ => by
                 have h0 : rotPerm 0 j = j := Fin.ext (by change (j.val + 0) % 11 = j.val; omega)
                 exact (h0 ▸ hji) ▸ hj,
               fun hi => ⟨i, hi, Fin.ext (by change (i.val + 0) % 11 = i.val; omega)⟩⟩
      simp [hid]
    have ht2 : (tail.map maskOf).map revMask =
        ((tail.map fun B => B.image revPerm).map fun B => B.image (rotPerm 0)).map maskOf := by
      simp only [List.map_map]; apply List.map_congr_left; intro B _
      simp only [Function.comp_apply, revMask_maskOf]
      have hid : (B.image revPerm).image (rotPerm 0) = B.image revPerm := by
        ext i; simp only [Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ => by
                 have h0 : rotPerm 0 j = j := Fin.ext (by change (j.val + 0) % 11 = j.val; omega)
                 exact (h0 ▸ hji) ▸ hj,
               fun hi => ⟨i, hi, Fin.ext (by change (i.val + 0) % 11 = i.val; omega)⟩⟩
      rw [hid]
    set p1 := accumRotK zt fullRayMask 11 (tail.map maskOf) (0, 0, 0, 0, 0)
    set p2 := accumRotK zt fullRayMask 11 ((tail.map maskOf).map revMask) p1
    have hq_ev : ∀ m : ℕ, (if Nat.beq m 0 then (0 : ℤ) else sumQTree m wt) =
        sumListMask m witnessWeights := by
      intro m
      cases hm : Nat.beq m 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hwt]; unfold wTree; exact sumQTree_buildQTree 5 witnessWeights witnessWeights_len m
      · simp only [↓reduceIte]; rw [nbeq_true.mp hm, sumListMask_zero]
    have htail_iff : ∀ (code : ℕ) (hsum0 : ∑ i : Fin 11, decVec code i = 0) (π : Equiv.Perm (Fin 11)),
        (∀ B ∈ tail, (∑ i ∈ B, decVec code (π i)) = 0) ↔
        (∀ B ∈ P, (∑ i ∈ B, decVec code (π i)) = 0) := by
      intro code hsum0 π
      constructor
      · intro ht B hBP
        have hBm : B ∈ B0 :: tail := (hmem B).mpr hBP
        rcases List.mem_cons.mp hBm with hBeq | hBt
        · subst hBeq
          have hdisj : (P : Set (Finset (Fin 11))).PairwiseDisjoint id := fun X hX Y hY hne =>
            hP.2.1 X hX Y hY hne
          have htot : ∑ X ∈ P, ∑ i ∈ X, decVec code (π i) = 0 := by
            change ∑ X ∈ P, ∑ i ∈ id X, decVec code (π i) = 0
            rw [← Finset.sum_biUnion hdisj, part_biUnion_univ hP, Equiv.sum_comp π, hsum0]
          rw [← Finset.add_sum_erase _ _ hBP] at htot
          have herase : ∑ X ∈ P.erase B, ∑ i ∈ X, decVec code (π i) = 0 := by
            apply Finset.sum_eq_zero; intro X hX
            rw [Finset.mem_erase] at hX
            have hXm := (hmem X).mpr hX.2
            rcases List.mem_cons.mp hXm with rfl | hXt
            · exact (hX.1 rfl).elim
            · exact ht X hXt
          rw [herase, add_zero] at htot; exact htot
        · exact ht B hBt
      · intro hP_all B hBt
        exact hP_all B ((hmem B).mp (List.mem_cons_of_mem _ hBt))
    have htot_eq :
        (if Nat.beq p2.1 0 then (0 : ℤ) else sumQTree p2.1 wt) +
        2 * (if Nat.beq p2.2.1 0 then (0 : ℤ) else sumQTree p2.2.1 wt) +
        4 * (if Nat.beq p2.2.2.1 0 then (0 : ℤ) else sumQTree p2.2.2.1 wt) +
        8 * (if Nat.beq p2.2.2.2.1 0 then (0 : ℤ) else sumQTree p2.2.2.2.1 wt) +
        16 * (if Nat.beq p2.2.2.2.2 0 then (0 : ℤ) else sumQTree p2.2.2.2.2 wt) =
        (witnessList.map fun p => p.2 * (∑ d : Fin 22, PartInd P (dihVec d (decVec p.1)))).sum := by
      have hbr5 : ∀ (a0 b0 c0 d0 e0 a1 b1 c1 d1 e1 : ℤ),
          a0 = a1 → b0 = b1 → c0 = c1 → d0 = d1 → e0 = e1 →
          a0 + 2 * b0 + 4 * c0 + 8 * d0 + 16 * e0 = a1 + 2 * b1 + 4 * c1 + 8 * d1 + 16 * e1 := by
        intros; omega
      trans (sumListMask p2.1 witnessWeights + 2 * sumListMask p2.2.1 witnessWeights +
             4 * sumListMask p2.2.2.1 witnessWeights + 8 * sumListMask p2.2.2.2.1 witnessWeights +
             16 * sumListMask p2.2.2.2.2 witnessWeights)
      · exact hbr5 _ _ _ _ _ _ _ _ _ _ (hq_ev p2.1) (hq_ev p2.2.1) (hq_ev p2.2.2.1) (hq_ev p2.2.2.2.1) (hq_ev p2.2.2.2.2)
      · unfold witnessWeights
        let cntD (code : ℕ) : ℕ :=
          ∑ d : Fin 22, if (∀ B ∈ P, (∑ i ∈ B, dihVec d (decVec code) i) = (0 : K5)) then 1 else 0
        have hsum5 := sumListMask5_eq witnessList cntD p2 (by
          intro t ht
          have ht' : t < witnessCodes.length := by unfold witnessCodes; rw [List.length_map]; exact ht
          have hget_gen : ∀ (l : List (ℕ × ℤ)) (i : ℕ) (h1 : i < l.length) (h2 : i < (l.map Prod.fst).length),
              (l.map Prod.fst)[i]'h2 = (l[i]'h1).1 := fun _ _ _ _ => List.getElem_map Prod.fst
          have hcode_eq : witnessCodes[t]'ht' = (witnessList[t]'ht).1 := hget_gen witnessList t ht ht'
          have hp0 : (∑ i : Fin 11, decVec (witnessCodes[t]'ht') i) = 0 := by
            rw [hcode_eq]
            have hmem_t : witnessList[t]'ht ∈ witnessList := List.getElem_mem ht
            exact (checkVecExt_sound _ (List.all_eq_true.mp witness_all_ext _ hmem_t)).1.2
          have hp1_bv : bitVal5 p1 t =
              ∑ k : Fin 11, if k.val < 11 then
                (if (∀ B ∈ tail, (∑ i ∈ B, decVec (witnessCodes[t]'ht') (rotPerm ⟨((0 : Fin 11).val + k.val) % 11, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
                 then 1 else 0) else 0 := by
            have h := accumRotK_bitVal tail 11 le_rfl 0 (0, 0, 0, 0, 0) t ht' (by simp [bitVal5])
            rw [← ht1, ← hzt] at h
            have h0 : bitVal5 (0, 0, 0, 0, 0) t = 0 := by simp [bitVal5]
            rw [h0, zero_add] at h
            exact h
          have hp1_le : bitVal5 p1 t ≤ 11 := by
            rw [hp1_bv]
            calc _ ≤ ∑ _k : Fin 11, 1 := Finset.sum_le_sum fun k _ => by split_ifs <;> omega
              _ = 11 := by simp
          have hp2_bv : bitVal5 p2 t = bitVal5 p1 t +
              ∑ k : Fin 11, if k.val < 11 then
                (if (∀ B ∈ tail.map (fun B => B.image revPerm),
                    (∑ i ∈ B, decVec (witnessCodes[t]'ht') (rotPerm ⟨((0 : Fin 11).val + k.val) % 11, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
                 then 1 else 0) else 0 := by
            have h := accumRotK_bitVal (tail.map fun B => B.image revPerm) 11 le_rfl 0 p1 t ht' (by omega)
            rw [← ht2, ← hzt] at h; exact h
          rw [hp2_bv, hp1_bv]
          unfold cntD; rw [← hcode_eq]
          have hsplitD : (∑ d : Fin 22, if (∀ B ∈ P, (∑ i ∈ B, dihVec d (decVec (witnessCodes[t]'ht')) i) = (0 : K5)) then 1 else 0) =
              (∑ k : Fin 11, if (∀ B ∈ P, (∑ i ∈ B, dihVec ⟨k.val, by omega⟩ (decVec (witnessCodes[t]'ht')) i) = (0 : K5)) then 1 else 0) +
              (∑ k : Fin 11, if (∀ B ∈ P, (∑ i ∈ B, dihVec ⟨k.val + 11, by omega⟩ (decVec (witnessCodes[t]'ht')) i) = (0 : K5)) then 1 else 0) := by
            let eD : Fin 11 ⊕ Fin 11 ≃ Fin 22 :=
              { toFun := Sum.elim (fun k => ⟨k.val, by omega⟩) (fun k => ⟨k.val + 11, by omega⟩)
                invFun := fun d => if h : d.val < 11 then Sum.inl ⟨d.val, h⟩ else Sum.inr ⟨d.val - 11, by omega⟩
                left_inv := fun s => by cases s with | inl k => simp [k.isLt] | inr k => simp [show ¬ (k.val + 11 < 11) by omega]
                right_inv := fun d => by
                  by_cases h : d.val < 11
                  · simp [h]
                  · simp [h]; apply Fin.ext; simp; omega }
            rw [← Equiv.sum_comp eD, Fintype.sum_sum_type]; rfl
          rw [hsplitD]
          refine congrArg₂ (· + ·) ?_ ?_
          · apply Finset.sum_congr rfl; intro k _
            simp only [k.isLt, ↓reduceIte, dihVec, Fin.val_zero]
            have hperm : dihPerm ⟨k.val, by omega⟩ = rotPerm ⟨(0 + k.val) % 11, Nat.mod_lt _ (by decide)⟩ := by
              unfold dihPerm; simp only [k.isLt, ↓reduceDIte]; apply congrArg rotPerm; apply Fin.ext; simp [Nat.mod_eq_of_lt k.isLt]
            have hiff_k : (∀ B ∈ tail, (∑ i ∈ B, decVec (witnessCodes[t]'ht') (rotPerm ⟨(0 + k.val) % 11, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5)) ↔
                (∀ B ∈ P, (∑ i ∈ B, decVec (witnessCodes[t]'ht') (dihPerm ⟨k.val, by omega⟩ i)) = (0 : K5)) := by
              rw [hperm]; exact htail_iff _ hp0 _
            exact ite_congr (propext hiff_k) (fun _ => rfl) (fun _ => rfl)
          · let negK : Equiv.Perm (Fin 11) :=
              { toFun := fun k => ⟨(11 - k.val) % 11, Nat.mod_lt _ (by decide)⟩
                invFun := fun k => ⟨(11 - k.val) % 11, Nat.mod_lt _ (by decide)⟩
                left_inv := fun k => Fin.ext (by dsimp only; have := k.isLt; omega)
                right_inv := fun k => Fin.ext (by dsimp only; have := k.isLt; omega) }
            rw [← Equiv.sum_comp negK]
            apply Finset.sum_congr rfl; intro k _
            simp only [(negK k).isLt, ↓reduceIte, dihVec, Fin.val_zero]
            have hiff1 : (∀ B ∈ tail.map (fun B => B.image revPerm),
                (∑ i ∈ B, decVec (witnessCodes[t]'ht') (rotPerm ⟨(0 + (negK k).val) % 11, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5)) ↔
                (∀ B ∈ tail, (∑ i ∈ B, decVec (witnessCodes[t]'ht') (dihPerm ⟨k.val + 11, by omega⟩ i)) = (0 : K5)) := by
              simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
              have harg : ∀ i : Fin 11,
                  rotPerm ⟨(0 + (negK k).val) % 11, Nat.mod_lt _ (by decide)⟩ (revPerm i) =
                  dihPerm ⟨k.val + 11, by omega⟩ i := by
                intro i
                unfold dihPerm; simp only [show ¬ (k.val + 11 < 11) by omega, ↓reduceDIte]
                apply Fin.ext
                simp only [rotPerm, revPerm, rotFun, revFun, Equiv.trans_apply, Equiv.coe_fn_mk, negK]
                have := i.isLt; have := k.isLt; omega
              constructor <;> intro hall B hB
              · have h1 := hall B hB
                rw [Finset.sum_image (fun x _ y _ hxy => revPerm.injective hxy)] at h1
                simpa only [harg] using h1
              · rw [Finset.sum_image (fun x _ y _ hxy => revPerm.injective hxy)]
                simpa only [harg] using hall B hB
            have hiff2 := hiff1.trans (htail_iff _ hp0 (dihPerm ⟨k.val + 11, by omega⟩))
            exact ite_congr (propext hiff2) (fun _ => rfl) (fun _ => rfl))
        rw [hsum5]
        apply congrArg List.sum; apply List.map_congr_left; intro p _
        refine congrArg (p.2 * ·) ?_; unfold cntD; push_cast
        apply Finset.sum_congr rfl; intro d _
        unfold PartInd; split_ifs <;> rfl
    have hprod : (∏ B ∈ P, nz0Count B.card) = (nz0Count B0.card :: List.map (fun B => nz0Count B.card) tail).prod := by
      rw [hPeq, List.prod_toFinset _ hnd]; rfl
    have hfin : ∀ (c a1 a2 x y : ℤ), a1 = a2 → x = y → c * a2 + 4 * x = 0 → c * a1 + 4 * y = 0 := by
      intros; subst_vars; assumption
    exact hfin C_const _ _ _ _ hprod htot_eq hchk_u

-- ============================================================

lemma checkOnePartRot_sound (P : Finset (Finset (Fin 11))) (hP : IsPart2 P)
    (m0 : ℕ) (bs : List (Finset (Fin 11))) (hnd : bs.Nodup) (hmem : ∀ B, B ∈ bs ↔ B ∈ P)
    (hcanon : ∀ d : Fin 22, (∃ B ∈ P, maskOf (B.image (dihPerm d)) = m0) →
      (∑ B ∈ P, maskOf B * maskOf B) ≤ ∑ B ∈ P, maskOf (B.image (dihPerm d)) * maskOf (B.image (dihPerm d)))
    (hchk : checkOnePartRot zTreeLit wTreeLit fullRayMask m0 (bs.map maskOf) = true) :
    (∑ a : Fin 11 → K5, if NZ0 a then yFun a * PartInd P a else (0 : ℤ)) = 0 :=
  checkOnePartRot_sound_gen zTreeLit wTreeLit zTreeLit_eq wTreeLit_eq P hP m0 bs hnd hmem hcanon hchk

-- Dihedral invariance & submask-jumping enumeration soundness
-- ============================================================
def dihPart (d : Fin 22) (P : Finset (Finset (Fin 11))) : Finset (Finset (Fin 11)) :=
  P.image (fun B => B.image (dihPerm d))

lemma isPart2_dihPart (d : Fin 22) {P : Finset (Finset (Fin 11))} (hP : IsPart2 P) :
    IsPart2 (dihPart d P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B' hB'; obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
    rw [Finset.card_image_of_injective _ (dihPerm d).injective]; exact hP.1 B hBP
  · intro B' hB' C' hC' hne
    obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hC'
    have hBC : B ≠ C := fun h => hne (h ▸ rfl)
    rw [Finset.disjoint_left]; intro x hxB hxC
    obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp hxB
    obtain ⟨v, hvC, huv⟩ := Finset.mem_image.mp hxC
    exact Finset.disjoint_left.mp (hP.2.1 B hBP C hCP hBC) huB ((dihPerm d).injective huv ▸ hvC)
  · intro i
    obtain ⟨B, hBP, hiB⟩ := hP.2.2 ((dihPerm d).symm i)
    refine ⟨B.image (dihPerm d), Finset.mem_image.mpr ⟨B, hBP, rfl⟩,
      Finset.mem_image.mpr ⟨(dihPerm d).symm i, hiB, (dihPerm d).apply_symm_apply i⟩⟩

lemma dihPerm_comp (d1 d2 : Fin 22) : ∃ d3 : Fin 22, ∀ i : Fin 11, dihPerm d1 (dihPerm d2 i) = dihPerm d3 i := by
  fin_cases d1 <;> fin_cases d2 <;> decide

lemma dih_group_sum (P : Finset (Finset (Fin 11))) (v : Fin 11 → K5) (d0 : Fin 22) :
    (∑ d : Fin 22, PartInd (dihPart d0 P) (dihVec d v)) =
      ∑ d : Fin 22, PartInd P (dihVec d v) := by
  have hpi : ∀ d : Fin 22, PartInd (dihPart d0 P) (dihVec d v) =
      PartInd P (fun i => v (dihPerm d (dihPerm d0 i))) := by
    intro d; unfold PartInd dihPart dihVec
    have hiff : (∀ B' ∈ P.image (fun B => B.image (dihPerm d0)), (∑ j ∈ B', v (dihPerm d j)) = 0) ↔
        (∀ B ∈ P, (∑ i ∈ B, v (dihPerm d (dihPerm d0 i))) = 0) := by
      constructor
      · intro h B hB
        have := h (B.image (dihPerm d0)) (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
        rwa [Finset.sum_image (fun x _ y _ hxy => (dihPerm d0).injective hxy)] at this
      · intro h B' hB'
        obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
        rw [Finset.sum_image (fun x _ y _ hxy => (dihPerm d0).injective hxy)]; exact h B hBP
    simp only [hiff]
  simp_rw [hpi]
  choose f hf using fun d => dihPerm_comp d d0
  have hinj : Function.Injective f := by
    intro a b hab; apply dihPerm_inj; ext i
    have h1 := hf a ((dihPerm d0).symm i); have h2 := hf b ((dihPerm d0).symm i)
    rw [Equiv.apply_symm_apply] at h1 h2; rw [h1, h2, hab]
  have hfb : Function.Bijective f := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hcongr : ∀ d : Fin 22, PartInd P (fun i => v (dihPerm d (dihPerm d0 i))) = PartInd P (dihVec (f d) v) := by
    intro d; congr 1; funext i; exact congrArg v (hf d i)
  simp_rw [hcongr]
  exact Equiv.sum_comp (Equiv.ofBijective f hfb) (fun d => PartInd P (dihVec d v))

lemma sum_yFun_dihPart (d0 : Fin 22) (P : Finset (Finset (Fin 11))) (hP : IsPart2 P) :
    (∑ a : Fin 11 → K5, if NZ0 a then yFun a * PartInd (dihPart d0 P) a else (0 : ℤ)) =
      ∑ a : Fin 11 → K5, if NZ0 a then yFun a * PartInd P a else (0 : ℤ) := by
  rw [sum_yFun_partInd (dihPart d0 P) (isPart2_dihPart d0 hP), sum_yFun_partInd P hP]
  have hprod : (∏ B' ∈ dihPart d0 P, nz0Count B'.card) = ∏ B ∈ P, nz0Count B.card := by
    unfold dihPart; rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun B _ => by rw [Finset.card_image_of_injective _ (dihPerm d0).injective]
    · intro B _ C _ hBC; dsimp only at hBC; ext i
      constructor <;> intro hi
      · have h1 : dihPerm d0 i ∈ B.image (dihPerm d0) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        rw [hBC] at h1; obtain ⟨j, hjC, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d0).injective hji ▸ hjC
      · have h1 : dihPerm d0 i ∈ C.image (dihPerm d0) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        rw [← hBC] at h1; obtain ⟨j, hjB, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d0).injective hji ▸ hjB
  rw [hprod]; congr 2; apply congrArg List.sum; apply List.map_congr_left; intro p _
  rw [dih_group_sum P (decVec p.1) d0]

lemma dihMask_eq (d : Fin 22) (B : Finset (Fin 11)) :
    dihMask d.val (maskOf B) = maskOf (B.image (dihPerm d)) := by
  have hbit : ∀ i : Fin 11, Nat.beq (Nat.land (maskOf B) (2 ^ i.val)) 0 = !(decide (i ∈ B)) := by
    intro i; rw [land_two_pow_zero, testBit_maskOf]
  have hR : maskOf (B.image (dihPerm d)) = ∑ i : Fin 11, if i ∈ B then 2 ^ (dihPerm d i).val else 0 := by
    unfold maskOf
    rw [Finset.sum_image (fun x _ y _ hxy => (dihPerm d).injective hxy), ← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun i : Fin 11 => i ∈ B) = B := by ext x; simp
    rw [hfe]
  rw [hR, sum_finK]; unfold dihMask
  have h0 : Nat.beq (Nat.land (maskOf B) 1) 0 = !(decide ((⟨0, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨0, by decide⟩
  have h1 : Nat.beq (Nat.land (maskOf B) 2) 0 = !(decide ((⟨1, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨1, by decide⟩
  have h2 : Nat.beq (Nat.land (maskOf B) 4) 0 = !(decide ((⟨2, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨2, by decide⟩
  have h3 : Nat.beq (Nat.land (maskOf B) 8) 0 = !(decide ((⟨3, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨3, by decide⟩
  have h4 : Nat.beq (Nat.land (maskOf B) 16) 0 = !(decide ((⟨4, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨4, by decide⟩
  have h5 : Nat.beq (Nat.land (maskOf B) 32) 0 = !(decide ((⟨5, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨5, by decide⟩
  have h6 : Nat.beq (Nat.land (maskOf B) 64) 0 = !(decide ((⟨6, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨6, by decide⟩
  have h7 : Nat.beq (Nat.land (maskOf B) 128) 0 = !(decide ((⟨7, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨7, by decide⟩
  have h8 : Nat.beq (Nat.land (maskOf B) 256) 0 = !(decide ((⟨8, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨8, by decide⟩
  have h9 : Nat.beq (Nat.land (maskOf B) 512) 0 = !(decide ((⟨9, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨9, by decide⟩
  have h10 : Nat.beq (Nat.land (maskOf B) 1024) 0 = !(decide ((⟨10, by decide⟩ : Fin 11) ∈ B)) := hbit ⟨10, by decide⟩
  have hc : ∀ (b : Bool) (x : ℕ), (if (!b) = true then 0 else x) = (if b = true then x else 0) := by
    intro b x; cases b <;> rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  simp only [hc, decide_eq_true_eq, nshl_one]
  have hd : ∀ i : Fin 11, (dihPerm d i).val =
      if d.val < 11 then (i.val + d.val) % 11 else 10 - ((i.val + (d.val - 11)) % 11) := by
    intro i; unfold dihPerm; split_ifs <;> rfl
  rw [hd ⟨0, by decide⟩, hd ⟨1, by decide⟩, hd ⟨2, by decide⟩, hd ⟨3, by decide⟩, hd ⟨4, by decide⟩, hd ⟨5, by decide⟩, hd ⟨6, by decide⟩, hd ⟨7, by decide⟩, hd ⟨8, by decide⟩, hd ⟨9, by decide⟩, hd ⟨10, by decide⟩]

lemma minDihAux_le (m : ℕ) : ∀ n best, minDihAux m n best ≤ best ∧ ∀ d < n, minDihAux m n best ≤ dihMask d m := by
  intro n
  induction n with
  | zero => intro best; exact ⟨le_rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    intro best; unfold minDihAux
    have ⟨h1, h2⟩ := ih (if dihMask n m < best then dihMask n m else best)
    refine ⟨le_trans h1 (by split_ifs <;> omega), fun d hd => ?_⟩
    by_cases hdn : d < n
    · exact h2 d hdn
    · have heq : d = n := by omega
      subst heq; exact le_trans h1 (by split_ifs <;> omega)

lemma minDihAux_ge (m m0 : ℕ) : ∀ n best, m0 ≤ best → (∀ d < n, m0 ≤ dihMask d m) → m0 ≤ minDihAux m n best := by
  intro n
  induction n with
  | zero => intro best hb _; exact hb
  | succ n ih =>
    intro best hb hall; unfold minDihAux; apply ih
    · split_ifs
      · exact hall n (Nat.lt_succ_self n)
      · exact hb
    · intro d hd; exact hall d (Nat.lt_succ_of_lt hd)

lemma le_minDihMask_of (m m0 : ℕ) (h0 : m0 ≤ m) (hall : ∀ d : Fin 22, m0 ≤ dihMask d.val m) :
    m0 ≤ minDihMask m :=
  minDihAux_ge m m0 22 m h0 (fun d hd => hall ⟨d, hd⟩)

lemma checkMinDihAux_sound : ∀ n, checkMinDihAux n = true → ∀ m < n, zGet minDihTree m = minDihMask m := by
  intro n
  induction n with
  | zero => intro _ _ h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro h m hm; unfold checkMinDihAux at h
    cases heq : Nat.beq (zGet minDihTree n) (minDihMask n)
    · rw [heq] at h; cases h
    · rw [heq] at h
      by_cases hlt : m < n
      · exact ih h m hlt
      · have hmn : m = n := by omega
        subst hmn; exact nbeq_true.mp heq

lemma zGet_minDihTree {m : ℕ} (hm : m < 2048) : zGet minDihTree m = minDihMask m :=
  checkMinDihAux_sound 2048 checkMinDih_ok m hm

lemma firstBitK_mem {S : Finset (Fin 11)} (hS : S.Nonempty) :
    ∃ h : firstBitK (maskOf S) < 11, ⟨firstBitK (maskOf S), h⟩ ∈ S := by
  have hbit : ∀ i : Fin 11, (!Nat.beq (Nat.land (maskOf S) (2 ^ i.val)) 0) = decide (i ∈ S) := by
    intro i; rw [land_two_pow_zero, testBit_maskOf, Bool.not_not]
  unfold firstBitK
  have h0 : (!Nat.beq (Nat.land (maskOf S) 1) 0) = decide ((⟨0, by decide⟩ : Fin 11) ∈ S) := hbit ⟨0, by decide⟩
  have h1 : (!Nat.beq (Nat.land (maskOf S) 2) 0) = decide ((⟨1, by decide⟩ : Fin 11) ∈ S) := hbit ⟨1, by decide⟩
  have h2 : (!Nat.beq (Nat.land (maskOf S) 4) 0) = decide ((⟨2, by decide⟩ : Fin 11) ∈ S) := hbit ⟨2, by decide⟩
  have h3 : (!Nat.beq (Nat.land (maskOf S) 8) 0) = decide ((⟨3, by decide⟩ : Fin 11) ∈ S) := hbit ⟨3, by decide⟩
  have h4 : (!Nat.beq (Nat.land (maskOf S) 16) 0) = decide ((⟨4, by decide⟩ : Fin 11) ∈ S) := hbit ⟨4, by decide⟩
  have h5 : (!Nat.beq (Nat.land (maskOf S) 32) 0) = decide ((⟨5, by decide⟩ : Fin 11) ∈ S) := hbit ⟨5, by decide⟩
  have h6 : (!Nat.beq (Nat.land (maskOf S) 64) 0) = decide ((⟨6, by decide⟩ : Fin 11) ∈ S) := hbit ⟨6, by decide⟩
  have h7 : (!Nat.beq (Nat.land (maskOf S) 128) 0) = decide ((⟨7, by decide⟩ : Fin 11) ∈ S) := hbit ⟨7, by decide⟩
  have h8 : (!Nat.beq (Nat.land (maskOf S) 256) 0) = decide ((⟨8, by decide⟩ : Fin 11) ∈ S) := hbit ⟨8, by decide⟩
  have h9 : (!Nat.beq (Nat.land (maskOf S) 512) 0) = decide ((⟨9, by decide⟩ : Fin 11) ∈ S) := hbit ⟨9, by decide⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  by_cases c0 : (⟨0, by decide⟩ : Fin 11) ∈ S
  · simp only [c0, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
  · simp only [c0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : (⟨1, by decide⟩ : Fin 11) ∈ S
    · simp only [c1, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
    · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : (⟨2, by decide⟩ : Fin 11) ∈ S
      · simp only [c2, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases c3 : (⟨3, by decide⟩ : Fin 11) ∈ S
        · simp only [c3, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
        · simp only [c3, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases c4 : (⟨4, by decide⟩ : Fin 11) ∈ S
          · simp only [c4, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
          · simp only [c4, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases c5 : (⟨5, by decide⟩ : Fin 11) ∈ S
            · simp only [c5, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
            · simp only [c5, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases c6 : (⟨6, by decide⟩ : Fin 11) ∈ S
              · simp only [c6, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
              · simp only [c6, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases c7 : (⟨7, by decide⟩ : Fin 11) ∈ S
                · simp only [c7, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
                · simp only [c7, decide_false, Bool.false_eq_true, ↓reduceIte]
                  by_cases c8 : (⟨8, by decide⟩ : Fin 11) ∈ S
                  · simp only [c8, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
                  · simp only [c8, decide_false, Bool.false_eq_true, ↓reduceIte]
                    by_cases c9 : (⟨9, by decide⟩ : Fin 11) ∈ S
                    · simp only [c9, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
                    · simp only [c9, decide_false, Bool.false_eq_true, ↓reduceIte]
                      refine ⟨by decide, ?_⟩
                      obtain ⟨x, hx⟩ := hS
                      fin_cases x <;> first | exact (c0 hx).elim | exact (c1 hx).elim | exact (c2 hx).elim | exact (c3 hx).elim | exact (c4 hx).elim | exact (c5 hx).elim | exact (c6 hx).elim | exact (c7 hx).elim | exact (c8 hx).elim | exact (c9 hx).elim | exact hx


lemma land_le_left (a b : ℕ) : Nat.land a b ≤ a := by
  change a &&& b ≤ a; exact Nat.and_le_left

lemma land_pred_submask : ∀ (n b x rem : ℕ), b < 2 ^ n →
    Nat.land b rem = b → Nat.land x rem = x → x < b → x ≤ Nat.land (b - 1) rem := by
  intro n
  induction n with
  | zero => intro b x _ hb _ _ hxb; omega
  | succ n ih =>
    intro b x rem hbn hbr hxr hxb
    have hdiv_land : ∀ u v : ℕ, Nat.land u v = 2 * Nat.land (u / 2) (v / 2) + (u % 2) * (v % 2) := by
      intro u v
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero =>
        rw [testBit_nland, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
        rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp [hu, hv]
      | succ k =>
        rw [testBit_nland, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hlt : (u % 2) * (v % 2) < 2 := by
          rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
          rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp [hu, hv]
        have hdiv : (2 * Nat.land (u / 2) (v / 2) + (u % 2) * (v % 2)) / 2 = Nat.land (u / 2) (v / 2) := by omega
        rw [hdiv, testBit_nland]
    have hbr_d : Nat.land (b / 2) (rem / 2) = b / 2 := by
      have := hdiv_land b rem; rw [hbr] at this
      have hle : Nat.land (b / 2) (rem / 2) ≤ b / 2 := land_le_left _ _
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one rem with hr | hr <;> (rw [hb, hr] at this; omega)
    have hxr_d : Nat.land (x / 2) (rem / 2) = x / 2 := by
      have := hdiv_land x rem; rw [hxr] at this
      have hle : Nat.land (x / 2) (rem / 2) ≤ x / 2 := land_le_left _ _
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one rem with hr | hr <;> (rw [hx, hr] at this; omega)
    have hx_bit : x % 2 ≤ rem % 2 := by
      have := hdiv_land x rem; rw [hxr, hxr_d] at this
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one rem with hr | hr <;> (rw [hx, hr] at this; omega)
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have hb_pos : 0 < b / 2 := by omega
      have hx_lt : x / 2 < b / 2 := by omega
      have hsub_div : (b - 1) / 2 = b / 2 - 1 := by omega
      have hsub_mod : (b - 1) % 2 = 1 := by omega
      have hstep := ih (b / 2) (x / 2) (rem / 2) (by rw [Nat.pow_succ] at hbn; omega) hbr_d hxr_d hx_lt
      rw [hdiv_land (b - 1) rem, hsub_div, hsub_mod]
      omega
    · have hsub_div : (b - 1) / 2 = b / 2 := by omega
      have hsub_mod : (b - 1) % 2 = 0 := by omega
      rw [hdiv_land (b - 1) rem, hsub_div, hsub_mod, hbr_d]
      omega

lemma land_idem_right (a r : ℕ) : Nat.land (Nat.land a r) r = Nat.land a r := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_nland, testBit_nland]; cases a.testBit k <;> cases r.testBit k <;> rfl

lemma checkSubMask_sound {go : ℕ → List ℕ → Bool} {rem m0 fb : ℕ} {acc : List ℕ} :
    ∀ fuel b, b < fuel → b < 2048 → Nat.land b rem = b →
      checkSubMask go rem m0 fb acc fuel b = true →
      ∀ x, 0 < x → x ≤ b → Nat.land x rem = x →
        Nat.beq (Nat.land x fb) 0 = false →
        2 ≤ popK x → m0 ≤ minDihMask x →
        (rem - x = 0 ∨ 2 ≤ popK (rem - x)) →
        go (rem - x) (x :: acc) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ h; exact (Nat.not_lt_zero _ h).elim
  | succ fuel ih =>
    intro b hbf hblt hbr hchk x hxpos hxb hxr hfb hpop hmin hrem
    cases b with
    | zero => exact (Nat.not_lt_zero _ (lt_of_lt_of_le hxpos hxb)).elim
    | succ b0 =>
      simp only [checkSubMask] at hchk
      have hmd : zGet minDihTree (b0 + 1) = minDihMask (b0 + 1) := zGet_minDihTree hblt
      cases hok : (if !Nat.beq (Nat.land (b0 + 1) fb) 0 && decide (2 ≤ popK (b0 + 1)) &&
          decide (m0 ≤ zGet minDihTree (b0 + 1)) then
          if Nat.beq (rem - (b0 + 1)) 0 || decide (2 ≤ popK (rem - (b0 + 1))) then
            go (rem - (b0 + 1)) ((b0 + 1) :: acc)
          else true
        else true)
      · rw [hok] at hchk; cases hchk
      · rw [hok] at hchk
        by_cases heq : x = b0 + 1
        · subst heq
          rw [hmd] at hok
          simp only [hfb, Bool.not_false, decide_eq_true hpop, decide_eq_true hmin, Bool.and_self, ↓reduceIte] at hok
          rcases hrem with hr0 | hr2
          · have hb0 : Nat.beq (rem - (b0 + 1)) 0 = true := nbeq_true.mpr hr0
            simp only [hb0, Bool.true_or, ↓reduceIte] at hok; exact hok
          · have hb2 : decide (2 ≤ popK (rem - (b0 + 1))) = true := decide_eq_true hr2
            simp only [hb2, Bool.or_true, ↓reduceIte] at hok; exact hok
        · have hlt : x < b0 + 1 := by omega
          have hnext_le : Nat.land b0 rem ≤ b0 := land_le_left b0 rem
          have hxb' : x ≤ Nat.land b0 rem :=
            land_pred_submask 11 (b0 + 1) x rem (by change b0 + 1 < 2048; exact hblt) hbr hxr hlt
          exact ih (Nat.land b0 rem) (by omega) (by omega) (land_idem_right b0 rem) hchk
            x hxpos hxb' hxr hfb hpop hmin hrem

lemma checkRemFast_pos_eq (fuel rem m0 : ℕ) (hpos : 0 < rem) (acc : List ℕ) :
    checkRemFast zTreeLit wTreeLit fullRayMask (fuel + 1) rem m0 acc =
      checkSubMask (fun rem' acc' => checkRemFast zTreeLit wTreeLit fullRayMask fuel rem' m0 acc')
        rem m0 (Nat.shiftLeft 1 (firstBitK rem)) acc (rem + 1) rem := by
  cases rem with
  | zero => omega
  | succ r => rfl

lemma maskOf_subset_land_eq {B S : Finset (Fin 11)} (h : B ⊆ S) :
    Nat.land (maskOf B) (maskOf S) = maskOf B := by
  apply Nat.eq_of_testBit_eq; intro k; rw [testBit_nland]
  by_cases hk : k < 11
  · rw [testBit_maskOf B ⟨k, hk⟩, testBit_maskOf S ⟨k, hk⟩]
    by_cases hB : (⟨k, hk⟩ : Fin 11) ∈ B
    · simp [hB, h hB]
    · simp [hB]
  · rw [testBit_maskOf_ge B (by omega)]; simp

lemma maskOf_mem_land {B : Finset (Fin 11)} {i : Fin 11} (hi : i ∈ B) :
    Nat.beq (Nat.land (maskOf B) (Nat.shiftLeft 1 i.val)) 0 = false := by
  rw [nshl_one, land_two_pow_zero, testBit_maskOf]; simp [hi]

lemma maskOf_lt (B : Finset (Fin 11)) : maskOf B < 2048 := by
  have hle : maskOf B ≤ maskOf (Finset.univ : Finset (Fin 11)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [maskOf_univ] at hle; omega

lemma checkRemFast_sound (fuel : ℕ) :
    ∀ (Q : Finset (Finset (Fin 11))) (acc : List (Finset (Fin 11))) (m0 : ℕ),
      Q.card < fuel →
      (∀ B ∈ Q, 2 ≤ B.card) →
      (∀ B ∈ Q, ∀ C ∈ Q, B ≠ C → Disjoint B C) →
      (∀ B ∈ Q, m0 ≤ minDihMask (maskOf B)) →
      checkRemFast zTreeLit wTreeLit fullRayMask fuel (maskOf (Q.biUnion id)) m0 (acc.map maskOf) = true →
      ∃ bs : List (Finset (Fin 11)), bs.Nodup ∧ (∀ B, B ∈ bs ↔ B ∈ Q) ∧
        checkOnePartRot zTreeLit wTreeLit fullRayMask m0 ((bs ++ acc).map maskOf) = true := by
  induction fuel with
  | zero => intro _ _ _ h; exact (Nat.not_lt_zero _ h).elim
  | succ fuel ih =>
    intro Q acc m0 hcard hsz hdisj hmin hchk
    by_cases hQe : Q = ∅
    · subst hQe; simp only [Finset.biUnion_empty, maskOf, Finset.sum_empty] at hchk
      unfold checkRemFast at hchk; exact ⟨[], List.nodup_nil, by simp, hchk⟩
    · have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQe
      have hSne : (Q.biUnion id).Nonempty := by
        obtain ⟨B, hBQ⟩ := hQne
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < B.card by have := hsz B hBQ; omega)
        exact ⟨x, Finset.mem_biUnion.mpr ⟨B, hBQ, hx⟩⟩
      have hrem_pos : 0 < maskOf (Q.biUnion id) := by
        obtain ⟨x, hx⟩ := hSne
        have hle : 2 ^ x.val ≤ maskOf (Q.biUnion id) :=
          Finset.single_le_sum (f := fun i : Fin 11 => 2 ^ i.val) (fun _ _ => Nat.zero_le _) hx
        have hpos : 0 < 2 ^ x.val := Nat.two_pow_pos _; omega
      rw [checkRemFast_pos_eq fuel _ m0 hrem_pos] at hchk
      obtain ⟨hfb_lt, hfb_mem⟩ := firstBitK_mem hSne
      let x0 : Fin 11 := ⟨firstBitK (maskOf (Q.biUnion id)), hfb_lt⟩
      obtain ⟨B0, hB0Q, hx0B0⟩ := Finset.mem_biUnion.mp hfb_mem
      have hB0_sub : B0 ⊆ Q.biUnion id := fun u hu => Finset.mem_biUnion.mpr ⟨B0, hB0Q, hu⟩
      have hB0_le : maskOf B0 ≤ maskOf (Q.biUnion id) :=
        Finset.sum_le_sum_of_subset_of_nonneg hB0_sub fun _ _ _ => Nat.zero_le _
      have hB0_pos : 0 < maskOf B0 := by
        have hle : 2 ^ x0.val ≤ maskOf B0 :=
          Finset.single_le_sum (f := fun i : Fin 11 => 2 ^ i.val) (fun _ _ => Nat.zero_le _) hx0B0
        have hpos : 0 < 2 ^ x0.val := Nat.two_pow_pos _; omega
      have hQ'_disj : Disjoint B0 ((Q.erase B0).biUnion id) := by
        rw [Finset.disjoint_left]; intro u huB0 huR
        obtain ⟨C, hCQ', huC⟩ := Finset.mem_biUnion.mp huR
        rw [Finset.mem_erase] at hCQ'
        exact Finset.disjoint_left.mp (hdisj B0 hB0Q C hCQ'.2 hCQ'.1.symm) huB0 huC
      have hunion : B0 ∪ (Q.erase B0).biUnion id = Q.biUnion id := by
        ext u; simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_erase]
        constructor
        · rintro (hu | ⟨C, ⟨_, hCQ⟩, huC⟩)
          · exact ⟨B0, hB0Q, hu⟩
          · exact ⟨C, hCQ, huC⟩
        · rintro ⟨C, hCQ, huC⟩
          by_cases hCB : C = B0
          · exact Or.inl (hCB ▸ huC)
          · exact Or.inr ⟨C, ⟨hCB, hCQ⟩, huC⟩
      have hsub_mask : maskOf (Q.biUnion id) - maskOf B0 = maskOf ((Q.erase B0).biUnion id) := by
        have hadd := maskOf_disj_add hQ'_disj; rw [hunion] at hadd; omega
      have hrem_cond : maskOf (Q.biUnion id) - maskOf B0 = 0 ∨
          2 ≤ popK (maskOf (Q.biUnion id) - maskOf B0) := by
        rw [hsub_mask, popK_maskOf]
        by_cases he : Q.erase B0 = ∅
        · left; simp [he, maskOf]
        · right
          obtain ⟨C, hCQ'⟩ := Finset.nonempty_iff_ne_empty.mpr he
          have hCsub : C ⊆ (Q.erase B0).biUnion id := fun u hu => Finset.mem_biUnion.mpr ⟨C, hCQ', hu⟩
          exact le_trans (hsz C (Finset.mem_of_mem_erase hCQ')) (Finset.card_le_card hCsub)
      have hgo := checkSubMask_sound (maskOf (Q.biUnion id) + 1) (maskOf (Q.biUnion id)) (by omega)
        (maskOf_lt _) (maskOf_subset_land_eq (Finset.Subset.refl _)) hchk (maskOf B0) hB0_pos hB0_le
        (maskOf_subset_land_eq hB0_sub) (maskOf_mem_land hx0B0)
        (by rw [popK_maskOf]; exact hsz B0 hB0Q) (hmin B0 hB0Q) hrem_cond
      rw [hsub_mask] at hgo
      have hQpos : 0 < Q.card := Finset.card_pos.mpr hQne
      have hcard' : (Q.erase B0).card < fuel := by rw [Finset.card_erase_of_mem hB0Q]; omega
      obtain ⟨bs', hnd', hmem', hchk'⟩ := ih (Q.erase B0) (B0 :: acc) m0 hcard'
        (fun B hB => hsz B (Finset.mem_of_mem_erase hB))
        (fun B hB C hC => hdisj B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC))
        (fun B hB => hmin B (Finset.mem_of_mem_erase hB)) hgo
      have hB0_not : B0 ∉ bs' := fun h => (Finset.notMem_erase B0 Q) ((hmem' B0).mp h)
      refine ⟨bs' ++ [B0], List.nodup_append.mpr ⟨hnd', List.nodup_singleton B0, fun x hx y hy => ?_⟩, ?_, ?_⟩
      · rw [List.mem_singleton] at hy; subst hy; exact fun heq => hB0_not (heq ▸ hx)
      · intro B; simp only [List.mem_append, List.mem_singleton, hmem', Finset.mem_erase]
        constructor
        · rintro (⟨_, hBQ⟩ | rfl) <;> assumption
        · intro hBQ; by_cases hBB : B = B0
          · exact Or.inr hBB
          · exact Or.inl ⟨hBB, hBQ⟩
      · simpa [List.append_assoc] using hchk'

lemma checkRangeFast_sound (lo : ℕ) : ∀ len,
    checkRangeFast zTreeLit wTreeLit fullRayMask lo len = true →
    ∀ m0, lo ≤ m0 → m0 < lo + len → m0 < 2048 →
      2 ≤ popK m0 → minDihMask m0 = m0 → (2047 - m0 = 0 ∨ 2 ≤ popK (2047 - m0)) →
      checkRemFast zTreeLit wTreeLit fullRayMask 7 (2047 - m0) m0 [m0] = true := by
  intro len
  induction len with
  | zero => intro _ _ h1 h2; omega
  | succ len ih =>
    intro h m0 hlo hhi hlt hpop hmin hrem
    simp only [checkRangeFast] at h
    cases hok : (if decide (2 ≤ popK (lo + len)) && Nat.beq (zGet minDihTree (lo + len)) (lo + len) &&
        (Nat.beq (2047 - (lo + len)) 0 || decide (2 ≤ popK (2047 - (lo + len)))) then
        checkRemFast zTreeLit wTreeLit fullRayMask 7 (2047 - (lo + len)) (lo + len) [lo + len]
      else true)
    · rw [hok] at h; cases h
    · rw [hok] at h
      by_cases hlt' : m0 < lo + len
      · exact ih h m0 hlo hlt' hlt hpop hmin hrem
      · have heq : m0 = lo + len := by omega
        subst heq
        have hmd := zGet_minDihTree hlt
        rw [hmd] at hok
        have hminb : Nat.beq (minDihMask (lo + len)) (lo + len) = true := nbeq_true.mpr hmin
        simp only [decide_eq_true hpop, hminb, Bool.and_self] at hok
        rcases hrem with hr0 | hr2
        · have hb0 : Nat.beq (2047 - (lo + len)) 0 = true := nbeq_true.mpr hr0
          simp only [hb0, Bool.true_or, Bool.and_true, ↓reduceIte] at hok; exact hok
        · have hb2 : decide (2 ≤ popK (2047 - (lo + len))) = true := decide_eq_true hr2
          simp only [hb2, Bool.or_true, Bool.and_true, ↓reduceIte] at hok; exact hok

lemma sum_sq_lt_shift (Q : Finset (Finset (Fin 11))) (hQ : IsPart2 Q) :
    (∑ B ∈ Q, maskOf B * maskOf B) < 1073741824 := by
  have hsum_card : ∑ B ∈ Q, B.card = 11 := by
    have hdisj : (Q : Set (Finset (Fin 11))).PairwiseDisjoint id := fun B hB C hC hne =>
      hQ.2.1 B hB C hC hne
    have h := Finset.card_biUnion hdisj
    rw [part_biUnion_univ hQ, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
  have hcard : Q.card ≤ 11 := by
    have h2 : 2 * Q.card ≤ ∑ B ∈ Q, B.card := by
      calc 2 * Q.card = ∑ _B ∈ Q, 2 := by simp [mul_comm]
        _ ≤ ∑ B ∈ Q, B.card := Finset.sum_le_sum fun B hB => hQ.1 B hB
    omega
  calc (∑ B ∈ Q, maskOf B * maskOf B)
      ≤ ∑ _B ∈ Q, 2047 * 2047 := by
        apply Finset.sum_le_sum; intro B _
        have hlt := maskOf_lt B
        exact Nat.mul_le_mul (by omega) (by omega)
    _ = Q.card * (2047 * 2047) := by simp
    _ ≤ 11 * (2047 * 2047) := Nat.mul_le_mul_right _ hcard
    _ < 1073741824 := by decide

lemma ortho_from_all
    (hall_m0 : ∀ m0 < 2048, 2 ≤ popK m0 → minDihMask m0 = m0 →
      (2047 - m0 = 0 ∨ 2 ≤ popK (2047 - m0)) →
      checkRemFast zTreeLit wTreeLit fullRayMask 7 (2047 - m0) m0 [m0] = true)
    (P : Finset (Finset (Fin 11))) (hP : IsPart2 P) :
    (∑ a : Fin 11 → K5, if NZ0 a then yFun a * PartInd P a else (0 : ℤ)) = 0 := by
  have hPne : P.Nonempty := by obtain ⟨B, hBP, _⟩ := hP.2.2 0; exact ⟨B, hBP⟩
  have hprod_ne : (P ×ˢ (Finset.univ : Finset (Fin 22))).Nonempty :=
    Finset.Nonempty.product hPne Finset.univ_nonempty
  let keyFn (p : Finset (Fin 11) × Fin 22) : ℕ :=
    maskOf (p.1.image (dihPerm p.2)) * 1073741824 +
    ∑ C ∈ P, maskOf (C.image (dihPerm p.2)) * maskOf (C.image (dihPerm p.2))
  obtain ⟨⟨B0, d0⟩, hmem0, hmin0⟩ := Finset.exists_min_image
    (P ×ˢ (Finset.univ : Finset (Fin 22))) keyFn hprod_ne
  rw [Finset.mem_product] at hmem0
  have hB0P : B0 ∈ P := hmem0.1
  rw [← sum_yFun_dihPart d0 P hP]
  let P' := dihPart d0 P
  have hP' : IsPart2 P' := isPart2_dihPart d0 hP
  let B0' := B0.image (dihPerm d0)
  have hB0'P' : B0' ∈ P' := Finset.mem_image.mpr ⟨B0, hB0P, rfl⟩
  let m0 := maskOf B0'
  have hsq_dih : ∀ (d : Fin 22),
      (∑ C ∈ P, maskOf (C.image (dihPerm d)) * maskOf (C.image (dihPerm d))) =
      ∑ C' ∈ dihPart d P, maskOf C' * maskOf C' := by
    intro d; unfold dihPart; rw [Finset.sum_image]
    intro X _ Y _ hXY; dsimp only at hXY; ext i
    constructor <;> intro hi
    · have h1 : dihPerm d i ∈ X.image (dihPerm d) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [hXY] at h1; obtain ⟨j, hjY, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d).injective hji ▸ hjY
    · have h1 : dihPerm d i ∈ Y.image (dihPerm d) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [← hXY] at h1; obtain ⟨j, hjX, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d).injective hji ▸ hjX
  have hkey_le : ∀ B' ∈ P', ∀ d : Fin 22,
      m0 * 1073741824 + (∑ C' ∈ P', maskOf C' * maskOf C') ≤
      maskOf (B'.image (dihPerm d)) * 1073741824 +
      ∑ C' ∈ P', maskOf (C'.image (dihPerm d)) * maskOf (C'.image (dihPerm d)) := by
    intro B' hB' d
    obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨d3, hd3⟩ := dihPerm_comp d d0
    have himg : ∀ X : Finset (Fin 11), (X.image (dihPerm d0)).image (dihPerm d) = X.image (dihPerm d3) := by
      intro X; rw [Finset.image_image]; exact Finset.image_congr fun i _ => hd3 i
    have hk := hmin0 (B, d3) (Finset.mem_product.mpr ⟨hBP, Finset.mem_univ _⟩)
    dsimp only [keyFn] at hk
    rw [hsq_dih d0] at hk
    have hsum_d3 : (∑ C' ∈ P', maskOf (C'.image (dihPerm d)) * maskOf (C'.image (dihPerm d))) =
        ∑ C ∈ P, maskOf (C.image (dihPerm d3)) * maskOf (C.image (dihPerm d3)) := by
      unfold P' dihPart; rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun C _ => by rw [himg C]
      · intro X _ Y _ hXY; dsimp only at hXY; ext i
        constructor <;> intro hi
        · have h1 : dihPerm d0 i ∈ X.image (dihPerm d0) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
          rw [hXY] at h1; obtain ⟨j, hjY, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d0).injective hji ▸ hjY
        · have h1 : dihPerm d0 i ∈ Y.image (dihPerm d0) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
          rw [← hXY] at h1; obtain ⟨j, hjX, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d0).injective hji ▸ hjX
    rw [himg B, hsum_d3]
    exact hk
  have hall_le : ∀ B' ∈ P', ∀ d : Fin 22, m0 ≤ dihMask d.val (maskOf B') := by
    intro B' hB' d
    rw [dihMask_eq]
    have hk := hkey_le B' hB' d
    have hlt1 : (∑ C' ∈ P', maskOf C' * maskOf C') < 1073741824 := sum_sq_lt_shift P' hP'
    have hlt2 : (∑ C' ∈ P', maskOf (C'.image (dihPerm d)) * maskOf (C'.image (dihPerm d))) < 1073741824 := by
      have hsq_eq : (∑ C' ∈ P', maskOf (C'.image (dihPerm d)) * maskOf (C'.image (dihPerm d))) =
          ∑ C'' ∈ dihPart d P', maskOf C'' * maskOf C'' := by
        unfold dihPart; rw [Finset.sum_image]
        intro X _ Y _ hXY; dsimp only at hXY; ext i
        constructor <;> intro hi
        · have h1 : dihPerm d i ∈ X.image (dihPerm d) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
          rw [hXY] at h1; obtain ⟨j, hjY, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d).injective hji ▸ hjY
        · have h1 : dihPerm d i ∈ Y.image (dihPerm d) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
          rw [← hXY] at h1; obtain ⟨j, hjX, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d).injective hji ▸ hjX
      rw [hsq_eq]; exact sum_sq_lt_shift _ (isPart2_dihPart d hP')
    omega
  have hcanon : ∀ d : Fin 22, (∃ B' ∈ P', maskOf (B'.image (dihPerm d)) = m0) →
      (∑ C' ∈ P', maskOf C' * maskOf C') ≤
      ∑ C' ∈ P', maskOf (C'.image (dihPerm d)) * maskOf (C'.image (dihPerm d)) := by
    intro d ⟨B', hB', hBm⟩
    have hk := hkey_le B' hB' d
    rw [hBm] at hk; omega
  have hm0_le : ∀ B' ∈ P', m0 ≤ maskOf B' := by
    intro B' hB'
    have h0 := hall_le B' hB' 0; rw [dihMask_eq] at h0
    have hid : B'.image (dihPerm 0) = B' := by
      ext i; simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hji⟩
        have : dihPerm 0 j = j := by fin_cases j <;> rfl
        rw [this] at hji; exact hji ▸ hj
      · intro hi; exact ⟨i, hi, by fin_cases i <;> rfl⟩
    rwa [hid] at h0
  have hm0_min : minDihMask m0 = m0 :=
    le_antisymm (minDihAux_le m0 22 m0).1 (le_minDihMask_of m0 m0 le_rfl (hall_le B0' hB0'P'))
  have hm0_lt : m0 < 2048 := maskOf_lt B0'
  have hQ_disj : Disjoint B0' ((P'.erase B0').biUnion id) := by
    rw [Finset.disjoint_left]; intro u hu0 huR
    obtain ⟨C, hCP', huC⟩ := Finset.mem_biUnion.mp huR
    rw [Finset.mem_erase] at hCP'
    exact Finset.disjoint_left.mp (hP'.2.1 B0' hB0'P' C hCP'.2 hCP'.1.symm) hu0 huC
  have hunion : B0' ∪ (P'.erase B0').biUnion id = Finset.univ := by
    rw [← part_biUnion_univ hP']; ext u
    simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_erase]
    constructor
    · rintro (hu | ⟨C, ⟨_, hC⟩, huC⟩)
      · exact ⟨B0', hB0'P', hu⟩
      · exact ⟨C, hC, huC⟩
    · rintro ⟨C, hC, huC⟩
      by_cases hCB : C = B0'
      · exact Or.inl (hCB ▸ huC)
      · exact Or.inr ⟨C, ⟨hCB, hC⟩, huC⟩
  have hsub_mask : 2047 - m0 = maskOf ((P'.erase B0').biUnion id) := by
    have hadd := maskOf_disj_add hQ_disj; rw [hunion, maskOf_univ] at hadd; omega
  have hrem_cond : 2047 - m0 = 0 ∨ 2 ≤ popK (2047 - m0) := by
    rw [hsub_mask, popK_maskOf]
    by_cases he : P'.erase B0' = ∅
    · left; simp [he, maskOf]
    · right
      obtain ⟨C, hCP'⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hCsub : C ⊆ (P'.erase B0').biUnion id := fun u hu => Finset.mem_biUnion.mpr ⟨C, hCP', hu⟩
      exact le_trans (hP'.1 C (Finset.mem_of_mem_erase hCP')) (Finset.card_le_card hCsub)
  have htop := hall_m0 m0 hm0_lt (by rw [popK_maskOf]; exact hP'.1 B0' hB0'P') hm0_min hrem_cond
  rw [hsub_mask] at htop
  have hcard_lt : (P'.erase B0').card < 7 := by
    have hsum_card : ∑ B ∈ P', B.card = 11 := by
      have hdisj : (P' : Set (Finset (Fin 11))).PairwiseDisjoint id := fun B hB C hC hne =>
        hP'.2.1 B hB C hC hne
      have h := Finset.card_biUnion hdisj
      rw [part_biUnion_univ hP', Finset.card_univ, Fintype.card_fin] at h; exact h.symm
    have h2card : 2 * P'.card ≤ ∑ B ∈ P', B.card := by
      calc 2 * P'.card = ∑ _B ∈ P', 2 := by simp [mul_comm]
        _ ≤ ∑ B ∈ P', B.card := Finset.sum_le_sum fun B hB => hP'.1 B hB
    rw [Finset.card_erase_of_mem hB0'P']; omega
  obtain ⟨bs', hnd', hmem', hchk'⟩ := checkRemFast_sound 7 (P'.erase B0') [B0'] m0 hcard_lt
    (fun B hB => hP'.1 B (Finset.mem_of_mem_erase hB))
    (fun B hB C hC => hP'.2.1 B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC))
    (fun B hB => le_minDihMask_of (maskOf B) m0 (hm0_le B (Finset.mem_of_mem_erase hB))
      (hall_le B (Finset.mem_of_mem_erase hB)))
    htop
  have hB0'_not : B0' ∉ bs' := fun h => (Finset.notMem_erase B0' P') ((hmem' B0').mp h)
  apply checkOnePartRot_sound P' hP' m0 (bs' ++ [B0'])
  · exact List.nodup_append.mpr ⟨hnd', List.nodup_singleton B0', fun x hx y hy => by
      rw [List.mem_singleton] at hy; subst hy; exact fun heq => hB0'_not (heq ▸ hx)⟩
  · intro B; simp only [List.mem_append, List.mem_singleton, hmem', Finset.mem_erase]
    constructor
    · rintro (⟨_, hB⟩ | rfl) <;> assumption
    · intro hB; by_cases hBB : B = B0'
      · exact Or.inr hBB
      · exact Or.inl ⟨hBB, hB⟩
  · exact hcanon
  · exact hchk'

end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
