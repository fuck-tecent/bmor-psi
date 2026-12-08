import Conjectures.TwinPrimes.ChenAllRangeGrh.EngineD

namespace MidZoneSwCheck
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedMainTermProto SwitchedFold19Proto SwitchedSourceAndSieveProto SwitchedPrincipalAssemblyProto
open SwitchedMasterGlueProto SwitchedPrincipalBridgeProto SwitchedCertCoreProto SwitchedLinearCheckProto
open Low25NatLibProto MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds
open MidZoneAnalytic MidZoneOrdCell MidZoneSwCell MidZoneNatLib MidZoneStreamCheck MidZoneOrdCheck
open scoped Classical
private theorem twinPrefixBoxC_eq (rLo64 rHi64 pkA pkB qkA qkB u uHi64 lo64 hi64 : ℕ) (hge : rLo64 ≤ uHi64) :
    twinPrefixBoxC rLo64 rHi64 pkA pkB qkA qkB u uHi64 lo64 hi64 =
      6 * lo64 * twinPrefixBoxPreNat12 rLo64 rHi64 pkA pkB qkA qkB u uHi64 hi64 / 64 := by
  unfold twinPrefixBoxC twinPrefixBoxPreNat12
  have hcond : (Nat.ble (Nat.add 192 rLo64) uHi64 || Nat.ble (Nat.add uHi64 1) u || Nat.ble (Nat.add hi64 1) uHi64) =
      decide (uHi64 < rLo64 ∨ uHi64 < u ∨ hi64 < uHi64 ∨ rLo64 + 191 < uHi64) := by
    apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq]
    change ((192 + rLo64 ≤ uHi64 ∨ uHi64 + 1 ≤ u) ∨ hi64 + 1 ≤ uHi64) ↔ _; omega
  rw [hcond]
  by_cases hskip : uHi64 < rLo64 ∨ uHi64 < u ∨ hi64 < uHi64 ∨ rLo64 + 191 < uHi64
  · rw [decide_eq_true hskip, ite_eq_left hskip]; simp
  · rw [decide_eq_false hskip, ite_eq_right hskip]; dsimp only
    rw [sn_eq, expLB64C_eq]
    generalize expLB64 (uHi64 - rLo64) = e1v
    cases e1v with
    | zero =>
      have hc0 : ∀ A B : ℕ, cubicLB12 A B 0 = 0 := fun A B => by unfold cubicLB12 divCeil S12; simp
      rw [hc0, hc0, Nat.zero_min, Nat.zero_min]; simp
    | succ e1m =>
      dsimp only; rw [sn_eq]
      have he2_eq : expUB64C (Nat.sub u rHi64) = expUB64 (u - rHi64) := expUB64C_eq (u - rHi64)
      rw [he2_eq]; generalize expUB64 (u - rHi64) = e2
      rw [sn_eq, sn_eq, sn_eq]
      rw [minCubicFast_eq, minCubicFast_eq]
      have h64 : ∀ x : ℕ, Nat.mul 64 x = x * 64 := fun x => Nat.mul_comm 64 x
      rw [h64]; rfl
private theorem normQkHi2BoxNat12_ne_zero (rLo64 : ℕ) : normQkHi2BoxNat12 rLo64 ≠ 0 := by
  unfold normQkHi2BoxNat12 divCeil S12; omega
private theorem sn_apply_eq {a b : ℕ} (h : a = b) (k : ℕ → ℕ) : sn a k = k b := by rw [h, sn_eq]
private theorem sixLogxBoxC_eq (rLo64 rHi64 pkA pkB qkA qkB cHi64 lo64 hi64 uHi64 : ℕ)
    (hqkB : qkB = 0 → rLo64 + 191 < uHi64) :
    sixLogxBoxC rLo64 rHi64 pkA pkB qkA qkB cHi64 lo64 hi64 uHi64 =
      sixLogxBoxPreNat8 rLo64 rHi64 pkA pkB qkA qkB cHi64 lo64 hi64 uHi64 := by
  unfold sixLogxBoxC sixLogxBoxPreNat8
  by_cases hskip : uHi64 < rLo64
  · rw [nat_ble_true (show Nat.add uHi64 1 ≤ rLo64 by change uHi64 + 1 ≤ rLo64; omega), ite_eq_left hskip]
  · rw [nat_ble_false (show ¬ Nat.add uHi64 1 ≤ rLo64 by change ¬ uHi64 + 1 ≤ rLo64; omega), ite_eq_right hskip]
    dsimp only
    rw [sn_apply_eq (b := max rLo64 (lo64 - cHi64)) (by
      have hsub : Nat.sub lo64 cHi64 = lo64 - cHi64 := rfl
      rw [hsub]
      by_cases h : rLo64 ≤ lo64 - cHi64
      · rw [nat_ble_true h, Nat.max_eq_right h]
      · rw [nat_ble_false h, Nat.max_eq_left (by omega)])]
    generalize max rLo64 (lo64 - cHi64) = u
    rw [sn_eq, sn_eq, sn_eq]
    rw [sn_apply_eq (b := expUB64 (u / 2)) (by
      by_cases h : 3584 ≤ u
      · rw [nat_ble_true h, expUB64_ge_1792 (by omega)]
      · rw [nat_ble_false h, Nat.shiftRight_eq_div_pow u 1]; exact expUB64C_eq (u / 2))]
    rw [sn_apply_eq (b := expUB64 (2 * (u - 512))) (by
      by_cases h : 1408 ≤ u
      · rw [nat_ble_true h, expUB64_ge_1792 (by omega)]
      · rw [nat_ble_false h]; exact expUB64C_eq (2 * (u - 512)))]
    rw [sn_apply_eq (b := pRemMid12 u) (by
      unfold pRemMid12
      generalize expUB64 (u / 2) = e1; generalize expUB64 (2 * (u - 512)) = e2
      rw [divC_add_eq _ 24000 (by decide)]
      unfold divCeil S12
      have hd2 : 9 * (u * u) = 9 * u * u := by ring
      have hd3 : 27 * (u * u * u) = 27 * u * u * u := by ring
      have hd4 : 27 * ((u * u) * (u * u)) = 27 * u * u * u * u := by ring
      by_cases h52 : 52000 ≤ u
      · rw [nat_ble_true h52]
        have hu2 : 52000 * 52000 ≤ u * u := Nat.mul_le_mul h52 h52
        have hu4 : (52000 * 52000) * (52000 * 52000) ≤ (u * u) * (u * u) := Nat.mul_le_mul hu2 hu2
        have hconst : 192937984 * 1000000000000 ≤ 27 * ((52000 * 52000) * (52000 * 52000)) := by decide
        have h27 : 192937984 * 1000000000000 ≤ 27 * u * u * u * u :=
          hconst.trans (by rw [← hd4]; exact Nat.mul_le_mul_left 27 hu4)
        have hq4 : (23 * 8388608 * 1000000000000 + 27 * u * u * u * u - 1) / (27 * u * u * u * u) = 1 := by
          change (192937984 * 1000000000000 + 27 * u * u * u * u - 1) / (27 * u * u * u * u) = 1
          generalize 27 * u * u * u * u = D at h27 ⊢
          have hpos : 0 < D := lt_of_lt_of_le (by decide) h27
          have hge : 1 ≤ (192937984 * 1000000000000 + D - 1) / D := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          have hlt : (192937984 * 1000000000000 + D - 1) / D < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
          exact (Nat.le_antisymm hge (Nat.lt_succ_iff.mp hlt)).symm
        change (5120000000000000 + 9 * (u * u) - 1) / (9 * (u * u)) +
          (1245184000000000000 + 27 * (u * u * u) - 1) / (27 * (u * u * u)) + 1 + _ + 4 * e2 = _
        rw [hd2, hd3, hq4]; rfl
      · rw [nat_ble_false h52, sn_eq]
        change (5120000000000000 + 9 * (u * u) - 1) / (9 * (u * u)) +
          (1245184000000000000 + 27 * (u * u * u) - 1) / (27 * (u * u * u)) +
          (192937984000000000000 + 27 * ((u * u) * (u * u)) - 1) / (27 * ((u * u) * (u * u))) + _ + 4 * e2 = _
        rw [hd2, hd3, hd4]; rfl)]
    have hqR : Nat.add (Nat.div (Nat.add 3071999 (Nat.mul (Nat.mul 107 (Nat.mul u u)) (expUB64 (u / 2)))) 3072000)
        (Nat.mul 4 (expUB64 (2 * (u - 512)))) = qRemMid12 u := by
      unfold qRemMid12
      generalize expUB64 (u / 2) = e1; generalize expUB64 (2 * (u - 512)) = e2
      rw [divC_add_eq _ 3072000 (by decide)]
      have h1 : 107 * (u * u) = 107 * u * u := by ring
      change divCeil (107 * (u * u) * e1) 3072000 + 4 * e2 = _
      rw [h1]
    rw [hqR]
    generalize pRemMid12 u = pR; generalize qRemMid12 u = qR
    rw [divC_add_eq _ 10000 (by decide)]
    have hmain : Nat.add 1000000000000 (Nat.div (Nat.sub (Nat.add (Nat.mul 1000000000000 cHi64) u) 1) u) = S12 + divCeil (cHi64 * S12) u := by
      unfold divCeil S12; rw [show Nat.mul 1000000000000 cHi64 = cHi64 * 1000000000000 from Nat.mul_comm _ _]; rfl
    rw [hmain]
    have hcomb : ∀ r1 r2 s1 s2 : ℕ, r1 = r2 → s1 = s2 →
        divCeil (Nat.sub (Nat.add (Nat.add (S12 + divCeil (cHi64 * S12) u) r1) (Nat.mul 6 qR)) s1) 10000 =
        divCeil (S12 + divCeil (cHi64 * S12) u + r2 + 6 * qR - s2) 10000 := by
      intro r1 r2 s1 s2 hr hs; subst hr; subst hs; rfl
    apply hcomb
    · by_cases hlt : u < hi64
      · rw [nat_ble_true (show Nat.add u 1 ≤ hi64 by change u + 1 ≤ hi64; omega), ite_eq_left hlt]; exact divC_add_eq _ 64 (by decide)
      · rw [nat_ble_false (show ¬ Nat.add u 1 ≤ hi64 by change ¬ u + 1 ≤ hi64; omega), ite_eq_right hlt]
    · cases qkB with
      | zero =>
        have hfar : rLo64 + 191 < uHi64 := hqkB rfl
        unfold twinPrefixBoxPreNat12
        rw [ite_eq_left (Or.inr (Or.inr (Or.inr hfar))), Nat.mul_zero, Nat.zero_div]; rfl
      | succ qkBm =>
        rw [twinPrefixBoxC_eq rLo64 rHi64 pkA pkB qkA (qkBm + 1) u uHi64 lo64 hi64 (by omega)]; rfl
def mkPSeg (hiSubLim pA pB : ℕ) : PSegPre :=
  if 2 * pA + 192 ≤ hiSubLim then ⟨pA, pB, logRatUB12 pA pB, 0, 0, 0, 0⟩
  else ⟨pA, pB, logRatUB12 pA pB, normPkLoBoxNat12 pA pB, normPkHi2BoxNat12 pA, normQkLo1BoxNat12 pA, normQkHi2BoxNat12 pA⟩
def buildPPreFastList (hiSubLim : ℕ) : List ℕ → List PSegPre
  | pA :: pB :: rest => mkPSeg hiSubLim pA pB :: buildPPreFastList hiSubLim (pB :: rest)
  | _ => []
private theorem buildPPreFastGo_eq (hiSubLim : ℕ) :
    ∀ (rest : List ℕ) (pA : ℕ) (k : List PSegPre → Option ℕ),
      buildPPreFastGo hiSubLim pA rest k = k (buildPPreFastList hiSubLim (pA :: rest))
  | [], _, _ => rfl
  | pB :: rest, pA, k => by
    simp only [buildPPreFastGo, buildPPreFastList, mkPSeg, snO_eq]
    by_cases hsub : 2 * pA + 192 ≤ hiSubLim
    · rw [nat_ble_true (show Nat.add 192 (Nat.mul 2 pA) ≤ hiSubLim by change 192 + 2 * pA ≤ hiSubLim; omega), if_pos hsub]
      exact buildPPreFastGo_eq hiSubLim rest pB _
    · rw [nat_ble_false (show ¬ Nat.add 192 (Nat.mul 2 pA) ≤ hiSubLim by change ¬ 192 + 2 * pA ≤ hiSubLim; omega), if_neg hsub]
      simp only [snO_eq]; exact buildPPreFastGo_eq hiSubLim rest pB _
private theorem buildPPreFast_eq (hiSubLim : ℕ) (k : List PSegPre → Option ℕ) :
    ∀ g : List ℕ, buildPPreFast hiSubLim g k = k (buildPPreFastList hiSubLim g)
  | [] => rfl
  | pA :: rest => by simp only [buildPPreFast, snO_eq]; exact buildPPreFastGo_eq hiSubLim rest pA k
private theorem sixLogx_tail_eq (pA pB pkA pkB qkA qkB cHi64 lo64 hi64 uHi64 : ℕ) (hfar : pA + 191 < uHi64) :
    sixLogxBoxPreNat8 pA pB 0 0 0 0 cHi64 lo64 hi64 uHi64 = sixLogxBoxPreNat8 pA pB pkA pkB qkA qkB cHi64 lo64 hi64 uHi64 := by
  unfold sixLogxBoxPreNat8 twinPrefixBoxPreNat12
  by_cases hsk : uHi64 < pA
  · rw [ite_eq_left hsk, ite_eq_left hsk]
  · rw [ite_eq_right hsk, ite_eq_right hsk]
    have hcond : uHi64 < pA ∨ uHi64 < max pA (lo64 - cHi64) ∨ hi64 < uHi64 ∨ pA + 191 < uHi64 := Or.inr (Or.inr (Or.inr hfar))
    dsimp only; rw [ite_eq_left hcond, ite_eq_left hcond]
private theorem s1Box_fast_eq {lo64 hi64 qA64 qB64 hiSubLim pA pB : ℕ} (hqA : hiSubLim + qA64 ≤ hi64) :
    let s := mkPSeg hiSubLim pA pB
    (match Nat.ble hi64 (Nat.add qA64 (Nat.mul 2 s.pA)) with
     | true => 0
     | false => sixLogxBoxC s.pA s.pB s.pkA s.pkB s.qkA s.qkB (Nat.add qB64 s.pB) lo64 hi64 (Nat.sub hi64 (Nat.add qA64 s.pA))) =
    s1BoxW8 lo64 hi64 qA64 qB64 pA pB := by
  dsimp only; unfold s1BoxW8
  by_cases h0 : hi64 ≤ qA64 + 2 * pA
  · rw [ite_eq_left h0]; unfold mkPSeg
    by_cases hsub : 2 * pA + 192 ≤ hiSubLim
    · rw [ite_eq_left hsub]; dsimp only; rw [nat_ble_true (show hi64 ≤ Nat.add qA64 (Nat.mul 2 pA) from h0)]
    · rw [ite_eq_right hsub]; dsimp only; rw [nat_ble_true (show hi64 ≤ Nat.add qA64 (Nat.mul 2 pA) from h0)]
  · rw [ite_eq_right h0]; unfold mkPSeg
    by_cases hsub : 2 * pA + 192 ≤ hiSubLim
    · rw [ite_eq_left hsub]; dsimp only; rw [nat_ble_false (show ¬ hi64 ≤ Nat.add qA64 (Nat.mul 2 pA) from h0)]
      dsimp only
      rw [sixLogxBoxC_eq _ _ _ _ _ _ _ _ _ _ (fun _ => by change pA + 191 < hi64 - (qA64 + pA); omega), ← sixLogxBoxPreNat8_eq]
      exact sixLogx_tail_eq _ _ _ _ _ _ _ _ _ _ (by change pA + 191 < hi64 - (qA64 + pA); omega)
    · rw [ite_eq_right hsub]; dsimp only; rw [nat_ble_false (show ¬ hi64 ≤ Nat.add qA64 (Nat.mul 2 pA) from h0)]
      dsimp only
      rw [sixLogxBoxC_eq _ _ _ _ _ _ _ _ _ _ (fun h => absurd h (normQkHi2BoxNat12_ne_zero pA)), sixLogxBoxPreNat8_eq]; rfl
private theorem mkPSeg_fields (hiSubLim pA pB : ℕ) :
    (mkPSeg hiSubLim pA pB).pA = pA ∧ (mkPSeg hiSubLim pA pB).pB = pB ∧ (mkPSeg hiSubLim pA pB).log12 = logRatUB12 pA pB := by
  unfold mkPSeg; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
private theorem abelTail_eq (lo64 hi64 qA64 qB64 err12 hiSubLim : ℕ) (hqA : hiSubLim + qA64 ≤ hi64) :
    ∀ (g : List ℕ) (sumA tvA prevW : ℕ),
      let r := evalS1P2AbelLoop lo64 hi64 qA64 qB64 g
      abelTail lo64 hi64 qA64 qB64 err12 (buildPPreFastList hiSubLim g) sumA tvA prevW =
        match g with
        | [] => sumA + divCeil (err12 * (tvA + prevW)) S8
        | [_] => sumA + divCeil (err12 * (tvA + prevW)) S8
        | _ :: _ :: _ =>
          let d := if r.2.2 ≤ prevW then prevW - r.2.2 else r.2.2 - prevW
          sumA + r.1 + divCeil (err12 * (tvA + d + r.2.1)) S8 := by
  intro g; induction g with
  | nil => intro _ _ _; dsimp only [buildPPreFastList, abelTail]; exact congrArg (_ + ·) (divC_add_eq _ 100000000 (by decide))
  | cons pA tl ih =>
    cases tl with
    | nil => intro _ _ _; dsimp only [buildPPreFastList, abelTail]; exact congrArg (_ + ·) (divC_add_eq _ 100000000 (by decide))
    | cons pB rest =>
      intro sumA tvA prevW
      have hw := s1Box_fast_eq (lo64 := lo64) (hi64 := hi64) (qA64 := qA64) (qB64 := qB64) (pA := pA) (pB := pB) hqA
      have hf := mkPSeg_fields hiSubLim pA pB
      set w := s1BoxW8 lo64 hi64 qA64 qB64 pA pB
      have hstep : abelTail lo64 hi64 qA64 qB64 err12 (buildPPreFastList hiSubLim (pA :: pB :: rest)) sumA tvA prevW =
          abelTail lo64 hi64 qA64 qB64 err12 (buildPPreFastList hiSubLim (pB :: rest))
            (sumA + divCeil (logRatUB12 pA pB * w) S8) (tvA + (if w ≤ prevW then prevW - w else w - prevW)) w := by
        dsimp only [buildPPreFastList]
        rcases hseg : mkPSeg hiSubLim pA pB with ⟨spA, spB, slog, spkA, spkB, sqkA, sqkB⟩
        rw [hseg] at hw hf; dsimp only at hw hf
        rcases hf with ⟨hpA, hpB, hslog⟩
        subst hpA; subst hpB
        dsimp only [abelTail]
        by_cases h0 : hi64 ≤ qA64 + 2 * spA
        · have hw0 : w = 0 := by rw [← hw, nat_ble_true (show hi64 ≤ Nat.add qA64 (Nat.mul 2 spA) from h0)]
          rw [nat_ble_true (show hi64 ≤ Nat.add qA64 (Nat.mul 2 spA) from h0), hw0, sn_eq]
          have hdc0 : divCeil (logRatUB12 spA spB * 0) S8 = 0 := by unfold divCeil S8; simp
          rw [hdc0, Nat.add_zero, if_pos (Nat.zero_le _), Nat.sub_zero]; rfl
        · rw [nat_ble_false (show ¬ hi64 ≤ Nat.add qA64 (Nat.mul 2 spA) from h0)] at hw ⊢
          dsimp only at hw ⊢; rw [hw]
          cases hwv : w with
          | zero =>
            rw [sn_eq]; have hdc0 : divCeil (logRatUB12 spA spB * 0) S8 = 0 := by unfold divCeil S8; simp
            rw [hdc0, Nat.add_zero, if_pos (Nat.zero_le _), Nat.sub_zero]; rfl
          | succ wm =>
            dsimp only; simp only [sn_eq]
            by_cases hle : wm + 1 ≤ prevW
            · rw [nat_ble_true (show Nat.add wm 1 ≤ prevW from hle), if_pos hle, hslog, divC_add_eq _ 100000000 (by decide)]; rfl
            · rw [nat_ble_false (show ¬ Nat.add wm 1 ≤ prevW from hle), if_neg hle, hslog, divC_add_eq _ 100000000 (by decide)]; rfl
      rw [hstep, ih]
      cases rest with
      | nil => dsimp only [evalS1P2AbelLoop]
      | cons pC tl2 =>
        dsimp only [evalS1P2AbelLoop]; set r2 := evalS1P2AbelLoop lo64 hi64 qA64 qB64 (pB :: pC :: tl2)
        have hd_sym : (if r2.2.2 ≤ w then w - r2.2.2 else r2.2.2 - w) = (if w ≤ r2.2.2 then r2.2.2 - w else w - r2.2.2) := by
          by_cases h1 : r2.2.2 ≤ w <;> by_cases h2 : w ≤ r2.2.2 <;> simp [h1, h2] <;> omega
        rw [hd_sym, Nat.add_assoc sumA, Nat.add_assoc (tvA + _)]
private theorem abelFastStart_eq (lo64 hi64 qA64 qB64 hiSubLim : ℕ) (hqA : hiSubLim + qA64 ≤ hi64) :
    ∀ g : List ℕ,
      let err12 := match g with | p0 :: p1 :: rest => rhDensityErr12 (4 * p0) (4 * (p1 :: rest).getLast!) | _ => 0
      some (abelFastStart lo64 hi64 qA64 qB64 err12 (buildPPreFastList hiSubLim g)) = evalS1P2Loop lo64 hi64 qA64 qB64 g := by
  intro g; cases g with
  | nil => rfl
  | cons pA tl =>
    cases tl with
    | nil => rfl
    | cons pB rest =>
      dsimp only [evalS1P2Loop, buildPPreFastList]
      set err12 := rhDensityErr12 (4 * pA) (4 * (pB :: rest).getLast!)
      have hw := s1Box_fast_eq (lo64 := lo64) (hi64 := hi64) (qA64 := qA64) (qB64 := qB64) (pA := pA) (pB := pB) hqA
      have hf := mkPSeg_fields hiSubLim pA pB
      set w := s1BoxW8 lo64 hi64 qA64 qB64 pA pB
      have hstart : abelFastStart lo64 hi64 qA64 qB64 err12 (mkPSeg hiSubLim pA pB :: buildPPreFastList hiSubLim (pB :: rest)) =
          abelTail lo64 hi64 qA64 qB64 err12 (buildPPreFastList hiSubLim (pB :: rest)) (divCeil (logRatUB12 pA pB * w) S8) 0 w := by
        rcases hseg : mkPSeg hiSubLim pA pB with ⟨spA, spB, slog, spkA, spkB, sqkA, sqkB⟩
        rw [hseg] at hw hf; dsimp only at hw hf
        rcases hf with ⟨hpA, hpB, hslog⟩
        subst hpA; subst hpB
        dsimp only [abelFastStart]
        by_cases h0 : hi64 ≤ qA64 + 2 * spA
        · have hw0 : w = 0 := by rw [← hw, nat_ble_true (show hi64 ≤ Nat.add qA64 (Nat.mul 2 spA) from h0)]
          rw [nat_ble_true (show hi64 ≤ Nat.add qA64 (Nat.mul 2 spA) from h0), hw0]
          have hdc0 : divCeil (logRatUB12 spA spB * 0) S8 = 0 := by unfold divCeil S8; simp
          rw [hdc0]
        · rw [nat_ble_false (show ¬ hi64 ≤ Nat.add qA64 (Nat.mul 2 spA) from h0)] at hw ⊢
          dsimp only at hw ⊢; rw [hw]
          cases hwv : w with
          | zero => have hdc0 : divCeil (logRatUB12 spA spB * 0) S8 = 0 := (by unfold divCeil S8; simp); rw [hdc0]
          | succ wm => dsimp only; rw [sn_eq, hslog, divC_add_eq _ 100000000 (by decide)]; rfl
      rw [hstart, abelTail_eq lo64 hi64 qA64 qB64 err12 hiSubLim hqA]
      cases rest with
      | nil => dsimp only [evalS1P2AbelLoop]; rw [Nat.zero_add]
      | cons pC tl2 =>
        dsimp only [evalS1P2AbelLoop]; set r2 := evalS1P2AbelLoop lo64 hi64 qA64 qB64 (pB :: pC :: tl2)
        have hd_sym : (if r2.2.2 ≤ w then w - r2.2.2 else r2.2.2 - w) = (if w ≤ r2.2.2 then r2.2.2 - w else w - r2.2.2) := by
          by_cases h1 : r2.2.2 ≤ w <;> by_cases h2 : w ≤ r2.2.2 <;> simp [h1, h2] <;> omega
        rw [hd_sym, Nat.zero_add]
private theorem qLoopFastGo_eq (kzsw16 lo64 hi64 hiSubLim : ℕ) (pGrid : List ℕ) :
    let err12 := match pGrid with | p0 :: p1 :: rest => rhDensityErr12 (4 * p0) (4 * (p1 :: rest).getLast!) | _ => 0
    ∀ (rest : List ℕ) (qA : ℕ), hiSubLim + qA ≤ hi64 → (∀ q ∈ rest, hiSubLim + q ≤ hi64) →
      qLoopFastGo kzsw16 lo64 hi64 err12 (buildPPreFastList hiSubLim pGrid) qA rest = evalS1QLoop kzsw16 lo64 hi64 pGrid (qA :: rest) := by
  intro err12 rest; induction rest with
  | nil => intro _ _ _; rfl
  | cons qB tl ih =>
    intro qA hqA hall
    have hrec := ih qB (hall qB List.mem_cons_self) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    have hp := abelFastStart_eq lo64 hi64 qA qB hiSubLim hqA pGrid
    dsimp only [qLoopFastGo, evalS1QLoop]; rw [snO_eq, hrec, ← hp]
    cases evalS1QLoop kzsw16 lo64 hi64 pGrid (qB :: tl) <;> cases recipPrimeUB12 (4 * qA) (4 * qB) <;> rfl
private theorem qLoopFast_eq (kzsw16 lo64 hi64 err12 hiSubLim : ℕ) (pGrid : List ℕ)
    (herr : err12 = match pGrid with | p0 :: p1 :: rest => rhDensityErr12 (4 * p0) (4 * (p1 :: rest).getLast!) | _ => 0) :
    ∀ qGrid : List ℕ, (∀ q ∈ qGrid, hiSubLim + q ≤ hi64) →
      qLoopFast kzsw16 lo64 hi64 err12 (buildPPreFastList hiSubLim pGrid) qGrid = evalS1QLoop kzsw16 lo64 hi64 pGrid qGrid := by
  subst herr
  intro qGrid hall; cases qGrid with
  | nil => rfl
  | cons qA rest =>
    dsimp only [qLoopFast]; rw [snO_eq]
    exact qLoopFastGo_eq kzsw16 lo64 hi64 hiSubLim pGrid rest qA (hall qA List.mem_cons_self) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
private theorem makeGrid64Aux_mem_le (a b n : ℕ) (align4 : Bool) :
    ∀ (rem prev q : ℕ), q ∈ makeGrid64Aux a b n align4 rem prev → q ≤ b := by
  intro rem; induction rem with
  | zero =>
    intro prev q hq
    simp only [makeGrid64Aux, List.mem_singleton] at hq; omega
  | succ m ih =>
    intro prev q hq
    unfold makeGrid64Aux at hq; dsimp only at hq
    set raw := if align4 = true then a + (n - (m + 1)) * (b - a) / n else a + ((n - (m + 1)) * n * n + (n * n * n - (m + 1) * (m + 1) * (m + 1))) * (b - a) / (2 * n * n * n)
    set pt := if align4 && decide (raw < 1088) then raw / 4 * 4 else raw
    by_cases hcond : prev < pt ∧ pt < b
    · rw [if_pos hcond] at hq
      rcases List.mem_cons.mp hq with rfl | htl
      · omega
      · exact ih pt q htl
    · rw [if_neg hcond] at hq; exact ih prev q hq
private theorem makeGrid64_mem_le (a b n : ℕ) (align4 : Bool) (hab : a ≤ b) :
    ∀ q ∈ makeGrid64 a b n align4, q ≤ b := by
  intro q hq; unfold makeGrid64 at hq
  split_ifs at hq with h1 h2
  · simp only [List.mem_singleton] at hq; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> omega
  · rcases List.mem_cons.mp hq with rfl | htl
    · exact hab
    · exact makeGrid64Aux_mem_le a b n align4 (n - 1) a q htl
private theorem box_ordered_six_sound (H : ChenMidRange.GRH) {x lo64 hi64 qA qB pA pB rP12 : ℕ}
    (hx : 1 < x) (hlo : (lo64 : ℝ) / 64 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi64 : ℝ) / 64)
    (hp16 : 1088 ≤ pA) (hpp : pA < pB) (_hqq : qA < qB) (hhi_pos : 0 < hi64)
    (hcap : 4 * pB ≤ 2 ^ 25 * max 1 (4 * pA))
    (hrP : recipPrimeUB12 (4 * pA) (4 * pB) = some rP12) :
    let Sq := (Finset.Ioc (cut256 (4 * qA)) (cut256 (4 * qB))).filter Nat.Prime
    let Sp := (Finset.Ioc (cut256 (4 * pA)) (cut256 (4 * pB))).filter Nat.Prime
    ∀ q ∈ Sq,
      (∑ p2 ∈ Sp, ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
        ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3)) ≤
      ((1 : ℝ) / (q : ℝ)) * ((x : ℝ) / 6) *
        ((if hi64 ≤ qA + 2 * pA then 0
          else divCeil (rP12 * sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA))) S8 : ℕ) : ℝ) / (S12 : ℝ) := by
  intro Sq Sp q hq
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
  have hq_log := log_mem_Ioc_cut256 (Finset.mem_filter.mp hq).1
  rw [log_cut256_4_eq, log_cut256_4_eq] at hq_log
  by_cases hskip : hi64 ≤ qA + 2 * pA
  · rw [ite_eq_left hskip, Nat.cast_zero, mul_zero, zero_div]
    refine le_of_eq (Finset.sum_eq_zero fun p2 hp2 => ?_)
    have hp2_log := log_mem_Ioc_cut256 (Finset.mem_filter.mp hp2).1
    rw [log_cut256_4_eq, log_cut256_4_eq] at hp2_log
    have hgt : x < q * p2 * p2 := by
      have hpr_pos : 0 < q * p2 * p2 := Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.pos) (Finset.mem_filter.mp hp2).2.pos
      have hlog_gt : Real.log (x : ℝ) < Real.log ((q * p2 * p2 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul,
          Real.log_mul (mul_ne_zero (by exact_mod_cast hq_pr.pos.ne') (by exact_mod_cast (Finset.mem_filter.mp hp2).2.pos.ne'))
            (by exact_mod_cast (Finset.mem_filter.mp hp2).2.pos.ne'),
          Real.log_mul (by exact_mod_cast hq_pr.pos.ne') (by exact_mod_cast (Finset.mem_filter.mp hp2).2.pos.ne')]
        have hleR : (hi64 : ℝ) ≤ (qA : ℝ) + 2 * (pA : ℝ) := by exact_mod_cast hskip
        linarith
      have hltR : (x : ℝ) < ((q * p2 * p2 : ℕ) : ℝ) :=
        (Real.log_lt_log_iff (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hpr_pos)).mp hlog_gt
      exact_mod_cast hltR
    have hdiv_le : x / (q * p2) ≤ p2 := by
      by_contra hlt; push Not at hlt
      have h1 : q * p2 * (p2 + 1) ≤ q * p2 * (x / (q * p2)) := Nat.mul_le_mul_left _ hlt
      have h2 := Nat.mul_div_le x (q * p2)
      nlinarith
    have hemp : Finset.Ioc p2 (x / (q * p2)) = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty]
  · rw [ite_eq_right hskip]
    have hru : pA ≤ hi64 - (qA + pA) := by omega
    have hrP_b := recipPrimeUB12_sound H hcap hrP
    have hw_b := sixLogxBoxNat8_sound (lo64 := lo64) (hi64 := hi64) (cHi64 := qB + pB) (uHi64 := hi64 - (qA + pA))
      (by omega) hpp.le hhi_pos hru
    have hord := ordered_bin_triple_sum_six_le (x := x) (hi := (hi64 : ℝ) / 64)
      (W_six := (sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA)) : ℝ) / (S8 : ℝ))
      (by omega) (by positivity) ({q} : Finset ℕ) Sp fun q' hq' p2 hp2 hlt => by
        rcases Finset.mem_singleton.mp hq' with rfl
        have hp2_pr := (Finset.mem_filter.mp hp2).2
        have hp2_log := log_mem_Ioc_cut256 (Finset.mem_filter.mp hp2).1
        rw [log_cut256_4_eq, log_cut256_4_eq] at hp2_log
        have hp16R : (1024 : ℝ) ≤ (pA : ℝ) := by exact_mod_cast (show 1024 ≤ pA by omega)
        have hbox := sum_profile_Ioc_six_le H (x := x) (q := q') (p2 := p2)
          (r_lo := (pA : ℝ) / 64) (r_hi := (pB : ℝ) / 64) (c_hi := ((qB + pB : ℕ) : ℝ) / 64)
          (lo := (lo64 : ℝ) / 64) (hi := (hi64 : ℝ) / 64) (u_hi_box := ((hi64 - (qA + pA) : ℕ) : ℝ) / 64)
          hx hq_pr.pos hp2_pr.pos hlo hhi
          (by linarith)
          hp2_log.1.le hp2_log.2
          (by rw [Nat.cast_add, add_div]; linarith)
          (by rw [Nat.cast_sub (by omega : qA + pA ≤ hi64), Nat.cast_add]; linarith) hlt
        exact hbox.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw_b (by norm_num)) (by positivity))
    simp only [Finset.sum_singleton] at hord
    refine hord.trans ?_
    have hmul := mul_le_mul_of_nonneg_right hrP_b (by positivity : (0 : ℝ) ≤ (sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA)) : ℝ) / (S8 : ℝ))
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := rP12 * sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA))) (b := S8) (by unfold S8; decide)) hS12.le
    have hprod : (∑ p2 ∈ Sp, (1 : ℝ) / (p2 : ℝ)) * ((sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA)) : ℝ) / (S8 : ℝ)) ≤
        (divCeil (rP12 * sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA))) S8 : ℝ) / (S12 : ℝ) :=
      hmul.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', hS8.ne'])).trans hc)
    have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (1 / (q : ℝ)) * ((x : ℝ) / 6))
    linarith [show (1 / (q : ℝ)) * (∑ p2 ∈ Sp, (1 : ℝ) / (p2 : ℝ)) * ((x : ℝ) / 6) *
        ((sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA)) : ℝ) / (S8 : ℝ)) =
      (1 / (q : ℝ)) * ((x : ℝ) / 6) * ((∑ p2 ∈ Sp, (1 : ℝ) / (p2 : ℝ)) *
        ((sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA)) : ℝ) / (S8 : ℝ))) by ring,
      show (1 / (q : ℝ)) * ((x : ℝ) / 6) *
        ((divCeil (rP12 * sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA))) S8 : ℕ) : ℝ) / (S12 : ℝ) =
      (1 / (q : ℝ)) * ((x : ℝ) / 6) *
        (((divCeil (rP12 * sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA))) S8 : ℕ) : ℝ) / (S12 : ℝ)) by ring]
private theorem box_ordered_six_primeDensity_sound (H : ChenMidRange.GRH) {x lo64 hi64 qA qB pA pB : ℕ}
    (hx : 1 < x) (hlo : (lo64 : ℝ) / 64 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi64 : ℝ) / 64)
    (hp16 : 1088 ≤ pA) (hpp : pA < pB) (_hqq : qA < qB) (hhi_pos : 0 < hi64) :
    let Sq := (Finset.Ioc (cut256 (4 * qA)) (cut256 (4 * qB))).filter Nat.Prime
    let Sp := (Finset.Ioc (cut256 (4 * pA)) (cut256 (4 * pB))).filter Nat.Prime
    ∀ q ∈ Sq,
      (∑ p2 ∈ Sp, ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
        ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3)) ≤
      ((1 : ℝ) / (q : ℝ)) * ((x : ℝ) / 6) *
        (((primeBinList (cut256 (4 * pA)) (cut256 (4 * pB))).map primeDensity).sum *
          ((s1BoxW8 lo64 hi64 qA qB pA pB : ℝ) / (S8 : ℝ))) := by
  intro Sq Sp q hq
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
  have hq_log := log_mem_Ioc_cut256 (Finset.mem_filter.mp hq).1
  rw [log_cut256_4_eq, log_cut256_4_eq] at hq_log
  unfold s1BoxW8
  by_cases hskip : hi64 ≤ qA + 2 * pA
  · rw [ite_eq_left hskip, Nat.cast_zero, zero_div, mul_zero, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun p2 hp2 => ?_)
    have hp2_log := log_mem_Ioc_cut256 (Finset.mem_filter.mp hp2).1
    rw [log_cut256_4_eq, log_cut256_4_eq] at hp2_log
    have hgt : x < q * p2 * p2 := by
      have hpr_pos : 0 < q * p2 * p2 := Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.pos) (Finset.mem_filter.mp hp2).2.pos
      have hlog_gt : Real.log (x : ℝ) < Real.log ((q * p2 * p2 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul,
          Real.log_mul (mul_ne_zero (by exact_mod_cast hq_pr.pos.ne') (by exact_mod_cast (Finset.mem_filter.mp hp2).2.pos.ne'))
            (by exact_mod_cast (Finset.mem_filter.mp hp2).2.pos.ne'),
          Real.log_mul (by exact_mod_cast hq_pr.pos.ne') (by exact_mod_cast (Finset.mem_filter.mp hp2).2.pos.ne')]
        have hleR : (hi64 : ℝ) ≤ (qA : ℝ) + 2 * (pA : ℝ) := by exact_mod_cast hskip
        linarith
      exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hpr_pos)).mp hlog_gt
    have hdiv_le : x / (q * p2) ≤ p2 := by
      by_contra hlt; push Not at hlt
      have h1 : q * p2 * (p2 + 1) ≤ q * p2 * (x / (q * p2)) := Nat.mul_le_mul_left _ hlt
      have h2 := Nat.mul_div_le x (q * p2)
      nlinarith
    have hemp : Finset.Ioc p2 (x / (q * p2)) = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty]
  · rw [ite_eq_right hskip]
    have hru : pA ≤ hi64 - (qA + pA) := by omega
    have hw_b := sixLogxBoxNat8_sound (lo64 := lo64) (hi64 := hi64) (cHi64 := qB + pB) (uHi64 := hi64 - (qA + pA))
      (by omega) hpp.le hhi_pos hru
    have hord := ordered_bin_triple_sum_six_le (x := x) (hi := (hi64 : ℝ) / 64)
      (W_six := (sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA)) : ℝ) / (S8 : ℝ))
      (by omega) (by positivity) ({q} : Finset ℕ) Sp fun q' hq' p2 hp2 hlt => by
        rcases Finset.mem_singleton.mp hq' with rfl
        have hp2_pr := (Finset.mem_filter.mp hp2).2
        have hp2_log := log_mem_Ioc_cut256 (Finset.mem_filter.mp hp2).1
        rw [log_cut256_4_eq, log_cut256_4_eq] at hp2_log
        have hp16R : (1024 : ℝ) ≤ (pA : ℝ) := by exact_mod_cast (show 1024 ≤ pA by omega)
        have hbox := sum_profile_Ioc_six_le H (x := x) (q := q') (p2 := p2)
          (r_lo := (pA : ℝ) / 64) (r_hi := (pB : ℝ) / 64) (c_hi := ((qB + pB : ℕ) : ℝ) / 64)
          (lo := (lo64 : ℝ) / 64) (hi := (hi64 : ℝ) / 64) (u_hi_box := ((hi64 - (qA + pA) : ℕ) : ℝ) / 64)
          hx hq_pr.pos hp2_pr.pos hlo hhi
          (by linarith) hp2_log.1.le hp2_log.2
          (by rw [Nat.cast_add, add_div]; linarith)
          (by rw [Nat.cast_sub (by omega : qA + pA ≤ hi64), Nat.cast_add]; linarith) hlt
        exact hbox.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw_b (by norm_num)) (by positivity))
    simp only [Finset.sum_singleton] at hord
    have hA2 : 2 ≤ cut256 (4 * pA) := by have := cut256_ge_24M (by omega : 4352 ≤ 4 * pA); omega
    have hrp := sum_recip_le_primeDensity_sum (B := cut256 (4 * pB)) hA2
    refine hord.trans ?_
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hrp (by positivity : (0 : ℝ) ≤ (sixLogxBoxNat8 pA pB (qB + pB) lo64 hi64 (hi64 - (qA + pA)) : ℝ) / (S8 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (1 / (q : ℝ)) * ((x : ℝ) / 6))
    exact (le_of_eq (by ring)).trans hmul
private theorem evalS1P2AbelLoop_spec {lo64 hi64 qA qB : ℕ} :
    ∀ (tl : List ℕ) (p0 : ℕ), tl ≠ [] → (p0 :: tl).Pairwise (· < ·) →
      1088 ≤ p0 → 4 * tl.getLast! ≤ 2 ^ 25 →
      let res := evalS1P2AbelLoop lo64 hi64 qA qB (p0 :: tl)
      let m := tl.length
      let pSeq : ℕ → ℕ := fun k => (p0 :: tl).getD k tl.getLast!
      let wSeq : ℕ → ℝ := fun k => (s1BoxW8 lo64 hi64 qA qB (pSeq k) (pSeq (k + 1)) : ℝ) / (S8 : ℝ)
      res.2.2 = s1BoxW8 lo64 hi64 qA qB (pSeq 0) (pSeq 1) ∧
      (∑ k ∈ Finset.range m, Real.log ((pSeq (k + 1) : ℝ) / (pSeq k : ℝ)) * wSeq k) ≤ (res.1 : ℝ) / (S12 : ℝ) ∧
      (|wSeq (m - 1)| + ∑ k ∈ Finset.range (m - 1), |wSeq (k + 1) - wSeq k|) = (res.2.1 : ℝ) / (S8 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  intro tl
  induction tl with
  | nil => intro _ hne; exact absurd rfl hne
  | cons p1 rest ih =>
    intro p0 _ hpw hp16 hcap
    obtain ⟨hp0_lt, hpw_tl⟩ := List.pairwise_cons.mp hpw
    have h01 : p0 < p1 := hp0_lt p1 List.mem_cons_self
    cases rest with
    | nil =>
      simp only [evalS1P2AbelLoop, List.length_singleton, Nat.sub_self, Finset.range_zero,
        Finset.sum_empty, add_zero, Finset.range_one, Finset.sum_singleton]
      have hp0_eq : ([p0, p1]).getD 0 [p1].getLast! = p0 := rfl
      have hp1_eq : ([p0, p1]).getD 1 [p1].getLast! = p1 := rfl
      rw [hp0_eq, hp1_eq]
      refine ⟨rfl, ?_, abs_of_nonneg (by positivity)⟩
      have hcap01 : p1 ≤ 2 ^ 25 * p0 := by
        have h1 : 4 * p1 ≤ 2 ^ 25 := by simpa using hcap
        nlinarith
      have hlog := (logRat12_sound (by omega : 0 < p0) h01.le hcap01).2
      have hmul := mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ (s1BoxW8 lo64 hi64 qA qB p0 p1 : ℝ) / (S8 : ℝ))
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := logRatUB12 p0 p1 * s1BoxW8 lo64 hi64 qA qB p0 p1) (b := S8) (by unfold S8; decide)) hS12.le
      exact hmul.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', hS8.ne'])).trans hc)
    | cons p2 rest2 =>
      have hne_r : p2 :: rest2 ≠ [] := List.cons_ne_nil _ _
      have hlast : (p1 :: p2 :: rest2).getLast! = (p2 :: rest2).getLast! := list_getLast!_cons hne_r
      have hih := ih p1 hne_r hpw_tl (by omega) (hlast ▸ hcap)
      dsimp only at hih ⊢
      have hshift : ∀ k, (p0 :: p1 :: p2 :: rest2).getD (k + 1) (p1 :: p2 :: rest2).getLast! =
          (p1 :: p2 :: rest2).getD k (p2 :: rest2).getLast! := fun k => by
        rw [hlast]; rfl
      have hp0_eq : (p0 :: p1 :: p2 :: rest2).getD 0 (p1 :: p2 :: rest2).getLast! = p0 := rfl
      have hp1_eq : (p0 :: p1 :: p2 :: rest2).getD 1 (p1 :: p2 :: rest2).getLast! = p1 := rfl
      have hp2_eq : (p0 :: p1 :: p2 :: rest2).getD 2 (p1 :: p2 :: rest2).getLast! = p2 := rfl
      have hr0_eq : (p1 :: p2 :: rest2).getD 0 (p2 :: rest2).getLast! = p1 := rfl
      have hr1_eq : (p1 :: p2 :: rest2).getD 1 (p2 :: rest2).getLast! = p2 := rfl
      unfold evalS1P2AbelLoop; dsimp only
      set r := evalS1P2AbelLoop lo64 hi64 qA qB (p1 :: p2 :: rest2)
      set w0 := s1BoxW8 lo64 hi64 qA qB p0 p1
      refine ⟨by rw [hp0_eq, hp1_eq], ?_, ?_⟩
      · have hlen : (p1 :: p2 :: rest2).length = (p2 :: rest2).length + 1 := rfl
        rw [hlen, Finset.sum_range_succ']
        simp only [hshift, hp0_eq, hr0_eq]
        have hcap01 : p1 ≤ 2 ^ 25 * p0 := by
          have hp1_le : p1 ≤ (p1 :: p2 :: rest2).getLast! := by
            rw [hlast]
            exact ((List.pairwise_cons.mp hpw_tl).1 _ (list_getLast!_mem hne_r)).le
          nlinarith
        have hlog0 := (logRat12_sound (by omega : 0 < p0) h01.le hcap01).2
        have hm0 : Real.log ((p1 : ℝ) / (p0 : ℝ)) * ((w0 : ℝ) / (S8 : ℝ)) ≤
            (divCeil (logRatUB12 p0 p1 * w0) S8 : ℝ) / (S12 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hlog0 (by positivity : (0 : ℝ) ≤ (w0 : ℝ) / (S8 : ℝ))
          have hc := div_le_div_of_nonneg_right (divCeil_sound (a := logRatUB12 p0 p1 * w0) (b := S8) (by unfold S8; decide)) hS12.le
          exact h1.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', hS8.ne'])).trans hc)
        rw [Nat.cast_add, add_div]
        linarith [hm0, hih.2.1]
      · have hlen : (p1 :: p2 :: rest2).length - 1 = (p2 :: rest2).length := rfl
        have hlen_r : (p2 :: rest2).length = rest2.length + 1 := rfl
        rw [hlen, hlen_r, Finset.sum_range_succ']
        simp only [hshift, hp0_eq, hr0_eq]
        have hw1_eq : r.2.2 = s1BoxW8 lo64 hi64 qA qB p1 p2 := by rw [hih.1, hr0_eq, hr1_eq]
        have hdiff_eq : |((s1BoxW8 lo64 hi64 qA qB p1 p2 : ℝ) / (S8 : ℝ)) - ((w0 : ℝ) / (S8 : ℝ))| =
            ((if w0 ≤ r.2.2 then r.2.2 - w0 else w0 - r.2.2 : ℕ) : ℝ) / (S8 : ℝ) := by
          rw [hw1_eq, ← sub_div, abs_div, abs_of_pos hS8]
          congr 1
          by_cases hle : w0 ≤ s1BoxW8 lo64 hi64 qA qB p1 p2
          · rw [ite_eq_left hle, Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
          · rw [ite_eq_right hle, Nat.cast_sub (by omega), abs_of_neg (sub_neg.mpr (by exact_mod_cast (show s1BoxW8 lo64 hi64 qA qB p1 p2 < w0 by omega)))]
            ring
        have hih_tv := hih.2.2
        rw [hlen_r, Nat.add_sub_cancel] at hih_tv
        have hr12 : (p1 :: p2 :: rest2).getD 1 (p2 :: rest2).getLast! = p2 := rfl
        rw [hr12]
        rw [Nat.cast_add, add_div]
        linarith [hdiff_eq, hih_tv]
private theorem finset_Ioc_cut256_range_sum (f : ℕ → ℝ) :
    ∀ (tl : List ℕ) (p0 : ℕ), tl ≠ [] → (p0 :: tl).Pairwise (· < ·) →
      (∑ p2 ∈ (Finset.Ioc (cut256 (4 * p0)) (cut256 (4 * tl.getLast!))).filter Nat.Prime, f p2) =
      ∑ k ∈ Finset.range tl.length,
        ∑ p2 ∈ (Finset.Ioc (cut256 (4 * (p0 :: tl).getD k tl.getLast!))
          (cut256 (4 * (p0 :: tl).getD (k + 1) tl.getLast!))).filter Nat.Prime, f p2 := by
  intro tl
  induction tl with
  | nil => intro _ hne; exact absurd rfl hne
  | cons p1 rest ih =>
    intro p0 _ hpw
    obtain ⟨hp0_lt, hpw_tl⟩ := List.pairwise_cons.mp hpw
    cases rest with
    | nil =>
      simp only [List.length_singleton, Finset.range_one, Finset.sum_singleton]
      rfl
    | cons p2 rest2 =>
      have hne_r : p2 :: rest2 ≠ [] := List.cons_ne_nil _ _
      have hlast : (p1 :: p2 :: rest2).getLast! = (p2 :: rest2).getLast! := list_getLast!_cons hne_r
      have hshift : ∀ k, (p0 :: p1 :: p2 :: rest2).getD (k + 1) (p1 :: p2 :: rest2).getLast! =
          (p1 :: p2 :: rest2).getD k (p2 :: rest2).getLast! := fun k => by rw [hlast]; rfl
      have hlen : (p1 :: p2 :: rest2).length = (p2 :: rest2).length + 1 := rfl
      rw [hlen, Finset.sum_range_succ']
      simp only [hshift]
      have hp0_eq : (p0 :: p1 :: p2 :: rest2).getD 0 (p1 :: p2 :: rest2).getLast! = p0 := rfl
      have hp1_eq : (p1 :: p2 :: rest2).getD 0 (p2 :: rest2).getLast! = p1 := rfl
      rw [hp0_eq, hp1_eq, ← ih p1 hne_r hpw_tl, hlast]
      have hpart := finset_Ioc_cut256_partition_sum f (p1 :: p2 :: rest2) p0 (List.cons_ne_nil _ _) hpw
      have hpart_r := finset_Ioc_cut256_partition_sum f (p2 :: rest2) p1 hne_r hpw_tl
      rw [hlast] at hpart
      rw [hpart, List.zipWith_cons_cons, List.sum_cons, ← hpart_r, add_comm]
private theorem evalS1P2Loop_sound (H : ChenMidRange.GRH) {x lo64 hi64 qA qB : ℕ}
    (hx : 1 < x) (hlo : (lo64 : ℝ) / 64 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi64 : ℝ) / 64)
    (hqq : qA < qB) (hhi_pos : 0 < hi64) :
    ∀ (tl : List ℕ) (cur val : ℕ), tl ≠ [] → (cur :: tl).Pairwise (· < ·) →
      1088 ≤ cur → 4 * tl.getLast! ≤ 2 ^ 25 →
      evalS1P2Loop lo64 hi64 qA qB (cur :: tl) = some val →
      ∀ q ∈ (Finset.Ioc (cut256 (4 * qA)) (cut256 (4 * qB))).filter Nat.Prime,
        (∑ p2 ∈ (Finset.Ioc (cut256 (4 * cur)) (cut256 (4 * tl.getLast!))).filter Nat.Prime,
          ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
            ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3)) ≤
        ((1 : ℝ) / (q : ℝ)) * ((x : ℝ) / 6) * ((val : ℝ) / (S12 : ℝ)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  intro tl p0 val hne hpw hp16 hcap heval q hq
  cases tl with
  | nil => exact absurd rfl hne
  | cons p1 rest =>
    unfold evalS1P2Loop at heval
    have hv := (Option.some.inj heval).symm; subst hv
    set tl' := p1 :: rest
    set m := tl'.length
    have hm1 : 1 ≤ m := by dsimp [m, tl']; simp
    set pSeq : ℕ → ℕ := fun k => (p0 :: tl').getD k tl'.getLast!
    set wSeq : ℕ → ℝ := fun k => (s1BoxW8 lo64 hi64 qA qB (pSeq k) (pSeq (k + 1)) : ℝ) / (S8 : ℝ)
    set Hfun : ℕ → ℝ := fun k => ((primeBinList (cut256 (4 * p0)) (cut256 (4 * pSeq k))).map primeDensity).sum
    set Lfun : ℕ → ℝ := fun k => Real.log (((4 * pSeq k : ℕ) : ℝ) / ((4 * p0 : ℕ) : ℝ))
    set E : ℝ := (rhDensityErr12 (4 * p0) (4 * tl'.getLast!) : ℝ) / (S12 : ℝ)
    have hpSeq_get : ∀ k (hk : k ≤ m), pSeq k = (p0 :: tl')[k]'(by dsimp [m]; omega) := fun k hk => by
      dsimp [pSeq]; rw [List.getD_eq_getElem _ _ (by dsimp [m]; omega)]
    have hpSeq_lt : ∀ k, k < m → pSeq k < pSeq (k + 1) := fun k hk => by
      rw [hpSeq_get k hk.le, hpSeq_get (k + 1) hk]
      exact List.pairwise_iff_getElem.mp hpw k (k + 1) (by dsimp [m]; omega) (by dsimp [m]; omega) (by omega)
    have hpSeq_ge : ∀ k, k ≤ m → p0 ≤ pSeq k := fun k hk => by
      cases k with
      | zero => exact le_rfl
      | succ k' =>
        rw [hpSeq_get (k' + 1) hk]
        exact ((List.pairwise_cons.mp hpw).1 _ (List.getElem_mem (by simp [m] at hk ⊢; omega))).le
    have hpSeq_le : ∀ k, k ≤ m → pSeq k ≤ tl'.getLast! := fun k hk => by
      have hlast_eq : (p0 :: tl')[m]'(by dsimp [m]; simp) = tl'.getLast! := by
        have hl1 : (p0 :: tl').getLast! = tl'.getLast! := list_getLast!_cons (List.cons_ne_nil _ _)
        rw [← hl1]
        exact list_getElem_last (p0 :: tl') (List.cons_ne_nil _ _)
      rw [hpSeq_get k hk, ← hlast_eq]
      by_cases heq : k = m
      · subst heq; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hpw k m (by dsimp [m]; omega) (by dsimp [m]; omega) (by omega)).le
    have hHdiff : ∀ k, k < m →
        Hfun (k + 1) - Hfun k = ((primeBinList (cut256 (4 * pSeq k)) (cut256 (4 * pSeq (k + 1)))).map primeDensity).sum := fun k hk => by
      dsimp only [Hfun]
      have h1 := cut256_mono (show 4 * p0 ≤ 4 * pSeq k by have := hpSeq_ge k hk.le; omega)
      have h2 := cut256_mono (show 4 * pSeq k ≤ 4 * pSeq (k + 1) by have := hpSeq_lt k hk; omega)
      rw [primeBinList_map_sum, primeBinList_map_sum, primeBinList_map_sum]
      have hu : (Finset.Ioc (cut256 (4 * p0)) (cut256 (4 * pSeq (k + 1)))).filter Nat.Prime =
          (Finset.Ioc (cut256 (4 * p0)) (cut256 (4 * pSeq k))).filter Nat.Prime ∪
          (Finset.Ioc (cut256 (4 * pSeq k)) (cut256 (4 * pSeq (k + 1)))).filter Nat.Prime := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨ha, hb⟩, hp⟩
          by_cases hm' : p ≤ cut256 (4 * pSeq k)
          · exact Or.inl ⟨⟨ha, hm'⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
        · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
          · exact ⟨⟨ha, hb.trans h2⟩, hp⟩
          · exact ⟨⟨h1.trans_lt ha, hb⟩, hp⟩
      have hd : Disjoint ((Finset.Ioc (cut256 (4 * p0)) (cut256 (4 * pSeq k))).filter Nat.Prime)
          ((Finset.Ioc (cut256 (4 * pSeq k)) (cut256 (4 * pSeq (k + 1)))).filter Nat.Prime) :=
        Finset.disjoint_left.mpr fun p ha hb => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1; omega
      rw [hu, Finset.sum_union hd]; ring
    have hLdiff : ∀ k, k < m → Lfun (k + 1) - Lfun k = Real.log ((pSeq (k + 1) : ℝ) / (pSeq k : ℝ)) := fun k hk => by
      dsimp only [Lfun]
      have h0p : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (show 0 < p0 by omega)
      have hkp : (0 : ℝ) < (pSeq k : ℝ) := by exact_mod_cast (show 0 < pSeq k by have := hpSeq_ge k hk.le; omega)
      have hk1p : (0 : ℝ) < (pSeq (k + 1) : ℝ) := by exact_mod_cast (show 0 < pSeq (k + 1) by have := hpSeq_ge (k + 1) hk; omega)
      have hrew : ∀ n : ℕ, ((4 * n : ℕ) : ℝ) / ((4 * p0 : ℕ) : ℝ) = (n : ℝ) / (p0 : ℝ) := fun n => by push_cast; ring
      rw [hrew, hrew, Real.log_div hk1p.ne' h0p.ne', Real.log_div hkp.ne' h0p.ne', Real.log_div hk1p.ne' hkp.ne']; ring
    have hstep1 : (∑ p2 ∈ (Finset.Ioc (cut256 (4 * p0)) (cut256 (4 * tl'.getLast!))).filter Nat.Prime,
          ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
            ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3)) ≤
        ((1 : ℝ) / (q : ℝ)) * ((x : ℝ) / 6) * (∑ k ∈ Finset.range m, (Hfun (k + 1) - Hfun k) * wSeq k) := by
      rw [finset_Ioc_cut256_range_sum _ tl' p0 (List.cons_ne_nil _ _) hpw, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have h1 := box_ordered_six_primeDensity_sound H hx hlo hhi
        (show 1088 ≤ pSeq k by have := hpSeq_ge k hkm.le; omega) (hpSeq_lt k hkm) hqq hhi_pos q hq
      rwa [← hHdiff k hkm] at h1
    have hH0 : Hfun 0 = Lfun 0 := by
      dsimp only [Hfun, Lfun, pSeq]
      have h0 : (p0 :: tl').getD 0 tl'.getLast! = p0 := rfl
      rw [h0, primeBinList_map_sum, div_self (by exact_mod_cast (show 0 < 4 * p0 by omega).ne'), Real.log_one]
      simp
    have herr : ∀ k, k ≤ m → |Hfun k - Lfun k| ≤ E := fun k hk => by
      have h1 := primeBinList_density_abs_rh H (a256 := 4 * p0) (b256 := 4 * pSeq k)
        (by omega) (by have := hpSeq_ge k hk; omega)
      have h2 := rhDensityErr12_mono_right (a256 := 4 * p0) (show 4 * pSeq k ≤ 4 * tl'.getLast! by have := hpSeq_le k hk; omega)
      exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) hS12.le)
    have habel := abel_tv_upper hm1 (by dsimp [E]; positivity) hH0 herr (w := wSeq)
    have hLsum_eq : (∑ k ∈ Finset.range m, (Lfun (k + 1) - Lfun k) * wSeq k) =
        ∑ k ∈ Finset.range m, Real.log ((pSeq (k + 1) : ℝ) / (pSeq k : ℝ)) * wSeq k :=
      Finset.sum_congr rfl fun k hk => by rw [hLdiff k (Finset.mem_range.mp hk)]
    rw [hLsum_eq] at habel
    have hspec := evalS1P2AbelLoop_spec (lo64 := lo64) (hi64 := hi64) (qA := qA) (qB := qB) tl' p0 (List.cons_ne_nil _ _) hpw hp16 hcap
    dsimp only at hspec
    have htv_le : E * (|wSeq (m - 1)| + ∑ k ∈ Finset.range (m - 1), |wSeq (k + 1) - wSeq k|) ≤
        (divCeil (rhDensityErr12 (4 * p0) (4 * tl'.getLast!) * (evalS1P2AbelLoop lo64 hi64 qA qB (p0 :: tl')).2.1) S8 : ℝ) / (S12 : ℝ) := by
      rw [hspec.2.2]
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := rhDensityErr12 (4 * p0) (4 * tl'.getLast!) * (evalS1P2AbelLoop lo64 hi64 qA qB (p0 :: tl')).2.1) (b := S8) (by unfold S8; decide)) hS12.le
      dsimp only [E]
      exact (le_of_eq (by push_cast; field_simp [hS12.ne', hS8.ne'])).trans hc
    have htot : (∑ k ∈ Finset.range m, (Hfun (k + 1) - Hfun k) * wSeq k) ≤
        (((evalS1P2AbelLoop lo64 hi64 qA qB (p0 :: tl')).1 +
          divCeil (rhDensityErr12 (4 * p0) (4 * tl'.getLast!) * (evalS1P2AbelLoop lo64 hi64 qA qB (p0 :: tl')).2.1) S8 : ℕ) : ℝ) / (S12 : ℝ) := by
      rw [Nat.cast_add, add_div]
      linarith [habel, hspec.2.1, htv_le]
    exact hstep1.trans (mul_le_mul_of_nonneg_left htot (by positivity))
private theorem evalS1QLoop_sound (H : ChenMidRange.GRH) {x kzsw16 lo64 hi64 : ℕ}
    (hx : 1 < x) (hlo : (lo64 : ℝ) / 64 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi64 : ℝ) / 64)
    (hhi_pos : 0 < hi64) {pStart : ℕ} {pTl : List ℕ}
    (hpNe : pTl ≠ []) (hpPw : (pStart :: pTl).Pairwise (· < ·))
    (hp16 : 1088 ≤ pStart) (hpCap : 4 * pTl.getLast! ≤ 2 ^ 25) :
    ∀ (qTl : List ℕ) (qCur val : ℕ), qTl ≠ [] → (qCur :: qTl).Pairwise (· < ·) →
      288 ≤ qCur → 4 * qTl.getLast! ≤ 2 ^ 25 →
      (∀ z ∈ qCur :: qTl, z < 1088 → Nat.mod z 4 = 0) →
      evalS1QLoop kzsw16 lo64 hi64 (pStart :: pTl) (qCur :: qTl) = some val →
      (∑ q ∈ (Finset.Ioc (cut256 (4 * qCur)) (cut256 (4 * qTl.getLast!))).filter Nat.Prime,
        dropFac (CellSpec.cut kzsw16) q *
          ∑ p2 ∈ (Finset.Ioc (cut256 (4 * pStart)) (cut256 (4 * pTl.getLast!))).filter Nat.Prime,
            ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
              ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3)) ≤
      ((x : ℝ) / 6) * ((val : ℝ) / (S12 : ℝ)) := by
  intro qTl
  induction qTl with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons qB rest ih =>
    intro qA val _ hpw h288 hcap_top halign heval
    obtain ⟨hqA_lt, hpw_tl⟩ := List.pairwise_cons.mp hpw
    have hAB : qA < qB := hqA_lt qB List.mem_cons_self
    unfold evalS1QLoop at heval
    cases htl : evalS1QLoop kzsw16 lo64 hi64 (pStart :: pTl) (qB :: rest) with
    | none => simp [htl] at heval
    | some tlVal =>
      cases hrQ : recipPrimeUB12 (4 * qA) (4 * qB) with
      | none => simp [htl, hrQ] at heval
      | some rQ12 =>
        cases hin : evalS1P2Loop lo64 hi64 qA qB (pStart :: pTl) with
        | none => simp [htl, hrQ, hin] at heval
        | some inner12 =>
          simp only [htl, hrQ, hin] at heval
          have hv := (Option.some.inj heval).symm; subst hv
          have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
          have hcap_seg : 4 * qB ≤ 2 ^ 25 * max 1 (4 * qA) := by
            have hle_last : qB ≤ (qB :: rest).getLast! := by
              cases rest with
              | nil => exact le_rfl
              | cons r0 rs =>
                rw [list_getLast!_cons (List.cons_ne_nil _ _)]
                exact ((List.pairwise_cons.mp hpw_tl).1 _ (list_getLast!_mem (List.cons_ne_nil _ _))).le
            have h1 : 4 * qB ≤ 2 ^ 25 := by omega
            exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
          have hrQ_b := recipPrimeUB12_sound H hcap_seg hrQ
          have hinner_b := evalS1P2Loop_sound H hx hlo hhi hAB hhi_pos pTl pStart inner12 hpNe hpPw hp16 hpCap hin
          have halign_qA : qA ≤ 1088 → Nat.mod qA 4 = 0 := fun hle => by
            by_cases hlt : qA < 1088
            · exact halign qA List.mem_cons_self hlt
            · have : qA = 1088 := by omega
              subst this; decide
          have hhead : (∑ q ∈ (Finset.Ioc (cut256 (4 * qA)) (cut256 (4 * qB))).filter Nat.Prime,
              dropFac (CellSpec.cut kzsw16) q *
                ∑ p2 ∈ (Finset.Ioc (cut256 (4 * pStart)) (cut256 (4 * pTl.getLast!))).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3)) ≤
              ((x : ℝ) / 6) * ((divCeil (divCeil (dropFacUB12 kzsw16 qA * rQ12) S12 * inner12) S12 : ℝ) / (S12 : ℝ)) := by
            have hpt : ∀ q ∈ (Finset.Ioc (cut256 (4 * qA)) (cut256 (4 * qB))).filter Nat.Prime,
                dropFac (CellSpec.cut kzsw16) q *
                  (∑ p2 ∈ (Finset.Ioc (cut256 (4 * pStart)) (cut256 (4 * pTl.getLast!))).filter Nat.Prime,
                    ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                      ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3)) ≤
                ((dropFacUB12 kzsw16 qA : ℝ) / (S12 : ℝ)) * ((1 : ℝ) / (q : ℝ)) * (((x : ℝ) / 6) * ((inner12 : ℝ) / (S12 : ℝ))) := by
              intro q hq
              have hq_gt : cut256 (4 * qA) < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
              have hq_pr := (Finset.mem_filter.mp hq).2
              have hq3 : 3 ≤ q := by
                have hA2 : 2 ≤ cut256 (4 * qA) := by
                  have h1 : cut256 (16 * 72) ≤ cut256 (4 * qA) := cut256_mono (by omega)
                  rw [cut256_mul16] at h1
                  have h72 : CellSpec.cut 72 = 90 := by
                    rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide)]; decide +kernel
                  omega
                omega
              have hdf := dropFacUB12_sound (kzsw16 := kzsw16) h288 halign_qA hq_gt
              have hsum_nn : 0 ≤ ∑ p2 ∈ (Finset.Ioc (cut256 (4 * pStart)) (cut256 (4 * pTl.getLast!))).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3) :=
                Finset.sum_nonneg fun p2 hp2 => Finset.sum_nonneg fun p3 hp3 =>
                  ChenMidRange.SwitchedRows.profile_nonneg hx
                    (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.pos) (Finset.mem_filter.mp hp3).2.pos) hhi
              exact (mul_le_mul hdf (hinner_b q hq) hsum_nn (by positivity)).trans_eq (by ring)
            have hsum_le := (Finset.sum_le_sum hpt).trans_eq (by
              rw [← Finset.sum_mul, ← Finset.mul_sum])
            have hmul1 : ((dropFacUB12 kzsw16 qA : ℝ) / (S12 : ℝ)) *
                (∑ q ∈ (Finset.Ioc (cut256 (4 * qA)) (cut256 (4 * qB))).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) ≤
                (divCeil (dropFacUB12 kzsw16 qA * rQ12) S12 : ℝ) / (S12 : ℝ) :=
              mul12_ceil_le (by positivity) (Finset.sum_nonneg fun _ _ => by positivity) le_rfl hrQ_b
            have hmul2 := mul12_ceil_le (by positivity) (by positivity) hmul1 (le_refl ((inner12 : ℝ) / (S12 : ℝ)))
            have hfin : ((dropFacUB12 kzsw16 qA : ℝ) / (S12 : ℝ)) *
                (∑ q ∈ (Finset.Ioc (cut256 (4 * qA)) (cut256 (4 * qB))).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) *
                (((x : ℝ) / 6) * ((inner12 : ℝ) / (S12 : ℝ))) ≤
                ((x : ℝ) / 6) * ((divCeil (divCeil (dropFacUB12 kzsw16 qA * rQ12) S12 * inner12) S12 : ℝ) / (S12 : ℝ)) := by
              have hstep := mul_le_mul_of_nonneg_left hmul2 (by positivity : (0 : ℝ) ≤ (x : ℝ) / 6)
              exact (le_of_eq (by ring)).trans hstep
            exact hsum_le.trans hfin
          cases rest with
          | nil =>
            unfold evalS1QLoop at htl
            have htl0 : tlVal = 0 := (Option.some.inj htl).symm
            subst htl0; simpa using hhead
          | cons qC rest2 =>
            have hne_r : qC :: rest2 ≠ [] := List.cons_ne_nil _ _
            have hlast : (qB :: qC :: rest2).getLast! = (qC :: rest2).getLast! := list_getLast!_cons hne_r
            have hrest := ih qB tlVal hne_r hpw_tl (by omega) (hlast ▸ hcap_top)
              (fun z hz => halign z (List.mem_cons_of_mem _ hz)) htl
            have hpart := finset_Ioc_cut256_partition_sum
              (fun q => dropFac (CellSpec.cut kzsw16) q *
                ∑ p2 ∈ (Finset.Ioc (cut256 (4 * pStart)) (cut256 (4 * pTl.getLast!))).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3)) (qB :: qC :: rest2) qA (List.cons_ne_nil _ _) hpw
            have hpart_r := finset_Ioc_cut256_partition_sum
              (fun q => dropFac (CellSpec.cut kzsw16) q *
                ∑ p2 ∈ (Finset.Ioc (cut256 (4 * pStart)) (cut256 (4 * pTl.getLast!))).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi64 : ℝ) / 64) (q * p2 * p3)) (qC :: rest2) qB hne_r hpw_tl
            rw [hpart, List.zipWith_cons_cons, List.sum_cons, ← hpart_r]
            rw [Nat.cast_add, add_div, mul_add]
            exact add_le_add hhead hrest
private theorem medPair_repeat_sum_le {x y z_cut : ℕ} {hi : ℝ}
    (hx : 1 < x) (hy : 2 ≤ y) (hhi : Real.log (x : ℝ) ≤ hi) (Qs : Finset ℕ)
    (hQ : ∀ q ∈ Qs, q.Prime ∧ 3 ≤ q) {df_ub Hq : ℝ} (hdf_nn : 0 ≤ df_ub)
    (hdf : ∀ q ∈ Qs, dropFac z_cut q ≤ df_ub)
    (hHq : ∑ q ∈ Qs, (1 : ℝ) / (q : ℝ) ≤ Hq) :
    (3 / 4 : ℝ) * (∑ q ∈ Qs, dropFac z_cut q *
      ∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x hi (q * r * r)) ≤
      ((x : ℝ) / 6) * ((9 / 8 : ℝ) * df_ub * Hq * hi / (y : ℝ)) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hhi_pos : 0 < hi := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast hx)) hhi
  have hinner : ∀ q ∈ Qs,
      (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x hi (q * r * r)) ≤
      ((x : ℝ) / ((q : ℝ) * (y : ℝ))) * (hi / 4) := fun q hq => by
    have hq_pos : 0 < q := (hQ q hq).1.pos
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    let Sact := ((Finset.Ioc y x).filter Nat.Prime).filter fun r => q * r * r ≤ x
    have hact_eq : (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x hi (q * r * r)) =
        ∑ r ∈ Sact, ChenMidRange.profile x hi (q * r * r) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Ioc y x).filter Nat.Prime) (fun r => q * r * r ≤ x)]
      have h0 : (∑ r ∈ ((Finset.Ioc y x).filter Nat.Prime).filter (fun r => ¬ (q * r * r ≤ x)),
          ChenMidRange.profile x hi (q * r * r)) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hgt : x < q * r * r := by have := (Finset.mem_filter.mp hr).2; omega
          unfold ChenMidRange.profile; rw [ite_eq_right (not_le.mpr hgt)]
      rw [h0, add_zero]
    rw [hact_eq]
    have hpt : ∀ r ∈ Sact, ChenMidRange.profile x hi (q * r * r) ≤ hi / 4 := fun r hr => by
      have h1 := Finset.mem_filter.mp hr
      have hr_pr := (Finset.mem_filter.mp h1.1).2
      have hpr := profile_le_quarter_log hx
        (Nat.mul_pos (Nat.mul_pos hq_pos hr_pr.pos) hr_pr.pos) h1.2 hhi
      linarith
    have hsub : Sact ⊆ Finset.Icc 1 (x / (q * y)) := fun r hr => by
      have h1 := Finset.mem_filter.mp hr
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1.1).1
      have hle : q * y * r ≤ x :=
        (Nat.mul_le_mul_right r (Nat.mul_le_mul_left q h2.1.le)).trans h1.2
      exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le (Nat.mul_pos hq_pos (by omega))).mpr (by rw [mul_comm]; exact hle)⟩
    have hcard : (Sact.card : ℝ) ≤ (x : ℝ) / ((q : ℝ) * (y : ℝ)) := by
      have hc1 : Sact.card ≤ x / (q * y) := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      have hc2 : ((x / (q * y) : ℕ) : ℝ) ≤ (x : ℝ) / ((q : ℝ) * (y : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hqR hyR)]
        have := Nat.div_mul_le_self x (q * y)
        exact_mod_cast (show (x / (q * y)) * (q * y) ≤ x by exact this)
      exact (by exact_mod_cast hc1 : (Sact.card : ℝ) ≤ _).trans hc2
    calc ∑ r ∈ Sact, ChenMidRange.profile x hi (q * r * r)
        ≤ ∑ _ ∈ Sact, (hi / 4) := Finset.sum_le_sum hpt
      _ = (Sact.card : ℝ) * (hi / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((x : ℝ) / ((q : ℝ) * (y : ℝ))) * (hi / 4) := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsum : (∑ q ∈ Qs, dropFac z_cut q *
        ∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x hi (q * r * r)) ≤
      df_ub * Hq * ((x : ℝ) / (y : ℝ)) * (hi / 4) := by
    have hpt : ∀ q ∈ Qs, dropFac z_cut q *
          (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x hi (q * r * r)) ≤
        ((1 : ℝ) / (q : ℝ)) * (df_ub * ((x : ℝ) / (y : ℝ)) * (hi / 4)) := fun q hq => by
      have hnn : 0 ≤ ∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x hi (q * r * r) :=
        Finset.sum_nonneg fun r hr => ChenMidRange.SwitchedRows.profile_nonneg hx
          (Nat.mul_pos (Nat.mul_pos (hQ q hq).1.pos (Finset.mem_filter.mp hr).2.pos) (Finset.mem_filter.mp hr).2.pos) hhi
      exact (mul_le_mul (hdf q hq) (hinner q hq) hnn hdf_nn).trans_eq (by ring)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hHq (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans_eq (by ring)
theorem evalSwMedPrinNat12_sound (H : ChenMidRange.GRH)
    {x kzsw16 ky16 lo16 hi16 d256 w256 u256 nQ nP ql16 qr16 val : ℕ}
    (hx : 1 < x) (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi16 : ℝ) / 16)
    (hD : 0 < d256) (hW : 0 < w256) (hU : 0 < u256)
    (hz_y : 16 * kzsw16 + d256 < 16 * ky16)
    (heval : evalSwMedPrinNat12 kzsw16 ky16 lo16 hi16 d256 nQ nP ql16 qr16 = some val)
    (passes : List ℕ → ℕ → Bool) :
    let R := stoppedRow passes true (CellSpec.cut kzsw16)
    let fams := makeMedPair ((ky16 : ℝ) / 16) ((hi16 : ℝ) / 16) ((d256 : ℝ) / 256) ((w256 : ℝ) / 256) ((u256 : ℝ) / 256)
      ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16)
    (fams.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * famPrincipal x ((hi16 : ℝ) / 16) F d).sum ≤
      R.mass * (((x : ℝ) / 6) * ((val : ℝ) / (S12 : ℝ))) := by
  intro R fams
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  unfold evalSwMedPrinNat12 at heval; dsimp only at heval
  by_cases hcond : 72 ≤ ql16 ∧ ql16 < qr16 ∧ 272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧
      4 * ky16 < 2 * (hi16 - ql16) ∧ 4 * qr16 + 4 * ky16 + 1024 ≤ 4 * lo16 ∧ 4 * hi16 ≤ 294400
  · rw [show (!(decide (72 ≤ ql16 ∧ ql16 < qr16 ∧ 272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧
        4 * ky16 < 2 * (hi16 - ql16) ∧ 4 * qr16 + 4 * ky16 + 1024 ≤ 4 * lo16 ∧ 4 * hi16 ≤ 294400))) = false by simp [hcond],
      ite_eq_right (by decide)] at heval
    have hlo_hi_pre : lo16 ≤ hi16 := by have hleR : (lo16 : ℝ) ≤ (hi16 : ℝ) := (by linarith); exact_mod_cast hleR
    rw [buildPPreFast_eq] at heval
    rw [qLoopFast_eq kzsw16 (4 * lo16) (4 * hi16) _ (4 * hi16 - 4 * qr16) (makeGrid64 (4 * ky16) (2 * (hi16 - ql16)) nP false) (by cases makeGrid64 (4 * ky16) (2 * (hi16 - ql16)) nP false with | nil => rfl | cons _ tl => cases tl <;> rfl) (makeGrid64 (4 * ql16) (4 * qr16) nQ true) (fun q hq => by have hq1 := hcond.2.1; have hq2 := hcond.2.2.2.2.2.1; have hle := makeGrid64_mem_le (4 * ql16) (4 * qr16) nQ true (by omega) q hq; omega)] at heval
    cases hs1 : evalS1QLoop kzsw16 (4 * lo16) (4 * hi16)
        (makeGrid64 (4 * ky16) (2 * (hi16 - ql16)) nP false)
        (makeGrid64 (4 * ql16) (4 * qr16) nQ true) with
    | none => simp [hs1] at heval
    | some s1_12 =>
      cases hhQ : recipPrimeUB12 (16 * ql16) (16 * qr16) with
      | none => simp [hs1, hhQ] at heval
      | some hQ12 =>
        cases hhSt : recipPrimeUB12 (16 * ky16 - d256) (16 * ky16) with
        | none => simp [hs1, hhQ, hhSt] at heval
        | some hStrip12 =>
          simp only [hs1, hhQ, hhSt] at heval
          have hv := (Option.some.inj heval).symm; subst hv
          obtain ⟨hql72, hqlr, hky272, hst4352, hM_nat, hcSt, hhi_cap⟩ := hcond
          have hlo_hi : lo16 ≤ hi16 := by
            have : (lo16 : ℝ) ≤ (hi16 : ℝ) := by linarith
            exact_mod_cast this
          have hy24 := SwitchedPrincipalBridgeProto.cut_ge_24M hky272
          have hyl_lo : Real.log (CellSpec.cut ky16 : ℝ) ≤ (ky16 : ℝ) / 16 :=
            (SwitchedPrincipalBridgeProto.cut_log_bounds (by omega)).2
          have hyl_hi : (ky16 : ℝ) / 16 ≤ Real.log ((CellSpec.cut ky16 + 1 : ℕ) : ℝ) := by
            have hlt : Real.exp ((ky16 : ℝ) / 16) < ((CellSpec.cut ky16 + 1 : ℕ) : ℝ) := by
              unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
            exact ((Real.lt_log_iff_exp_lt (by positivity)).mpr hlt).le
          have hyl2 : Real.log 2 + (d256 : ℝ) / 256 < (ky16 : ℝ) / 16 := by
            have h1 : (17 : ℝ) ≤ ((16 * ky16 - d256 : ℕ) : ℝ) / 256 := by
              have : (4352 : ℝ) ≤ ((16 * ky16 - d256 : ℕ) : ℝ) := by exact_mod_cast hst4352
              linarith
            rw [Nat.cast_sub (by omega : d256 ≤ 16 * ky16)] at h1; push_cast at h1
            linarith [Real.log_two_lt_d9]
          have hM_real : (ky16 : ℝ) / 16 < ((hi16 : ℝ) / 16 - (ql16 : ℝ) / 16) / 2 := by
            have : (4 * ky16 : ℝ) < (2 * (hi16 - ql16 : ℕ) : ℝ) := by exact_mod_cast hM_nat
            rw [Nat.cast_sub (by omega : ql16 ≤ hi16)] at this; linarith
          have hz_y_real : Real.log (CellSpec.cut kzsw16 : ℝ) < (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 := by
            have hlog_z : Real.log (CellSpec.cut kzsw16 : ℝ) ≤ (kzsw16 : ℝ) / 16 := by
              by_cases hz0 : CellSpec.cut kzsw16 = 0
              · rw [hz0, Nat.cast_zero, Real.log_zero]; positivity
              · exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hz0)).mpr
                  (by unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le)
            have hltR : (16 * kzsw16 + d256 : ℝ) < 16 * (ky16 : ℝ) := by exact_mod_cast hz_y
            linarith
          have hmp := makeMedPair_principal_le (x := x) (y := CellSpec.cut ky16) (z_cut := CellSpec.cut kzsw16)
            (b := (hi16 : ℝ) / 16) (yl := (ky16 : ℝ) / 16) (Delta := (d256 : ℝ) / 256)
            (W_cap := (w256 : ℝ) / 256) (U := (u256 : ℝ) / 256) (ql := (ql16 : ℝ) / 16) (qr := (qr16 : ℝ) / 16)
            hx hhi (by omega) hyl_lo hyl_hi (by positivity) (by positivity) (by positivity)
            hyl2 hM_real hz_y_real passes
          dsimp only at hmp
          have hR_nn : 0 ≤ R.mass := stoppedRow_true_mass_nonneg passes (CellSpec.cut kzsw16)
          have hlo64 : ((4 * lo16 : ℕ) : ℝ) / 64 ≤ Real.log (x : ℝ) := by push_cast; linarith
          have hhi64 : Real.log (x : ℝ) ≤ ((4 * hi16 : ℕ) : ℝ) / 64 := by push_cast; linarith
          have hhi_eq : ((4 * hi16 : ℕ) : ℝ) / 64 = (hi16 : ℝ) / 16 := by push_cast; ring

          have hpart1 : (1 / 2 : ℝ) * (∑ q ∈ primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16),
              dropFac (CellSpec.cut kzsw16) q *
                ∑ p2 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * p2 * p3)) ≤
              ((x : ℝ) / 6) * ((divCeil s1_12 2 : ℝ) / (S12 : ℝ)) := by
            obtain ⟨qTl, hqEq, hqNe, hqLast, hqPw, _, hqAl⟩ :=
              makeGrid64_valid (a64 := 4 * ql16) (b64 := 4 * qr16) (n := nQ) (alignBelow1088 := true) (by omega)
                (fun _ _ => by change (4 * ql16) % 4 = 0; omega) (fun _ _ => by change (4 * qr16) % 4 = 0; omega)
            obtain ⟨pTl, hpEq, hpNe, hpLast, hpPw, _, _⟩ :=
              makeGrid64_valid (a64 := 4 * ky16) (b64 := 2 * (hi16 - ql16)) (n := nP) (alignBelow1088 := false) hM_nat
                (fun h => by simp at h) (fun h => by simp at h)
            rw [hqEq, hpEq] at hs1
            have hqloop := evalS1QLoop_sound H hx hlo64 hhi64 (by omega) hpNe hpPw (by omega) (by rw [hpLast]; omega)
              qTl (4 * ql16) s1_12 hqNe hqPw (by omega) (by rw [hqLast]; omega) (hqAl rfl) hs1
            rw [hqLast, hpLast, hhi_eq] at hqloop
            have hQsub : primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16) ⊆
                (Finset.Ioc (cut256 (4 * (4 * ql16))) (cut256 (4 * (4 * qr16)))).filter Nat.Prime := by
              have h1 : (ql16 : ℝ) / 16 = ((4 * (4 * ql16) : ℕ) : ℝ) / 256 := by push_cast; ring
              have h2 : (qr16 : ℝ) / 16 = ((4 * (4 * qr16) : ℕ) : ℝ) / 256 := by push_cast; ring
              rw [h1, h2]; exact primeLogBand_subset_cut256
            have hPsub : ∀ q ∈ primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16),
                (∑ p2 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * p2 * p3)) ≤
                ∑ p2 ∈ (Finset.Ioc (cut256 (4 * (4 * ky16))) (cut256 (4 * (2 * (hi16 - ql16))))).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * p2 * p3) := by
              intro q hq
              have hq_pr := (Finset.mem_filter.mp hq).2.1
              have hq_log := (Finset.mem_filter.mp hq).2.2.1
              have hcut_y : cut256 (4 * (4 * ky16)) = CellSpec.cut ky16 := by
                have : 4 * (4 * ky16) = 16 * ky16 := by omega
                rw [this, cut256_mul16]
              rw [hcut_y]
              set B := cut256 (4 * (2 * (hi16 - ql16)))
              refine finset_sum_le_of_ne_zero (fun p2 hp2 => Finset.sum_nonneg fun p3 hp3 =>
                ChenMidRange.SwitchedRows.profile_nonneg hx
                  (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.pos) (Finset.mem_filter.mp hp3).2.pos) hhi)
                fun p2 hp2 hne0 => ?_
              have hp2m := Finset.mem_filter.mp hp2
              have hp2I := Finset.mem_Ioc.mp hp2m.1
              have hlt3 : p2 < x / (q * p2) := by
                by_contra hge
                have hemp : Finset.Ioc p2 (x / (q * p2)) = ∅ := Finset.Ioc_eq_empty hge
                rw [hemp, Finset.filter_empty, Finset.sum_empty] at hne0; exact hne0 rfl
              have hle_x : q * p2 * p2 ≤ x := by
                have h1 : q * p2 * p2 ≤ q * p2 * (x / (q * p2)) := Nat.mul_le_mul_left _ hlt3.le
                exact h1.trans (Nat.mul_div_le x (q * p2))
              have hp2_le_B : p2 ≤ B := by
                have hlog_le : Real.log (q : ℝ) + 2 * Real.log (p2 : ℝ) ≤ (hi16 : ℝ) / 16 := by
                  have hqpp_pos : (0 : ℝ) < ((q * p2 * p2 : ℕ) : ℝ) := by
                    exact_mod_cast Nat.mul_pos (Nat.mul_pos hq_pr.pos hp2m.2.pos) hp2m.2.pos
                  have h1 := (Real.log_le_log hqpp_pos (by exact_mod_cast hle_x : ((q * p2 * p2 : ℕ) : ℝ) ≤ (x : ℝ))).trans hhi
                  rw [Nat.cast_mul, Nat.cast_mul,
                    Real.log_mul (mul_ne_zero (by exact_mod_cast hq_pr.pos.ne') (by exact_mod_cast hp2m.2.pos.ne'))
                      (by exact_mod_cast hp2m.2.pos.ne'),
                    Real.log_mul (by exact_mod_cast hq_pr.pos.ne') (by exact_mod_cast hp2m.2.pos.ne')] at h1
                  linarith
                have hlogp2 : Real.log (p2 : ℝ) ≤ ((4 * (2 * (hi16 - ql16)) : ℕ) : ℝ) / 256 := by
                  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : ql16 ≤ hi16)]; push_cast; linarith
                exact Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hp2m.2.pos)).mp hlogp2)
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp2I.1, hp2_le_B⟩, hp2m.2⟩
            have hQle : (∑ q ∈ primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16),
                  dropFac (CellSpec.cut kzsw16) q *
                    ∑ p2 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                      ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                        ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * p2 * p3)) ≤
                ∑ q ∈ (Finset.Ioc (cut256 (4 * (4 * ql16))) (cut256 (4 * (4 * qr16)))).filter Nat.Prime,
                  dropFac (CellSpec.cut kzsw16) q *
                    ∑ p2 ∈ (Finset.Ioc (cut256 (4 * (4 * ky16))) (cut256 (4 * (2 * (hi16 - ql16))))).filter Nat.Prime,
                      ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                        ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * p2 * p3) := by
              refine (Finset.sum_le_sum fun q hq =>
                mul_le_mul_of_nonneg_left (hPsub q hq) (dropFac_nonneg (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)).trans ?_
              refine Finset.sum_le_sum_of_subset_of_nonneg hQsub fun q hq _ => ?_
              have hq_pr := (Finset.mem_filter.mp hq).2
              have hq_gt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
              have hq3 : 3 ≤ q := by
                have h1 : cut256 (16 * 72) ≤ cut256 (4 * (4 * ql16)) := cut256_mono (by omega)
                rw [cut256_mul16] at h1
                have h72 : CellSpec.cut 72 = 90 := by
                  rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide)]; decide +kernel
                omega
              exact mul_nonneg (dropFac_nonneg hq3) (Finset.sum_nonneg fun p2 hp2 => Finset.sum_nonneg fun p3 hp3 =>
                ChenMidRange.SwitchedRows.profile_nonneg hx
                  (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.pos) (Finset.mem_filter.mp hp3).2.pos) hhi)
            have hc := div_le_div_of_nonneg_right (divCeil_sound (a := s1_12) (b := 2) (by decide)) hS12.le
            have hhalf := mul_le_mul_of_nonneg_left (hQle.trans hqloop) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            calc (1 / 2 : ℝ) * (∑ q ∈ primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16),
                    dropFac (CellSpec.cut kzsw16) q *
                      ∑ p2 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                        ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime,
                          ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * p2 * p3))
                ≤ (1 / 2 : ℝ) * (((x : ℝ) / 6) * ((s1_12 : ℝ) / (S12 : ℝ))) := hhalf
              _ = ((x : ℝ) / 6) * (((s1_12 : ℝ) / ((2 : ℕ) : ℝ)) / (S12 : ℝ)) := by push_cast; ring
              _ ≤ ((x : ℝ) / 6) * ((divCeil s1_12 2 : ℝ) / (S12 : ℝ)) := mul_le_mul_of_nonneg_left hc (by positivity)

          have hQ_sub16 : primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16) ⊆
              (Finset.Ioc (cut256 (16 * ql16)) (cut256 (16 * qr16))).filter Nat.Prime := by
            have h1 : (ql16 : ℝ) / 16 = ((16 * ql16 : ℕ) : ℝ) / 256 := by push_cast; ring
            have h2 : (qr16 : ℝ) / 16 = ((16 * qr16 : ℕ) : ℝ) / 256 := by push_cast; ring
            rw [h1, h2]; exact primeLogBand_subset_cut256
          have hHq_b : (∑ q ∈ primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16), (1 : ℝ) / (q : ℝ)) ≤ (hQ12 : ℝ) / (S12 : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hQ_sub16 fun _ _ _ => by positivity).trans
              (recipPrimeUB12_sound H ((show 16 * qr16 ≤ 2 ^ 25 by omega).trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))) hhQ)
          have hdf_all : ∀ q ∈ primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16),
              dropFac (CellSpec.cut kzsw16) q ≤ (dropFacUB12 kzsw16 (4 * ql16) : ℝ) / (S12 : ℝ) := fun q hq => by
            have hgt : cut256 (4 * (4 * ql16)) < q := by
              have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hQ_sub16 hq)).1).1
              simpa only [show 4 * (4 * ql16) = 16 * ql16 by omega] using this
            exact dropFacUB12_sound (by omega) (fun _ => by change (4 * ql16) % 4 = 0; omega) hgt

          have hpart2 : (1 : ℝ) * (∑ q ∈ primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16),
              dropFac (CellSpec.cut kzsw16) q *
                ∑ p2 ∈ (Finset.Icc (2 : ℕ) (Nat.floor (Real.exp ((ky16 : ℝ) / 16)))).filter (fun (p : ℕ) =>
                    p.Prime ∧ (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (ky16 : ℝ) / 16),
                  ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * p2 * p3)) ≤
              ((x : ℝ) / 6) *
                ((divCeil (divCeil (divCeil (dropFacUB12 kzsw16 (4 * ql16) * hQ12) S12 * hStrip12) S12 *
                  sixLogxFullNat8 (4 * qr16 + 4 * ky16) (4 * lo16 - (4 * qr16 + 4 * ky16)) (4 * hi16)) S8 : ℝ) / (S12 : ℝ)) := by
            rw [one_mul]
            set Qs := primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16)
            set St := (Finset.Icc (2 : ℕ) (Nat.floor (Real.exp ((ky16 : ℝ) / 16)))).filter (fun (p : ℕ) =>
                p.Prime ∧ (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (ky16 : ℝ) / 16)
            have hSt_b : (∑ p2 ∈ St, (1 : ℝ) / (p2 : ℝ)) ≤ (hStrip12 : ℝ) / (S12 : ℝ) :=
              (Finset.sum_le_sum_of_subset_of_nonneg (strip_subset_cut256 (by omega)) fun _ _ _ => by positivity).trans
                (recipPrimeUB12_sound H ((show 16 * ky16 ≤ 2 ^ 25 by omega).trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))) hhSt)
            set cS := 4 * qr16 + 4 * ky16
            have hw_b := sixLogxFullNat8_sound (cHi64 := cS) (uMin64 := 4 * lo16 - cS) (hi64 := 4 * hi16) (by omega) (by omega)
            have hst_sum := strip_triple_sum_six_le (x := x) (hi := (hi16 : ℝ) / 16)
              (W_six := (sixLogxFullNat8 cS (4 * lo16 - cS) (4 * hi16) : ℝ) / (S8 : ℝ)) Qs St fun q hq p2 hp2 => by
                have hq_m := Finset.mem_filter.mp hq
                have hp2_m := Finset.mem_filter.mp hp2
                have hsf := sum_profile_full_six_le H (x := x) (q := q) (p2 := p2)
                  (c_hi := (cS : ℝ) / 64) (u_min := ((4 * lo16 - cS : ℕ) : ℝ) / 64) (hi := ((4 * hi16 : ℕ) : ℝ) / 64)
                  hx hq_m.2.1.pos hp2_m.2.1.pos (hhi_eq ▸ hhi)
                  (by have h1024 : (1024 : ℝ) ≤ ((4 * lo16 - cS : ℕ) : ℝ) := by exact_mod_cast (show 1024 ≤ 4 * lo16 - cS by omega)
                      linarith)
                  (by dsimp [cS]; push_cast; linarith [hq_m.2.2.2, hp2_m.2.2.2])
                  (by rw [Nat.cast_sub (by omega : cS ≤ 4 * lo16)]; dsimp [cS]; push_cast; linarith [hq_m.2.2.2, hp2_m.2.2.2])
                have hsf2 := hsf.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw_b (by norm_num)) (by positivity))
                rwa [hhi_eq] at hsf2
            have hdf_pull : (∑ q ∈ Qs, dropFac (CellSpec.cut kzsw16) q *
                  ∑ p2 ∈ St, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * p2 * p3)) ≤
                ((dropFacUB12 kzsw16 (4 * ql16) : ℝ) / (S12 : ℝ)) *
                  (∑ q ∈ Qs, ∑ p2 ∈ St, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * p2 * p3)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun q hq =>
                mul_le_mul_of_nonneg_right (hdf_all q hq) (Finset.sum_nonneg fun p2 hp2 => Finset.sum_nonneg fun p3 hp3 =>
                  ChenMidRange.SwitchedRows.profile_nonneg hx
                    (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp hq).2.1.pos (Finset.mem_filter.mp hp2).2.1.pos) (Finset.mem_filter.mp hp3).2.pos) hhi)
            have hm1 := mul12_ceil_le (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
              (le_refl ((dropFacUB12 kzsw16 (4 * ql16) : ℝ) / (S12 : ℝ))) hHq_b
            have hm2 := mul12_ceil_le (by positivity) (Finset.sum_nonneg fun _ _ => by positivity) hm1 hSt_b
            have hm3 : ((dropFacUB12 kzsw16 (4 * ql16) : ℝ) / (S12 : ℝ)) * (∑ q ∈ Qs, (1 : ℝ) / (q : ℝ)) *
                  (∑ p2 ∈ St, (1 : ℝ) / (p2 : ℝ)) * ((sixLogxFullNat8 cS (4 * lo16 - cS) (4 * hi16) : ℝ) / (S8 : ℝ)) ≤
                (divCeil (divCeil (divCeil (dropFacUB12 kzsw16 (4 * ql16) * hQ12) S12 * hStrip12) S12 *
                  sixLogxFullNat8 cS (4 * lo16 - cS) (4 * hi16)) S8 : ℝ) / (S12 : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_right hm2 (by positivity : (0 : ℝ) ≤ (sixLogxFullNat8 cS (4 * lo16 - cS) (4 * hi16) : ℝ) / (S8 : ℝ))
              have hc := div_le_div_of_nonneg_right (divCeil_sound (a := divCeil (divCeil (dropFacUB12 kzsw16 (4 * ql16) * hQ12) S12 * hStrip12) S12 *
                  sixLogxFullNat8 cS (4 * lo16 - cS) (4 * hi16)) (b := S8) (by unfold S8; decide)) hS12.le
              exact hmul.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', hS8.ne'])).trans hc)
            have hstep := hdf_pull.trans (mul_le_mul_of_nonneg_left hst_sum (by positivity))
            have hfin := mul_le_mul_of_nonneg_left hm3 (by positivity : (0 : ℝ) ≤ (x : ℝ) / 6)
            linarith [show ((dropFacUB12 kzsw16 (4 * ql16) : ℝ) / (S12 : ℝ)) *
                ((∑ q ∈ Qs, (1 : ℝ) / (q : ℝ)) * (∑ p2 ∈ St, (1 : ℝ) / (p2 : ℝ)) * ((x : ℝ) / 6) *
                  ((sixLogxFullNat8 cS (4 * lo16 - cS) (4 * hi16) : ℝ) / (S8 : ℝ))) =
              ((x : ℝ) / 6) * (((dropFacUB12 kzsw16 (4 * ql16) : ℝ) / (S12 : ℝ)) * (∑ q ∈ Qs, (1 : ℝ) / (q : ℝ)) *
                (∑ p2 ∈ St, (1 : ℝ) / (p2 : ℝ)) * ((sixLogxFullNat8 cS (4 * lo16 - cS) (4 * hi16) : ℝ) / (S8 : ℝ))) by ring]

          have hpart3 : (3 / 4 : ℝ) * (∑ q ∈ primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16),
              dropFac (CellSpec.cut kzsw16) q *
                ∑ r ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                  ChenMidRange.profile x ((hi16 : ℝ) / 16) (q * r * r)) ≤
              ((x : ℝ) / 6) * ((divCeil (divCeil (dropFacUB12 kzsw16 (4 * ql16) * hQ12) S12 *
                divCeil (9 * hi16 * expUB64 (4 * ky16)) 64) S12 : ℝ) / (S12 : ℝ)) := by
            have hrep := medPair_repeat_sum_le (y := CellSpec.cut ky16) hx (by omega) hhi (primeLogBand ((ql16 : ℝ) / 16) ((qr16 : ℝ) / 16))
              (fun q hq => ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1⟩)
              (by positivity) hdf_all hHq_b
            have hy_inv : 1 / (CellSpec.cut ky16 : ℝ) ≤ 2 * ((expUB64 (4 * ky16) : ℝ) / (S12 : ℝ)) := by
              have hfl : Real.exp ((ky16 : ℝ) / 16) - 1 < (CellSpec.cut ky16 : ℝ) := by
                unfold CellSpec.cut; linarith [Nat.lt_floor_add_one (Real.exp ((ky16 : ℝ) / 16))]
              have hyR : (24154952 : ℝ) ≤ (CellSpec.cut ky16 : ℝ) := by exact_mod_cast hy24
              have hinv1 : 1 / (CellSpec.cut ky16 : ℝ) ≤ 2 * Real.exp (-(ky16 : ℝ) / 16) := by
                rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.exp_pos _)]; linarith
              have he := expUB64_sound (4 * ky16)
              have harg : -((4 * ky16 : ℕ) : ℝ) / 64 = -(ky16 : ℝ) / 16 := by push_cast; ring
              rw [harg] at he
              exact hinv1.trans (mul_le_mul_of_nonneg_left he (by norm_num))
            have hfac : (9 / 8 : ℝ) * ((hi16 : ℝ) / 16) * (1 / (CellSpec.cut ky16 : ℝ)) ≤
                (divCeil (9 * hi16 * expUB64 (4 * ky16)) 64 : ℝ) / (S12 : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hy_inv (by positivity : (0 : ℝ) ≤ (9 / 8 : ℝ) * ((hi16 : ℝ) / 16))
              have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 9 * hi16 * expUB64 (4 * ky16)) (b := 64) (by decide)) hS12.le
              exact h1.trans ((le_of_eq (by push_cast; ring)).trans hc)
            have hm1 := mul12_ceil_le (by positivity) (by positivity) (le_refl ((dropFacUB12 kzsw16 (4 * ql16) : ℝ) / (S12 : ℝ))) (le_refl ((hQ12 : ℝ) / (S12 : ℝ)))
            have hm2 := mul12_ceil_le (by positivity) (by positivity) hm1 hfac
            refine hrep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have hrew : (9 / 8 : ℝ) * ((dropFacUB12 kzsw16 (4 * ql16) : ℝ) / (S12 : ℝ)) * ((hQ12 : ℝ) / (S12 : ℝ)) *
                  ((hi16 : ℝ) / 16) / (CellSpec.cut ky16 : ℝ) =
                (((dropFacUB12 kzsw16 (4 * ql16) : ℝ) / (S12 : ℝ)) * ((hQ12 : ℝ) / (S12 : ℝ))) *
                  ((9 / 8 : ℝ) * ((hi16 : ℝ) / 16) * (1 / (CellSpec.cut ky16 : ℝ))) := by ring
            rw [hrew]; exact hm2
          refine hmp.trans (mul_le_mul_of_nonneg_left ?_ hR_nn)
          conv_rhs => simp only [Nat.cast_add, add_div, mul_add]
          exact add_le_add (add_le_add hpart1 hpart2) hpart3
  · rw [show (!(decide (72 ≤ ql16 ∧ ql16 < qr16 ∧ 272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧
        4 * ky16 < 2 * (hi16 - ql16) ∧ 4 * qr16 + 4 * ky16 + 1024 ≤ 4 * lo16 ∧ 4 * hi16 ≤ 294400))) = true by simp [hcond],
      ite_eq_left rfl] at heval
    simp at heval
private theorem evalS0OffLoop_sound (H : ChenMidRange.GRH) {x lo64 hi64 p1A p1B : ℕ}
    (hx : 1 < x) (hlo : (lo64 : ℝ) / 64 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi64 : ℝ) / 64)
    (hp1 : p1A < p1B) (hhi_pos : 0 < hi64) :
    ∀ (segs : List (ℕ × ℕ)) (val : ℕ),
      (∀ s ∈ segs, 1088 ≤ s.1 ∧ s.1 < s.2 ∧ 4 * s.2 ≤ 2 ^ 25) →
      evalS0OffLoop lo64 hi64 p1A p1B segs = some val →
      ∀ p1 ∈ (Finset.Ioc (cut256 (4 * p1A)) (cut256 (4 * p1B))).filter Nat.Prime,
        (segs.map fun (c, d) =>
          ∑ p2 ∈ (Finset.Ioc (cut256 (4 * c)) (cut256 (4 * d))).filter Nat.Prime,
            ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
              ChenMidRange.profile x ((hi64 : ℝ) / 64) (p1 * p2 * p3)).sum ≤
        ((1 : ℝ) / (p1 : ℝ)) * ((x : ℝ) / 6) * ((val : ℝ) / (S12 : ℝ)) := by
  intro segs
  induction segs with
  | nil =>
    intro val _ h _ _
    unfold evalS0OffLoop at h; rw [← Option.some.inj h]; simp
  | cons s rest ih =>
    rcases s with ⟨p2A, p2B⟩
    intro val hall heval p1 hp1m
    obtain ⟨h1024, hlt2, hcap2⟩ := hall (p2A, p2B) List.mem_cons_self
    unfold evalS0OffLoop at heval
    cases htl : evalS0OffLoop lo64 hi64 p1A p1B rest with
    | none => simp [htl] at heval
    | some tlVal =>
      simp only [htl] at heval
      have hcap_seg : 4 * p2B ≤ 2 ^ 25 * max 1 (4 * p2A) :=
        hcap2.trans (Nat.le_mul_of_pos_right _ (by omega))
      have hrest := ih tlVal (fun t ht => hall t (List.mem_cons_of_mem _ ht)) htl p1 hp1m
      simp only [List.map_cons, List.sum_cons]
      by_cases hskip : hi64 ≤ p1A + 2 * p2A
      · rw [ite_eq_left hskip] at heval
        have hv := (Option.some.inj heval).symm; subst hv
        have h1 := box_ordered_six_sound H hx hlo hhi h1024 hlt2 hp1 hhi_pos hcap_seg
          (show recipPrimeUB12 (4 * p2A) (4 * p2B) = some (densityRH_UB12 (4 * p2A) (4 * p2B)) by
            unfold recipPrimeUB12; rw [ite_eq_right (by omega), ite_eq_left (by omega)]) p1 hp1m
        rw [ite_eq_left hskip] at h1; simp only [Nat.cast_zero, zero_div, mul_zero] at h1
        linarith
      · rw [ite_eq_right hskip] at heval
        cases hrP : recipPrimeUB12 (4 * p2A) (4 * p2B) with
        | none => simp [hrP] at heval
        | some rP12 =>
          simp only [hrP] at heval
          have hv := (Option.some.inj heval).symm; subst hv
          have h1 := box_ordered_six_sound H hx hlo hhi h1024 hlt2 hp1 hhi_pos hcap_seg hrP p1 hp1m
          rw [ite_eq_right hskip] at h1
          rw [Nat.cast_add, add_div, mul_add]
          exact add_le_add (by simpa only [mul_div_assoc] using h1) hrest
private theorem evalS0OuterLoop_sound (H : ChenMidRange.GRH) {x lo64 hi64 : ℕ}
    (hx : 1 < x) (hlo : (lo64 : ℝ) / 64 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi64 : ℝ) / 64)
    (hhi_pos : 0 < hi64) :
    ∀ (segs : List (ℕ × ℕ)) (val : ℕ),
      (∀ s ∈ segs, 1088 ≤ s.1 ∧ s.1 < s.2 ∧ 4 * s.2 ≤ 2 ^ 25) →
      evalS0OuterLoop lo64 hi64 segs = some val →
      upperTriLoop (fun p1 p2 =>
        ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
          ChenMidRange.profile x ((hi64 : ℝ) / 64) (p1 * p2 * p3)) segs ≤
        ((x : ℝ) / 6) * ((val : ℝ) / (S12 : ℝ)) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  intro segs
  induction segs with
  | nil =>
    intro val _ h
    unfold evalS0OuterLoop at h; rw [← Option.some.inj h]; simp [upperTriLoop]
  | cons s rest ih =>
    rcases s with ⟨p1A, p1B⟩
    intro val hall heval
    obtain ⟨h1088, hlt1, hcap1⟩ := hall (p1A, p1B) List.mem_cons_self
    unfold evalS0OuterLoop at heval
    cases htl : evalS0OuterLoop lo64 hi64 rest with
    | none => simp [htl] at heval
    | some tlVal =>
      cases hr1 : recipPrimeUB12 (4 * p1A) (4 * p1B) with
      | none => simp [htl, hr1] at heval
      | some r1_12 =>
        cases hoff : evalS0OffLoop lo64 hi64 p1A p1B rest with
        | none => simp [htl, hr1, hoff] at heval
        | some off12 =>
          simp only [htl, hr1, hoff] at heval
          have hv := (Option.some.inj heval).symm; subst hv
          set Sa := (Finset.Ioc (cut256 (4 * p1A)) (cut256 (4 * p1B))).filter Nat.Prime
          have hr1_b := recipPrimeUB12_sound H (hcap1.trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))) hr1
          have hdiag : (∑ p1 ∈ Sa, ∑ p2 ∈ Sa, if p1 < p2 then
                ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime, ChenMidRange.profile x ((hi64 : ℝ) / 64) (p1 * p2 * p3)
                else 0) ≤
              ((x : ℝ) / 6) * (((if hi64 ≤ 3 * p1A then 0
                else divCeil (divCeil (r1_12 * r1_12) S12 * sixLogxBoxNat8 p1A p1B (2 * p1B) lo64 hi64 (hi64 - 2 * p1A)) (2 * S8) : ℕ) : ℝ) / (S12 : ℝ)) := by
            by_cases hskip : hi64 ≤ 3 * p1A
            · rw [ite_eq_left hskip, Nat.cast_zero, zero_div, mul_zero]
              refine le_of_eq (Finset.sum_eq_zero fun p1 hp1 => Finset.sum_eq_zero fun p2 hp2 => ?_)
              split_ifs with h12
              · have h1l := log_mem_Ioc_cut256 (Finset.mem_filter.mp hp1).1
                have h2l := log_mem_Ioc_cut256 (Finset.mem_filter.mp hp2).1
                rw [log_cut256_4_eq, log_cut256_4_eq] at h1l h2l
                have hpr1 := (Finset.mem_filter.mp hp1).2
                have hpr2 := (Finset.mem_filter.mp hp2).2
                have hgt : x < p1 * p2 * p2 := by
                  have hpos : 0 < p1 * p2 * p2 := Nat.mul_pos (Nat.mul_pos hpr1.pos hpr2.pos) hpr2.pos
                  have hlog_gt : Real.log (x : ℝ) < Real.log ((p1 * p2 * p2 : ℕ) : ℝ) := by
                    rw [Nat.cast_mul, Nat.cast_mul,
                      Real.log_mul (mul_ne_zero (by exact_mod_cast hpr1.pos.ne') (by exact_mod_cast hpr2.pos.ne'))
                        (by exact_mod_cast hpr2.pos.ne'),
                      Real.log_mul (by exact_mod_cast hpr1.pos.ne') (by exact_mod_cast hpr2.pos.ne')]
                    have : (hi64 : ℝ) ≤ 3 * (p1A : ℝ) := by exact_mod_cast hskip
                    linarith
                  exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hpos)).mp hlog_gt
                have hle : x / (p1 * p2) ≤ p2 := by
                  by_contra hlt; push Not at hlt
                  have h1 : p1 * p2 * (p2 + 1) ≤ p1 * p2 * (x / (p1 * p2)) := Nat.mul_le_mul_left _ hlt
                  have h2 := Nat.mul_div_le x (p1 * p2)
                  nlinarith
                have hemp : Finset.Ioc p2 (x / (p1 * p2)) = ∅ := Finset.Ioc_eq_empty (by omega)
                rw [hemp, Finset.filter_empty, Finset.sum_empty]
              · rfl
            · rw [ite_eq_right hskip]
              have hw_b := sixLogxBoxNat8_sound (rLo64 := p1A) (rHi64 := p1B) (cHi64 := 2 * p1B)
                (lo64 := lo64) (hi64 := hi64) (uHi64 := hi64 - 2 * p1A) (by omega) hlt1.le hhi_pos (by omega)
              have hp16R : (1024 : ℝ) ≤ (p1A : ℝ) := by exact_mod_cast (show 1024 ≤ p1A by omega)
              have hsame := same_bin_triple_sum_six_le (x := x) (hi := (hi64 : ℝ) / 64)
                (W_six := (sixLogxBoxNat8 p1A p1B (2 * p1B) lo64 hi64 (hi64 - 2 * p1A) : ℝ) / (S8 : ℝ))
                (by omega) (by positivity) Sa fun p1 hp1 p2 hp2 _ hlt => by
                  have h1l := log_mem_Ioc_cut256 (Finset.mem_filter.mp hp1).1
                  have h2l := log_mem_Ioc_cut256 (Finset.mem_filter.mp hp2).1
                  rw [log_cut256_4_eq, log_cut256_4_eq] at h1l h2l
                  have hbox := sum_profile_Ioc_six_le H (x := x) (q := p1) (p2 := p2)
                    (r_lo := (p1A : ℝ) / 64) (r_hi := (p1B : ℝ) / 64) (c_hi := ((2 * p1B : ℕ) : ℝ) / 64)
                    (lo := (lo64 : ℝ) / 64) (hi := (hi64 : ℝ) / 64) (u_hi_box := ((hi64 - 2 * p1A : ℕ) : ℝ) / 64)
                    hx (Finset.mem_filter.mp hp1).2.pos (Finset.mem_filter.mp hp2).2.pos hlo hhi
                    (by linarith)
                    h2l.1.le h2l.2
                    (by push_cast; linarith)
                    (by rw [Nat.cast_sub (by omega : 2 * p1A ≤ hi64)]; push_cast; linarith) hlt
                  exact hbox.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw_b (by norm_num)) (by positivity))
              have hsq := mul12_ceil_le (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity) hr1_b hr1_b
              have hc := div_le_div_of_nonneg_right (divCeil_sound (a := divCeil (r1_12 * r1_12) S12 * sixLogxBoxNat8 p1A p1B (2 * p1B) lo64 hi64 (hi64 - 2 * p1A)) (b := 2 * S8) (by unfold S8; decide)) hS12.le
              have hm : (1 / 2 : ℝ) * (∑ p1 ∈ Sa, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ Sa, (1 : ℝ) / (p2 : ℝ)) *
                    ((sixLogxBoxNat8 p1A p1B (2 * p1B) lo64 hi64 (hi64 - 2 * p1A) : ℝ) / (S8 : ℝ)) ≤
                  (divCeil (divCeil (r1_12 * r1_12) S12 * sixLogxBoxNat8 p1A p1B (2 * p1B) lo64 hi64 (hi64 - 2 * p1A)) (2 * S8) : ℝ) / (S12 : ℝ) := by
                have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by positivity : (0 : ℝ) ≤ (sixLogxBoxNat8 p1A p1B (2 * p1B) lo64 hi64 (hi64 - 2 * p1A) : ℝ) / (S8 : ℝ))
                exact (le_of_eq (by ring)).trans (h1.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', hS8.ne'])).trans hc))
              refine hsame.trans ?_
              have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (x : ℝ) / 6)
              linarith [show (1 / 2 : ℝ) * (∑ q ∈ Sa, (1 : ℝ) / (q : ℝ)) * (∑ p2 ∈ Sa, (1 : ℝ) / (p2 : ℝ)) *
                  ((x : ℝ) / 6) * ((sixLogxBoxNat8 p1A p1B (2 * p1B) lo64 hi64 (hi64 - 2 * p1A) : ℝ) / (S8 : ℝ)) =
                ((x : ℝ) / 6) * ((1 / 2 : ℝ) * (∑ q ∈ Sa, (1 : ℝ) / (q : ℝ)) * (∑ p2 ∈ Sa, (1 : ℝ) / (p2 : ℝ)) *
                  ((sixLogxBoxNat8 p1A p1B (2 * p1B) lo64 hi64 (hi64 - 2 * p1A) : ℝ) / (S8 : ℝ))) by ring]
          have hoff_b := evalS0OffLoop_sound H hx hlo hhi hlt1 hhi_pos rest off12 (fun t ht => hall t (List.mem_cons_of_mem _ ht)) hoff
          have hcross_eq : (rest.map fun (c, d) =>
                ∑ p1 ∈ Sa, ∑ p2 ∈ (Finset.Ioc (cut256 (4 * c)) (cut256 (4 * d))).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi64 : ℝ) / 64) (p1 * p2 * p3)).sum =
              ∑ p1 ∈ Sa, (rest.map fun (c, d) =>
                ∑ p2 ∈ (Finset.Ioc (cut256 (4 * c)) (cut256 (4 * d))).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi64 : ℝ) / 64) (p1 * p2 * p3)).sum := by
            clear hoff_b htl hoff hall ih
            induction rest with
            | nil => simp
            | cons h t ih2 =>
              rcases h with ⟨c, d⟩
              simp only [List.map_cons, List.sum_cons]
              rw [ih2, Finset.sum_add_distrib]
          have hcross : (rest.map fun (c, d) =>
                ∑ p1 ∈ Sa, ∑ p2 ∈ (Finset.Ioc (cut256 (4 * c)) (cut256 (4 * d))).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi64 : ℝ) / 64) (p1 * p2 * p3)).sum ≤
              ((x : ℝ) / 6) * ((divCeil (r1_12 * off12) S12 : ℝ) / (S12 : ℝ)) := by
            rw [hcross_eq]
            have h1 : (∑ p1 ∈ Sa, (1 : ℝ) / (p1 : ℝ) * (((x : ℝ) / 6) * ((off12 : ℝ) / (S12 : ℝ)))) =
                (∑ p1 ∈ Sa, (1 : ℝ) / (p1 : ℝ)) * (((x : ℝ) / 6) * ((off12 : ℝ) / (S12 : ℝ))) :=
              (Finset.sum_mul _ _ _).symm
            have hsum_le : (∑ p1 ∈ Sa, (rest.map fun (c, d) =>
                  ∑ p2 ∈ (Finset.Ioc (cut256 (4 * c)) (cut256 (4 * d))).filter Nat.Prime,
                    ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                      ChenMidRange.profile x ((hi64 : ℝ) / 64) (p1 * p2 * p3)).sum) ≤
                (∑ p1 ∈ Sa, (1 : ℝ) / (p1 : ℝ)) * (((x : ℝ) / 6) * ((off12 : ℝ) / (S12 : ℝ))) :=
              (Finset.sum_le_sum fun p1 hp1 => (hoff_b p1 hp1).trans_eq (by ring)).trans_eq h1
            have h2 := mul12_ceil_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity) hr1_b (le_refl ((off12 : ℝ) / (S12 : ℝ)))
            have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (x : ℝ) / 6)
            linarith [show (∑ p1 ∈ Sa, (1 : ℝ) / (p1 : ℝ)) * (((x : ℝ) / 6) * ((off12 : ℝ) / (S12 : ℝ))) =
              ((x : ℝ) / 6) * ((∑ p1 ∈ Sa, (1 : ℝ) / (p1 : ℝ)) * ((off12 : ℝ) / (S12 : ℝ))) by ring]
          have htail := ih tlVal (fun t ht => hall t (List.mem_cons_of_mem _ ht)) htl
          simp only [upperTriLoop]
          conv_rhs => simp only [Nat.cast_add, add_div, mul_add]
          linarith
theorem evalSwZeroPrinNat12_sound (H : ChenMidRange.GRH)
    {x kzsw16 ky16 lo16 hi16 d256 w256 u256 n0 val : ℕ}
    (hx : 1 < x) (hlo : (lo16 : ℝ) / 16 ≤ Real.log (x : ℝ)) (hhi : Real.log (x : ℝ) ≤ (hi16 : ℝ) / 16)
    (hD : 0 < d256) (hW : 0 < w256) (hU : 0 < u256)
    (hz_y : 16 * kzsw16 + d256 < 16 * ky16)
    (heval : evalSwZeroPrinNat12 ky16 lo16 hi16 d256 u256 n0 = some val)
    (passes : List ℕ → ℕ → Bool) :
    let R := stoppedRow passes true (CellSpec.cut kzsw16)
    let fams := if 3 * ((ky16 : ℝ) / 16) < (hi16 : ℝ) / 16
      then makeZeroMedPair ((ky16 : ℝ) / 16) ((hi16 : ℝ) / 16) ((d256 : ℝ) / 256) ((w256 : ℝ) / 256) ((u256 : ℝ) / 256)
      else []
    (fams.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * famPrincipal x ((hi16 : ℝ) / 16) F d).sum ≤
      R.mass * (((x : ℝ) / 6) * ((val : ℝ) / (S12 : ℝ))) := by
  intro R fams
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hS8 : (0 : ℝ) < (S8 : ℝ) := by unfold S8; norm_num
  have hR_nn : 0 ≤ R.mass := stoppedRow_true_mass_nonneg passes (CellSpec.cut kzsw16)
  unfold evalSwZeroPrinNat12 at heval; dsimp only at heval
  by_cases h3y : 3 * ky16 < hi16
  · have h3yR : 3 * ((ky16 : ℝ) / 16) < (hi16 : ℝ) / 16 := by
      have : (3 * ky16 : ℝ) < (hi16 : ℝ) := by exact_mod_cast h3y
      linarith
    have hlo_hi : lo16 ≤ hi16 := by
      have : (lo16 : ℝ) ≤ (hi16 : ℝ) := by linarith
      exact_mod_cast this
    rw [show (!(decide (3 * ky16 < hi16))) = false by rw [decide_eq_true h3y]; rfl, ite_eq_right (by decide)] at heval
    dsimp only [fams]; rw [ite_eq_left h3yR]
    set u64 := divCeil u256 4
    set cStrip64 := 4 * (hi16 - ky16) + u64
    by_cases hcond : 272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧ cStrip64 + 1024 ≤ 4 * lo16 ∧
        16 * hi16 - 32 * ky16 + u256 ≤ 2000000 ∧ 4 * hi16 ≤ 294400
    · rw [show (!(decide (272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧ cStrip64 + 1024 ≤ 4 * lo16 ∧
          16 * hi16 - 32 * ky16 + u256 ≤ 2000000 ∧ 4 * hi16 ≤ 294400))) = false by simp [hcond],
        ite_eq_right (by decide)] at heval
      set g := makeGrid64 (4 * ky16) (2 * (hi16 - ky16)) n0 false
      cases hs0 : evalS0OuterLoop (4 * lo16) (4 * hi16) (List.zipWith Prod.mk g g.tail) with
      | none => simp [hs0] at heval
      | some s0_12 =>
        cases hhSt : recipPrimeUB12 (16 * ky16 - d256) (16 * ky16) with
        | none => simp [hs0, hhSt] at heval
        | some hStrip12 =>
          cases hhPe : recipPrimeUB12 (16 * ky16 - d256) (16 * hi16 - 32 * ky16 + u256) with
          | none => simp [hs0, hhSt, hhPe] at heval
          | some hPeff12 =>
            simp only [hs0, hhSt, hhPe] at heval
            have hv := (Option.some.inj heval).symm; subst hv
            obtain ⟨hky272, hst4352, hcSt, hpe_cap, hhi_cap⟩ := hcond
            have hy24 := SwitchedPrincipalBridgeProto.cut_ge_24M hky272
            have hyl_lo : Real.log (CellSpec.cut ky16 : ℝ) ≤ (ky16 : ℝ) / 16 :=
              (SwitchedPrincipalBridgeProto.cut_log_bounds (by omega)).2
            have hyl_hi : (ky16 : ℝ) / 16 ≤ Real.log ((CellSpec.cut ky16 + 1 : ℕ) : ℝ) := by
              have hlt : Real.exp ((ky16 : ℝ) / 16) < ((CellSpec.cut ky16 + 1 : ℕ) : ℝ) := by
                unfold CellSpec.cut; push_cast; exact Nat.lt_floor_add_one _
              exact ((Real.lt_log_iff_exp_lt (by positivity)).mpr hlt).le
            have hyl2 : Real.log 2 + (d256 : ℝ) / 256 < (ky16 : ℝ) / 16 := by
              have h1 : (17 : ℝ) ≤ ((16 * ky16 - d256 : ℕ) : ℝ) / 256 := by
                have : (4352 : ℝ) ≤ ((16 * ky16 - d256 : ℕ) : ℝ) := by exact_mod_cast hst4352
                linarith
              rw [Nat.cast_sub (by omega : d256 ≤ 16 * ky16)] at h1; push_cast at h1
              linarith [Real.log_two_lt_d9]
            have hz_y_real : Real.log (CellSpec.cut kzsw16 : ℝ) < (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 := by
              have hlog_z : Real.log (CellSpec.cut kzsw16 : ℝ) ≤ (kzsw16 : ℝ) / 16 := by
                by_cases hz0 : CellSpec.cut kzsw16 = 0
                · rw [hz0, Nat.cast_zero, Real.log_zero]; positivity
                · exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hz0)).mpr
                    (by unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le)
              have hltR : (16 * kzsw16 + d256 : ℝ) < 16 * (ky16 : ℝ) := by exact_mod_cast hz_y
              linarith
            have hzmp := makeZeroMedPair_principal_le (x := x) (y := CellSpec.cut ky16) (z_cut := CellSpec.cut kzsw16)
              (b := (hi16 : ℝ) / 16) (yl := (ky16 : ℝ) / 16) (Delta := (d256 : ℝ) / 256)
              (W_cap := (w256 : ℝ) / 256) (U := (u256 : ℝ) / 256)
              hx hhi (by omega) hyl_lo hyl_hi (by positivity) (by positivity) (by positivity)
              hyl2 h3yR hz_y_real passes
            dsimp only at hzmp
            have hlo64 : ((4 * lo16 : ℕ) : ℝ) / 64 ≤ Real.log (x : ℝ) := by push_cast; linarith
            have hhi64 : Real.log (x : ℝ) ≤ ((4 * hi16 : ℕ) : ℝ) / 64 := by push_cast; linarith
            have hhi_eq : ((4 * hi16 : ℕ) : ℝ) / 64 = (hi16 : ℝ) / 16 := by push_cast; ring

            have hpart1 : (∑ p1 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                ∑ p2 ∈ (Finset.Ioc p1 x).filter Nat.Prime,
                  ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                    ChenMidRange.profile x ((hi16 : ℝ) / 16) (p1 * p2 * p3)) ≤
                ((x : ℝ) / 6) * ((s0_12 : ℝ) / (S12 : ℝ)) := by
              obtain ⟨pTl, hpEq, hpNe, hpLast, hpPw, hpMem, _⟩ :=
                makeGrid64_valid (a64 := 4 * ky16) (b64 := 2 * (hi16 - ky16)) (n := n0) (alignBelow1088 := false) (by omega)
                  (fun h => by simp at h) (fun h => by simp at h)
              have hseg_ok : ∀ s ∈ List.zipWith Prod.mk (4 * ky16 :: pTl) pTl, 1088 ≤ s.1 ∧ s.1 < s.2 ∧ 4 * s.2 ≤ 2 ^ 25 := by
                intro s hs
                obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hs
                simp only [List.length_zipWith, List.length_cons] at hi
                have hi1 : i < (4 * ky16 :: pTl).length := by simp; omega
                have hi2 : i < pTl.length := by omega
                rw [List.getElem_zipWith] at heq
                have h1 := hpMem _ (List.getElem_mem hi1)
                have h2 := hpMem _ (List.mem_cons_of_mem _ (List.getElem_mem hi2))
                have hlt_i : (4 * ky16 :: pTl)[i]'hi1 < (4 * ky16 :: pTl)[i + 1]'(by simp; omega) :=
                  List.pairwise_iff_getElem.mp hpPw i (i + 1) hi1 (by simp; omega) (by omega)
                rw [← heq]; simp only [List.getElem_cons_succ] at hlt_i
                exact ⟨by omega, hlt_i, by omega⟩
              have htail_eq : g.tail = pTl := by dsimp [g]; rw [hpEq]; rfl
              rw [htail_eq, show g = 4 * ky16 :: pTl from hpEq] at hs0
              have hout := evalS0OuterLoop_sound H hx hlo64 hhi64 (by omega) _ s0_12 hseg_ok hs0
              have hpart := finset_upper_tri_partition_sum
                (fun p1 p2 => ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                  ChenMidRange.profile x ((4 * hi16 : ℕ) / 64) (p1 * p2 * p3)) pTl (4 * ky16) hpNe hpPw
              rw [← hpart, hpLast, hhi_eq] at hout
              have hcut_y : cut256 (4 * (4 * ky16)) = CellSpec.cut ky16 := by
                have : 4 * (4 * ky16) = 16 * ky16 := by omega
                rw [this, cut256_mul16]
              rw [hcut_y] at hout
              set Sbox := (Finset.Ioc (CellSpec.cut ky16) (cut256 (4 * (2 * (hi16 - ky16))))).filter Nat.Prime
              refine le_trans ?_ hout
              have hrew : (∑ p1 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                  ∑ p2 ∈ (Finset.Ioc p1 x).filter Nat.Prime,
                    ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                      ChenMidRange.profile x ((hi16 : ℝ) / 16) (p1 * p2 * p3)) =
                ∑ p1 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                  ∑ p2 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                    if p1 < p2 then
                      ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                        ChenMidRange.profile x ((hi16 : ℝ) / 16) (p1 * p2 * p3)
                    else 0 := by
                refine Finset.sum_congr rfl fun p1 hp1 => ?_
                have hp1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
                rw [← Finset.sum_filter]
                congr 1; ext p2; simp only [Finset.mem_filter, Finset.mem_Ioc]
                constructor
                · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨hp1I.1.trans h1, h2⟩, hp⟩, h1⟩
                · rintro ⟨⟨⟨_, h2⟩, hp⟩, h1⟩; exact ⟨⟨h1, h2⟩, hp⟩
              rw [hrew]
              have hbox_le : ∀ p1 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                  ∀ p2 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                  (if p1 < p2 then ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                      ChenMidRange.profile x ((hi16 : ℝ) / 16) (p1 * p2 * p3) else 0) ≠ 0 →
                  p1 ∈ Sbox ∧ p2 ∈ Sbox := by
                intro p1 hp1 p2 hp2 hne0
                have h12 : p1 < p2 := by by_contra h; rw [ite_eq_right h] at hne0; exact hne0 rfl
                rw [ite_eq_left h12] at hne0
                have hlt3 : p2 < x / (p1 * p2) := by
                  by_contra h; rw [Finset.Ioc_eq_empty h, Finset.filter_empty, Finset.sum_empty] at hne0; exact hne0 rfl
                have hle_x : p1 * p2 * p2 ≤ x :=
                  (Nat.mul_le_mul_left _ hlt3.le).trans (Nat.mul_div_le x (p1 * p2))
                have hp1m := Finset.mem_filter.mp hp1
                have hp2m := Finset.mem_filter.mp hp2
                have hp1I := Finset.mem_Ioc.mp hp1m.1
                have hp2I := Finset.mem_Ioc.mp hp2m.1
                have hlog_p1 : (ky16 : ℝ) / 16 < Real.log (p1 : ℝ) := by
                  have h1 : Real.exp ((ky16 : ℝ) / 16) < (p1 : ℝ) := by
                    have hfl := Nat.lt_floor_add_one (Real.exp ((ky16 : ℝ) / 16))
                    have hle : (CellSpec.cut ky16 : ℝ) + 1 ≤ (p1 : ℝ) := by exact_mod_cast hp1I.1
                    unfold CellSpec.cut at hle; linarith
                  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hp1m.2.pos)).mpr h1
                have hlog_sum : Real.log (p1 : ℝ) + 2 * Real.log (p2 : ℝ) ≤ (hi16 : ℝ) / 16 := by
                  have hppp_pos : (0 : ℝ) < ((p1 * p2 * p2 : ℕ) : ℝ) := by
                    exact_mod_cast Nat.mul_pos (Nat.mul_pos hp1m.2.pos hp2m.2.pos) hp2m.2.pos
                  have h1 := (Real.log_le_log hppp_pos (by exact_mod_cast hle_x : ((p1 * p2 * p2 : ℕ) : ℝ) ≤ (x : ℝ))).trans hhi
                  rw [Nat.cast_mul, Nat.cast_mul,
                    Real.log_mul (mul_ne_zero (by exact_mod_cast hp1m.2.pos.ne') (by exact_mod_cast hp2m.2.pos.ne'))
                      (by exact_mod_cast hp2m.2.pos.ne'),
                    Real.log_mul (by exact_mod_cast hp1m.2.pos.ne') (by exact_mod_cast hp2m.2.pos.ne')] at h1
                  linarith
                have hlog_p2 : Real.log (p2 : ℝ) ≤ ((4 * (2 * (hi16 - ky16)) : ℕ) : ℝ) / 256 := by
                  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : ky16 ≤ hi16)]; push_cast; linarith
                have hp2_B : p2 ≤ cut256 (4 * (2 * (hi16 - ky16))) :=
                  Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hp2m.2.pos)).mp hlog_p2)
                exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp1I.1, h12.le.trans hp2_B⟩, hp1m.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp2I.1, hp2_B⟩, hp2m.2⟩⟩
              have hinner_sub : ∀ p1 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                  (∑ p2 ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                    if p1 < p2 then ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                        ChenMidRange.profile x ((hi16 : ℝ) / 16) (p1 * p2 * p3) else 0) ≤
                  ∑ p2 ∈ Sbox, if p1 < p2 then ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                      ChenMidRange.profile x ((hi16 : ℝ) / 16) (p1 * p2 * p3) else 0 := fun p1 hp1 => by
                refine finset_sum_le_of_ne_zero (fun p2 hp2 => by
                  split_ifs
                  · exact Finset.sum_nonneg fun p3 hp3 => ChenMidRange.SwitchedRows.profile_nonneg hx
                      (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp hp1).2.pos (Finset.mem_filter.mp hp2).2.pos) (Finset.mem_filter.mp hp3).2.pos) hhi
                  · exact le_rfl) fun p2 hp2 hne2 => (hbox_le p1 hp1 p2 hp2 hne2).2
              have hS_nn : ∀ p1 ∈ Sbox,
                  0 ≤ ∑ p2 ∈ Sbox, if p1 < p2 then ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                      ChenMidRange.profile x ((hi16 : ℝ) / 16) (p1 * p2 * p3) else 0 := fun p1 hp1 =>
                Finset.sum_nonneg fun p2 hp2 => by
                  split_ifs
                  · exact Finset.sum_nonneg fun p3 hp3 => ChenMidRange.SwitchedRows.profile_nonneg hx
                      (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp hp1).2.pos (Finset.mem_filter.mp hp2).2.pos) (Finset.mem_filter.mp hp3).2.pos) hhi
                  · exact le_rfl
              refine (Finset.sum_le_sum fun p1 hp1 => hinner_sub p1 hp1).trans ?_
              refine finset_sum_le_of_ne_zero hS_nn fun p1 hp1 hne1 => ?_
              have hne_ex : ∃ p2 ∈ Sbox,
                  (if p1 < p2 then ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime,
                      ChenMidRange.profile x ((hi16 : ℝ) / 16) (p1 * p2 * p3) else 0) ≠ 0 := by
                by_contra hall; push Not at hall; exact hne1 (Finset.sum_eq_zero hall)
              obtain ⟨p2w, hp2w, hne2⟩ := hne_ex
              have hp2w_x : p2w ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime := by
                have h12 : p1 < p2w := by by_contra h; rw [ite_eq_right h] at hne2; exact hne2 rfl
                rw [ite_eq_left h12] at hne2
                have hlt3 : p2w < x / (p1 * p2w) := by
                  by_contra h; rw [Finset.Ioc_eq_empty h, Finset.filter_empty, Finset.sum_empty] at hne2; exact hne2 rfl
                have hle_x : p1 * p2w * p2w ≤ x :=
                  (Nat.mul_le_mul_left _ hlt3.le).trans (Nat.mul_div_le x (p1 * p2w))
                have hp1m := Finset.mem_filter.mp hp1
                have hp2m := Finset.mem_filter.mp hp2w
                have hp2w_le_x : p2w ≤ x := by
                  calc p2w = 1 * 1 * p2w := by ring
                    _ ≤ p1 * p2w * p2w := Nat.mul_le_mul_right p2w (Nat.mul_le_mul hp1m.2.pos hp2m.2.pos)
                    _ ≤ x := hle_x
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp2m.1).1, hp2w_le_x⟩, hp2m.2⟩
              exact (hbox_le p1 hp1 p2w hp2w_x hne2).1

            have hpart2 : (3 / 2 : ℝ) * (∑ p1 ∈ (Finset.Icc (2 : ℕ) (Nat.floor (Real.exp ((ky16 : ℝ) / 16)))).filter (fun (p : ℕ) =>
                    p.Prime ∧ (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (ky16 : ℝ) / 16),
                  ∑ p2 ∈ ((Finset.Icc (2 : ℕ) (Nat.floor (Real.exp ((hi16 : ℝ) / 16 - 2 * ((ky16 : ℝ) / 16) + (u256 : ℝ) / 256)))).filter Nat.Prime).filter
                      (fun (p : ℕ) => (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 < Real.log (p : ℝ)),
                    ∑ p3 ∈ (Finset.Icc 2 (x / (p1 * p2))).filter Nat.Prime,
                      ChenMidRange.profile x ((hi16 : ℝ) / 16) (p1 * p2 * p3)) ≤
                ((x : ℝ) / 6) *
                  ((divCeil (3 * divCeil (hStrip12 * hPeff12) S12 *
                    sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16)) (2 * S8) : ℝ) / (S12 : ℝ)) := by
              set St := (Finset.Icc (2 : ℕ) (Nat.floor (Real.exp ((ky16 : ℝ) / 16)))).filter (fun (p : ℕ) =>
                  p.Prime ∧ (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (ky16 : ℝ) / 16)
              set Pe := ((Finset.Icc (2 : ℕ) (Nat.floor (Real.exp ((hi16 : ℝ) / 16 - 2 * ((ky16 : ℝ) / 16) + (u256 : ℝ) / 256)))).filter Nat.Prime).filter
                  (fun (p : ℕ) => (ky16 : ℝ) / 16 - (d256 : ℝ) / 256 < Real.log (p : ℝ))
              have hSt_b : (∑ p1 ∈ St, (1 : ℝ) / (p1 : ℝ)) ≤ (hStrip12 : ℝ) / (S12 : ℝ) :=
                (Finset.sum_le_sum_of_subset_of_nonneg (strip_subset_cut256 (by omega)) fun _ _ _ => by positivity).trans
                  (recipPrimeUB12_sound H ((show 16 * ky16 ≤ 2 ^ 25 by omega).trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))) hhSt)
              have hPe_b : (∑ p2 ∈ Pe, (1 : ℝ) / (p2 : ℝ)) ≤ (hPeff12 : ℝ) / (S12 : ℝ) :=
                (Finset.sum_le_sum_of_subset_of_nonneg (peff_subset_cut256 (by omega) (by omega)) fun _ _ _ => by positivity).trans
                  (recipPrimeUB12_sound H ((show 16 * hi16 - 32 * ky16 + u256 ≤ 2 ^ 25 by omega).trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))) hhPe)
              have hw_b := sixLogxFullNat8_sound (cHi64 := cStrip64) (uMin64 := 4 * lo16 - cStrip64) (hi64 := 4 * hi16) (by omega) (by omega)
              have hu64_le : (u256 : ℝ) / 256 ≤ (u64 : ℝ) / 64 := by
                have hc := div_le_div_of_nonneg_right (divCeil_sound (a := u256) (b := 4) (by decide)) (by norm_num : (0 : ℝ) ≤ 64)
                exact (le_of_eq (by ring)).trans hc
              have hst_sum := strip_triple_sum_six_le (x := x) (hi := (hi16 : ℝ) / 16)
                (W_six := (sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16) : ℝ) / (S8 : ℝ)) St Pe fun p1 hp1 p2 hp2 => by
                  have hp1_m := Finset.mem_filter.mp hp1
                  have hp2_m := Finset.mem_filter.mp hp2
                  have hp2_log : Real.log (p2 : ℝ) ≤ (hi16 : ℝ) / 16 - 2 * ((ky16 : ℝ) / 16) + (u256 : ℝ) / 256 := by
                    have hle : (p2 : ℝ) ≤ Real.exp ((hi16 : ℝ) / 16 - 2 * ((ky16 : ℝ) / 16) + (u256 : ℝ) / 256) :=
                      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2_m.1).1).2 : (p2 : ℝ) ≤ _).trans (Nat.floor_le (Real.exp_pos _).le)
                    exact (Real.log_le_iff_le_exp (by exact_mod_cast (Finset.mem_filter.mp hp2_m.1).2.pos)).mpr hle
                  have hsf := sum_profile_full_six_le H (x := x) (q := p1) (p2 := p2)
                    (c_hi := (cStrip64 : ℝ) / 64) (u_min := ((4 * lo16 - cStrip64 : ℕ) : ℝ) / 64) (hi := ((4 * hi16 : ℕ) : ℝ) / 64)
                    hx hp1_m.2.1.pos (Finset.mem_filter.mp hp2_m.1).2.pos (hhi_eq ▸ hhi)
                    (by have h1024 : (1024 : ℝ) ≤ ((4 * lo16 - cStrip64 : ℕ) : ℝ) := by exact_mod_cast (show 1024 ≤ 4 * lo16 - cStrip64 by omega)
                        linarith)
                    (by dsimp [cStrip64]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : ky16 ≤ hi16)]; push_cast; linarith [hp1_m.2.2.2, hp2_log, hu64_le])
                    (by rw [Nat.cast_sub (by omega : cStrip64 ≤ 4 * lo16)]; dsimp only [cStrip64]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : ky16 ≤ hi16)]; push_cast; linarith [hp1_m.2.2.2, hp2_log, hu64_le])
                  have hsf2 := hsf.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw_b (by norm_num)) (by positivity))
                  rwa [hhi_eq] at hsf2
              have hm1 := mul12_ceil_le (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity) hSt_b hPe_b
              have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 3 * divCeil (hStrip12 * hPeff12) S12 * sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16)) (b := 2 * S8) (by unfold S8; decide)) hS12.le
              have hm2 : (3 / 2 : ℝ) * ((∑ p1 ∈ St, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ Pe, (1 : ℝ) / (p2 : ℝ))) *
                    ((sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16) : ℝ) / (S8 : ℝ)) ≤
                  (divCeil (3 * divCeil (hStrip12 * hPeff12) S12 * sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16)) (2 * S8) : ℝ) / (S12 : ℝ) := by
                have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 3 / 2)) (by positivity : (0 : ℝ) ≤ (sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16) : ℝ) / (S8 : ℝ))
                exact h1.trans ((le_of_eq (by push_cast; field_simp [hS12.ne', hS8.ne'])).trans hc)
              have hstep := mul_le_mul_of_nonneg_left hst_sum (by norm_num : (0 : ℝ) ≤ 3 / 2)
              have hfin := mul_le_mul_of_nonneg_left hm2 (by positivity : (0 : ℝ) ≤ (x : ℝ) / 6)
              linarith [show (3 / 2 : ℝ) * ((∑ q ∈ St, (1 : ℝ) / (q : ℝ)) * (∑ p2 ∈ Pe, (1 : ℝ) / (p2 : ℝ)) * ((x : ℝ) / 6) *
                  ((sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16) : ℝ) / (S8 : ℝ))) =
                ((x : ℝ) / 6) * ((3 / 2 : ℝ) * ((∑ q ∈ St, (1 : ℝ) / (q : ℝ)) * (∑ p2 ∈ Pe, (1 : ℝ) / (p2 : ℝ))) *
                  ((sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16) : ℝ) / (S8 : ℝ))) by ring]

            have hpart3 : (2 : ℝ) * (∑ r ∈ (Finset.Ioc (CellSpec.cut ky16) x).filter Nat.Prime,
                ∑ s ∈ (Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime,
                  ChenMidRange.profile x ((hi16 : ℝ) / 16) (r * r * s)) ≤
                ((x : ℝ) / 6) * ((divCeil (3 * hi16 * expUB64 (4 * ky16)) 8 : ℝ) / (S12 : ℝ)) := by
              have hrep := repeat_prime_triple_sum_le (x := x) (y := CellSpec.cut ky16) (b := (hi16 : ℝ) / 16) hx (by omega) hhi
              have hy_inv : 1 / (CellSpec.cut ky16 : ℝ) ≤ 2 * ((expUB64 (4 * ky16) : ℝ) / (S12 : ℝ)) := by
                have hfl : Real.exp ((ky16 : ℝ) / 16) - 1 < (CellSpec.cut ky16 : ℝ) := by
                  unfold CellSpec.cut; linarith [Nat.lt_floor_add_one (Real.exp ((ky16 : ℝ) / 16))]
                have hyR : (24154952 : ℝ) ≤ (CellSpec.cut ky16 : ℝ) := by exact_mod_cast hy24
                have hinv1 : 1 / (CellSpec.cut ky16 : ℝ) ≤ 2 * Real.exp (-(ky16 : ℝ) / 16) := by
                  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.exp_pos _)]; linarith
                have he := expUB64_sound (4 * ky16)
                have harg : -((4 * ky16 : ℕ) : ℝ) / 64 = -(ky16 : ℝ) / 16 := by push_cast; ring
                rw [harg] at he
                exact hinv1.trans (mul_le_mul_of_nonneg_left he (by norm_num))
              have h1 : (2 : ℝ) * ((1 / 4 : ℝ) * (x : ℝ) * Real.log (x : ℝ) / (CellSpec.cut ky16 : ℝ)) ≤
                  ((x : ℝ) / 6) * (3 * ((hi16 : ℝ) / 16) * (1 / (CellSpec.cut ky16 : ℝ))) := by
                have hxR : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
                have hmul := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (x : ℝ) / (CellSpec.cut ky16 : ℝ))
                linarith [show (2 : ℝ) * ((1 / 4 : ℝ) * (x : ℝ) * Real.log (x : ℝ) / (CellSpec.cut ky16 : ℝ)) =
                    ((1 / 2 : ℝ) * (x : ℝ) / (CellSpec.cut ky16 : ℝ)) * Real.log (x : ℝ) by ring,
                  show ((1 / 2 : ℝ) * (x : ℝ) / (CellSpec.cut ky16 : ℝ)) * ((hi16 : ℝ) / 16) =
                    ((x : ℝ) / 6) * (3 * ((hi16 : ℝ) / 16) * (1 / (CellSpec.cut ky16 : ℝ))) by ring]
              have h2 : 3 * ((hi16 : ℝ) / 16) * (1 / (CellSpec.cut ky16 : ℝ)) ≤
                  (divCeil (3 * hi16 * expUB64 (4 * ky16)) 8 : ℝ) / (S12 : ℝ) := by
                have hm := mul_le_mul_of_nonneg_left hy_inv (by positivity : (0 : ℝ) ≤ 3 * ((hi16 : ℝ) / 16))
                have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 3 * hi16 * expUB64 (4 * ky16)) (b := 8) (by decide)) hS12.le
                exact hm.trans ((le_of_eq (by push_cast; ring)).trans hc)
              exact ((mul_le_mul_of_nonneg_left hrep (by norm_num)).trans h1).trans
                (mul_le_mul_of_nonneg_left h2 (by positivity))
            refine hzmp.trans (mul_le_mul_of_nonneg_left ?_ hR_nn)
            conv_rhs => simp only [Nat.cast_add, add_div, mul_add]
            exact add_le_add (add_le_add hpart1 hpart2) hpart3
    · rw [show (!(decide (272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧ cStrip64 + 1024 ≤ 4 * lo16 ∧
          16 * hi16 - 32 * ky16 + u256 ≤ 2000000 ∧ 4 * hi16 ≤ 294400))) = true by rw [decide_eq_false hcond]; rfl,
        ite_eq_left rfl] at heval; simp at heval
  · rw [show (!(decide (3 * ky16 < hi16))) = true by rw [decide_eq_false h3y]; rfl, ite_eq_left rfl] at heval
    have hv := (Option.some.inj heval).symm; subst hv
    have h3y_not : ¬ (3 * ((ky16 : ℝ) / 16) < (hi16 : ℝ) / 16) := by
      have : (hi16 : ℝ) ≤ 3 * (ky16 : ℝ) := by exact_mod_cast (show hi16 ≤ 3 * ky16 by omega)
      linarith
    dsimp only [fams]; rw [ite_eq_right h3y_not]; simp
end MidZoneSwCheck
