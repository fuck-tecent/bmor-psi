import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.CoreCheck
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check1
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check2
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check3
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check4
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check5
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check6
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check7
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check8
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check9
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check10
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check11
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check12
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check13
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check14
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check15
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check16
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check17
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check18
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check19
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check20
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check21
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check22
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check23
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check24
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check25
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check26
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).



theorem Conjectures.FiveFlow.ElevenCycleFarkasCertificate : (by
  classical
  let K : Type := ZMod 5
  let IsPart2 : Finset (Finset (Fin 11)) → Prop := fun P =>
    (∀ B ∈ P, 2 ≤ B.card) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    (∀ i : Fin 11, ∃ B ∈ P, i ∈ B)
  let PartInd : Finset (Finset (Fin 11)) → (Fin 11 → K) → ℤ := fun P a =>
    if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)
  let NZ0 : (Fin 11 → K) → Prop := fun a =>
    (∀ i : Fin 11, a i ≠ (0 : K)) ∧ (∑ i : Fin 11, a i) = (0 : K)
  let PrefixCard : (Fin 11 → K) → ℕ := fun a =>
    ((Finset.univ : Finset (Fin 11)).image
      (fun i : Fin 11 => ∑ j : Fin 11, if j.val < i.val then a j else (0 : K))).card
  exact ∃ y : (Fin 11 → K) → ℤ,
    (∀ P : Finset (Finset (Fin 11)), IsPart2 P →
      (∑ a : Fin 11 → K, if NZ0 a then y a * PartInd P a else (0 : ℤ)) = (0 : ℤ)) ∧
    (∀ a : Fin 11 → K, NZ0 a → PrefixCard a = 5 → (0 : ℤ) < y a)) := by
  classical
  have hall_m0 : ∀ m0 < 2048, 2 ≤ Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.popK m0 → Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.minDihMask m0 = m0 →
      (2047 - m0 = 0 ∨ 2 ≤ Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.popK (2047 - m0)) →
      Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRemFast Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.zTreeLit Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.wTreeLit Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.fullRayMask 7 (2047 - m0) m0 [m0] = true := by
    intro m0 hm0 hpop hmin hrem
    if h0 : m0 < 4 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 0 4 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_0 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h1 : m0 < 6 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 4 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_1 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h2 : m0 < 8 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 6 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_2 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h3 : m0 < 10 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 8 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_3 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h4 : m0 < 12 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 10 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_4 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h5 : m0 < 16 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 12 4 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_5 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h6 : m0 < 18 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 16 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_6 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h7 : m0 < 20 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 18 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_7 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h8 : m0 < 22 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 20 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_8 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h9 : m0 < 24 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 22 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_9 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h10 : m0 < 28 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 24 4 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_10 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h11 : m0 < 32 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 28 4 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_11 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h12 : m0 < 34 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 32 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_12 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h13 : m0 < 36 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 34 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_13 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h14 : m0 < 38 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 36 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_14 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h15 : m0 < 44 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 38 6 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_15 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h16 : m0 < 56 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 44 12 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_16 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h17 : m0 < 68 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 56 12 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_17 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h18 : m0 < 70 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 68 2 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_18 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h19 : m0 < 80 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 70 10 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_19 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h20 : m0 < 100 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 80 20 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_20 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h21 : m0 < 137 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 100 37 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_21 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h22 : m0 < 154 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 137 17 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_22 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h23 : m0 < 204 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 154 50 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_23 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h24 : m0 < 309 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 204 105 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_24 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
    if h25 : m0 < 500 then
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 309 191 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_25 m0 (by omega) (by omega) hm0 hpop hmin hrem
    else
      exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRangeFast_sound 500 1548 Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.checkRange_26 m0 (by omega) (by omega) hm0 hpop hmin hrem
  refine ⟨Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.yFun, ?_, ?_⟩
  · intro P hP
    have h0 := Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.ortho_from_all hall_m0 P hP
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h0
    dsimp only
    by_cases ha : (∀ i : Fin 11, a i ≠ (0 : ZMod 5)) ∧ (∑ i : Fin 11, a i) = (0 : ZMod 5)
    · have ha' : Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.NZ0 a := ha
      rw [ite_eq_left ha, ite_eq_left ha']
      congr 1
    · have ha' : ¬ Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.NZ0 a := ha
      rw [ite_eq_right ha, ite_eq_right ha']
  · intro a _ h5
    exact Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux.yFun_pos_of_prefix5 a h5
