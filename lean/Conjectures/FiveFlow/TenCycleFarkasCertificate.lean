import Conjectures.FiveFlow.TenCycleFarkasCertificate.CoreCheck
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check0
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check1
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check2
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check3
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check4
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check5
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check6
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check7
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check8
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check9
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check10
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check11
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check12
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Check13

theorem Conjectures.FiveFlow.TenCycleFarkasCertificate : (by
  classical
  let K : Type := ZMod 5
  let IsPart2 : Finset (Finset (Fin 10)) → Prop := fun P =>
    (∀ B ∈ P, 2 ≤ B.card) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    (∀ i : Fin 10, ∃ B ∈ P, i ∈ B)
  let PartInd : Finset (Finset (Fin 10)) → (Fin 10 → K) → ℤ := fun P a =>
    if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)
  let NZ0 : (Fin 10 → K) → Prop := fun a =>
    (∀ i : Fin 10, a i ≠ (0 : K)) ∧ (∑ i : Fin 10, a i) = (0 : K)
  let PrefixCard : (Fin 10 → K) → ℕ := fun a =>
    ((Finset.univ : Finset (Fin 10)).image
      (fun i : Fin 10 => ∑ j : Fin 10, if j.val < i.val then a j else (0 : K))).card
  exact ∃ y : (Fin 10 → K) → ℤ,
    (∀ P : Finset (Finset (Fin 10)), IsPart2 P →
      (∑ a : Fin 10 → K, if NZ0 a then y a * PartInd P a else (0 : ℤ)) = (0 : ℤ)) ∧
    (∀ a : Fin 10 → K, NZ0 a → PrefixCard a = 5 → (0 : ℤ) < y a)) := by
  classical
  have hall_m0 : ∀ m0 < 1024, 2 ≤ Conjectures.FiveFlow.TenCycleFarkasCertificateAux.popK m0 → Conjectures.FiveFlow.TenCycleFarkasCertificateAux.minDihMask m0 = m0 →
      (1023 - m0 = 0 ∨ 2 ≤ Conjectures.FiveFlow.TenCycleFarkasCertificateAux.popK (1023 - m0)) →
      Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRemFast Conjectures.FiveFlow.TenCycleFarkasCertificateAux.zTreeLit Conjectures.FiveFlow.TenCycleFarkasCertificateAux.wTreeLit Conjectures.FiveFlow.TenCycleFarkasCertificateAux.fullRayMask 7 (1023 - m0) m0 [m0] = true := by
    intro m0 hm0 hpop hmin hrem
    if h0 : m0 < 4 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 0 4 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_0 m0 (by omega) h0 hm0 hpop hmin hrem
    else
    if h1 : m0 < 6 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 4 2 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_1 m0 (by omega) h1 hm0 hpop hmin hrem
    else
    if h2 : m0 < 8 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 6 2 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_2 m0 (by omega) h2 hm0 hpop hmin hrem
    else
    if h3 : m0 < 10 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 8 2 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_3 m0 (by omega) h3 hm0 hpop hmin hrem
    else
    if h4 : m0 < 12 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 10 2 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_4 m0 (by omega) h4 hm0 hpop hmin hrem
    else
    if h5 : m0 < 16 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 12 4 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_5 m0 (by omega) h5 hm0 hpop hmin hrem
    else
    if h6 : m0 < 18 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 16 2 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_6 m0 (by omega) h6 hm0 hpop hmin hrem
    else
    if h7 : m0 < 20 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 18 2 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_7 m0 (by omega) h7 hm0 hpop hmin hrem
    else
    if h8 : m0 < 22 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 20 2 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_8 m0 (by omega) h8 hm0 hpop hmin hrem
    else
    if h9 : m0 < 24 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 22 2 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_9 m0 (by omega) h9 hm0 hpop hmin hrem
    else
    if h10 : m0 < 28 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 24 4 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_10 m0 (by omega) h10 hm0 hpop hmin hrem
    else
    if h11 : m0 < 34 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 28 6 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_11 m0 (by omega) h11 hm0 hpop hmin hrem
    else
    if h12 : m0 < 56 then
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 34 22 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_12 m0 (by omega) h12 hm0 hpop hmin hrem
    else
      exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRangeFast_sound 56 968 Conjectures.FiveFlow.TenCycleFarkasCertificateAux.checkRange_13 m0 (by omega) (by omega) hm0 hpop hmin hrem
  refine ⟨Conjectures.FiveFlow.TenCycleFarkasCertificateAux.yFun, ?_, ?_⟩
  · intro P hP
    have h0 := Conjectures.FiveFlow.TenCycleFarkasCertificateAux.ortho_from_all hall_m0 P hP
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h0
    dsimp only
    by_cases ha : (∀ i : Fin 10, a i ≠ (0 : ZMod 5)) ∧ (∑ i : Fin 10, a i) = (0 : ZMod 5)
    · have ha' : Conjectures.FiveFlow.TenCycleFarkasCertificateAux.NZ0 a := ha
      rw [ite_eq_left ha, ite_eq_left ha']
      congr 1
    · have ha' : ¬ Conjectures.FiveFlow.TenCycleFarkasCertificateAux.NZ0 a := ha
      rw [ite_eq_right ha, ite_eq_right ha']
  · intro a _ h5
    exact Conjectures.FiveFlow.TenCycleFarkasCertificateAux.yFun_pos_of_prefix5 a h5
