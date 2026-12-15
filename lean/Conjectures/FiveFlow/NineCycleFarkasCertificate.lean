import Conjectures.FiveFlow.NineCycleFarkasCertificate.Core
import Conjectures.FiveFlow.NineCycleFarkasCertificate.Check0
import Conjectures.FiveFlow.NineCycleFarkasCertificate.Check1
import Conjectures.FiveFlow.NineCycleFarkasCertificate.Check2
import Conjectures.FiveFlow.NineCycleFarkasCertificate.Check3

theorem Conjectures.FiveFlow.NineCycleFarkasCertificate : (by
  classical
  let K : Type := ZMod 5
  let IsPart2 : Finset (Finset (Fin 9)) → Prop := fun P =>
    (∀ B ∈ P, 2 ≤ B.card) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    (∀ i : Fin 9, ∃ B ∈ P, i ∈ B)
  let PartInd : Finset (Finset (Fin 9)) → (Fin 9 → K) → ℤ := fun P a =>
    if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)
  let NZ0 : (Fin 9 → K) → Prop := fun a =>
    (∀ i : Fin 9, a i ≠ (0 : K)) ∧ (∑ i : Fin 9, a i) = (0 : K)
  let PrefixCard : (Fin 9 → K) → ℕ := fun a =>
    ((Finset.univ : Finset (Fin 9)).image
      (fun i : Fin 9 => ∑ j : Fin 9, if j.val < i.val then a j else (0 : K))).card
  exact ∃ y : (Fin 9 → K) → ℤ,
    (∀ P : Finset (Finset (Fin 9)), IsPart2 P →
      (∑ a : Fin 9 → K, if NZ0 a then y a * PartInd P a else (0 : ℤ)) = (0 : ℤ)) ∧
    (∀ a : Fin 9 → K, NZ0 a → PrefixCard a = 5 → (0 : ℤ) < y a)) := by
  classical
  have hall_m0 : ∀ m0 < 512, 2 ≤ Conjectures.FiveFlow.NineCycleFarkasCertificateAux.popK m0 → Conjectures.FiveFlow.NineCycleFarkasCertificateAux.minDihMask m0 = m0 →
      (511 - m0 = 0 ∨ 2 ≤ Conjectures.FiveFlow.NineCycleFarkasCertificateAux.popK (511 - m0)) →
      Conjectures.FiveFlow.NineCycleFarkasCertificateAux.checkRemFast Conjectures.FiveFlow.NineCycleFarkasCertificateAux.zTreeLit Conjectures.FiveFlow.NineCycleFarkasCertificateAux.wTreeLit Conjectures.FiveFlow.NineCycleFarkasCertificateAux.fullRayMask 6 (511 - m0) m0 [m0] = true := by
    intro m0 hm0 hpop hmin hrem
    if h0 : m0 < 6 then
      exact Conjectures.FiveFlow.NineCycleFarkasCertificateAux.checkRangeFast_sound 0 6 Conjectures.FiveFlow.NineCycleFarkasCertificateAux.checkRange_0 m0 (by omega) h0 hm0 hpop hmin hrem
    else
    if h1 : m0 < 10 then
      exact Conjectures.FiveFlow.NineCycleFarkasCertificateAux.checkRangeFast_sound 6 4 Conjectures.FiveFlow.NineCycleFarkasCertificateAux.checkRange_1 m0 (by omega) h1 hm0 hpop hmin hrem
    else
    if h2 : m0 < 20 then
      exact Conjectures.FiveFlow.NineCycleFarkasCertificateAux.checkRangeFast_sound 10 10 Conjectures.FiveFlow.NineCycleFarkasCertificateAux.checkRange_2 m0 (by omega) h2 hm0 hpop hmin hrem
    else
      exact Conjectures.FiveFlow.NineCycleFarkasCertificateAux.checkRangeFast_sound 20 492 Conjectures.FiveFlow.NineCycleFarkasCertificateAux.checkRange_3 m0 (by omega) (by omega) hm0 hpop hmin hrem
  refine ⟨Conjectures.FiveFlow.NineCycleFarkasCertificateAux.yFun, ?_, ?_⟩
  · intro P hP
    have h0 := Conjectures.FiveFlow.NineCycleFarkasCertificateAux.ortho_from_all hall_m0 P hP
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h0
    dsimp only
    by_cases ha : (∀ i : Fin 9, a i ≠ (0 : ZMod 5)) ∧ (∑ i : Fin 9, a i) = (0 : ZMod 5)
    · have ha' : Conjectures.FiveFlow.NineCycleFarkasCertificateAux.NZ0 a := ha
      rw [ite_eq_left ha, ite_eq_left ha']
      congr 1
    · have ha' : ¬ Conjectures.FiveFlow.NineCycleFarkasCertificateAux.NZ0 a := ha
      rw [ite_eq_right ha, ite_eq_right ha']
  · intro a _ h5
    exact Conjectures.FiveFlow.NineCycleFarkasCertificateAux.yFun_pos_of_prefix5 a h5
