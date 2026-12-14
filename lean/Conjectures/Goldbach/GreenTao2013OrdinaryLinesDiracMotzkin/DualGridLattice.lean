import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridAction

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

-- Totalized step operators (identity outside IsLGood P 2).
noncomputable def stepIO {P : Finset RP2} (T : GoodTri P) : GoodTri P :=
  if h : IsLGood P 2 T.σ then stepI T h else T

noncomputable def stepIInvO {P : Finset RP2} (T : GoodTri P) : GoodTri P :=
  if h : IsLGood P 2 T.σ then stepIInv T h else T

noncomputable def stepJO {P : Finset RP2} (T : GoodTri P) : GoodTri P :=
  if h : IsLGood P 2 T.σ then stepJ T h else T

noncomputable def stepJInvO {P : Finset RP2} (T : GoodTri P) : GoodTri P :=
  if h : IsLGood P 2 T.σ then stepJInv T h else T

lemma stepIO_eq {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 2 T.σ) :
    stepIO T = stepI T h := by simp [stepIO, h]

lemma stepIInvO_eq {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 2 T.σ) :
    stepIInvO T = stepIInv T h := by simp [stepIInvO, h]

lemma stepJO_eq {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 2 T.σ) :
    stepJO T = stepJ T h := by simp [stepJO, h]

lemma stepJInvO_eq {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 2 T.σ) :
    stepJInvO T = stepJInv T h := by simp [stepJInvO, h]

lemma stepIO_good {P : Finset RP2} {T : GoodTri P} {L : ℕ} (h : IsLGood P (L + 2) T.σ) :
    IsLGood P L (stepIO T).σ := by
  rw [stepIO_eq (isLGood_mono (by omega) h)]; exact stepI_good T h

lemma stepIInvO_good {P : Finset RP2} {T : GoodTri P} {L : ℕ} (h : IsLGood P (L + 2) T.σ) :
    IsLGood P L (stepIInvO T).σ := by
  rw [stepIInvO_eq (isLGood_mono (by omega) h)]; exact stepIInv_good T h

lemma stepJO_good {P : Finset RP2} {T : GoodTri P} {L : ℕ} (h : IsLGood P (L + 2) T.σ) :
    IsLGood P L (stepJO T).σ := by
  rw [stepJO_eq (isLGood_mono (by omega) h)]; exact stepJ_good T h

lemma stepJInvO_good {P : Finset RP2} {T : GoodTri P} {L : ℕ} (h : IsLGood P (L + 2) T.σ) :
    IsLGood P L (stepJInvO T).σ := by
  rw [stepJInvO_eq (isLGood_mono (by omega) h)]; exact stepJInv_good T h

lemma stepIO_b {P : Finset RP2} (T : GoodTri P) : (stepIO T).b = T.b := by
  by_cases h : IsLGood P 2 T.σ
  · rw [stepIO_eq h]; exact stepI_b T h
  · simp [stepIO, h]

lemma stepIInvO_b {P : Finset RP2} (T : GoodTri P) : (stepIInvO T).b = T.b := by
  by_cases h : IsLGood P 2 T.σ
  · rw [stepIInvO_eq h]; exact stepIInv_b T h
  · simp [stepIInvO, h]

lemma stepJO_a {P : Finset RP2} (T : GoodTri P) : (stepJO T).a = T.a := by
  by_cases h : IsLGood P 2 T.σ
  · rw [stepJO_eq h]; exact stepJ_a T h
  · simp [stepJO, h]

lemma stepJInvO_a {P : Finset RP2} (T : GoodTri P) : (stepJInvO T).a = T.a := by
  by_cases h : IsLGood P 2 T.σ
  · rw [stepJInvO_eq h]; exact stepJInv_a T h
  · simp [stepJInvO, h]

lemma stepIO_c_eq_stepJO_c {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 2 T.σ) :
    (stepIO T).c = (stepJO T).c := by
  rw [stepIO_eq h, stepJO_eq h]; exact stepI_c_eq_stepJ_c T h

lemma stepIInvO_c_eq_stepJInvO_c {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 2 T.σ) :
    (stepIInvO T).c = (stepJInvO T).c := by
  rw [stepIInvO_eq h, stepJInvO_eq h]; exact stepIInv_c_eq_stepJInv_c T h

lemma stepIInvO_stepIO {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 4 T.σ) :
    stepIInvO (stepIO T) = T := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h
  rw [stepIO_eq h2, stepIInvO_eq (stepI_good T h)]
  exact stepIInv_stepI T h

lemma stepIO_stepIInvO {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 4 T.σ) :
    stepIO (stepIInvO T) = T := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h
  rw [stepIInvO_eq h2, stepIO_eq (stepIInv_good T h)]
  exact stepI_stepIInv T h

lemma stepJInvO_stepJO {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 4 T.σ) :
    stepJInvO (stepJO T) = T := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h
  rw [stepJO_eq h2, stepJInvO_eq (stepJ_good T h)]
  exact stepJInv_stepJ T h

lemma stepJO_stepJInvO {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 4 T.σ) :
    stepJO (stepJInvO T) = T := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h
  rw [stepJInvO_eq h2, stepJO_eq (stepJInv_good T h)]
  exact stepJ_stepJInv T h

lemma stepIO_stepJO_comm {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 4 T.σ) :
    stepJO (stepIO T) = stepIO (stepJO T) := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h
  rw [stepIO_eq h2, stepJO_eq (stepI_good T h), stepJO_eq h2, stepIO_eq (stepJ_good T h)]
  exact stepI_stepJ_comm T h

lemma stepIInvO_stepJO_comm {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 8 T.σ) :
    stepJO (stepIInvO T) = stepIInvO (stepJO T) := by
  have h1 : stepIO (stepJO (stepIInvO T)) = stepJO T := by
    rw [← stepIO_stepJO_comm (stepIInvO_good (isLGood_mono (by omega) h)),
        stepIO_stepIInvO (isLGood_mono (by omega) h)]
  have h4 : IsLGood P 4 (stepJO (stepIInvO T)).σ :=
    stepJO_good (stepIInvO_good h)
  rw [← h1, stepIInvO_stepIO h4]

lemma stepIO_stepJInvO_comm {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 8 T.σ) :
    stepJInvO (stepIO T) = stepIO (stepJInvO T) := by
  have h1 : stepJO (stepIO (stepJInvO T)) = stepIO T := by
    rw [stepIO_stepJO_comm (stepJInvO_good (isLGood_mono (by omega) h)),
        stepJO_stepJInvO (isLGood_mono (by omega) h)]
  have h4 : IsLGood P 4 (stepIO (stepJInvO T)).σ :=
    stepIO_good (stepJInvO_good h)
  rw [← h1, stepJInvO_stepJO h4]

lemma stepIInvO_stepJInvO_comm {P : Finset RP2} {T : GoodTri P} (h : IsLGood P 12 T.σ) :
    stepJInvO (stepIInvO T) = stepIInvO (stepJInvO T) := by
  have h1 : stepJO (stepIInvO (stepJInvO T)) = stepIInvO T := by
    rw [stepIInvO_stepJO_comm (stepJInvO_good (isLGood_mono (by omega) h)),
        stepJO_stepJInvO (isLGood_mono (by omega) h)]
  have h4 : IsLGood P 4 (stepIInvO (stepJInvO T)).σ :=
    stepIInvO_good (stepJInvO_good (isLGood_mono (by omega) h))
  rw [← h1, stepJInvO_stepJO h4]

-- Integer-indexed iterations of stepI and stepJ.
noncomputable def iterI {P : Finset RP2} : ℤ → GoodTri P → GoodTri P
  | Int.ofNat n, T => stepIO^[n] T
  | Int.negSucc n, T => stepIInvO^[n + 1] T

noncomputable def iterJ {P : Finset RP2} : ℤ → GoodTri P → GoodTri P
  | Int.ofNat n, T => stepJO^[n] T
  | Int.negSucc n, T => stepJInvO^[n + 1] T

private lemma iter_good_nat {P : Finset RP2} (f : GoodTri P → GoodTri P)
    (hf : ∀ T L, IsLGood P (L + 2) T.σ → IsLGood P L (f T).σ)
    (n : ℕ) {T : GoodTri P} {L : ℕ} (h : IsLGood P (L + 2 * n) T.σ) :
    IsLGood P L (f^[n] T).σ := by
  induction n generalizing L T with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hf T (L + 2 * m) (isLGood_mono (by omega) h))

lemma iterI_good {P : Finset RP2} (i : ℤ) {T : GoodTri P} {L : ℕ}
    (h : IsLGood P (L + 2 * i.natAbs) T.σ) : IsLGood P L (iterI i T).σ := by
  cases i with
  | ofNat n => exact iter_good_nat stepIO (fun _ _ => stepIO_good) n h
  | negSucc n => exact iter_good_nat stepIInvO (fun _ _ => stepIInvO_good) (n + 1) h

lemma iterJ_good {P : Finset RP2} (j : ℤ) {T : GoodTri P} {L : ℕ}
    (h : IsLGood P (L + 2 * j.natAbs) T.σ) : IsLGood P L (iterJ j T).σ := by
  cases j with
  | ofNat n => exact iter_good_nat stepJO (fun _ _ => stepJO_good) n h
  | negSucc n => exact iter_good_nat stepJInvO (fun _ _ => stepJInvO_good) (n + 1) h

lemma iterI_b {P : Finset RP2} (i : ℤ) (T : GoodTri P) : (iterI i T).b = T.b := by
  cases i with
  | ofNat n =>
    simp only [iterI]
    induction n generalizing T with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, ih, stepIO_b]
  | negSucc n =>
    simp only [iterI]
    generalize n + 1 = k
    induction k generalizing T with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, ih, stepIInvO_b]

lemma iterJ_a {P : Finset RP2} (j : ℤ) (T : GoodTri P) : (iterJ j T).a = T.a := by
  cases j with
  | ofNat n =>
    simp only [iterJ]
    induction n generalizing T with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, ih, stepJO_a]
  | negSucc n =>
    simp only [iterJ]
    generalize n + 1 = k
    induction k generalizing T with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, ih, stepJInvO_a]

-- Step-by-step shifting of iterI and iterJ by +1 / -1.
lemma iterI_add_one {P : Finset RP2} (i : ℤ) {T : GoodTri P}
    (h : IsLGood P (2 * i.natAbs + 6) T.σ) :
    iterI (i + 1) T = stepIO (iterI i T) := by
  cases i with
  | ofNat n =>
    change stepIO^[n + 1] T = stepIO (stepIO^[n] T)
    rw [Function.iterate_succ_apply']
  | negSucc n =>
    cases n with
    | zero =>
      change T = stepIO (stepIInvO T)
      exact (stepIO_stepIInvO (isLGood_mono (by omega) h)).symm
    | succ m =>
      have heq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [heq]
      change stepIInvO^[m + 1] T = stepIO (stepIInvO^[m + 2] T)
      conv_rhs => rw [Function.iterate_succ_apply']
      have h4 : IsLGood P 4 (stepIInvO^[m + 1] T).σ :=
        iter_good_nat stepIInvO (fun _ _ => stepIInvO_good) (m + 1)
          (isLGood_mono (by simp only [Int.natAbs_negSucc]; omega) h)
      exact (stepIO_stepIInvO h4).symm

lemma iterI_sub_one {P : Finset RP2} (i : ℤ) {T : GoodTri P}
    (h : IsLGood P (2 * i.natAbs + 6) T.σ) :
    iterI (i - 1) T = stepIInvO (iterI i T) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      have heq : Int.ofNat (m + 1) - 1 = Int.ofNat m := by change (m + 1 : ℤ) - 1 = m; omega
      rw [heq]
      change stepIO^[m] T = stepIInvO (stepIO^[m + 1] T)
      conv_rhs => rw [Function.iterate_succ_apply']
      have h4 : IsLGood P 4 (stepIO^[m] T).σ :=
        iter_good_nat stepIO (fun _ _ => stepIO_good) m
          (isLGood_mono (by change 4 + 2 * m ≤ 2 * (m + 1) + 6; omega) h)
      exact (stepIInvO_stepIO h4).symm
  | negSucc n =>
    have heq : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [heq]
    change stepIInvO^[n + 2] T = stepIInvO (stepIInvO^[n + 1] T)
    rw [Function.iterate_succ_apply']

lemma iterJ_add_one {P : Finset RP2} (j : ℤ) {T : GoodTri P}
    (h : IsLGood P (2 * j.natAbs + 6) T.σ) :
    iterJ (j + 1) T = stepJO (iterJ j T) := by
  cases j with
  | ofNat n =>
    change stepJO^[n + 1] T = stepJO (stepJO^[n] T)
    rw [Function.iterate_succ_apply']
  | negSucc n =>
    cases n with
    | zero =>
      change T = stepJO (stepJInvO T)
      exact (stepJO_stepJInvO (isLGood_mono (by omega) h)).symm
    | succ m =>
      have heq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [heq]
      change stepJInvO^[m + 1] T = stepJO (stepJInvO^[m + 2] T)
      conv_rhs => rw [Function.iterate_succ_apply']
      have h4 : IsLGood P 4 (stepJInvO^[m + 1] T).σ :=
        iter_good_nat stepJInvO (fun _ _ => stepJInvO_good) (m + 1)
          (isLGood_mono (by simp only [Int.natAbs_negSucc]; omega) h)
      exact (stepJO_stepJInvO h4).symm

lemma iterJ_sub_one {P : Finset RP2} (j : ℤ) {T : GoodTri P}
    (h : IsLGood P (2 * j.natAbs + 6) T.σ) :
    iterJ (j - 1) T = stepJInvO (iterJ j T) := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      have heq : Int.ofNat (m + 1) - 1 = Int.ofNat m := by change (m + 1 : ℤ) - 1 = m; omega
      rw [heq]
      change stepJO^[m] T = stepJInvO (stepJO^[m + 1] T)
      conv_rhs => rw [Function.iterate_succ_apply']
      have h4 : IsLGood P 4 (stepJO^[m] T).σ :=
        iter_good_nat stepJO (fun _ _ => stepJO_good) m
          (isLGood_mono (by change 4 + 2 * m ≤ 2 * (m + 1) + 6; omega) h)
      exact (stepJInvO_stepJO h4).symm
  | negSucc n =>
    have heq : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [heq]
    change stepJInvO^[n + 2] T = stepJInvO (stepJInvO^[n + 1] T)
    rw [Function.iterate_succ_apply']

-- Commutativity of iterI and iterJ!
private lemma iter_comm_nat {P : Finset RP2} (f g : GoodTri P → GoodTri P)
    (hf : ∀ T L, IsLGood P (L + 2) T.σ → IsLGood P L (f T).σ)
    (hg : ∀ T L, IsLGood P (L + 2) T.σ → IsLGood P L (g T).σ)
    (hcomm : ∀ T, IsLGood P 12 T.σ → g (f T) = f (g T))
    (m n : ℕ) (T : GoodTri P) (h : IsLGood P (2 * (m + n) + 12) T.σ) :
    g^[n] (f^[m] T) = f^[m] (g^[n] T) := by
  induction n generalizing T with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : g (f^[m] T) = f^[m] (g T) := by
      clear ih
      induction m generalizing T with
      | zero => rfl
      | succ r ihr =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        have hstep := ihr (f T) (hf T _ (isLGood_mono (by omega) h))
        rw [hstep, hcomm T (isLGood_mono (by omega) h)]
    rw [h1]
    exact ih (g T) (hg T (2 * (m + k) + 12) (isLGood_mono (by omega) h))

lemma iterI_iterJ_comm {P : Finset RP2} (i j : ℤ) {T : GoodTri P}
    (h : IsLGood P (2 * (i.natAbs + j.natAbs) + 12) T.σ) :
    iterJ j (iterI i T) = iterI i (iterJ j T) := by
  cases i with
  | ofNat m =>
    cases j with
    | ofNat n =>
      exact iter_comm_nat stepIO stepJO (fun _ _ => stepIO_good) (fun _ _ => stepJO_good)
        (fun _ h12 => stepIO_stepJO_comm (isLGood_mono (by omega) h12)) m n T
        (by simpa [Int.natAbs_natCast] using h)
    | negSucc n =>
      exact iter_comm_nat stepIO stepJInvO (fun _ _ => stepIO_good) (fun _ _ => stepJInvO_good)
        (fun _ h12 => stepIO_stepJInvO_comm (isLGood_mono (by omega) h12)) m (n + 1) T
        (by simpa [Int.natAbs_natCast, Int.natAbs_negSucc] using h)
  | negSucc m =>
    cases j with
    | ofNat n =>
      exact iter_comm_nat stepIInvO stepJO (fun _ _ => stepIInvO_good) (fun _ _ => stepJO_good)
        (fun _ h12 => stepIInvO_stepJO_comm (isLGood_mono (by omega) h12)) (m + 1) n T
        (by simpa [Int.natAbs_natCast, Int.natAbs_negSucc] using h)
    | negSucc n =>
      exact iter_comm_nat stepIInvO stepJInvO (fun _ _ => stepIInvO_good) (fun _ _ => stepJInvO_good)
        (fun _ h12 => stepIInvO_stepJInvO_comm h12) (m + 1) (n + 1) T
        (by simpa [Int.natAbs_negSucc] using h)

-- Grid triangle at (i, j), and the three families p(i), q(j), r(k).
noncomputable def gridTri {P : Finset RP2} (T0 : GoodTri P) (i j : ℤ) : GoodTri P :=
  iterJ j (iterI i T0)

noncomputable def gridP {P : Finset RP2} (T0 : GoodTri P) (i : ℤ) : ↥P :=
  (gridTri T0 i 0).a

noncomputable def gridQ {P : Finset RP2} (T0 : GoodTri P) (j : ℤ) : ↥P :=
  (gridTri T0 0 j).b

noncomputable def gridR {P : Finset RP2} (T0 : GoodTri P) (k : ℤ) : ↥P :=
  (gridTri T0 0 (-1 - k)).c

lemma gridTri_good {P : Finset RP2} (T0 : GoodTri P) (i j : ℤ) {L : ℕ}
    (h : IsLGood P (L + 2 * i.natAbs + 2 * j.natAbs) T0.σ) :
    IsLGood P L (gridTri T0 i j).σ :=
  iterJ_good j (iterI_good i (isLGood_mono (by omega) h))

lemma gridTri_a {P : Finset RP2} (T0 : GoodTri P) (i j : ℤ) :
    (gridTri T0 i j).a = gridP T0 i := by
  simp only [gridTri, gridP, iterJ_a]

lemma gridTri_b {P : Finset RP2} (T0 : GoodTri P) (i j : ℤ)
    (h : IsLGood P (2 * (i.natAbs + j.natAbs) + 12) T0.σ) :
    (gridTri T0 i j).b = gridQ T0 j := by
  simp only [gridTri, gridQ]
  rw [iterI_iterJ_comm i j h, iterI_b]; rfl

lemma gridTri_c {P : Finset RP2} (T0 : GoodTri P) (i j : ℤ)
    (h : IsLGood P (4 * (i.natAbs + j.natAbs) + 20) T0.σ) :
    (gridTri T0 i j).c = gridR T0 (-1 - i - j) := by
  -- Prove by induction on i.natAbs that (gridTri T0 i j).c = (gridTri T0 0 (i + j)).c
  have hshift : ∀ (n : ℕ) (i j : ℤ), i.natAbs = n →
      IsLGood P (4 * (i.natAbs + j.natAbs) + 20) T0.σ →
      (gridTri T0 i j).c = (gridTri T0 0 (i + j)).c := by
    intro n
    induction n with
    | zero =>
      intro i j hi _
      have hi0 : i = 0 := Int.natAbs_eq_zero.mp hi
      subst hi0; simp
    | succ m ih =>
      intro i j hi hgood
      by_cases hpos : 0 < i
      · have hprev : (i - 1).natAbs = m := by omega
        have heq1 : gridTri T0 i j = stepIO (gridTri T0 (i - 1) j) := by
          simp only [gridTri]
          have hI : iterI i T0 = stepIO (iterI (i - 1) T0) := by
            have := iterI_add_one (i - 1) (T := T0) (isLGood_mono (by omega) hgood)
            simpa using this
          rw [hI]
          have hc := iterI_iterJ_comm (Int.ofNat 1) j (T := iterI (i - 1) T0)
            (iterI_good (i - 1) (isLGood_mono (by change 2 * (1 + j.natAbs) + 12 + 2 * (i - 1).natAbs ≤ _; omega) hgood))
          exact hc
        have heq2 : gridTri T0 (i - 1) (j + 1) = stepJO (gridTri T0 (i - 1) j) := by
          simp only [gridTri]
          exact iterJ_add_one j (iterI_good (i - 1) (isLGood_mono (by omega) hgood))
        have h2 : IsLGood P 2 (gridTri T0 (i - 1) j).σ :=
          gridTri_good T0 (i - 1) j (isLGood_mono (by omega) hgood)
        rw [heq1, stepIO_c_eq_stepJO_c h2, ← heq2]
        have hrec := ih (i - 1) (j + 1) hprev (isLGood_mono (by omega) hgood)
        have hsum : (i - 1) + (j + 1) = i + j := by ring
        rw [hsum] at hrec; exact hrec
      · have hneg : i < 0 := by omega
        have hprev : (i + 1).natAbs = m := by omega
        have heq1 : gridTri T0 i j = stepIInvO (gridTri T0 (i + 1) j) := by
          simp only [gridTri]
          have hI : iterI i T0 = stepIInvO (iterI (i + 1) T0) := by
            have := iterI_sub_one (i + 1) (T := T0) (isLGood_mono (by omega) hgood)
            simpa using this
          rw [hI]
          have hc := iterI_iterJ_comm (Int.negSucc 0) j (T := iterI (i + 1) T0)
            (iterI_good (i + 1) (isLGood_mono (by change 2 * (1 + j.natAbs) + 12 + 2 * (i + 1).natAbs ≤ _; omega) hgood))
          exact hc
        have heq2 : gridTri T0 (i + 1) (j - 1) = stepJInvO (gridTri T0 (i + 1) j) := by
          simp only [gridTri]
          exact iterJ_sub_one j (iterI_good (i + 1) (isLGood_mono (by omega) hgood))
        have h2 : IsLGood P 2 (gridTri T0 (i + 1) j).σ :=
          gridTri_good T0 (i + 1) j (isLGood_mono (by omega) hgood)
        rw [heq1, stepIInvO_c_eq_stepJInvO_c h2, ← heq2]
        have hrec := ih (i + 1) (j - 1) hprev (isLGood_mono (by omega) hgood)
        have hsum : (i + 1) + (j - 1) = i + j := by ring
        rw [hsum] at hrec; exact hrec
  have hres := hshift i.natAbs i j rfl h
  have harg : -1 - (-1 - i - j) = i + j := by ring
  simp only [gridR, harg]; exact hres

-- Collinearity and exclusivity at every triple (i, j, k) with i + j + k = 0!
theorem grid_triple_collinear {P : Finset RP2} (T0 : GoodTri P) (i j k : ℤ)
    (hsum : i + j + k = 0)
    (h : IsLGood P (4 * (i.natAbs + j.natAbs) + 30) T0.σ) :
    gridP T0 i ≠ gridQ T0 j ∧ gridP T0 i ≠ gridR T0 k ∧ gridQ T0 j ≠ gridR T0 k ∧
    incident (gridR T0 k).1 (join (gridP T0 i).1 (gridQ T0 j).1) ∧
    ∀ x : ↥P, incident x.1 (join (gridP T0 i).1 (gridQ T0 j).1) →
      x = gridP T0 i ∨ x = gridQ T0 j ∨ x = gridR T0 k := by
  let T := gridTri T0 i j
  have hT2 : IsLGood P 2 T.σ := gridTri_good T0 i j (isLGood_mono (by omega) h)
  have hTa : T.a = gridP T0 i := gridTri_a T0 i j
  have hTb : T.b = gridQ T0 j := gridTri_b T0 i j (isLGood_mono (by omega) h)
  -- (stepIInvO T).c = thirdOnTriple T.a T.b, and ALSO = gridTri T0 (i-1) j .c = gridR T0 k!
  have hTprev : stepIInvO T = gridTri T0 (i - 1) j := by
    simp only [T, gridTri]
    have hI : iterI (i - 1) T0 = stepIInvO (iterI i T0) :=
      iterI_sub_one i (isLGood_mono (by omega) h)
    rw [hI]
    have hc := iterI_iterJ_comm (Int.negSucc 0) j (T := iterI i T0)
      (iterI_good i (isLGood_mono (by change 2 * (1 + j.natAbs) + 12 + 2 * i.natAbs ≤ _; omega) h))
    exact hc.symm
  have hTc' : (stepIInvO T).c = gridR T0 k := by
    rw [hTprev, gridTri_c T0 (i - 1) j (isLGood_mono (by omega) h)]
    have hk : -1 - (i - 1) - j = k := by omega
    rw [hk]
  have hspec := thirdOnTriple_spec T.hab ((isLGood_isGood hT2).2 T.a T.b T.hab T.ha T.hb)
  have hd_eq : thirdOnTriple T.hab ((isLGood_isGood hT2).2 T.a T.b T.hab T.ha T.hb) = gridR T0 k := by
    rw [← hTc', stepIInvO_eq hT2]; rfl
  rw [hd_eq] at hspec
  rw [← hTa, ← hTb]
  exact ⟨T.hab, hspec.1.symm, hspec.2.1.symm, hspec.2.2.1, hspec.2.2.2⟩

end Conjectures.Goldbach.GreenTao2013
