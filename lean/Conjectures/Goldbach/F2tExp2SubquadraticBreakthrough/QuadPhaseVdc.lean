import Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm.Part27b2CFibreFactorFq
import Conjectures.Goldbach.F2tExp2SubquadraticBreakthrough.ThreeDirBase

namespace F2tQ4b1

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open Char2Chowla.Part27b2C
open scoped Classical

section QuadPhaseTransport

theorem splitK_X_mul (M : F2Poly) :
    split0K (Polynomial.X * M) = Polynomial.X * split1K M ∧
    split1K (Polynomial.X * M) = split0K M := by
  have h1 : (split0K (Polynomial.X * M)) ^ 2 + Polynomial.X * (split1K (Polynomial.X * M)) ^ 2 =
      (Polynomial.X * split1K M) ^ 2 + Polynomial.X * (split0K M) ^ 2 := by
    rw [← frobenius_split_exists_K (Polynomial.X * M)]
    conv_lhs => rw [frobenius_split_exists_K M]
    ring
  exact frobenius_split_unique_K h1

theorem split0K_X_mul (M : F2Poly) : split0K (Polynomial.X * M) = Polynomial.X * split1K M :=
  (splitK_X_mul M).1

theorem split1K_X_mul (M : F2Poly) : split1K (Polynomial.X * M) = split0K M :=
  (splitK_X_mul M).2

theorem sigmaRootK_ne_zero_of_ne_X {P : F2Poly} (hPm : P.Monic) (hPX : P ≠ Polynomial.X)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    sigmaRootK P ≠ 0 := by
  intro h0
  have hroot0 : AdjoinRoot.root P = 0 := by
    rw [← sigmaRootK_pow_four P, h0, zero_pow (by decide)]
  have hX0 : AdjoinRoot.mk P Polynomial.X = 0 := by simpa [AdjoinRoot.mk_X] using hroot0
  have hdvd : P ∣ Polynomial.X := AdjoinRoot.mk_eq_zero.mp hX0
  have hIrr : Irreducible P := Fact.out
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hXpr : Prime (Polynomial.X : F2Poly) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
  exact hPX (monic_prime_dvd_prime_eq hPm Polynomial.monic_X hPr hXpr hdvd)

theorem dLocalK_X_mul {P M : F2Poly} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (hP1 : P ∣ M) :
    dLocalK P (Polynomial.X * M) = (sigmaRootK P) ^ 2 * dLocalK P M := by
  unfold dLocalK
  rw [split1K_X_mul]
  have h0 : AdjoinRoot.mk P M = 0 := AdjoinRoot.mk_eq_zero.mpr hP1
  have hsq : (AdjoinRoot.mk P (split0K M) + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K M)) ^ 2 = 0 := by
    rw [CharTwo.add_sq, mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, sigmaRootK_pow_four]
    have hsp := frobenius_split_exists_K M
    have hmk : AdjoinRoot.mk P M =
        (AdjoinRoot.mk P (split0K M)) ^ 2 + AdjoinRoot.root P * (AdjoinRoot.mk P (split1K M)) ^ 2 := by
      conv_lhs => rw [hsp]
      simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X]
    rw [← hmk, h0]
  exact (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp (sq_eq_zero_iff.mp hsq)

theorem localPhiSimpleK_tdual_add {P M A B : F2Poly} (hPm : P.Monic) (hPX : P ≠ Polynomial.X)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M)
    (hu : AdjoinRoot.mk P A + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P B ≠ 0) :
    localPhiSimpleK P M A B + localPhiSimpleK P (Polynomial.X * M) (Polynomial.X * B) A =
      trEF2 P (AdjoinRoot.mk P A * AdjoinRoot.mk P B /
        ((sigmaRootK P) ^ 4 * (dLocalK P M) ^ 2) + 1) := by
  set σ : AdjoinRoot P := sigmaRootK P
  set d2 : AdjoinRoot P := dLocalK P M
  set a : AdjoinRoot P := AdjoinRoot.mk P A
  set b : AdjoinRoot P := AdjoinRoot.mk P B
  set u2 : AdjoinRoot P := a + σ ^ 2 * b
  have hσ0 : σ ≠ 0 := sigmaRootK_ne_zero_of_ne_X hPm hPX
  have hd20 : d2 ≠ 0 := dLocalK_ne_zero hP1 hP2
  have hu20 : u2 ≠ 0 := hu
  have hd1 : dLocalK P (Polynomial.X * M) = σ ^ 2 * d2 := dLocalK_X_mul hP1
  have hXB : AdjoinRoot.mk P (Polynomial.X * B) = σ ^ 4 * b := by
    rw [map_mul, AdjoinRoot.mk_X, sigmaRootK_pow_four]
  have h2E : (2 : AdjoinRoot P) = 0 := two_eq_zero_K
  unfold localPhiSimpleK
  rw [← map_add, hd1, hXB]
  have halg : (b + σ * d2) ^ 3 / (d2 ^ 2 * u2) +
      (a + σ * (σ ^ 2 * d2)) ^ 3 / ((σ ^ 2 * d2) ^ 2 * (σ ^ 4 * b + σ ^ 2 * a)) =
      ((u2 / (σ ^ 3 * d2)) ^ 2 + (u2 / (σ ^ 3 * d2))) + (a * b / (σ ^ 4 * d2 ^ 2) + 1) := by
    have hu1 : σ ^ 4 * b + σ ^ 2 * a = σ ^ 2 * u2 := by dsimp only [u2]; ring
    rw [hu1]
    have hden1 : d2 ^ 2 * u2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd20) hu20
    have hden2 : (σ ^ 2 * d2) ^ 2 * (σ ^ 2 * u2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hσ0) hd20))
        (mul_ne_zero (pow_ne_zero 2 hσ0) hu20)
    have hden3 : σ ^ 3 * d2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hσ0) hd20
    have hden4 : σ ^ 4 * d2 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hσ0) (pow_ne_zero 2 hd20)
    have hD : σ ^ 6 * d2 ^ 2 * u2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hσ0) (pow_ne_zero 2 hd20)) hu20
    apply mul_right_cancel₀ hD
    have hlhs : ((b + σ * d2) ^ 3 / (d2 ^ 2 * u2) +
        (a + σ * (σ ^ 2 * d2)) ^ 3 / ((σ ^ 2 * d2) ^ 2 * (σ ^ 2 * u2))) * (σ ^ 6 * d2 ^ 2 * u2) =
        σ ^ 6 * (b + σ * d2) ^ 3 + (a + σ ^ 3 * d2) ^ 3 := by
      field_simp [hden1, hden2]
    have hrhs : (((u2 / (σ ^ 3 * d2)) ^ 2 + u2 / (σ ^ 3 * d2)) + (a * b / (σ ^ 4 * d2 ^ 2) + 1)) *
        (σ ^ 6 * d2 ^ 2 * u2) =
        u2 ^ 3 + σ ^ 3 * d2 * u2 ^ 2 + σ ^ 2 * a * b * u2 + σ ^ 6 * d2 ^ 2 * u2 := by
      field_simp [hden3, hden4]; ring
    rw [hlhs, hrhs]; dsimp only [u2]
    linear_combination
      (-2 * σ ^ 2 * b * a ^ 2 - 2 * σ ^ 4 * b ^ 2 * a + a ^ 2 * σ ^ 3 * d2 -
       σ ^ 5 * d2 * a * b + σ ^ 6 * d2 ^ 2 * a +
       σ ^ 7 * b ^ 2 * d2 + σ ^ 8 * b * d2 ^ 2 + σ ^ 9 * d2 ^ 3) * h2E
  change trEF2 P ((b + σ * d2) ^ 3 / (d2 ^ 2 * u2) +
    (a + σ * (σ ^ 2 * d2)) ^ 3 / ((σ ^ 2 * d2) ^ 2 * (σ ^ 4 * b + σ ^ 2 * a))) = _
  rw [halg, map_add, map_add, trEF2_sq P hPm, CharTwo.add_self_eq_zero, zero_add]

noncomputable def quadPhaseLocal (P M w : F2Poly) (x' : F2Poly × F2Poly) : ℤ :=
  if hIrr : Irreducible P then
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    Char2Chowla.Part1.signZ2 (trEF2 P (
      (AdjoinRoot.mk P x'.2 + AdjoinRoot.mk P (split0K w)) *
      (AdjoinRoot.mk P x'.1 + (sigmaRootK P) ^ 4 * AdjoinRoot.mk P (split1K w)) /
      ((sigmaRootK P) ^ 8 * (dLocalK P M) ^ 2) + 1))
  else 1

theorem abs_quadPhaseLocal_eq_one (P M w : F2Poly) (x' : F2Poly × F2Poly) :
    |quadPhaseLocal P M w x'| = 1 := by
  unfold quadPhaseLocal
  split_ifs
  · exact abs_signZ2_K _
  · simp

theorem deltaList_three_quadPhaseLocal (P M w : F2Poly) (x' δ1 δ2 δ3 : F2Poly × F2Poly) :
    deltaList [δ1, δ2, δ3] (quadPhaseLocal P M w) x' = 1 := by
  unfold quadPhaseLocal
  split_ifs with hIrr
  · let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    set C : AdjoinRoot P := (sigmaRootK P) ^ 8 * (dLocalK P M) ^ 2
    set c2 : AdjoinRoot P := AdjoinRoot.mk P (split0K w)
    set c1 : AdjoinRoot P := (sigmaRootK P) ^ 4 * AdjoinRoot.mk P (split1K w)
    let Q : (F2Poly × F2Poly) → AdjoinRoot P := fun y =>
      (AdjoinRoot.mk P y.2 + c2) * (AdjoinRoot.mk P y.1 + c1) / C + 1
    change deltaList [δ1, δ2, δ3] (fun y => Char2Chowla.Part1.signZ2 (trEF2 P (Q y))) x' = 1
    have hstep3 : deltaList [δ1, δ2, δ3] (fun z => Char2Chowla.Part1.signZ2 (trEF2 P (Q z))) x' =
        Char2Chowla.Part1.signZ2 (trEF2 P (
          (Q x' + Q (x' + δ1) + Q (x' + δ2) + Q (x' + δ2 + δ1)) +
          (Q (x' + δ3) + Q (x' + δ3 + δ1) + Q (x' + δ3 + δ2) + Q (x' + δ3 + δ2 + δ1)))) := by
      simp only [deltaList_cons, deltaList_nil, deltaOne]
      simp only [← Char2Chowla.Part1.signZ2_add, ← map_add]
      congr 2; ring
    rw [hstep3]
    have hconst : ∀ y : F2Poly × F2Poly,
        Q y + Q (y + δ1) + Q (y + δ2) + Q (y + δ2 + δ1) =
        (AdjoinRoot.mk P δ1.2 * AdjoinRoot.mk P δ2.1 +
          AdjoinRoot.mk P δ2.2 * AdjoinRoot.mk P δ1.1) / C := fun y => by
      dsimp only [Q]
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      have h2E : (2 : AdjoinRoot P) = 0 := two_eq_zero_K
      rw [show (AdjoinRoot.mk P y.2 + c2) * (AdjoinRoot.mk P y.1 + c1) / C + 1 +
            ((AdjoinRoot.mk P y.2 + AdjoinRoot.mk P δ1.2 + c2) *
              (AdjoinRoot.mk P y.1 + AdjoinRoot.mk P δ1.1 + c1) / C + 1) +
            ((AdjoinRoot.mk P y.2 + AdjoinRoot.mk P δ2.2 + c2) *
              (AdjoinRoot.mk P y.1 + AdjoinRoot.mk P δ2.1 + c1) / C + 1) +
            ((AdjoinRoot.mk P y.2 + AdjoinRoot.mk P δ2.2 + AdjoinRoot.mk P δ1.2 + c2) *
              (AdjoinRoot.mk P y.1 + AdjoinRoot.mk P δ2.1 + AdjoinRoot.mk P δ1.1 + c1) / C + 1) =
          (((AdjoinRoot.mk P y.2 + c2) * (AdjoinRoot.mk P y.1 + c1) +
            (AdjoinRoot.mk P y.2 + AdjoinRoot.mk P δ1.2 + c2) *
              (AdjoinRoot.mk P y.1 + AdjoinRoot.mk P δ1.1 + c1) +
            (AdjoinRoot.mk P y.2 + AdjoinRoot.mk P δ2.2 + c2) *
              (AdjoinRoot.mk P y.1 + AdjoinRoot.mk P δ2.1 + c1) +
            (AdjoinRoot.mk P y.2 + AdjoinRoot.mk P δ2.2 + AdjoinRoot.mk P δ1.2 + c2) *
              (AdjoinRoot.mk P y.1 + AdjoinRoot.mk P δ2.1 + AdjoinRoot.mk P δ1.1 + c1)) / C) + 2 * 2 by ring]
      rw [h2E, zero_mul, add_zero]
      congr 1
      linear_combination
        (2 * (AdjoinRoot.mk P y.2 * AdjoinRoot.mk P y.1 + c2 * AdjoinRoot.mk P y.1 +
          AdjoinRoot.mk P y.2 * c1 + c2 * c1) +
         AdjoinRoot.mk P y.2 * AdjoinRoot.mk P δ1.1 + AdjoinRoot.mk P δ1.2 * AdjoinRoot.mk P y.1 +
         c2 * AdjoinRoot.mk P δ1.1 + AdjoinRoot.mk P δ1.2 * c1 + AdjoinRoot.mk P δ1.2 * AdjoinRoot.mk P δ1.1 +
         AdjoinRoot.mk P y.2 * AdjoinRoot.mk P δ2.1 + AdjoinRoot.mk P δ2.2 * AdjoinRoot.mk P y.1 +
         c2 * AdjoinRoot.mk P δ2.1 + AdjoinRoot.mk P δ2.2 * c1 + AdjoinRoot.mk P δ2.2 * AdjoinRoot.mk P δ2.1) * h2E
    rw [hconst x', hconst (x' + δ3), CharTwo.add_self_eq_zero, map_zero, Char2Chowla.Part1.signZ2_zero]
  · simp [deltaList_cons, deltaList_nil, deltaOne]

theorem deltaList_eq_one_of_three {G : Type*} [Add G] {f : G → ℤ}
    (hf3 : ∀ x δ1 δ2 δ3, deltaList [δ1, δ2, δ3] f x = 1)
    {ds : List G} (hds : 3 ≤ ds.length) (x : G) :
    deltaList ds f x = 1 := by
  match ds with
  | [] => simp at hds
  | [_] => simp at hds
  | [_, _] => simp at hds
  | δ1 :: δ2 :: δ3 :: rest =>
    have h3 : deltaList [δ1, δ2, δ3] f = fun _ => (1 : ℤ) := funext (fun y => hf3 y δ1 δ2 δ3)
    have hsplit : deltaList (δ1 :: δ2 :: δ3 :: rest) f x =
        deltaList rest (deltaList [δ1, δ2, δ3] f) x := by
      simp only [deltaList_cons, deltaList_nil]
    rw [hsplit, h3]
    have h1 : ∀ l : List G, ∀ y : G, deltaList l (fun _ => (1 : ℤ)) y = 1 := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons d l ih =>
        intro y; rw [deltaList_cons]
        have : deltaOne d (fun _ => (1 : ℤ)) = fun _ => 1 := funext (fun _ => by simp [deltaOne])
        rw [this, ih]
    exact h1 rest x

theorem chiMultiPK_tdual_eq {P M w : F2Poly} (hPm : P.Monic) (hPX : P ≠ Polynomial.X)
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M) (x : F2Poly × F2Poly) :
    chiMultiPK M {w} P x =
      chiMultiPK (Polynomial.X * M) {Polynomial.X * w} P (Polynomial.X * x.2, x.1) *
        quadPhaseLocal P M w (Polynomial.X * x.2, x.1) := by
  unfold chiMultiPK quadPhaseLocal
  by_cases hIrr : Irreducible P
  · rw [dite_eq_left hIrr, dite_eq_left hIrr, dite_eq_left hIrr]
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    have hσ0 : sigmaRootK P ≠ 0 := sigmaRootK_ne_zero_of_ne_X hPm hPX
    have hpc : poleCoordK P (Polynomial.X * x.2, x.1) = (sigmaRootK P) ^ 2 * poleCoordK P x := by
      unfold poleCoordK
      rw [map_mul, AdjoinRoot.mk_X, ← sigmaRootK_pow_four P]
      ring
    have heta : etaLocalK P (Polynomial.X * w) = (sigmaRootK P) ^ 2 * etaLocalK P w := by
      unfold etaLocalK
      rw [split0K_X_mul, split1K_X_mul, map_mul, AdjoinRoot.mk_X, ← sigmaRootK_pow_four P]
      ring
    have hpole_iff : poleCoordK P x ∈ poleSetK P {w} ↔
        poleCoordK P (Polynomial.X * x.2, x.1) ∈ poleSetK P {Polynomial.X * w} := by
      simp only [poleSetK, Finset.image_singleton, Finset.mem_singleton, hpc, heta]
      exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ (pow_ne_zero 2 hσ0) h⟩
    unfold chiMultiPKaux
    by_cases hp : poleCoordK P x ∈ poleSetK P {w}
    · rw [ite_eq_left hp, ite_eq_left (hpole_iff.mp hp), zero_mul]
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hpole_iff.mpr h)),
        Finset.sum_singleton, Finset.sum_singleton, ← Char2Chowla.Part1.signZ2_add]
      have hne_eta : poleCoordK P x ≠ etaLocalK P w := by simpa [poleSetK] using hp
      have hu : AdjoinRoot.mk P (x.1 + split0K w) +
          (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (x.2 + split1K w) ≠ 0 := by
        intro h0
        apply hne_eta
        apply (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp
        unfold poleCoordK etaLocalK
        simp only [map_add] at h0
        linear_combination h0
      have hadd := localPhiSimpleK_tdual_add hPm hPX hP1 hP2 hu
      have hquad_eq :
          AdjoinRoot.mk P (x.1 + split0K w) * AdjoinRoot.mk P (x.2 + split1K w) /
            ((sigmaRootK P) ^ 4 * (dLocalK P M) ^ 2) + 1 =
          (AdjoinRoot.mk P x.1 + AdjoinRoot.mk P (split0K w)) *
            (AdjoinRoot.mk P (Polynomial.X * x.2) + (sigmaRootK P) ^ 4 * AdjoinRoot.mk P (split1K w)) /
            ((sigmaRootK P) ^ 8 * (dLocalK P M) ^ 2) + 1 := by
        rw [map_add, map_add, map_mul, AdjoinRoot.mk_X, ← sigmaRootK_pow_four P]
        have hσ4 : (sigmaRootK P) ^ 4 ≠ 0 := pow_ne_zero 4 hσ0
        have hd2 : (dLocalK P M) ^ 2 ≠ 0 := pow_ne_zero 2 (dLocalK_ne_zero hP1 hP2)
        have hσ8 : (sigmaRootK P) ^ 8 ≠ 0 := pow_ne_zero 8 hσ0
        field_simp [hσ4, hσ8, hd2]
      rw [hquad_eq] at hadd
      have hX_split : Polynomial.X * (x.2 + split1K w) = Polynomial.X * x.2 + split0K (Polynomial.X * w) := by
        rw [split0K_X_mul]; ring
      have h1_split : x.1 + split0K w = x.1 + split1K (Polynomial.X * w) := by
        rw [split1K_X_mul]
      have hadd' : localPhiSimpleK P M (x.1 + split0K w) (x.2 + split1K w) +
          localPhiSimpleK P (Polynomial.X * M) (Polynomial.X * x.2 + split0K (Polynomial.X * w))
            (x.1 + split1K (Polynomial.X * w)) =
          trEF2 P ((AdjoinRoot.mk P x.1 + AdjoinRoot.mk P (split0K w)) *
            (AdjoinRoot.mk P (Polynomial.X * x.2) + (sigmaRootK P) ^ 4 * AdjoinRoot.mk P (split1K w)) /
            ((sigmaRootK P) ^ 8 * (dLocalK P M) ^ 2) + 1) := by
        simpa only [hX_split, ← h1_split] using hadd
      congr 1
      have h2z : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
      change localPhiSimpleK P M (x.1 + split0K w) (x.2 + split1K w) =
        localPhiSimpleK P (Polynomial.X * M) (Polynomial.X * x.2 + split0K (Polynomial.X * w))
          (x.1 + split1K (Polynomial.X * w)) +
        trEF2 P ((AdjoinRoot.mk P x.1 + AdjoinRoot.mk P (split0K w)) *
          (AdjoinRoot.mk P (Polynomial.X * x.2) + (sigmaRootK P) ^ 4 * AdjoinRoot.mk P (split1K w)) /
          ((sigmaRootK P) ^ 8 * (dLocalK P M) ^ 2) + 1)
      calc localPhiSimpleK P M (x.1 + split0K w) (x.2 + split1K w)
          = localPhiSimpleK P M (x.1 + split0K w) (x.2 + split1K w) +
              (localPhiSimpleK P (Polynomial.X * M) (Polynomial.X * x.2 + split0K (Polynomial.X * w))
                (x.1 + split1K (Polynomial.X * w)) +
               localPhiSimpleK P (Polynomial.X * M) (Polynomial.X * x.2 + split0K (Polynomial.X * w))
                (x.1 + split1K (Polynomial.X * w))) := by rw [h2z, add_zero]
        _ = localPhiSimpleK P (Polynomial.X * M) (Polynomial.X * x.2 + split0K (Polynomial.X * w))
              (x.1 + split1K (Polynomial.X * w)) +
            (localPhiSimpleK P M (x.1 + split0K w) (x.2 + split1K w) +
             localPhiSimpleK P (Polynomial.X * M) (Polynomial.X * x.2 + split0K (Polynomial.X * w))
              (x.1 + split1K (Polynomial.X * w))) := by ring
        _ = _ := by rw [hadd']
  · rw [dite_eq_right hIrr, dite_eq_right hIrr, dite_eq_right hIrr, zero_mul]

end QuadPhaseTransport

section MultifibreVdcQuad

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def subBoxSumQuadK (data : FibreSplitDataK K) (fQuad : (K[X] × K[X]) → ℤ) : ℤ :=
  ∑ x ∈ subBoxK data.α data.β data.x₀,
    data.fR x * fQuad x * (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x) *
      chiProdK data.compM data.compU data.Qstar x

private theorem listProd_weight_mul_card_Q {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
  rw [card_listProd]
  induction Ys with
  | nil => simp
  | cons Z Zs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hZ : (0 : ℝ) < (subgroupCard Z : ℝ) := by exact_mod_cast subgroupCard_pos Z
    calc (1 / (subgroupCard Z : ℝ) * (Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod) *
          ((subgroupCard Z : ℝ) * (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod)
        = (1 / (subgroupCard Z : ℝ) * (subgroupCard Z : ℝ)) *
          ((Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod *
            (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
      _ = 1 := by rw [one_div_mul_cancel hZ.ne', ih, mul_one]

private theorem vdc_bin_vaporization_pt_quad (data : FibreSplitDataK K)
    (ht1 : 1 ≤ data.t)
    (fQuad : (K[X] × K[X]) → ℤ)
    (hfQ3 : ∀ x δ1 δ2 δ3, deltaList [δ1, δ2, δ3] fQuad x = 1)
    [Fintype (GBoxK K data.α data.β)]
    {ds : List (GBoxK K data.α data.β)}
    (hds : ds ∈ listProd (subgroupRK data.α data.β data.R :: binSubgroupListK data)) :
    let fQBQ : GBoxK K data.α data.β → ℝ := fun g =>
      ((fQuad (data.x₀ + gboxValK g) *
        (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) (data.x₀ + gboxValK g)) *
        chiProdK data.compM data.compU data.Qstar (data.x₀ + gboxValK g) : ℤ) : ℝ)
    |(∑ g : GBoxK K data.α data.β, deltaListR ds fQBQ g) / (qK K : ℝ) ^ data.mBox| ≤
      data.E_ind +
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox| := by
  intro fQBQ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
  let fB : (K[X] × K[X]) → ℤ := fun x => ∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x
  let fQ : (K[X] × K[X]) → ℤ := chiProdK data.compM data.compU data.Qstar
  have hlen_ds : ds.length = data.kSteps := by
    rw [mem_listProd_length hds]; simp [Ys, binSubgroupListK_length, FibreSplitDataK.kSteps]
  have hlen3 : 3 ≤ (ds.map gboxValK).length := by
    rw [List.length_map, hlen_ds]; unfold FibreSplitDataK.kSteps; omega
  have hdl_shift : ∀ (l : List (GBoxK K data.α data.β)) (h : (K[X] × K[X]) → ℤ) (g : GBoxK K data.α data.β),
      deltaListR l (fun u => (h (data.x₀ + gboxValK u) : ℝ)) g =
        (deltaList (l.map gboxValK) h (data.x₀ + gboxValK g) : ℝ) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons d l ih =>
      intro h g; simp only [List.map_cons, deltaListR, deltaList_cons]
      have h1 : deltaOneR d (fun u => (h (data.x₀ + gboxValK u) : ℝ)) =
          fun u => (deltaOne (gboxValK d) h (data.x₀ + gboxValK u) : ℝ) := by
        ext u; dsimp only [deltaOneR, deltaOne]; rw [gboxValK_add, ← add_assoc]; push_cast; rfl
      rw [h1]; exact ih (deltaOne (gboxValK d) h) g
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; unfold subBoxK
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hfQBQ_eq : (∑ g : GBoxK K data.α data.β, deltaListR ds fQBQ g) =
      ∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ) := by
    have h1 : ∀ g, deltaListR ds fQBQ g =
        (deltaList (ds.map gboxValK) fB (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK) fQ (data.x₀ + gboxValK g) : ℝ) := fun g => by
      change deltaListR ds (fun u => ((fQuad (data.x₀ + gboxValK u) * fB (data.x₀ + gboxValK u) *
        fQ (data.x₀ + gboxValK u) : ℤ) : ℝ)) g = _
      rw [hdl_shift ds (fun x => fQuad x * fB x * fQ x) g, deltaList_mul, deltaList_mul,
        deltaList_eq_one_of_three hfQ3 hlen3, one_mul]
      push_cast; rfl
    simp_rw [h1]
    exact hsum_box (fun x => (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ))
  rw [hfQBQ_eq]
  have hdiff_le : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
      (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| ≤
      (qK K : ℝ) ^ data.mBox * data.E_ind := by
    rw [← Finset.sum_sub_distrib]
    have hQ1 : ∀ x, |(deltaList (ds.map gboxValK) fQ x : ℝ)| ≤ 1 := fun x => by
      have h1 : ∀ y, |fQ y| ≤ 1 := fun y => by
        unfold fQ chiProdK; rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiPK_le_one _ _ _ _)).trans_eq Finset.prod_const_one
      exact_mod_cast deltaList_abs_le_one (ds.map gboxValK) h1 x
    have htri : |∑ x ∈ subBoxK data.α data.β data.x₀,
        ((deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ) -
          (deltaList (ds.map gboxValK) fQ x : ℝ))| ≤
        ∑ x ∈ subBoxK data.α data.β data.x₀,
          |(1 : ℝ) - ∏ r : Fin data.t,
            (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
      have hfB_prod : (deltaList (ds.map gboxValK) fB x : ℝ) =
          ∏ r : Fin data.t, (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ) := by
        unfold fB; rw [deltaList_finset_prod]; push_cast; rfl
      rw [hfB_prod, show (∏ r : Fin data.t, (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ)) *
          (deltaList (ds.map gboxValK) fQ x : ℝ) - (deltaList (ds.map gboxValK) fQ x : ℝ) =
          -((1 : ℝ) - ∏ r : Fin data.t, (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ)) *
            (deltaList (ds.map gboxValK) fQ x : ℝ) by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (hQ1 x) (abs_nonneg _)).trans_eq (mul_one _)
    have h3 : ∀ r : Fin data.t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
        (ds.map gboxValK).Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
        δ₁ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₂ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₃ ∈ frobNormSubspaceK data.α data.β (data.B r) := by
      intro r
      have hlen_Ys : Ys.length = 3 * data.t + 1 := by simp [Ys, binSubgroupListK_length]
      have hlen_ds' : ds.length = 3 * data.t + 1 := hlen_ds
      have hmem_fn : ∀ q : Fin 3, gboxValK (ds[1 + (3 * r.1 + q.1)]'(by omega)) ∈
          frobNormSubspaceK data.α data.β (data.B r) := fun q => by
        have hg := mem_listProd_getElem hds (1 + (3 * r.1 + q.1)) (by omega)
        have hYg : Ys[1 + (3 * r.1 + q.1)]'(by omega) = subgroupFNK data.α data.β (data.B r) := by
          simpa [Ys, show 1 + (3 * r.1 + q.1) = (3 * r.1 + q.1) + 1 by omega] using binSubgroupListK_getElem data r q
        rw [hYg] at hg
        exact (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) (by have := data.hBdeg r; omega) _).mpr
          ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hg⟩
      set L := ds.map gboxValK
      have hLlen : L.length = 3 * data.t + 1 := by simp [L, hlen_ds, FibreSplitDataK.kSteps]
      set i0 := 1 + 3 * r.1; set pre := L.take i0; set suf := L.drop (i0 + 3)
      have hsplit : L = pre ++ [L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega)] ++ suf := by
        have h0 := (List.take_append_drop i0 L).symm
        have h1 := List.drop_eq_getElem_cons (i := i0) (l := L) (by omega)
        have h2 := List.drop_eq_getElem_cons (i := i0 + 1) (l := L) (by omega)
        have h3' := List.drop_eq_getElem_cons (i := i0 + 2) (l := L) (by omega)
        rw [h3'] at h2; rw [h2] at h1; rw [h1] at h0
        simp only [pre, suf, List.append_assoc] at h0 ⊢; exact h0
      refine ⟨pre ++ suf, L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega), ?_,
        by simpa [L, i0] using hmem_fn ⟨0, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨1, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨2, by omega⟩⟩
      conv_lhs => rw [hsplit, List.append_assoc]
      rw [List.append_assoc]; exact List.Perm.append_left pre List.perm_append_comm
    have hl1 := lem_3step_cubic_annihilation_l1_multi_Fq data.hbal data.x₀ data.compM data.compU
      data.B data.hBm (fun r => by have := data.hBdeg r; omega) data.hB_U (ds.map gboxValK) h3
    rw [List.length_map, hlen_ds] at hl1
    have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
    have hmul_l1 : (∑ x ∈ subBoxK data.α data.β data.x₀,
        |(1 : ℝ) - ∏ r : Fin data.t, (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ)|) ≤
        (qK K : ℝ) ^ data.mBox * data.E_ind := by
      have := mul_le_mul_of_nonneg_left hl1 hqm_pos.le
      change _ ≤ (qK K : ℝ) ^ data.mBox * _ at this
      have hcancel : (qK K : ℝ) ^ data.mBox * (1 / (qK K : ℝ) ^ (data.α + data.β)) = 1 := by
        unfold FibreSplitDataK.mBox; field_simp [hqpos.ne']
      rw [← mul_assoc, hcancel, one_mul] at this; exact this
    exact htri.trans hmul_l1
  have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
  calc |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox|
      ≤ |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
          (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| / (qK K : ℝ) ^ data.mBox +
        |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
        rw [abs_div, abs_div, abs_of_pos hqm_pos, ← add_div]
        have htri_top :
            |∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)| ≤
              |(∑ x ∈ subBoxK data.α data.β data.x₀,
                  (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
                (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| +
              |∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)| := by
          simpa using abs_add_le
            ((∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
              ∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))
            (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))
        exact div_le_div_of_nonneg_right htri_top hqm_pos.le
    _ ≤ data.E_ind + |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
        exact add_le_add (by rw [div_le_iff₀ hqm_pos, mul_comm]; exact hdiff_le) (le_refl _)

private theorem vdc_phase_vaporization_step_quad (data : FibreSplitDataK K)
    (ht1 : 1 ≤ data.t)
    (fQuad : (K[X] × K[X]) → ℤ)
    (hfQ3 : ∀ x δ1 δ2 δ3, deltaList [δ1, δ2, δ3] fQuad x = 1)
    [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (|(subBoxSumQuadK data fQuad : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK FibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hk_eq : (binSubgroupListK data).length + 1 = data.kSteps := by rw [binSubgroupListK_length]; rfl
  let gR : GBoxK K data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxValK g) : ℝ)
  let fQBQ : GBoxK K data.α data.β → ℝ := fun g =>
    ((fQuad (data.x₀ + gboxValK g) *
      (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) (data.x₀ + gboxValK g)) *
      chiProdK data.compM data.compU data.Qstar (data.x₀ + gboxValK g) : ℤ) : ℝ)
  have hsum_eq : (subBoxSumQuadK data fQuad : ℝ) = ∑ g : GBoxK K data.α data.β, gR g * fQBQ g := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxSumQuadK subBoxK; rw [Finset.sum_image]
    · push_cast; refine Finset.sum_congr rfl (fun g _ => ?_)
      have hadd : (data.x₀.1 + g.1.1, data.x₀.2 + g.2.1) = data.x₀ + gboxValK g := rfl
      rw [hadd]; dsimp only [gR, fQBQ]; push_cast; ring
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hgR_inv : ∀ g y, y ∈ subgroupRK data.α data.β data.R → gR (g + y) = gR g := by
    intro g y ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩; dsimp only [gR]; congr 1
    have hxy : data.x₀ + gboxValK (g + y) =
        ((data.x₀ + gboxValK g).1 + data.R * t₁, (data.x₀ + gboxValK g).2 + data.R * t₂) := by
      ext <;> simp [gboxValK, ht₁, ht₂, add_assoc]
    rw [hxy, data.hfR_inv]
  have hCS := weightedIteratedSubgroupCS (subgroupRK data.α data.β data.R) (binSubgroupListK data)
    gR fQBQ (fun g => by dsimp only [gR]; exact_mod_cast data.hfR_abs _) hgR_inv
  rw [← hsum_eq, hGcard, hk_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.mBox)] at hCS
  have hprod_one := listProd_weight_mul_card_Q Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  calc (|(subBoxSumQuadK data fQuad : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind +
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) / (qK K : ℝ) ^ data.mBox|) :=
        hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          vdc_bin_vaporization_pt_quad data ht1 fQuad hfQ3 hds)) hprod_nn)
    _ = data.E_ind + (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        congr 1; rw [← mul_assoc, hprod_one, one_mul]

private theorem vdc_div_prob_bound_Q (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)] :
    let YQ := subgroupFNK data.α data.β data.Qstar
    (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ),
        if δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2 then (1 : ℝ) else 0) ≤ data.divTerm := by
  intro YQ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hYQ_card : (subgroupCard YQ : ℝ) = (qK K : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    exact_mod_cast card_subgroupFNK data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hsum_le : (∑ δk ∈ Finset.univ.filter (· ∈ YQ),
      if δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2 then (1 : ℝ) else 0) ≤
      ∑ P ∈ irredSuppK data.Qstar,
        (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) := by
    calc _ ≤ ∑ δk ∈ Finset.univ.filter (· ∈ YQ), ∑ P ∈ irredSuppK data.Qstar,
              if δk ≠ 0 ∧ P ∣ (gboxValK δk).2 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum (fun δk _ => ?_)
          by_cases h : δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
          · rw [ite_eq_left h]; obtain ⟨h0, P, hP, hPd⟩ := h
            simpa [h0, hPd] using Finset.single_le_sum
              (f := fun Q => if δk ≠ 0 ∧ Q ∣ (gboxValK δk).2 then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hP
          · rw [ite_eq_right h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      _ = ∑ P ∈ irredSuppK data.Qstar,
            (((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxValK δk).2)).card : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun P _ => ?_)
          exact_mod_cast Finset.card_le_card_of_injOn gboxValK (fun δk hδk => by
            have hm := Finset.mem_filter.mp hδk
            have hQmem : gboxValK δk ∈ frobNormSubspaceK data.α data.β data.Qstar :=
              (mem_frobNormSubspaceK_iff data.hbal data.hQmon (le_of_lt data.hQdeg_lt) _).mpr
                ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, (Finset.mem_filter.mp hm.1).2⟩
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hQmem, fun h0 => hm.2.1 (gboxValK_injective h0), hm.2.2⟩))
            (fun _ _ _ _ h => gboxValK_injective h)
  calc _ ≤ (1 / (subgroupCard YQ : ℝ)) * ∑ P ∈ irredSuppK data.Qstar,
            (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ ∑ P ∈ irredSuppK data.Qstar, (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun P hP => ?_)
        have hcard := card_frobNormK_dvd_snd_le (α := data.α) (β := data.β) data.hQmon data.hQsqf hP
        have hcardR : (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) *
            (qK K : ℝ) ^ P.natDegree ≤ (subgroupCard YQ : ℝ) := by rw [hYQ_card]; exact_mod_cast hcard
        have hpow_le : (qK K : ℝ) ^ data.j₀ ≤ (qK K : ℝ) ^ P.natDegree :=
          pow_le_pow_right₀ hqge1 (le_of_lt (data.hQ_good P hP).2.2.1)
        rw [zpow_neg, zpow_natCast, one_div, inv_mul_le_iff₀ hYQpos, ← div_eq_mul_inv,
          le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.j₀)]
        exact (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)).trans hcardR
    _ = data.divTerm := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

private def isStabDegAtQ (data : FibreSplitDataK K) (ds : List (GBoxK K data.α data.β)) : Prop :=
  ∃ P ∈ irredSuppK data.Qstar, ∃ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    iterSymmDiff ((ds.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P)) = ∅

private def isBadStabStepQ (data : FibreSplitDataK K) (P : K[X])
    (pre : List (GBoxK K data.α data.β)) (y : GBoxK K data.α data.β) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    let Sprev := iterSymmDiff ((pre.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P))
    Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev

private theorem vdc_stab_fiber_bound_Q (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)]
    {P : K[X]} (hP : P ∈ irredSuppK data.Qstar)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (j : Fin (subgroupRK data.α data.β data.R :: binSubgroupListK data).length)
    (t : AdjoinRoot P) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => poleCoordK P (gboxValK y) = t)).card : ℝ) ≤
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
      (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hPr := prime_of_mem_irredSuppK hP
  have hPm := monic_of_mem_irredSuppK hP
  have hPQ : P ∣ data.Qstar := (dvd_iff_multK_pos hPm hPr data.hQmon.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
  have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
  obtain ⟨tpoly, rfl⟩ := AdjoinRoot.mk_surjective t
  have hdvd_of_eq : ∀ y : GBoxK K data.α data.β, poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly →
      P ∣ frobNormMapK (gboxValK y) - tpoly ^ 2 := fun y heq => by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoordK_sq P (gboxValK y), heq, sub_self]
  have hqP_le : (qK K : ℝ) ^ (-(P.natDegree : ℤ)) ≤ (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hPj0)
  rcases j with ⟨jval, hjlt⟩
  cases jval with
  | zero =>
    have hcprRP : IsCoprime data.R P := by
      obtain ⟨q', hq'⟩ := hPQ; have hcop := data.hcopRQ; rw [hq'] at hcop; exact IsCoprime.of_mul_right_left hcop
    have hcardY : (subgroupCard (Ys[0]) : ℝ) = (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
      exact_mod_cast card_subgroupRK data.hRm data.hRdegA data.hRdegB
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
        qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
          ((rSubspaceK data.α data.β data.R).filter (fun δ => P ∣ frobNormMapK δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxValK (fun y hy => ?_) (fun _ _ _ _ h => gboxValK_injective h)
        have hm := Finset.mem_filter.mp hy; obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.mp hm.1).2
        have ham : a ∈ Polynomial.degreeLT K (data.α - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases ha0 : a = 0
          · rw [ha0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.1.2
            rw [ha, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero ha0),
              Polynomial.natDegree_mul data.hRm.ne_zero ha0] at hlt
            have hnat : data.R.natDegree + a.natDegree < data.α := WithBot.coe_lt_coe.mp hlt
            rw [Polynomial.degree_eq_natDegree ha0]; exact_mod_cast (show a.natDegree < data.α - data.R.natDegree by omega)
        have hbm : b ∈ Polynomial.degreeLT K (data.β - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases hb0 : b = 0
          · rw [hb0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.2.2
            rw [hb, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero hb0),
              Polynomial.natDegree_mul data.hRm.ne_zero hb0] at hlt
            have hnat : data.R.natDegree + b.natDegree < data.β := WithBot.coe_lt_coe.mp hlt
            rw [Polynomial.degree_eq_natDegree hb0]; exact_mod_cast (show b.natDegree < data.β - data.R.natDegree by omega)
        let _ : Fintype (Polynomial.degreeLT K (data.α - data.R.natDegree)) := fintypeDegreeLTK K _
        let _ : Fintype (Polynomial.degreeLT K (data.β - data.R.natDegree)) := fintypeDegreeLTK K _
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(⟨a, ham⟩, ⟨b, hbm⟩), Finset.mem_univ _, Prod.ext ha.symm hb.symm⟩, hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_rSubspaceK_congr_le data.hbal data.hRm hPm hcprRP data.hRdegA data.hRdegB tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - 2 * data.R.natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
          ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) *
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) = 1 := by
      have hsub : (-(↑data.mBox - 2 * ↑data.R.natDegree : ℤ)) = -((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ) := by
        have := data.hRdegA; have := data.hRdegB; unfold FibreSplitDataK.mBox; omega
      rw [hsub, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree =
        (qK K : ℝ) ^ (-(P.natDegree : ℤ)) * (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      rw [zpow_neg, zpow_natCast]; ring
    have hmb_nn := data.maxBinInv_nonneg
    nlinarith [hqP_le, h1eq, hdiv_eq, show (0 : ℝ) ≤ (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) by positivity]
  | succ j' =>
    have hj'lt : j' < 3 * data.t := by
      have hlen : (subgroupRK data.α data.β data.R :: binSubgroupListK data).length = 3 * data.t + 1 := by
        simp [binSubgroupListK_length]
      omega
    set r : Fin data.t := ⟨j' / 3, by omega⟩; set q : Fin 3 := ⟨j' % 3, Nat.mod_lt _ (by decide)⟩
    have hYeq : Ys[j' + 1] = subgroupFNK data.α data.β (data.B r) := by
      have hidx : 3 * r.1 + q.1 = j' := Nat.div_add_mod j' 3
      simpa [Ys, hidx] using binSubgroupListK_getElem data r q
    have hBd : (data.B r).natDegree ≤ data.mBox := by have := data.hBdeg r; unfold FibreSplitDataK.mBox; omega
    have hcardY : (subgroupCard (Ys[j' + 1]) : ℝ) = (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
      rw [hYeq]; exact_mod_cast card_subgroupFNK data.hbal (data.hBm r) hBd
    have hcprBP : IsCoprime (data.B r) P := by
      obtain ⟨q', hq'⟩ := hPQ; have hcop := data.hcopBQ r; rw [hq'] at hcop; exact IsCoprime.of_mul_right_left hcop
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
        qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
          ((frobNormSubspaceK data.α data.β (data.B r)).filter (fun δ => P ∣ frobNormMapK δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxValK (fun y hy => ?_) (fun _ _ _ _ h => gboxValK_injective h)
        have hm := Finset.mem_filter.mp hy
        have hBmem : y ∈ subgroupFNK data.α data.β (data.B r) := by rw [← hYeq]; exact (Finset.mem_filter.mp hm.1).2
        have hfmem : gboxValK y ∈ frobNormSubspaceK data.α data.β (data.B r) :=
          (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) hBd _).mpr
            ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hBmem⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfmem, hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_frobNormK_congr_le data.hbal (data.hBm r) hPm hcprBP hBd tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - (data.B r).natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
          ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) *
        (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) = 1 := by
      have hsub : (-(↑data.mBox - ↑(data.B r).natDegree : ℤ)) = -((data.mBox - (data.B r).natDegree : ℕ) : ℤ) := by omega
      rw [hsub, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree =
        (qK K : ℝ) ^ (-(P.natDegree : ℤ)) * (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      rw [zpow_neg, zpow_natCast]; ring
    have hle_max := data.le_maxBinInv r
    have hRnn : (0 : ℝ) ≤ (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) := zpow_nonneg hqpos.le _
    nlinarith [hqP_le, h1eq, hdiv_eq, hle_max, hRnn,
      show (0 : ℝ) ≤ (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) by positivity]

private theorem vdc_stab_single_step_bound_Q (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)]
    {P : K[X]} (hP : P ∈ irredSuppK data.Qstar)
    (j : Fin (subgroupRK data.α data.β data.R :: binSubgroupListK data).length)
    (pre : List (GBoxK K data.α data.β)) (hpre : pre.length = j.1) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => isBadStabStepQ data P pre y)).card : ℝ) ≤
      (2 : ℝ) ^ j.1 * (data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
          (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
        (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys
  have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  set Yj : Finset (GBoxK K data.α data.β) := Finset.univ.filter (· ∈ Ys[j.1])
  set Sprev := iterSymmDiff ((pre.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P))
  refine (Nat.cast_le.mpr (Finset.card_le_card (fun y hy => by
    have hm := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨hm.1, hm.2 hIrr⟩))).trans ?_
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  by_cases hne : Sprev.Nonempty
  · have hstab_card : (poleStab Sprev).card ≤ 2 ^ j.1 * data.L := by
      calc (poleStab Sprev).card ≤ Sprev.card := card_poleStab_le hne
        _ ≤ 2 ^ ((pre.map gboxValK).map (poleCoordK P)).length * (poleSetK P (data.compU P)).card := card_iterSymmDiff_le _ _
        _ ≤ 2 ^ j.1 * data.L := by
            rw [List.length_map, List.length_map, hpre]
            exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (data.hQ_good P hP).2.2.2.2.1)
    have hunion : (Yj.filter (fun y => Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev)).card ≤
        ∑ t ∈ poleStab Sprev, (Yj.filter (fun y => poleCoordK P (gboxValK y) = t)).card := by
      refine (Finset.card_le_card (fun y hy => ?_)).trans Finset.card_biUnion_le
      have hm := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨poleCoordK P (gboxValK y), hm.2.2, Finset.mem_filter.mpr ⟨hm.1, rfl⟩⟩
    have hsumR : ((Yj.filter (fun y => Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev)).card : ℝ) ≤
        ∑ t ∈ poleStab Sprev, ((Yj.filter (fun y => poleCoordK P (gboxValK y) = t)).card : ℝ) :=
      (Nat.cast_le.mpr hunion).trans_eq (Nat.cast_sum _ _)
    set B := ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
      (subgroupCard (Ys[j.1]) : ℝ)
    have hBnn : 0 ≤ B := mul_nonneg
      (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
      (Nat.cast_nonneg _)
    calc _ ≤ ∑ _t ∈ poleStab Sprev, B := hsumR.trans (Finset.sum_le_sum (fun t _ => vdc_stab_fiber_bound_Q data hP j t))
      _ = ((poleStab Sprev).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ j.1 * (data.L : ℝ)) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hstab_card) hBnn
      _ = _ := by dsimp only [B]; ring
  · have hemp : Yj.filter (fun y => Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; exact hne (Finset.mem_filter.mp hy).2.1
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg))
      (Nat.cast_nonneg _)

private theorem listProd_union_prob_le_Q {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {α : Type*} [DecidableEq α] (Ys : List (AddSubgroup G)) (S : Finset α)
    (FullBad : List G → Prop) (StepBad : α → List G → G → Prop) (bound : α → Fin Ys.length → ℝ)
    (hpt : ∀ ds ∈ listProd Ys, (if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0)
    (hstep : ∀ P ∈ S, ∀ j : Fin Ys.length, ∀ pre : List G, pre.length = j.1 →
      (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => StepBad P pre y)).card : ℝ) ≤
        bound P j * (subgroupCard (Ys[j.1]) : ℝ)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j := by
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hunion : (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
    calc _ ≤ ∑ ds ∈ listProd Ys, ∑ P ∈ S, ∑ j : Fin Ys.length,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
      _ = ∑ P ∈ S, ∑ j : Fin Ys.length, ∑ ds ∈ listProd Ys,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]))
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ P ∈ S, ∑ j : Fin Ys.length,
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) :=
        mul_le_mul_of_nonneg_left hunion hprod_nn
    _ = ∑ P ∈ S, ∑ j : Fin Ys.length, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    _ ≤ ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j :=
        Finset.sum_le_sum (fun P hP => Finset.sum_le_sum (fun j _ =>
          listProd_prefix_prob_le Ys j.1 j.2 (StepBad P) (bound P j) (hstep P hP j)))

private theorem vdc_stab_prob_bound_Q (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if isStabDegAtQ data ds then (1 : ℝ) else 0) ≤ data.stabTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hpt : ∀ ds ∈ listProd Ys, (if isStabDegAtQ data ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, isBadStabStepQ data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
    intro ds hds; by_cases hst : isStabDegAtQ data ds
    · rw [ite_eq_left hst]; obtain ⟨P, hP, hIrr, hemp⟩ := hst
      let _ : Fact (Irreducible P) := ⟨hIrr⟩
      let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      have hUne : (poleSetK P (data.compU P)).Nonempty := Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
      obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty _ hUne hemp
      have hlen_ds : ds.length = Ys.length := mem_listProd_length hds
      have hjlt : j.1 < Ys.length := by have := j.2; simp [hlen_ds] at this; exact this
      have hj_ok : ∃ h : j.1 < ds.length, isBadStabStepQ data P (ds.take j.1) ds[j.1] := by
        refine ⟨by omega, fun _ => ?_⟩
        have h1 : (((ds.map gboxValK).map (poleCoordK P)).take j.1) = ((ds.take j.1).map gboxValK).map (poleCoordK P) := by
          rw [List.map_take, List.map_take]
        have h2 : ((ds.map gboxValK).map (poleCoordK P))[j.1] = poleCoordK P (gboxValK ds[j.1]) := by simp
        rw [h1] at hjne hjmem; rw [h2] at hjmem; exact ⟨hjne, hjmem⟩
      have hle1 : (1 : ℝ) ≤ ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepQ data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0 := by
        have hterm := Finset.single_le_sum (f := fun i : Fin Ys.length =>
          if ∃ h : i.1 < ds.length, isBadStabStepQ data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨j.1, hjlt⟩ : Fin Ys.length))
        rwa [ite_eq_left hj_ok] at hterm
      exact hle1.trans (Finset.single_le_sum (f := fun Q => ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepQ data Q (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hP)
    · rw [ite_eq_right hst]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hmain := listProd_union_prob_le_Q Ys (irredSuppK data.Qstar) (isStabDegAtQ data) (isBadStabStepQ data)
    (fun _ j => (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))
    hpt (fun P hP j pre hpre => vdc_stab_single_step_bound_Q data hP j pre hpre)
  have hgeom : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) ≤ (2 : ℝ) ^ data.kSteps := by
    have hlen : Ys.length = data.kSteps := by simp [Ys, binSubgroupListK_length, FibreSplitDataK.kSteps]
    have hsum : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) = (2 : ℝ) ^ Ys.length - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => (2 : ℝ) ^ n)]
      have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) Ys.length; linarith
    rw [hsum, hlen]; linarith
  have hnn : 0 ≤ (data.L : ℝ) * ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
      (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
  have hsum_j : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) =
      (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) * ((data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine hmain.trans ?_; simp_rw [hsum_j, Finset.sum_const, nsmul_eq_mul]
  unfold FibreSplitDataK.stabTerm FibreSplitDataK.omegaStar
  calc _ ≤ ((irredSuppK data.Qstar).card : ℝ) * ((2 : ℝ) ^ data.kSteps * ((data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hnn) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem vdc_final_strata_pt_Q (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)]
    {ds : List (GBoxK K data.α data.β)}
    (hds : ds ∈ listProd (subgroupRK data.α data.β data.R :: binSubgroupListK data))
    {δk : GBoxK K data.α data.β} (hδk : δk ∈ Finset.univ.filter (· ∈ subgroupFNK data.α data.β data.Qstar)) :
    let isDivDeg : GBoxK K data.α data.β → Prop := fun d =>
      d ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK d).2
    |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
      (qK K : ℝ) ^ data.mBox| ≤
      (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
        (if isStabDegAtQ data ds then (1 : ℝ) else 0) + data.walshTerm := by
  intro isDivDeg
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
  have htriv : |(∑ x ∈ subBoxK data.α data.β data.x₀,
      (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
      (qK K : ℝ) ^ data.mBox| ≤ 1 := by
    have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
    rw [abs_div, abs_of_pos hqm, div_le_one hqm]
    calc _ ≤ ∑ _x ∈ subBoxK data.α data.β data.x₀, (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => by
            have h1 : ∀ y, |chiProdK data.compM data.compU data.Qstar y| ≤ 1 := fun y => by
              unfold chiProdK; rw [Finset.abs_prod]
              exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiPK_le_one _ _ _ _)).trans_eq Finset.prod_const_one
            exact_mod_cast deltaList_abs_le_one _ h1 x))
      _ = (qK K : ℝ) ^ data.mBox := by simp [card_subBoxK, FibreSplitDataK.mBox]
  have hw_nn : 0 ≤ data.walshTerm := by
    unfold FibreSplitDataK.walshTerm; exact mul_nonneg (pow_nonneg (by positivity) _) (zpow_nonneg hqpos.le _)
  by_cases h0 : δk = 0
  · rw [ite_eq_left h0]
    have h1 : 0 ≤ if isDivDeg δk then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have h2 : 0 ≤ if isStabDegAtQ data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith
  · by_cases hdiv : isDivDeg δk
    · rw [ite_eq_left hdiv, ite_eq_right h0]
      have h2 : 0 ≤ if isStabDegAtQ data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hst : isStabDegAtQ data ds
      · rw [ite_eq_left hst, ite_eq_right h0, ite_eq_right hdiv]; linarith
      · have hku : data.Qstar ∣ frobNormMapK (gboxValK δk) := (Finset.mem_filter.mp hδk).2
        have hgood : ∀ P ∈ irredSuppK data.Qstar,
            P ∣ data.compM P ∧ ¬ (P ^ 2 ∣ data.compM P) ∧ (data.compU P).card ≤ data.L ∧
            (∀ u₁ ∈ data.compU P, ∀ u₂ ∈ data.compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
            ¬ (P ∣ (gboxValK δk).2) ∧
            ∀ (hIrr : Irreducible P),
              let _ : Fact (Irreducible P) := ⟨hIrr⟩
              let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
              let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
              (iterSymmDiff ((ds.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P))).Nonempty := by
          intro P hP; obtain ⟨hP1, hP2, _, _, hUL, hUinj⟩ := data.hQ_good P hP
          exact ⟨hP1, hP2, hUL, hUinj, fun hPd => hdiv ⟨h0, P, hP, hPd⟩,
            fun hIrr => Finset.nonempty_iff_ne_empty.mpr (fun hemp => hst ⟨P, hP, hIrr, hemp⟩)⟩
        have hlen_ds : (ds.map gboxValK).length = data.kSteps := by
          rw [List.length_map, mem_listProd_length hds]; simp [Ys, binSubgroupListK_length, FibreSplitDataK.kSteps]
        have hb := abs_subBoxK_delta_chiProdK_le data.x₀ data.compM data.compU
          data.hQmon data.hQsqf data.hQdegA data.hQdegB (ds.map gboxValK) (gboxValK δk) hku hgood
        rw [hlen_ds] at hb
        have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
        have hbr : |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox| ≤ data.walshTerm := by
          rw [abs_div, abs_of_pos hqm, div_le_iff₀ hqm]
          refine hb.trans_eq ?_; unfold FibreSplitDataK.walshTerm FibreSplitDataK.omegaStar FibreSplitDataK.mBox
          have hle : data.Qstar.natDegree ≤ data.α + data.β := le_of_lt data.hQdeg_lt
          have hsub_int : (-(↑(data.α + data.β) - ↑data.Qstar.natDegree : ℤ)) =
              -((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ) := by omega
          have hpow : (qK K : ℝ) ^ (-((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ)) *
              (qK K : ℝ) ^ (data.α + data.β) = (qK K : ℝ) ^ data.Qstar.natDegree := by
            rw [zpow_neg, zpow_natCast, show (qK K : ℝ) ^ (data.α + data.β) =
              (qK K : ℝ) ^ (data.α + data.β - data.Qstar.natDegree) * (qK K : ℝ) ^ data.Qstar.natDegree by
                rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp [hqpos.ne']
          rw [hsub_int]
          linear_combination (((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ (irredSuppK data.Qstar).card) * hpow.symm
        rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_right hst]; linarith

private theorem vdc_final_Qstar_and_strata_Q (data : FibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set YQ := subgroupFNK data.α data.β data.Qstar
  have hYQ_card : (subgroupCard YQ : ℝ) = (qK K : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    exact_mod_cast card_subgroupFNK data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQ_card_filt : ((Finset.univ.filter (· ∈ YQ)).card : ℝ) = (subgroupCard YQ : ℝ) := rfl
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK FibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hprod_one := listProd_weight_mul_card_Q Ys
  have hLP_ne : (listProd Ys).Nonempty := Finset.card_pos.mp (by
    by_contra hle; push Not at hle
    have h0 : ((listProd Ys).card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hle
    rw [h0, mul_zero] at hprod_one; norm_num at hprod_one)
  have hLP_pos : (0 : ℝ) < ((listProd Ys).card : ℝ) := by exact_mod_cast hLP_ne.card_pos
  have hprod_eq_inv : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod =
      1 / ((listProd Ys).card : ℝ) := by rw [eq_div_iff hLP_pos.ne']; exact hprod_one
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod := by rw [hprod_eq_inv]; positivity
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxK; rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hsq_le : ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
          ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
    have hjen := avg_pow_two_pow_le (listProd Ys) hLP_ne (fun ds =>
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox|) (fun _ _ => abs_nonneg _) 1
    simp only [pow_one] at hjen
    rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds _ => ?_)) (by positivity)
    let fds : GBoxK K data.α data.β → ℝ := fun g =>
      (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU data.Qstar) (data.x₀ + gboxValK g) : ℝ)
    have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
    simp only [one_mul, hGcard] at hcs1
    rw [hsum_box (fun x => (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU data.Qstar) x : ℝ))] at hcs1
    refine hcs1.trans_eq ?_; congr 1
    refine Finset.sum_congr rfl (fun δk _ => ?_); congr 2
    have heq_in : ∀ g, deltaOneR δk fds g =
        (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar)
          (data.x₀ + gboxValK g) : ℝ) := fun g => by
      dsimp only [deltaOneR, fds]; rw [deltaList_append, deltaList_cons, deltaList_nil]
      unfold deltaOne; rw [gboxValK_add, ← add_assoc]; push_cast; rfl
    simp_rw [heq_in]
    exact hsum_box (fun x =>
      (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ))
  let isDivDeg : GBoxK K data.α data.β → Prop := fun δk =>
    δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
  have hdiag : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) ≤ data.diagTerm := by
    have hsum1 : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, YQ.zero_mem⟩) hnot
    rw [hsum1, mul_one, hYQ_card]; unfold FibreSplitDataK.diagTerm
    have hsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
      have := data.hQdeg_lt; unfold FibreSplitDataK.mBox at *; omega
    rw [hsub, zpow_neg, zpow_natCast, one_div]
  have hdiv_b := vdc_div_prob_bound_Q data
  have hstab_b := vdc_stab_prob_bound_Q data
  have havg_const : ∀ c : ℝ, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hYQ_card_filt]; field_simp [hYQpos.ne']
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
            ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
              ((if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
                (if isStabDegAtQ data ds then (1 : ℝ) else 0) + data.walshTerm) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun δk hδk => vdc_final_strata_pt_Q data hds hδk)) (by positivity))) hprod_nn)
    _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
        (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (∑ ds ∈ listProd Ys, if isStabDegAtQ data ds then (1 : ℝ) else 0) + data.walshTerm := by
        simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]
        simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
    _ ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by linarith

theorem prop_multifibre_vdc_quad_K (data : FibreSplitDataK K)
    (ht1 : 1 ≤ data.t)
    (fQuad : (K[X] × K[X]) → ℤ)
    (hfQ3 : ∀ x δ1 δ2 δ3, deltaList [δ1, δ2, δ3] fQuad x = 1) :
    (|(subBoxSumQuadK data fQuad : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  let _ : Fintype (GBoxK K data.α data.β) := fintypeGBoxK K data.α data.β
  have h1 := vdc_phase_vaporization_step_quad data ht1 fQuad hfQ3
  have h2 := vdc_final_Qstar_and_strata_Q data
  exact h1.trans (add_le_add (le_refl _) (Real.le_sqrt_of_sq_le h2))

end MultifibreVdcQuad

theorem prop_multifibre_vdc_quad_F2 (data : FibreSplitDataK F2)
    (ht1 : 1 ≤ data.t)
    (fQuad : (F2Poly × F2Poly) → ℤ)
    (hfQ3 : ∀ x δ1 δ2 δ3, deltaList [δ1, δ2, δ3] fQuad x = 1) :
    (|(subBoxSumQuadK data fQuad : ℝ)| / (2 : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  have h := prop_multifibre_vdc_quad_K data ht1 fQuad hfQ3
  have hq2 : (qK F2 : ℝ) = 2 := by unfold qK; norm_num
  simpa only [hq2] using h

end F2tQ4b1
