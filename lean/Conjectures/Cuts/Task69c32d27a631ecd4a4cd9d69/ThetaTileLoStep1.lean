import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Head
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.ThetaCommon
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.ThetaTileLoStep1Core

noncomputable section

namespace M69c.ThetaTileLoStep1

open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.ProfileCtxMod
open M847f.StreamProfile M847f.PQProfile M847f.TileBound M847f.MobProfile
open M847f.RoughMobius M847f.Exec3
open M69c.PsiSubTheta M69c.ThetaCommon Finset

private theorem oddStepFnLo_telescope {hasK7 : Bool} {r u P1 Q1 P3 Q3 P5 Q5 P7 Q7 : ℕ}
    (hk7_cond : (hasK7 = false → r + u < rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ r))
    (hP3 : P3 = ∑ i ∈ range (pos3Lo r), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (pos3Lo r), i * fk 3 i)
    (hP5 : P5 = ∑ i ∈ range (pos5Lo r), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (pos5Lo r), i * fk 5 i)
    (hP7 : P7 = ∑ i ∈ range (pos7Lo r), gk 7 i) (hQ7 : Q7 = ∑ i ∈ range (pos7Lo r), (4 * i) * gk 7 i) :
    let j0 := jMin + 2 * r
    let j := j0 + 2 * u
    ((840 * off - 3) * P1 + 840 * Q1 + (840 * off - 3) * P3 + 280 * Q3 +
      (840 * off - 3) * P5 + 168 * Q5 + (840 * off - 3) * P7 + 120 * Q7) +
      ∑ v ∈ range (u + 1), oddStepFnLo hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) v =
    (840 * off - 3) * P1 + 840 * Q1 +
    (840 * off - 3) * (∑ i ∈ range (j - 3 * off - 2), fk 3 i) + 280 * (∑ i ∈ range (j - 3 * off - 2), i * fk 3 i) +
    (840 * off - 3) * (∑ i ∈ range (j - 5 * off - 4), fk 5 i) + 168 * (∑ i ∈ range (j - 5 * off - 4), i * fk 5 i) +
    (840 * off - 3) * (∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), gk 7 i) +
      120 * (∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), (4 * i) * gk 7 i) := by
  intro j0 j
  have hp3 : j - 3 * off - 2 = pos3Lo r + 2 * (u + 1) := by dsimp [j, j0, pos3Lo, jMin, off, r0, R]; omega
  have hp5 : j - 5 * off - 4 = pos5Lo r + 2 * (u + 1) := by dsimp [j, j0, pos5Lo, jMin, off, r0, R]; omega
  have hp7 : (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0) = pos7Lo (r + (u + 1)) := by
    unfold pos7Lo; simp only [show jMin + 2 * (r + (u + 1)) - 2 = j by dsimp [j, j0, jMin]; omega]
  have hfine (f : ℕ → ℕ) (p : ℕ) := sum_range_two_mul_pair f p u
  have hc7 :
      ((840 * off - 3) * P7 + 120 * Q7) +
      ∑ v ∈ range (u + 1),
        ((if hasK7 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 120 * (4 * pos7Lo r)
          else (840 * off - 3) + 120 * (4 * pos7Lo r - 2)) else 0) *
            (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v else 0) +
         v * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v else 0))) =
      (840 * off - 3) * (∑ i ∈ range (pos7Lo (r + (u + 1))), gk 7 i) +
      120 * (∑ i ∈ range (pos7Lo (r + (u + 1))), (4 * i) * gk 7 i) := by
    cases hasK7 with
    | false =>
      have hlt := hk7_cond.1 rfl
      have hz0 : pos7Lo r = 0 := pos7Lo_eq_zero (by omega)
      have hz1 : pos7Lo (r + (u + 1)) = 0 := pos7Lo_eq_zero (by omega)
      simp [hP7, hQ7, hz0, hz1]
    | true =>
      have hge := hk7_cond.2 rfl
      simp only [↓reduceIte]
      have hcoarse7 :
          ∑ v ∈ range (u + 1),
            ((if (j0 % 4 == 0) = true then (840 * off - 3) + 120 * (4 * pos7Lo r)
              else (840 * off - 3) + 120 * (4 * pos7Lo r - 2)) * fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v +
             v * (240 * fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v)) =
          (840 * off - 3) * (∑ i ∈ range (pos7Lo (r + (u + 1)) - pos7Lo r), gk 7 (pos7Lo r + i)) +
          120 * (∑ i ∈ range (pos7Lo (r + (u + 1)) - pos7Lo r), (4 * (pos7Lo r + i)) * gk 7 (pos7Lo r + i)) := by
        have hpos_odd : (j0 % 4 == 0) = false → 1 ≤ pos7Lo r := fun hodd => by
          have hnot0 : j0 % 4 ≠ 0 := by simpa using hodd
          have hne : r ≠ rK7Lo := by intro heq; subst heq; exact hnot0 (by decide)
          rw [pos7Lo_eq_pos (by omega)]; omega
        clear j hp3 hp5 hp7 hk7_cond hfine
        induction u with
        | zero =>
          have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
          rcases hpar with h0 | h2
          · have hb : (j0 % 4 == 0) = true := by simp [h0]
            have hd : pos7Lo (r + 1) - pos7Lo r = 1 := by
              have := pos7Lo_adv_eq r 1 hge; rw [show jMin + 2 * r = j0 from rfl, hb] at this; dsimp at this; omega
            rw [hd]; simp [fvCoarse, hb]; ring
          · have hb : (j0 % 4 == 0) = false := by simp [h2]
            have hd : pos7Lo (r + 1) - pos7Lo r = 0 := by
              have := pos7Lo_adv_eq r 1 hge; rw [show jMin + 2 * r = j0 from rfl, hb] at this; dsimp at this; omega
            rw [hd]; simp [fvCoarse, hb]
        | succ u ih =>
          rw [Finset.sum_range_succ, ih]
          have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
          rcases hpar with h0 | h2
          · have hb : (j0 % 4 == 0) = true := by simp [h0]
            have ha1 := pos7Lo_adv_eq r (u + 1) hge; have ha2 := pos7Lo_adv_eq r (u + 2) hge
            rw [show jMin + 2 * r = j0 from rfl, hb] at ha1 ha2; dsimp at ha1 ha2
            by_cases hev : (u + 1) % 2 = 0
            · have hd : pos7Lo (r + (u + 2)) - pos7Lo r = (pos7Lo (r + (u + 1)) - pos7Lo r) + 1 := by omega
              have hq : pos7Lo (r + (u + 1)) - pos7Lo r = (u + 1) / 2 := by omega
              rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
              simp only [fvCoarse, hb, ↓reduceIte, hev]
              have hdiv2 : 2 * ((u + 1) / 2) = u + 1 := by omega
              have hlin : (u + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) =
                  120 * (4 * ((u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by
                calc (u + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2))
                    = (2 * ((u + 1) / 2)) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) := by rw [hdiv2]
                  _ = 120 * (4 * ((u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by ring
              linarith
            · have hd : pos7Lo (r + (u + 2)) - pos7Lo r = pos7Lo (r + (u + 1)) - pos7Lo r := by omega
              rw [hd]; simp [fvCoarse, hb, hev]
          · have hb : (j0 % 4 == 0) = false := by simp [h2]
            have hpos7 := hpos_odd hb
            have ha1 := pos7Lo_adv_eq r (u + 1) hge; have ha2 := pos7Lo_adv_eq r (u + 2) hge
            rw [show jMin + 2 * r = j0 from rfl, hb] at ha1 ha2; dsimp at ha1 ha2
            by_cases hodd : (u + 1) % 2 = 1
            · have hd : pos7Lo (r + (u + 2)) - pos7Lo r = (pos7Lo (r + (u + 1)) - pos7Lo r) + 1 := by omega
              have hq : pos7Lo (r + (u + 1)) - pos7Lo r = (u + 1) / 2 := by omega
              rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
              simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
              have hdiv2 : u + 1 = 2 * ((u + 1) / 2) + 1 := by omega
              have hsub : 4 * pos7Lo r - 2 + 2 = 4 * pos7Lo r := by omega
              have hstep : ((840 * off - 3) + 120 * (4 * pos7Lo r - 2)) * gk 7 (pos7Lo r + (u + 1) / 2) +
                  (u + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) =
                  (840 * off - 3) * gk 7 (pos7Lo r + (u + 1) / 2) +
                  120 * (4 * (pos7Lo r + (u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by
                have hmul2 : (u + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) =
                    (2 * ((u + 1) / 2) + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2)) := congrArg (· * _) hdiv2
                rw [hmul2]
                calc ((840 * off - 3) + 120 * (4 * pos7Lo r - 2)) * gk 7 (pos7Lo r + (u + 1) / 2) +
                        (2 * ((u + 1) / 2) + 1) * (240 * gk 7 (pos7Lo r + (u + 1) / 2))
                    = (840 * off - 3) * gk 7 (pos7Lo r + (u + 1) / 2) +
                        120 * ((4 * pos7Lo r - 2 + 2) + 4 * ((u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by ring
                  _ = (840 * off - 3) * gk 7 (pos7Lo r + (u + 1) / 2) +
                        120 * (4 * (pos7Lo r + (u + 1) / 2)) * gk 7 (pos7Lo r + (u + 1) / 2) := by rw [hsub]; ring
              linarith
            · have hd : pos7Lo (r + (u + 2)) - pos7Lo r = pos7Lo (r + (u + 1)) - pos7Lo r := by omega
              rw [hd]; simp [fvCoarse, hb, hodd]
      have h7ge : pos7Lo r ≤ pos7Lo (r + (u + 1)) := by have := pos7Lo_adv_eq r (u + 1) hge; omega
      have h7eq : pos7Lo (r + (u + 1)) = pos7Lo r + (pos7Lo (r + (u + 1)) - pos7Lo r) := by omega
      have h7q : ∑ i ∈ range (pos7Lo r + (pos7Lo (r + (u + 1)) - pos7Lo r)), (4 * i) * gk 7 i =
          (∑ i ∈ range (pos7Lo r), (4 * i) * gk 7 i) +
          ∑ i ∈ range (pos7Lo (r + (u + 1)) - pos7Lo r), (4 * (pos7Lo r + i)) * gk 7 (pos7Lo r + i) :=
        Finset.sum_range_add (fun i => (4 * i) * gk 7 i) _ _
      rw [hcoarse7, hP7, hQ7]; conv_rhs => rw [h7eq]
      rw [Finset.sum_range_add, h7q]; ring
  have hsum_split :
      ∑ v ∈ range (u + 1), oddStepFnLo hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) v =
      ((840 * off - 3) * (∑ v ∈ range (u + 1), (fk 3 (pos3Lo r + 2 * v) + fk 3 (pos3Lo r + 2 * v + 1))) +
       280 * (∑ v ∈ range (u + 1), ((pos3Lo r + 2 * v) * fk 3 (pos3Lo r + 2 * v) +
         (pos3Lo r + 2 * v + 1) * fk 3 (pos3Lo r + 2 * v + 1)))) +
      ((840 * off - 3) * (∑ v ∈ range (u + 1), (fk 5 (pos5Lo r + 2 * v) + fk 5 (pos5Lo r + 2 * v + 1))) +
       168 * (∑ v ∈ range (u + 1), ((pos5Lo r + 2 * v) * fk 5 (pos5Lo r + 2 * v) +
         (pos5Lo r + 2 * v + 1) * fk 5 (pos5Lo r + 2 * v + 1)))) +
      ∑ v ∈ range (u + 1),
        ((if hasK7 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 120 * (4 * pos7Lo r)
          else (840 * off - 3) + 120 * (4 * pos7Lo r - 2)) else 0) *
            (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v else 0) +
         v * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) v else 0))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; unfold oddStepFnLo; dsimp only; ring
  rw [hsum_split, ← (hfine (fk 3) (pos3Lo r)).1, ← (hfine (fk 3) (pos3Lo r)).2,
      ← (hfine (fk 5) (pos5Lo r)).1, ← (hfine (fk 5) (pos5Lo r)).2, hp3, hp5, hp7]
  have h35 : ((840 * off - 3) * P3 + 280 * Q3 + (840 * off - 3) * P5 + 168 * Q5) +
      (((840 * off - 3) * ∑ i ∈ range (2 * (u + 1)), fk 3 (pos3Lo r + i) +
        280 * ∑ i ∈ range (2 * (u + 1)), (pos3Lo r + i) * fk 3 (pos3Lo r + i)) +
       ((840 * off - 3) * ∑ i ∈ range (2 * (u + 1)), fk 5 (pos5Lo r + i) +
        168 * ∑ i ∈ range (2 * (u + 1)), (pos5Lo r + i) * fk 5 (pos5Lo r + i))) =
      (840 * off - 3) * (∑ i ∈ range (pos3Lo r + 2 * (u + 1)), fk 3 i) +
        280 * (∑ i ∈ range (pos3Lo r + 2 * (u + 1)), i * fk 3 i) +
      (840 * off - 3) * (∑ i ∈ range (pos5Lo r + 2 * (u + 1)), fk 5 i) +
        168 * (∑ i ∈ range (pos5Lo r + 2 * (u + 1)), i * fk 5 i) := by
    rw [hP3, hQ3, hP5, hQ5, Finset.sum_range_add (fk 3), Finset.sum_range_add (fk 5),
        sum_shift_mul (fk 3), sum_shift_mul (fk 5)]; ring
  linarith [h35, hc7]

private theorem evenStepFnLo_telescope {hasK8 : Bool} {r u P2 Q2 P4 Q4 P6 Q6 P8 Q8 : ℕ}
    (hk8_cond : (hasK8 = false → r + u < rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ r))
    (hP2 : P2 = ∑ i ∈ range (pos2Lo r), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (pos2Lo r), i * fk 2 i)
    (hP4 : P4 = ∑ i ∈ range (pos4Lo r), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (pos4Lo r), i * fk 4 i)
    (hP6 : P6 = ∑ i ∈ range (pos6Lo r), gk 6 i) (hQ6 : Q6 = ∑ i ∈ range (pos6Lo r), (4 * i) * gk 6 i)
    (hP8 : P8 = ∑ i ∈ range (pos8Lo r), gk 8 i) (hQ8 : Q8 = ∑ i ∈ range (pos8Lo r), (4 * i) * gk 8 i) :
    let j0 := jMin + 2 * r
    let j := j0 + 2 * u
    (420 * ((2 * off + 2) * P2 + Q2) + 210 * ((4 * off + 4) * P4 + Q4) +
      140 * ((6 * off + 24) * P6 + Q6) + 105 * ((8 * off + 32) * P8 + Q8)) +
      ∑ v ∈ range (u + 1), evenStepFnLo hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) v =
    420 * ((2 * off + 2) * (∑ i ∈ range (j - 2 * off + 1), fk 2 i) + ∑ i ∈ range (j - 2 * off + 1), i * fk 2 i) +
    210 * ((4 * off + 4) * (∑ i ∈ range (j - 4 * off + 1), fk 4 i) + ∑ i ∈ range (j - 4 * off + 1), i * fk 4 i) +
    140 * ((6 * off + 24) * (∑ i ∈ range ((j - 6 * off) / 4 + 1), gk 6 i) +
      ∑ i ∈ range ((j - 6 * off) / 4 + 1), (4 * i) * gk 6 i) +
    105 * ((8 * off + 32) * (∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), gk 8 i) +
      ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), (4 * i) * gk 8 i) := by
  intro j0 j
  have hp2 : j - 2 * off + 1 = pos2Lo r + 2 * (u + 1) := by dsimp [j, j0, pos2Lo, jMin, off, r0, R]; omega
  have hp4 : j - 4 * off + 1 = pos4Lo r + 2 * (u + 1) := by dsimp [j, j0, pos4Lo, jMin, off, r0, R]; omega
  have hp6 : (j - 6 * off) / 4 + 1 = pos6Lo (r + (u + 1)) := by dsimp [j, j0, pos6Lo, jMin, off, r0, R]; omega
  have hp8 : (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0) = pos8Lo (r + (u + 1)) := by
    unfold pos8Lo; simp only [show jMin + 2 * (r + (u + 1)) - 2 = j by dsimp [j, j0]; omega]
  have hfine (f : ℕ → ℕ) (p : ℕ) := sum_range_two_mul_pair f p u
  have hcoarse_hi (g : ℕ → ℕ) (posFn : ℕ → ℕ) (c b0 : ℕ)
      (hadv : ∀ K, posFn (r + K) = posFn r + (if (j0 % 4 == 0) = true then (K + 1) / 2 else K / 2))
      (hpos_odd : (j0 % 4 == 0) = false → 1 ≤ posFn r) :
      ∑ v ∈ range (u + 1),
        ((if (j0 % 4 == 0) = true then c * (b0 + 4 * posFn r) else c * (b0 + (4 * posFn r - 2))) *
            fvCoarse (j0 % 4 == 0) g (posFn r) v +
         v * ((2 * c) * fvCoarse (j0 % 4 == 0) g (posFn r) v)) =
      c * (b0 * (∑ i ∈ range (posFn (r + (u + 1)) - posFn r), g (posFn r + i)) +
        ∑ i ∈ range (posFn (r + (u + 1)) - posFn r), (4 * (posFn r + i)) * g (posFn r + i)) := by
    clear j hp2 hp4 hp6 hp8 hk8_cond hfine
    induction u with
    | zero =>
      have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
      rcases hpar with h0 | h2
      · have hb : (j0 % 4 == 0) = true := by simp [h0]
        have hd : posFn (r + 1) - posFn r = 1 := by have := hadv 1; rw [hb] at this; dsimp at this; omega
        rw [hd]; simp [fvCoarse, hb]; ring
      · have hb : (j0 % 4 == 0) = false := by simp [h2]
        have hd : posFn (r + 1) - posFn r = 0 := by have := hadv 1; rw [hb] at this; dsimp at this; omega
        rw [hd]; simp [fvCoarse, hb]
    | succ u ih =>
      rw [Finset.sum_range_succ, ih]
      have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
      rcases hpar with h0 | h2
      · have hb : (j0 % 4 == 0) = true := by simp [h0]
        have ha1 := hadv (u + 1); have ha2 := hadv (u + 2)
        rw [hb] at ha1 ha2; dsimp at ha1 ha2
        by_cases hev : (u + 1) % 2 = 0
        · have hd : posFn (r + (u + 2)) - posFn r = (posFn (r + (u + 1)) - posFn r) + 1 := by omega
          have hq : posFn (r + (u + 1)) - posFn r = (u + 1) / 2 := by omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
          simp only [fvCoarse, hb, ↓reduceIte, hev]
          have hdiv2 : 2 * ((u + 1) / 2) = u + 1 := by omega
          have hlin : (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
              c * (4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by
            calc (u + 1) * (2 * c * g (posFn r + (u + 1) / 2))
                = (2 * ((u + 1) / 2)) * (2 * c * g (posFn r + (u + 1) / 2)) := by rw [hdiv2]
              _ = c * (4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by ring
          linarith
        · have hd : posFn (r + (u + 2)) - posFn r = posFn (r + (u + 1)) - posFn r := by omega
          rw [hd]; simp [fvCoarse, hb, hev]
      · have hb : (j0 % 4 == 0) = false := by simp [h2]
        have hp1 := hpos_odd hb
        have ha1 := hadv (u + 1); have ha2 := hadv (u + 2)
        rw [hb] at ha1 ha2; dsimp at ha1 ha2
        by_cases hodd : (u + 1) % 2 = 1
        · have hd : posFn (r + (u + 2)) - posFn r = (posFn (r + (u + 1)) - posFn r) + 1 := by omega
          have hq : posFn (r + (u + 1)) - posFn r = (u + 1) / 2 := by omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hq]
          simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
          have hdiv2 : u + 1 = 2 * ((u + 1) / 2) + 1 := by omega
          have hsub : b0 + (4 * posFn r - 2) + 2 = b0 + 4 * posFn r := by omega
          have hstep : c * (b0 + (4 * posFn r - 2)) * g (posFn r + (u + 1) / 2) +
              (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
              c * (b0 * g (posFn r + (u + 1) / 2) + (4 * (posFn r + (u + 1) / 2)) * g (posFn r + (u + 1) / 2)) := by
            have hmul2 : (u + 1) * (2 * c * g (posFn r + (u + 1) / 2)) =
                (2 * ((u + 1) / 2) + 1) * (2 * c * g (posFn r + (u + 1) / 2)) := congrArg (· * _) hdiv2
            rw [hmul2]
            calc c * (b0 + (4 * posFn r - 2)) * g (posFn r + (u + 1) / 2) +
                    (2 * ((u + 1) / 2) + 1) * (2 * c * g (posFn r + (u + 1) / 2))
                = c * ((b0 + (4 * posFn r - 2) + 2) + 4 * ((u + 1) / 2)) * g (posFn r + (u + 1) / 2) := by ring
              _ = c * (b0 * g (posFn r + (u + 1) / 2) + (4 * (posFn r + (u + 1) / 2)) * g (posFn r + (u + 1) / 2)) := by
                    rw [hsub]; ring
          linarith
        · have hd : posFn (r + (u + 2)) - posFn r = posFn (r + (u + 1)) - posFn r := by omega
          rw [hd]; simp [fvCoarse, hb, hodd]
  have hc6 := hcoarse_hi (gk 6) pos6Lo 140 (6 * off + 24) (fun K => pos6Lo_adv_eq r K) (fun _ => by dsimp [pos6Lo, jMin, off, r0, R]; omega)
  have hc8 :
      105 * ((8 * off + 32) * P8 + Q8) +
      ∑ v ∈ range (u + 1),
        ((if hasK8 then (if (j0 % 4 == 0) = true then 105 * (8 * off + 32 + 4 * pos8Lo r)
          else 105 * (8 * off + 32 + (4 * pos8Lo r - 2))) else 0) *
            (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) v else 0) +
         v * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) v else 0))) =
      105 * ((8 * off + 32) * (∑ i ∈ range (pos8Lo (r + (u + 1))), gk 8 i) +
        ∑ i ∈ range (pos8Lo (r + (u + 1))), (4 * i) * gk 8 i) := by
    cases hasK8 with
    | false =>
      have hlt := hk8_cond.1 rfl
      have hz0 : pos8Lo r = 0 := pos8Lo_eq_zero (by omega)
      have hz1 : pos8Lo (r + (u + 1)) = 0 := pos8Lo_eq_zero (by omega)
      simp [hP8, hQ8, hz0, hz1]
    | true =>
      have hge := hk8_cond.2 rfl
      simp only [↓reduceIte]
      have h8 := hcoarse_hi (gk 8) pos8Lo 105 (8 * off + 32) (fun K => pos8Lo_adv_eq r K hge) (fun hodd => by
        have hnot0 : j0 % 4 ≠ 0 := by simpa using hodd
        have hne : r ≠ rK8Lo := by
          intro heq; subst heq; exact hnot0 (by decide)
        rw [pos8Lo_eq_pos (by omega)]; omega)
      have h8ge : pos8Lo r ≤ pos8Lo (r + (u + 1)) := by have := pos8Lo_adv_eq r (u + 1) hge; omega
      have h8eq : pos8Lo (r + (u + 1)) = pos8Lo r + (pos8Lo (r + (u + 1)) - pos8Lo r) := by omega
      have h8q : ∑ i ∈ range (pos8Lo r + (pos8Lo (r + (u + 1)) - pos8Lo r)), (4 * i) * gk 8 i =
          (∑ i ∈ range (pos8Lo r), (4 * i) * gk 8 i) +
          ∑ i ∈ range (pos8Lo (r + (u + 1)) - pos8Lo r), (4 * (pos8Lo r + i)) * gk 8 (pos8Lo r + i) :=
        Finset.sum_range_add (fun i => (4 * i) * gk 8 i) _ _
      rw [h8, hP8, hQ8]; conv_rhs => rw [h8eq]
      rw [Finset.sum_range_add, h8q]; ring
  have hsum_split :
      ∑ v ∈ range (u + 1), evenStepFnLo hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) v =
      (420 * (2 * off + 2) * (∑ v ∈ range (u + 1), (fk 2 (pos2Lo r + 2 * v) + fk 2 (pos2Lo r + 2 * v + 1))) +
       420 * (∑ v ∈ range (u + 1), ((pos2Lo r + 2 * v) * fk 2 (pos2Lo r + 2 * v) +
         (pos2Lo r + 2 * v + 1) * fk 2 (pos2Lo r + 2 * v + 1)))) +
      (210 * (4 * off + 4) * (∑ v ∈ range (u + 1), (fk 4 (pos4Lo r + 2 * v) + fk 4 (pos4Lo r + 2 * v + 1))) +
       210 * (∑ v ∈ range (u + 1), ((pos4Lo r + 2 * v) * fk 4 (pos4Lo r + 2 * v) +
         (pos4Lo r + 2 * v + 1) * fk 4 (pos4Lo r + 2 * v + 1)))) +
      (∑ v ∈ range (u + 1),
        ((if (j0 % 4 == 0) = true then 140 * (6 * off + 24 + 4 * pos6Lo r)
          else 140 * (6 * off + 24 + (4 * pos6Lo r - 2))) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Lo r) v +
         v * ((2 * 140) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Lo r) v))) +
      (∑ v ∈ range (u + 1),
        ((if hasK8 then (if (j0 % 4 == 0) = true then 105 * (8 * off + 32 + 4 * pos8Lo r)
          else 105 * (8 * off + 32 + (4 * pos8Lo r - 2))) else 0) *
            (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) v else 0) +
         v * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) v else 0)))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; unfold evenStepFnLo; dsimp only; ring
  have h6ge : pos6Lo r ≤ pos6Lo (r + (u + 1)) := by have := pos6Lo_adv_eq r (u + 1); omega
  have h6eq : pos6Lo (r + (u + 1)) = pos6Lo r + (pos6Lo (r + (u + 1)) - pos6Lo r) := by omega
  have h6q : ∑ i ∈ range (pos6Lo r + (pos6Lo (r + (u + 1)) - pos6Lo r)), (4 * i) * gk 6 i =
      (∑ i ∈ range (pos6Lo r), (4 * i) * gk 6 i) +
      ∑ i ∈ range (pos6Lo (r + (u + 1)) - pos6Lo r), (4 * (pos6Lo r + i)) * gk 6 (pos6Lo r + i) :=
    Finset.sum_range_add (fun i => (4 * i) * gk 6 i) _ _
  rw [hsum_split, hc6, ← (hfine (fk 2) (pos2Lo r)).1, ← (hfine (fk 2) (pos2Lo r)).2,
      ← (hfine (fk 4) (pos4Lo r)).1, ← (hfine (fk 4) (pos4Lo r)).2,
      hp2, hp4, hp6, hp8]
  have h24 : (420 * ((2 * off + 2) * P2 + Q2) + 210 * ((4 * off + 4) * P4 + Q4) +
        140 * ((6 * off + 24) * P6 + Q6)) +
      ((420 * (2 * off + 2) * ∑ i ∈ range (2 * (u + 1)), fk 2 (pos2Lo r + i) +
        420 * ∑ i ∈ range (2 * (u + 1)), (pos2Lo r + i) * fk 2 (pos2Lo r + i)) +
       (210 * (4 * off + 4) * ∑ i ∈ range (2 * (u + 1)), fk 4 (pos4Lo r + i) +
        210 * ∑ i ∈ range (2 * (u + 1)), (pos4Lo r + i) * fk 4 (pos4Lo r + i)) +
       140 * ((6 * off + 24) * ∑ i ∈ range (pos6Lo (r + (u + 1)) - pos6Lo r), gk 6 (pos6Lo r + i) +
        ∑ i ∈ range (pos6Lo (r + (u + 1)) - pos6Lo r), (4 * (pos6Lo r + i)) * gk 6 (pos6Lo r + i))) =
      420 * ((2 * off + 2) * (∑ i ∈ range (pos2Lo r + 2 * (u + 1)), fk 2 i) +
        ∑ i ∈ range (pos2Lo r + 2 * (u + 1)), i * fk 2 i) +
      210 * ((4 * off + 4) * (∑ i ∈ range (pos4Lo r + 2 * (u + 1)), fk 4 i) +
        ∑ i ∈ range (pos4Lo r + 2 * (u + 1)), i * fk 4 i) +
      140 * ((6 * off + 24) * (∑ i ∈ range (pos6Lo (r + (u + 1))), gk 6 i) +
        ∑ i ∈ range (pos6Lo (r + (u + 1))), (4 * i) * gk 6 i) := by
    rw [hP2, hQ2, hP4, hQ4, hP6, hQ6]
    conv_rhs => rw [h6eq]
    rw [Finset.sum_range_add (fk 2), Finset.sum_range_add (fk 4), Finset.sum_range_add (gk 6),
        sum_shift_mul (fk 2), sum_shift_mul (fk 4), h6q]; ring
  linarith [h24, hc8]

private theorem oddStepFnLo_sub_tail_telescope {hasK7 : Bool} {r u P1 Q1 P3 Q3 P5 Q5 P7 Q7 : ℕ}
    (hr1 : 1 ≤ r)
    (hk7_cond : (hasK7 = false → r + u < rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ r))
    (hP3 : P3 = ∑ i ∈ range (pos3Lo r), fk 3 i) (hQ3 : Q3 = ∑ i ∈ range (pos3Lo r), i * fk 3 i)
    (hP5 : P5 = ∑ i ∈ range (pos5Lo r), fk 5 i) (hQ5 : Q5 = ∑ i ∈ range (pos5Lo r), i * fk 5 i)
    (hP7 : P7 = ∑ i ∈ range (pos7Lo r), gk 7 i) (hQ7 : Q7 = ∑ i ∈ range (pos7Lo r), (4 * i) * gk 7 i) :
    let j0 := jMin + 2 * r
    let j := j0 + 2 * u - 1
    ((840 * off - 3) * P1 + 840 * Q1 + (840 * off - 3) * P3 + 280 * Q3 +
      (840 * off - 3) * P5 + 168 * Q5 + (840 * off - 3) * P7 + 120 * Q7) +
      ((∑ v ∈ range (u + 1), oddStepFnLo hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) v) -
        oddTailFnLo hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) u) =
    (840 * off - 3) * P1 + 840 * Q1 +
    (840 * off - 3) * (∑ i ∈ range (j - 3 * off - 2), fk 3 i) + 280 * (∑ i ∈ range (j - 3 * off - 2), i * fk 3 i) +
    (840 * off - 3) * (∑ i ∈ range (j - 5 * off - 4), fk 5 i) + 168 * (∑ i ∈ range (j - 5 * off - 4), i * fk 5 i) +
    (840 * off - 3) * (∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), gk 7 i) +
      120 * (∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), (4 * i) * gk 7 i) := by
  intro j0 j
  have htel := oddStepFnLo_telescope (hasK7 := hasK7) (r := r) (u := u) (P1 := P1) (Q1 := Q1) hk7_cond hP3 hQ3 hP5 hQ5 hP7 hQ7
  dsimp only at htel
  have hle_sum : oddTailFnLo hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) u ≤
      ∑ v ∈ range (u + 1), oddStepFnLo hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) v := by
    rw [Finset.sum_range_succ]
    exact le_trans (oddTailFnLo_le hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) u) (Nat.le_add_left _ _)
  have hp3_step : (j0 + 2 * u) - 3 * off - 2 = (j - 3 * off - 2) + 1 := by
    dsimp [j, j0, jMin, off, r0, R]; omega
  have hp3_idx : j - 3 * off - 2 = pos3Lo r + 2 * u + 1 := by
    dsimp [j, j0, pos3Lo, jMin, off, r0, R]; omega
  have hp5_step : (j0 + 2 * u) - 5 * off - 4 = (j - 5 * off - 4) + 1 := by
    dsimp [j, j0, jMin, off, r0, R]; omega
  have hp5_idx : j - 5 * off - 4 = pos5Lo r + 2 * u + 1 := by
    dsimp [j, j0, pos5Lo, jMin, off, r0, R]; omega
  have h7_diff :
      ((840 * off - 3) * (∑ i ∈ range (if 7 * off + 28 ≤ j0 + 2 * u then (j0 + 2 * u - 7 * off - 28) / 4 + 1 else 0), gk 7 i) +
        120 * (∑ i ∈ range (if 7 * off + 28 ≤ j0 + 2 * u then (j0 + 2 * u - 7 * off - 28) / 4 + 1 else 0), (4 * i) * gk 7 i)) =
      ((840 * off - 3) * (∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), gk 7 i) +
        120 * (∑ i ∈ range (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0), (4 * i) * gk 7 i)) +
      ((if hasK7 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 120 * (4 * pos7Lo r)
          else (840 * off - 3) + 120 * (4 * pos7Lo r - 2)) else 0) *
          (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) u else 0) +
        u * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) u else 0))) := by
    cases hasK7 with
    | false =>
      have hlt := hk7_cond.1 rfl
      have hno1 : ¬ (7 * off + 28 ≤ j0 + 2 * u) := by dsimp [j0, rK7Lo, jMin, off, r0, R] at hlt ⊢; omega
      have hno2 : ¬ (7 * off + 28 ≤ j) := by omega
      simp [hno1, hno2]
    | true =>
      have hge := hk7_cond.2 rfl
      simp only [↓reduceIte]
      have ha1 := pos7Lo_adv_eq r u hge
      have ha2 := pos7Lo_adv_eq r (u + 1) hge
      have hj0eq : jMin + 2 * r = j0 := rfl
      rw [hj0eq] at ha1 ha2
      have hcnt1 : (if 7 * off + 28 ≤ j then (j - 7 * off - 28) / 4 + 1 else 0) = pos7Lo (r + u) := by
        unfold pos7Lo
        have h4o : off % 4 = 0 := by decide
        have hpar : (j0 + 2 * u) % 2 = 0 := by dsimp [j0, jMin]; omega
        by_cases h1 : 7 * off + 28 ≤ j
        · have h2 : 7 * off + 28 ≤ jMin + 2 * (r + u) - 2 := by
            dsimp [j, j0] at h1 hpar ⊢; omega
          simp only [h1, h2, ↓reduceIte]
          apply congrArg (· + 1)
          dsimp [j, j0] at h1 h2 hpar ⊢; omega
        · have h2 : ¬ 7 * off + 28 ≤ jMin + 2 * (r + u) - 2 := by
            dsimp [j, j0] at h1 hpar ⊢; omega
          simp only [h1, h2, ↓reduceIte]
      have hcnt2 : (if 7 * off + 28 ≤ j0 + 2 * u then (j0 + 2 * u - 7 * off - 28) / 4 + 1 else 0) = pos7Lo (r + (u + 1)) := by
        unfold pos7Lo; simp only [show jMin + 2 * (r + (u + 1)) - 2 = j0 + 2 * u by dsimp [j0]; omega]
      rw [hcnt1, hcnt2]
      have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
      rcases hpar with h0 | h2
      · have hb : (j0 % 4 == 0) = true := by simp [h0]
        rw [hb] at ha1 ha2
        by_cases hev : u % 2 = 0
        · have hd : pos7Lo (r + (u + 1)) = pos7Lo (r + u) + 1 := by dsimp at ha1 ha2; omega
          have hidx : pos7Lo (r + u) = pos7Lo r + u / 2 := by dsimp at ha1; omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hidx]
          simp only [fvCoarse, hb, ↓reduceIte, hev]
          have hu2 : 2 * (u / 2) = u := by omega
          have hlin : u * (240 * gk 7 (pos7Lo r + u / 2)) = 120 * (4 * (u / 2)) * gk 7 (pos7Lo r + u / 2) := by
            calc u * (240 * gk 7 (pos7Lo r + u / 2))
                = (2 * (u / 2)) * (240 * gk 7 (pos7Lo r + u / 2)) := by rw [hu2]
              _ = 120 * (4 * (u / 2)) * gk 7 (pos7Lo r + u / 2) := by ring
          ring_nf at hlin ⊢; linarith
        · have hd : pos7Lo (r + (u + 1)) = pos7Lo (r + u) := by dsimp at ha1 ha2; omega
          rw [hd]; simp [fvCoarse, hb, hev]
      · have hb : (j0 % 4 == 0) = false := by simp [h2]
        have hpos7 : 1 ≤ pos7Lo r := by
          have hne : r ≠ rK7Lo := by intro heq; subst heq; exact absurd h2 (by decide)
          rw [pos7Lo_eq_pos (by omega)]; omega
        rw [hb] at ha1 ha2
        by_cases hodd : u % 2 = 1
        · have hd : pos7Lo (r + (u + 1)) = pos7Lo (r + u) + 1 := by dsimp at ha1 ha2; omega
          have hidx : pos7Lo (r + u) = pos7Lo r + u / 2 := by dsimp at ha1; omega
          rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hidx]
          simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
          have hu2 : u = 2 * (u / 2) + 1 := by omega
          have hsub : 4 * pos7Lo r - 2 + 2 = 4 * pos7Lo r := by omega
          have hlin : ((840 * off - 3) + 120 * (4 * pos7Lo r - 2)) * gk 7 (pos7Lo r + u / 2) +
              u * (240 * gk 7 (pos7Lo r + u / 2)) =
              (840 * off - 3) * gk 7 (pos7Lo r + u / 2) + 120 * (4 * (pos7Lo r + u / 2)) * gk 7 (pos7Lo r + u / 2) := by
            have hmul2 : u * (240 * gk 7 (pos7Lo r + u / 2)) =
                (2 * (u / 2) + 1) * (240 * gk 7 (pos7Lo r + u / 2)) := congrArg (· * _) hu2
            rw [hmul2]
            calc ((840 * off - 3) + 120 * (4 * pos7Lo r - 2)) * gk 7 (pos7Lo r + u / 2) +
                  (2 * (u / 2) + 1) * (240 * gk 7 (pos7Lo r + u / 2))
                = (840 * off - 3) * gk 7 (pos7Lo r + u / 2) +
                    120 * ((4 * pos7Lo r - 2 + 2) + 4 * (u / 2)) * gk 7 (pos7Lo r + u / 2) := by ring
              _ = (840 * off - 3) * gk 7 (pos7Lo r + u / 2) +
                    120 * (4 * (pos7Lo r + u / 2)) * gk 7 (pos7Lo r + u / 2) := by rw [hsub]; ring
          ring_nf at hlin ⊢; linarith
        · have hd : pos7Lo (r + (u + 1)) = pos7Lo (r + u) := by dsimp at ha1 ha2; omega
          rw [hd]; simp [fvCoarse, hb, hodd]
  have htail_eq :
      oddTailFnLo hasK7 (j0 % 4 == 0) (pos3Lo r) (pos5Lo r) (pos7Lo r) u =
      ((840 * off - 3) * fk 3 (j - 3 * off - 2) + 280 * ((j - 3 * off - 2) * fk 3 (j - 3 * off - 2))) +
      ((840 * off - 3) * fk 5 (j - 5 * off - 4) + 168 * ((j - 5 * off - 4) * fk 5 (j - 5 * off - 4))) +
      ((if hasK7 then (if (j0 % 4 == 0) = true then (840 * off - 3) + 120 * (4 * pos7Lo r)
          else (840 * off - 3) + 120 * (4 * pos7Lo r - 2)) else 0) *
          (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) u else 0) +
        u * (240 * (if hasK7 then fvCoarse (j0 % 4 == 0) (gk 7) (pos7Lo r) u else 0))) := by
    unfold oddTailFnLo; rw [hp3_idx, hp5_idx]; ring
  have hs3P := Finset.sum_range_succ (fun i => fk 3 i) (j - 3 * off - 2)
  have hs3Q := Finset.sum_range_succ (fun i => i * fk 3 i) (j - 3 * off - 2)
  have hs5P := Finset.sum_range_succ (fun i => fk 5 i) (j - 5 * off - 4)
  have hs5Q := Finset.sum_range_succ (fun i => i * fk 5 i) (j - 5 * off - 4)
  dsimp only [j0] at h7_diff htail_eq
  rw [← Nat.add_sub_assoc hle_sum, htel, hp3_step, hp5_step, hs3P, hs3Q, hs5P, hs5Q]
  simp only [Nat.add_assoc] at h7_diff ⊢
  rw [h7_diff, htail_eq]
  simp only [Nat.mul_add]
  omega

private theorem evenStepFnLo_sub_tail_telescope {hasK8 : Bool} {r u P2 Q2 P4 Q4 P6 Q6 P8 Q8 : ℕ}
    (hr1 : 1 ≤ r)
    (hk8_cond : (hasK8 = false → r + u < rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ r))
    (hP2 : P2 = ∑ i ∈ range (pos2Lo r), fk 2 i) (hQ2 : Q2 = ∑ i ∈ range (pos2Lo r), i * fk 2 i)
    (hP4 : P4 = ∑ i ∈ range (pos4Lo r), fk 4 i) (hQ4 : Q4 = ∑ i ∈ range (pos4Lo r), i * fk 4 i)
    (hP6 : P6 = ∑ i ∈ range (pos6Lo r), gk 6 i) (hQ6 : Q6 = ∑ i ∈ range (pos6Lo r), (4 * i) * gk 6 i)
    (hP8 : P8 = ∑ i ∈ range (pos8Lo r), gk 8 i) (hQ8 : Q8 = ∑ i ∈ range (pos8Lo r), (4 * i) * gk 8 i) :
    let j0 := jMin + 2 * r
    let j := j0 + 2 * u - 1
    (420 * ((2 * off + 2) * P2 + Q2) + 210 * ((4 * off + 4) * P4 + Q4) +
      140 * ((6 * off + 24) * P6 + Q6) + 105 * ((8 * off + 32) * P8 + Q8)) +
      ((∑ v ∈ range (u + 1), evenStepFnLo hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) v) -
        evenTailFnLo hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) u) =
    420 * ((2 * off + 2) * (∑ i ∈ range (j - 2 * off + 1), fk 2 i) + ∑ i ∈ range (j - 2 * off + 1), i * fk 2 i) +
    210 * ((4 * off + 4) * (∑ i ∈ range (j - 4 * off + 1), fk 4 i) + ∑ i ∈ range (j - 4 * off + 1), i * fk 4 i) +
    140 * ((6 * off + 24) * (∑ i ∈ range ((j - 6 * off) / 4 + 1), gk 6 i) +
      ∑ i ∈ range ((j - 6 * off) / 4 + 1), (4 * i) * gk 6 i) +
    105 * ((8 * off + 32) * (∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), gk 8 i) +
      ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), (4 * i) * gk 8 i) := by
  intro j0 j
  have htel := evenStepFnLo_telescope (hasK8 := hasK8) (r := r) (u := u) hk8_cond hP2 hQ2 hP4 hQ4 hP6 hQ6 hP8 hQ8
  dsimp only at htel
  have hle_sum : evenTailFnLo hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) u ≤
      ∑ v ∈ range (u + 1), evenStepFnLo hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) v := by
    rw [Finset.sum_range_succ]
    exact le_trans (evenTailFnLo_le hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) u) (Nat.le_add_left _ _)
  have hp2_step : (j0 + 2 * u) - 2 * off + 1 = (j - 2 * off + 1) + 1 := by
    dsimp [j, j0, jMin, off, r0, R]; omega
  have hp2_idx : j - 2 * off + 1 = pos2Lo r + 2 * u + 1 := by
    dsimp [j, j0, pos2Lo, jMin, off, r0, R]; omega
  have hp4_step : (j0 + 2 * u) - 4 * off + 1 = (j - 4 * off + 1) + 1 := by
    dsimp [j, j0, jMin, off, r0, R]; omega
  have hp4_idx : j - 4 * off + 1 = pos4Lo r + 2 * u + 1 := by
    dsimp [j, j0, pos4Lo, jMin, off, r0, R]; omega
  have hcoarse_step (g : ℕ → ℕ) (posFn : ℕ → ℕ) (c b0 : ℕ)
      (hadv : ∀ K, posFn (r + K) = posFn r + (if (j0 % 4 == 0) = true then (K + 1) / 2 else K / 2))
      (hpos_odd : (j0 % 4 == 0) = false → 1 ≤ posFn r) :
      c * (b0 * (∑ i ∈ range (posFn (r + (u + 1))), g i) + ∑ i ∈ range (posFn (r + (u + 1))), (4 * i) * g i) =
      c * (b0 * (∑ i ∈ range (posFn (r + u)), g i) + ∑ i ∈ range (posFn (r + u)), (4 * i) * g i) +
      ((if (j0 % 4 == 0) = true then c * (b0 + 4 * posFn r) else c * (b0 + (4 * posFn r - 2))) *
          fvCoarse (j0 % 4 == 0) g (posFn r) u +
        u * ((2 * c) * fvCoarse (j0 % 4 == 0) g (posFn r) u)) := by
    have ha1 := hadv u
    have ha2 := hadv (u + 1)
    have hpar : j0 % 4 = 0 ∨ j0 % 4 = 2 := by dsimp [j0, jMin]; omega
    rcases hpar with h0 | h2
    · have hb : (j0 % 4 == 0) = true := by simp [h0]
      rw [hb] at ha1 ha2
      by_cases hev : u % 2 = 0
      · have hd : posFn (r + (u + 1)) = posFn (r + u) + 1 := by dsimp at ha1 ha2; omega
        have hidx : posFn (r + u) = posFn r + u / 2 := by dsimp at ha1; omega
        rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hidx]
        simp only [fvCoarse, hb, ↓reduceIte, hev]
        have hu2 : 2 * (u / 2) = u := by omega
        have hlin : u * (2 * c * g (posFn r + u / 2)) = c * (4 * (u / 2)) * g (posFn r + u / 2) := by
          calc u * (2 * c * g (posFn r + u / 2))
              = (2 * (u / 2)) * (2 * c * g (posFn r + u / 2)) := by rw [hu2]
            _ = c * (4 * (u / 2)) * g (posFn r + u / 2) := by ring
        ring_nf at hlin ⊢; linarith
      · have hd : posFn (r + (u + 1)) = posFn (r + u) := by dsimp at ha1 ha2; omega
        rw [hd]; simp [fvCoarse, hb, hev]
    · have hb : (j0 % 4 == 0) = false := by simp [h2]
      have hp1 := hpos_odd hb
      rw [hb] at ha1 ha2
      by_cases hodd : u % 2 = 1
      · have hd : posFn (r + (u + 1)) = posFn (r + u) + 1 := by dsimp at ha1 ha2; omega
        have hidx : posFn (r + u) = posFn r + u / 2 := by dsimp at ha1; omega
        rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, hidx]
        simp only [fvCoarse, hb, Bool.false_eq_true, ↓reduceIte, hodd]
        have hu2 : u = 2 * (u / 2) + 1 := by omega
        have hsub : b0 + (4 * posFn r - 2) + 2 = b0 + 4 * posFn r := by omega
        have hlin : c * (b0 + (4 * posFn r - 2)) * g (posFn r + u / 2) +
            u * (2 * c * g (posFn r + u / 2)) =
            c * (b0 * g (posFn r + u / 2) + (4 * (posFn r + u / 2)) * g (posFn r + u / 2)) := by
          have hmul2 : u * (2 * c * g (posFn r + u / 2)) =
              (2 * (u / 2) + 1) * (2 * c * g (posFn r + u / 2)) := congrArg (· * _) hu2
          rw [hmul2]
          calc c * (b0 + (4 * posFn r - 2)) * g (posFn r + u / 2) +
                (2 * (u / 2) + 1) * (2 * c * g (posFn r + u / 2))
              = c * ((b0 + (4 * posFn r - 2) + 2) + 4 * (u / 2)) * g (posFn r + u / 2) := by ring
            _ = c * (b0 * g (posFn r + u / 2) + (4 * (posFn r + u / 2)) * g (posFn r + u / 2)) := by
                  rw [hsub]; ring
        ring_nf at hlin ⊢; linarith
      · have hd : posFn (r + (u + 1)) = posFn (r + u) := by dsimp at ha1 ha2; omega
        rw [hd]; simp [fvCoarse, hb, hodd]
  have hp6_cnt1 : (j - 6 * off) / 4 + 1 = pos6Lo (r + u) := by
    dsimp [j, j0, pos6Lo, jMin, off, r0, R]; omega
  have hp6_cnt2 : (j0 + 2 * u - 6 * off) / 4 + 1 = pos6Lo (r + (u + 1)) := by
    dsimp [j0, pos6Lo, jMin, off, r0, R]; omega
  have h6_diff := hcoarse_step (gk 6) pos6Lo 140 (6 * off + 24) (fun K => pos6Lo_adv_eq r K)
    (fun _ => by dsimp [pos6Lo, jMin, off, r0, R]; omega)
  have h8_diff :
      105 * ((8 * off + 32) * (∑ i ∈ range (if 8 * off ≤ j0 + 2 * u then (j0 + 2 * u - 8 * off) / 4 + 1 else 0), gk 8 i) +
        ∑ i ∈ range (if 8 * off ≤ j0 + 2 * u then (j0 + 2 * u - 8 * off) / 4 + 1 else 0), (4 * i) * gk 8 i) =
      105 * ((8 * off + 32) * (∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), gk 8 i) +
        ∑ i ∈ range (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0), (4 * i) * gk 8 i) +
      ((if hasK8 then (if (j0 % 4 == 0) = true then 105 * (8 * off + 32 + 4 * pos8Lo r)
          else 105 * (8 * off + 32 + (4 * pos8Lo r - 2))) else 0) *
          (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) u else 0) +
        u * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) u else 0))) := by
    cases hasK8 with
    | false =>
      have hlt := hk8_cond.1 rfl
      have hno1 : ¬ (8 * off ≤ j0 + 2 * u) := by dsimp [j0, rK8Lo, jMin, off, r0, R] at hlt ⊢; omega
      have hno2 : ¬ (8 * off ≤ j) := by omega
      simp [hno1, hno2]
    | true =>
      have hge := hk8_cond.2 rfl
      simp only [↓reduceIte]
      have hcnt1 : (if 8 * off ≤ j then (j - 8 * off) / 4 + 1 else 0) = pos8Lo (r + u) := by
        unfold pos8Lo
        have h4o : 4 ∣ off := by decide
        have hpar : (j0 + 2 * u) % 2 = 0 := by dsimp [j0, jMin]; omega
        by_cases h1 : 8 * off ≤ j
        · have h2 : 8 * off ≤ jMin + 2 * (r + u) - 2 := by dsimp [j, j0, jMin] at h1 ⊢; omega
          simp only [h1, h2, ↓reduceIte]
          apply congrArg (· + 1)
          dsimp [j, j0, jMin] at h1 h2 ⊢; omega
        · have h2 : ¬ 8 * off ≤ jMin + 2 * (r + u) - 2 := by dsimp [j, j0, jMin] at h1 ⊢; omega
          simp only [h1, h2, ↓reduceIte]
      have hcnt2 : (if 8 * off ≤ j0 + 2 * u then (j0 + 2 * u - 8 * off) / 4 + 1 else 0) = pos8Lo (r + (u + 1)) := by
        unfold pos8Lo; simp only [show jMin + 2 * (r + (u + 1)) - 2 = j0 + 2 * u by dsimp [j0]; omega]
      rw [hcnt1, hcnt2]
      exact hcoarse_step (gk 8) pos8Lo 105 (8 * off + 32) (fun K => pos8Lo_adv_eq r K hge) (fun hodd => by
        have hnot0 : j0 % 4 ≠ 0 := by simpa using hodd
        have hne : r ≠ rK8Lo := by intro heq; subst heq; exact hnot0 (by decide)
        rw [pos8Lo_eq_pos (by omega)]; omega)
  have htail_eq :
      evenTailFnLo hasK8 (j0 % 4 == 0) (pos2Lo r) (pos4Lo r) (pos6Lo r) (pos8Lo r) u =
      420 * ((2 * off + 2) * fk 2 (j - 2 * off + 1) + (j - 2 * off + 1) * fk 2 (j - 2 * off + 1)) +
      210 * ((4 * off + 4) * fk 4 (j - 4 * off + 1) + (j - 4 * off + 1) * fk 4 (j - 4 * off + 1)) +
      ((if (j0 % 4 == 0) = true then 140 * (6 * off + 24 + 4 * pos6Lo r)
          else 140 * (6 * off + 24 + (4 * pos6Lo r - 2))) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Lo r) u +
        u * ((2 * 140) * fvCoarse (j0 % 4 == 0) (gk 6) (pos6Lo r) u)) +
      ((if hasK8 then (if (j0 % 4 == 0) = true then 105 * (8 * off + 32 + 4 * pos8Lo r)
          else 105 * (8 * off + 32 + (4 * pos8Lo r - 2))) else 0) *
          (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) u else 0) +
        u * (210 * (if hasK8 then fvCoarse (j0 % 4 == 0) (gk 8) (pos8Lo r) u else 0))) := by
    unfold evenTailFnLo; rw [hp2_idx, hp4_idx]; ring
  have hs2P := Finset.sum_range_succ (fun i => fk 2 i) (j - 2 * off + 1)
  have hs2Q := Finset.sum_range_succ (fun i => i * fk 2 i) (j - 2 * off + 1)
  have hs4P := Finset.sum_range_succ (fun i => fk 4 i) (j - 4 * off + 1)
  have hs4Q := Finset.sum_range_succ (fun i => i * fk 4 i) (j - 4 * off + 1)
  rw [← Nat.add_sub_assoc hle_sum, htel, hp2_step, hp4_step, hp6_cnt1, hp6_cnt2,
      hs2P, hs2Q, hs4P, hs4Q, h6_diff, h8_diff, htail_eq]
  simp only [Nat.mul_add, Nat.add_mul]
  omega

private theorem div2_sub_lt {j j0 k : ℕ} (hge : j0 ≤ j) (hhi : j < j0 + 2 * k - 1)
    (hpar : (j - j0) % 2 ≠ 0) : (j - (j0 + 1)) / 2 < k - 1 := by omega

private theorem eq_add_one_add_two_mul_div2 {j j0 : ℕ} (hge : j0 ≤ j)
    (hpar : (j - j0) % 2 ≠ 0) : j = (j0 + 1) + 2 * ((j - (j0 + 1)) / 2) := by omega

private theorem step1_odd_rest_le_jMax {j j0 jMin limit K nGrid r : ℕ}
    (hj : j < jMin + 2 * (r + K) - 1) (hlim : limit ≤ nGrid - 1) (hKr : r + K ≤ limit)
    (hj0 : j0 = jMin + 2 * r) (hu : j = (j0 + 1) + 2 * ((j - (j0 + 1)) / 2)) :
    (j0 + 1) + 2 * ((j - (j0 + 1)) / 2) ≤ jMin + 2 * (nGrid - 1) - 1 := by omega

private theorem checkOdd0Lo_spec {a : ℤ} {bO dO tO bE dE tE : ℕ}
    (h : checkOdd0Lo a bO dO tO bE dE tE = true) :
    a ≤ ((bO + ((dO - tO) &&& ((1 : ℕ) <<< 96 - 1)) : ℕ) : ℤ) -
        ((bE + ((dE - tE) &&& ((1 : ℕ) <<< 96 - 1)) : ℕ) : ℤ) := by
  unfold checkOdd0Lo at h; exact of_decide_eq_true h

private theorem checkOddRestLo_spec {gctx : GridCtx} {j0 K : ℕ} {mob1 : MobState}
    {bO bE dO tO dE tE : ℕ} (hK : ¬ K ≤ 1)
    (h : checkOddRestLo gctx j0 K mob1 bO bE dO tO dE tE = true) :
    let x0_p1 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 1)
    let xEnd_p1 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * K - 2)
    let abOdd := tileAffineBoundsLoThetaStep1 (j0 + 1) (K - 1) x0_p1.1 x0_p1.2 xEnd_p1.2
      mob1.H_lo mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56
    tileCheckSwarLo gctx (K - 1) abOdd.1 abOdd.2 bO bE ((dO - tO) >>> 96) ((dE - tE) >>> 96) = true := by
  unfold checkOddRestLo at h; rwa [ite_eq_right hK] at h

private theorem checkOdd0Lo_real {a : ℤ} (s : ℤ) {bO dO tO bE dE tE hdO hdE : ℕ}
    (h : checkOdd0Lo a bO dO tO bE dE tE = true)
    (hsO : (dO - tO) &&& ((1 : ℕ) <<< 96 - 1) = hdO)
    (hsE : (dE - tE) &&& ((1 : ℕ) <<< 96 - 1) = hdE) :
    (a : ℝ) + (s : ℝ) * ((0 : ℕ) : ℝ) ≤
      ((bO + hdO : ℕ) : ℝ) - ((bE + hdE : ℕ) : ℝ) := by
  have h0dec : a ≤ ((bO + ((dO - tO) &&& ((1 : ℕ) <<< 96 - 1)) : ℕ) : ℤ) -
      ((bE + ((dE - tE) &&& ((1 : ℕ) <<< 96 - 1)) : ℕ) : ℤ) := checkOdd0Lo_spec h
  rw [hsO, hsE] at h0dec
  have h0R : (a : ℝ) ≤ ((bO + hdO : ℕ) : ℝ) - ((bE + hdE : ℕ) : ℝ) := by exact_mod_cast h0dec
  simpa using h0R

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
theorem checkTileLoThetaStep1_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {limit : ℕ} (hlim_le : limit ≤ nGrid - 1)
    {gs gs' : GridStateLo} (hgs : gs.Valid) (hgs_pos : 1 ≤ gs.r) (hlt : gs.r < limit)
    (hk7_cond : (hasK7 = false → limit ≤ rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ gs.r))
    (hk8_cond : (hasK8 = false → limit ≤ rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ gs.r))
    (hok : checkTileLoThetaStep1 pctx gctx hasK7 hasK8 limit gs = (true, gs')) :
    gs'.Valid ∧ gs.r < gs'.r ∧ gs'.r ≤ limit ∧
    ∀ j, jMin + 2 * gs.r - 1 ≤ j → j < jMin + 2 * gs'.r - 1 → thetaGridIneqLoStep1 j := by
  have hbd_c := hbd; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbdP1, hbdQ1, hbdWcB⟩ := hbd_c
  have hgctx_c := hgctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hglogLo, hglogHi, hgP1, hgQ1, hgwcB⟩ := hgctx_c
  have hgs_c := hgs
  obtain ⟨hrN, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8,
    hst2, hb2, hbb2, htot2, hst3, hb3, hbb3, htot3, hst4, hb4, hbb4, htot4, hst5, hb5, hbb5, htot5,
    hst6, hb6, hbb6, htot6, hst7, hb7, hbb7, htot7, hst8, hb8, hbb8, htot8, hmob⟩ := hgs_c
  unfold checkTileLoThetaStep1 at hok; dsimp only at hok
  let j0 := jMin + 2 * gs.r
  let maxK := min 1024 (limit - gs.r)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo := x0.1 / B
  cases hmob_step : advanceMob roughMu M847f.RoundedLog.logNatBounds56
      gctx.logBLo56 gctx.logBHi56 dLo gs.mob with
  | mk okMob mob1 =>
  rw [hmob_step] at hok; dsimp only at hok
  cases okMob with | false => simp at hok | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases hguard : decide (mob1.H_lo ≤ 2 * Q56) with
  | false => rw [hguard] at hok; simp at hok
  | true =>
  rw [hguard] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hH_ub : mob1.H_lo ≤ 2 * Q56 := by simpa [decide_eq_true_eq] using hguard
  have hmob1 := advanceMob_sound
    (by rw [hglogLo]; exact logB_bounds56.1) (by rw [hglogHi]; exact logB_bounds56.2)
    (fun n hn => M847f.RoundedLog.logNatBounds56_spec hn) hmob hmob_step
  let dNext := nextNonZeroMuLoop roughMu 1000 (dLo + 1)
  cases hchk1 : tileChkW j0 dNext 1 with
  | false => rw [hchk1] at hok; simp at hok
  | true =>
  rw [hchk1] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  let K := M847f.Stage3.findTileWidth (tileChkW j0 dNext) maxK
  let xEnd := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * K - 1)
  have hK_spec := M847f.Stage3.findTileWidth_spec (tileChkW j0 dNext) (maxK := maxK) (by dsimp [maxK]; omega) hchk1
  obtain ⟨hK1, hK_le_max, hK_chk⟩ := hK_spec
  have hK1024 : K ≤ 1024 := le_trans hK_le_max (Nat.min_le_left _ _)
  have hKr_le : gs.r + K ≤ limit := by have := le_trans hK_le_max (Nat.min_le_right _ _); omega
  let x0_odd := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 - 1)
  let dLo_odd := x0_odd.1 / B
  cases hmob0_step : advanceMob roughMu M847f.RoundedLog.logNatBounds56
      gctx.logBLo56 gctx.logBHi56 dLo_odd gs.mob with
  | mk okMob0 mob0 =>
  rw [hmob0_step] at hok; dsimp only at hok
  cases okMob0 with | false => simp at hok | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases hguard0 : decide (mob0.H_lo ≤ 2 * Q56) with
  | false => rw [hguard0] at hok; simp at hok
  | true =>
  rw [hguard0] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hH_ub0 : mob0.H_lo ≤ 2 * Q56 := by simpa [decide_eq_true_eq] using hguard0
  have hmob0 := advanceMob_sound
    (by rw [hglogLo]; exact logB_bounds56.1) (by rw [hglogHi]; exact logB_bounds56.2)
    (fun n hn => M847f.RoundedLog.logNatBounds56_spec hn) hmob hmob0_step
  let dNext0 := nextNonZeroMuLoop roughMu 1000 (dLo_odd + 1)
  cases hchk0 : tileChkW (j0 - 1) dNext0 1 with
  | false => rw [hchk0] at hok; simp at hok
  | true =>
  rw [hchk0] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hp2_bd : pos2Lo gs.r + 2048 ≤ st2End := by dsimp [pos2Lo, st2End, st2Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp3_bd : pos3Lo gs.r + 2048 ≤ st3End := by dsimp [pos3Lo, st3End, st3Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp4_bd : pos4Lo gs.r + 2048 ≤ st4End := by dsimp [pos4Lo, st4End, st4Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp5_bd : pos5Lo gs.r + 2048 ≤ st5End := by dsimp [pos5Lo, st5End, st5Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp6_bd : pos6Lo gs.r + 512 ≤ st6End := by dsimp [pos6Lo, st6End, st6Base, jMin, jMax, off, r0, R, Lc, nGrid] at hrN ⊢; omega
  have hp7_bd : pos7Lo gs.r + 512 ≤ st7End := by
    by_cases h7 : gs.r ≤ rK7Lo
    · rw [pos7Lo_eq_zero h7]; decide
    · rw [pos7Lo_eq_pos (by omega)]; dsimp [st7End, st7Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_bd : pos8Lo gs.r + 512 ≤ st8End := by
    by_cases h8 : gs.r ≤ rK8Lo
    · rw [pos8Lo_eq_zero h8]; decide
    · rw [pos8Lo_eq_pos (by omega)]; dsimp [st8End, st8Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  cases hsl2 : gs.st2.slice (pos2Lo gs.r) 2048 with | mk st2' raw2 =>
  cases hsl3 : gs.st3.slice (pos3Lo gs.r) 2048 with | mk st3' raw3 =>
  cases hsl4 : gs.st4.slice (pos4Lo gs.r) 2048 with | mk st4' raw4 =>
  cases hsl5 : gs.st5.slice (pos5Lo gs.r) 2048 with | mk st5' raw5 =>
  cases hsl6 : gs.st6.slice (pos6Lo gs.r) 512 with | mk st6' raw6 =>
  cases hsl7 : (if hasK7 then gs.st7.slice (pos7Lo gs.r) 512 else (gs.st7, 0)) with | mk st7' raw7 =>
  cases hsl8 : (if hasK8 then gs.st8.slice (pos8Lo gs.r) 512 else (gs.st8, 0)) with | mk st8' raw8 =>
  rw [hsl2, hsl3, hsl4, hsl5, hsl6, hsl7, hsl8] at hok; dsimp only at hok
  let isEven : Bool := j0 % 4 == 0
  let deltaOdd := tileDeltaOddLo gctx hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) raw3 raw5 raw7
  let deltaEven := tileDeltaEvenLo gctx hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) raw2 raw4 raw6 raw8
  let tailOdd := tileTailOddLo gctx hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) raw3 raw5 raw7
  let tailEven := tileTailEvenLo gctx hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) raw2 raw4 raw6 raw8
  let baseOdd := (840 * off - 3) * gctx.P1 + 840 * gctx.Q1 +
    (840 * off - 3) * gs.P3 + 280 * gs.Q3 +
    (840 * off - 3) * gs.P5 + 168 * gs.Q5 +
    (840 * off - 3) * gs.P7 + 120 * gs.Q7
  let baseEven := 420 * ((2 * off + 2) * gs.P2 + gs.Q2) +
    210 * ((4 * off + 4) * gs.P4 + gs.Q4) +
    140 * ((6 * off + 24) * gs.P6 + gs.Q6) +
    105 * ((8 * off + 32) * gs.P8 + gs.Q8)
  let abEven := tileAffineBoundsLoThetaStep1 j0 K x0.1 x0.2 xEnd.2
    mob1.H_lo mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56
  let ab0 := tileAffineBoundsLoThetaStep1 (j0 - 1) 1 x0_odd.1 x0_odd.2 x0.2
    mob0.H_lo mob0.M_int mob0.L_hi mob0.A_int mob0.AL_lo gctx.wcB gctx.logBLo56
  cases hswarE : tileCheckSwarLo gctx K abEven.1 abEven.2 baseOdd baseEven deltaOdd deltaEven with
  | false => rw [hswarE] at hok; simp at hok
  | true =>
  rw [hswarE] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases hchk0_swar : checkOdd0Lo ab0.1 baseOdd deltaOdd tailOdd baseEven deltaEven tailEven with
  | false => rw [hchk0_swar] at hok; simp at hok
  | true =>
  rw [hchk0_swar] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hodd_rest_ok : checkOddRestLo gctx j0 K mob1 baseOdd baseEven deltaOdd tailOdd deltaEven tailEven = true :=
    if_not_false_eq_true (congrArg Prod.fst hok)
  have hgs_eq : (if (!checkOddRestLo gctx j0 K mob1 baseOdd baseEven deltaOdd tailOdd deltaEven tailEven) = true then (false, gs) else
      (true, tileAdvanceStateLo pctx hasK7 hasK8 ((jMin + 2 * gs.r) % 4 == 0) K
        gs (pos2Lo gs.r) (pos3Lo gs.r) (pos4Lo gs.r) (pos5Lo gs.r) (pos6Lo gs.r) (pos7Lo gs.r) (pos8Lo gs.r)
        raw2 raw3 raw4 raw5 raw6 raw7 raw8 st2' st3' st4' st5' st6' st7' st8' mob1)) = (true, gs') := hok
  rw [hodd_rest_ok] at hgs_eq
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hgs_eq
  subst hgs_eq
  have s2 := slice_2048_lo_hi_24 hst2 hb2 hbb2 (by omega) hsl2; dsimp only at s2
  obtain ⟨h2v, h2b, h2bb, h2tot, h2raw, h2lt, h2lo, h2hi⟩ := s2
  have s3 := slice_2048_lo_hi_24 hst3 hb3 hbb3 (by omega) hsl3; dsimp only at s3
  obtain ⟨h3v, h3b, h3bb, h3tot, h3raw, h3lt, h3lo, h3hi⟩ := s3
  have s4 := slice_2048_lo_hi_24 hst4 hb4 hbb4 (by omega) hsl4; dsimp only at s4
  obtain ⟨h4v, h4b, h4bb, h4tot, h4raw, h4lt, h4lo, h4hi⟩ := s4
  have s5 := slice_2048_lo_hi_24 hst5 hb5 hbb5 (by omega) hsl5; dsimp only at s5
  obtain ⟨h5v, h5b, h5bb, h5tot, h5raw, h5lt, h5lo, h5hi⟩ := s5
  have s6 := slice_512_coarse_24 isEven hst6 hb6 hbb6 (by omega) hsl6; dsimp only at s6
  obtain ⟨h6v, h6b, h6bb, h6tot, h6raw, h6lt, h6w⟩ := s6
  have s7_all : st7'.Valid (gk 7) ∧ st7'.baseIdx ≤ pos7Lo gs.r ∧ st7'.blockBins = 16384 ∧
      st7'.baseIdx + st7'.blocks.length * st7'.blockBins = st7End ∧
      (hasK7 = true → raw7 = word (2 ^ 24) 512 (fun i => gk 7 (pos7Lo gs.r + i))) ∧
      (hasK7 = true → ∀ i < 512, gk 7 (pos7Lo gs.r + i) < 2 ^ 24) ∧
      (hasK7 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 7) (pos7Lo gs.r))) := by
    cases hasK7 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsl7
      obtain ⟨rfl, rfl⟩ := hsl7
      exact ⟨hst7, hb7, hbb7, htot7, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl7
      have s7 := slice_512_coarse_24 isEven hst7 hb7 hbb7 (by omega) hsl7; dsimp only at s7
      obtain ⟨h7v', h7b', h7bb', h7tot', h7raw', h7lt', h7w'⟩ := s7
      exact ⟨h7v', h7b', h7bb', by rw [h7tot', htot7], fun _ => h7raw', fun _ => h7lt', fun _ => h7w'⟩
  obtain ⟨h7v, h7b, h7bb, h7tot, h7raw, h7lt, h7w⟩ := s7_all
  have s8_all : st8'.Valid (gk 8) ∧ st8'.baseIdx ≤ pos8Lo gs.r ∧ st8'.blockBins = 16384 ∧
      st8'.baseIdx + st8'.blocks.length * st8'.blockBins = st8End ∧
      (hasK8 = true → raw8 = word (2 ^ 24) 512 (fun i => gk 8 (pos8Lo gs.r + i))) ∧
      (hasK8 = true → ∀ i < 512, gk 8 (pos8Lo gs.r + i) < 2 ^ 24) ∧
      (hasK8 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 8) (pos8Lo gs.r))) := by
    cases hasK8 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsl8
      obtain ⟨rfl, rfl⟩ := hsl8
      exact ⟨hst8, hb8, hbb8, htot8, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl8
      have s8 := slice_512_coarse_24 isEven hst8 hb8 hbb8 (by omega) hsl8; dsimp only at s8
      obtain ⟨h8v', h8b', h8bb', h8tot', h8raw', h8lt', h8w'⟩ := s8
      exact ⟨h8v', h8b', h8bb', by rw [h8tot', htot8], fun _ => h8raw', fun _ => h8lt', fun _ => h8w'⟩
  obtain ⟨h8v, h8b, h8bb, h8tot, h8raw, h8lt, h8w⟩ := s8_all
  have hp2_le : pos2Lo gs.r < 2 ^ 29 := by dsimp [pos2Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp3_le : pos3Lo gs.r < 2 ^ 29 := by dsimp [pos3Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp4_le : pos4Lo gs.r < 2 ^ 29 := by dsimp [pos4Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp5_le : pos5Lo gs.r < 2 ^ 29 := by dsimp [pos5Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp6_le : pos6Lo gs.r < 2 ^ 26 := by dsimp [pos6Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp7_le : pos7Lo gs.r < 2 ^ 26 := by
    by_cases h7 : gs.r ≤ rK7Lo
    · rw [pos7Lo_eq_zero h7]; decide
    · rw [pos7Lo_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_le : pos8Lo gs.r < 2 ^ 25 := by
    by_cases h8 : gs.r ≤ rK8Lo
    · rw [pos8Lo_eq_zero h8]; decide
    · rw [pos8Lo_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hdOdd := tileDeltaOddLo_spec hgctx hp3_le hp5_le hp7_le h3lt h3lo h3hi h5lt h5lo h5hi h7lt h7w
  have hdEven := tileDeltaEvenLo_spec hgctx hp2_le hp4_le hp6_le hp8_le h2lt h2lo h2hi h4lt h4lo h4hi h6lt h6w h8lt h8w
  have hdOdd_le : ∀ u < 1024, oddTailFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) u ≤
      ∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) v := fun u hu => by
    rw [Finset.sum_range_succ]
    exact le_trans (oddTailFnLo_le _ _ _ _ _ _) (Nat.le_add_left _ _)
  have hdEven_le : ∀ u < 1024, evenTailFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) u ≤
      ∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) v := fun u hu => by
    rw [Finset.sum_range_succ]
    exact le_trans (evenTailFnLo_le _ _ _ _ _ _ _) (Nat.le_add_left _ _)
  have hsubOdd_eq : deltaOdd - tailOdd =
      word (2 ^ 96) 1024 (fun u => (∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) v) -
        oddTailFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) u) := by
    dsimp only [deltaOdd, tailOdd]; rw [hdOdd.1, hdOdd.2.2]; exact word96_sub_eq hdOdd_le
  have hsubEven_eq : deltaEven - tailEven =
      word (2 ^ 96) 1024 (fun u => (∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) v) -
        evenTailFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) u) := by
    dsimp only [deltaEven, tailEven]; rw [hdEven.1, hdEven.2.2]; exact word96_sub_eq hdEven_le
  have hsubOdd_lt : ∀ u < 1024, (∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) v) -
      oddTailFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) u < 2 ^ 94 := fun u hu =>
    lt_of_le_of_lt (Nat.sub_le _ _) (hdOdd.2.1 u hu)
  have hsubEven_lt : ∀ u < 1024, (∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) v) -
      evenTailFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) u < 2 ^ 94 := fun u hu =>
    lt_of_le_of_lt (Nat.sub_le _ _) (hdEven.2.1 u hu)
  have hspO := word96_split_head_tail
    (f := fun u => (∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) v) -
      oddTailFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) u)
    (lt_trans (hsubOdd_lt 0 (by decide : 0 < 1024)) (by decide : 2 ^ 94 < 2 ^ 96))
  have hspE := word96_split_head_tail
    (f := fun u => (∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) v) -
      evenTailFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) u)
    (lt_trans (hsubEven_lt 0 (by decide : 0 < 1024)) (by decide : 2 ^ 94 < 2 ^ 96))
  rw [← hsubOdd_eq] at hspO
  rw [← hsubEven_eq] at hspE
  have hswar_even := tileCheckSwarLo_spec hgctx hK1024 hdOdd.1 hdOdd.2.1 hdEven.1 hdEven.2.1 hswarE
  refine ⟨?_, by change gs.r < gs.r + K; omega, by change gs.r + K ≤ limit; exact hKr_le, ?_⟩
  · exact tileAdvanceStateLo_valid hp hlim_le hgs hK1024 hKr_le hk7_cond hk8_cond
      h2v h2b h2bb (by rw [h2tot, htot2]) h2raw h2lt
      h3v h3b h3bb (by rw [h3tot, htot3]) h3raw h3lt
      h4v h4b h4bb (by rw [h4tot, htot4]) h4raw h4lt
      h5v h5b h5bb (by rw [h5tot, htot5]) h5raw h5lt
      h6v h6b h6bb (by rw [h6tot, htot6]) h6raw h6lt
      h7v h7b h7bb h7tot h7raw h7lt
      h8v h8b h8bb h8tot h8raw h8lt hmob1.1
  · intro j hj_lo hj_hi
    change j < jMin + 2 * (gs.r + K) - 1 at hj_hi
    have hj0_ge : jMin ≤ j0 := by dsimp [j0]; omega
    have hj0_divR : j0 / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hrN ⊢; omega
    have hj0m1_divR : (j0 - 1) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hrN ⊢; omega
    have hjend_divR : (j0 + 2 * (K - 1)) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hlim_le hKr_le hK1 ⊢; omega
    have hjnextE_divR : (j0 + 2 * K - 1) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hlim_le hKr_le ⊢; omega
    have hx0_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
      (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') hj0_divR
    have hx0m1_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
      (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') hj0m1_divR
    have hx0_nd := expHalf_node_bounds hj0_divR
    have hxend_nd := expHalf_node_bounds hjend_divR
    have hxnextE_nd := expHalf_node_bounds hjnextE_divR
    have hspec_next := nextNonZeroMuLoop_spec roughMu 1000 (dLo + 1)
    have hchk_lt : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))).2 < dNext * B := by
      simpa [tileChkW, decide_eq_true_eq] using hK_chk
    by_cases hj0_odd : j = j0 - 1
    · subst hj0_odd
      have h0_ge : jMin ≤ j0 - 1 := by dsimp [j0, jMin] at hgs_pos ⊢; omega
      have h0_le : j0 - 1 ≤ jMax - 1 := by dsimp [j0, jMin, jMax, nGrid] at hlt hlim_le ⊢; omega
      have hx0m1_nd := expHalf_node_bounds hj0m1_divR
      have hnode_ge_B0 : B ≤ M847f.MonotonicityBridge.node (j0 - 1) :=
        le_trans hmin_br (le_trans (expHalf_node_bounds (by decide)).1 (M847f.MonotonicityBridge.node_mono (by omega)))
      have hnode_lt_max0 : M847f.MonotonicityBridge.node (j0 - 1) < (Dmax + 1) * B :=
        lt_of_le_of_lt (le_trans (M847f.MonotonicityBridge.node_mono (by omega)) (expHalf_node_bounds (by decide)).2) hmax_br
      have hD_le0 : mob0.D ≤ M847f.MonotonicityBridge.node (j0 - 1) / B := by
        rw [hmob0.2]; exact Nat.div_le_div_right hx0m1_nd.1
      have hD_zero0 : ∀ d, mob0.D < d → d ≤ M847f.MonotonicityBridge.node (j0 - 1) / B → roughMu d = 0 := by
        intro d hd1 hd2
        have hspec_next0 := nextNonZeroMuLoop_spec roughMu 1000 (dLo_odd + 1)
        have hchk0_lt : x0_odd.2 < dNext0 * B := by simpa [tileChkW, decide_eq_true_eq] using hchk0
        have hlt_dNext0 : M847f.MonotonicityBridge.node (j0 - 1) / B < dNext0 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (lt_of_le_of_lt hx0m1_nd.2 hchk0_lt)
        rw [hmob0.2] at hd1; exact hspec_next0.2 d (by omega) (by omega)
      have hnext_end0 : M847f.MonotonicityBridge.node ((j0 - 1) + 2 * 0 + 1) ≤ x0.2 := by
        rw [show (j0 - 1) + 2 * 0 + 1 = j0 by omega]; exact hx0_nd.2
      have hk7_0 : (hasK7 = false → gs.r + 0 < rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ gs.r) :=
        ⟨fun h => by have := hk7_cond.1 h; omega, hk7_cond.2⟩
      have hk8_0 : (hasK8 = false → gs.r + 0 < rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ gs.r) :=
        ⟨fun h => by have := hk8_cond.1 h; omega, hk8_cond.2⟩
      have hodd_tel0 := oddStepFnLo_sub_tail_telescope (hasK7 := hasK7) (r := gs.r) (u := 0) (P1 := bd.P1) (Q1 := bd.Q1)
        hgs_pos hk7_0 hP3 hQ3 hP5 hQ5 hP7 hQ7
      have heven_tel0 := evenStepFnLo_sub_tail_telescope (hasK8 := hasK8) (r := gs.r) (u := 0)
        hgs_pos hk8_0 hP2 hQ2 hP4 hQ4 hP6 hQ6 hP8 hQ8
      dsimp only at hodd_tel0 heven_tel0
      have hswar0 := checkOdd0Lo_real ab0.2 hchk0_swar hspO.1 hspE.1
      dsimp only [baseOdd, baseEven, isEven] at hswar0
      have hjeq0 : jMin + 2 * gs.r = j0 := rfl
      rw [hjeq0] at hodd_tel0 heven_tel0
      simp only [zero_add, Finset.sum_range_one] at hswar0 hodd_tel0 heven_tel0
      rw [hgP1, hgQ1] at hswar0
      have hj0m1_add : j0 + 2 * 0 - 1 = j0 - 1 := by omega
      rw [hj0m1_add] at hodd_tel0 heven_tel0
      rw [hodd_tel0, heven_tel0] at hswar0
      have hshort0 := short_840M_lower (j := j0 - 1) h0_ge (by omega)
        (lt_of_lt_of_le (by decide) hnode_ge_B0)
        bd.P1 bd.Q1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hbdP1 hbdQ1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      dsimp only at hshort0
      have hstep := psi_grid_ineq_lo_theta_step1_from_swar (j0 := j0 - 1) (K := 1) (u := 0)
        (X0_lo := x0_odd.1) (X0_hi := x0_odd.2) (Xnext_end_hi := x0.2)
        (mob := mob0) h0_ge (by omega) (by decide) (by decide) (by decide) hH_ub0 hx0m1_br.1 hx0m1_br.2
        hmob0.1 hD_le0 hD_zero0 hnode_lt_max0 hnode_ge_B0 hnext_end0
        (by dsimp only [ab0]; rw [Prod.mk.eta, hgwcB, hbdWcB, hglogLo]) hshort0 hswar0
      simpa [thetaGridIneqLoStep1] using hstep
    · have hj_ge : j0 ≤ j := by dsimp [j0] at hj_lo ⊢; omega
      by_cases hpar : (j - j0) % 2 = 0
      · let u := (j - j0) / 2
        have hu : u < K := by dsimp [u, j0] at hj_hi hpar ⊢; omega
        have hj_eq : j = j0 + 2 * u := by dsimp [u]; omega
        rw [hj_eq]
        have hju_le_max1 : j0 + 2 * u ≤ jMax - 1 := by dsimp [j0, jMax, jMin, nGrid] at hlim_le hKr_le hu ⊢; omega
        have hnext_end : M847f.MonotonicityBridge.node (j0 + 2 * u + 1) ≤ xEnd.2 :=
          le_trans (M847f.MonotonicityBridge.node_mono (by omega)) hxnextE_nd.2
        have hnode_ge_x0 : x0.1 ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) :=
          le_trans hx0_nd.1 (M847f.MonotonicityBridge.node_mono (by omega))
        have hnode_le_end : M847f.MonotonicityBridge.node (j0 + 2 * u) ≤
            (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))).2 :=
          le_trans (M847f.MonotonicityBridge.node_mono (by omega)) hxend_nd.2
        have hnode_ge_B : B ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) :=
          le_trans hmin_br (le_trans (expHalf_node_bounds (by decide)).1 (M847f.MonotonicityBridge.node_mono (by omega)))
        have hnode_lt_max : M847f.MonotonicityBridge.node (j0 + 2 * u) < (Dmax + 1) * B :=
          lt_of_le_of_lt (le_trans (M847f.MonotonicityBridge.node_mono (by omega)) (expHalf_node_bounds (by decide)).2) hmax_br
        have hD_le : mob1.D ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B := by
          rw [hmob1.2]; exact Nat.div_le_div_right hnode_ge_x0
        have hD_zero : ∀ d, mob1.D < d → d ≤ M847f.MonotonicityBridge.node (j0 + 2 * u) / B → roughMu d = 0 := by
          intro d hd1 hd2
          have hlt_dNext : M847f.MonotonicityBridge.node (j0 + 2 * u) / B < dNext :=
            (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (lt_of_le_of_lt hnode_le_end hchk_lt)
          rw [hmob1.2] at hd1; exact hspec_next.2 d (by omega) (by omega)
        have hodd_tel := oddStepFnLo_telescope (hasK7 := hasK7) (u := u) (P1 := bd.P1) (Q1 := bd.Q1)
          ⟨fun h => by have := hk7_cond.1 h; omega, hk7_cond.2⟩ hP3 hQ3 hP5 hQ5 hP7 hQ7
        have heven_tel := evenStepFnLo_telescope (hasK8 := hasK8) (u := u)
          ⟨fun h => by have := hk8_cond.1 h; omega, hk8_cond.2⟩ hP2 hQ2 hP4 hQ4 hP6 hQ6 hP8 hQ8
        have hswar_u := hswar_even u hu
        dsimp only [baseOdd, baseEven, isEven] at hswar_u
        have hjeq_u : jMin + 2 * gs.r = j0 := rfl
        rw [hjeq_u] at hodd_tel heven_tel
        rw [hgP1, hgQ1] at hswar_u
        rw [hodd_tel, heven_tel] at hswar_u
        have hshort_u := short_840M_lower (j := j0 + 2 * u) (by omega) (by omega)
          (lt_of_lt_of_le (by decide) hnode_ge_B)
          bd.P1 bd.Q1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hbdP1 hbdQ1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        dsimp only at hshort_u
        exact psi_grid_ineq_lo_theta_step1_from_swar (j0 := j0) (K := K) (u := u)
          (X0_lo := x0.1) (X0_hi := x0.2) (Xnext_end_hi := xEnd.2)
          (mob := mob1) hj0_ge hju_le_max1 hK1 hK1024 hu hH_ub hx0_br.1 hx0_br.2
          hmob1.1 hD_le hD_zero hnode_lt_max hnode_ge_B hnext_end
          (by dsimp only [abEven]; rw [Prod.mk.eta, hgwcB, hbdWcB, hglogLo]) hshort_u hswar_u
      · have hK2 : 2 ≤ K := by dsimp [j0] at hj_ge hj_hi hpar; omega
        have hnotK1 : ¬ K ≤ 1 := by omega
        let u' := (j - (j0 + 1)) / 2
        have hj_hi_k : j < j0 + 2 * K - 1 := by
          have heq : jMin + 2 * (gs.r + K) = j0 + 2 * K := by dsimp [j0]; ring
          rwa [heq] at hj_hi
        have hu' : u' < K - 1 := div2_sub_lt hj_ge hj_hi_k hpar
        have hj_eq : j = (j0 + 1) + 2 * u' := eq_add_one_add_two_mul_div2 hj_ge hpar
        rw [hj_eq]
        have hju'_le_max1 : (j0 + 1) + 2 * u' ≤ jMax - 1 :=
          step1_odd_rest_le_jMax hj_hi hlim_le hKr_le rfl hj_eq
        let x0_p1 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 1)
        let xEnd_p1 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * K - 2)
        have hjp1_divR : (j0 + 1) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hlim_le hKr_le hK2 ⊢; omega
        have hjendp1_divR : (j0 + 2 * K - 2) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hlim_le hKr_le hK2 ⊢; omega
        have hx0p1_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
          (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') hjp1_divR
        have hxendp1_nd := expHalf_node_bounds hjendp1_divR
        have hidx_p1 : (j0 + 1) + 2 * u' + 1 ≤ j0 + 2 * K - 2 := by omega
        have hnext_end_p1 : M847f.MonotonicityBridge.node ((j0 + 1) + 2 * u' + 1) ≤ xEnd_p1.2 :=
          le_trans (M847f.MonotonicityBridge.node_mono hidx_p1) hxendp1_nd.2
        have hnode_ge_x0 : x0.1 ≤ M847f.MonotonicityBridge.node ((j0 + 1) + 2 * u') :=
          le_trans hx0_nd.1 (M847f.MonotonicityBridge.node_mono (by omega))
        have hnode_le_end : M847f.MonotonicityBridge.node ((j0 + 1) + 2 * u') ≤
            (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 + 2 * (K - 1))).2 :=
          le_trans (M847f.MonotonicityBridge.node_mono (by omega)) hxend_nd.2
        have hnode_ge_B : B ≤ M847f.MonotonicityBridge.node ((j0 + 1) + 2 * u') :=
          le_trans hmin_br (le_trans (expHalf_node_bounds (by decide)).1 (M847f.MonotonicityBridge.node_mono (by omega)))
        have hnode_lt_max : M847f.MonotonicityBridge.node ((j0 + 1) + 2 * u') < (Dmax + 1) * B :=
          lt_of_le_of_lt (le_trans (M847f.MonotonicityBridge.node_mono (by omega)) (expHalf_node_bounds (by decide)).2) hmax_br
        have hD_le : mob1.D ≤ M847f.MonotonicityBridge.node ((j0 + 1) + 2 * u') / B := by
          rw [hmob1.2]; exact Nat.div_le_div_right hnode_ge_x0
        have hD_zero : ∀ d, mob1.D < d → d ≤ M847f.MonotonicityBridge.node ((j0 + 1) + 2 * u') / B → roughMu d = 0 := by
          intro d hd1 hd2
          have hlt_dNext : M847f.MonotonicityBridge.node ((j0 + 1) + 2 * u') / B < dNext :=
            (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (lt_of_le_of_lt hnode_le_end hchk_lt)
          rw [hmob1.2] at hd1; exact hspec_next.2 d (by omega) (by omega)
        have hswar_odd_rest : tileCheckSwarLo gctx (K - 1)
            (tileAffineBoundsLoThetaStep1 (j0 + 1) (K - 1) x0_p1.1 x0_p1.2 xEnd_p1.2
              mob1.H_lo mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56).1
            (tileAffineBoundsLoThetaStep1 (j0 + 1) (K - 1) x0_p1.1 x0_p1.2 xEnd_p1.2
              mob1.H_lo mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo gctx.wcB gctx.logBLo56).2
            baseOdd baseEven ((deltaOdd - tailOdd) >>> 96) ((deltaEven - tailEven) >>> 96) = true := by
          exact checkOddRestLo_spec hnotK1 hodd_rest_ok
        have hshiftOdd_lt : ∀ v < 1024, (if v < 1023 then (∑ w ∈ range (v + 2), oddStepFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) w) -
            oddTailFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) (v + 1) else 0) < 2 ^ 94 := fun v hv => by
          split_ifs with hv1023
          · exact hsubOdd_lt (v + 1) (by omega)
          · decide
        have hshiftEven_lt : ∀ v < 1024, (if v < 1023 then (∑ w ∈ range (v + 2), evenStepFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) w) -
            evenTailFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) (v + 1) else 0) < 2 ^ 94 := fun v hv => by
          split_ifs with hv1023
          · exact hsubEven_lt (v + 1) (by omega)
          · decide
        have hswar_u' := tileCheckSwarLo_spec hgctx (by omega : K - 1 ≤ 1024) hspO.2 hshiftOdd_lt hspE.2 hshiftEven_lt hswar_odd_rest u' hu'
        have hu'_1023 : u' < 1023 := by omega
        simp only [hu'_1023, ↓reduceIte] at hswar_u'
        have hodd_tel' := oddStepFnLo_sub_tail_telescope (hasK7 := hasK7) (r := gs.r) (u := u' + 1) (P1 := bd.P1) (Q1 := bd.Q1)
          hgs_pos ⟨fun h => by have := hk7_cond.1 h; omega, hk7_cond.2⟩ hP3 hQ3 hP5 hQ5 hP7 hQ7
        have heven_tel' := evenStepFnLo_sub_tail_telescope (hasK8 := hasK8) (r := gs.r) (u := u' + 1)
          hgs_pos ⟨fun h => by have := hk8_cond.1 h; omega, hk8_cond.2⟩ hP2 hQ2 hP4 hQ4 hP6 hQ6 hP8 hQ8
        have hj_tel_eq : j0 + 2 * (u' + 1) - 1 = (j0 + 1) + 2 * u' := by omega
        dsimp only at hodd_tel' heven_tel'
        rw [hj_tel_eq] at hodd_tel' heven_tel'
        dsimp only [baseOdd, baseEven, isEven] at hswar_u'
        have hjeq_u' : jMin + 2 * gs.r = j0 := rfl
        rw [hjeq_u'] at hodd_tel' heven_tel'
        rw [hgP1, hgQ1] at hswar_u'
        rw [hodd_tel', heven_tel'] at hswar_u'
        have hshort_u' := short_840M_lower (j := (j0 + 1) + 2 * u') (by omega) (by omega)
          (lt_of_lt_of_le (by decide) hnode_ge_B)
          bd.P1 bd.Q1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hbdP1 hbdQ1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        dsimp only at hshort_u'
        exact psi_grid_ineq_lo_theta_step1_from_swar (j0 := j0 + 1) (K := K - 1) (u := u')
          (X0_lo := x0_p1.1) (X0_hi := x0_p1.2) (Xnext_end_hi := xEnd_p1.2)
          (mob := mob1) (by omega) hju'_le_max1 (by omega) (by omega) hu' hH_ub hx0p1_br.1 hx0p1_br.2
          hmob1.1 hD_le hD_zero hnode_lt_max hnode_ge_B hnext_end_p1
          (by rw [Prod.mk.eta, hgwcB, hbdWcB, hglogLo]) hshort_u' hswar_u'

theorem walkTilesLoopLoThetaStep1_sound {bd : BaseData} (hbd : bd.Valid)
    {pctx : ProfileCtx} (hp : pctx.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd)
    (hmin_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMin).1 ≥ B)
    (hmax_br : (M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor jMax).2 < (Dmax + 1) * B)
    {hasK7 hasK8 : Bool} {limit : ℕ} (hlim_le : limit ≤ nGrid - 1)
    (hk7_lim : hasK7 = false → limit ≤ rK7Lo)
    (hk8_lim : hasK8 = false → limit ≤ rK8Lo) :
    ∀ (fuel : ℕ) (gs gsEnd : GridStateLo),
      gs.Valid → 1 ≤ gs.r → gs.r ≤ limit → (hasK7 = true → rK7Lo ≤ gs.r) → (hasK8 = true → rK8Lo ≤ gs.r) →
      walkTilesLoopLoThetaStep1 pctx gctx hasK7 hasK8 limit fuel gs = (true, gsEnd) →
      gsEnd.Valid ∧ gsEnd.r = limit ∧ ∀ j, jMin + 2 * gs.r - 1 ≤ j → j < jMin + 2 * limit - 1 → thetaGridIneqLoStep1 j := by
  intro fuel
  induction fuel with
  | zero =>
    intro gs gsEnd hgs _ hstart _ _ hok
    simp only [walkTilesLoopLoThetaStep1, Prod.mk.injEq, decide_eq_true_eq] at hok
    obtain ⟨hge, rfl⟩ := hok
    exact ⟨hgs, by omega, fun j hj1 hj2 => by omega⟩
  | succ fuel ih =>
    intro gs gsEnd hgs hrpos hstart hk7_ge hk8_ge hok
    unfold walkTilesLoopLoThetaStep1 at hok
    by_cases hdone : limit ≤ gs.r
    · rw [ite_eq_left hdone] at hok
      simp only [Prod.mk.injEq, true_and] at hok; subst hok
      exact ⟨hgs, by omega, fun j hj1 hj2 => by omega⟩
    · rw [ite_eq_right hdone] at hok
      cases htile : checkTileLoThetaStep1 pctx gctx hasK7 hasK8 limit gs with
      | mk ok1 gs1 =>
        rw [htile] at hok; dsimp only at hok
        cases ok1 with
        | false => simp at hok
        | true =>
          simp only [↓reduceIte] at hok
          have ht := checkTileLoThetaStep1_sound hbd hp hgctx hmin_br hmax_br hlim_le hgs hrpos (by omega)
            ⟨hk7_lim, hk7_ge⟩ ⟨hk8_lim, hk8_ge⟩ htile
          have hrest := ih gs1 gsEnd ht.1 (by omega) ht.2.2.1 (fun h => le_trans (hk7_ge h) ht.2.1.le)
            (fun h => le_trans (hk8_ge h) ht.2.1.le) hok
          refine ⟨hrest.1, hrest.2.1, fun j hj1 hj2 => ?_⟩
          by_cases hlt1 : j < jMin + 2 * gs1.r - 1
          · exact ht.2.2.2 j hj1 hlt1
          · exact hrest.2.2 j (by omega) hj2

set_option maxHeartbeats 800000 in
theorem walkStepCheckLoThetaStep1_sound {hasK7 hasK8 : Bool} {lim fuel : ℕ}
    (hlim_le : lim ≤ nGrid - 1) {cp0 cp1 : GridCheckpointLo}
    (hcp0 : cp0.Valid) (hcp0_pos : 1 ≤ cp0.r) (hstart : cp0.r ≤ lim)
    (hk7_lim : hasK7 = false → lim ≤ rK7Lo) (hk7_ge : hasK7 = true → rK7Lo ≤ cp0.r)
    (hk8_lim : hasK8 = false → lim ≤ rK8Lo) (hk8_ge : hasK8 = true → rK8Lo ≤ cp0.r)
    (hok : walkStepCheckLoThetaStep1 hasK7 hasK8 lim fuel cp0 cp1 = true) :
    cp1.Valid ∧ ∀ j, jMin + 2 * cp0.r - 1 ≤ j → j < jMin + 2 * lim - 1 → thetaGridIneqLoStep1 j := by
  unfold walkStepCheckLoThetaStep1 at hok
  simp only [Bool.and_eq_true] at hok
  cases hloop : walkTilesLoopLoThetaStep1 M847f.Exec1.cachedProfileCtx.val cachedGridCtx.val hasK7 hasK8 lim fuel
      (resumeGridStateLo M847f.Exec2.cachedPowerData cp0) with
  | mk ok1 gsEnd =>
  rw [hloop] at hok; dsimp only at hok
  obtain ⟨rfl, hcp⟩ := hok
  have hs := walkTilesLoopLoThetaStep1_sound M847f.Exec1.baseData_valid M847f.Exec1.cachedProfileCtx_valid
    cachedGridCtx_valid hmin_br hmax_br hlim_le hk7_lim hk8_lim fuel _ _
    (resumeGridStateLo_valid M847f.Exec2.cachedPowerData_valid hcp0) hcp0_pos hstart hk7_ge hk8_ge hloop
  have hcp_v := toCheckpointLo_valid hs.1
  rw [cpLoEq_eq hcp] at hcp_v
  exact ⟨hcp_v, hs.2.2⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
private theorem checkSingleOddBinLoThetaStep1Core_sound {bd : BaseData} (hbd : bd.Valid)
    {gctx : GridCtx} (hgctx : gctx.Valid bd) {hasK7 hasK8 : Bool} {gs : GridStateLo}
    (hgs : gs.Valid) (hgs_pos : 1 ≤ gs.r) (hgs_lt : gs.r ≤ nGrid - 1)
    (hk7_cond : (hasK7 = false → gs.r + 1 ≤ rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ gs.r))
    (hk8_cond : (hasK8 = false → gs.r + 1 ≤ rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ gs.r))
    (hok : checkSingleOddBinLoThetaStep1Core gctx hasK7 hasK8 gs = true) :
    thetaGridIneqLoStep1 (jMin + 2 * gs.r - 1) := by
  have hbd_c := hbd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbdP1, hbdQ1, hbdWcB⟩ := hbd_c
  have hgctx_c := hgctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hglogLo, hglogHi, hgP1, hgQ1, hgwcB⟩ := hgctx_c
  have hgs_c := hgs
  obtain ⟨hrN, hP2, hQ2, hP3, hQ3, hP4, hQ4, hP5, hQ5, hP6, hQ6, hP7, hQ7, hP8, hQ8,
    hst2, hb2, hbb2, htot2, hst3, hb3, hbb3, htot3, hst4, hb4, hbb4, htot4, hst5, hb5, hbb5, htot5,
    hst6, hb6, hbb6, htot6, hst7, hb7, hbb7, htot7, hst8, hb8, hbb8, htot8, hmob⟩ := hgs_c
  unfold checkSingleOddBinLoThetaStep1Core at hok; dsimp only at hok
  let j0 := jMin + 2 * gs.r
  let x0_odd := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor (j0 - 1)
  let x0 := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j0
  let dLo_odd := x0_odd.1 / B
  cases hmob0_step : advanceMob roughMu M847f.RoundedLog.logNatBounds56
      gctx.logBLo56 gctx.logBHi56 dLo_odd gs.mob with
  | mk okMob0 mob0 =>
  rw [hmob0_step] at hok; dsimp only at hok
  cases okMob0 with | false => simp at hok | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases hguard0 : decide (mob0.H_lo ≤ 2 * Q56) with
  | false => rw [hguard0] at hok; simp at hok
  | true =>
  rw [hguard0] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hH_ub0 : mob0.H_lo ≤ 2 * Q56 := by simpa [decide_eq_true_eq] using hguard0
  have hmob0 := advanceMob_sound
    (by rw [hglogLo]; exact logB_bounds56.1) (by rw [hglogHi]; exact logB_bounds56.2)
    (fun n hn => M847f.RoundedLog.logNatBounds56_spec hn) hmob hmob0_step
  let dNext0 := nextNonZeroMuLoop roughMu 1000 (dLo_odd + 1)
  cases hchk0 : tileChkW (j0 - 1) dNext0 1 with
  | false => rw [hchk0] at hok; simp at hok
  | true =>
  rw [hchk0] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hp2_bd : pos2Lo gs.r + 2048 ≤ st2End := by dsimp [pos2Lo, st2End, st2Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp3_bd : pos3Lo gs.r + 2048 ≤ st3End := by dsimp [pos3Lo, st3End, st3Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp4_bd : pos4Lo gs.r + 2048 ≤ st4End := by dsimp [pos4Lo, st4End, st4Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp5_bd : pos5Lo gs.r + 2048 ≤ st5End := by dsimp [pos5Lo, st5End, st5Base, jMin, jMax, off, r0, R, L, nGrid] at hrN ⊢; omega
  have hp6_bd : pos6Lo gs.r + 512 ≤ st6End := by dsimp [pos6Lo, st6End, st6Base, jMin, jMax, off, r0, R, Lc, nGrid] at hrN ⊢; omega
  have hp7_bd : pos7Lo gs.r + 512 ≤ st7End := by
    by_cases h7 : gs.r ≤ rK7Lo
    · rw [pos7Lo_eq_zero h7]; decide
    · rw [pos7Lo_eq_pos (by omega)]; dsimp [st7End, st7Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_bd : pos8Lo gs.r + 512 ≤ st8End := by
    by_cases h8 : gs.r ≤ rK8Lo
    · rw [pos8Lo_eq_zero h8]; decide
    · rw [pos8Lo_eq_pos (by omega)]; dsimp [st8End, st8Base, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  cases hsl2 : gs.st2.slice (pos2Lo gs.r) 2048 with | mk st2' raw2 =>
  cases hsl3 : gs.st3.slice (pos3Lo gs.r) 2048 with | mk st3' raw3 =>
  cases hsl4 : gs.st4.slice (pos4Lo gs.r) 2048 with | mk st4' raw4 =>
  cases hsl5 : gs.st5.slice (pos5Lo gs.r) 2048 with | mk st5' raw5 =>
  cases hsl6 : gs.st6.slice (pos6Lo gs.r) 512 with | mk st6' raw6 =>
  cases hsl7 : (if hasK7 then gs.st7.slice (pos7Lo gs.r) 512 else (gs.st7, 0)) with | mk st7' raw7 =>
  cases hsl8 : (if hasK8 then gs.st8.slice (pos8Lo gs.r) 512 else (gs.st8, 0)) with | mk st8' raw8 =>
  rw [hsl2, hsl3, hsl4, hsl5, hsl6, hsl7, hsl8] at hok; dsimp only at hok
  have s2 := slice_2048_lo_hi_24 hst2 hb2 hbb2 (by omega) hsl2; dsimp only at s2
  obtain ⟨-, -, -, -, -, h2lt, h2lo, h2hi⟩ := s2
  have s3 := slice_2048_lo_hi_24 hst3 hb3 hbb3 (by omega) hsl3; dsimp only at s3
  obtain ⟨-, -, -, -, -, h3lt, h3lo, h3hi⟩ := s3
  have s4 := slice_2048_lo_hi_24 hst4 hb4 hbb4 (by omega) hsl4; dsimp only at s4
  obtain ⟨-, -, -, -, -, h4lt, h4lo, h4hi⟩ := s4
  have s5 := slice_2048_lo_hi_24 hst5 hb5 hbb5 (by omega) hsl5; dsimp only at s5
  obtain ⟨-, -, -, -, -, h5lt, h5lo, h5hi⟩ := s5
  let isEven : Bool := j0 % 4 == 0
  have s6 := slice_512_coarse_24 isEven hst6 hb6 hbb6 (by omega) hsl6; dsimp only at s6
  obtain ⟨-, -, -, -, -, h6lt, h6w⟩ := s6
  have h7_sub : (hasK7 = true → ∀ i < 512, gk 7 (pos7Lo gs.r + i) < 2 ^ 24) ∧
      (hasK7 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw7;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 7) (pos7Lo gs.r))) := by
    cases hasK7 with
    | false => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl7
      have s7 := slice_512_coarse_24 isEven hst7 hb7 hbb7 (by omega) hsl7; dsimp only at s7
      obtain ⟨-, -, -, -, -, h7lt', h7w'⟩ := s7
      exact ⟨fun _ => h7lt', fun _ => h7w'⟩
  have h8_sub : (hasK8 = true → ∀ i < 512, gk 8 (pos8Lo gs.r + i) < 2 ^ 24) ∧
      (hasK8 = true → (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw8;
        if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven (gk 8) (pos8Lo gs.r))) := by
    cases hasK8 with
    | false => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | true =>
      simp only [↓reduceIte] at hsl8
      have s8 := slice_512_coarse_24 isEven hst8 hb8 hbb8 (by omega) hsl8; dsimp only at s8
      obtain ⟨-, -, -, -, -, h8lt', h8w'⟩ := s8
      exact ⟨fun _ => h8lt', fun _ => h8w'⟩
  have hp2_le : pos2Lo gs.r < 2 ^ 29 := by dsimp [pos2Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp3_le : pos3Lo gs.r < 2 ^ 29 := by dsimp [pos3Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp4_le : pos4Lo gs.r < 2 ^ 29 := by dsimp [pos4Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp5_le : pos5Lo gs.r < 2 ^ 29 := by dsimp [pos5Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp6_le : pos6Lo gs.r < 2 ^ 26 := by dsimp [pos6Lo, jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp7_le : pos7Lo gs.r < 2 ^ 26 := by
    by_cases h7 : gs.r ≤ rK7Lo
    · rw [pos7Lo_eq_zero h7]; decide
    · rw [pos7Lo_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hp8_le : pos8Lo gs.r < 2 ^ 25 := by
    by_cases h8 : gs.r ≤ rK8Lo
    · rw [pos8Lo_eq_zero h8]; decide
    · rw [pos8Lo_eq_pos (by omega)]; dsimp [jMin, jMax, off, r0, R, nGrid] at hrN ⊢; omega
  have hdOdd := tileDeltaOddLo_spec hgctx hp3_le hp5_le hp7_le h3lt h3lo h3hi h5lt h5lo h5hi h7_sub.1 h7_sub.2
  have hdEven := tileDeltaEvenLo_spec hgctx hp2_le hp4_le hp6_le hp8_le h2lt h2lo h2hi h4lt h4lo h4hi h6lt h6w h8_sub.1 h8_sub.2
  have hdOdd_le : ∀ u < 1024, oddTailFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) u ≤
      ∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) v := fun u hu => by
    rw [Finset.sum_range_succ]; exact le_trans (oddTailFnLo_le _ _ _ _ _ _) (Nat.le_add_left _ _)
  have hdEven_le : ∀ u < 1024, evenTailFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) u ≤
      ∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) v := fun u hu => by
    rw [Finset.sum_range_succ]; exact le_trans (evenTailFnLo_le _ _ _ _ _ _ _) (Nat.le_add_left _ _)
  have hsubOdd_eq : tileDeltaOddLo gctx hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) raw3 raw5 raw7 -
      tileTailOddLo gctx hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) raw3 raw5 raw7 =
      word (2 ^ 96) 1024 (fun u => (∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) v) -
        oddTailFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) u) := by
    rw [hdOdd.1, hdOdd.2.2]; exact word96_sub_eq hdOdd_le
  have hsubEven_eq : tileDeltaEvenLo gctx hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) raw2 raw4 raw6 raw8 -
      tileTailEvenLo gctx hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) raw2 raw4 raw6 raw8 =
      word (2 ^ 96) 1024 (fun u => (∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) v) -
        evenTailFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) u) := by
    rw [hdEven.1, hdEven.2.2]; exact word96_sub_eq hdEven_le
  have hspO := word96_split_head_tail
    (f := fun u => (∑ v ∈ range (u + 1), oddStepFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) v) -
      oddTailFnLo hasK7 isEven (pos3Lo gs.r) (pos5Lo gs.r) (pos7Lo gs.r) u)
    (lt_trans (lt_of_le_of_lt (Nat.sub_le _ _) (hdOdd.2.1 0 (by decide : 0 < 1024))) (by decide : 2 ^ 94 < 2 ^ 96))
  have hspE := word96_split_head_tail
    (f := fun u => (∑ v ∈ range (u + 1), evenStepFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) v) -
      evenTailFnLo hasK8 isEven (pos2Lo gs.r) (pos4Lo gs.r) (pos6Lo gs.r) (pos8Lo gs.r) u)
    (lt_trans (lt_of_le_of_lt (Nat.sub_le _ _) (hdEven.2.1 0 (by decide : 0 < 1024))) (by decide : 2 ^ 94 < 2 ^ 96))
  rw [← hsubOdd_eq] at hspO
  rw [← hsubEven_eq] at hspE
  have h0_ge : jMin ≤ j0 - 1 := by dsimp [j0, jMin] at hgs_pos ⊢; omega
  have hj0_divR : j0 / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hgs_lt ⊢; omega
  have hj0m1_divR : (j0 - 1) / R < 16384 := by dsimp [j0, jMin, jMax, R, nGrid] at hgs_lt ⊢; omega
  have hx0m1_br := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
    (fun r' hr' => M847f.MicroAnchor.rowAnchor_bounds hr') hj0m1_divR
  have hx0_nd := expHalf_node_bounds hj0_divR
  have hx0m1_nd := expHalf_node_bounds hj0m1_divR
  have hnode_ge_B0 : B ≤ M847f.MonotonicityBridge.node (j0 - 1) :=
    le_trans hmin_br (le_trans (expHalf_node_bounds (by decide)).1 (M847f.MonotonicityBridge.node_mono (by omega)))
  have hnode_lt_max0 : M847f.MonotonicityBridge.node (j0 - 1) < (Dmax + 1) * B :=
    lt_of_le_of_lt (le_trans (M847f.MonotonicityBridge.node_mono (by dsimp [j0, jMin, jMax, nGrid] at hgs_lt ⊢; omega)) (expHalf_node_bounds (by decide)).2) hmax_br
  have hD_le0 : mob0.D ≤ M847f.MonotonicityBridge.node (j0 - 1) / B := by
    rw [hmob0.2]; exact Nat.div_le_div_right hx0m1_nd.1
  have hD_zero0 : ∀ d, mob0.D < d → d ≤ M847f.MonotonicityBridge.node (j0 - 1) / B → roughMu d = 0 := by
    intro d hd1 hd2
    have hspec_next0 := nextNonZeroMuLoop_spec roughMu 1000 (dLo_odd + 1)
    have hchk0_lt : x0_odd.2 < dNext0 * B := by simpa [tileChkW, decide_eq_true_eq] using hchk0
    have hlt_dNext0 : M847f.MonotonicityBridge.node (j0 - 1) / B < dNext0 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (lt_of_le_of_lt hx0m1_nd.2 hchk0_lt)
    rw [hmob0.2] at hd1; exact hspec_next0.2 d (by omega) (by omega)
  have hnext_end0 : M847f.MonotonicityBridge.node ((j0 - 1) + 2 * 0 + 1) ≤ x0.2 := by
    rw [show (j0 - 1) + 2 * 0 + 1 = j0 by omega]; exact hx0_nd.2
  have hk7_0 : (hasK7 = false → gs.r + 0 < rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ gs.r) :=
    ⟨fun h => by have := hk7_cond.1 h; omega, hk7_cond.2⟩
  have hk8_0 : (hasK8 = false → gs.r + 0 < rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ gs.r) :=
    ⟨fun h => by have := hk8_cond.1 h; omega, hk8_cond.2⟩
  have hodd_tel0 := oddStepFnLo_sub_tail_telescope (hasK7 := hasK7) (r := gs.r) (u := 0) (P1 := bd.P1) (Q1 := bd.Q1)
    (by omega) hk7_0 hP3 hQ3 hP5 hQ5 hP7 hQ7
  have heven_tel0 := evenStepFnLo_sub_tail_telescope (hasK8 := hasK8) (r := gs.r) (u := 0)
    (by omega) hk8_0 hP2 hQ2 hP4 hQ4 hP6 hQ6 hP8 hQ8
  dsimp only at hodd_tel0 heven_tel0
  have h0R := checkOdd0Lo_real (tileAffineBoundsLoThetaStep1 (j0 - 1) 1 x0_odd.1 x0_odd.2 x0.2
      mob0.H_lo mob0.M_int mob0.L_hi mob0.A_int mob0.AL_lo gctx.wcB gctx.logBLo56).2 hok hspO.1 hspE.1
  dsimp only [isEven] at h0R
  have hjeq0 : jMin + 2 * gs.r = j0 := rfl
  rw [hjeq0] at hodd_tel0 heven_tel0
  simp only [zero_add, Finset.sum_range_one] at h0R hodd_tel0 heven_tel0
  rw [hgP1, hgQ1] at h0R
  have hj0m1_add : j0 + 2 * 0 - 1 = j0 - 1 := by omega
  rw [hj0m1_add] at hodd_tel0 heven_tel0
  rw [hodd_tel0, heven_tel0] at h0R
  have hshort0 := short_840M_lower (j := j0 - 1) h0_ge (by dsimp [j0, jMax, jMin, nGrid] at hgs_lt ⊢; omega)
    (lt_of_lt_of_le (by decide) hnode_ge_B0)
    bd.P1 bd.Q1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hbdP1 hbdQ1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  dsimp only at hshort0
  have hstep := psi_grid_ineq_lo_theta_step1_from_swar (j0 := j0 - 1) (K := 1) (u := 0)
    (X0_lo := x0_odd.1) (X0_hi := x0_odd.2) (Xnext_end_hi := x0.2)
    (mob := mob0) h0_ge (by dsimp [j0, jMax, jMin, nGrid] at hgs_lt ⊢; omega) (by decide) (by decide) (by decide) hH_ub0 hx0m1_br.1 hx0m1_br.2
    hmob0.1 hD_le0 hD_zero0 hnode_lt_max0 hnode_ge_B0 hnext_end0
    (by rw [Prod.mk.eta, hgwcB, hbdWcB, hglogLo]) hshort0 h0R
  simpa [thetaGridIneqLoStep1, j0] using hstep

theorem checkSingleOddBinLoThetaStep1_sound {hasK7 hasK8 : Bool} {cp : GridCheckpointLo}
    (hcp : cp.Valid) (hcp_pos : 1 ≤ cp.r) (hcp_lt : cp.r ≤ nGrid - 1)
    (hk7_cond : (hasK7 = false → cp.r + 1 ≤ rK7Lo) ∧ (hasK7 = true → rK7Lo ≤ cp.r))
    (hk8_cond : (hasK8 = false → cp.r + 1 ≤ rK8Lo) ∧ (hasK8 = true → rK8Lo ≤ cp.r))
    (hok : checkSingleOddBinLoThetaStep1 hasK7 hasK8 cp = true) :
    thetaGridIneqLoStep1 (jMin + 2 * cp.r - 1) := by
  have hgs_v := resumeGridStateLo_valid M847f.Exec2.cachedPowerData_valid hcp
  have hr_eq : (resumeGridStateLo M847f.Exec2.cachedPowerData cp).r = cp.r := rfl
  change checkSingleOddBinLoThetaStep1Core cachedGridCtx.val hasK7 hasK8
    (resumeGridStateLo M847f.Exec2.cachedPowerData cp) = true at hok
  generalize resumeGridStateLo M847f.Exec2.cachedPowerData cp = gs at hgs_v hr_eq hok
  rw [← hr_eq] at hcp_pos hcp_lt hk7_cond hk8_cond ⊢
  exact checkSingleOddBinLoThetaStep1Core_sound M847f.Exec1.baseData_valid cachedGridCtx_valid
    hgs_v hcp_pos hcp_lt hk7_cond hk8_cond hok

end M69c.ThetaTileLoStep1
end
