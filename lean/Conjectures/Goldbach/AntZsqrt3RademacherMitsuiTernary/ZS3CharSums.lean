import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Lattice
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Characters
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Characters

/-!
# ZS3CharSums: finite Hecke character sums over the fundamental domain `qRepBall X`

Port of Section 6 of the template QGold5Characters. Namespace `ZS3Mitsui`. Names and statements
follow HECKE_DESIGN 3.1 (Section 6 part).

## Public declarations (exact statements)

Blueprint interface (constants `480`, `480`, `4000`, exactly as in HECKE_DESIGN 3.1 / 1.5):
* `qPrimaryBall_zero : qPrimaryBall 0 = ∅`
* `qRepBall_zero : qRepBall 0 = ∅`
* `norm_sum_qRepBall_psi_zero_le {d : ZS3} (hd : d ≠ 0) {χ : QChar d} {a : Bool}
    (hne : χ ≠ 1 ∨ a = true) (heps : qCharEval χ eta = 1) (X : ℕ) :
    ‖∑ z ∈ qRepBall X, psiChar χ a 0 z‖ ≤ 480 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ))`
* `sum_qRepBall_one_approx {d : ZS3} (hd : d ≠ 0) (X : ℕ) :
    ‖(∑ z ∈ qRepBall X, psiChar (1 : QChar d) false 0 z) -
      (((Real.log etaR / Real.sqrt 3) * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ)‖ ≤
    480 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ))`
* `norm_sum_qRepBall_psi_le {d : ZS3} (hd : d ≠ 0) {χ : QChar d} {a : Bool} {m : ℤ}
    (hne : χ ≠ 1 ∨ a = true ∨ m ≠ 0) (X : ℕ) :
    ‖∑ z ∈ qRepBall X, psiChar χ a m z‖ ≤
      4000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)`

## Differences from HECKE_DESIGN
* No blueprint statement was changed. The three theorems above carry the blueprint numerals.
* EXTRA (not in the blueprint): what is actually proved is stronger by a factor two, because
  ZS3Lattice provides the sector counts with the template constants `40`, `10`
  (`card_sector_congruence_approx_sharp`, `card_sectorNeg_congruence_approx_sharp`). The sharp
  forms are public, with the same hypotheses and left-hand sides as the three theorems above:
  - `norm_sum_qRepBall_psi_zero_le_sharp` : right-hand side
    `240 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ))`
  - `sum_qRepBall_one_approx_sharp` : right-hand side
    `240 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ))`
  - `norm_sum_qRepBall_psi_le_sharp` : right-hand side
    `2000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)`
  Downstream files should keep using the blueprint numerals `480`, `480`, `4000`.
* `QGold5Mitsui.norm_exp_I_sub_le` and `QGold5Mitsui.sum_range_exp_neg_eq_zero` are used from
  the template module and are not redeclared here.

## Structure of the proofs
The template proofs (zero frequency, principal count, general frequency) are ported once, for
a family `S : ℕ → Finset ZS3` with sectors `Sec`, under the three facts collected in the private
structure `SignComp` (membership gives `0 < emb1 z`, `0 ≤ theta z < 1`; sectors of `S`; sector
count in a residue class with error `40 * sqrt (X / qnorm d) + 10`). They are instantiated at
(`qPrimaryBall`, `qSector`) and (`qRepNegBall`, `qSectorNeg`); per sign the constants are the
template ones (`60`, `120`, `1000`). On `qPrimaryBall` the character `psiChar χ a m` equals
`F z = qCharEval χ z * exp (-(2 π (m + charAngle χ) theta z) I)` and on `qRepNegBall` it equals
`τ * F z` with `τ = -1` if `a = true` and `τ = 1` otherwise. The case `χ = 1`, `m = 0`,
`a = true` is the difference of the two principal counts.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real Finset

noncomputable section

/-! ### Section 6: Finite Hecke character sums on `qRepBall X` -/

lemma qPrimaryBall_zero : qPrimaryBall 0 = ∅ := by
  ext z; simp only [mem_qPrimaryBall, Finset.notMem_empty, iff_false, not_and]
  intro hp hle; have := (qnorm_pos_iff z).mpr hp.ne_zero; omega

lemma qRepBall_zero : qRepBall 0 = ∅ := by
  ext z; simp only [mem_qRepBall, Finset.notMem_empty, iff_false, not_and]
  intro hp hle; have := (qnorm_pos_iff z).mpr hp.ne_zero; omega

private lemma qRepNegBall_zero : qRepNegBall 0 = ∅ := by
  ext z; simp only [mem_qRepNegBall, Finset.notMem_empty, iff_false, not_and]
  intro hp _ hle; have := (qnorm_pos_iff z).mpr hp.ne_zero; omega

/-- Density of each norm-sign component per unit of norm and angle. -/
private def halfDens : ℝ := Real.log etaR / (2 * Real.sqrt 3)

private lemma halfDens_le_one : halfDens ≤ 1 := by
  unfold halfDens
  rw [div_le_one (by linarith [sqrt3_pos])]; linarith [sqrt3_gt, log_etaR_lt_three]

private lemma halfDens_pos : 0 < halfDens := by
  unfold halfDens
  exact div_pos log_etaR_pos (by linarith [sqrt3_pos])

/-- The facts about one norm-sign component of the fundamental domain used below. -/
private structure SignComp (S : ℕ → Finset ZS3) (Sec : ℝ → ℝ → ℝ → Finset ZS3) : Prop where
  zero : S 0 = ∅
  pos : ∀ {X : ℕ} {z : ZS3}, z ∈ S X → 0 < emb1 z ∧ 0 ≤ theta z ∧ theta z < 1
  mem_sec : ∀ (X : ℕ) {α β : ℝ} (z : ZS3), 0 ≤ α → β ≤ 1 →
    (z ∈ Sec (X : ℝ) α β ↔ z ∈ S X ∧ α ≤ theta z ∧ theta z < β)
  count : ∀ (X : ℕ) {d : ZS3}, d ≠ 0 → ∀ (r : ZS3) {α β : ℝ}, 0 ≤ α → α ≤ β → β ≤ 1 →
    |(((Sec (X : ℝ) α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      halfDens * (β - α) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10

private lemma primaryComp : SignComp qPrimaryBall qSector where
  zero := qPrimaryBall_zero
  pos := by
    intro X z hz
    obtain ⟨htp, h0, h1⟩ := isPrimary_iff_theta.mp (mem_qPrimaryBall.mp hz).1
    exact ⟨htp.emb1_pos, h0, h1⟩
  mem_sec := by
    intro X α β z hα hβ
    rw [mem_qSector (Nat.cast_nonneg X) (by linarith) (by linarith), mem_qPrimaryBall,
      isPrimary_iff_theta]
    constructor
    · rintro ⟨htp, hle, h1, h2⟩
      exact ⟨⟨⟨htp, le_trans hα h1, lt_of_lt_of_le h2 hβ⟩, by exact_mod_cast hle⟩, h1, h2⟩
    · rintro ⟨⟨⟨htp, _, _⟩, hle⟩, h1, h2⟩
      exact ⟨htp, by exact_mod_cast hle, h1, h2⟩
  count := by
    intro X d hd r α β hα hαβ hβ
    exact card_sector_congruence_approx_sharp (Nat.cast_nonneg X) hd r (by linarith) hαβ
      (by linarith)

private lemma negComp : SignComp qRepNegBall qSectorNeg where
  zero := qRepNegBall_zero
  pos := by
    intro X z hz
    exact isRep_iff_theta.mp (mem_qRepNegBall.mp hz).1
  mem_sec := by
    intro X α β z hα hβ
    rw [mem_qSectorNeg (Nat.cast_nonneg X) (by linarith) (by linarith), mem_qRepNegBall,
      isRep_iff_theta]
    constructor
    · rintro ⟨h1, h2, hle, ha, hb⟩
      exact ⟨⟨⟨h1, le_trans hα ha, lt_of_lt_of_le hb hβ⟩, (norm_neg_iff_emb2_neg h1).mpr h2,
        by exact_mod_cast hle⟩, ha, hb⟩
    · rintro ⟨⟨⟨h1, _, _⟩, hn, hle⟩, ha, hb⟩
      exact ⟨h1, (norm_neg_iff_emb2_neg h1).mp hn, by exact_mod_cast hle, ha, hb⟩
  count := by
    intro X d hd r α β hα hαβ hβ
    exact card_sectorNeg_congruence_approx_sharp (Nat.cast_nonneg X) hd r (by linarith) hαβ
      (by linarith)

private lemma SignComp.ball_count {S : ℕ → Finset ZS3} {Sec : ℝ → ℝ → ℝ → Finset ZS3}
    (hS : SignComp S Sec) (X : ℕ) {d : ZS3} (hd : d ≠ 0) (r : ZS3) :
    |(((S X).filter (fun z => d ∣ z - r)).card : ℝ) -
      halfDens * ((X : ℝ) / (qnorm d : ℝ))| ≤
    40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10 := by
  have h := hS.count X hd r (α := 0) (β := 1) le_rfl zero_le_one le_rfl
  have hEq : Sec (X : ℝ) 0 1 = S X := by
    ext z
    rw [hS.mem_sec X z le_rfl le_rfl]
    exact ⟨fun h => h.1, fun h => ⟨h, (hS.pos h).2.1, (hS.pos h).2.2⟩⟩
  rw [hEq, sub_zero, mul_one] at h
  exact h

private lemma SignComp.card_le {S : ℕ → Finset ZS3} {Sec : ℝ → ℝ → ℝ → Finset ZS3}
    (hS : SignComp S Sec) {X : ℕ} (hX : 1 ≤ X) : ((S X).card : ℝ) ≤ 60 * (X : ℝ) := by
  have h := hS.ball_count X (d := 1) one_ne_zero 0
  have hf : (S X).filter (fun z => (1 : ZS3) ∣ z - 0) = S X := by
    ext z; simp
  rw [hf, qnorm_one, Nat.cast_one, div_one] at h
  have h2 := (abs_le.mp h).2
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hsr : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    have : Real.sqrt (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have hc : halfDens * (X : ℝ) ≤ 1 * (X : ℝ) :=
    mul_le_mul_of_nonneg_right halfDens_le_one (by linarith)
  linarith

private lemma qn_mul_err_le {N X : ℝ} (hN : 0 < N) (hNX : N ≤ X) :
    N * (40 * Real.sqrt (X / N) + 10) ≤ 50 * Real.sqrt (N * X) := by
  have hmul_sqrt : N * Real.sqrt (X / N) = Real.sqrt (N * X) := by
    calc N * Real.sqrt (X / N)
        = Real.sqrt (N ^ 2) * Real.sqrt (X / N) := by rw [Real.sqrt_sq hN.le]
      _ = Real.sqrt (N ^ 2 * (X / N)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (N * X) := by congr 1; field_simp
  have hqn_le : N ≤ Real.sqrt (N * X) := by
    have hle : N ^ 2 ≤ N * X := by nlinarith
    have := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq hN.le] at this
  linarith

private lemma self_le_sqrt_mul {N X : ℝ} (hX : 0 ≤ X) (hXN : X ≤ N) :
    X ≤ Real.sqrt (N * X) := by
  have h1 : X * X ≤ N * X := mul_le_mul_of_nonneg_right hXN hX
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_mul_self hX] at h2

private lemma sqrt_mul_le_rpow {N X : ℝ} (hN : 0 < N) (hNX : N ≤ X) :
    Real.sqrt (N * X) ≤ N ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
  have hX : 0 < X := lt_of_lt_of_le hN hNX
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hN.le hX.le]
  have h1 : N ^ (1 / 2 : ℝ) = N ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hN]; norm_num
  have h2 : X ^ (3 / 4 : ℝ) = X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hX]; norm_num
  have h3 : N ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hN.le hNX (by norm_num)
  rw [h1, h2]
  calc N ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ)
      = N ^ (1 / 4 : ℝ) * (N ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
    _ ≤ N ^ (1 / 4 : ℝ) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity))
          (by positivity)

private lemma self_le_rpow_mul {N X : ℝ} (hX : 0 < X) (hXN : X ≤ N) :
    X ≤ N ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
  have hsplit : X = X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hX]; norm_num
  have hXQ : X ^ (1 / 4 : ℝ) ≤ N ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hX.le hXN (by norm_num)
  calc X = X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := hsplit
    _ ≤ N ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hXQ (by positivity)

/-- The value of `psiChar χ a m` on the half plane `0 < emb1 z`, without the sign factor. -/
private def psiF {d : ZS3} (χ : QChar d) (m : ℤ) (z : ZS3) : ℂ :=
  qCharEval χ z *
    Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I))

private lemma norm_psiF_le_one {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) (z : ZS3) :
    ‖psiF χ m z‖ ≤ 1 := by
  unfold psiF
  rw [norm_mul, show -(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact norm_qCharEval_le_one hd χ z

private lemma psiF_zero_of_eta_one {d : ZS3} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ eta = 1) (z : ZS3) : psiF χ 0 z = qCharEval χ z := by
  unfold psiF
  rw [(charAngle_eq_zero_iff hd χ).mpr heps]
  simp

/-- Zero frequency, `χ ≠ 1`, one sign component. -/
private theorem comp_zero_le {S : ℕ → Finset ZS3} {Sec : ℝ → ℝ → ℝ → Finset ZS3}
    (hS : SignComp S Sec) {d : ZS3} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ z ∈ S X, qCharEval χ z‖ ≤ 60 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
  by_cases hX0 : X = 0
  · subst hX0; simp [hS.zero]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  have hqn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  by_cases hsmall : X ≤ qnorm d
  · calc ‖∑ z ∈ S X, qCharEval χ z‖
        ≤ ∑ z ∈ S X, ‖qCharEval χ z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ S X, (1 : ℝ) := Finset.sum_le_sum fun z _ => norm_qCharEval_le_one hd χ z
      _ = ((S X).card : ℝ) := by simp
      _ ≤ 60 * (X : ℝ) := hS.card_le hX1
      _ ≤ 60 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (self_le_sqrt_mul (Nat.cast_nonneg X) (by exact_mod_cast hsmall)) (by norm_num)
  · push Not at hsmall
    letI : Fintype (QMod d) := fintypeQMod hd
    have hfib : ∑ z ∈ S X, qCharEval χ z =
        ∑ a : QMod d, ∑ z ∈ (S X).filter (fun z => qModMk d z = a), qCharEval χ z := by
      symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hfib2 : ∑ z ∈ S X, qCharEval χ z =
        ∑ a : QMod d, χ a * (((S X).filter (fun z => qModMk d z = a)).card : ℂ) := by
      rw [hfib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc : ∑ z ∈ (S X).filter (fun z => qModMk d z = a), qCharEval χ z =
          ∑ _z ∈ (S X).filter (fun z => qModMk d z = a), χ a :=
        Finset.sum_congr rfl fun z hz => by unfold qCharEval; rw [(Finset.mem_filter.mp hz).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hzero : ∑ a : QMod d, χ a * ((halfDens * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) = 0 := by
      rw [← Finset.sum_mul, sum_qChar_apply_eq_zero_of_ne_one hχ, zero_mul]
    have hsum_eq : ∑ z ∈ S X, qCharEval χ z =
        ∑ a : QMod d, χ a *
          (((((S X).filter (fun z => qModMk d z = a)).card : ℝ) -
            halfDens * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) := by
      have hsplit : ∑ a : QMod d, χ a *
          (((((S X).filter (fun z => qModMk d z = a)).card : ℝ) -
            halfDens * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) =
          (∑ a : QMod d, χ a * (((S X).filter (fun z => qModMk d z = a)).card : ℂ)) -
            ∑ a : QMod d, χ a * ((halfDens * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      rw [hsplit, hzero, sub_zero, hfib2]
    have hnorm : ‖∑ z ∈ S X, qCharEval χ z‖ ≤
        (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
      rw [hsum_eq]
      calc ‖∑ a : QMod d, χ a *
              (((((S X).filter (fun z => qModMk d z = a)).card : ℝ) -
                halfDens * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ)‖
          ≤ ∑ a : QMod d, ‖χ a *
              (((((S X).filter (fun z => qModMk d z = a)).card : ℝ) -
                halfDens * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _a : QMod d, (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : ‖χ a‖ ≤ 1 := norm_qChar_le_one hd χ a
            obtain ⟨r, rfl⟩ := qModMk_surjective d a
            have hfilt : (S X).filter (fun z => qModMk d z = qModMk d r) =
                (S X).filter (fun z => d ∣ z - r) := by
              ext z; simp [qModMk_eq_iff]
            rw [hfilt]
            have h2 := hS.ball_count X hd r
            exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
            rw [Finset.sum_const, Finset.card_univ, card_qMod hd, nsmul_eq_mul]
    have hdX : (qnorm d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsmall.le
    have h50 := qn_mul_err_le hqn_pos hdX
    have hsq := Real.sqrt_nonneg ((qnorm d : ℝ) * (X : ℝ))
    linarith

/-- Principal count on one sign component. -/
private theorem comp_one_approx {S : ℕ → Finset ZS3} {Sec : ℝ → ℝ → ℝ → Finset ZS3}
    (hS : SignComp S Sec) {d : ZS3} (hd : d ≠ 0) (X : ℕ) :
    |(((S X).filter (fun z => IsCoprime z d)).card : ℝ) -
      halfDens * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ)| ≤
    120 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
  have hqn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  have hsq := Real.sqrt_nonneg ((qnorm d : ℝ) * (X : ℝ))
  by_cases hX0 : X = 0
  · subst hX0; simp [hS.zero]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  by_cases hsmall : X ≤ qnorm d
  · have h1 : (((S X).filter (fun z => IsCoprime z d)).card : ℝ) ≤ 60 * (X : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hS.card_le hX1)
    have h0 : (0 : ℝ) ≤ (((S X).filter (fun z => IsCoprime z d)).card : ℝ) := Nat.cast_nonneg _
    have hfrac : (qTotient d : ℝ) / (qnorm d : ℝ) ≤ 1 :=
      (div_le_one hqn_pos).mpr (by exact_mod_cast qTotient_le_qnorm hd)
    have hfrac0 : 0 ≤ (qTotient d : ℝ) / (qnorm d : ℝ) := by positivity
    have hprod : halfDens * ((qTotient d : ℝ) / (qnorm d : ℝ)) ≤ 1 := by
      calc halfDens * ((qTotient d : ℝ) / (qnorm d : ℝ)) ≤ 1 * 1 :=
            mul_le_mul halfDens_le_one hfrac hfrac0 zero_le_one
        _ = 1 := one_mul 1
    have hprod0 : 0 ≤ halfDens * ((qTotient d : ℝ) / (qnorm d : ℝ)) :=
      mul_nonneg halfDens_pos.le hfrac0
    have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    have h2 : halfDens * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) ≤ 1 * (X : ℝ) :=
      mul_le_mul_of_nonneg_right hprod hXnn
    have h3 : 0 ≤ halfDens * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) :=
      mul_nonneg hprod0 hXnn
    have hX_le : (X : ℝ) ≤ Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) :=
      self_le_sqrt_mul hXnn (by exact_mod_cast hsmall)
    rw [abs_le]; constructor <;> linarith
  · push Not at hsmall
    letI : Fintype (QMod d) := fintypeQMod hd
    letI : Fintype (QMod d)ˣ := Fintype.ofFinite _
    have hfib : ((S X).filter (fun z => IsCoprime z d)).card =
        ∑ u : (QMod d)ˣ, ((S X).filter (fun z => qModMk d z = (u : QMod d))).card := by
      have hfib0 := Finset.card_eq_sum_card_fiberwise
        (f := fun z => qModMk d z)
        (s := (S X).filter (fun z => IsCoprime z d))
        (t := Finset.univ.filter (fun x : QMod d => IsUnit x))
        (fun z hz => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, isUnit_qModMk_iff.mpr (Finset.mem_filter.mp hz).2⟩)
      rw [hfib0]
      symm
      refine Finset.sum_bij (fun (u : (QMod d)ˣ) _ => (u : QMod d))
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
        (fun _ _ _ _ h => Units.ext h)
        (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _,
          (Finset.mem_filter.mp hx).2.unit_spec⟩) ?_
      intro u _
      congr 1; ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hz, heq⟩; exact ⟨⟨hz, isUnit_qModMk_iff.mp (heq ▸ u.isUnit)⟩, heq⟩
      · rintro ⟨⟨hz, _⟩, heq⟩; exact ⟨hz, heq⟩
    have hmain : halfDens * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) =
        ∑ _u : (QMod d)ˣ, (halfDens * ((X : ℝ) / (qnorm d : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, card_qMod_units_eq_qTotient hd, nsmul_eq_mul]
      ring
    rw [hfib, Nat.cast_sum, hmain, ← Finset.sum_sub_distrib]
    calc |∑ u : (QMod d)ˣ, ((((S X).filter (fun z => qModMk d z = (u : QMod d))).card : ℝ) -
            halfDens * ((X : ℝ) / (qnorm d : ℝ)))|
        ≤ ∑ u : (QMod d)ˣ, |(((S X).filter (fun z => qModMk d z = (u : QMod d))).card : ℝ) -
            halfDens * ((X : ℝ) / (qnorm d : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : (QMod d)ˣ, (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
          refine Finset.sum_le_sum fun u _ => ?_
          obtain ⟨r, hr⟩ := qModMk_surjective d (u : QMod d)
          have hfilt : (S X).filter (fun z => qModMk d z = (u : QMod d)) =
              (S X).filter (fun z => d ∣ z - r) := by
            ext z; simp [← hr, qModMk_eq_iff]
          rw [hfilt]
          exact hS.ball_count X hd r
      _ = (qTotient d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
          rw [Finset.sum_const, Finset.card_univ, card_qMod_units_eq_qTotient hd, nsmul_eq_mul]
      _ ≤ (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast qTotient_le_qnorm hd) (by positivity)
      _ ≤ 120 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
          have hdX : (qnorm d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsmall.le
          have h50 := qn_mul_err_le hqn_pos hdX
          linarith

/-- General frequency, `(χ, m) ≠ (1, 0)`, one sign component. -/
private theorem comp_gen_le {S : ℕ → Finset ZS3} {Sec : ℝ → ℝ → ℝ → Finset ZS3}
    (hS : SignComp S Sec) {d : ZS3} (hd : d ≠ 0)
    {χ : QChar d} {m : ℤ} (hne : χ ≠ 1 ∨ m ≠ 0) (X : ℕ) :
    ‖∑ z ∈ S X, psiF χ m z‖ ≤
      1000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
  by_cases hX0 : X = 0
  · subst hX0; simp [hS.zero]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hqn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  set M : ℝ := (|m| : ℝ) + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg (m : ℝ)]
  have hMpos : 0 < M := by linarith
  set Q : ℝ := (qnorm d : ℝ) * M ^ 2
  have hQpos : 0 < Q := by positivity
  by_cases hsmall : (X : ℝ) ≤ Q
  · have htriv : ‖∑ z ∈ S X, psiF χ m z‖ ≤ 60 * (X : ℝ) := by
      calc ‖∑ z ∈ S X, psiF χ m z‖
          ≤ ∑ z ∈ S X, ‖psiF χ m z‖ := norm_sum_le _ _
        _ ≤ ((S X).card : ℝ) := by
            calc ∑ z ∈ S X, ‖psiF χ m z‖
                ≤ ∑ _z ∈ S X, (1 : ℝ) :=
                  Finset.sum_le_sum fun z _ => norm_psiF_le_one hd χ m z
              _ = ((S X).card : ℝ) := by simp
        _ ≤ 60 * (X : ℝ) := hS.card_le hX1
    have hle := self_le_rpow_mul hXpos hsmall
    have hnn : 0 ≤ Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
    calc ‖∑ z ∈ S X, psiF χ m z‖ ≤ 60 * (X : ℝ) := htriv
      _ ≤ 1000 * Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by linarith
  · push Not at hsmall
    -- Split [0, 1) into K equal angular subintervals
    set K0 : ℝ := (M ^ 2 * (X : ℝ) / (qnorm d : ℝ)) ^ (1 / 4 : ℝ)
    have hK0_ge : M < K0 := by
      dsimp [K0]
      have h1 : M ^ 4 < M ^ 2 * (X : ℝ) / (qnorm d : ℝ) := by
        rw [lt_div_iff₀ hqn_pos]
        dsimp [Q] at hsmall; nlinarith [pow_pos hMpos 2]
      have h2 := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 4)
      rwa [show (M ^ 4) ^ (1 / 4 : ℝ) = M by
        rw [← Real.rpow_natCast M 4, ← Real.rpow_mul hMpos.le]; norm_num] at h2
    set K : ℕ := ⌈K0⌉₊
    have hK_ge : K0 ≤ (K : ℝ) := Nat.le_ceil K0
    have hK_le : (K : ℝ) ≤ 2 * K0 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ K0)
      change (K : ℝ) < K0 + 1 at this
      linarith
    have hK_gt_m : Int.natAbs m < K := by
      have h1 : (Int.natAbs m : ℝ) < M := by
        dsimp [M]
        have : (Int.natAbs m : ℝ) = |(m : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        linarith
      have h2 : (Int.natAbs m : ℝ) < (K : ℝ) := lt_trans h1 (lt_of_lt_of_le hK0_ge hK_ge)
      exact_mod_cast h2
    have hKpos : 0 < K := by omega
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    set ω : ℝ := (m : ℝ) + charAngle χ
    have hω_abs : |ω| ≤ M := by
      dsimp [ω, M]
      calc |(m : ℝ) + charAngle χ| ≤ |(m : ℝ)| + |charAngle χ| := abs_add_le _ _
        _ ≤ |(m : ℝ)| + 1 := by
            rw [abs_of_nonneg (charAngle_nonneg χ)]; linarith [charAngle_lt_one χ]
    have hF : ∀ z : ZS3, psiF χ m z = qCharEval χ z *
        Complex.exp (-(((2 * Real.pi * ω * theta z : ℝ) : ℂ) * Complex.I)) := fun _ => rfl
    -- Angular pieces T j of S X
    let T : ℕ → Finset ZS3 := fun j =>
      (S X).filter (fun z => (j : ℝ) / (K : ℝ) ≤ theta z ∧ theta z < ((j + 1 : ℕ) : ℝ) / (K : ℝ))
    have hT_eq : ∀ j ∈ Finset.range K,
        T j = Sec (X : ℝ) ((j : ℝ) / (K : ℝ)) (((j + 1 : ℕ) : ℝ) / (K : ℝ)) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      have hα : 0 ≤ (j : ℝ) / (K : ℝ) := by positivity
      have hβ : ((j + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 :=
        (div_le_one hKposR).mpr (by exact_mod_cast (show j + 1 ≤ K by omega))
      ext z
      rw [Finset.mem_filter, hS.mem_sec X z hα hβ]
    have hmaps : ∀ z ∈ S X, ⌊theta z * (K : ℝ)⌋₊ ∈ Finset.range K := by
      intro z hz
      obtain ⟨_, h0, h1⟩ := hS.pos hz
      rw [Finset.mem_range]
      exact (Nat.floor_lt (mul_nonneg h0 hKposR.le)).mpr (by nlinarith)
    have hfiber : ∀ j : ℕ, (S X).filter (fun z => ⌊theta z * (K : ℝ)⌋₊ = j) = T j := by
      intro j
      ext z
      simp only [T, Finset.mem_filter]
      constructor
      · rintro ⟨hz, hfl⟩
        obtain ⟨_, h0, _⟩ := hS.pos hz
        have h1 : (j : ℝ) ≤ theta z * (K : ℝ) := by
          rw [← hfl]; exact Nat.floor_le (mul_nonneg h0 hKposR.le)
        have h2 : theta z * (K : ℝ) < ((j + 1 : ℕ) : ℝ) := by
          rw [← hfl]; push_cast; exact Nat.lt_floor_add_one _
        exact ⟨hz, (div_le_iff₀ hKposR).mpr h1, (lt_div_iff₀ hKposR).mpr h2⟩
      · rintro ⟨hz, h1, h2⟩
        refine ⟨hz, ?_⟩
        obtain ⟨_, h0, _⟩ := hS.pos hz
        rw [Nat.floor_eq_iff (mul_nonneg h0 hKposR.le)]
        exact ⟨(div_le_iff₀ hKposR).mp h1, by push_cast at h2; exact (lt_div_iff₀ hKposR).mp h2⟩
    have hpart_ball : ∑ z ∈ S X, psiF χ m z =
        ∑ j ∈ Finset.range K, ∑ z ∈ T j, psiF χ m z := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      exact Finset.sum_congr rfl fun j _ => by rw [hfiber j]
    have hcard_part : (S X).card = ∑ j ∈ Finset.range K, (T j).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      exact Finset.sum_congr rfl fun j _ => by rw [hfiber j]
    -- Replace e(-ω θ(z)) by e(-ω j / K) on each T j
    let phase : ℕ → ℂ := fun j =>
      Complex.exp (-(((2 * Real.pi * ω * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I))
    have hphase_norm : ∀ j, ‖phase j‖ = 1 := by
      intro j; dsimp [phase]
      rw [show -(((2 * Real.pi * ω * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I) =
          ((-(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have happrox_err :
        ‖(∑ j ∈ Finset.range K, ∑ z ∈ T j, psiF χ m z) -
         (∑ j ∈ Finset.range K, phase j * ∑ z ∈ T j, qCharEval χ z)‖ ≤
        400 * M * (X : ℝ) / (K : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ j ∈ Finset.range K,
              ((∑ z ∈ T j, psiF χ m z) - phase j * ∑ z ∈ T j, qCharEval χ z)‖
          ≤ ∑ j ∈ Finset.range K,
              ‖(∑ z ∈ T j, psiF χ m z) - phase j * ∑ z ∈ T j, qCharEval χ z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range K, ((T j).card : ℝ) * (2 * Real.pi * M / (K : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            calc ‖∑ z ∈ T j, (psiF χ m z - phase j * qCharEval χ z)‖
                ≤ ∑ z ∈ T j, ‖psiF χ m z - phase j * qCharEval χ z‖ := norm_sum_le _ _
              _ ≤ ∑ _z ∈ T j, (2 * Real.pi * M / (K : ℝ)) := by
                  refine Finset.sum_le_sum fun z hz => ?_
                  rcases Finset.mem_filter.mp hz with ⟨hzB, hlo, hhi⟩
                  have hfac : qCharEval χ z *
                        Complex.exp (-(((2 * Real.pi * ω * theta z : ℝ) : ℂ) * Complex.I)) -
                      phase j * qCharEval χ z =
                      qCharEval χ z *
                        (Complex.exp (((-(2 * Real.pi * ω * theta z) : ℝ) : ℂ) * Complex.I) -
                          Complex.exp (((-(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ))) : ℝ) : ℂ) *
                            Complex.I)) := by
                    dsimp only [phase]; push_cast; ring
                  rw [hF z, hfac, norm_mul]
                  have h1 : ‖qCharEval χ z‖ ≤ 1 := norm_qCharEval_le_one hd χ z
                  have h2 := QGold5Mitsui.norm_exp_I_sub_le (-(2 * Real.pi * ω * theta z))
                    (-(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ))))
                  have h3 : |-(2 * Real.pi * ω * theta z) -
                        -(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ)))| ≤
                      2 * Real.pi * M / (K : ℝ) := by
                    have heq : -(2 * Real.pi * ω * theta z) -
                          -(2 * Real.pi * ω * ((j : ℝ) / (K : ℝ))) =
                        -(2 * Real.pi * ω * (theta z - (j : ℝ) / (K : ℝ))) := by ring
                    rw [heq, abs_neg, abs_mul, abs_mul,
                      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
                    have hdiff : |theta z - (j : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
                      rw [abs_of_nonneg (by linarith)]
                      have : ((j + 1 : ℕ) : ℝ) / (K : ℝ) = (j : ℝ) / (K : ℝ) + 1 / (K : ℝ) := by
                        push_cast; rw [add_div]
                      linarith
                    calc 2 * Real.pi * |ω| * |theta z - (j : ℝ) / (K : ℝ)|
                        ≤ 2 * Real.pi * M * (1 / (K : ℝ)) := by
                          have h1' : 2 * Real.pi * |ω| ≤ 2 * Real.pi * M :=
                            mul_le_mul_of_nonneg_left hω_abs (by positivity)
                          exact mul_le_mul h1' hdiff (abs_nonneg _) (by positivity)
                      _ = 2 * Real.pi * M / (K : ℝ) := by ring
                  exact (mul_le_mul h1 (h2.trans h3) (norm_nonneg _) zero_le_one).trans_eq
                    (one_mul _)
              _ = ((T j).card : ℝ) * (2 * Real.pi * M / (K : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        _ = (∑ j ∈ Finset.range K, ((T j).card : ℝ)) * (2 * Real.pi * M / (K : ℝ)) := by
            rw [← Finset.sum_mul]
        _ = ((S X).card : ℝ) * (2 * Real.pi * M / (K : ℝ)) := by
            rw [hcard_part, Nat.cast_sum]
        _ ≤ (60 * (X : ℝ)) * (2 * Real.pi * M / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right (hS.card_le hX1) (by positivity)
        _ ≤ 400 * M * (X : ℝ) / (K : ℝ) := by
            have hfrac : 0 ≤ M * (X : ℝ) / (K : ℝ) := by positivity
            have hL : (60 * (X : ℝ)) * (2 * Real.pi * M / (K : ℝ)) =
                (120 * Real.pi) * (M * (X : ℝ) / (K : ℝ)) := by ring
            have hR : 400 * M * (X : ℝ) / (K : ℝ) = 400 * (M * (X : ℝ) / (K : ℝ)) := by ring
            rw [hL, hR]
            have : 120 * Real.pi ≤ 400 := by
              have h32 : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
              linarith
            exact mul_le_mul_of_nonneg_right this hfrac
    -- Bound ∑ j, phase j * ∑ z ∈ T j, qCharEval χ z by sector lattice counting
    letI : Fintype (QMod d) := fintypeQMod hd
    have hmain_zero : ∑ j ∈ Finset.range K, ∑ a : QMod d,
        phase j * χ a * ((halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) = 0 := by
      rcases hne with hχ | hm
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hrew : ∑ a : QMod d, phase j * χ a *
              ((halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) =
            phase j * ((halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) *
              ∑ a : QMod d, χ a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hrew, sum_qChar_apply_eq_zero_of_ne_one hχ, mul_zero]
      · by_cases hχ1 : χ = 1
        · rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hrew : ∑ j ∈ Finset.range K, phase j * χ a *
              ((halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) =
              χ a * ((halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) *
                ∑ j ∈ Finset.range K, phase j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hrew]
          have hω_eq : ω = (m : ℝ) := by
            dsimp [ω]; rw [hχ1, charAngle_one hd, add_zero]
          have hphase_eq : ∀ j ∈ Finset.range K,
              phase j = Complex.exp
                (-(((2 * Real.pi * (m : ℝ) * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
            intro j _; dsimp only [phase]; rw [hω_eq]
          rw [Finset.sum_congr rfl hphase_eq, QGold5Mitsui.sum_range_exp_neg_eq_zero hm hK_gt_m,
            mul_zero]
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hrew : ∑ a : QMod d, phase j * χ a *
                ((halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) =
              phase j * ((halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) *
                ∑ a : QMod d, χ a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [hrew, sum_qChar_apply_eq_zero_of_ne_one hχ1, mul_zero]
    have hlat_err :
        ‖∑ j ∈ Finset.range K, phase j * ∑ z ∈ T j, qCharEval χ z‖ ≤
        (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
      have hfib_all : ∑ j ∈ Finset.range K, phase j * ∑ z ∈ T j, qCharEval χ z =
          ∑ j ∈ Finset.range K, ∑ a : QMod d,
            phase j * χ a *
              (((((T j).filter (fun z => qModMk d z = a)).card : ℝ) -
                halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) := by
        have hsplit : ∑ j ∈ Finset.range K, ∑ a : QMod d,
            phase j * χ a *
              (((((T j).filter (fun z => qModMk d z = a)).card : ℝ) -
                halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) =
            (∑ j ∈ Finset.range K, ∑ a : QMod d,
              phase j * χ a * (((T j).filter (fun z => qModMk d z = a)).card : ℂ)) -
            ∑ j ∈ Finset.range K, ∑ a : QMod d,
              phase j * χ a *
                ((halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by push_cast; ring
        rw [hsplit, hmain_zero, sub_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfib_j : ∑ z ∈ T j, qCharEval χ z =
            ∑ a : QMod d, χ a * (((T j).filter (fun z => qModMk d z = a)).card : ℂ) := by
          have h1 : ∑ z ∈ T j, qCharEval χ z =
              ∑ a : QMod d, ∑ z ∈ (T j).filter (fun z => qModMk d z = a), qCharEval χ z := by
            symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
          rw [h1]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hc : ∑ z ∈ (T j).filter (fun z => qModMk d z = a), qCharEval χ z =
              ∑ _z ∈ (T j).filter (fun z => qModMk d z = a), χ a :=
            Finset.sum_congr rfl fun z hz => by
              unfold qCharEval; rw [(Finset.mem_filter.mp hz).2]
          rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hfib_j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfib_all]
      calc ‖∑ j ∈ Finset.range K, ∑ a : QMod d, phase j * χ a *
              (((((T j).filter (fun z => qModMk d z = a)).card : ℝ) -
                halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ)‖
          ≤ ∑ j ∈ Finset.range K, ‖∑ a : QMod d, phase j * χ a *
              (((((T j).filter (fun z => qModMk d z = a)).card : ℝ) -
                halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range K, ∑ a : QMod d, ‖phase j * χ a *
              (((((T j).filter (fun z => qModMk d z = a)).card : ℝ) -
                halfDens * (1 / (K : ℝ)) * ((X : ℝ) / (qnorm d : ℝ)) : ℝ) : ℂ)‖ :=
            Finset.sum_le_sum fun j _ => norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range K, ∑ _a : QMod d,
              (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul, norm_mul, hphase_norm j, one_mul, Complex.norm_real,
              Real.norm_eq_abs]
            have h1 : ‖χ a‖ ≤ 1 := norm_qChar_le_one hd χ a
            obtain ⟨r, rfl⟩ := qModMk_surjective d a
            have hfilt : (T j).filter (fun z => qModMk d z = qModMk d r) =
                (Sec (X : ℝ) ((j : ℝ) / (K : ℝ)) (((j + 1 : ℕ) : ℝ) / (K : ℝ))).filter
                  (fun z => d ∣ z - r) := by
              rw [hT_eq j hj]; ext z; simp [qModMk_eq_iff]
            rw [hfilt]
            have hjK : j < K := Finset.mem_range.mp hj
            have hsec := hS.count X hd r
              (α := (j : ℝ) / (K : ℝ)) (β := ((j + 1 : ℕ) : ℝ) / (K : ℝ))
              (div_nonneg (Nat.cast_nonneg j) hKposR.le)
              (div_le_div_of_nonneg_right (by push_cast; linarith) hKposR.le)
              ((div_le_one hKposR).mpr (by exact_mod_cast (show j + 1 ≤ K by omega)))
            have hsub : ((j + 1 : ℕ) : ℝ) / (K : ℝ) - (j : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
              push_cast; ring
            rw [hsub] at hsec
            exact (mul_le_mul h1 hsec (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
            simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, card_qMod hd,
              nsmul_eq_mul]
            ring
    -- Combine the two errors
    have hcomb : ‖∑ z ∈ S X, psiF χ m z‖ ≤
        400 * M * (X : ℝ) / (K : ℝ) +
        (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) := by
      rw [hpart_ball]
      have htri := norm_add_le
        ((∑ j ∈ Finset.range K, ∑ z ∈ T j, psiF χ m z) -
          ∑ j ∈ Finset.range K, phase j * ∑ z ∈ T j, qCharEval χ z)
        (∑ j ∈ Finset.range K, phase j * ∑ z ∈ T j, qCharEval χ z)
      rw [sub_add_cancel] at htri
      linarith
    -- Express both terms through Q^{1/4} * X^{3/4}
    have hterm1 : M * (X : ℝ) / (K : ℝ) ≤ Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have hle : M * (X : ℝ) / (K : ℝ) ≤ M * (X : ℝ) / K0 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hK_ge
      refine hle.trans_eq ?_
      dsimp [K0, Q]
      rw [Real.div_rpow (by positivity) hqn_pos.le, Real.mul_rpow (by positivity) hXpos.le,
        Real.mul_rpow hqn_pos.le (by positivity)]
      have hM_eq : M / (M ^ 2) ^ (1 / 4 : ℝ) = (M ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hMpos.le]
        have hpos : (0 : ℝ) < M ^ (((2 : ℕ) : ℝ) * (1 / 4 : ℝ)) := Real.rpow_pos_of_pos hMpos _
        rw [div_eq_iff hpos.ne', ← Real.rpow_add hMpos]
        norm_num
      have hX_eq : (X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
        have hpos : (0 : ℝ) < (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hXpos _
        rw [div_eq_iff hpos.ne', ← Real.rpow_add hXpos]; norm_num
      have hqn_r : (qnorm d : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqn_pos _).ne'
      have hM_r : (M ^ 2) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (pow_pos hMpos 2) _).ne'
      have hX_r : (X : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
      calc M * (X : ℝ) /
            ((M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) / (qnorm d : ℝ) ^ (1 / 4 : ℝ))
          = (M / (M ^ 2) ^ (1 / 4 : ℝ)) * ((X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) *
              (qnorm d : ℝ) ^ (1 / 4 : ℝ) := by
            field_simp [hqn_r, hM_r, hX_r]
        _ = (M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) * (qnorm d : ℝ) ^ (1 / 4 : ℝ) := by
            rw [hM_eq, hX_eq]
        _ = (qnorm d : ℝ) ^ (1 / 4 : ℝ) * (M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
            ring
    have hterm2 : K0 * (qnorm d : ℝ) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) =
        Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp [K0, Q]
      rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hqn_pos.le,
        Real.div_rpow hXpos.le hqn_pos.le, Real.mul_rpow (by positivity) hXpos.le,
        Real.mul_rpow hqn_pos.le (by positivity)]
      have hqn_eq : (qnorm d : ℝ) / ((qnorm d : ℝ) ^ (1 / 4 : ℝ) * (qnorm d : ℝ) ^ (1 / 2 : ℝ)) =
          (qnorm d : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hqn_pos]
        have hpos : (0 : ℝ) < (qnorm d : ℝ) ^ (1 / 4 + 1 / 2 : ℝ) :=
          Real.rpow_pos_of_pos hqn_pos _
        rw [div_eq_iff hpos.ne', ← Real.rpow_add hqn_pos]; norm_num
      have hX_eq : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have h1 : (qnorm d : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqn_pos _).ne'
      have h2 : (qnorm d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqn_pos _).ne'
      calc (M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) / (qnorm d : ℝ) ^ (1 / 4 : ℝ) *
            (qnorm d : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / (qnorm d : ℝ) ^ (1 / 2 : ℝ))
          = ((qnorm d : ℝ) / ((qnorm d : ℝ) ^ (1 / 4 : ℝ) * (qnorm d : ℝ) ^ (1 / 2 : ℝ))) *
            (M ^ 2) ^ (1 / 4 : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp [h1, h2]
        _ = (qnorm d : ℝ) ^ (1 / 4 : ℝ) * (M ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
            rw [hqn_eq, hX_eq]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) / (qnorm d : ℝ) := by
        rw [one_le_div hqn_pos]
        have hM2 : 1 ≤ M ^ 2 := by nlinarith [hM1]
        have : (qnorm d : ℝ) ≤ Q := by dsimp [Q]; nlinarith [hqn_pos]
        linarith
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h1
    have hlat2 : (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10) ≤
        100 * Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : 40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10 ≤
          50 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) := by linarith
      calc (K : ℝ) * (qnorm d : ℝ) * (40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10)
          ≤ (2 * K0) * (qnorm d : ℝ) * (50 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ))) := by
            have hKqn : (K : ℝ) * (qnorm d : ℝ) ≤ (2 * K0) * (qnorm d : ℝ) :=
              mul_le_mul_of_nonneg_right hK_le hqn_pos.le
            exact mul_le_mul hKqn h1 (by positivity) (by positivity)
        _ = 100 * (K0 * (qnorm d : ℝ) * Real.sqrt ((X : ℝ) / (qnorm d : ℝ))) := by ring
        _ = 100 * Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by rw [hterm2]; ring
    have hterm1' : 400 * M * (X : ℝ) / (K : ℝ) ≤
        400 * Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have hrew : 400 * M * (X : ℝ) / (K : ℝ) = 400 * (M * (X : ℝ) / (K : ℝ)) := by ring
      rw [hrew]; linarith
    have hQX_nn : 0 ≤ Q ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
    linarith

/-! ### The two sign components together -/

private def tau (a : Bool) : ℂ := if a then -1 else 1

private lemma tau_true : tau true = -1 := rfl

private lemma tau_false : tau false = 1 := rfl

private lemma norm_tau (a : Bool) : ‖tau a‖ = 1 := by
  cases a
  · rw [tau_false, norm_one]
  · rw [tau_true, norm_neg, norm_one]

private lemma psiChar_of_mem_qRepNegBall {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ)
    {X : ℕ} {z : ZS3} (hz : z ∈ qRepNegBall X) : psiChar χ a m z = tau a * psiF χ m z := by
  obtain ⟨hrep, hneg, _⟩ := mem_qRepNegBall.mp hz
  rw [psiChar_of_emb1_pos χ a m hrep.emb1_pos]
  have hs : sgnPow a z = tau a := by
    cases a
    · rw [sgnPow_false, tau_false]
    · rw [sgnPow_true, tau_true, (sgnN_eq_neg_one_iff z).mpr hneg]; simp
  rw [hs]; unfold psiF; ring

private lemma sum_qRepBall_psi_split {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) (X : ℕ) :
    ∑ z ∈ qRepBall X, psiChar χ a m z =
      ∑ z ∈ qPrimaryBall X, psiF χ m z + tau a * ∑ z ∈ qRepNegBall X, psiF χ m z := by
  rw [sum_qRepBall_split, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun z hz =>
      psiChar_of_isTP χ a m (mem_qPrimaryBall.mp hz).1.isTP
  · exact Finset.sum_congr rfl fun z hz => psiChar_of_mem_qRepNegBall χ a m hz

private lemma sum_qCharEval_one {d : ZS3} (F : Finset ZS3) :
    ∑ z ∈ F, qCharEval (1 : QChar d) z = ((F.filter (fun z => IsCoprime z d)).card : ℂ) := by
  have h1 : ∑ z ∈ F, qCharEval (1 : QChar d) z =
      ∑ z ∈ F, if IsCoprime z d then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun z _ => qCharEval_one_apply z
  rw [h1, Finset.sum_boole]

private lemma qCharEval_one_eta {d : ZS3} : qCharEval (1 : QChar d) eta = 1 := by
  rw [qCharEval_one_apply, if_pos (isCoprime_eta d)]

/-- Sharp form (constant `240`) of `norm_sum_qRepBall_psi_zero_le`. -/
theorem norm_sum_qRepBall_psi_zero_le_sharp {d : ZS3} (hd : d ≠ 0) {χ : QChar d} {a : Bool}
    (hne : χ ≠ 1 ∨ a = true) (heps : qCharEval χ eta = 1) (X : ℕ) :
    ‖∑ z ∈ qRepBall X, psiChar χ a 0 z‖ ≤ 240 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
  have e1 : ∑ z ∈ qPrimaryBall X, psiF χ 0 z = ∑ z ∈ qPrimaryBall X, qCharEval χ z :=
    Finset.sum_congr rfl fun z _ => psiF_zero_of_eta_one hd heps z
  have e2 : ∑ z ∈ qRepNegBall X, psiF χ 0 z = ∑ z ∈ qRepNegBall X, qCharEval χ z :=
    Finset.sum_congr rfl fun z _ => psiF_zero_of_eta_one hd heps z
  rw [sum_qRepBall_psi_split, e1, e2]
  have hsq := Real.sqrt_nonneg ((qnorm d : ℝ) * (X : ℝ))
  by_cases hχ : χ = 1
  · have ha : a = true := by
      rcases hne with h | h
      · exact absurd hχ h
      · exact h
    rw [hχ, ha, sum_qCharEval_one, sum_qCharEval_one, tau_true]
    have h1 := comp_one_approx primaryComp hd X
    have h2 := comp_one_approx negComp hd X
    have hc : (((qPrimaryBall X).filter (fun z => IsCoprime z d)).card : ℂ) +
        -1 * (((qRepNegBall X).filter (fun z => IsCoprime z d)).card : ℂ) =
        (((((qPrimaryBall X).filter (fun z => IsCoprime z d)).card : ℝ) -
          (((qRepNegBall X).filter (fun z => IsCoprime z d)).card : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · have h1 := comp_zero_le primaryComp hd hχ X
    have h2 := comp_zero_le negComp hd hχ X
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_tau, one_mul]
    linarith

/-- Sharp form (constant `240`) of `sum_qRepBall_one_approx`. -/
theorem sum_qRepBall_one_approx_sharp {d : ZS3} (hd : d ≠ 0) (X : ℕ) :
    ‖(∑ z ∈ qRepBall X, psiChar (1 : QChar d) false 0 z) -
      (((Real.log etaR / Real.sqrt 3) * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ)‖ ≤
    240 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
  have heps : qCharEval (1 : QChar d) eta = 1 := qCharEval_one_eta
  have e1 : ∑ z ∈ qPrimaryBall X, psiF (1 : QChar d) 0 z =
      ∑ z ∈ qPrimaryBall X, qCharEval (1 : QChar d) z :=
    Finset.sum_congr rfl fun z _ => psiF_zero_of_eta_one hd heps z
  have e2 : ∑ z ∈ qRepNegBall X, psiF (1 : QChar d) 0 z =
      ∑ z ∈ qRepNegBall X, qCharEval (1 : QChar d) z :=
    Finset.sum_congr rfl fun z _ => psiF_zero_of_eta_one hd heps z
  rw [sum_qRepBall_psi_split, e1, e2, sum_qCharEval_one, sum_qCharEval_one, tau_false, one_mul]
  have h1 := comp_one_approx primaryComp hd X
  have h2 := comp_one_approx negComp hd X
  unfold halfDens at h1 h2
  have hm : Real.log etaR / Real.sqrt 3 = 2 * (Real.log etaR / (2 * Real.sqrt 3)) := by ring
  have hc : (((qPrimaryBall X).filter (fun z => IsCoprime z d)).card : ℂ) +
      (((qRepNegBall X).filter (fun z => IsCoprime z d)).card : ℂ) -
      (((Real.log etaR / Real.sqrt 3) * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ) =
      (((((qPrimaryBall X).filter (fun z => IsCoprime z d)).card : ℝ) +
        (((qRepNegBall X).filter (fun z => IsCoprime z d)).card : ℝ) -
        (Real.log etaR / Real.sqrt 3) * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, hm]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- Sharp form (constant `2000`) of `norm_sum_qRepBall_psi_le`. -/
theorem norm_sum_qRepBall_psi_le_sharp {d : ZS3} (hd : d ≠ 0) {χ : QChar d} {a : Bool} {m : ℤ}
    (hne : χ ≠ 1 ∨ a = true ∨ m ≠ 0) (X : ℕ) :
    ‖∑ z ∈ qRepBall X, psiChar χ a m z‖ ≤
      2000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
  have hqn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  by_cases h : χ ≠ 1 ∨ m ≠ 0
  · rw [sum_qRepBall_psi_split]
    have h1 := comp_gen_le primaryComp hd h X
    have h2 := comp_gen_le negComp hd h X
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_tau, one_mul]
    linarith
  · have hχ : χ = 1 := by
      by_contra hc; exact h (Or.inl hc)
    have hm : m = 0 := by
      by_contra hc; exact h (Or.inr hc)
    have ha : a = true := by
      rcases hne with h' | h' | h'
      · exact absurd hχ h'
      · exact h'
      · exact absurd hm h'
    have hzero := norm_sum_qRepBall_psi_zero_le_sharp hd (χ := (1 : QChar d)) (a := a)
      (Or.inr ha) qCharEval_one_eta X
    rw [hχ, hm]
    have hQ : (qnorm d : ℝ) * ((|((0 : ℤ) : ℝ)| : ℝ) + 1) ^ 2 = (qnorm d : ℝ) := by simp
    rw [hQ]
    by_cases hX0 : X = 0
    · subst hX0
      rw [qRepBall_zero, Finset.sum_empty, norm_zero]
      positivity
    have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have hnn : 0 ≤ (qnorm d : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
    by_cases hNX : (qnorm d : ℝ) ≤ (X : ℝ)
    · have hle := sqrt_mul_le_rpow hqn_pos hNX
      linarith
    · push Not at hNX
      have htriv : ‖∑ z ∈ qRepBall X, psiChar (1 : QChar d) a 0 z‖ ≤ 240 * (X : ℝ) := by
        calc ‖∑ z ∈ qRepBall X, psiChar (1 : QChar d) a 0 z‖
            ≤ ∑ z ∈ qRepBall X, ‖psiChar (1 : QChar d) a 0 z‖ := norm_sum_le _ _
          _ ≤ ∑ _z ∈ qRepBall X, (1 : ℝ) :=
              Finset.sum_le_sum fun z _ => norm_psiChar_le_one hd 1 a 0 z
          _ = ((qRepBall X).card : ℝ) := by simp
          _ ≤ 240 * (X : ℝ) := card_qRepBall_le_linear hX1
      have hle := self_le_rpow_mul hXpos hNX.le
      linarith

/-- Sharp `O(√(N(d) X))` character sum bound for the nontrivial characters of zero frequency:
`χ ≠ 1` or `a = true`, with `χ(eta) = 1` and `m = 0`. -/
theorem norm_sum_qRepBall_psi_zero_le {d : ZS3} (hd : d ≠ 0) {χ : QChar d} {a : Bool}
    (hne : χ ≠ 1 ∨ a = true) (heps : qCharEval χ eta = 1) (X : ℕ) :
    ‖∑ z ∈ qRepBall X, psiChar χ a 0 z‖ ≤ 480 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
  have h := norm_sum_qRepBall_psi_zero_le_sharp hd hne heps X
  have hsq := Real.sqrt_nonneg ((qnorm d : ℝ) * (X : ℝ))
  linarith

/-- Principal character finite sum asymptotic on `qRepBall X` (all ideals of norm `≤ X`). -/
theorem sum_qRepBall_one_approx {d : ZS3} (hd : d ≠ 0) (X : ℕ) :
    ‖(∑ z ∈ qRepBall X, psiChar (1 : QChar d) false 0 z) -
      (((Real.log etaR / Real.sqrt 3) * ((qTotient d : ℝ) / (qnorm d : ℝ)) * (X : ℝ) : ℝ) : ℂ)‖ ≤
    480 * Real.sqrt ((qnorm d : ℝ) * (X : ℝ)) := by
  have h := sum_qRepBall_one_approx_sharp hd X
  have hsq := Real.sqrt_nonneg ((qnorm d : ℝ) * (X : ℝ))
  linarith

/-- General `O((N(d) (|m|+1)^2)^{1/4} X^{3/4})` Hecke character sum bound for ALL
`(χ, a, m) ≠ (1, false, 0)`. -/
theorem norm_sum_qRepBall_psi_le {d : ZS3} (hd : d ≠ 0) {χ : QChar d} {a : Bool} {m : ℤ}
    (hne : χ ≠ 1 ∨ a = true ∨ m ≠ 0) (X : ℕ) :
    ‖∑ z ∈ qRepBall X, psiChar χ a m z‖ ≤
      4000 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
  have h := norm_sum_qRepBall_psi_le_sharp hd hne X
  have hqn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  have hnn : 0 ≤ ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
    positivity
  linarith

end

end ZS3Mitsui
