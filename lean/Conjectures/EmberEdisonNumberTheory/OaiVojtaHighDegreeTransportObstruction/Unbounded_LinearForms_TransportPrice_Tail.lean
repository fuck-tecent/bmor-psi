import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHighDegreeTransportObstruction.Unbounded_LinearForms_TransportPrice_StackTensor
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part112TailResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log exp)

variable (σ : Scale)

 
private def thresh := σ.beta * σ.n / 2

 
private def labelCost := 1001 * σ.n * σ.B

 
private def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)

 
private def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))

private theorem common_rate :
    thresh σ * (-σ.lam * σ.B) = σ.n * (-(σ.S ^ 185) / 2) := by
  have hs := σ.S_pos
  rw [Scale.B_eq]; unfold thresh Scale.beta Scale.lam
  field_simp

 
private theorem rate_with_labels :
    labelCost σ + thresh σ * (-σ.kappa * σ.B) ≤ thresh σ * (-σ.lam * σ.B) := by
  have hs := σ.one_le_S
  have spos : 0 < σ.S := zero_lt_one.trans_le hs
  have left :
      labelCost σ + thresh σ * (-σ.kappa * σ.B) =
      σ.n * (1001 * σ.S ^ 200 - σ.S ^ 201 / 2) := by
    unfold labelCost thresh Scale.beta Scale.kappa; simp only [Scale.B_eq]
    field_simp
    ring
  rw [left, common_rate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mono : σ.S ^ 185 ≤ σ.S ^ 200 := pow_le_pow_right₀ hs (by norm_num)
  linarith only [mono, pow_nonneg spos.le 200,
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]

 
private theorem net_rate :
    3 - σ.S ^ 185 / 2 + (1002 * σ.S ^ 160 + σ.S ^ 180) + σ.S ^ 25 ≤ -(σ.S ^ 180) := by
  have hs := σ.one_le_S
  have mono (i j : ℕ) (h : i ≤ j) : σ.S ^ i ≤ σ.S ^ j := pow_le_pow_right₀ hs h
  linarith only [mono 0 180 (by norm_num), mono 25 180 (by norm_num),
    mono 160 180 (by norm_num), mono 181 185 (by norm_num),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]

private theorem net :
    adjust σ + σ.scene.t * vertical σ + log 2 + σ.scene.g * (σ.n * σ.S ^ 5)
    ≤ -(σ.n * σ.S ^ 180) := by
  have short_side :
      σ.scene.t * vertical σ = σ.n * (1002 * σ.S ^ 160 + σ.S ^ 180) := by
    have hs := σ.S_pos
    change (1 / σ.S ^ 40) * vertical σ = _
    unfold vertical labelCost Scale.cmask; simp only [Scale.B_eq]
    field_simp
    ring
  rw [adjust, common_rate, short_side, show σ.scene.g = σ.S ^ 20 from rfl]
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  linarith only [hn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]

 
private theorem budget (x : ℝ) {b v : ℝ} (haspect : v ≤ σ.n * σ.S ^ 5 + b) :
    adjust σ + (x + b) + σ.scene.t * vertical σ + log 2 + (b + σ.scene.g * v) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 180 := by
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  linarith only [net σ, mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]


private theorem horizontalLabelBound (σ : Scale)
    (hN : (σ.N : ℝ) ≤ exp (labelCost σ)) :
    (card (Fin σ.N) : ℝ) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
  have hcard : (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ) := by
    simpa only [Fintype.card_fin] using hN
  calc
    _ ≤ exp (labelCost σ) * exp (thresh σ * (-σ.kappa * σ.B)) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = exp (labelCost σ + thresh σ * (-σ.kappa * σ.B)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (rate_with_labels σ)

private theorem horizontalCardinality {D B : Type} [Fintype D] [Fintype B]
    [Nonempty D] [Nonempty B] (n : ℕ) (a : ℝ) :
    exp (a + (log (card (Fin n → D)) + log (card (Fin n → B)))) =
      exp a * (card (D × B) : ℝ) ^ n := by
  have hD : (0 : ℝ) < card (Fin n → D) := by
    exact_mod_cast (Fintype.card_pos : 0 < card (Fin n → D))
  have hB : (0 : ℝ) < card (Fin n → B) := by
    exact_mod_cast (Fintype.card_pos : 0 < card (Fin n → B))
  rw [Real.exp_add a, Real.exp_add (log (card (Fin n → D))), Real.exp_log hD, Real.exp_log hB]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, mul_pow]

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private abbrev stack :=
  OAI.NumberTheory.ABC.Cost.tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
    r.Fminus r.Fplus

private theorem horizontal_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (OAI.NumberTheory.ABC.Cost.hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  change ((OAI.NumberTheory.ABC.Cost.hcut (stack d r)).rank : ℝ) ≤
    exp (adjust σ + (log (card (Fin σ.n → d.D)) + log (card (Fin σ.n → r.B))))
  rw [horizontalCardinality]
  exact OAI.NumberTheory.ABC.Cost.rank_hcut_tail σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
    r.Fminus r.Fplus hlam hkappa hthresh (horizontalLabelBound σ hN) r.split

private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (OAI.NumberTheory.ABC.Cost.vcut (stack d r)).rank ≤ exp (vertical σ) := by
  unfold stack
  refine le_trans (OAI.NumberTheory.ABC.Cost.rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus

theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

 
theorem tailBound
    (R : OAI.NumberTheory.ABC.Cost.UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (OAI.NumberTheory.ABC.Cost.TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n) :
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (OAI.NumberTheory.ABC.Cost.tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180) := by
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect d r))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
