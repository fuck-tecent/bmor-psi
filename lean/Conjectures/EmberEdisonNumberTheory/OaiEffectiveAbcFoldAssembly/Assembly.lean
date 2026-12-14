import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Criterion
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldAssembly.Fold.Network
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcPriceObstruction.Price.Obstruction
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Bounds
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part100Reduction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part077Main
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Assembly.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Assembly

open ABC Decoder Transport ABC.Assembly
open Real

 

private lemma s_le_H (p : Params) : (p.s : ℝ) ≤ p.H :=
  p.s_le_k.trans (p.k_le_X.trans p.X_le_H)

private lemma s_ge_two (p : Params) : 2 ≤ p.s := by
  exact_mod_cast ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans p.s_lo)

private lemma q_ge_cube (p : Params) : p.s ^ 3 ≤ p.q := by
  have h : (p.s : ℝ) ^ 3 ≤ p.q :=
    (pow_le_pow_left₀ p.s_pos.le (s_le_H p) 3).trans p.q_lo
  exact_mod_cast h

set_option maxRecDepth 8192 in
private theorem fits (p : Params) : Fits p.σ p.T p.q := by
  have ht : p.σ.gamma * p.σ.n * p.q = (p.T : ℝ) := by
    simp only [Params.σ, Scale.gamma, Nat.cast_pow]
    exact p.T_eq.symm
  refine ⟨?_, ?_, ht.le, ?_⟩
  · exact (s_ge_two p).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) p.s).trans (q_ge_cube p))
  · exact (Nat.cast_le.mp p.T_lo).trans (Nat.le_self_pow (by decide) _)
  · rw [mul_assoc 2, mul_assoc 2, ht]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

 

variable {p : Params} {K : Type} [Field K] [NumberField K]
variable (e : Example p K)
variable (A : Fin p.σ.n → e.Axis → ℤ)

private theorem signs :
    ∃ A : Fin p.σ.n → e.Axis → ℤ, (∀ j x, |A j x| = 1) ∧ Polar.Moments A := by
  refine Polar.signs p.Q p.two_le_Q ?_ _ _ e.axis_bound ?_
  · obtain ⟨l, hl⟩ := p.k_pow
    exact ⟨l * 3, by rw [Params.Q, hl, pow_mul]⟩
  · exact dvd_of_eq (pow_mul _ _ _).symm

 
private def y (i : p.Label) (j : Fin p.σ.n) := ∑ x, A j x * e.z i x

private theorem y_le (sgn : ∀ j x, |A j x| = 1)
    (i : p.Label) {a : ℝ} (hz : ∀ x, |(e.z i x : ℝ)| ≤ exp a) (j : Fin p.σ.n) :
    |(y e A i j : ℝ)| ≤ p.Q * exp a := by
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(A j x : ℝ) * e.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : e.Axis, exp a := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, sgn, Int.cast_one, one_mul]
      exact hz _
    _ = Fintype.card e.Axis * exp a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.axis_bound) (exp_pos _).le

variable {P : PacketSys (G p.s ℤ)}

private lemma le_exp (x : ℝ) : x ≤ exp x :=
  (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)).trans (Real.add_one_le_exp x)

private lemma Q_le_X_cube (p : Params) : (p.Q : ℝ) ≤ p.X ^ 3 := by
  simpa only [Params.Q, Nat.cast_pow] using
    pow_le_pow_left₀ p.k_pos.le p.k_le_X 3

private lemma target_size (p : Params) :
    (p.Q : ℝ) * exp (2 * p.H / p.k) ≤ exp (3 * p.H / p.k) := by
  have h : (p.k : ℝ) ^ 4 ≤ p.H :=
    ((pow_le_pow_right₀ p.one_le_k (by decide : 4 ≤ 10000)).trans p.k_pow_le).trans p.X_le_H
  have hk : (p.k : ℝ) ^ 3 ≤ p.H / p.k := by
    apply (le_div_iff₀ p.k_pos).mpr
    simpa only [pow_succ] using h
  have hQ : (p.Q : ℝ) ≤ exp (p.H / p.k) := by
    rw [Params.Q, Nat.cast_pow]
    exact hk.trans (le_exp _)
  calc
    _ ≤ exp (p.H / p.k) * exp (2 * p.H / p.k) :=
      mul_le_mul_of_nonneg_right hQ (exp_pos _).le
    _ = exp (3 * p.H / p.k) := by rw [← Real.exp_add]; congr 1; ring

private lemma replacement_size (p : Params) :
    (p.Q : ℝ) * exp (p.X ^ 5) ≤ exp (p.X ^ 6) := by
  have hX : (2 : ℝ) ≤ p.X :=
    ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans p.s_lo).trans (p.s_le_k.trans p.k_le_X)
  have hQ : (p.Q : ℝ) ≤ exp (p.X ^ 5) :=
    ((Q_le_X_cube p).trans (pow_le_pow_right₀ p.one_le_X (by decide : 3 ≤ 5))).trans
      (le_exp _)
  calc
    _ ≤ exp (p.X ^ 5) * exp (p.X ^ 5) := mul_le_mul_of_nonneg_right hQ (exp_pos _).le
    _ = exp (2 * p.X ^ 5) := by rw [← Real.exp_add, two_mul]
    _ ≤ exp (p.X ^ 6) := by
      apply Real.exp_le_exp.mpr
      rw [pow_succ' p.X 5]
      exact mul_le_mul_of_nonneg_right hX (pow_nonneg p.X_pos.le 5)

set_option maxRecDepth 8192 in
private theorem network (fold : Fold.SimultaneousTransport) (sgn : ∀ j x, |A j x| = 1)
    (strong : P.Strong p.σ.a p.q) :
    Nonempty (Fold.Network p P (y e A)) := by
  apply fold _ _ _ strong
  · intro j
    exact (y_le e A sgn _ e.z_none j).trans (target_size p)
  · intro ℓ j
    exact (y_le e A sgn _ (e.z_some ℓ) j).trans (replacement_size p)
  · intro ℓ j
    rw [y, y, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (e.z_congr ℓ x) _

 

variable {e A}
variable (net : Fold.Network p P (y e A))

set_option maxRecDepth 8192 in
open Classical in
private def data : Cost.Data K p.σ p.Label where
  toLooseProbeData := e.toLooseProbeData
  D := net.D
  Minus := Box p.s net.start
  Plus := Box p.s net.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.size_minus
  size_plus := net.size_plus
  R i j := net.leg i j * net.via
  det_ne i j := ((net.via_good i).trans (net.leg_good i j)).det_ne
  small i j row col := by
    rw [e.controlled.height]
    refine (((net.via_good i).trans (net.leg_good i j)).row.mono ?_).entry_le row col
    exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
private theorem decodable (mom : Polar.Moments A)
    (strong : P.Strong p.σ.a p.q)
    (robust : ∀ (l : ℕ) [Fact l.Prime], (P l).Robust p.σ.a p.q)
    (f : Fin p.σ.N → p.Label) :
    ((data net).restrict f).Decodable := by
  have hs : (p.s : ℝ) ≤ p.σ.S := le_rfl
  obtain ⟨b, size⟩ := packet_size strong
  have decode := masked_decode Polar.polar hs (fits p) mom P robust (Box.val (L := net.hub))
  have decomp := split_of_composition (net.via_good none) (fun i => net.leg_good (f i))
  refine ⟨b, (e.cert.and_eventually (size.and (decode.and decomp))).mono ?_⟩
  rintro l ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  letI : Fact l.Prime := inst
  let witness : ((data net).restrict f).Residue l := by
    refine @Cost.Data.Residue.mk K _ _ p.σ ((data net).restrict f) l inst
      red (P l).V (P l).B inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (packet_aspect hs (strong l)) (P l).π (fun m => (P l).F (Box.val m))
      (fun i j m => (P l).F (Box.val m * central p.s (y e A (f i) j)))
      (fun _ => (P l).left_inv _) (fun _ _ _ => (P l).left_inv _) split ?_
    refine dec (fun i => e.z (f i)) fun target => ?_
    obtain ⟨g, deg, jet, targetJet⟩ := cert (f target)
    exact ⟨g, deg, fun i => jet (f i), targetJet⟩
  exact ⟨inst, witness, sz⟩

 
set_option maxRecDepth 8192 in
theorem criterion_of_transport (fold : Fold.SimultaneousTransport)
    (price : Price.Obstruction) : Criterion := by
  intro p K _ _ e
  obtain ⟨A, sgn, mom⟩ := signs e
  obtain ⟨P, strong, robust⟩ := Decoder.decoder p.s (s_ge_two p) p.σ.a
    p.σ.a_pos p.σ.a_le p.q (q_ge_cube p)
  obtain ⟨net⟩ := network e A fold sgn strong
  refine price p (data net) e.controlled net.size ?_ (decodable net mom strong robust)
  intro ℓ j
  change red ℓ (net.leg (some ℓ) j * net.via) = red ℓ (net.leg none j * net.via)
  rw [red_mul, red_mul, net.leg_cong]

end OAI.NumberTheory.ABC.Effective.Assembly
