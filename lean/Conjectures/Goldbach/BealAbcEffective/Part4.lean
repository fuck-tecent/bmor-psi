import Conjectures.Goldbach.BealAbcEffective.Safe
import Conjectures.Goldbach.BealAbcEffective.Arith1
import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Goldbach.BealAbcEffective.Part3

open BealLinear OAI.NumberTheory.Transcendence.Arith.Scl

-- Adapted for version 4.36 from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Apache License 2.0. Modules combined and local abbreviations expanded.

-- OAI.NumberTheory.ABC.Effective.Assembly
section


noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Assembly

open ABC Decoder Transport ABC.Assembly
open Real (exp log exp_le_exp exp_pos)

set_option maxRecDepth 3200 in
set_option maxHeartbeats 350000 in
private theorem fits (p : Params) : Fits p.σ p.T p.q := by
  have ht : p.σ.gamma * p.σ.n * p.q = (p.T : ℝ) := by
    simp only [Params.σ, Scale.gamma, Nat.cast_pow]
    exact p.T_eq.symm
  refine ⟨by exact (Classical.byContradiction (fun aHx0 => (by let zz6 := (↑p.k : ℝ); let zz7 := (@Rules.L false zz6); let zz8 := (Real.exp (spow p.s 300) : ℝ); let zz9 := (@Rules.L false zz8); let zz57 := (spow p.k 10000 : ℝ); let zz58 := (@Rules.L false zz57); let zz145 := (Real.exp (spow p.k 10000) : ℝ); let zz146 := (@Rules.L false zz145); let zz178 := (p.X : ℝ); let zz179 := (@Rules.L false zz178); let zz204 := (spow p.X 1000 : ℝ); let zz205 := (@Rules.L false zz204); let zz246 := (p.H : ℝ); let zz247 := (@Rules.L false zz246); let zz283 := (p.H ^ 3 : ℝ); let zz284 := (@Rules.L false zz283); let zz352 := (↑p.q : ℝ); let zz353 := (boundsSafe p); let zz354 := (zz353.2); let zz355 := (zz354.2); let zz356 := (zz355.2); let zz405 := (arithmetic9 zz352 (2 : ℝ) (@RealTerm.eqLe (2 : ℝ) (2 * (1 : ℝ)) (@Rules.Scale.linear (2 : ℝ) (1 : ℝ) false 2 0 (@Rules.Scale.nat 2))) ((@Asym.natNLe (2 : ℕ) (p.q : ℕ) aHx0).2)); let zz419 := (@Rules.npowLit false zz246 (3 : ℕ) rfl); let zz422 := (1000 : ℕ); let zz427 := (zz356.1); let zz434 := (arithmetic8 zz284 zz283 (@chainWW zz283 zz352 (1 : ℝ) ((zz356.2).1) zz405) ((((@Rules.log_rules false zz283).2).1) ((zz419.1) (@chainWW (0 : ℝ) zz204 zz246 ((@seven zz178 zz422 (@Rules.powEven 500)).1) (@RealTerm.eqGe zz246 zz204 zz427))))); let zz446 := (arithmetic7 zz247 zz284 zz434 (((zz419.2).2).1)); let zz454 := (arithmetic6 zz205 zz247 zz446 (@Rules.compareEq false zz246 zz204 zz427)); let zz467 := (arithmetic5 zz179 zz205 zz454 ((((@slit false zz178 zz422 rfl).2).2).1)); let zz472 := (@Rules.exp_false zz57); let zz478 := (arithmetic4 zz146 zz179 zz467 (@liftLe false zz145 zz178 (zz355.1) (zz472.1))); let zz486 := (arithmetic3 zz57 zz146 zz478 (zz472.2)); let zz498 := (10000 : ℕ); let zz507 := (arithmetic2 zz58 zz57 zz486 ((((@Rules.log_rules false zz57).2).1) ((@seven zz6 zz498 (@Rules.powEven 5000)).1))); let zz520 := (arithmetic1 zz7 zz58 zz507 ((((@slit false zz6 zz498 rfl).2).2).1)); let zz526 := (spow p.s 300 : ℝ); let zz531 := (@Rules.L false zz526); let zz574 := (↑p.s : ℝ); let zz575 := (@Rules.L false zz574); let zz621 := (10 ^ 10 : ℝ); let zz622 := (@Rules.L false zz621); let zz655 := (@Rules.Scale.K false 10000000000 1); let zz676 := (@Rules.Scale.K false 2 1); let zz678 := (@Rules.Scale.K false 9765625 1); let zz738 := (@Rules.L false (2 : ℝ)); let zz771 := ((@Rules.log_two_false).1); let zz779 := (arithmetic15 zz676 zz738 zz771 (@Rules.Scale.K2 false)); let zz793 := (@Rules.Scale.K false 5 1); let zz884 := (arithmetic17 zz793 zz738 zz771 ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1)); let zz895 := (arithmetic16 zz678 zz793 zz884 (@Rules.Scale.Kpower false 9765625 10 5 rfl)); let zz910 := (arithmetic14 zz655 zz676 zz678 zz779 zz895 (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl)); let zz917 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz922 := (arithmetic13 zz622 zz655 zz910 (@Rules.Scale.liftUnit false zz621 false 10000000000 1 zz917)); let zz951 := (@Rules.one_rule); let zz961 := (arithmetic18 zz621 zz951 (@Rules.Scale.linear zz621 (1 : ℝ) false 10000000000 0 zz917)); let zz966 := (arithmetic12 zz575 zz622 zz922 (@liftLe false zz621 zz574 (zz353.1) zz961)); let zz973 := (300 : ℕ); let zz981 := (arithmetic11 zz531 zz575 zz966 ((((@slit false zz574 zz973 rfl).2).2).1)); let zz1002 := (arithmetic10 zz526 zz531 zz981 ((((@Rules.log_rules false zz526).2).1) ((@seven zz574 zz973 (@Rules.powEven 150)).1))); let zz1003 := (@Rules.exp_false zz526); exact (arithmetic0 zz7 zz9 zz520 (@chainSW (449383424 * (1 : ℝ)) zz526 zz9 zz1002 (@RealTerm.eqGe zz9 zz526 (zz1003.2))) zz951 (@liftLe false zz8 zz6 (zz354.1) (zz1003.1)))))), ?_, ht.le, ?_⟩
  · exact (Nat.cast_le.mp p.T_lo).trans (Nat.le_self_pow (by decide) _)
  · rw [mul_assoc 2, mul_assoc 2, ht]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

variable {p : Params} {K : Type} [Field K] [NumberField K]
variable (e : Example p K)
variable (A : Fin p.σ.n → e.Axis → ℤ)

set_option maxRecDepth 3200 in
set_option maxHeartbeats 350000 in
private theorem signs :
    ∃ A : Fin p.σ.n → e.Axis → ℤ, (∀ j x, |A j x| = 1) ∧ Polar.Moments A := by
  refine Polar.signs p.Q p.two_le_Q ?_ _ _ e.axis_bound ?_
  · obtain ⟨l, hl⟩ := p.k_pow
    exact ⟨l * 3, by rw [Params.Q, hl, pow_mul]⟩
  · exact dvd_of_eq (pow_mul _ _ _).symm

set_option maxRecDepth 3200 in
set_option maxHeartbeats 350000 in
private def y (i : p.Label) (j : Fin p.σ.n) := ∑ x, A j x * e.z i x

set_option maxRecDepth 3200 in
set_option maxHeartbeats 350000 in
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

set_option maxRecDepth 3200 in
set_option maxHeartbeats 350000 in
private theorem network (fold : Fold.SimultaneousTransport) (sgn : ∀ j x, |A j x| = 1)
    (strong : P.Strong p.σ.a p.q) :
    Nonempty (Fold.Network p P (y e A)) := by
  have hq : (p.Q : ℝ) ≤ p.X ^ 3 := by
    rw [Params.Q, Nat.cast_pow]
    exact pow_le_pow_left₀ p.k_pos.le p.k_le_X _
  have hq' : (p.Q : ℝ) ≤ exp (p.X ^ 3) :=
    hq.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  apply fold _ _ _ strong
  · intro j
    apply (y_le e A sgn _ e.z_none j).trans
    apply le_trans (mul_le_mul_of_nonneg_right hq' (exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    have ha : p.X ^ 3 * (p.k : ℝ) ≤ p.H := by
      calc
        _ ≤ p.X ^ 3 * p.X := mul_le_mul_of_nonneg_left p.k_le_X (pow_nonneg p.X_pos.le _)
        _ = p.X ^ 4 := (pow_succ _ _).symm
        _ ≤ p.H := (pow_le_pow_right₀ p.one_le_X (show 4 ≤ 1000 by decide)).trans_eq p.H_eq.symm
    have := p.k_pos
    field_simp
    linarith
  · intro ℓ j
    apply (y_le e A sgn _ (e.z_some ℓ) j).trans
    apply le_trans (mul_le_mul_of_nonneg_right hq' (exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp, show (6:ℕ) = 5+1 from rfl, pow_succ p.X 5]
    have hx : 2 ≤ p.X := (le_trans (by norm_num) p.s_lo).trans (p.s_le_k.trans p.k_le_X)
    have h35 := pow_le_pow_right₀ p.one_le_X (show 3 ≤ 5 by decide)
    linarith [mul_le_mul_of_nonneg_left hx (pow_nonneg p.X_pos.le 5)]
  · intro ℓ j
    rw [y, y, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (e.z_congr ℓ x) _

variable {e A}
variable (net : Fold.Network p P (y e A))

open Classical in
set_option maxRecDepth 3200 in
set_option maxHeartbeats 350000 in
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

set_option maxRecDepth 3200 in
set_option maxHeartbeats 350000 in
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
  let witness : ((data net).restrict f).Residue l := {
    red
    V := (P l).V
    B := (P l).B
    aspect := packet_aspect hs (strong l)
    π := (P l).π
    Fminus := fun m => (P l).F (Box.val m)
    Fplus := fun i j m => (P l).F (Box.val m * central p.s (y e A (f i) j))
    proj_minus := fun _ => (P l).left_inv _
    proj_plus := fun _ _ _ => (P l).left_inv _
    split := split
    decode := dec (fun i => e.z (f i)) fun target => by

      obtain ⟨g, deg, jet, targetJet⟩ := cert (f target)
      exact ⟨g, deg, fun i => jet (f i), targetJet⟩ }
  exact ⟨inst, witness, sz⟩

set_option maxRecDepth 3200 in
set_option maxHeartbeats 350000 in
theorem criterion_of_transport (fold : Fold.SimultaneousTransport)
    (price : Price.Obstruction) : Criterion := by
  intro p K _ _ e
  obtain ⟨A, sgn, mom⟩ := signs e
  obtain ⟨P, strong, robust⟩ := Decoder.decoder p.s (by exact (Classical.byContradiction (fun aHx0 => (by let zz5 := (↑p.s : ℝ); let zz51 := (10 ^ 10 : ℝ); exact (arithmetic26 (2 : ℝ) zz5 (@RealTerm.eqLe (2 : ℝ) (2 * (1 : ℝ)) (@Rules.Scale.linear (2 : ℝ) (1 : ℝ) false 2 0 (@Rules.Scale.nat 2))) (@chainWW (10000000000 * (1 : ℝ)) zz51 zz5 (@RealTerm.eqGe zz51 (10000000000 * (1 : ℝ)) (@Rules.Scale.linear zz51 (1 : ℝ) false 10000000000 0 (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)))) p.s_lo) (@Rules.one_rule) ((@Asym.natNLe (2 : ℕ) (p.s : ℕ) aHx0).1)))))) p.σ.a
    p.σ.a_pos p.σ.a_le p.q (by exact (Classical.byContradiction (fun aHx0 => (by let zz53 := (↑p.q : ℝ); let zz25 := (↑(p.s ^ 3) : ℝ); let zz27 := (p.H : ℝ); let zz33 := (spow p.X 1000 : ℝ); let zz41 := (Real.exp (spow p.s 300) : ℝ); let zz38 := (spow p.s 300 : ℝ); let zz36 := (Real.exp (spow p.k 10000) : ℝ); let zz35 := (spow p.k 10000 : ℝ); let zz31 := (p.X : ℝ); let zz29 := (p.H ^ 3 : ℝ); let zz43 := (↑p.s ^ 3 : ℝ); let zz48 := (↑p.s : ℝ); let zz45 := (↑p.k : ℝ); let zz39 := (10 ^ 10 : ℝ); let zz280 := ((@Rules.npowLit false zz27 (3 : ℕ) rfl).2); let zz284 := ((@slit false zz31 (1000 : ℕ) rfl).2); let zz286 := (@Rules.exp_false zz35); let zz287 := (zz286.1); let zz288 := (boundsSafe p); let zz289 := (zz288.2); let zz290 := (zz289.2); let zz291 := (zz290.1); let zz294 := (zz290.2); let zz295 := (zz294.1); let zz298 := ((zz280.1) (@chainSW (0 : ℝ) zz33 zz27 ((zz284.1) (@chainSW (0 : ℝ) zz36 zz31 zz287 zz291)) (@RealTerm.eqGe zz27 zz33 zz295))); let zz300 := ((zz294.2).1); let zz311 := (@Rules.one_rule); let zz332 := (@Rules.exp_false zz38); let zz373 := (300 : ℕ); let zz384 := (10000 : ℕ); let zz411 := (@Rules.Scale.pow (10 : ℝ) (10 : ℕ) 10 1 (@Rules.Scale.nat 10)); let zz487 := (arithmetic18 zz39 zz311 (@Rules.Scale.linear zz39 (1 : ℝ) false 10000000000 0 zz411)); exact (arithmetic27 (@Rules.L false zz53) (@Rules.L false zz25) (@Rules.L false (2 : ℝ)) (@Rules.L false zz27) (@Rules.L false zz33) (@Rules.L false zz41) zz38 (@Rules.L false zz36) zz35 (@Rules.L false zz31) (@Rules.L false zz29) (@Rules.L false zz43) (@Rules.L false zz38) (@Rules.L false zz48) (@Rules.L false zz35) (@Rules.L false zz45) (@Rules.L false zz39) (@Rules.Scale.K false 10000000000 1) (@Rules.Scale.K false 2 1) (@Rules.Scale.K false 9765625 1) (@Rules.Scale.K false 5 1) (@liftLt false zz53 zz25 ((@Asym.natNLe (p.s ^ 3 : ℕ) (p.q : ℕ) aHx0).1) (@chainSW (0 : ℝ) zz29 zz53 zz298 zz300)) zz311 ((@Rules.log_two_false).1) (@Rules.compareEq false zz27 zz33 zz295) (zz332.2) (zz286.2) ((zz284.2).1) ((zz280.2).1) (@Rules.compareEq false zz25 zz43 (@Rules.nat_pow (p.s : ℕ) (3 : ℕ))) ((((@slit false zz48 zz373 rfl).2).2).1) ((((@slit false zz45 zz384 rfl).2).2).1) ((((@Rules.npowLit false zz48 (3 : ℕ) rfl).2).2).1) (@Rules.Scale.liftUnit false zz39 false 10000000000 1 zz411) (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 rfl rfl) (@Rules.Scale.K2 false) (@Rules.Scale.Kpower false 9765625 10 5 rfl) ((@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1) (@liftLe false zz39 zz48 (zz288.1) zz487) (@liftLe false zz41 zz45 (zz289.1) (zz332.1)) (@liftLe false zz36 zz31 zz291 zz287) ((((@Rules.log_rules false zz38).2).1) ((@seven zz48 zz373 (@Rules.powEven 150)).1)) ((((@Rules.log_rules false zz35).2).1) ((@seven zz45 zz384 (@Rules.powEven 5000)).1)) (@liftLe false zz29 zz53 zz300 zz298))))))
  obtain ⟨net⟩ := network e A fold sgn strong
  refine price p (data net) e.controlled net.size ?_ (decodable net mom strong robust)
  intro ℓ j
  change red ℓ (net.leg (some ℓ) j * net.via) = red ℓ (net.leg none j * net.via)
  rw [red_mul, red_mul, net.leg_cong]

end OAI.NumberTheory.ABC.Effective.Assembly
end
end
