import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrick

/- BrickAuxBrickChar -/
section

/-!
The lift of the character to the product modulus and logarithm comparison
follow BB.Count in PortWangSieveSbbSameBandPairLowerPremise.HBCharacter and
JointTenth.Pairs in RoughSemiprimeJointTenth.ProductCount, using logtrusoul's
character estimates in Dyadic2kLitHighModulusGhClosure.Part007 (Apache-2.0).
The full product of side lengths is controlled before taking the square root.
-/
open Finset Filter Goldbach.Dyadic2k.HighModulus BB.Blocks
open scoped Classical
noncomputable section
namespace EXBrick.Brick

variable {k L d H r : ℕ}

private lemma segment_lift (L u v : ℕ) (χ : DirichletCharacter ℂ d) :
    (∑ p ∈ segment L u v, χ (p : ZMod d)) =
      ∑ p ∈ Dyadic2k.P3star.primeInterval u v,
        χ.changeLevel (dvd_mul_right d L) (p : ZMod (d*L)) := by
  rw [segment, Dyadic2k.P3star.primeInterval, sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> simp [hp, changeLevel_natCast_mul_level, Nat.coprime_comm (m := p)]

private lemma log_lift {v : ℕ} (hd : 0 < d) (hl : 0 < L)
    (hdH : d ≤ H) (hlH : L ≤ H) (hv : 2 ≤ v) (hvH : v ≤ H) :
    Real.log (2 * ((d*L:ℕ):ℝ) * v)^2 ≤ (4 * Real.log H)^2 := by
  rw [Nat.cast_mul]
  have hH : 2 ≤ (H:ℝ) := by exact_mod_cast hv.trans hvH
  have hm : 1 ≤ 2*(d*L:ℝ)*v := by
    have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have h₂ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
    have h₃ : 1 ≤ (v:ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le h₁ h₂)) h₃
  have hu : 2*(d*L:ℝ)*v ≤ (H:ℝ)^4 := by
    rw [show (H:ℝ)^4 = H*(H*H:ℝ)*H by ring]
    gcongr
  have hu' := Real.log_le_log (zero_lt_one.trans_le hm) hu
  rw [Real.log_pow, Nat.cast_ofNat] at hu'
  exact pow_le_pow_left₀ (Real.log_nonneg hm) hu' _

private lemma prod_bound {b : Brick r} (hb : b.Valid H) (hr : r ≤ 11)
    (hlog : 1 ≤ Real.log H) {D : ℝ} (hD : 1 ≤ D) :
    (∏ i, D * Real.log H ^ 2 * Real.sqrt (b.hi i : ℝ)) ≤
      2 * D ^ 11 * Real.sqrt H * Real.log H ^ 22 := by
  have hh : 0 ≤ Real.log H := by linarith
  have hprod : (∏ i, Real.sqrt (b.hi i : ℝ)) ≤ 2 * Real.sqrt H := by
    rw [← Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (b.hi i)), ← Nat.cast_prod]
    have hs : (val b.hi : ℝ) ≤ 2 * H := by exact_mod_cast hb.size
    refine (Real.sqrt_le_sqrt hs).trans ?_
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hD' : 1 ≤ D * Real.log H ^ 2 :=
    one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hlog)
  refine (mul_le_mul (pow_le_pow_right₀ hD' hr) hprod
    (by positivity) (by have := zero_le_one.trans hD'; positivity)).trans_eq ?_
  rw [mul_pow, ← pow_mul]
  ring

private theorem char_bound_grh (hgrh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ {L r : ℕ} {b : Brick r},
      Site k L → r ≤ 11 → b.Valid (2^k) → ∀ (d : ℕ) [NeZero d], d ≤ 2^k →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ b.points L, χ (val q : ZMod d)‖ ≤
        C * Real.sqrt ((2^k:ℕ):ℝ) * Real.log ((2^k:ℕ):ℝ)^22 := by
  obtain ⟨C,hC,htwist⟩ := Dyadic2k.P3star.grh_prime_interval_nonprincipal hgrh
  let D := 16*C + 1
  have hD : 1 ≤ D := by unfold D; linarith
  refine ⟨2 * D^11, by unfold D; positivity, ?_⟩
  filter_upwards [logs.eventually_ge_atTop 1, casting.eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.08)).eventually_ge_atTop 2)]
    with k hlog hge L r b s hr hb d _ hd χ hχ
  have hprod : (∑ q ∈ b.points L, χ (val q : ZMod d)) =
      ∏ i, ∑ p ∈ b.side L i, χ (p : ZMod d) := by
    rw [prod_univ_sum (b.side L) (fun _ n => χ (n : ZMod d))]
    simp only [points, val, Nat.cast_prod, map_prod]
  rw [hprod, norm_prod]
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (prod_bound hb hr hlog hD)
  intro i _
  have hlo : 2 ≤ b.lo i := by exact_mod_cast hge.trans (hb.ge i)
  let _ : NeZero (d*L) := ⟨(Nat.mul_pos (NeZero.pos d) s.pos).ne'⟩
  have hχ' := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right d L)).mp hχ
  rw [side, segment_lift]
  refine (htwist _ _ hχ' _ _ hlo (hb.ord i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (log_lift (NeZero.pos d) s.pos hd s.high
    (hlo.trans (hb.ord i)) (hb.le i)) (by positivity)).trans ?_
  show _ ≤ (16*C+1) * _ * _
  nlinarith only [show 0 ≤ Real.log ((2^k:ℕ):ℝ)^2 * Real.sqrt (b.hi i:ℝ) by positivity]

theorem char_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ {L r : ℕ} {b : Brick r},
      Site k L → r ≤ 11 → b.Valid (2^k) → ∀ (d : ℕ) [NeZero d], d ≤ 2^k →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ b.points L, χ (val q : ZMod d)‖ ≤
        C * Real.sqrt ((2^k:ℕ):ℝ) * Real.log ((2^k:ℕ):ℝ)^22 :=
  char_bound_grh LFunction_eq_zero_re

theorem low_character (hgrh : DirichletGRH) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ {r : ℕ}, r ≤ 11 →
      ∀ b : Brick r, b.Valid (2^k) → ∀ {d : ℕ} [NeZero d], d ≤ 2^k →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ b.points L, χ (val q : ZMod d)‖ ≤ ((2^k : ℕ):ℝ)^(0.501:ℝ) := by
  obtain ⟨C,hC,h⟩ := char_bound_grh hgrh
  filter_upwards [h, casting.eventually (abl_eventually_logPower_mul_le_rpow
    22 hC (η:=0.001) (by norm_num))] with k h₁ h₂ L s r hr b hb d _ hd χ hχ
  refine (h₁ s hr hb d hd χ hχ).trans ?_
  rw [mul_right_comm, show (0.501:ℝ) = 0.001 + 1/2 by norm_num,
    Real.rpow_add (by positivity), Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end EXBrick.Brick
end

end
