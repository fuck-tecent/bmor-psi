import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APFoldPrice

/-! Power saving for the two nonzero frequencies, uniform over all residue sets and both signs. -/

noncomputable section
open Finset WeakChenS1.Geo Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped Classical

namespace TDAP.Fold


open Filter

structure Data (x M N Q R s H l X : ℕ) (C T : ℝ) : Prop where
  box : Box x M N
  near : Near x Q
  rlo : 2 ≤ R
  rhi : (R:ℝ) ≤ N * W x ^ 10
  spos : 0 < s
  hpos : 0 < H
  hhi : (H:ℝ) ≤ W x ^ 10
  lpos : 0 < l
  xpos : 0 < X
  xhi : (X:ℝ) ≤ N * W x ^ 20
  cpos : 0 < C
  tpos : 0 < T
  match_scale : Real.sqrt T * N = Real.sqrt R * C
  level : (N:ℝ)^2 ≤ 100 * ((R*s:ℕ):ℝ)
  left : (l:ℝ)/T ≤ W x ^ 50
  gain : T * (l.gcd (R*s):ℝ) ≤ (x:ℝ) * N * W x ^ 40
  total : l*s ≤ x^100
  growth : (1+T)*l ≤ (x:ℝ)^100

variable {x M N Q R s H l X : ℕ} {C T : ℝ}

theorem Data.frequency (p : Data x M N Q R s H l X C T) (hw : 1 ≤ W x) :
    (X:ℝ)^2 / (N:ℝ)^2 ≤ W x ^ 50 := by
  have hn : (0:ℝ) < N := by exact_mod_cast p.box.hn
  rw [div_le_iff₀ (by positivity),mul_comm]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) p.xhi 2).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide)) (by positivity)

theorem Data.size (p : Data x M N Q R s H l X C T) (hw : 100 ≤ W x) :
    4 * X^2 ≤ x^100 := by
  have hn : (N:ℝ) ≤ x := by exact_mod_cast (Nat.le_mul_of_pos_left N p.box.hm).trans p.box.hi
  have h₁ : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x from (by decide : 1 ≤ 2).trans p.box.hx)
  have hb := (W_le p.box).trans hn
  have hi : (4:ℝ) ≤ x := (by norm_num : (4:ℝ) ≤ 100).trans (hw.trans hb)
  have hX : (X:ℝ) ≤ x* (x:ℝ)^20 :=
    p.xhi.trans (mul_le_mul hn (pow_le_pow_left₀ (by unfold W L; positivity) hb _) (by positivity) (by positivity))
  have he : (4:ℝ)*X^2 ≤ (x:ℝ)^100 := by
    calc
      _ ≤ (x:ℝ)*(x * (x:ℝ)^20)^2 := by gcongr
      _ = (x:ℝ)^43 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  exact_mod_cast he

set_option maxRecDepth 100000 in
theorem saving :
    ∀ᶠ x : ℕ in atTop, ∀ {M N Q R s H l X : ℕ} {C T : ℝ}, Data x M N Q R s H l X C T →
    ∀ (σ : ℤ), |σ| = 1 → ∀ (A : ZMod H → Prop) (S : Pairs) (B : ℕ × ℕ → ℝ → ℂ),
    Short S X → (∀ p ∈ S, Test (W x ^ 100) (W x ^ 50) (B p)) →
    Real.sqrt R / Q * ‖∑ p ∈ S, block R s σ A C p.1 (l*p.2) (B p)‖ ≤ 1 / W x ^ 20000 := by
  obtain ⟨C₀,_,hf⟩ := fold_bound 0.0000000001 (by norm_num)
  filter_upwards [tall_aux,tall.eventually_ge_atTop C₀, tall.eventually_gt_atTop 0] with x hx hC₀ hw₀
  obtain ⟨hw,hτ,hlog,hpow⟩ := hx
  intro M N Q R s H l X C T p σ hσ A S B hs hb
  have hw₁ : 1 ≤ W x := (by norm_num : (1:ℝ) ≤ 100).trans hw
  have hx : 2 ≤ x := p.box.hx
  have hn : 0 < N := p.box.hn
  have hr : 0 < R := zero_lt_two.trans_le p.rlo
  have hQ : 0 < Q := (p.near.bounds hx).1
  have ht := p.tpos
  have hX := p.size hw
  have hX₀ := p.xpos
  have hX' : X ≤ x^100 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) X).trans ((Nat.le_mul_of_pos_left (X^2) (by decide : 0 < 4)).trans hX)
  have hty : Real.sqrt T * Real.sqrt ((N:ℝ)^2) = Real.sqrt R * C := by
    rw [Real.sqrt_sq (Nat.cast_nonneg _),p.match_scale]
  have hl : l ≤ x^100 := (Nat.le_mul_of_pos_right _ p.spos).trans p.total
  have hq : Real.sqrt x ≤ Q * W x := by
    have hm := one_le_L (x:=x) (by omega)
    refine ((div_le_iff₀ (by positivity)).mp p.near.1).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 500 ≤ 10000)) (by positivity)
  have hi := hf p.rlo p.spos p.hpos p.lpos A p.tpos (by positivity) p.cpos hty p.level
    (pow_nonneg hw₀.le 100) (one_le_pow₀ hw₁) p.left hσ (p.frequency hw₁) hs hb hw₀.le
    (fun t hh => hτ t (hh.trans hX))
  have hu := hpow _ (by positivity) p.growth
  have hpr := price (R:=R) (T:=T) (N:=(N:ℝ)) (l:=l) (s:=s) (Λ:=W x ^ 50) (E:=W x ^ 100) hw (by positivity) (Q:=(Q:ℝ)) (by positivity) p.xpos
    hC₀ (Real.rpow_nonneg (by positivity) _) hu p.hhi (show (0:ℝ) ≤ W x^100 by positivity) le_rfl (one_le_pow₀ hw₁) (le_refl (W x^50))
      p.xhi (hτ _ hl) (hτ _ p.total) (hlog X hX₀ hX')
  have ha := first_price (x:=(x:ℝ)) (R:=(R:ℝ)) (N:=(N:ℝ)) (Q:=(Q:ℝ)) (by positivity) (by positivity) hw₁ (by positivity) (by positivity) hq p.rhi
  exact ((mul_le_mul_of_nonneg_left hi (show 0 ≤ Real.sqrt R / Q by positivity)).trans hpr).trans
    (absorb (by positivity) (by positivity) hw ha (box_pow p.box)
      p.tpos (by positivity) (by have := p.spos; positivity) p.level p.gain)

end TDAP.Fold
end
