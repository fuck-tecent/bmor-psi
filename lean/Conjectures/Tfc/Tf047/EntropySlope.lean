import Conjectures.Tfc.Tf047.Data
import Conjectures.Tfc.Tf047.EntropyScalar

open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology
noncomputable section
namespace TF47

private theorem tangent {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 < x) (hy : 0 < y) :
    x^r - y^r ≤ r*x^(r-1)*(x-y) := by
  have hr' : 0 < r := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ (r-1)/r by exact div_nonneg (by linarith) hr'.le)
    (show 0 ≤ 1/r by positivity)
    (show 0 ≤ x^r by positivity) (show 0 ≤ y^r by positivity) (by field_simp; ring)
  rw [←Real.rpow_mul hx.le,←Real.rpow_mul hy.le,mul_div_cancel₀ _ hr'.ne',
    mul_div_cancel₀ _ hr'.ne',Real.rpow_one] at h
  have h' := mul_le_mul_of_nonneg_left h hr'.le
  rw [mul_add,←mul_assoc r ((r-1)/r),←mul_assoc r (1/r),mul_div_cancel₀ _ hr'.ne',
    mul_div_cancel₀ _ hr'.ne',one_mul] at h'
  have hx' : x^(r-1)*x=x^r := by rw [← Real.rpow_add_one hx.ne',sub_add_cancel]
  rw [mul_sub,mul_assoc r _ x,hx']
  linarith

def ent (m n A B x : ℝ) := A/2*x^m+B/2*x^n

theorem ent_le {m n A B x y z : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hy : 0 < y) (hyx : y ≤ x) (hxz : x ≤ z)
    (h : m*A/2*z^(m-1)+n*B/2*z^(n-1) ≤ 2) :
    0 ≤ ent m n A B x-ent m n A B y ∧ ent m n A B x-ent m n A B y ≤ 2*(x-y) := by
  have hx := hy.trans_le hyx
  have hm' : 0 ≤ m := by linarith
  have hn' : 0 ≤ n := by linarith
  have hmz := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le hxz (show 0 ≤ m-1 by linarith)) (show 0 ≤ m*A/2 by positivity)
  have hnz := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le hxz (show 0 ≤ n-1 by linarith)) (show 0 ≤ n*B/2 by positivity)
  unfold ent
  constructor
  · apply sub_nonneg.mpr
    gcongr
  · have h' := mul_le_mul_of_nonneg_right ((add_le_add hmz hnz).trans h) (sub_nonneg.mpr hyx)
    linarith only [h',mul_le_mul_of_nonneg_left (tangent hm hx hy) ha,
      mul_le_mul_of_nonneg_left (tangent hn hx hy) hb]

variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

def Family.entropy (s : Family N p q₀) (i : ℕ) :=
  ent (2/p) (s.n i) (massExponent (s.par i)) (localExponent (s.par i))

theorem ent_gap (a b : State s C) (i : ℕ)
    (ha : g (2/p) (s.n i) (s.θ i) (a.ρ i 0) ≤ 2)
    (hb : g (2/p) (s.n i) (s.θ i) (b.ρ i 0) ≤ 2) (x : Space N) :
    let F := s.entropy i
    let u := a.ρ i x
    let v := b.ρ i x
    0 ≤ F (max u v)-F (min u v) ∧ F (max u v)-F (min u v) ≤ 2*|u-v| := by
  have hp := zero_lt_one.trans s.hp
  have hm : 1 ≤ 2/p := (one_le_div hp).mpr s.hp'.le
  have hn : 1 ≤ s.n i := (one_le_div hp).mpr (by linarith [s.hq,s.hq' i])
  have adm : (s.par i).IsAdmissible := s.adm i
  have he := exponents_amplitude adm
  change 2 * massExponent (s.par i) + s.q i * localExponent (s.par i) = 2*p at he
  have eq (z : ℝ) : 2/p*massExponent (s.par i)/2*z^(2/p-1)+
      s.n i*localExponent (s.par i)/2*z^(s.n i-1) = g (2/p) (s.n i) (s.θ i) z := by
    unfold g Family.θ Family.n
    congr 2 <;> field_simp; linarith
  dsimp only
  rcases le_total (a.ρ i x) (b.ρ i x) with hc|hc
  · rw [max_eq_right hc,min_eq_left hc,abs_of_nonpos (sub_nonpos.mpr hc),neg_sub]
    exact ent_le hm hn (massExponent_pos adm).le (localExponent_pos adm).le (a.pos i x) hc (b.anti i 0 x (by simp)) ((eq _).trans_le hb)
  · rw [max_eq_left hc,min_eq_right hc,abs_of_nonneg (sub_nonneg.mpr hc)]
    exact ent_le hm hn (massExponent_pos adm).le (localExponent_pos adm).le (b.pos i x) hc (a.anti i 0 x (by simp)) ((eq _).trans_le ha)

end TF47
