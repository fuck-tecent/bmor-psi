import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Blocks
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Trace

/- The use of the four Vaughan sums follows team109, revision 7d940ecc8. -/

/- The two Type I bounds use a telescoping estimate for the sum of inverse square roots. The dyadic blocks control the last term of the Vaughan identity. -/

namespace Fkm2014

open Finset OAI.Problem337

private lemma inv_sqrt_sum (n : ℕ) :
    ∑ i ∈ Ioc 0 n, (1 : ℝ) / Real.sqrt i ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast
    have hp : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hs : 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
      rw [div_le_iff₀ hp]
      nlinarith only [sq_nonneg (Real.sqrt ((n : ℝ)+1) - Real.sqrt (n : ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)+1)]
    linarith only [hs,ih]

private lemma sqrt_quotient {i k X : ℕ} (hk : k ≤ X / i) :
    Real.sqrt k ≤ Real.sqrt (X : ℝ) * (1 / Real.sqrt i) := by
  have h : (k : ℝ) ≤ (X : ℝ) / i := (by exact_mod_cast hk : (k : ℝ) ≤ (X / i : ℕ)).trans Nat.cast_div_le
  simpa only [Real.sqrt_div (Nat.cast_nonneg X), mul_one_div] using Real.sqrt_le_sqrt h

private lemma typeI_mass {u n X : ℕ} {A : ℝ} (ha : 0 ≤ A) (h : n ≤ u*u) :
    ∑ i ∈ Ioc 0 (min n X), (7*A)*(1/Real.sqrt (i : ℝ)) ≤ 14*A*u := by
  have hmin : ((min n X : ℕ) : ℝ) ≤ (u : ℝ)^2 := by
    exact_mod_cast ((min_le_left n X).trans h : min n X ≤ u*u).trans_eq (pow_two u).symm
  have hs := (Real.sqrt_le_sqrt hmin).trans_eq (Real.sqrt_sq (Nat.cast_nonneg u))
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (inv_sqrt_sum _) (by positivity : 0 ≤ 7*A)).trans
  calc
    7*A*(2*Real.sqrt ((min n X : ℕ):ℝ)) ≤ 7*A*(2*u) := by gcongr
    _ = _ := by ring

lemma large_of_bounds (δ D : ℝ) (hδ : 0 < δ) (hD : 0 < D)
    (hpre : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ a : ℤ, a.natAbs.Coprime p →
      ∀ m T : ℕ, T ≤ p → ‖∑ n ∈ Ioc 0 T, weight p a (m*n)‖ ≤
        7 * Real.sqrt (T : ℝ) * (p : ℝ)^(1/4:ℝ))
    (hblock : BlockBound D δ) :
    ∃ D' : ℝ, 0 < D' ∧ ∀ (p X : ℕ) [Fact p.Prime],
      3 ≤ p → 1 < X → X ≤ p → (p : ℝ)^(3/4:ℝ) ≤ X →
      ∀ a : ℤ, a.natAbs.Coprime p →
      ‖Vaughan.weightedSum (Ioc 0 X) (weight p a) ArithmeticFunction.vonMangoldt‖ ≤
        D' * ((p:ℝ)^δ)^5 * scale p X := by
  obtain ⟨K,hK1,hlog⟩ := FM.log_budget hδ
  have hK : 0 < K := by linarith
  refine ⟨86*K + K^3*D, by positivity, ?_⟩
  intro p X hp hp3 hx hxp hbig a ha
  let u := FM.level p
  let z := (p : ℝ)^(1/8:ℝ)
  let y := (p : ℝ)^δ
  let A := Real.sqrt X * (p : ℝ)^(1/4:ℝ)
  let t := scale p X
  let w := weight p a
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hX1 : 1 ≤ (X : ℝ) := by exact_mod_cast hx.le
  have ht0 : 0 ≤ t := scale_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg X)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (by simpa using Real.sqrt_le_sqrt hX1) (Real.one_le_rpow hp1 (by norm_num))
  have hy : 1 ≤ y := Real.one_le_rpow hp1 hδ.le
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hy5 : y ≤ y^5 := by simpa only [pow_one] using pow_le_pow_right₀ hy (by decide : 1≤5)
  obtain ⟨hu2,hup,hu,hul⟩ := FM.level_bounds hp3
  have hAu : A*u ≤ 2*t := by
    have hs := typeI_scale (p := (p:ℝ)) (X := (X:ℝ)) (by positivity) (by positivity) hbig
    calc
      _ ≤ A*(2*z) := mul_le_mul_of_nonneg_left hu hA0
      _ = 2*(z*A) := by ring
      _ ≤ 2*t := mul_le_mul_of_nonneg_left hs (by norm_num)
  have huT : (u : ℝ) ≤ 2*t := (le_mul_of_one_le_left (Nat.cast_nonneg u) hA).trans hAu
  have hxlog := hlog p X (by omega) hxp
  have hulog := (hlog p u (by omega) hup).1
  let B := fun i : ℕ => (7*A)*(1/Real.sqrt (i : ℝ))
  have inner (i k : ℕ) (hk : k ≤ X / i) : ‖∑ n ∈ Ioc 0 k, w (i*n)‖ ≤ B i := by
    have hb := hpre p hp3 a ha i k ((hk.trans (Nat.div_le_self ..)).trans hxp)
    refine hb.trans ?_
    calc
      _ ≤ 7*(Real.sqrt X * (1/Real.sqrt i))*(p : ℝ)^(1/4:ℝ) := by gcongr; exact sqrt_quotient hk
      _ = B i := by dsimp [A,B]; ring
  have mass (n : ℕ) (hn : n ≤ u*u) : (∑ i ∈ Ioc 0 (min n X), B i) ≤ 28*t := by
    apply (typeI_mass hA0 hn).trans
    nlinarith only [hAu]
  have s₀ := Vaughan.norm_short_vonMangoldt_sum_le X u w (fun n _ => norm_weight (p := p) a n)
  have s₁ := Vaughan.first_typeI_bound w X u B (fun i _ k hk => inner i k hk)
  have s₂ := Vaughan.second_typeI_bound w X u u B (fun i _ => inner i _ le_rfl)
  let L := (3+2*Real.log (X+1:ℕ))*(D*y*Real.log X)*(y*t)
  have hL : 0 ≤ L := by
    have hh := Real.log_natCast_nonneg (X+1)
    dsimp only [L]; positivity
  have s₃ := Vaughan.norm_typeII_le_dyadic_log_budget X u u w L hL
    (fun j _ => hblock p X u hp3 hx hxp hu2 hul a ha j)
  have h₀ : (u : ℝ)*Real.log u ≤ (2*t)*(K*y) := by gcongr
  have h₁ : 2*Real.log X*(∑ i ∈ Ioc 0 (min u X), B i) ≤ 2*(K*y)*(28*t) := by
    gcongr
    · exact hxlog.1
    · exact mass u (Nat.le_mul_self u)
  have h₂ : Real.log X*(∑ i ∈ Ioc 0 (min (u*u) X), B i) ≤ (K*y)*(28*t) := by
    gcongr
    · exact hxlog.1
    · exact mass (u*u) le_rfl
  have h₃ : (1+Real.log X/Real.log 2)*L ≤ (K*y)*((K*y)*(D*y*(K*y))*(y*t)) := by
    dsimp only [L]
    gcongr
    · exact hxlog.2.1
    · exact hxlog.2.2
    · exact hxlog.1
  have sum_bound (a b c d : ℂ) : ‖a+b-c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := by
    linarith only [norm_add_le (a+b-c) d,norm_sub_le (a+b) c,norm_add_le a b]
  rw [Vaughan.weighted_identity _ _ u u]
  apply (sum_bound ..).trans
  apply (add_le_add (add_le_add (add_le_add (s₀.trans h₀) (s₁.trans h₁)) (s₂.trans h₂)) (s₃.trans h₃)).trans
  calc
    _ = 86*K*y*t + K^3*D*y^5*t := by ring
    _ ≤ 86*K*y^5*t + K^3*D*y^5*t := by gcongr
    _ = _ := by ring

end Fkm2014
