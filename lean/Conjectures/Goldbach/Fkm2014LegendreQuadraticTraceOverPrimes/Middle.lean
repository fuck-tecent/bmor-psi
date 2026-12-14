import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Balanced
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Energy
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Exponents
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Moment
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Trace

/- Combine reciprocal additive energy with the sixth moment, then use the relative sizes of the rectangle and the modulus to take the twelfth root. -/

namespace Fkm2014
open Finset

private lemma middle_scalar {p M N δ C K E S : ℝ} (hp : 1 ≤ p)
    (hm : 0 < M) (hn : 0 < N) (hδ : 0 ≤ δ) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (he : 0 ≤ E) (hsort : N ≤ M) (hcap : M*N ≤ p)
    (hy : p^(3/4:ℝ) ≤ M*N) (hlo : p^(1/4:ℝ) ≤ N)
    (hE : E ≤ K*p^δ*(N^(7/2:ℝ)*p^(-(1/2:ℝ)) + N^2))
    (hS : S^12 ≤ 32*C*M^5*N^8*E*(p^2*M^3+p*M^6)) :
    S ≤ max 1 (128*C*K)*p^δ*scale p (M*N) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hn2 : N ≤ p^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    calc N^2 = N*N := pow_two _
         _ ≤ M*N := mul_le_mul_of_nonneg_right hsort hn.le
         _ ≤ p := hcap
  have hm2 : p^(2/3:ℝ) ≤ M^2 := by
    calc _ ≤ p^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
         _ ≤ M*N := hy
         _ ≤ M*M := mul_le_mul_of_nonneg_left hsort hm.le
         _ = _ := (pow_two _).symm
  have hm3 : p ≤ M^3 := by
    calc p = (p^(2/3:ℝ))^(3/2:ℝ) := by rw [← Real.rpow_mul hp0.le]; norm_num
         _ ≤ (M^2:ℝ)^(3/2:ℝ) :=
           Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hm2 (by norm_num)
         _ = M^3 := by rw [← Real.rpow_two M,← Real.rpow_mul hm.le]; norm_num
  have hq : p^2 * M^3 + p*M^6 ≤ 2*p*M^6 := by
    have hh := mul_le_mul_of_nonneg_left hm3 (show 0 ≤ p*M^3 by positivity)
    nlinarith only [hh]
  have heff : p*E ≤ K*p^δ*(2*p^(3/4:ℝ)*N^3) := by
    calc _ ≤ p*(K*p^δ*(N^(7/2:ℝ)*p^(-(1/2:ℝ)) + N^2)) :=
           mul_le_mul_of_nonneg_left hE hp0.le
         _ = K*p^δ*(p*(N^(7/2:ℝ)*p^(-(1/2:ℝ)) + N^2)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (energy_scale hp0 hn hlo hn2) (by positivity)
  have htotal : S^12 ≤ 128*C*K*p^δ*(scale p (M*N))^12 := by
    calc S^12 ≤ _ := hS
         _ ≤ 32*C*M^5*N^8*E*(2*p*M^6) := mul_le_mul_of_nonneg_left hq (by positivity)
         _ = (64*C*M^11*N^8)*(p*E) := by ring
         _ ≤ (64*C*M^11*N^8)*(K*p^δ*(2*p^(3/4:ℝ)*N^3)) :=
           mul_le_mul_of_nonneg_left heff (by positivity)
         _ = _ := by rw [scale_pow hp0.le (mul_nonneg hm.le hn.le)]; ring
  let V := max 1 (128*C*K)*p^δ
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le (le_max_left ..) (Real.one_le_rpow hp hδ)
  have hcoeff : 128*C*K*p^δ ≤ V^12 := by
    calc _ ≤ V := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
         _ = V^1 := (pow_one _).symm
         _ ≤ V^12 := pow_le_pow_right₀ hV (by decide)
  have hg := scale_nonneg hp0.le (mul_nonneg hm.le hn.le)
  apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) (mul_nonneg (zero_le_one.trans hV) hg)
  change S^12 ≤ (V*scale p (M*N))^12
  rw [mul_pow]
  exact htotal.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hg _))

theorem middle_rect (δ : ℝ) (hδ : 0 < δ) : ∃ D : ℝ, 0 < D ∧
    ∀ (p A B M N : ℕ) [Fact p.Prime], 3 ≤ p → 0 < M → 0 < N →
      A+M < p → B+N < p → N ≤ M → M*N ≤ p →
      (p:ℝ)^(3/4:ℝ) ≤ (M:ℝ)*N → (p:ℝ)^(1/4:ℝ) ≤ N →
      ∀ a : ℤ, a.natAbs.Coprime p → ∀ α β : ℕ → ℂ,
      (∀ i, ‖α i‖ ≤ 1) → (∀ j, ‖β j‖ ≤ 1) →
      ‖∑ i ∈ Ioc A (A+M), ∑ j ∈ Ioc B (B+N), α i*β j*weight p a (i*j)‖ ≤
        D*(p:ℝ)^δ*scale p ((M:ℝ)*N) := by
  classical
  obtain ⟨K,hK,hE⟩ := FM.energy_bound δ hδ
  obtain ⟨C,hC,hMom⟩ := qrPairSixth
  refine ⟨max 1 (128*C*K),one_pos.trans_le (le_max_left ..),?_⟩
  intro p A B M N hp h3 hM hN hAM hBN hsort hcap hy hlo a ha α β hα hβ
  let T := Ioc B (B+N)
  let b (n : ℕ) := (a:ZMod p)*(n:ZMod p)⁻¹
  let f (i : ℕ) := α i*(qr p (i:ZMod p):ℂ)
  let E := ∑ d : ZMod p, diffMass T b d^2
  have hf (i : ℕ) (_hi : i ∈ Ioc A (A+M)) : ‖f i‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_qr_le _)).trans (hα i)
  have heq : (∑ i ∈ Ioc A (A+M), ∑ j ∈ T, α i*β j*weight p a (i*j)) =
      ∑ i ∈ Ioc A (A+M), ∑ j ∈ T, f i*β j*(qr p ((i:ZMod p)+b j):ℂ) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have h := mem_Ioc.mp hj
    have hj0 : 0 < j := by omega
    have hjp : j < p := h.2.trans_lt hBN
    rw [weight_mul a i j (nat_ne_zero hj0 hjp)]
    dsimp only [f,b]
    push_cast
    ring
  have hcard : T.card=N := by simp [T,Nat.card_Ioc]
  have horig := hE p B N h3 hN (by omega) T (Subset.refl _)
    (a:ZMod p) (isUnit_iff_ne_zero.mpr (shift_nonzero a ha))
  have henergy : E ≤ K*(p:ℝ)^δ*
      ((N:ℝ)^(7/2:ℝ)*(p:ℝ)^(-(1/2:ℝ))+(N:ℝ)^2) := horig
  have hs := balanced_interval A M T b (qr p) f β hM hAM hf (fun j _ => hβ j) C (hMom p h3)
  rw [hcard] at hs
  rw [show Ioc B (B+N)=T from rfl, heq]
  exact middle_scalar (by exact_mod_cast hp.out.one_le) (by exact_mod_cast hM) (by exact_mod_cast hN)
    hδ.le hC.le hK.le (show 0 ≤ E from sum_nonneg fun _ _ => sq_nonneg _)
    (by exact_mod_cast hsort) (by exact_mod_cast hcap) hy hlo henergy hs

end Fkm2014
