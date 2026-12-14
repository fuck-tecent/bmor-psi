import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.CorrelationBasic
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Laurent
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Correlation.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Fourier transform of the binary Kloosterman sum and affine correlations. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Dwork.FKM
open Dwork.Tau
variable {p : ℕ} [Fact p.Prime]

theorem corr_orthog (a b : ZMod p) :
    (∑ x : ZMod p, phase (a + x*b)) = if b = 0 then (p : ℂ) * phase a else 0 := by
  simp_rw [phase_add]
  rw [← mul_sum, phase_orthog']
  split <;> simp [mul_comm]

theorem kl_fourier {a : ZMod p} (ha : a ≠ 0) :
    (∑ x : ZMod p, kl x * phase (x*a)) = (p : ℂ) * phase (-1/a) := by
  simp only [kl, sum_mul, ← phase_add]
  rw [sum_comm]
  have e (u : (ZMod p)ˣ) (x : ZMod p) :
      (u : ZMod p)+x/(u : ZMod p) + x*a = (u : ZMod p) + x*((u : ZMod p)⁻¹+a) := by ring
  simp_rw [e, corr_orthog]
  let w := Units.mk0 (-1/a) (by exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) ha)
  have h (u : (ZMod p)ˣ) : ((u : ZMod p)⁻¹+a = 0) ↔ u = w := by
    rw [add_eq_zero_iff_eq_neg, ← Units.val_inj]
    change _ ↔ (u : ZMod p) = -1/a
    rw [inv_eq_iff_eq_inv, inv_neg, neg_div, one_div]
  simp_rw [h]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  rfl

theorem kl_affine {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    (∑ x : ZMod p, kl x * conj (kl (a*x + b))) =
      (p : ℂ) * ∑ v : (ZMod p)ˣ, phase ((1-1/a)*(v : ZMod p)+b/(v : ZMod p)) := by
  have e (v : (ZMod p)ˣ) (x : ZMod p) :
      (v : ZMod p)+(a*x+b)/(v : ZMod p) = x*(a/(v : ZMod p))+((v : ZMod p)+b/(v : ZMod p)) := by ring
  simp_rw [conj_kl, show ∀ x, kl (a*x+b) = ∑ v : (ZMod p)ˣ,
    phase (x*(a/(v : ZMod p))) * phase ((v : ZMod p)+b/(v : ZMod p)) from
    fun x => by simp only [kl, e, phase_add], mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [← mul_assoc]
  rw [← sum_mul, kl_fourier (div_ne_zero ha v.ne_zero), mul_assoc, ← phase_add]
  congr 2
  have hv := v.ne_zero
  field_simp
  ring

theorem kl_twist (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    (∑ v : (ZMod p)ˣ, phase (a*(v : ZMod p)+b/(v : ZMod p))) = kl (a*b) := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, zero_add, kl_zero]
    rw [← sum_kl_phase (hab.resolve_left (not_not.mpr rfl))]
    refine Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) _ _ fun v => ?_
    change _ = phase (b * ((v⁻¹ : (ZMod p)ˣ) : ZMod p))
    rw [Units.val_inv_eq_inv_val, div_eq_mul_inv]
  let z := Units.mk0 a ha
  refine Fintype.sum_equiv (Equiv.mulLeft z) _ _ fun v => ?_
  change _ = phase (((z*v : (ZMod p)ˣ) : ZMod p)+a*b/((z*v : (ZMod p)ˣ) : ZMod p))
  rw [Units.val_mul, show (z : ZMod p) = a from rfl, mul_div_mul_left _ _ ha]

theorem norm_kl_affine {a b : ZMod p} (ha : a ≠ 0) (hab : a ≠ 1 ∨ b ≠ 0) :
    ‖∑ x : ZMod p, kl x * conj (kl (a*x + b))‖ ≤ 2 * p * Real.sqrt p := by
  have h : 1-1/a ≠ 0 ∨ b ≠ 0 := by
    refine hab.imp (fun h e => h ?_) id
    have he : 1 / a = 1 := (sub_eq_zero.mp e).symm
    exact (div_eq_iff ha).mp he |>.trans (one_mul a) |>.symm
  rw [kl_affine ha b, kl_twist _ _ h, norm_mul, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (norm_kl _) (Nat.cast_nonneg _)).trans_eq (by ring)

end Dwork.FKM

end

/-! Exact reduction at a finite pole and the rank-four boundary. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Dwork.FKM
open Dwork.Tau (phase phase_add)

variable {p : ℕ} [Fact p.Prime]

theorem S_swap {K F : Type*} [Field K] [Fintype Kˣ] [Field F]
    (ψ : AddChar K F) (a b c : K) : S ψ a b c = S ψ b a c := by
  unfold S
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  congr 1
  ring

theorem kl_laurent (a b c : ZMod p) :
    (∑ x : (ZMod p)ˣ, kl (a + (x : ZMod p)) * conj (kl (b + c / (x : ZMod p)))) =
      S ZMod.stdAddChar a b c := by
  simp_rw [conj_kl, kl, sum_mul, mul_sum]
  unfold S
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun z => ?_
  have hu := u.ne_zero
  have hv := v.ne_zero
  have hz := z.ne_zero
  rw [← phase_add, show Equiv.mulLeft u z = u * z from rfl, Units.val_mul]
  unfold phase
  congr 1
  field_simp
  ring

theorem kl_at_pole (a b c : ZMod p) :
    (∑ x : ZMod p, if x = a then 0 else kl x * conj (kl (b + c/(x-a)))) =
      S ZMod.stdAddChar a b c := by
  rw [← kl_laurent, sum_kl_units (fun x : ZMod p => kl (a+x) * conj (kl (b+c/x)))]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun x => ?_
  simp only [show Equiv.addLeft a x = a + x from rfl, add_eq_left, add_sub_cancel_left]

theorem kl_projective {a b c d : ZMod p} (hc : c ≠ 0) :
    (∑ x : ZMod p, if c*x+d = 0 then 0 else kl x * conj (kl ((a*x+b)/(c*x+d)))) =
      S ZMod.stdAddChar (-d/c) (a/c) ((b*c-a*d)/c^2) := by
  rw [← kl_at_pole]
  refine sum_congr rfl fun x _ => ?_
  have h : c*x+d = 0 ↔ x = -d/c := by
    rw [add_eq_zero_iff_eq_neg, eq_div_iff hc, mul_comm c x]
  simp only [h]
  split
  · rfl
  next hx =>
    have h0 : c*x+d ≠ 0 := mt h.mp hx
    have h2 : (a*x+b)/(c*x+d) = a/c + ((b*c-a*d)/c^2)/(x - -d/c) := by
      rw [show x - -d/c = (c*x+d)/c by field_simp; ring]
      rw [div_eq_iff h0, add_mul, div_div_eq_mul_div, div_mul_cancel₀ _ h0]
      field_simp
      ring
    rw [h2]

theorem S_kl_four (c : (ZMod p)ˣ) : S ZMod.stdAddChar 0 0 (c : ZMod p) =
    ZMod.stdAddChar.hyperKloostermanSum 4 c := by
  rw [AddChar.hyperKloostermanSum_succ ZMod.stdAddChar 3 c]
  simp_rw [AddChar.hyperKloostermanSum_succ ZMod.stdAddChar 2,
    AddChar.hyperKloostermanSum_succ ZMod.stdAddChar 1, AddChar.hyperKloostermanSum_one,
    sum_mul]
  unfold S
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [← AddChar.map_add_eq_mul, Units.val_mul, Units.val_inv_eq_inv_val]
  congr 1
  ring

theorem sqrt_times_prime (p : ℕ) [Fact p.Prime] :
    (p : ℝ) ^ (3/2 : ℝ) = (p:ℝ) * Real.sqrt p := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [show (3/2 : ℝ) = 1 + 1/2 from by norm_num, Real.rpow_add hp, Real.rpow_one,
    Real.sqrt_eq_rpow]

theorem norm_S_zero_zero {c : ZMod p} (hc : c ≠ 0) :
    ‖S ZMod.stdAddChar 0 0 c‖ ≤ 4 * p * Real.sqrt p := by
  let z := Units.mk0 c hc
  change ‖S ZMod.stdAddChar 0 0 (z : ZMod p)‖ ≤ _
  rw [S_kl_four]
  refine (Dwork.deligne_hyperKloosterman_bound_proof (n := 4) (standard_ne_one p)
    (by decide) z).trans_eq ?_
  norm_num [ZMod.card]
  rw [sqrt_times_prime, mul_assoc]

end Dwork.FKM

end

/-!
A complete additive twist of two binary sums.  The Fourier transform in
one variable leaves a pole and one missing point.  This missing point
accounts for the constant subtracted from the answer.
-/

noncomputable section
open Finset
namespace Dwork.FKM
open Dwork.Tau (phase phase_add phase_zero)

variable {p : ℕ} [Fact p.Prime]

theorem kl_fourier_scaled {a : ZMod p} (ha : a ≠ 0) (t : ZMod p) :
    (∑ j : ZMod p, kl (-a*j) * phase (j*t)) =
      if t = 0 then 0 else (p : ℂ) * phase (a/t) := by
  have hn := neg_ne_zero.mpr ha
  calc
    _ = ∑ x : ZMod p, kl x * phase (x*(t/(-a))) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (-a) hn) _ _ fun j => ?_
      rw [show Equiv.mulLeft₀ (-a) hn j = -a*j from rfl,
        mul_comm (-a) j, mul_assoc, mul_div_cancel₀ _ hn, mul_comm j (-a)]
    _ = _ := by
      by_cases ht : t = 0
      · simp only [ht, zero_div, mul_zero, phase_zero, mul_one, sum_kl, ite_true]
      rw [ite_eq_right ht, kl_fourier (div_ne_zero ht hn), div_div_eq_mul_div, neg_mul,
        one_mul, neg_neg]

private def U (a b v : ZMod p) : ℂ :=
  if v = b then 0 else phase (v + a*v/(v-b))

private theorem sum_U {a b : ZMod p} (hb : b ≠ 0) :
    (∑ v : (ZMod p)ˣ, U a b v) = phase (a+b)*kl (a*b) - 1 := by
  have hu : U a b 0 = 1 := by simp [U,Ne.symm hb]
  rw [eq_sub_iff_add_eq, ← hu, sum_kl_units_add]
  unfold kl
  rw [mul_sum]
  simp_rw [← phase_add]
  rw [sum_kl_units (fun z : ZMod p => phase (a+b+(z+a*b/z)))]
  symm
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun z => ?_
  rw [show Equiv.addRight b z = z+b from rfl]
  simp only [U, add_eq_right, add_sub_cancel_right]
  split
  · rfl
  next hz =>
    congr 1
    field_simp
    ring

theorem kl_twisted_exact {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ j : ZMod p, phase j * kl (-a*j) * kl (-b*j)) =
      (p : ℂ) * (phase (a+b)*kl (a*b) - 1) := by
  have e (j : ZMod p) : phase j * kl (-a*j) * kl (-b*j) =
      ∑ v : (ZMod p)ˣ, kl (-a*j) * phase (j*(1-b/(v:ZMod p))) * phase (v:ZMod p) := by
    conv => lhs; arg 2; unfold kl
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_comm (phase j), mul_assoc, mul_assoc, ← phase_add, ← phase_add]
    congr 2
    ring
  simp_rw [e]
  rw [← sum_U hb, sum_comm, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul, kl_fourier_scaled ha]
  have hv := v.ne_zero
  have h : 1-b/(v:ZMod p) = 0 ↔ (v:ZMod p) = b := by
    rw [sub_eq_zero, eq_div_iff hv,one_mul]
  simp only [U,h]
  split
  · rw [zero_mul, mul_zero]
  next hn =>
    rw [mul_assoc, ← phase_add, add_comm]
    have he : 1-b/(v:ZMod p) = ((v:ZMod p)-b)/(v:ZMod p) := by
      rw [sub_div, div_self hv]
    rw [he, div_div_eq_mul_div]

end Dwork.FKM

end

/-! Exact specialization of the Laurent sum at c = ab to the previously
verified two-factor Birch estimate. -/
noncomputable section
open Finset
namespace Dwork.FKM
open Dwork.Tau (phase phase_add phase_zero K3 K K3_hyper)

variable {p : ℕ} [Fact p.Prime]

theorem cubic_binary (t : ZMod p) :
    K3 t = ∑ x : (ZMod p)ˣ, phase (x : ZMod p) * kl (t/(x : ZMod p)) := by
  unfold K3 K kl
  simp only [mul_sum, one_mul, ← phase_add, Units.val_inv_eq_inv_val, Units.val_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  congr 1
  ring

theorem cubic_zero (p : ℕ) [Fact p.Prime] : K3 (0 : ZMod p) = 1 := by
  rw [cubic_binary]
  simp only [zero_div, kl_zero, ← sum_mul, sum_kl_phase_one, neg_mul_neg, one_mul]

private theorem cubic_product (a b j : ZMod p) :
    phase j * K3 (-a*j) * K3 (-b*j) =
      ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
        phase ((x : ZMod p) + (y : ZMod p)) *
          (phase j * kl (-(a/(x : ZMod p))*j) * kl (-(b/(y : ZMod p))*j)) := by
  rw [cubic_binary, cubic_binary, mul_sum _ _ (phase j), sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [phase_add, show -a*j/(x:ZMod p) = -(a/(x:ZMod p))*j by ring,
    show -b*j/(y:ZMod p) = -(b/(y:ZMod p))*j by ring]
  ring

private theorem cubic_expansion (a b : (ZMod p)ˣ) :
    Birch.B ZMod.stdAddChar (-a) (-b) + 1 =
      ∑ j : ZMod p, phase j * K3 (-(a:ZMod p)*j) * K3 (-(b:ZMod p)*j) := by
  rw [← sum_kl_units_add]
  simp only [mul_zero, phase_zero, cubic_zero, one_mul]
  refine congrArg (fun t : ℂ => t + 1) ?_
  unfold Birch.B
  refine sum_congr rfl fun j _ => ?_
  rw [← K3_hyper, ← K3_hyper, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_neg]
  rfl

private theorem laurent_binary (a b : ZMod p) :
    (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
      phase ((x:ZMod p)+(y:ZMod p)) *
        (phase (a/(x:ZMod p)+b/(y:ZMod p)) * kl ((a/(x:ZMod p))*(b/(y:ZMod p))))) =
    S ZMod.stdAddChar a b (a*b) := by
  unfold S kl
  simp_rw [mul_sum, ← phase_add, phase]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  congr 1
  ring

theorem birch_specialization (a b : (ZMod p)ˣ) :
    Birch.B ZMod.stdAddChar (-a) (-b) + 1 =
      (p:ℂ) * (S ZMod.stdAddChar (a:ZMod p) (b:ZMod p) ((a:ZMod p)*(b:ZMod p)) - 1) := by
  have h1 : (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ, phase ((x:ZMod p)+(y:ZMod p))) = 1 := by
    simp_rw [phase_add, ← mul_sum, sum_kl_phase_one, ← sum_mul, sum_kl_phase_one]
    norm_num
  rw [cubic_expansion, ← laurent_binary, ← h1]
  simp_rw [cubic_product]
  rw [sum_comm, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, kl_twisted_exact (div_ne_zero a.ne_zero x.ne_zero)
    (div_ne_zero b.ne_zero y.ne_zero)]
  ring

end Dwork.FKM

end
