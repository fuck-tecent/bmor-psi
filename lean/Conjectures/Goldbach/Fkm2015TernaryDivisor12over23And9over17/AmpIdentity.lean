import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpCore
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpPrimeBounds
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpPhysical
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSumDefs

/-! Collecting the indices of the finite Fourier identity for the prime amplifier. -/

noncomputable section
namespace Dwork.FKM
open Finset Dwork.Tau

private theorem signal_decompose {p : ℕ} [Fact p.Prime] (c : AmpPrime)
    [Fact c.val.Prime] (a : ZMod p) (l : ℕ) (k j u v : ℤ) :
    ampSignal a ⟨c,l,k,j⟩ (u*v) =
      ∑ r ∈ (univ : Finset (ZMod p)).erase 0,
        phase (-(glue r ((l : ZMod c.val) / ((p : ZMod c.val) * (j : ZMod c.val))) *
          ((u:ZMod (p*c.val)) * (v:ZMod (p*c.val))))) *
          traceRow ((c.val:ZMod p)^2*(a * (k : ZMod p))) (l:ZMod p)
            ((c.val:ZMod p)*(j:ZMod p)) r := by
  simp only [ampSignal, ampX, ampU, ampJ, Int.cast_one, one_mul, mul_assoc]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
  simp only [show ∀ (u l j : ZMod p), traceRow u l j 0 = 0 by simp [traceRow],
    mul_zero, add_zero, Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => rw [← mul_neg, glue_phase, map_neg, map_neg, map_mul, map_mul]
  simp only [map_intCast, Int.cast_mul, mul_neg]
  ac_rfl

private theorem sum_swap_three {α β δ : Type*} (s : Finset α) (t : Finset β) (u : Finset δ)
    (f : α → β → δ → ℂ) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z) = ∑ z ∈ u, ∑ x ∈ s, ∑ y ∈ t, f x y z := by
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]

theorem amp_fixed {p : ℕ} [Fact p.Prime] (c : AmpPrime) [Fact c.val.Prime]
    (hp : p.Coprime c.val) {l D : ℕ} (hl : (l:ZMod c.val) ≠ 0) (hD : p*c.val ≤ D)
    {a : ZMod p} {k : ℤ} (hn : a * (k:ZMod p) ≠ 0) (P R M α β : ℝ) :
    (p:ℂ) * (c.val:ℂ) * ampMix (a * (k:ZMod p)) l c.val P R M α β =
      ∑ j ∈ jset c.val D, ∑ u ∈ Icc (-D:ℤ) D, ∑ v ∈ Icc (-D:ℤ) D,
        twHat ((p:ℝ)*c.val) (P*l) (α/l) u * twHat ((p:ℝ)*c.val) R β v *
        (twHat ((p:ℝ)*c.val) (4*M) 0 (-j) * ampSignal a ⟨c,l,k,j⟩ (u*v)) := by
  have hne : p ≠ c.val := (Nat.coprime_primes Fact.out c.property).mp hp
  have hc0 : (c.val : ZMod p) ≠ 0 := fun he =>
    hne ((Nat.prime_dvd_prime_iff_eq Fact.out c.property).mp ((ZMod.natCast_eq_zero_iff ..).mp he))
  have hp0 : (p : ZMod c.val) ≠ 0 := fun he =>
    hne.symm ((Nat.prime_dvd_prime_iff_eq c.property Fact.out).mp ((ZMod.natCast_eq_zero_iff ..).mp he))
  rw [amp_core hp hl hD hn, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hj0 : (j : ZMod c.val) ≠ 0 := (mem_filter.mp hj).2
  simp_rw [signal_decompose c a l k j, Finset.mul_sum]
  rw [sum_swap_three]
  refine sum_congr rfl fun r hr => ?_
  have hr0 : r ≠ 0 := (mem_erase.mp hr).1
  have hg := glue_mul hp (((c.val:ZMod p)^2*r)⁻¹) r
    ((j:ZMod c.val)/((p:ZMod c.val)*(l:ZMod c.val)))
    ((l:ZMod c.val)/((p:ZMod c.val)*(j:ZMod c.val))) (by field_simp) (by field_simp)
  rw [mul_comm (boxTwist ..), ← Nat.cast_mul, box_twist_band hD hg, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [Nat.cast_mul]
  rw [mul_assoc (_ * _) (phase ..), mul_left_comm (phase ..) (twHat ..)]

theorem ampSum_eq {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
    {C L M T : ℝ} {D : ℕ} {a : ZMod p} (h : AmpRange p Cs Ls C L M T D)
    (ha : a ≠ 0) (P R α β γ : ℝ) :
    ampSum a Cs Ls C P R M T α β γ D =
      ∑ c ∈ Cs, ∑ l ∈ Ls, ∑ k ∈ bandNZ T,
        letI : Fact c.val.Prime := ⟨c.property⟩
        ((C:ℂ)^2 * (p:ℂ) / (c.val:ℂ)) * wave T γ k *
          ampMix (a * (k:ZMod p)) l c.val P R M α β := by
  unfold ampSum ampSet
  rw [sum_sigma]
  refine sum_congr rfl fun c hc => ?_
  let : Fact c.val.Prime := ⟨c.property⟩
  rw [sum_product]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_product]
  refine sum_congr rfl fun k hk => ?_
  have hp : p.Coprime c.val := (Nat.coprime_primes Fact.out c.property).mpr
    (h.p_lt_c hc).ne
  have hn : a * (k : ZMod p) ≠ 0 := mul_ne_zero ha (h.k_ne_p hk)
  have hf := amp_fixed c hp (h.l_ne_c hl hc) (h.hD c hc).1 hn P R M α β
  let W : ℂ := (((C / (c.val:ℝ))^2:ℝ):ℂ) * wave T γ k
  have hw : ((C:ℂ)^2 * (p:ℂ) / (c.val:ℂ)) * wave T γ k *
      ampMix (a * (k:ZMod p)) l c.val P R M α β =
      W * ((p:ℂ) * (c.val:ℂ) * ampMix (a * (k:ZMod p)) l c.val P R M α β) := by
    have hc0 : (c.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr c.property.ne_zero
    unfold W
    push_cast
    field_simp
  rw [hw, hf, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [ampKernel, W]
  ac_rfl

end Dwork.FKM
