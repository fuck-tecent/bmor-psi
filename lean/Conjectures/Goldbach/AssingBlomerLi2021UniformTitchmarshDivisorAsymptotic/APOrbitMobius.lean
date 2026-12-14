import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitFactor

/-! Inclusion and exclusion on the two reduced moduli. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame


open ArithmeticFunction
variable {b : ℕ} {S r : ℝ}

def units (Q c b n m : ℕ) (a : ℤ) : Finset (ℕ × ℕ) :=
  ((Icc Q (2*Q)) ×ˢ (Icc Q (2*Q))).filter fun w =>
    n.Coprime w.1 ∧ m.Coprime w.2 ∧ w.1 ≡ b [MOD c] ∧ w.2 ≡ b [MOD c] ∧
      w.1.Coprime a.natAbs ∧ w.2.Coprime a.natAbs

def perGcd (M Q c b n m g : ℕ) (a : ℤ) (S r : ℝ) : ℂ :=
  ∑ w ∈ units Q c b n m a with w.1.gcd w.2 = g, weighted M Q S r a n m w.1 w.2

def total (M Q c b n m : ℕ) (a : ℤ) (S r : ℝ) : ℂ :=
  ∑ w ∈ units Q c b n m a, weighted M Q S r a n m w.1 w.2

def delta (n m : ℕ) := ((n:ℤ) - m).natAbs

theorem by_gcd (hq : 0 < Q) (hne : n ≠ m) : total M Q c b n m a S r =
    ∑ g ∈ (delta n m).divisors.filter (fun g => g.Coprime a.natAbs),
      perGcd M Q c b n m g a S r := by
  unfold perGcd total
  rw [sum_fiberwise_eq_sum_filter]
  symm
  apply sum_filter_of_ne
  intro w hw hw₀
  obtain ⟨hw',_,_,_,_,hq',_⟩ := mem_filter.mp hw
  have hu := hq'.of_dvd_left (Nat.gcd_dvd_left w.1 w.2)
  have hv : 0 < w.1 := hq.trans_le (mem_Icc.mp (mem_product.mp hw').1).1
  have hd : ((w.1.gcd w.2):ℤ) ∣ (n:ℤ) - m := by
    by_contra h
    exact hw₀ (by rw [weighted,cross_zero M hv hu h,mul_zero])
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hd,
    by simp only [delta,ne_eq,Int.natAbs_eq_zero,sub_eq_zero,Int.natCast_inj,hne,not_false_eq_true]⟩,
    hu⟩

def bolt (u v : ℕ) : ℂ := if v ∣ u then (moebius v:ℂ) else 0

theorem bolt_sum {A : ℕ} (ha : 0 < A) (q : ℕ) :
    (∑ v ∈ A.divisors, bolt q v) = if q.Coprime A then 1 else 0 := by
  have hf : A.divisors.filter (fun v => v ∣ q) = (q.gcd A).divisors := by
    ext v
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,(Nat.gcd_pos_of_pos_right q ha).ne'⟩,
      fun h => ⟨⟨h.1.2,ha.ne'⟩,h.1.1⟩⟩
  rw [show (∑ v ∈ A.divisors, bolt q v) =
    (∑ v ∈ A.divisors with v ∣ q, (moebius v:ℂ)) from (sum_filter ..).symm,hf]
  simp only [← intCoe_apply, ← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply,Nat.coprime_iff_gcd_eq_one]

theorem bolt_scaled {A : ℕ} (ha : 0 < A) {q : ℕ} (hd : g ∣ q) (hg : g.Coprime A) :
    (∑ v ∈ A.divisors, bolt (q/g) v) = if q.Coprime A then 1 else 0 := by
  rw [bolt_sum ha]
  have h : (q/g).Coprime A ↔ q.Coprime A := by
    exact ⟨fun hu => by simpa only [Nat.mul_div_cancel' hd] using hg.mul_left hu,
      fun hu => hu.of_dvd_left (Nat.div_dvd_of_dvd hd)⟩
  simp only [h]

theorem mul_bolt (M Q c b n m g e f : ℕ) (a : ℤ) (S r : ℝ) :
    (moebius e:ℂ)*(moebius f:ℂ)*mass M Q c b n m g e f a S r =
      ∑ w ∈ pairs Q c b n m g 1 1, bolt (w.1/g) e * bolt (w.2/g) f *
        weighted M Q S r a n m w.1 w.2 := by
  have h : pairs Q c b n m g e f =
      (pairs Q c b n m g 1 1).filter (fun w => e ∣ w.1/g ∧ f ∣ w.2/g) := by
    ext w
    simp only [pairs,mem_filter,one_dvd,and_true]
    tauto
  rw [mass,h,sum_filter,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [bolt]
  split_ifs <;> first | rfl | simp_all

theorem expansion (ha : a ≠ 0) (hg : g.Coprime a.natAbs) :
    perGcd M Q c b n m g a S r =
      ∑ e ∈ a.natAbs.divisors, ∑ f ∈ a.natAbs.divisors,
        (moebius e:ℂ)*(moebius f:ℂ)*mass M Q c b n m g e f a S r := by
  have h : (units Q c b n m a).filter (fun w => w.1.gcd w.2 = g) =
      (pairs Q c b n m g 1 1).filter (fun w => w.1.Coprime a.natAbs ∧ w.2.Coprime a.natAbs) := by
    ext w
    simp only [units,pairs,mem_filter,one_dvd,and_true]
    tauto
  rw [perGcd,h,sum_filter]
  simp_rw [mul_bolt]
  rw [sum_comm]
  conv_rhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have gd := (mem_filter.mp hw).2.1
  have h₁ := Nat.gcd_dvd_left w.1 w.2
  have h₂ := Nat.gcd_dvd_right w.1 w.2
  rw [gd] at h₁ h₂
  simp only [← sum_mul,← mul_sum,bolt_scaled (Int.natAbs_pos.mpr ha) h₁ hg,
    bolt_scaled (Int.natAbs_pos.mpr ha) h₂ hg]
  split_ifs <;> simp_all

end Frame

end TDAP.Complete
end
