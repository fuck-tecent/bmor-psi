import Conjectures.Goldbach.PcFixedShiftApDistribution.Residues

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem classes_spec {Q m v : ℕ} {r : ℕ} (hr : r ∈ classes Q m v) :
    r < Q ∧ r.Coprime Q :=
  ⟨mem_range.mp (mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩

theorem classes_card {m q v : ℕ} (hv : v < m) :
    (classes (m*q) m v).card ≤ q := by
  let s := (range q).filter (fun i => (v+m*i).Coprime (m*q))
  have he := class_param (q := q) hv (fun _ => 1)
  rw [← sum_filter] at he
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  exact le_trans (le_of_eq (by exact_mod_cast he : (classes (m*q) m v).card = s.card))
    ((card_filter_le _ _).trans (card_range q).le)

def lead (m q v : ℕ) (a : ℤ) :=
  ∑ r ∈ classes (m*q) m v, ee ((a:ℝ)*r/↑(m*q : ℕ))

def amp (m q v : ℕ) (a : ℤ) := lead m q v a / (↑(m*q).totient : ℂ)

theorem gauss_one {m q : ℕ} [NeZero (m*q)] (v : ℕ) (a : ℤ) :
    gauss (classes (m*q) m v) a (1 : DirichletCharacter ℂ (m*q)) = lead m q v a := by
  refine sum_congr rfl fun r hr => ?_
  have h := (ZMod.isUnit_iff_coprime _ _).mpr (classes_spec hr).2
  rw [MulChar.one_apply (show IsUnit ((r : ZMod (m*q))⁻¹) from
    IsUnit.of_mul_eq_one_right _ (ZMod.mul_inv_of_unit _ h)),mul_one]

theorem lead_eval {m q v : ℕ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) {a : ℤ} (ha : a.natAbs.Coprime q) :
    lead m q v a = ((moebius q : ℤ):ℂ) *
      ∑ i ∈ (range q).filter (fun i => q ∣ v+m*i), ph m q v a i := by
  have hm : 0 < m := by omega
  rw [lead,class_param hv]
  calc
    _ = ∑ t ∈ q.divisors, ((moebius t : ℤ):ℂ) *
        ∑ i ∈ range q, if t ∣ v+m*i then ph m q v a i else 0 := by
      simp only [mul_sum]
      conv => rhs; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [Nat.coprime_mul_iff_right,Nat.coprime_add_mul_left_left,ite_and]
      rw [ite_eq_left hc]
      change (if (v+m*i).Coprime q then ph m q v a i else 0) = _
      have h := congrArg (fun z : ℂ => z * ph m q v a i) (cop_mu hq (v+m*i))
      simpa only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_mul] using h
    _ = _ := by
      rw [sum_eq_single_of_mem q (Nat.mem_divisors.mpr ⟨dvd_refl _,hq.ne'⟩),sum_filter]
      intro t ht hne
      rw [sum_cancel hm hq ha v (Nat.mem_divisors.mp ht).1 hne,mul_zero]

theorem lead_one {m v : ℕ} (hv : v < m) (hc : v.Coprime m) : lead m 1 v 0 = 1 := by
  rw [lead_eval hv hc (by decide) (by simp)]
  simp [ph,ee_zero]

theorem lead_spec {m q v : ℕ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) {a : ℤ} (ha : a.natAbs.Coprime q) :
    ‖lead m q v a‖ ≤ 1 ∧ (lead m q v a ≠ 0 → q.Coprime m) := by
  rw [lead_eval hv hc hq ha]
  let s := (range q).filter (fun i => q ∣ v+m*i)
  by_cases h : s.Nonempty
  · obtain ⟨i,hi⟩ := h
    have hqm : q.Coprime m := (Nat.coprime_add_mul_left_left v m i |>.mpr hc).coprime_dvd_left
      (mem_filter.mp hi).2
    have hs : s.card ≤ 1 := by
      rw [card_le_one_iff]
      intro j k hj hk
      obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
      obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
      have he := hj₂.modEq_zero_nat.trans hk₂.zero_modEq_nat
      have hjk := Nat.ModEq.cancel_left_of_coprime hqm.gcd_eq_one
        (Nat.ModEq.add_left_cancel' v he)
      exact hjk.eq_of_lt_of_lt (mem_range.mp hj₁) (mem_range.mp hk₁)
    refine ⟨?_,fun _ => hqm⟩
    rw [norm_mul,Complex.norm_intCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast abs_moebius_le_one (n := q))).trans ?_
    refine (norm_sum_le _ _).trans ?_
    simp only [ph,norm_ee,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hs
  · unfold s at h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty,mul_zero]
    simp

theorem amp_bound {m q v : ℕ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) {a : ℤ} (ha : a.natAbs.Coprime q) :
    ‖amp m q v a‖ ≤ 1 / ((m*q).totient : ℝ) := by
  rw [amp,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (lead_spec hv hc hq ha).1 (by positivity)

theorem amp_le_one {m q v : ℕ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) {a : ℤ} (ha : a.natAbs.Coprime q) : ‖amp m q v a‖ ≤ 1 := by
  apply (amp_bound hv hc hq ha).trans
  have hh := Nat.totient_pos.mpr (Nat.mul_pos (by omega : 0 < m) hq)
  have h : (1:ℝ) ≤ (m*q).totient := by exact_mod_cast hh
  exact div_le_one_of_le₀ h (by positivity)

end PCDist
