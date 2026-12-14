import Conjectures.Goldbach.Anon03Single.AsIDefs
import Conjectures.Goldbach.Anon03Single.AsAtypicalCRT

namespace ASingle.TI
open Finset

private lemma linear_class {d p : ℕ} (hd : 1 ≤ d) (hp : p.Coprime d) (h : ℕ) :
    ∃ u : ℕ, d ∣ p*u+h := by
  let : NeZero d := ⟨by omega⟩
  refine ⟨((p:ZMod d)⁻¹ * (-h)).val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
    ← mul_assoc, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p d).mpr hp),
    one_mul, neg_add_cancel]

private lemma linear_iff {d p h u : ℕ} (hp : p.Coprime d) (hu : d ∣ p*u+h) (t : ℕ) :
    d ∣ p*t+h ↔ t ≡ u [MOD d] := by
  rw [← Nat.modEq_zero_iff_dvd] at hu ⊢
  constructor
  · intro ht
    exact Nat.ModEq.cancel_left_of_coprime hp.symm.gcd_eq_one
      (Nat.ModEq.add_right_cancel' h (ht.trans hu.symm))
  · exact fun ht => ((ht.mul_left p).add_right h).trans hu

private lemma joint_class {d e p q h : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hp : p.Coprime d) (hq : q.Coprime e) (hpq : p ≡ q [MOD d.gcd e]) :
    ∃ r : ℕ, ∀ t : ℕ, (d ∣ p*t+h ∧ e ∣ q*t+h) ↔ t ≡ r [MOD d.lcm e] := by
  obtain ⟨u,hu⟩ := linear_class hd hp h
  obtain ⟨v,hv⟩ := linear_class he hq h
  have hgu : d.gcd e ∣ q*u+h :=
    Nat.modEq_zero_iff_dvd.mp (((hpq.symm.mul_right u).add_right h).trans
      ((Nat.gcd_dvd_left d e).trans hu).modEq_zero_nat)
  have hgv : d.gcd e ∣ q*v+h := (Nat.gcd_dvd_right _ _).trans hv
  have huv : u ≡ v [MOD d.gcd e] :=
    (linear_iff (hq.of_dvd_right (Nat.gcd_dvd_right d e)) hgv u).mp hgu
  obtain ⟨r,hru,hrv⟩ := Nat.chineseRemainder' huv
  refine ⟨r, fun t => ?_⟩
  rw [linear_iff hp hu, linear_iff hq hv, ← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans hru.symm,h₂.trans hrv.symm⟩,
    fun ⟨h₁,h₂⟩ => ⟨h₁.trans hru,h₂.trans hrv⟩⟩

private lemma joint_compatible {d e p q t h : ℕ} (hh : h.Coprime (d.gcd e))
    (ht : d ∣ p*t+h ∧ e ∣ q*t+h) : p ≡ q [MOD d.gcd e] := by
  have h₁ := ((Nat.gcd_dvd_left d e).trans ht.1).modEq_zero_nat
  have h₂ := ((Nat.gcd_dvd_right d e).trans ht.2).modEq_zero_nat
  have h₃ : p*(q*t+h) ≡ q*(p*t+h) [MOD d.gcd e] :=
    (h₂.mul_left p).trans (h₁.mul_left q).symm
  rw [mul_add, mul_add, mul_left_comm p q t] at h₃
  exact Nat.ModEq.cancel_right_of_coprime hh.symm.gcd_eq_one
    (Nat.ModEq.add_left_cancel' _ h₃)

private lemma sum_layers (T : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Icc 1 T, (t:ℝ) * f t = ∑ j ∈ Icc 1 T, ∑ t ∈ Icc j T, f t := by
  calc
    _ = ∑ t ∈ Icc 1 T, ∑ j ∈ Icc 1 T, if j ≤ t then f t else 0 := by
      refine sum_congr rfl fun t ht => ?_
      have h1 := mem_Icc.mp ht
      have he : (Icc 1 T).filter (fun j => j ≤ t) = Icc 1 t := by
        ext j
        simp only [mem_filter,mem_Icc]
        omega
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have h1 := mem_Icc.mp hj
      have he : (Icc 1 T).filter (fun t => j ≤ t) = Icc j T := by
        ext t
        simp only [mem_filter,mem_Icc]
        omega
      rw [← sum_filter,he]

private lemma weighted_class {m : ℕ} (hm : 0 < m) (r T : ℕ) :
    |(∑ t ∈ Icc 1 T, if t ≡ r [MOD m] then (t:ℝ) else 0) -
      (∑ t ∈ Icc 1 T, (t:ℝ)) / m| ≤ (T:ℝ) := by
  let f := fun t : ℕ => (if t ≡ r [MOD m] then (1:ℝ) else 0) - 1/m
  have hsum : (∑ t ∈ Icc 1 T, if t ≡ r [MOD m] then (t:ℝ) else 0) -
      (∑ t ∈ Icc 1 T, (t:ℝ)) / m = ∑ t ∈ Icc 1 T, (t:ℝ) * f t := by
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [f,mul_sub,mul_ite,mul_one,mul_zero,mul_one_div]
  rw [hsum,sum_layers]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc 1 T, (1:ℝ) := by
      refine sum_le_sum fun j hj => ?_
      have hjT := (mem_Icc.mp hj).2
      have he : Ico j (j+(T+1-j)) = Icc j T := by
        ext t
        simp only [mem_Ico,mem_Icc]
        omega
      have h := Atypical.count_ap hm (by decide : 0 < 1) (Nat.coprime_one_right m)
        j (T+1-j) r
      simp only [he,one_dvd,and_true,Nat.cast_one,div_one] at h
      unfold f
      rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        Nat.card_Icc,mul_one,mul_one_div]
      exact h
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one]

lemma cov_ap {d e p q h T : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hp : p.Coprime d)
    (hq : q.Coprime e) (hh : h.Coprime (d.gcd e)) :
    |((∑ t ∈ Icc 1 T, if d ∣ p*t+h ∧ e ∣ q*t+h then (t:ℝ) else 0) -
      (∑ t ∈ Icc 1 T, (t:ℝ)) *
      (if p % (d.gcd e) = q % (d.gcd e) then (d.gcd e:ℝ) else 0) / ((d:ℝ)*e))| ≤ 2*(T:ℝ) := by
  by_cases hpq : p % (d.gcd e) = q % (d.gcd e)
  · obtain ⟨r,hr⟩ := joint_class (h := h) hd he hp hq hpq
    have hg : (d.gcd e:ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left e hd).ne'
    have heq : (d:ℝ)*e = (d.lcm e:ℝ) * (d.gcd e:ℝ) := by
      rw [mul_comm (d.lcm e:ℝ)]
      exact_mod_cast (Nat.gcd_mul_lcm d e).symm
    simp_rw [hr]
    rw [ite_eq_left hpq,heq,mul_div_mul_right _ _ hg]
    exact (weighted_class (Nat.lcm_pos hd he) r T).trans (by linarith [Nat.cast_nonneg (α := ℝ) T])
  · have hn (t : ℕ) : ¬(d ∣ p*t+h ∧ e ∣ q*t+h) := fun ht => hpq (joint_compatible hh ht)
    simp only [ite_eq_right hpq,hn,ite_false,sum_const_zero,mul_zero,zero_div,sub_zero,abs_zero]
    positivity

end ASingle.TI
