import Mathlib
import Conjectures.Goldbach.BwBinaryMod3Equidist.Weights

namespace BW
open Finset
noncomputable section

def fiberE (a d : ℕ) (x : ℤ) := e ((a : ℝ) * (x : ℝ) / (d : ℝ))

def fiberWeight (d : ℕ) (v w : ℤ) (j l : ℕ) :=
  e (-((j : ℝ) * v / d + (l : ℝ) * w / 3))

private lemma fiber_integral {x : ℝ} (h : e x = 1) : ∃ k : ℤ, x = (k : ℝ) := by
  unfold e at h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, ?_⟩
  have hz : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hc : (x : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hz
    push_cast at hk
    linear_combination hk
  exact_mod_cast hc

private lemma fiber_pow (x : ℝ) (j : ℕ) : e ((j : ℝ) * x) = e x ^ j := by
  unfold e
  push_cast
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

lemma fiber_orth (d : ℕ) (hd : 0 < d) (x : ℤ) :
    (∑ j ∈ range d, fiberE j d x) = if (d : ℤ) ∣ x then (d : ℂ) else 0 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have he (j : ℕ) : fiberE j d x = e ((x : ℝ) / d)^j := by
    rw [fiberE, ← fiber_pow, mul_div_assoc]
  simp only [he]
  split
  · next h =>
    obtain ⟨k, rfl⟩ := h
    push_cast
    rw [mul_div_cancel_left₀ _ hd', e_int]
    simp
  · next h =>
    have hn : e ((x : ℝ) / d) ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := fiber_integral h1
      have hx := (div_eq_iff hd').mp hk
      rw [mul_comm] at hx
      exact h ⟨k, by exact_mod_cast hx⟩
    have hp : e ((x : ℝ) / d)^d = 1 := by
      rw [← fiber_pow, mul_div_cancel₀ _ hd', e_int]
    have hg := geom_sum_mul (e ((x : ℝ) / d)) d
    rw [hp, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn)

private lemma fiber_combine (d : ℕ) (hd : 0 < d) (x v w : ℤ) (j l : ℕ) :
    fiberWeight d v w j l * fiberE (3*j + d*l) (3*d) x =
      fiberE j d (x-v) * fiberE l 3 (x-w) := by
  unfold fiberWeight fiberE
  rw [← e_add, ← e_add]
  congr 1
  push_cast
  field_simp
  ring

lemma fiber_point (d : ℕ) (hd : 0 < d) (x v w : ℤ) :
    (∑ j ∈ (range d).erase 0, ∑ l ∈ range 3,
      fiberWeight d v w j l * fiberE (3*j + d*l) (3*d) x) =
    (3 * (d : ℂ)) * (if (d : ℤ) ∣ x - v ∧ (3 : ℤ) ∣ x - w then 1 else 0) -
      3 * (if (3 : ℤ) ∣ x - w then 1 else 0) := by
  have h0 : fiberE 0 d (x-v) = 1 := by simp [fiberE, e]
  have he : (∑ j ∈ (range d).erase 0, fiberE j d (x-v)) =
      (if (d : ℤ) ∣ x-v then (d : ℂ) else 0) - 1 := by
    apply eq_sub_iff_add_eq.mpr
    rw [← h0, sum_erase_add _ _ (mem_range.mpr hd), fiber_orth d hd]
  simp only [fiber_combine d hd, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [he, fiber_orth 3 (by decide)]
  push_cast
  by_cases hv : (d : ℤ) ∣ x - v <;> by_cases hw : (3 : ℤ) ∣ x - w <;>
    simp [hv, hw] <;> ring

lemma fiber_reduce (d : ℕ) (hd : 0 < d) (hc : d.Coprime 6) (a : ℕ) (ha : ¬ d ∣ a) :
    ∃ b t : ℕ, 3 < t ∧ t ≤ 3*d ∧ Odd t ∧ b.Coprime t ∧ fiberE a (3*d) = fiberE b t := by
  let g := a.gcd (3*d)
  let b := a/g
  let t := 3*d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a (by omega : 0 < 3*d)
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgd : g ∣ 3*d := Nat.gcd_dvd_right _ _
  have ht : t ∣ 3*d := Nat.div_dvd_of_dvd hgd
  have ho : Odd d := Nat.coprime_two_right.mp (hc.of_dvd_right (by decide : 2 ∣ 6))
  have hodd : Odd t := ((by decide : Odd 3).mul ho).of_dvd_nat ht
  have he : g*t = 3*d := Nat.mul_div_cancel' hgd
  have ht3 : 3 < t := by
    by_contra! h
    obtain ⟨t', ht'⟩ := hodd
    have hf : t ∣ 3 := by
      rcases (show t = 1 ∨ t = 3 by omega) with e'|e' <;> rw [e'] <;> decide
    apply ha
    have h1 : 3*d ∣ 3*g := by
      rw [← he, mul_comm 3 g]
      exact mul_dvd_mul_left g hf
    exact dvd_trans ((mul_dvd_mul_iff_left (by decide : (3:ℕ) ≠ 0)).mp h1) hga
  refine ⟨b, t, ht3, Nat.le_of_dvd (by omega) ht, hodd,
    Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  funext x
  have hb : g*b = a := Nat.mul_div_cancel' hga
  unfold fiberE
  rw [← he, ← hb]
  push_cast
  congr 1
  field_simp

end
end BW

namespace BW
open Finset

variable {ι : Type}

private lemma fiber_indicator (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∑ i ∈ S, if P i then (1 : ℂ) else 0) = ((S.filter P).card : ℂ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma fiber_identity (S : Finset ι) (M : ι → ℤ) (N d : ℕ) (hd : 0 < d) (v w : ℤ) :
    ((3*(d : ℝ) : ℝ) : ℂ) *
      (((((S.filter (fun i => (d : ℤ) ∣ (M i - v) ∧ (3 : ℤ) ∣ (M i - w))).card : ℝ) / N -
      (((S.filter (fun i => (3 : ℤ) ∣ (M i - w))).card : ℝ) / N) / d) : ℝ) : ℂ) =
    ∑ j ∈ (range d).erase 0, ∑ l ∈ range 3,
      fiberWeight d v w j l * ((N : ℂ)⁻¹ * ∑ i ∈ S, fiberE (3*j + d*l) (3*d) (M i)) := by
  have h := sum_congr (s₁ := S) rfl (fun i _ => fiber_point d hd (M i) v w)
  have hh : (∑ i ∈ S, (3 * (d : ℂ) *
      (if (d : ℤ) ∣ M i - v ∧ (3 : ℤ) ∣ M i - w then 1 else 0) -
      3 * (if (3 : ℤ) ∣ M i - w then 1 else 0))) =
      3 * (d : ℂ) * ((S.filter (fun i => (d : ℤ) ∣ M i - v ∧
        (3 : ℤ) ∣ M i - w)).card : ℂ) -
      3 * ((S.filter (fun i => (3 : ℤ) ∣ M i - w)).card : ℂ) := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, fiber_indicator, fiber_indicator]
  rw [hh, sum_comm] at h
  simp_rw [sum_comm (s := S) (t := range 3)] at h
  push_cast
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_sub, mul_assoc (3:ℂ) _ (_ / (d:ℂ)), mul_div_cancel₀ _ hd']
  refine Eq.trans ?_ (Eq.trans (congrArg (fun z => (N : ℂ)⁻¹ * z) h.symm) ?_)
  · ring
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_sum, mul_left_comm]

private lemma fiber_nondvd {d j : ℕ} (hc : d.Coprime 6) (hj : j ∈ (range d).erase 0)
    (l : ℕ) : ¬ d ∣ 3*j + d*l := by
  intro h
  have hd3 : d.Coprime 3 := hc.of_dvd_right (by decide : 3 ∣ 6)
  have h1 : d ∣ 3*j := (Nat.dvd_add_left (Nat.dvd_mul_right d l)).mp h
  have h2 : d ∣ j := hd3.dvd_of_dvd_mul_left h1
  obtain ⟨hne, hlt⟩ := mem_erase.mp hj
  exact (mem_range.mp hlt).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h2)

lemma fiber_count (S : Finset ι) (M : ι → ℤ) (N d : ℕ) (hd : 0 < d) (hc : d.Coprime 6)
    (v w : ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ a : ℕ, ¬ d ∣ a → ‖(N : ℂ)⁻¹ * ∑ i ∈ S, fiberE a (3*d) (M i)‖ ≤ B) :
    |((S.filter (fun i => (d : ℤ) ∣ (M i - v) ∧ (3 : ℤ) ∣ (M i - w))).card : ℝ) / N -
      (((S.filter (fun i => (3 : ℤ) ∣ (M i - w))).card : ℝ) / N) / d| ≤ B := by
  have hp : 0 < 3 * (d : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  have he := congrArg norm (fiber_identity S M N d hd v w)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hp] at he
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ (range d).erase 0, ∑ _l ∈ range 3, B := by
      refine sum_le_sum fun j hj => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun l _ => ?_
      rw [norm_mul, fiberWeight, e_norm, one_mul]
      exact hb _ (fiber_nondvd hc hj l)
    _ ≤ 3 * (d : ℝ) * B := by
      have hcard : ((range d).erase 0).card ≤ d :=
        (card_le_card (erase_subset _ _)).trans_eq (card_range d)
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
      rw [mul_left_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hcard) (by norm_num)) hB

end BW

namespace BW
open Finset

theorem fiber (bound :
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ) (d : ℕ) (a : ℤ),
    k ≤ h → 1 ≤ min k (h - k) →
    (∀ j ∈ Finset.Icc 1 h, u j = 1 ∨ u j = -1) →
    Odd d →
    (3 < d ∨ (d = 3 ∧ ((∀ j ∈ Finset.Icc 1 h, u j = 1) ∨ (∀ j ∈ Finset.Icc 1 h, u j = -1)))) →
    Nat.Coprime a.natAbs d →
    ‖((Nat.choose h k : ℂ)⁻¹) * ∑ A ∈ (Finset.Icc 1 h).powersetCard k,
      e ((a : ℝ) * ((M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j : ℤ) : ℝ) / (d : ℝ))‖ ≤
      C * Real.exp (-c * (min k (h - k) : ℝ) / Real.log (2 * (d : ℝ))))) :
  (∀ d : ℕ, 1 ≤ d → Nat.Coprime d 6 → ∃ C_d c_d : ℝ, 0 < C_d ∧ 0 < c_d ∧
    ∀ (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ) (v w : ℤ), k ≤ h → 1 ≤ min k (h - k) →
      (∀ j ∈ Finset.Icc 1 h, u j = 1 ∨ u j = -1) →
      let S := (Finset.Icc 1 h).powersetCard k
      let M : Finset ℕ → ℤ := fun A => M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j
      |((S.filter (fun A => (d : ℤ) ∣ (M A - v) ∧ (3 : ℤ) ∣ (M A - w))).card : ℝ) /
          (Nat.choose h k : ℝ) -
        (((S.filter (fun A => (3 : ℤ) ∣ (M A - w))).card : ℝ) / (Nat.choose h k : ℝ)) / (d : ℝ)| ≤
        C_d * Real.exp (-c_d * (min k (h - k) : ℝ))) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := bound
  intro d hd hcop
  let U := Real.log (2 * ((3*d : ℕ) : ℝ))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hU : 0 < U := by
    apply Real.log_pos
    push_cast
    linarith
  refine ⟨C, c/U, hC, div_pos hc hU, ?_⟩
  intro h k M₀ u v w hk hmin hu S M
  refine fiber_count S M (Nat.choose h k) d hd hcop v w _ (by positivity) ?_
  intro a ha
  obtain ⟨b,t,ht,htd,ho,hbt,he⟩ := fiber_reduce d hd hcop a ha
  rw [he]
  have hp := hbound h k M₀ u t (b : ℤ) hk hmin hu ho (Or.inl ht) (by simpa using hbt)
  simp only [Int.cast_natCast] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  have ht' : (3 : ℝ) < t := by exact_mod_cast ht
  have hlog : 0 < Real.log (2 * (t : ℝ)) := Real.log_pos (by linarith)
  have hle : Real.log (2 * (t : ℝ)) ≤ U :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast htd) (by norm_num))
  let K := (min k (h-k) : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; exact_mod_cast (Nat.zero_le (min k (h-k)))
  calc
    -c * K / Real.log (2 * (t : ℝ)) = -(c * K / Real.log (2 * (t : ℝ))) := by ring
    _ ≤ -(c * K / U) := neg_le_neg (div_le_div_of_nonneg_left (by positivity) hlog hle)
    _ = -(c/U) * K := by ring

end BW
