import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshDefs

/-! Uniform absolute bounds for the kernel and its sums on intervals. -/

open Finset Filter
open scoped Classical

namespace TDAP.Mesh

private theorem hit_count (a : ℤ) (q l u : ℕ) :
    (∑ t ∈ Ioc l u, |hit a q t|) ≤ ((u-l : ℕ) : ℝ) / q + 1 := by
  have hc : ((Ioc l u).filter fun t : ℕ => (q : ℤ) ∣ (t : ℤ) - a).card ≤
      (range ((u-l)/q+1)).card := by
    refine card_le_card_of_injOn (fun t => (t-l)/q) ?_ ?_
    · intro t ht
      have hu := (mem_Ioc.mp (mem_filter.mp ht).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hu l)))
    · intro t ht s hs he
      obtain ⟨ht,ht'⟩ := mem_filter.mp ht
      obtain ⟨hs,hs'⟩ := mem_filter.mp hs
      have htl := (mem_Ioc.mp ht).1.le
      have hsl := (mem_Ioc.mp hs).1.le
      have h : t ≡ s [MOD q] := by
        rw [Nat.modEq_iff_dvd]
        simpa only [sub_sub_sub_cancel_right] using dvd_sub hs' ht'
      have hmod : (t-l) % q = (s-l) % q := Nat.ModEq.sub htl hsl h (Nat.ModEq.refl l)
      have hdiv := Nat.div_add_mod (t-l) q
      change (t-l)/q = (s-l)/q at he
      rw [he, hmod, Nat.div_add_mod] at hdiv
      omega
  rw [card_range] at hc
  simp only [hit, apply_ite abs, abs_one, abs_zero, sum_boole]
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le _

private theorem sum_aux {S : Finset ℕ} {a : ℤ} {z q : ℕ} {A B : ℝ}
    (hB : 0 ≤ B) (ha : (∑ t ∈ S, |hit a q t|) ≤ A)
    (hb : ∀ v ∈ q.divisors, v ≤ z →
      (v.totient : ℝ) / q.totient * (∑ t ∈ S, |hit a v t|) ≤ B) :
    (∑ t ∈ S, |ker z a q t|) ≤ A + (q.divisors.card : ℝ)^2 * B := by
  have hu (v : ℕ) (hv : v ∈ q.divisors) (hz : v ≤ z) :
      (∑ t ∈ S, |atom a q v t|) ≤ B := by
    refine le_trans ?_ (hb v hv hz)
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [atom]
    split
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v.totient:ℝ) / q.totient)]
    · rw [abs_zero]
      positivity
  refine le_trans (sum_le_sum fun t _ => abs_sub (hit a q t) (low z a q t)) ?_
  rw [sum_add_distrib]
  refine add_le_add ha ?_
  unfold low proj
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..).trans ?_
  rw [sum_comm]
  let R := q.divisors.filter (fun d => d ≤ z)
  calc
    _ ≤ ∑ _d ∈ R, (q.divisors.card : ℝ) * B := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hdq,hdz⟩ := mem_filter.mp hd
      have hs := Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hdq).2
        (Nat.dvd_of_mem_divisors hdq)
      refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..).trans ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ _v ∈ d.divisors, B := by
          refine sum_le_sum fun v hv => ?_
          refine le_trans ?_ (hu v (hs hv)
            ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hdq) (Nat.dvd_of_mem_divisors hv)).trans hdz))
          refine sum_le_sum fun t _ => ?_
          rw [abs_mul]
          apply mul_le_of_le_one_left (abs_nonneg _)
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d/v))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hs) hB
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_le q.divisors (fun d => d ≤ z))
        (Nat.cast_nonneg _)) hB

theorem abs_ker : ∀ᶠ x : ℕ in atTop, ∀ (a : ℤ) (q l u : ℕ), 1 ≤ q → q ≤ x^10 →
    (∑ t ∈ Ioc l u, |ker (Z x) a q t|) ≤ L x ^ 5 *
      (((u-l:ℕ):ℝ)/q+1+(Z x:ℝ)/q) := by
  filter_upwards [tau_small, phi_small, tendsto_L.eventually (eventually_ge_atTop 2)]
    with x hτ hφ hL
  intro a q l u hq hqx
  have hL' : 1 ≤ L x := by linarith
  have hL₀ : 0 ≤ L x := zero_le_one.trans hL'
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have hqφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  let A := ((u-l:ℕ):ℝ) / q + 1 + (Z x:ℝ) / q
  have hA : 0 ≤ A := by unfold A; positivity
  have h₁ : (∑ t ∈ Ioc l u, |hit a q t|) ≤ A :=
    (hit_count a q l u).trans (le_add_of_nonneg_right (by positivity))
  have h₂ : ∀ v ∈ q.divisors, v ≤ Z x →
      (v.totient : ℝ) / q.totient * (∑ t ∈ Ioc l u, |hit a v t|) ≤ L x * A := by
    intro v hv hvz
    have hvp : (0:ℝ) < v := by exact_mod_cast Nat.pos_of_mem_divisors hv
    have hdiv : (v.totient : ℝ) / q.totient ≤ L x * v / q := by
      apply (div_le_div_iff₀ hqφ hqp).mpr
      calc
        _ ≤ (v:ℝ) * (L x * q.totient) := mul_le_mul (by exact_mod_cast Nat.totient_le v)
          (hφ q hqx) hqp.le hvp.le
        _ = _ := by ring
    calc
      _ ≤ L x * v / q * (((u-l:ℕ):ℝ) / v + 1) :=
        mul_le_mul hdiv (hit_count a v l u) (sum_nonneg fun _ _ => abs_nonneg _)
          (by positivity)
      _ = L x * (((u-l:ℕ):ℝ) / q + (v:ℝ) / q) := by field_simp
      _ ≤ L x * A := by
        unfold A
        apply mul_le_mul_of_nonneg_left _ hL₀
        exact add_le_add (le_add_of_nonneg_right zero_le_one)
          (div_le_div_of_nonneg_right (by exact_mod_cast hvz) hqp.le)
  refine (sum_aux (mul_nonneg hL₀ hA) h₁ h₂).trans ?_
  have hcost : 1 + (q.divisors.card : ℝ)^2 * L x ≤ L x^5 := by
    calc
      _ ≤ 1 + L x^2 * L x := by gcongr; exact hτ q hqx
      _ ≤ L x^4 := by nlinarith only [one_le_pow₀ (n := 3) hL',
        mul_le_mul_of_nonneg_right hL (pow_nonneg hL₀ 3)]
      _ ≤ _ := pow_le_pow_right₀ hL' (by decide)
  calc
    _ = (1 + (q.divisors.card : ℝ)^2 * L x) * A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost hA

theorem point_ker : ∀ᶠ x : ℕ in atTop, ∀ (a : ℤ) (q t : ℕ), 1 ≤ q → q ≤ x^10 →
    |ker (Z x) a q t| ≤ L x ^ 4 := by
  filter_upwards [tau_small, tendsto_L.eventually (eventually_ge_atTop 2)] with x hτ hL
  intro a q t hq hqx
  have hL' : 1 ≤ L x := by linarith
  have hqφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have ha (v : ℕ) : (∑ n ∈ ({t} : Finset ℕ), |hit a v n|) ≤ 1 := by
    rw [sum_singleton, hit]
    split <;> simp
  have hb (v : ℕ) (hv : v ∈ q.divisors) (_ : v ≤ Z x) :
      (v.totient : ℝ) / q.totient * (∑ n ∈ ({t} : Finset ℕ), |hit a v n|) ≤ 1 := by
    refine (mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _) ?_).trans (ha v)
    apply (div_le_one hqφ).mpr
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hq)
      (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hv))
  have h := sum_aux zero_le_one (ha q) hb
  rw [sum_singleton, mul_one] at h
  calc
    _ ≤ 1 + (q.divisors.card:ℝ)^2 := h
    _ ≤ 1 + L x^2 := by gcongr; exact hτ q hqx
    _ ≤ L x^3 := by nlinarith only [one_le_pow₀ (n := 2) hL',
      mul_le_mul_of_nonneg_right hL (sq_nonneg (L x))]
    _ ≤ _ := pow_le_pow_right₀ hL' (by decide)

end TDAP.Mesh
