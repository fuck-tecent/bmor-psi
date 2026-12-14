import Mathlib

open Finset ArithmeticFunction

private lemma proxy_phi {g : ℕ} (hg : g ≠ 0) :
    (∑ e ∈ g.divisors, (moebius (g/e) : ℝ) * e) = g.totient := by
  have hx := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (n.totient:ℝ)) (g := fun n => (n:ℝ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n) g (Nat.pos_of_ne_zero hg)
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (moebius i : ℝ) * j)] at hx
  exact hx

theorem Conjectures.TwinPrimes.SquarefreeRamanujanProxyOnIntegerQuotients : (by
  classical
  exact
    let c := fun d v : ℕ => ∑ e ∈ (Nat.gcd d v).divisors, (e:ℝ) * (ArithmeticFunction.moebius (d/e) : ℝ)
    let R := fun Z v : ℕ => ∑ d ∈ Finset.Icc 1 Z, (ArithmeticFunction.moebius d : ℝ) * c d v / (Nat.totient d : ℝ)

    ∀ Z v : ℕ, 0 < v →
      R Z v = (∑ d ∈ Finset.Icc 1 Z, if Squarefree d then
        (ArithmeticFunction.moebius (Nat.gcd d v) : ℝ) / (Nat.totient (d / Nat.gcd d v) : ℝ) else 0) ∧
      |R Z v| ≤ (Z:ℝ)) := by
  classical
  intro c R Z v hv
  have hterm (d : ℕ) (hd : d ∈ Icc 1 Z) :
      (moebius d : ℝ) * c d v / (d.totient : ℝ) =
      if Squarefree d then (moebius (d.gcd v) : ℝ) / ((d / d.gcd v).totient : ℝ) else 0 := by
    by_cases h : Squarefree d
    · rw [ite_eq_left h]
      let g := d.gcd v
      let t := d / g
      have hgd : g ∣ d := Nat.gcd_dvd_left d v
      have he : g*t = d := Nat.mul_div_cancel' hgd
      have sf : Squarefree (g*t) := by rw [he]; exact h
      have co := Nat.coprime_of_squarefree_mul sf
      have hh : c d v = (moebius t : ℝ) * (g.totient : ℝ) := by
        change (∑ e ∈ g.divisors, (e:ℝ) * (moebius (d/e) : ℝ)) = _
        rw [← proxy_phi sf.of_mul_left.ne_zero, mul_sum]
        refine sum_congr rfl fun e he' => ?_
        have hdiv := (Nat.mem_divisors.mp he').1
        have fac : d/e = (g/e)*t := by
          rw [← he, Nat.mul_div_right_comm hdiv]
        have hco := co.of_dvd_left (Nat.div_dvd_of_dvd hdiv)
        rw [fac, isMultiplicative_moebius.map_mul_of_coprime hco, Int.cast_mul]
        ring
      have hsq : (moebius t : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree sf.of_mul_right
      have hphi : (g.totient:ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero sf.of_mul_left.ne_zero)).ne'
      have em : moebius d = moebius g * moebius t := by
        rw [← he, isMultiplicative_moebius.map_mul_of_coprime co]
      have ep : d.totient = g.totient * t.totient := by rw [← he, Nat.totient_mul co]
      rw [hh, em, ep, Int.cast_mul, Nat.cast_mul]
      change _ = (moebius g : ℝ) / (t.totient:ℝ)
      rw [show (moebius g : ℝ)*moebius t*(moebius t*g.totient) =
          (moebius g : ℝ)*g.totient by
            linear_combination (moebius g : ℝ)*g.totient*hsq]
      rw [mul_comm (g.totient:ℝ), mul_div_mul_right _ _ hphi]
    · rw [ite_eq_right h, moebius_eq_zero_of_not_squarefree h]
      simp
  have eq := sum_congr (s₁ := Icc 1 Z) rfl hterm
  refine ⟨eq, ?_⟩
  unfold R
  rw [eq]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ Icc 1 Z, (1:ℝ) := by
      apply sum_le_sum
      intro d hd
      split
      next h =>
        have hd0 : d ≠ 0 := (Nat.ne_of_gt (mem_Icc.mp hd).1)
        have hg := Nat.gcd_dvd_left d v
        have hpos : 0 < d / d.gcd v :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hg)
            (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd0))
        have ht : (1:ℝ) ≤ ((d / d.gcd v).totient:ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hpos
        rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < ((d / d.gcd v).totient:ℝ))]
        apply (div_le_one (by linarith)).mpr
        exact le_trans (by exact_mod_cast (abs_moebius_le_one (n := d.gcd v))) ht
      next => norm_num
    _ = _ := by simp [Nat.card_Icc]
