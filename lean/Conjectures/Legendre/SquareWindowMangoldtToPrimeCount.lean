import Mathlib
import Conjectures.Legendre.SquareWindowPrimePowerPollution

theorem Conjectures.Legendre.SquareWindowMangoldtToPrimeCount : (by
  classical
  exact
    ∀ c : ℝ, 0<c → ∃ n₀ : ℕ, 3≤n₀ ∧ ∀ n≥n₀,
      let I := Finset.Ioc (n^2) (n^2+2*n)
      c*(Real.log ((n : ℝ)+1))^2 ≤ (∑ m ∈ I, ArithmeticFunction.vonMangoldt m) →
      (c/4)*Real.log ((n : ℝ)+1) ≤ ((I.filter Nat.Prime).card : ℝ)) := by
  classical
  intro c hc
  obtain ⟨C,hC,pollution⟩ := Conjectures.Legendre.SquareWindowPrimePowerPollution
  have ht : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hb := ht.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < c/(2*C) by positivity))
  obtain ⟨n₀,hn₀⟩ := Filter.eventually_atTop.mp hb
  refine ⟨max 3 n₀,le_max_left ..,?_⟩
  intro n hn I hmass
  let L := Real.log ((n : ℝ)+1)
  have hnpos : 0 < n := (lt_of_lt_of_le (by decide : 0 < 3) ((le_max_left ..).trans hn))
  have hL : 0 < L := Real.log_pos (by linarith [show (0:ℝ)<n by exact_mod_cast hnpos])
  have hlog : C*Real.log L ≤ c/2*L := by
    have h := hn₀ n ((le_max_right ..).trans hn)
    change ‖Real.log L‖ ≤ c/(2*C)*‖L‖ at h
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hL] at h
    have h' := (le_abs_self _).trans h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h'
    linarith
  have hn3 : 3 ≤ n := (le_max_left ..).trans hn
  have hbad := (pollution n hn3).trans (show C*L*Real.log L ≤ c/2*L^2 by
    nlinarith only [mul_le_mul_of_nonneg_right hlog hL.le])
  have hgood : (∑ m ∈ I.filter Nat.Prime, ArithmeticFunction.vonMangoldt m) ≤
      ((I.filter Nat.Prime).card : ℝ)*(2*L) := by
    calc
      _ ≤ ∑ _m ∈ I.filter Nat.Prime, 2*L := by
        apply Finset.sum_le_sum
        intro m hm
        obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hm
        have hle : (m : ℝ) ≤ ((n : ℝ)+1)^2 := by
          have hnat := (Finset.mem_Ioc.mp hI).2
          exact_mod_cast (show m ≤ (n+1)^2 by nlinarith [hnat])
        calc
          _ ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (((n : ℝ)+1)^2) := Real.log_le_log (by exact_mod_cast hp.pos) hle
          _ = 2*L := by rw [Real.log_pow]; norm_num [L]
      _ = _ := by simp
  rw [← Finset.sum_filter_add_sum_filter_not I Nat.Prime] at hmass
  apply (le_of_mul_le_mul_right ?_ hL)
  change (c/4*L)*L ≤ _*L
  change c*L^2 ≤ _ at hmass
  change (∑ m ∈ I.filter (fun m => ¬m.Prime), ArithmeticFunction.vonMangoldt m) ≤ _ at hbad
  linarith only [hbad,hgood,hmass]
