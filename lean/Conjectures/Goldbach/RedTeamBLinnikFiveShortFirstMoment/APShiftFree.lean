import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APDefs

/-! Adapted from GBLin's BlueLinnikSubpowerTripleVariance.ShiftedForms
(ShiftSumFree), allowing an additional congruence in the first variable. -/

noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
namespace Five.AP

theorem err_vanish (M s : ℕ) (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (q v : ℕ)
    (hg : ¬ (q.gcd v : ℤ) ∣ h) : err M s w X h q v = 0 := by
  have hnone (n : ℤ) : ¬ ((q:ℤ) ∣ n ∧ (v:ℤ) ∣ n+h) := by
    rintro ⟨h₁,h₂⟩
    have hn : (q.gcd v : ℤ) ∣ n :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_left q v) h₁
    have hnh : (q.gcd v : ℤ) ∣ n+h :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_right q v) h₂
    exact hg (by simpa using dvd_sub hnh hn)
  simp [err, actual, ← and_assoc, hnone, density, hg]

private theorem small_nat {X n : ℕ} (hX : 1 ≤ X) {e : ℝ} (he : e ≤ 1)
    (h : (n:ℝ) ≤ (X:ℝ)^e) : n ≤ X := by
  have hh := h.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ X by exact_mod_cast hX) he)
  rw [Real.rpow_one] at hh
  exact_mod_cast hh

private theorem div_band {u v n : ℕ} (hu : u ≤ 2*(n/v)) : u*v ≤ 2*n := by
  calc
    _ ≤ 2*(n/v)*v := Nat.mul_le_mul_right _ hu
    _ = 2*(v*(n/v)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le n v)

private theorem band_area {R U V t g X : ℕ} (ht : t ∣ g)
    (hu : U ≤ 2*(R/(g/t))) (hv : V ≤ 2*(R/t)) (hR : (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ)) :
    (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) := by
  have h : U*V*g ≤ 4*R^2 := by
    calc
      _ = U*V*(g/t*t) := by rw [Nat.div_mul_cancel ht]
      _ = U*(g/t)*(V*t) := by ring
      _ ≤ (2*R)*(2*R) := Nat.mul_le_mul (div_band hu) (div_band hv)
      _ = _ := by ring
  calc
    _ ≤ 4*(R:ℝ)^2 := by exact_mod_cast h
    _ ≤ 4*((X:ℝ)^(0.2857:ℝ))^2 := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (0.2857:ℝ)*((2:ℕ):ℝ) = 0.5714 by norm_num]

private theorem log_loss :
    ∀ᶠ X : ℕ in atTop, ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.000002)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually_ge_atTop 1,
    hh.eventually_lt_const zero_lt_one] with X hX hlog hlim
  simp only [Function.comp_apply, Real.rpow_natCast] at hlim
  have hu : Real.log X ^ 3 ≤ (X:ℝ)^(0.000002:ℝ) :=
    ((div_lt_one (by positivity)).mp hlim).le
  have hb : (2:ℝ)^Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hp := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hp
  have hn : (Nat.log 2 X:ℝ)+2 ≤ 4*Real.log X := by
    have hm := mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 X))
    change 1 ≤ Real.log X at hlog
    linarith only [hp,hm,hlog]
  calc
    _ ≤ (4*Real.log X)^3 := pow_le_pow_left₀ (by positivity) hn _
    _ = 64*Real.log X^3 := by ring
    _ ≤ _ := by gcongr

private theorem exponent_cost {X n : ℕ} {C D : ℝ} (hX : 1 ≤ X) (hC : 0 < C) (hD : 0 < D)
    (ht : (n:ℝ) ≤ D*(X:ℝ)^(0.000001:ℝ))
    (hl : ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ)) :
    (n:ℝ)^2 * (((Nat.log 2 X : ℝ)+2)^3 * (C * (X:ℝ)^(0.999986:ℝ))) ≤
      D^2 * 64 * C * (X:ℝ)^(0.99999:ℝ) := by
  have hx : (0:ℝ) < X := by positivity
  calc
    _ ≤ (D*(X:ℝ)^(0.000001:ℝ))^2 * (64*(X:ℝ)^(0.000002:ℝ) * (C*(X:ℝ)^(0.999986:ℝ))) := by
      gcongr
    _ = D^2 * 64 * C * (((X:ℝ)^(0.000001:ℝ))^2 * (X:ℝ)^(0.000002:ℝ) *
      (X:ℝ)^(0.999986:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
        show (0.000001:ℝ)*((2:ℕ):ℝ)+0.000002+0.999986 = 0.99999 by norm_num]

theorem unrestricted_of_boxed (M s : ℕ) (hM : 1 ≤ M)
    (w : 𝓢(ℝ, ℂ))
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {g Q V U : ℕ},
          h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) → (g:ℤ) ∣ h →
          1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U →
          (Q:ℝ)*g*M ≤ 2*(X:ℝ)^(0.5714:ℝ) →
          (V:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
          (U:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
          (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
          Blocked (err M s w X h) g Q V U (C * (X:ℝ)^(0.999986:ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ)*M ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      TotalBound (err M s w X h) L R (C * (X:ℝ)^(0.99999:ℝ)) := by
  obtain ⟨C,hC,hbox⟩ := h
  obtain ⟨D,hD,hd⟩ := InverseCompletion.farey_divisors_card_le_rpow 0.000001 (by norm_num)
  have hD0 : 0 < D := by linarith
  refine ⟨D^2*64*C, by positivity, ?_⟩
  filter_upwards [hbox,log_loss,eventually_ge_atTop 1] with X he hlog hX
  intro h L R hh hh' hL hR
  have hL' : (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) :=
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hM : 1 ≤ (M:ℝ))).trans hL
  have hl := small_nat hX (by norm_num : (0.5714:ℝ) ≤ 1) hL'
  have hr := small_nat hX (by norm_num : (0.2857:ℝ) ≤ 1) hR
  have hhx := small_nat hX (by norm_num : (0.281:ℝ) ≤ 1) hh'
  have hv : (h.natAbs.divisors.card:ℝ) ≤ D*(X:ℝ)^(0.000001:ℝ) := by
    refine (hd h.natAbs (Int.natAbs_pos.mpr hh)).trans ?_
    gcongr
  have hc := exponent_cost hX hC hD0 hv hlog
  intro α β γ hα hβ hγ
  refine le_trans ?_ hc
  refine gcd_cut (F := err M s w X h) (L := L) (R := R) hh (by positivity)
    (fun q v _ _ => err_vanish M s w X h q v) ?_ α β γ hα hβ hγ
  intro g hg t ht
  have hgh : (g:ℤ) ∣ h := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_divisors hg)
  refine dyadic_cut ((Nat.div_le_self ..).trans hl) ((Nat.div_le_self ..).trans hr)
    ((Nat.div_le_self ..).trans hr) (by positivity) ?_
  intro Q V U hQ hV hU hq hv hu
  refine he hh hh' hgh (Nat.pos_of_mem_divisors hg) hQ hV hU ?_ ?_ ?_
    (band_area (Nat.dvd_of_mem_divisors ht) hu hv hR)
  · have hq' : (Q:ℝ)*g ≤ 2*(L:ℝ) := by exact_mod_cast div_band hq
    refine (mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg M)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (by norm_num)
  · have hv' : (V:ℝ) ≤ 2*(R:ℝ) := by
      exact_mod_cast hv.trans (Nat.mul_le_mul_left 2 (Nat.div_le_self R _))
    exact hv'.trans (by gcongr)
  · have hu' : (U:ℝ) ≤ 2*(R:ℝ) := by
      exact_mod_cast hu.trans (Nat.mul_le_mul_left 2 (Nat.div_le_self R _))
    exact hu'.trans (by gcongr)

end Five.AP
