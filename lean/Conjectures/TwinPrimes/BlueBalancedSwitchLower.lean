import Mathlib
import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper

section PartPrice

open Real Finset Filter ChenCore TwinSwitch.Sieve TwinSwitch.Finish

namespace TwinSwitch.OrdinaryBand

private theorem charge_bound (i : Fin 160) : charge i ≤ 1/1000 := by
  unfold charge
  split
  · rename_i hi
    have hu : (i.val : ℝ) ≤ 79 := by exact_mod_cast Nat.le_of_lt_succ hi
    have hl : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hs : 107/1000 ≤ stop i := by
      simp only [stop, base, binLo, binHi, upgrade, ite_eq_left hi]
      linarith
    have ht : Sieve.theta i ≤ 59/100 := by
      simp only [Sieve.theta, base, binLo, upgrade, ite_eq_left hi]
      linarith
    have hg : max 0 (Sieve.theta i - 5 * stop i) ≤ 55/1000 := by
      apply max_le <;> linarith
    have hpos : 0 < stop i := by linarith
    calc
      _ ≤ (59/100:ℝ) * (55/1000)^4 / (480*(107/1000)^5) := by gcongr
      _ ≤ _ := by norm_num
  · norm_num

theorem coef_bound (i : Fin 160) : coef i (1/100000) ≤ 348/100 := by
  have h := bin_geometry i
  have hu : 0 ≤ upgrade i := by
    rcases lt_or_ge i.val 80 with h₀|h₀
    · exact (h.upgrade_pos h₀).le
    · exact le_of_eq (h.upgrade_eq_zero h₀).symm
  have ht : 579/1000 ≤ Sieve.theta i := by
    unfold Sieve.theta base
    linarith [h.lo_ge]
  have hr : rate i ≤ (4 / (579/1000)) * (1+1/1000) := by
    have hc := charge_bound i
    have hp := h.theta_pos
    have hc0 := h.charge_nonneg
    unfold rate
    gcongr
  unfold coef ratio
  norm_num at hr ⊢
  linarith only [hr]

theorem numeric (i : Fin 160) :
    ((1 + 1/10^7) * ((binHi i + 1/10^8) / binLo i) - 1) * (1-binHi i)⁻¹ ≤
      1012 / 10^6 := by
  have h := bin_geometry i
  have ha : 0 < binLo i := by linarith [h.lo_ge]
  have hb : 0 < 1 - binHi i := by linarith [h.hi_le]
  have hd : 2473/10000 ≤ binLo i * (1-binHi i) := by
    have hu : binLo i ≤ 49/100 := h.lo_lt_hi.le.trans h.hi_le
    unfold binHi
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.lo_ge) (sub_nonneg.mpr hu), h.lo_ge]
  rw [← div_eq_mul_inv, div_le_iff₀ hb, sub_le_iff_le_add, ← mul_div_assoc,
    div_le_iff₀ ha]
  have hgap : binHi i = binLo i + 1/4000 := rfl
  nlinarith only [hd, h.hi_le, hgap]

end TwinSwitch.OrdinaryBand

end PartPrice

section PartWindow

open Real Finset Filter ChenCore TwinSwitch.Sieve TwinSwitch.Finish

namespace TwinSwitch.OrdinaryBand

private theorem window_mass (i : Fin 160) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, Short X i p) →
      (∑ p ∈ S, TwinSwitch.Finish.mass X p) ≤ 1012 / 10^6 := by
  have hg := bin_geometry i
  have ha : 0 < binLo i := by linarith [hg.lo_ge]
  have hb : 0 < 1 - binHi i := by linarith [hg.hi_le]
  filter_upwards [thresholds (η := 1/100000) (by norm_num) (by norm_num),
    Cost.large_condition ha (by norm_num : (0:ℝ)<1/10^7)] with X hX hP
  intro S hS
  let w := (X:ℝ) ^ binLo i
  let z := (X:ℝ) ^ (binHi i + 1/10^8)
  have hx := hX.1
  have hx₀ : (0:ℝ) < X := by linarith
  have hl := Real.log_pos hx
  have hw : 1 < w := Real.one_lt_rpow hx ha
  have hwz : w ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [hg.lo_lt_hi])
  have hspec (p : ℕ) (hp : p ∈ S) : 2 < p ∧ w ≤ (p:ℝ) ∧ (p:ℝ) < z := by
    have hs := hS p hp
    have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hs.1.pos
    have hw' : w ≤ (p:ℝ) := by
      rw [← Real.log_le_log_iff (by unfold w; positivity) hp₀]
      unfold w
      rw [Real.log_rpow hx₀]
      exact hs.2.1
    have hz' : (p:ℝ) < z := by
      rw [← Real.log_lt_log_iff hp₀ (by unfold z; positivity)]
      unfold z
      rw [Real.log_rpow hx₀]
      linarith only [hl,hs.2.2]
    have hp' : 101 ≤ (p:ℝ) := by
      refine (Real.log_le_log_iff (by norm_num) hp₀).mp ?_
      exact hX.2.1.trans ((mul_le_mul_of_nonneg_right hg.lo_ge hl.le).trans hs.2.1)
    have hp'' : 101 ≤ p := by exact_mod_cast hp'
    exact ⟨by omega,hw',hz'⟩
  have hs : 1 + ∑ p ∈ S, chenG p ≤ (1+1/10^7) * (Real.log z / Real.log w) := by
    apply Cost.sum_bound (hP z) hw hwz
    intro p hp
    obtain ⟨hp₂,hlo,hhi⟩ := hspec p hp
    have hd : ¬ p ∣ 2*1 := by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2*1) hd
      omega
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hhi),
      (hS p hp).1,hp₂,hd⟩,hlo⟩,hlo,hhi⟩
  have hz : Real.log z / Real.log w = (binHi i + 1/10^8) / binLo i := by
    unfold z w
    rw [Real.log_rpow hx₀, Real.log_rpow hx₀, mul_div_mul_right _ _ hl.ne']
  rw [hz] at hs
  refine le_trans ?_ (numeric i)
  calc
    _ ≤ ∑ p ∈ S, chenG p * (1-binHi i)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have hp₂ := (hspec p hp).1
      have hp₂' : (2:ℝ) < p := by exact_mod_cast hp₂
      have hlo : (1:ℝ) < p := by linarith
      have hhi : Real.log p / Real.log X ≤ binHi i := (div_le_iff₀ hl).mpr (hS p hp).2.2
      unfold TwinSwitch.Finish.mass TwinSwitch.Finish.kernel chenG
      rw [ite_eq_left hp₂, one_div]
      have hh : 0 < 1 - Real.log p / Real.log X := by linarith
      exact mul_le_mul (inv_anti₀ (by linarith : (0:ℝ)<p-1) (by linarith))
        (inv_anti₀ hb (by linarith)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith only [hs]

theorem window_card (h : RectUpper) (i : Fin 160) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, Short X i z.1 ∧ Pair X z) →
      (T.card : ℝ) ≤ 353/100000 * scale X + (steps X (1/100000) : ℝ) * (3 * err X) := by
  have he : (0:ℝ) < 1/100000 := by norm_num
  have he' : (1:ℝ)/100000 ≤ 1/100 := by norm_num
  filter_upwards [thresholds he he', rect_at h i he, window_mass i] with X hX hr hw
  intro T ht
  have hu : (∑ p ∈ T.image Prod.fst, TwinSwitch.Finish.mass X p) ≤ 1012 / 10^6 := by
    refine hw _ ?_
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (ht z hz).1
  refine (many_cells he he' hX hr T ht).trans ?_
  refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (scale_pos hX.1).le) _
  exact (mul_le_mul_of_nonneg_left hu (coef_pos i he he').le).trans
    ((mul_le_mul_of_nonneg_right (coef_bound i) (by norm_num : (0:ℝ) ≤ 1012/10^6)).trans (by norm_num))

end TwinSwitch.OrdinaryBand

end PartWindow

section PartTotal

open Real Finset Filter ChenCore TwinSwitch.Sieve TwinSwitch.Finish

namespace TwinSwitch.OrdinaryBand

/-- Any consecutive block of 80 mesh intervals, including both endpoints. -/
private def slot (k : ℕ) (hk : k ≤ 80) (j : Fin 80) : Fin 160 :=
  ⟨k + j.val, by omega⟩

private theorem cover (k : ℕ) (hk : k ≤ 80) {x : ℝ}
    (hx : 9/20 + k/4000 ≤ x) (hx' : x ≤ 47/100 + k/4000) :
    ∃ j : Fin 80, binLo (slot k hk j) ≤ x ∧ x ≤ binHi (slot k hk j) := by
  let n := ⌊4000*(x - 9/20) - k⌋₊
  have hn : (n : ℝ) ≤ 4000*(x - 9/20) - k := Nat.floor_le (by linarith)
  by_cases h : n < 80
  · have hm : 4000*(x-9/20) - k < (n : ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨⟨n,h⟩, ?_, ?_⟩ <;> simp only [binHi, binLo, slot, Nat.cast_add] <;> linarith
  · have h' : (80 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_lt h
    refine ⟨⟨79,by decide⟩, ?_, ?_⟩ <;> norm_num [binHi, binLo, slot] <;> linarith

set_option maxRecDepth 4000 in
theorem half_count (h : RectUpper) (k : ℕ) (hk : k ≤ 80) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, z.1.Prime ∧ (9/20 + k/4000) * log X ≤ log z.1 ∧
        log z.1 ≤ (47/100 + k/4000) * log X ∧ Pair X z) →
      (T.card : ℝ) ≤ 28241/100000 * scale X := by
  classical
  have hu := eventually_all.mpr fun i => window_card h i
  have he : (0:ℝ) < 1/100000 := by norm_num
  filter_upwards [hu, overhead he, eventually_ge_atTop 2] with X hX herr h₂
  intro T hT
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlx := log_pos hx
  let U := fun j : Fin 80 => T.filter (fun z => Short X (slot k hk j) z.1)
  have hc : T ⊆ univ.biUnion U := by
    intro z hz
    obtain ⟨hp,hlo,hhi,_⟩ := hT z hz
    obtain ⟨j,hi,hi'⟩ := cover k hk ((le_div_iff₀ hlx).mpr hlo) ((div_le_iff₀ hlx).mpr hhi)
    exact mem_biUnion.mpr ⟨j,mem_univ j,mem_filter.mpr
      ⟨hz,hp,(le_div_iff₀ hlx).mp hi,(div_le_iff₀ hlx).mp hi'⟩⟩
  have hsub : (T.card : ℝ) ≤ ∑ j, ((U j).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hc).trans card_biUnion_le)
  calc
    _ ≤ ∑ _j : Fin 80, (353/100000 * scale X + (steps X (1/100000) : ℝ) * (3 * err X)) := by
      refine hsub.trans (Finset.sum_le_sum (fun j _ => hX (slot k hk j) (U j) ?_))
      intro z hz
      obtain ⟨hz,hi⟩ := mem_filter.mp hz
      exact ⟨hi,(hT _ hz).2.2.2⟩
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat]
      linarith only [scale_pos hx, herr]

end TwinSwitch.OrdinaryBand

end PartTotal

open Real Filter Finset TwinSwitch.Finish ChenCore

set_option maxRecDepth 4000 in
theorem Conjectures.TwinPrimes.BlueBalancedSwitchLower : (by
  classical
  exact
    let C₂ : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then 1 - 1 / ((l.1 : ℝ) - 1)^2 else 1
    let M := fun X : ℕ => 2 * C₂ * (X : ℝ) / (Real.log (X : ℝ))^2
    let pairs := fun X : ℕ => ((Finset.range (X+1)).product (Finset.range (X+1))).filter fun rq =>
      let r := rq.1
      let q := rq.2
      r.Prime ∧ q.Prime ∧ r<q ∧ (r*q-2).Prime ∧
        X<2*(r*q) ∧ r*q≤X ∧ X^9≤r^20 ∧ r^100≤X^49
    ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, 3≤X₀ ∧ ∀ X≥X₀,
      (((pairs X).filter (fun rq => rq.1^100 < X^47)).card : ℝ) ≤ ((71 : ℝ)/250+ε)*M X/2) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp
    (TwinSwitch.OrdinaryBand.half_count TwinSwitch.Sieve.rectUpper 0 (by decide))
  refine ⟨max X₀ 3, le_max_right _ _, ?_⟩
  intro X hX
  have hx : (1 : ℝ) < X := by
    exact_mod_cast (show 1 < X by omega)
  have hx' : (0 : ℝ) < X := by linarith
  have hs := scale_pos hx
  refine le_trans (hX₀ X (by omega) _ ?_) ?_
  · intro z hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨_,hz⟩ := mem_filter.mp hz
    obtain ⟨hr,hq,_,hprime,hl,hu,ha,_⟩ := hz
    have hr' : (0 : ℝ) < z.1 := Nat.cast_pos.mpr hr.pos
    have h₁ := log_le_log (pow_pos hx' 9)
      (show (X : ℝ)^9 ≤ (z.1 : ℝ)^20 by exact_mod_cast ha)
    have h₂ := log_lt_log (pow_pos hr' 100)
      (show (z.1 : ℝ)^100 < (X : ℝ)^47 by exact_mod_cast hb)
    simp only [log_pow, Nat.cast_ofNat] at h₁ h₂
    simp only [Nat.cast_zero, zero_div, add_zero]
    exact ⟨hr,by linarith only [h₁],by linarith only [h₂],hq,hprime,hl,hu⟩
  · change 28241/100000 * scale X ≤ (71/250 + ε) * (2*twinConst*X/(log X)^2) / 2
    rw [show (71/250 + ε) * (2*twinConst*X/(log X)^2) / 2 =
      (71/250 + ε) * scale X by unfold scale; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) hs.le
