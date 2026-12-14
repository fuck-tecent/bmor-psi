import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTRegular
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ManyCorr

/-! Uniform progression estimates at the sieve level. The product of
the levels and all boundary terms are measured in powers of the same
auxiliary scale. -/

namespace ShortAP
open Filter Finset FixedCluster

private theorem crt_scale {X : ℕ} (hL : 1 ≤ L X) (hS : 1 ≤ scale X) :
    scale X ^ 998 ≤ Z X := by
  have hw : (W X : ℝ) ≤ scale X :=
    (wh_le_scale hL).trans (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (Nat.log_le_self 2 X)) (by norm_num))
  have hp : 0 < (W X : ℝ) := by exact_mod_cast wh_pos (L X)
  rw [Z, le_div_iff₀ hp]
  calc
    _ ≤ scale X ^ 998 * scale X := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = scale X ^ 999 := (pow_succ _ 998).symm
    _ ≤ scale X ^ 1000 := pow_le_pow_right₀ hS (by decide)
    _ = _ := scale_pow_full X

private theorem crt_boundary {X : ℕ} {ε : ℝ} (he : 0 < ε)
    (hL : 1 ≤ L X) (hS : 1 ≤ scale X) (hbudget : 2^33 ≤ ε * scale X)
    {ι : Type} [Fintype ι] (hk : Fintype.card ι ≤ 32) :
    let M := ∏ _i : ι, ⌊(X : ℝ)^(1/100000 : ℝ)⌋₊
    2^33 * (M : ℝ)^4 ≤ ε * Z X := by
  intro M
  have hx : 1 ≤ X := hL.trans (Nat.log_le_self 2 X)
  have hm : (M:ℝ) ≤ scale X ^ 32 := by
    dsimp only [M]
    rw [prod_const, card_univ, Nat.cast_pow]
    have hle : (↑⌊(X : ℝ)^(1/100000 : ℝ)⌋₊ : ℝ) ≤ scale X :=
      (Nat.floor_le (by positivity : 0 ≤ (X : ℝ)^(1/100000 : ℝ))).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num))
    exact (pow_le_pow_left₀ (by positivity) hle _).trans (pow_le_pow_right₀ hS hk)
  calc
    _ ≤ (ε * scale X) * ((scale X)^32)^4 := by gcongr
    _ = ε * ((scale X)^129) := by rw [mul_assoc, ← pow_mul, ← pow_succ']
    _ ≤ ε * (scale X)^998 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hS (by decide)) he.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (crt_scale hL hS) he.le

private theorem crt_payment {ε z E n : ℝ} (he : 0 < ε) (hn : 0 ≤ n) (hn' : n ≤ 10*z)
    (hE : E ≤ 1 + ε/(20 * 2^32)) :
    n * (2^32 * (E - 1)) ≤ ε / 2 * z := by
  calc
    _ ≤ n * (2^32 * (ε/(20 * 2^32))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hn
    _ ≤ (10*z) * (2^32 * (ε/(20 * 2^32))) :=
      mul_le_mul_of_nonneg_right hn' (by positivity)
    _ = _ := by ring

theorem eventually_regular {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X in atTop, ∀ {ν : ℤ → ℝ}, Sieve X ν → Regular X η ε ν := by
  obtain ⟨η, hη, hgood⟩ := corrEuler_good_roots
    (H := 3 * 2^32 * 2000000^32) (ε := ε/(20 * 2^32)) (by positivity) (by positivity)
  refine ⟨η, hη, ?_⟩
  have hdt : Tendsto (fun X => (D X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (cut_tendsto.comp euler_L_top)
  have he : 0 < ε / 2 := by positivity
  filter_upwards [hgood, hdt.eventually (eventually_ge_atTop 2000000),
    euler_L_top.eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually (eventually_ge_atTop (2^33 / (ε/2)))] with X hgood hD hL hS hB
  intro ν hν ι _ hk r hr rev c hc J hJ
  obtain ⟨⟨l, u, b, rfl⟩, hJ⟩ := hJ
  let Y := ⌊(X:ℝ)^(1/100000 : ℝ)⌋₊
  have hy : 1 ≤ Y := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (hL.trans (Nat.log_le_self 2 X))) (by norm_num))
  obtain ⟨V, hV, hE⟩ := hgood hk r hr (∏ _i : ι, Y)
  have hp (i : ι) : Poly (D X) Y {r i} 2000000 0
      (fun x => ν (if rev i then r i - x else x - r i)) := by
    cases h : rev i
    · exact poly_sub_right hν.1 (r i)
    · exact poly_sub_left hν.1 (r i)
  have hv : ∀ i j, i ≠ j → ∀ a ∈ ({r i} : Finset ℤ), ∀ b ∈ ({r j} : Finset ℤ),
      (a - b).natAbs ∣ V := by
    simpa only [mem_singleton, forall_eq] using hV
  have hcorr := corr32 (L := l) (U := u) (b := b) (Z := fun _ => Y)
    hk (fun _ => hy) (by norm_num : (1:ℝ) ≤ 2000000) hD hc hp hv
  refine hcorr.trans ?_
  have hbound := crt_boundary he hL hS ((div_le_iff₀' he).mp hB) hk
  have hpay := crt_payment hε (Nat.cast_nonneg _) hJ hE
  exact (add_le_add hpay hbound).trans_eq (by rw [← add_mul, add_halves])

end ShortAP
