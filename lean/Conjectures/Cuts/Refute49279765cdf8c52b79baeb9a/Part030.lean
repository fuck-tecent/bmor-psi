import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part022
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part029

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open Filter

noncomputable def strictPrimeUniformityCutoff (X : ℕ) : ℕ :=
  ⌈Real.exp (Real.log (X : ℝ) ^ (1 / 10 : ℝ))⌉₊ - 1

theorem strictPrimeUniformityCutoff_le (X : ℕ) :
    strictPrimeUniformityCutoff X ≤ primeUniformityCutoff X := by
  unfold strictPrimeUniformityCutoff primeUniformityCutoff
  have h := Nat.ceil_le_floor_add_one (Real.exp (Real.log (X : ℝ) ^ (1 / 10 : ℝ)))
  omega

theorem strictPrimeUniformityCutoff_cases (X : ℕ) :
    strictPrimeUniformityCutoff X = primeUniformityCutoff X ∨
      (strictPrimeUniformityCutoff X = primeUniformityCutoff X - 1 ∧
        (primeUniformityCutoff X : ℝ) = Real.exp (Real.log (X : ℝ) ^ (1 / 10 : ℝ))) := by
  let T := Real.exp (Real.log (X : ℝ) ^ (1 / 10 : ℝ))
  let Q := primeUniformityCutoff X
  have hQ : (Q : ℝ) ≤ T := Nat.floor_le (Real.exp_pos _).le
  by_cases he : (Q : ℝ) = T
  · right
    refine ⟨?_, he⟩
    change ⌈T⌉₊ - 1 = Q - 1
    rw [← he, Nat.ceil_natCast]
  · left
    change ⌈T⌉₊ - 1 = Q
    have hceil : ⌈T⌉₊ = Q + 1 := by
      apply (Nat.ceil_eq_iff (by omega : Q + 1 ≠ 0)).mpr
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      exact ⟨lt_of_le_of_ne hQ he, (Nat.lt_floor_add_one T).le⟩
    omega

theorem eventually_abs_cramerWeight_le_log_pow :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
      ∀ Q : ℕ, Q ≤ primeUniformityCutoff X → ∀ n : ℤ,
        |cramerWeight Q n| ≤ B * Real.log (X : ℝ) ^ (8 : ℕ) := by
  let B := Real.exp 5 * (2 * (1 / Real.log 2 + 1)) ^ (8 : ℕ)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1] with X hX
  intro Q hQ n
  let L := Real.log (X : ℝ)
  let N := Nat.log 2 Q + 1
  have hQpow : Q ≤ (2 : ℕ) ^ N := (Nat.lt_pow_succ_log_self (by decide) Q).le
  have hN : (N : ℝ) ≤ (1 / Real.log 2 + 1) * L := by
    by_cases hQ₀ : Q = 0
    · simp only [N, hQ₀, Nat.log_zero_right, Nat.zero_add, Nat.cast_one]
      exact (by linarith [one_div_pos.mpr hlog₂] : (1 : ℝ) ≤ 1 / Real.log 2 + 1).trans
        (le_mul_of_one_le_right (by positivity) hX)
    · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ₀
      have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) :=
        by exact_mod_cast Nat.pow_log_le_self 2 hQ₀
      have hlQ := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlQ
      have hlogQ : Real.log (Q : ℝ) ≤ L := by
        have h₁ : (Q : ℝ) ≤ (primeUniformityCutoff X : ℝ) := by exact_mod_cast hQ
        have h₂ : (primeUniformityCutoff X : ℝ) ≤ Real.exp (L ^ (1 / 10 : ℝ)) :=
          Nat.floor_le (Real.exp_pos _).le
        have h₃ := Real.log_le_log (by exact_mod_cast hQpos) (h₁.trans h₂)
        rw [Real.log_exp] at h₃
        exact h₃.trans (by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hX (show (1 / 10 : ℝ) ≤ 1 by norm_num))
      have hnlog : (Nat.log 2 Q : ℝ) ≤ L / Real.log 2 :=
        (le_div_iff₀ hlog₂).mpr (hlQ.trans hlogQ)
      simp only [N, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ L / Real.log 2 + L := add_le_add hnlog hX
        _ = _ := by ring
  have hmax : max (N : ℝ) 1 ≤ (1 / Real.log 2 + 1) * L :=
    max_le hN ((by linarith [one_div_pos.mpr hlog₂] : (1 : ℝ) ≤ 1 / Real.log 2 + 1).trans
      (le_mul_of_one_le_right (by positivity) hX))
  calc
    _ ≤ Real.exp 5 * (2 * max (N : ℝ) 1) ^ (8 : ℕ) := abs_cramerWeight_le_poly_dyadic hQpow n
    _ ≤ Real.exp 5 * (2 * ((1 / Real.log 2 + 1) * L)) ^ (8 : ℕ) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmax (by norm_num)) _)
        (Real.exp_pos _).le
    _ = _ := by dsimp [B]; rw [← mul_assoc, mul_pow, mul_assoc]

end PrimeUniformity

end

section
namespace PrimeUniformity

open Filter

noncomputable def cramerCutoffDyadicIndex (X : ℕ) : ℕ :=
  Nat.log 2 (primeUniformityCutoff X) + 1

def cramerIntervalDyadicIndex (X : ℕ) : ℕ := Nat.log 2 X + 1

theorem cutoff_le_two_pow_cramerCutoffDyadicIndex (X : ℕ) :
    primeUniformityCutoff X ≤ 2 ^ cramerCutoffDyadicIndex X :=
  (Nat.lt_pow_succ_log_self (by decide) _).le

theorem interval_le_two_pow_cramerIntervalDyadicIndex (X : ℕ) :
    X ≤ 2 ^ cramerIntervalDyadicIndex X :=
  (Nat.lt_pow_succ_log_self (by decide) _).le

theorem two_pow_cramerIntervalDyadicIndex_le {X : ℕ} (hX : 0 < X) :
    2 ^ cramerIntervalDyadicIndex X ≤ 2 * X := by
  rw [cramerIntervalDyadicIndex, pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hX.ne')

private theorem exp_log_rpow_le_cutoff_dyadic_power (X : ℕ) :
    Real.exp (Real.log (X : ℝ) ^ (1 / 10 : ℝ)) ≤ (2 : ℝ) ^ cramerCutoffDyadicIndex X := by
  have hfloor : Real.exp (Real.log (X : ℝ) ^ (1 / 10 : ℝ)) <
      (primeUniformityCutoff X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : primeUniformityCutoff X + 1 ≤ 2 ^ cramerCutoffDyadicIndex X :=
    Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) _)
  exact hfloor.le.trans (by exact_mod_cast hpow)

theorem half_pow_cramerCutoffDyadicIndex_le (X : ℕ) :
    (1 / 2 : ℝ) ^ cramerCutoffDyadicIndex X ≤ Real.exp (-(Real.log (X : ℝ) ^ (1 / 10 : ℝ))) := by
  rw [div_pow, one_pow, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (exp_log_rpow_le_cutoff_dyadic_power X)

private theorem eventually_cramerCutoffDyadicIndex_ge (M : ℕ) :
    ∀ᶠ X : ℕ in atTop, M ≤ cramerCutoffDyadicIndex X := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun X : ℕ => Real.exp (Real.log (X : ℝ) ^ (1 / 10 : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ht
  filter_upwards [he.eventually_ge_atTop ((2 : ℝ) ^ M)] with X hX
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (hX.trans (exp_log_rpow_le_cutoff_dyadic_power X))

theorem eventually_cramerCutoffDyadicIndex_pow_four_le :
    ∀ᶠ X : ℕ in atTop, cramerCutoffDyadicIndex X ^ 4 ≤ cramerIntervalDyadicIndex X := by
  let C : ℝ := 1 / Real.log 2 + 1
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ (3 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp ht
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop 1,
    hlarge.eventually_ge_atTop (C ^ 4 * Real.log 2)] with X hX hL hscale
  let L := Real.log (X : ℝ)
  let T := L ^ (1 / 10 : ℝ)
  let Q := primeUniformityCutoff X
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hT : 1 ≤ T := Real.one_le_rpow hL (by norm_num)
  have hQpos : 0 < Q := by
    have hQ₁ : 1 ≤ Q := by
      dsimp [Q, primeUniformityCutoff]
      apply Nat.le_floor
      simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr (zero_le_one.trans hT)
    exact Nat.zero_lt_one.trans_le hQ₁
  have hQlog : Real.log (Q : ℝ) ≤ T := by
    have hQle : (Q : ℝ) ≤ Real.exp T := Nat.floor_le (Real.exp_pos _).le
    simpa only [Real.log_exp] using Real.log_le_log (by exact_mod_cast hQpos) hQle
  have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 hQpos.ne'
  have hbin := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hbin
  have hN : (cramerCutoffDyadicIndex X : ℝ) ≤ C * T := by
    change ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ C * T
    simp only [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ T / Real.log 2 + 1 := add_le_add ((le_div_iff₀ hlog₂).mpr (hbin.trans hQlog)) le_rfl
      _ ≤ T / Real.log 2 + T := add_le_add le_rfl hT
      _ = _ := by dsimp [C]; ring
  have hTfour : T ^ (4 : ℕ) = L ^ (2 / 5 : ℝ) := by
    dsimp only [T]
    rw [← Real.rpow_mul_natCast hLpos.le,
      show (1 / 10 : ℝ) * ((4 : ℕ) : ℝ) = 2 / 5 by norm_num]
  have hfour : (cramerCutoffDyadicIndex X : ℝ) ^ (4 : ℕ) * Real.log 2 ≤ L := by
    calc
      _ ≤ (C * T) ^ (4 : ℕ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _) hlog₂.le
      _ = (C ^ (4 : ℕ) * Real.log 2) * L ^ (2 / 5 : ℝ) := by rw [mul_pow, hTfour]; ring
      _ ≤ L ^ (3 / 5 : ℝ) * L ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hLpos.le _)
      _ = _ := by
        rw [← Real.rpow_add hLpos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one]
  have hxpos : 0 < (X : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le hX
  have hcast : (X : ℝ) ≤ (2 : ℝ) ^ cramerIntervalDyadicIndex X :=
    by exact_mod_cast interval_le_two_pow_cramerIntervalDyadicIndex X
  have hk := Real.log_le_log hxpos hcast
  rw [Real.log_pow] at hk
  exact_mod_cast le_of_mul_le_mul_right (hfour.trans hk) hlog₂

theorem eventually_cramerCutoff_dyadic_scale :
    ∀ᶠ X : ℕ in atTop,
      primeUniformityCutoff X ≤ 2 ^ cramerCutoffDyadicIndex X ∧
      X ≤ 2 ^ cramerIntervalDyadicIndex X ∧
      2 ^ cramerIntervalDyadicIndex X ≤ 2 * X ∧
      4000 ≤ cramerCutoffDyadicIndex X ∧
      cramerCutoffDyadicIndex X ^ 4 ≤ cramerIntervalDyadicIndex X ∧
      (1 / 2 : ℝ) ^ cramerCutoffDyadicIndex X ≤
        2 * Real.exp (-(Real.log (X : ℝ) ^ (1 / 10 : ℝ))) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_cramerCutoffDyadicIndex_ge 4000,
    eventually_cramerCutoffDyadicIndex_pow_four_le] with X hX hN hfour
  refine ⟨cutoff_le_two_pow_cramerCutoffDyadicIndex X, interval_le_two_pow_cramerIntervalDyadicIndex X,
    two_pow_cramerIntervalDyadicIndex_le (Nat.zero_lt_one.trans_le hX), hN, hfour, ?_⟩
  exact (half_pow_cramerCutoffDyadicIndex_le X).trans (by
    linarith [Real.exp_pos (-(Real.log (X : ℝ) ^ (1 / 10 : ℝ)))])

end PrimeUniformity

end

section
namespace PrimeUniformity

open Filter

structure SiegelCorrection where
  modulus : ℕ
  beta : ℝ
  character : ℤ → ℝ

noncomputable def siegelWeight (X : ℕ) (exception : Option SiegelCorrection) (n : ℤ) : ℝ :=
  cramerWeight (primeUniformityCutoff X) n *
    match exception with
    | none => 1
    | some e => 1 - (n : ℝ) ^ (e.beta - 1) * e.character n

@[simp] theorem siegelWeight_none (X : ℕ) (n : ℤ) :
    siegelWeight X none n = cramerWeight (primeUniformityCutoff X) n := by
  simp [siegelWeight]

theorem not_exceptional_of_uniform_log_gap {q : ℕ} {Q β c c₀ : ℝ}
    (hq : 0 < q) (hqQ : (q : ℝ) ≤ Q) (hQ : 1 < Q) (hβ : β < 1)
    (hc : c₀ ≤ c) (hgap : c ≤ (1 - β) * Real.log (q : ℝ)) :
    ¬ (1 - c₀ / Real.log Q < β) := by
  intro hnear
  have hlog : Real.log (q : ℝ) ≤ Real.log Q :=
    Real.log_le_log (by exact_mod_cast hq) hqQ
  have hlt : (1 - β) * Real.log Q < c₀ :=
    (lt_div_iff₀ (Real.log_pos hQ)).mp (by linarith)
  exact hlt.not_ge (hc.trans (hgap.trans (mul_le_mul_of_nonneg_left hlog (by linarith))))

theorem eventually_log_primeUniformityCutoff_ge :
    ∀ᶠ X : ℕ in atTop,
      Real.log (X : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ Real.log (primeUniformityCutoff X : ℝ) := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop 2] with X hT
  let t := Real.log (X : ℝ) ^ (1 / 10 : ℝ)
  have ht₂ : 2 ≤ t := hT
  have he₂ : 2 ≤ Real.exp t := by
    have he := Real.add_one_le_exp t
    linarith
  have hfloor : Real.exp t < (primeUniformityCutoff X : ℝ) + 1 :=
    Nat.lt_floor_add_one (Real.exp t)
  have hhalf : Real.exp t / 2 ≤ (primeUniformityCutoff X : ℝ) := by linarith
  have hlog := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hhalf
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hlog
  have hlog₂ : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  linarith

theorem intervalMomentBound_siegelCorrection (d A : ℕ)
    (exception : ℕ → Option SiegelCorrection) {Cs cs E : ℝ}
    (hCs : 0 < Cs) (hcs : 0 < cs) (hE : 0 < E)
    (hcorrection : ∀ᶠ X : ℕ in atTop, ∀ e : SiegelCorrection, exception X = some e →
      intervalCubeSum d.succ X (fun n =>
        siegelWeight X (exception X) n - cramerWeight (primeUniformityCutoff X) n) ≤
        (Cs / (e.modulus : ℝ) ^ cs) * intervalCubeSum d.succ X (fun _ => 1))
    (hclose : ∀ᶠ X : ℕ in atTop, ∀ e : SiegelCorrection, exception X = some e →
      1 - e.beta ≤ E / Real.log (primeUniformityCutoff X : ℝ))
    (hsiegel : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ e : SiegelCorrection, exception X = some e →
        0 < e.modulus ∧ D / (e.modulus : ℝ) ^ ε ≤ 1 - e.beta) :
    IntervalMomentBound d.succ A
      (fun X n => siegelWeight X (exception X) n - cramerWeight (primeUniformityCutoff X) n) := by
  let q (X : ℕ) := (exception X).map SiegelCorrection.modulus
  let gap (X : ℕ) : ℝ := (exception X).elim 0 (fun e => 1 - e.beta)
  have hgrowth : ExceptionalModulusGrowth q := by
    apply exceptionalModulusGrowth_of_gap_bounds q gap (E := 2 * E)
      (s := 1 / 10) (by positivity) (by norm_num)
    · have hlog : ∀ᶠ X : ℕ in atTop, 0 < Real.log (X : ℝ) := by
        filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
        exact Real.log_pos (by exact_mod_cast (show 1 < X from hX))
      filter_upwards [hclose, eventually_log_primeUniformityCutoff_ge, hlog] with X hβ hcut hlog
      intro m hm
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hm
      simp only [gap, he, Option.elim_some]
      refine (hβ e he).trans ?_
      rw [mul_comm (2 : ℝ), ← div_div_eq_mul_div]
      exact div_le_div_of_nonneg_left hE.le (by positivity) hcut
    · intro ε hε
      obtain ⟨D, hD, h⟩ := hsiegel ε hε
      refine ⟨D, hD, ?_⟩
      filter_upwards [h] with X hX
      intro m hm
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hm
      simpa only [gap, he, Option.elim_some] using hX e he
  apply IntervalMomentBound.of_modulus_power_saving (q := q) hCs hcs hgrowth _ A
  filter_upwards [hcorrection] with X hX
  cases he : exception X with
  | none =>
    simp only [he, siegelWeight_none, sub_self, q, Option.map_none, zero_mul]
    simp [intervalCubeSum, cubeProduct_eq_zero_of_vertex d.succ
      (intervalWeight X (fun _ => 0)) _ _ (fun _ => false) (by simp [intervalWeight])]
  | some e =>
    simpa only [q, he, Option.map_some] using hX e he

theorem gowersUniformityEstimate_of_siegel_bounds (d A : ℕ)
    (exception : ℕ → Option SiegelCorrection)
    {Cp cp Cs cs E : ℝ}
    (hCp : 0 < Cp) (hcp : 0 < cp) (hCs : 0 < Cs) (hcs : 0 < cs) (hE : 0 < E)
    (hprime : ∀ᶠ X : ℕ in atTop,
      intervalCubeSum d.succ X (fun n => primeWeight n - siegelWeight X (exception X) n) ≤
        (Cp * Real.exp (-(Real.log (X : ℝ) ^ cp))) * intervalCubeSum d.succ X (fun _ => 1))
    (hcorrection : ∀ᶠ X : ℕ in atTop, ∀ e : SiegelCorrection, exception X = some e →
      intervalCubeSum d.succ X (fun n =>
        siegelWeight X (exception X) n - cramerWeight (primeUniformityCutoff X) n) ≤
        (Cs / (e.modulus : ℝ) ^ cs) * intervalCubeSum d.succ X (fun _ => 1))
    (hclose : ∀ᶠ X : ℕ in atTop, ∀ e : SiegelCorrection, exception X = some e →
      1 - e.beta ≤ E / Real.log (primeUniformityCutoff X : ℝ))
    (hsiegel : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ e : SiegelCorrection, exception X = some e →
        0 < e.modulus ∧ D / (e.modulus : ℝ) ^ ε ≤ 1 - e.beta) :
    GowersUniformityEstimate d.succ A := by
  apply gowersUniformityEstimate_of_model_comparisons d A (fun X => siegelWeight X (exception X))
  · exact IntervalMomentBound.of_stretched_exponential hCp hcp hprime A
  · exact intervalMomentBound_siegelCorrection d A exception hCs hcs hE hcorrection hclose hsiegel

end PrimeUniformity

end
