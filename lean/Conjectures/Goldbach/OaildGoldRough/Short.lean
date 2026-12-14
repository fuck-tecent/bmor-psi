import Conjectures.Goldbach.OaildGoldRough.FI.SmallModuli

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, FouvryIwaniec1983GoldbachUpperBound34over9
and logtrusoul's Dyadic2kLitHighModulusGhClosure and Dyadic2kLitRiNarrowStripSieve.
The residue is L and the summation endpoint may be smaller. -/

noncomputable section
namespace OaildInterior
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus
def err (E H r : ℕ) : ℝ :=
  ((Finset.Ico 1 E).filter (fun n => Odd n ∧ n % r = H % r)).sum
    (fun n => ArithmeticFunction.vonMangoldt n) - (E : ℝ) / (Nat.totient r : ℝ)

theorem err_doubled_modulus {E H r : ℕ} (hE : Even E) (hH : Even H) (hr : Odd r) :
    err E H r =
      ((Finset.range (E + 1)).filter (fun n => n % (2 * r) = (H + r) % (2 * r))).sum
        (fun n => ArithmeticFunction.vonMangoldt n) - (E : ℝ) / ((2 * r).totient : ℝ) := by
  have hshift : H ≡ H + r [MOD r] := Nat.add_modEq_right.symm
  have ha : Odd (H + r) := hH.add_odd hr
  have hclasses (n : ℕ) : Odd n ∧ n % r = H % r ↔ n ≡ H + r [MOD 2 * r] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hr.coprime_two_left]
    constructor
    · rintro ⟨hn, hmod⟩
      refine ⟨?_, (show n ≡ H [MOD r] from hmod).trans hshift⟩
      unfold Nat.ModEq
      rw [Nat.odd_iff.mp hn, Nat.odd_iff.mp ha]
    · rintro ⟨hn, hmod⟩
      have hnmod : n % 2 = (H + r) % 2 := hn
      exact ⟨Nat.odd_iff.mpr (hnmod.trans (Nat.odd_iff.mp ha)), hmod.trans hshift.symm⟩
  have hsupport :
      (Finset.Ico 1 E).filter (fun n => Odd n ∧ n % r = H % r) =
        (Finset.range (E + 1)).filter (fun n => n % (2 * r) = (H + r) % (2 * r)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hnH⟩, h⟩
      exact ⟨hnH.trans (Nat.lt_succ_self E), (hclasses n).mp h⟩
    · rintro ⟨hnH, h⟩
      have hclass := (hclasses n).mpr h
      have hnodd := Nat.odd_iff.mp hclass.1
      have hHeven := Nat.even_iff.mp hE
      have hnpos : 1 ≤ n := by omega
      have hnlt : n < E := by omega
      exact ⟨⟨hnpos, hnlt⟩, hclass⟩
  simp only [err, hsupport, Nat.totient_two_mul_of_odd hr]


structure Edge where
  atN : ℕ → ℕ
  even : ∀ L, Even (atN L)
  le : ∀ L, atN L ≤ L
  big : ∀ L, 32 ≤ L → L ≤ 4 * atN L

def leftEnd : Edge := ⟨fun L => 2*(L/5), fun _ => even_two_mul _, by intro; omega, by intros; omega⟩
def rightEnd : Edge := ⟨fun L => 2*(3*L/10), fun _ => even_two_mul _, by intro; omega, by intros; omega⟩

lemma edge_ge : ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2^k ≤ 2*L →
    ∀ e : Edge, 2 ≤ e.atN L ∧ hbD k ≤ e.atN L := by
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1 - 14/25 : ℝ))).comp
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))
  filter_upwards [ht.eventually_ge_atTop 8, eventually_ge_atTop 6] with k hk hk' L hL e
  have h64 : 64 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk'
  have he := e.big L (by omega)
  let H : ℝ := (2^k:ℕ)
  have hH : 0 < H := by unfold H; positivity
  have hd : (hbD k:ℝ) ≤ H^(14/25:ℝ) := Nat.floor_le (by positivity)
  have h8 : 8 * hbD k ≤ 2^k := by
    have hle : (8:ℝ) * hbD k ≤ H := calc
      _ ≤ H^(1 - 14/25:ℝ) * H^(14/25:ℝ) := mul_le_mul hk hd (by positivity) (by positivity)
      _ = H := by rw [← Real.rpow_add hH, sub_add_cancel, Real.rpow_one]
    unfold H at hle
    exact_mod_cast hle
  omega

private theorem grh_even_progression (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H L d E : ℕ}, 2 ≤ E → E ≤ H → Even E → Even L → 0 < d → Odd d →
      Nat.Coprime L d → d ≤ H →
      |err E L d| ≤ C * Real.sqrt H * (Real.log H)^2 := by
  obtain ⟨A, hA, hrow⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨16 * A, by positivity, ?_⟩
  intro H L d E hL hLH heE he hd ho hc hdH
  rw [err_doubled_modulus heE he ho]
  apply (hrow (2 * d) (L + d) E (by positivity) (coprime_doubled_modulus he ho hc) hL).trans
  have hH' : 2 ≤ (H : ℝ) := by exact_mod_cast hL.trans hLH
  have hL' : 2 ≤ (E : ℝ) := by exact_mod_cast hL
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdH' : (d : ℝ) ≤ H := by exact_mod_cast hdH
  have hLH' : (E : ℝ) ≤ H := by exact_mod_cast hLH
  have hlog : Real.log (2 * ((2 * d : ℕ) : ℝ) * E) ≤ 4 * Real.log H := by
    rw [← show Real.log ((H : ℝ)^4) = 4 * Real.log H by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    push_cast
    calc
      _ ≤ (H : ℝ) * (H * (H : ℝ)) * H := by gcongr
      _ = _ := by ring
  have hl0 : 0 ≤ Real.log (2 * ((2 * d : ℕ) : ℝ) * E) := by
    apply Real.log_nonneg
    push_cast
    calc
      _ ≤ 2 * (2 * (1 : ℝ)) * 2 := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ A * Real.sqrt H * (4 * Real.log H)^2 := by gcongr
    _ = _ := by ring

open private FIGold.divisor_weight_cap FIGold.dyadic_power_log_small from Conjectures.Goldbach.OaildGoldRough.FI.SmallModuli

theorem small_bound (e : Edge) : DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ),
        (∀ r ∈ S, 0 < r ∧ Odd r ∧ Nat.Coprime L r ∧ r ≤ hbT k) →
        (∀ r ∈ S, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
        |weightedError S c (err (e.atN L) L)| ≤ ε * scale k := by
  intro hGRH J ε hε
  let σ : ℝ := 49999 / 100000
  let η : ℝ := 1 / 200000
  have hη : 0 < η := by norm_num [η]
  have hexp : σ + η + 1 / 2 < 1 := by norm_num [σ, η]
  obtain ⟨A, hA, hrow⟩ := grh_even_progression hGRH
  obtain ⟨M, hM, hweight⟩ := FIGold.divisor_weight_cap J hη
  filter_upwards [FIGold.dyadic_power_log_small (M * A) hexp 2 hε, eventually_gt_atTop 0, edge_ge]
    with k hsmall hk hed
  intro L he hLo hHi S c hr hc
  let H : ℕ := 2 ^ k
  have hH : 2 ≤ H := Nat.one_lt_pow hk.ne' (by decide)
  have hL : 2 ≤ L := by
    have hev := Nat.even_iff.mp he
    change H ≤ 2 * L at hLo
    omega
  have hH' : 1 < (H : ℝ) := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH'
  have hT : (hbT k : ℝ) ≤ (H : ℝ)^σ := Nat.floor_le (Real.rpow_nonneg hH0.le _)
  have hcard : (S.card : ℝ) ≤ (H : ℝ)^σ := by
    have hs : S ⊆ Ioc 0 (hbT k) := fun d hd =>
      mem_Ioc.mpr ⟨(hr d hd).1, (hr d hd).2.2.2⟩
    have h := card_le_card hs
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    exact (Nat.cast_le.mpr h).trans hT
  have hterm (d : ℕ) (hd : d ∈ S) :
      |c d * err (e.atN L) L d| ≤ M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2) := by
    obtain ⟨hd', ho, hcop, hle⟩ := hr d hd
    have hcap : d ≤ H := by
      have h := Real.rpow_le_rpow_of_exponent_le hH'.le (by norm_num [σ] : σ ≤ 1)
      exact Nat.cast_le.mp (((Nat.cast_le.mpr hle).trans hT).trans (h.trans_eq (Real.rpow_one _)))
    rw [abs_mul]
    exact mul_le_mul ((hc d hd).trans (hweight hd' hcap)) (hrow (hed L hLo e).1 ((e.le L).trans hHi) (e.even L) he hd' ho hcop hcap)
      (abs_nonneg _) (by positivity)
  unfold weightedError
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ S, M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2) :=
      sum_le_sum hterm
    _ ≤ (H : ℝ)^σ * (M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = M * A * (H : ℝ)^(σ + η + 1/2) * (Real.log H)^2 := by
      rw [Real.rpow_add hH0, Real.rpow_add hH0, Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := hsmall

theorem low_bound (e : Edge) : DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      (∀ r ∈ smallMods k L, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (smallMods k L) c (err (e.atN L) L)| ≤ ε * scale k := by
  intro hGRH J ε hε
  filter_upwards [small_bound e hGRH J ε hε] with k hk
  intro L he hl hu c hc
  refine hk L he hl hu (smallMods k L) c ?_ hc
  intro r hr
  obtain ⟨hO, hcop⟩ := mem_filter.mp hr
  obtain ⟨hI, ho⟩ := mem_filter.mp hO
  obtain ⟨hr0, hlo⟩ := mem_Ioc.mp hI
  refine ⟨hr0, ho, hcop, hlo.trans ?_⟩
  have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))

end OaildInterior
