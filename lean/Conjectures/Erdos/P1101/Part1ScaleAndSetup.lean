import Mathlib
import Conjectures.Erdos.P1101.Core
import Conjectures.Erdos.P1101.Part1FourierBase

namespace Conjectures.Erdos.P1101.Scale

open Filter
open scoped Topology Classical

noncomputable section

variable {u : ℕ → ℕ} {d A cut n h k m : ℕ} {η ρ β τ ξ : ℝ}

def eta (A : ℕ) (β : ℝ) : ℝ :=
  min (((10 : ℝ) ^ 8 * A)⁻¹ ^ 2) (β / (1000 * A))

def tau (A : ℕ) (η : ℝ) : ℝ := 8 * A * η

def rho (A : ℕ) (η : ℝ) : ℝ := η / (100 * A)

def topIndex (ρ : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 + ρ)⌋₊

structure Rates (A : ℕ) (β η ρ τ ξ : ℝ) : Prop where
  degree : 2 ≤ A
  beta_pos : 0 < β
  eta_pos : 0 < η
  eta_small : η ≤ 1 / 1000
  rho_pos : 0 < ρ
  flat : 2 * ρ * (A + 1 : ℝ) < η
  tau_eq : τ = 8 * A * η
  tau_pos : 0 < τ
  tau_small : 80 * τ ≤ β
  loss : 2 * η ≤ β
  xi_eq : ξ = ρ / 2
  xi_pos : 0 < ξ

theorem rates (hA : 2 ≤ A) (hb : 0 < β) :
    Rates A β (eta A β) (rho A (eta A β)) (tau A (eta A β)) (rho A (eta A β) / 2) := by
  have ha : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have ha0 : (0 : ℝ) < A := by linarith
  have he : 0 < eta A β := by unfold eta; positivity
  have hr : 0 < rho A (eta A β) := by unfold rho; positivity
  have heA : eta A β * (1000 * A) ≤ β :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * A)).mp (min_le_right _ _)
  refine ⟨hA, hb, he, ?_, hr, ?_, rfl, by unfold tau; positivity, ?_, ?_, rfl, by positivity⟩
  · refine (min_le_left _ _).trans ?_
    rw [inv_pow, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [sq_nonneg ((A : ℝ) - 1)]
  · have heq : rho A (eta A β) * (100 * A) = eta A β := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ha hr.le]
  · unfold tau
    nlinarith [mul_pos ha0 he]
  · nlinarith [mul_le_mul_of_nonneg_right ha he.le]

private theorem eventually_real (bound : ℝ) : ∀ᶠ n : ℕ in atTop, bound ≤ (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop bound)

private theorem eventually_pow {ex : ℝ} (hex : 0 < ex) (bound : ℝ) :
    ∀ᶠ n : ℕ in atTop, bound ≤ (n : ℝ) ^ ex :=
  ((tendsto_rpow_atTop hex).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop bound)

theorem polynomial_bound (hu : GoodSeq u) {coeff : ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ coeff * (n : ℝ) ^ d) :
    1 ≤ d ∧ ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ (n : ℝ) ^ (d + 1) := by
  constructor
  · by_contra! hd
    obtain ⟨num, hnum, hc⟩ := (hp.and (eventually_real coeff)).exists
    have hmin : (num : ℝ) + 2 ≤ u num := by exact_mod_cast add_two_le_u hu.1 hu.2.1 num
    rw [show d = 0 by omega, pow_zero, mul_one] at hnum
    linarith
  · filter_upwards [hp, eventually_real coeff] with num hnum hc
    rw [pow_succ', mul_comm _ ((num : ℝ) ^ d)]
    exact hnum.trans (by rw [mul_comm]; gcongr)

private theorem tail_peak (hu : GoodSeq u)
    (hp : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ (n : ℝ) ^ A) (start : ℕ) :
    ∃ x ≥ start, 1 ≤ x ∧ ∀ y ≥ x,
      (u y : ℝ) / (y : ℝ) ^ (A + 1) ≤ (u x : ℝ) / (x : ℝ) ^ (A + 1) := by
  let score := fun num : ℕ => (u num : ℝ) / (num : ℝ) ^ (A + 1)
  let low := start + 1
  have hl : 0 < low := Nat.succ_pos _
  have hul : 0 < u low := lt_of_lt_of_le (by decide) (two_le_u hu.1 hu.2.1 low)
  have hs : 0 < score low := by unfold score; positivity
  obtain ⟨last, hend⟩ := eventually_atTop.1
    ((hp.and (eventually_real (1 / score low))).and (eventually_ge_atTop low))
  have hll := (hend last le_rfl).2
  obtain ⟨point, hpt, hmax⟩ := Finset.exists_max_image (Finset.Icc low last) score
    ⟨low, Finset.mem_Icc.mpr ⟨le_rfl, hll⟩⟩
  have hptl := (Finset.mem_Icc.mp hpt).1
  refine ⟨point, le_trans (Nat.le_succ _) hptl, hl.trans_le hptl, ?_⟩
  intro num hnum
  rcases le_total num last with hle | hge
  · exact hmax num (Finset.mem_Icc.mpr ⟨hptl.trans hnum, hle⟩)
  obtain ⟨⟨hbound, hlarge⟩, hlow⟩ := hend num hge
  have hn : (0 : ℝ) < num := by exact_mod_cast hl.trans_le hlow
  refine le_trans ?_ (hmax low (Finset.mem_Icc.mpr ⟨le_rfl, hll⟩))
  apply (div_le_iff₀ (by positivity)).mpr
  rw [pow_succ, mul_left_comm]
  exact hbound.trans (le_mul_of_one_le_right (by positivity)
    (by rw [mul_comm]; exact (div_le_iff₀ hs).mp hlarge))

theorem topIndex_large (hr : 0 < ρ) : ∀ᶠ n : ℕ in atTop, n < topIndex ρ n := by
  filter_upwards [eventually_pow hr 2, eventually_real 1] with num hpow hone
  apply Nat.le_floor
  rw [Real.rpow_add (by linarith : (0 : ℝ) < num), Real.rpow_one, Nat.cast_succ]
  nlinarith

structure Flat (u : ℕ → ℕ) (η ρ : ℝ) (n : ℕ) : Prop where
  lower : n / 100 < n
  upper : n < topIndex ρ n
  start : (n : ℝ) / 100 + 2 ≤ (u (n / 100) : ℝ)
  ratio : (u (topIndex ρ n) : ℝ) ≤ (n : ℝ) ^ η * u (n / 100)

theorem flat_scales (hu : GoodSeq u)
    (hp : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ (n : ℝ) ^ A)
    (hr : 0 < ρ) (hgap : 2 * ρ * (A + 1 : ℝ) < η) :
    ∃ᶠ n : ℕ in atTop, Flat u η ρ n := by
  apply frequently_atTop.mpr
  intro start
  obtain ⟨bound, hbound⟩ := eventually_atTop.mp
    (((eventually_pow hr 100).and (topIndex_large hr)).and (eventually_ge_atTop start))
  obtain ⟨idx, hidx, hi, hpeak⟩ := tail_peak hu hp bound
  let num := 100 * idx
  have hn : idx < num := by unfold num; omega
  have hnr : (1 : ℝ) ≤ num := by exact_mod_cast hi.trans hn.le
  have hn0 : (0 : ℝ) < num := by linarith
  have hd : num / 100 = idx := by unfold num; omega
  obtain ⟨⟨h100, htop⟩, hstart⟩ := hbound num (hidx.trans hn.le)
  refine ⟨num, hstart, by rw [hd]; exact hn, htop, ?_, ?_⟩
  · rw [hd]
    have hcast : (num : ℝ) = 100 * (idx : ℝ) := by unfold num; push_cast; rfl
    have hmin : (idx : ℝ) + 2 ≤ u idx := by exact_mod_cast add_two_le_u hu.1 hu.2.1 idx
    linarith
  rw [hd, mul_comm]
  have hi0 : (0 : ℝ) < idx := by exact_mod_cast (show 0 < idx from hi)
  have hy0 : (0 : ℝ) < topIndex ρ num := by exact_mod_cast Nat.zero_lt_of_lt htop
  have hsize : (topIndex ρ num : ℝ) ≤ idx * (num : ℝ) ^ (2 * ρ) := by
    refine (Nat.floor_le (by positivity : 0 ≤ (num : ℝ) ^ (1 + ρ))).trans ?_
    rw [Real.rpow_add hn0, Real.rpow_one, two_mul, Real.rpow_add hn0, ← mul_assoc]
    gcongr
    have hh : (num : ℝ) = (idx : ℝ) * 100 := by unfold num; push_cast; ring
    exact hh.le.trans (by gcongr)
  have hratio : (topIndex ρ num : ℝ) ^ (A + 1) ≤ (idx : ℝ) ^ (A + 1) * (num : ℝ) ^ η := by
    refine (pow_le_pow_left₀ hy0.le hsize (A + 1)).trans ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hn0.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hnr
    push_cast
    exact hgap.le
  apply le_of_mul_le_mul_right _ (show 0 < (idx : ℝ) ^ (A + 1) by positivity)
  refine ((div_le_div_iff₀ (by positivity) (by positivity)).mp
    (hpeak _ (hn.trans htop).le)).trans ?_
  rw [mul_assoc, mul_comm ((num : ℝ) ^ η)]
  exact mul_le_mul_of_nonneg_left hratio (by positivity)

theorem endpoint_bound {coeff : ℝ} (_hc : 0 < coeff)
    (hp : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ coeff * (n : ℝ) ^ d)
    (hr : 0 < ρ) (hloss : ρ * d ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, (u (topIndex ρ n) : ℝ) ≤ (n : ℝ) ^ (d + 1) := by
  obtain ⟨bound, hbound⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop bound, topIndex_large hr, eventually_real 1,
    eventually_pow (by norm_num : (0 : ℝ) < 1 / 2) coeff] with num hn ht hone hcoeff
  have hn0 : (0 : ℝ) < num := by linarith
  refine (hbound _ (hn.trans ht.le)).trans ?_
  calc
    _ ≤ (num : ℝ) ^ ((1 : ℝ) / 2) * ((num : ℝ) ^ (1 + ρ)) ^ d := by
      have hfloor : (topIndex ρ num : ℝ) ≤ (num : ℝ) ^ (1 + ρ) := Nat.floor_le (by positivity)
      gcongr
    _ ≤ (num : ℝ) ^ (d + 1) := by
      rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0, ← Real.rpow_natCast _ (d + 1)]
      apply Real.rpow_le_rpow_of_exponent_le hone
      push_cast
      nlinarith

def residueCount (u : ℕ → ℕ) (cut : ℕ) : ℕ := ∏ idx ∈ Finset.range cut, (u idx - 1)

def residues (u : ℕ → ℕ) (cut : ℕ) : Finset ℕ :=
  (Finset.range (prefixProd u cut)).filter fun val => ∀ idx < cut, ¬ u idx ∣ val

def offsets (u : ℕ → ℕ) (cut h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 h).filter fun val => ∀ idx < cut, ¬ u idx ∣ val

def progression (period h val : ℕ) : Finset ℕ :=
  (Finset.Icc 1 h).filter fun num => num % period = val

theorem choose_prefix (hu : GoodSeq u) (he : 0 < η) :
    ∃ cut ≥ 1, partialDensity u cut ≤ (1 + η) * densityProd u := by
  have hd := densityProd_pos hu.1 hu.2.1 hu.2.2.2.1
  have ht := tendsto_partialDensity hu.1 hu.2.1 hu.2.2.2.1
  exact ((eventually_ge_atTop 1).and (ht.eventually
    (ge_mem_nhds (show densityProd u < (1 + η) * densityProd u by nlinarith)))).exists

theorem residueCount_mul (hu : GoodSeq u) (cut : ℕ) :
    (residueCount u cut : ℝ) = prefixProd u cut * partialDensity u cut := by
  unfold residueCount prefixProd partialDensity
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro idx _
  have hh : 1 < u idx := two_le_u hu.1 hu.2.1 idx
  have hz : (u idx : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hh).ne'
  rw [Nat.cast_sub hh.le, Nat.cast_one]
  field_simp

theorem residue_density (hu : GoodSeq u) (cut : ℕ) :
    (residueCount u cut : ℝ) / prefixProd u cut = partialDensity u cut := by
  have hp : (0 : ℝ) < prefixProd u cut := by exact_mod_cast prefixProd_pos hu.1 hu.2.1 cut
  rw [residueCount_mul hu, mul_div_cancel_left₀ _ hp.ne']

theorem residues_card (hu : GoodSeq u) (hc : 1 ≤ cut) :
    (residues u cut).card = residueCount u cut := by
  have heq : residues u cut = (Finset.Ioc 0 (0 + prefixProd u cut)).filter
      (fun val => ∀ idx < cut, ¬ u idx ∣ val) := by
    ext val
    simp only [residues, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, zero_add]
    by_cases hok : ∀ idx < cut, ¬ u idx ∣ val
    · have hzero : val ≠ 0 := fun he => hok 0 hc (he.symm ▸ dvd_zero _)
      have hlast : val ≠ prefixProd u cut := by
        intro he
        apply hok 0 hc
        rw [he]
        exact Finset.dvd_prod_of_mem u (Finset.mem_range.mpr hc)
      exact and_congr_left' (by omega)
    · simp [hok]
  apply Nat.cast_injective (R := ℝ)
  rw [heq, prefix_survivors_per_period hu.1 hu.2.1 hu.2.2.1, residueCount_mul hu]

theorem prime_prefix_iff (hp : ∀ idx < cut, Nat.Prime (u idx)) (val : ℕ) :
    (∀ idx < cut, ¬u idx ∣ val) ↔ Nat.Coprime val (prefixProd u cut) := by
  rw [prefixProd, Nat.coprime_prod_right_iff]
  simp only [Finset.mem_range]
  exact forall_congr' fun idx => forall_congr' fun hi =>
    (hp idx hi).coprime_iff_not_dvd.symm.trans Nat.coprime_comm

theorem prime_prefix_offsets (hp : ∀ idx < cut, Nat.Prime (u idx)) (h : ℕ) :
    offsets u cut h = (Finset.Icc 1 h).filter (fun val => Nat.Coprime val (prefixProd u cut)) :=
  Finset.filter_congr fun val _ => prime_prefix_iff hp val

theorem coprime_count_iff (hu : GoodSeq u) (hc : 1 ≤ cut) :
    residueCount u cut = ((Finset.range (prefixProd u cut)).filter
      (fun val => Nat.Coprime val (prefixProd u cut))).card ↔ ∀ idx < cut, Nat.Prime (u idx) := by
  rw [← residues_card hu hc]
  let units := (Finset.range (prefixProd u cut)).filter fun val => Nat.Coprime val (prefixProd u cut)
  have divides (idx) (hi : idx < cut) : u idx ∣ prefixProd u cut :=
    Finset.dvd_prod_of_mem u (Finset.mem_range.mpr hi)
  have hsub : units ⊆ residues u cut := by
    intro val hv
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hlt, fun idx hi hd => ?_⟩
    exact (show 1 < u idx from two_le_u hu.1 hu.2.1 idx).ne'
      (Nat.eq_one_of_dvd_coprimes hcop hd (divides idx hi))
  constructor
  · intro hcard idx hi
    have hsame := Finset.eq_of_subset_of_card_le hsub hcard.le
    have hgt : 1 < u idx := two_le_u hu.1 hu.2.1 idx
    have hprime := Nat.minFac_prime hgt.ne'
    have hd := Nat.minFac_dvd (u idx)
    by_contra hnp
    have hlt : (u idx).minFac < u idx := lt_of_le_of_ne
      (Nat.minFac_le (Nat.zero_lt_of_lt hgt)) (fun heq => hnp (heq ▸ hprime))
    have hmem : (u idx).minFac ∈ residues u cut := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt.trans_le
        (Nat.le_of_dvd (prefixProd_pos hu.1 hu.2.1 _) (divides idx hi))), ?_⟩
      intro other _ hdiv
      by_cases heq : other = idx
      · subst other
        exact hlt.not_ge (Nat.le_of_dvd (Nat.minFac_pos _) hdiv)
      exact (show 1 < u other from two_le_u hu.1 hu.2.1 other).ne'
        (Nat.eq_one_of_dvd_coprimes (hu.2.2.1 other idx heq) dvd_rfl (hdiv.trans hd))
    rw [← hsame] at hmem
    exact hprime.coprime_iff_not_dvd.mp (Finset.mem_filter.mp hmem).2 (hd.trans (divides idx hi))
  · intro hp
    exact congrArg Finset.card (Finset.filter_congr (s := Finset.range (prefixProd u cut))
      (fun val _ => prime_prefix_iff hp val))

theorem progression_card {period val : ℕ} (hv : val < period) (h : ℕ) :
    (progression period h val).card = h / period ∨
    (progression period h val).card = h / period + 1 := by
  have hp : 0 < period := Nat.zero_lt_of_lt hv
  obtain ⟨rem, hr⟩ : ∃ rem : ℕ, (rem + 1) % period = val := by
    by_cases hz : val = 0
    · exact ⟨period - 1, by rw [Nat.sub_add_cancel hp, Nat.mod_self, hz]⟩
    · exact ⟨val - 1, by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hv]⟩
  have heq : h.count (fun num => num ≡ rem [MOD period]) = (progression period h val).card := by
    rw [Nat.count_eq_card_filter_range]
    apply Finset.card_bij (fun num _ => num + 1)
    · intro num hn
      obtain ⟨hle, hrem⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hle⟩,
        Eq.trans (hrem.add_right 1) hr⟩
    · intro first _ second _ he
      omega
    · intro num hn
      obtain ⟨hnum, hrem⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hnum
      refine ⟨num - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel hlo]
      exact hrem.trans hr.symm
  rw [← heq, Nat.count_modEq_card _ hp]
  split <;> simp

theorem offsets_by_residue (hu : GoodSeq u) (cut h : ℕ) :
    offsets u cut h = (Finset.Icc 1 h).filter (fun num => num % prefixProd u cut ∈ residues u cut) := by
  apply Finset.filter_congr
  intro num _
  have hp := prefixProd_pos hu.1 hu.2.1 cut
  rw [residues, Finset.mem_filter, Finset.mem_range, and_iff_right (Nat.mod_lt _ hp)]
  refine forall_congr' fun idx => forall_congr' fun hi => not_congr ?_
  have hmod : num ≡ num % prefixProd u cut [MOD prefixProd u cut] := (Nat.mod_mod _ _).symm
  exact hmod.dvd_iff (Finset.dvd_prod_of_mem u (Finset.mem_range.mpr hi))

theorem offsets_sum (hu : GoodSeq u) (cut h : ℕ) :
    (offsets u cut h).card = ∑ val ∈ residues u cut, (progression (prefixProd u cut) h val).card := by
  unfold progression
  rw [Finset.sum_card_fiberwise_eq_card_filter, offsets_by_residue hu]

theorem offsets_error (hu : GoodSeq u) (hc : 1 ≤ cut) (h : ℕ) :
    |((offsets u cut h).card : ℝ) - h * partialDensity u cut| ≤ residueCount u cut := by
  let period := prefixProd u cut
  have hp : 0 < period := prefixProd_pos hu.1 hu.2.1 cut
  have hi : (0 : ℝ) < period := by exact_mod_cast hp
  have hsum := offsets_sum hu cut h
  have hbound (val) (hv : val ∈ residues u cut) :
      h / period ≤ (progression period h val).card ∧
      (progression period h val).card ≤ h / period + 1 := by
    have hh : val < period := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    rcases progression_card hh h with he | he <;> omega
  have hlo : residueCount u cut * (h / period) ≤ (offsets u cut h).card := by
    rw [hsum, ← residues_card hu hc, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun val hv => (hbound val hv).1
  have hhi : (offsets u cut h).card ≤ residueCount u cut * (h / period + 1) := by
    rw [hsum, ← residues_card hu hc, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun val hv => (hbound val hv).2
  have hquot : ((h / period : ℕ) : ℝ) ≤ (h : ℝ) / period :=
    (le_div_iff₀ hi).mpr (by exact_mod_cast Nat.div_mul_le_self h period)
  have hrem : (h : ℝ) / period < ((h / period : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hi).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (h / period))
  have hlow : (residueCount u cut : ℝ) * ((h / period : ℕ) : ℝ) ≤ (offsets u cut h).card := by
    exact_mod_cast hlo
  have hupp : ((offsets u cut h).card : ℝ) ≤ (residueCount u cut : ℝ) * (((h / period : ℕ) : ℝ) + 1) := by
    exact_mod_cast hhi
  rw [← residue_density hu, mul_div_left_comm]
  change |((offsets u cut h).card : ℝ) - residueCount u cut * ((h : ℝ) / period)| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hquot (Nat.cast_nonneg (α := ℝ) (residueCount u cut)),
    mul_le_mul_of_nonneg_left hrem.le (Nat.cast_nonneg (α := ℝ) (residueCount u cut))]

def window (u : ℕ → ℕ) (η : ℝ) (n : ℕ) : ℕ := ⌈(1 + η) * n / densityProd u⌉₊

def boundary (n : ℕ) : ℕ := 95 * n / 100

def coreIndices (u : ℕ → ℕ) (h n : ℕ) : Finset ℕ :=
  (Finset.range (boundary n)).filter fun idx => h < u idx

def core (u : ℕ → ℕ) (h n : ℕ) : Finset ℕ := (coreIndices u h n).image u

def pool (u : ℕ → ℕ) (ρ : ℝ) (n : ℕ) : Finset ℕ := (Finset.Icc n (topIndex ρ n)).image u

def spare (η : ℝ) (n : ℕ) : ℕ := ⌊η * n⌋₊

def baseMod (u : ℕ → ℕ) (cut h n : ℕ) : ℕ := prefixProd u cut * ∏ val ∈ core u h n, val

def modulus (u : ℕ → ℕ) (cut h n : ℕ) (sel : Finset ℕ) : ℕ :=
  baseMod u cut h n * ∏ val ∈ sel, val

def width (u : ℕ → ℕ) (n : ℕ) : ℕ := (prefixProd u n - 1) / n ^ 2

def frequency (u : ℕ → ℕ) (cut h n : ℕ) (sel : Finset ℕ) : ℕ :=
  ⌈(modulus u cut h n sel : ℝ) / width u n⌉₊

def cutoff (τ : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (τ * n)⌋₊

def rows (u : ℕ → ℕ) (n : ℕ) (sample : Finset ℕ) : Finset ℕ :=
  sample.filter fun val => u (n / 100) ≤ val

def alpha (u : ℕ → ℕ) (n m : ℕ) : ℝ := Real.log (u (n / 100)) / Real.log m

def resolution (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 - (1 : ℝ) / 40000)⌉₊

theorem window_bounds (hu : GoodSeq u) (he : 0 < η) (n : ℕ) :
    n ≤ window u η n ∧ (window u η n : ℝ) < (1 + η) * n / densityProd u + 1 := by
  have hd := densityProd_pos hu.1 hu.2.1 hu.2.2.2.1
  have hd1 := densityProd_le_one hu.1 hu.2.1 hu.2.2.2.1
  refine ⟨?_, Nat.ceil_lt_add_one (by positivity)⟩
  have hle : (n : ℝ) ≤ (1 + η) * n / densityProd u := by
    rw [le_div_iff₀ hd]
    rw [mul_comm (n : ℝ)]
    gcongr
    linarith
  exact_mod_cast hle.trans (Nat.le_ceil _)

theorem eventually_offsets (hu : GoodSeq u) (he : 0 < η) (hes : η ≤ 1 / 1000)
    (hc : 1 ≤ cut) (hcut : partialDensity u cut ≤ (1 + η) * densityProd u) :
    ∀ᶠ n : ℕ in atTop, n < (offsets u cut (window u η n)).card ∧
      ((offsets u cut (window u η n)).card : ℝ) ≤ (1 + 3 * η) * n := by
  have hd := densityProd_pos hu.1 hu.2.1 hu.2.2.2.1
  have hd' := densityProd_le_partialDensity hu.1 hu.2.1 hu.2.2.2.1 cut
  let amount := partialDensity u cut + (residueCount u cut : ℝ) + 1
  filter_upwards [eventually_real (2 * amount / η)] with num hnum
  have hcost := (div_le_iff₀ he).mp hnum
  unfold amount at hcost
  let len := window u η num
  have hh : (1 + η) * num / densityProd u ≤ (len : ℝ) := Nat.le_ceil _
  have hup : (len : ℝ) < (1 + η) * num / densityProd u + 1 := (window_bounds hu he num).2
  have herr := abs_le.mp (offsets_error hu hc len)
  have hd0 : 0 < partialDensity u cut := hd.trans_le hd'
  have hlow : (1 + η) * num ≤ len * partialDensity u cut :=
    ((div_le_iff₀ hd).mp hh).trans (by gcongr)
  have hhigh : (len : ℝ) * partialDensity u cut ≤ (1 + η) ^ 2 * num + partialDensity u cut := by
    calc
      _ ≤ ((1 + η) * num / densityProd u + 1) * partialDensity u cut := by gcongr
      _ ≤ (1 + η) * num / densityProd u * ((1 + η) * densityProd u) + partialDensity u cut := by
        rw [add_mul, one_mul]
        gcongr
      _ = _ := by field_simp
  constructor
  · have hlt : (num : ℝ) < (offsets u cut len).card := by linarith [herr.1]
    exact_mod_cast hlt
  · change ((offsets u cut len).card : ℝ) ≤ _
    have hsq : (1 + η) ^ 2 ≤ 1 + 5 / 2 * η := by nlinarith
    linarith [herr.2, mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) num)]

theorem core_card (hu : GoodSeq u) (h n : ℕ) :
    (core u h n).card = (coreIndices u h n).card := Finset.card_image_of_injective _ hu.2.1.injective

theorem core_card_bounds (hu : GoodSeq u) (h n : ℕ) :
    (core u h n).card ≤ boundary n ∧ boundary n ≤ (core u h n).card + (smallIndices u h).card := by
  rw [core_card hu]
  have heq := Finset.card_filter_add_card_filter_not (s := Finset.range (boundary n))
    (fun idx => h < u idx)
  rw [Finset.card_range] at heq
  have hle : ((Finset.range (boundary n)).filter fun idx => ¬ h < u idx).card ≤
      (smallIndices u h).card := by
    apply Finset.card_le_card
    intro idx hi
    exact (mem_smallIndices hu.2.1 idx h).mpr (le_of_not_gt (Finset.mem_filter.mp hi).2)
  unfold coreIndices
  omega

theorem core_error (hu : GoodSeq u) (he : 0 < η) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop,
      ((boundary n : ℕ) : ℝ) ≤ (core u (window u η n) n).card + eps * (n : ℝ) := by
  have hd := densityProd_pos hu.1 hu.2.1 hu.2.2.2.1
  let factor := (1 + η) / densityProd u + 1
  have hf : 0 < factor := by unfold factor; positivity
  have hlim := card_le_o_H hu.2.1 hu.2.2.2.1
  obtain ⟨bound, hbound⟩ := eventually_atTop.mp (hlim.eventually
    (ge_mem_nhds (show 0 < eps / factor by positivity)))
  filter_upwards [eventually_ge_atTop bound, eventually_real 1] with num hnum hone
  obtain ⟨hle, hhi⟩ := window_bounds hu he num
  let len := window u η num
  have hlen : (num : ℝ) ≤ len := by exact_mod_cast hle
  have hl0 : (0 : ℝ) < len := by linarith
  have hupper : (len : ℝ) ≤ factor * num := by
    unfold factor len
    rw [add_mul, div_mul_eq_mul_div, one_mul]
    linarith
  have hsmall : ((smallIndices u len).card : ℝ) ≤ eps * num := by
    refine ((div_le_iff₀ hl0).mp (hbound len (hnum.trans hle))).trans ?_
    exact (mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ eps / factor)).trans_eq
      (by rw [← mul_assoc, div_mul_cancel₀ _ hf.ne'])
  have hcnt : (boundary num : ℝ) ≤ (core u len num).card + ((smallIndices u len).card : ℝ) := by
    exact_mod_cast (core_card_bounds hu len num).2
  exact hcnt.trans (add_le_add_right hsmall _)

theorem core_asymptotic (hu : GoodSeq u) (he : 0 < η) :
    Tendsto (fun num : ℕ => ((core u (window u η num) num).card : ℝ) / num)
      atTop (𝓝 (95 / 100)) := by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  filter_upwards [core_error hu he (half_pos heps), eventually_real (4 / eps),
    eventually_real 1] with num hdiff hbig hone
  have hl : 95 * (num : ℝ) < 100 * ((boundary num : ℝ) + 1) := by
    exact_mod_cast (show 95 * num < 100 * (boundary num + 1) by unfold boundary; omega)
  have hupp : 100 * (core u (window u η num) num).card ≤ 95 * num := by
    have hb := (core_card_bounds hu (window u η num) num).1
    unfold boundary at hb
    omega
  have hub : 100 * ((core u (window u η num) num).card : ℝ) ≤ 95 * num := by exact_mod_cast hupp
  have hn : (0 : ℝ) < num := by linarith
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hn, div_lt_iff₀ hn]
  constructor <;> linarith [(div_le_iff₀ heps).mp hbig]

structure Sizes (η : ℝ) (n count total k m : ℕ) : Prop where
  count_le : count ≤ boundary n
  count_lo : 94 / 100 * (n : ℝ) ≤ count
  count_hi : (count : ℝ) ≤ 95 / 100 * n
  surplus : n < total
  total_le : (total : ℝ) ≤ (1 + 3 * η) * n
  k_eq : k = total - count + spare η n
  m_eq : m = count / 32
  k_lo : n / 20 ≤ k
  k_hi : k < n / 10
  m_lo : n / 40 ≤ m
  m_hi : m ≤ n / 32
  m_large : (n : ℝ) ≤ 40 * (m : ℝ)
  more : n < count + k
  excess : ((k - (n - boundary n) : ℕ) : ℝ) ≤ 5 * η * n

set_option maxHeartbeats 800000 in
private theorem sizes_of_counts {count total : ℕ} (hn : 10000 ≤ n)
    (he : 0 < η) (hes : η ≤ 1 / 1000) (hcnt : count ≤ boundary n)
    (hsmall : (boundary n : ℝ) ≤ count + η * (n : ℝ)) (hr : n < total)
    (hr' : (total : ℝ) ≤ (1 + 3 * η) * n) :
    Sizes η n count total (total - count + spare η n) (count / 32) := by
  have hb : 100 * (boundary n : ℝ) ≤ 95 * n := by
    exact_mod_cast (show 100 * boundary n ≤ 95 * n by unfold boundary; omega)
  have hb' : 95 * (n : ℝ) < 100 * ((boundary n : ℝ) + 1) := by
    exact_mod_cast (show 95 * n < 100 * (boundary n + 1) by unfold boundary; omega)
  have hcnt' : (count : ℝ) ≤ boundary n := by exact_mod_cast hcnt
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall' := mul_le_mul_of_nonneg_right hes (Nat.cast_nonneg (α := ℝ) n)
  have hlo : 94 * (n : ℝ) ≤ 100 * count := by linarith
  have hlo' : 94 * n ≤ 100 * count := by exact_mod_cast hlo
  have hsp : (spare η n : ℝ) ≤ η * n := Nat.floor_le (by positivity)
  have htot : 1000 * total + 1000 * spare η n ≤ 1004 * n := by
    have ht : 1000 * (total : ℝ) + 1000 * spare η n ≤ 1004 * n := by linarith
    exact_mod_cast ht
  have hc : count ≤ n := by unfold boundary at hcnt; omega
  have hco : count ≤ total := hc.trans hr.le
  have hbn : boundary n ≤ n := by unfold boundary; omega
  have hsub : n - boundary n ≤ total - count + spare η n := by omega
  refine ⟨hcnt, by linarith, by linarith, hr, hr', rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold boundary at hcnt; omega
  · omega
  · omega
  · omega
  · exact_mod_cast (show n ≤ 40 * (count / 32) by omega)
  · omega
  · rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub hco, Nat.cast_sub hbn]
    linarith

variable {count total : ℕ} {sample sel : Finset ℕ}

theorem core_member {val : ℕ} (hv : val ∈ core u h n) :
    ∃ idx < boundary n, h < u idx ∧ u idx = val := by
  obtain ⟨idx, hi, heq⟩ := Finset.mem_image.mp hv
  obtain ⟨hi', hgt⟩ := Finset.mem_filter.mp hi
  exact ⟨idx, Finset.mem_range.mp hi', hgt, heq⟩

theorem pool_member {val : ℕ} (hv : val ∈ pool u ρ n) :
    ∃ idx, n ≤ idx ∧ idx ≤ topIndex ρ n ∧ u idx = val := by
  obtain ⟨idx, hi, heq⟩ := Finset.mem_image.mp hv
  exact ⟨idx, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, heq⟩

theorem core_pool_disjoint (hu : GoodSeq u) (h n : ℕ) (ρ : ℝ) :
    Disjoint (core u h n) (pool u ρ n) := by
  apply Finset.disjoint_left.mpr
  intro val hv hw
  obtain ⟨idx, hi, _, hval⟩ := core_member hv
  obtain ⟨other, hj, _, heq⟩ := pool_member hw
  have := hu.2.1.injective (hval.trans heq.symm)
  unfold boundary at hi
  omega

theorem joint_coprime (hu : GoodSeq u) (h n : ℕ) (ρ : ℝ) :
    (↑(core u h n ∪ pool u ρ n) : Set ℕ).Pairwise Nat.Coprime := by
  have member (val) (hv : val ∈ core u h n ∪ pool u ρ n) : ∃ idx, u idx = val := by
    rcases Finset.mem_union.mp hv with hc | hp
    · obtain ⟨idx, _, _, heq⟩ := core_member hc
      exact ⟨idx, heq⟩
    · obtain ⟨idx, _, _, heq⟩ := pool_member hp
      exact ⟨idx, heq⟩
  intro first hfirst second hsecond hne
  obtain ⟨idx, rfl⟩ := member first hfirst
  obtain ⟨other, rfl⟩ := member second hsecond
  exact hu.2.2.1 idx other (fun he => hne (congrArg u he))

theorem prefix_separation (hu : GoodSeq u) (hc : cut ≤ n) (hh : u (cut - 1) < h) (ρ : ℝ) :
    Disjoint ((Finset.range cut).image u) (core u h n ∪ pool u ρ n) ∧
    ∀ val ∈ core u h n ∪ pool u ρ n, Nat.Coprime val (prefixProd u cut) := by
  have member (val) (hv : val ∈ core u h n ∪ pool u ρ n) : ∃ idx ≥ cut, u idx = val := by
    rcases Finset.mem_union.mp hv with hcore | hpool
    · obtain ⟨idx, _, hi, heq⟩ := core_member hcore
      have := hu.2.1.lt_iff_lt.mp (hh.trans hi)
      exact ⟨idx, by omega, heq⟩
    · obtain ⟨idx, hi, _, heq⟩ := pool_member hpool
      exact ⟨idx, hc.trans hi, heq⟩
  constructor
  · apply Finset.disjoint_left.mpr
    intro val hd hv
    obtain ⟨idx, hi, he⟩ := Finset.mem_image.mp hd
    obtain ⟨other, hj, he'⟩ := member val hv
    exact (Finset.mem_range.mp hi).not_ge ((hu.2.1.injective (he.trans he'.symm)).symm ▸ hj)
  · intro val hv
    obtain ⟨idx, hi, rfl⟩ := member val hv
    exact Nat.coprime_prod_right_iff.mpr fun other ho =>
      hu.2.2.1 idx other ((Finset.mem_range.mp ho).trans_le hi).ne'

theorem rows_card (hu : GoodSeq u) (hm : n / 40 ≤ m) (hn : 10000 ≤ n)
    (hs : sample ∈ (core u h n).powersetCard m) :
    m / 4 ≤ (rows u n sample).card ∧ (rows u n sample).card ≤ m := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have hbad : (sample.filter (fun val => ¬u (n / 100) ≤ val)) ⊆
      (Finset.range (n / 100)).image u := by
    intro val hv
    obtain ⟨hm', hlt⟩ := Finset.mem_filter.mp hv
    obtain ⟨idx, _, _, rfl⟩ := core_member (hsub hm')
    exact Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr (hu.2.1.lt_iff_lt.mp
      (lt_of_not_ge hlt)), rfl⟩
  have hle := Finset.card_le_card hbad
  rw [Finset.card_image_of_injective _ hu.2.1.injective, Finset.card_range] at hle
  have heq := Finset.card_filter_add_card_filter_not (s := sample) (fun val => u (n / 100) ≤ val)
  unfold rows
  omega

theorem pool_remainder (hu : GoodSeq u) (hr : ξ = ρ / 2) (hx : 0 < ξ)
    (hn : (1 : ℝ) ≤ n) (hg : 3 ≤ (n : ℝ) ^ ξ) (hm : m ≤ n)
    (hsel : sel.card ≤ n) : (m : ℝ) ^ (1 + ξ) ≤ ((pool u ρ n \ sel).card : ℝ) := by
  have hv : (pool u ρ n).card = topIndex ρ n + 1 - n := by
    rw [pool, Finset.card_image_of_injective _ hu.2.1.injective, Nat.card_Icc]
  have hnum : (topIndex ρ n + 1 : ℕ) ≤ (pool u ρ n \ sel).card + 2 * n := by
    have hle := Finset.card_le_card_sdiff_add_card (s := pool u ρ n) (t := sel)
    omega
  have hreal : (topIndex ρ n : ℝ) + 1 ≤ ((pool u ρ n \ sel).card : ℝ) + 2 * n := by
    exact_mod_cast hnum
  have hpos : (0 : ℝ) < n := by linarith
  have hpow : (n : ℝ) ^ (1 + ξ) + 2 * n ≤ (n : ℝ) ^ (1 + ρ) := by
    rw [Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_one, show ρ = ξ + ξ by linarith,
      Real.rpow_add hpos, mul_comm (2 : ℝ), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hpos.le
  have ht : (n : ℝ) ^ (1 + ρ) < (topIndex ρ n : ℝ) + 1 := Nat.lt_floor_add_one _
  refine (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hm) (by positivity : 0 ≤ 1 + ξ)).trans ?_
  linarith

theorem resolution_bound (hone : 1 ≤ m) (hm : m ≤ n) :
    1 / (resolution n : ℝ) ≤ (m : ℝ) ^ (-(1 : ℝ) + 1 / 20000) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hone
  have hm0 : (0 : ℝ) < m := by linarith
  rw [show -(1 : ℝ) + 1 / 20000 = -(1 - 1 / 20000 : ℝ) by ring,
    Real.rpow_neg hm0.le, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ (Nat.le_ceil ((n : ℝ) ^ (1 - (1 : ℝ) / 40000)))
  exact (Real.rpow_le_rpow_of_exponent_le hm' (by norm_num :
    (1 : ℝ) - 1 / 20000 ≤ 1 - 1 / 40000)).trans
      (Real.rpow_le_rpow hm0.le (Nat.cast_le.mpr hm) (by norm_num))

private theorem compare_bases (hn : 10000 ≤ n) (hlarge : (n : ℝ) ≤ 40 * (m : ℝ)) :
    (1 : ℝ) < m ∧ (n : ℝ) ≤ (m : ℝ) ^ 2 := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · linarith
  · nlinarith [show (40 : ℝ) ≤ m by linarith]

private theorem rpow_transfer {ex upper : ℝ} (hm : (1 : ℝ) < m) (hsq : (n : ℝ) ≤ (m : ℝ) ^ 2)
    (he : 0 ≤ ex) (hle : 2 * ex ≤ upper) : (n : ℝ) ^ ex ≤ (m : ℝ) ^ upper := by
  refine (Real.rpow_le_rpow (by positivity) hsq he).trans ?_
  rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hm.le hle

theorem cutoff_upper (rates : Rates A β η ρ τ ξ) (hn : 10000 ≤ n)
    (hlarge : (n : ℝ) ≤ 40 * (m : ℝ)) : (cutoff τ n : ℝ) ≤ (m : ℝ) ^ (β * m) := by
  obtain ⟨hm, hsq⟩ := compare_bases hn hlarge
  have ht := rates.tau_pos
  refine (Nat.floor_le (by positivity : 0 ≤ (n : ℝ) ^ (τ * n))).trans
    (rpow_transfer hm hsq (by positivity) ?_)
  linarith [mul_le_mul_of_nonneg_left hlarge ht.le,
    mul_le_mul_of_nonneg_right rates.tau_small (Nat.cast_nonneg (α := ℝ) m)]

structure RowBounds (u : ℕ → ℕ) (A : ℕ) (β ρ : ℝ) (n m : ℕ) (sample : Finset ℕ) : Prop where
  card_lower : m / 4 ≤ (rows u n sample).card
  card_upper : (rows u n sample).card ≤ m
  separate : Disjoint (rows u n sample) (pool u ρ n)
  coprime : (↑(rows u n sample ∪ pool u ρ n) : Set ℕ).Pairwise Nat.Coprime
  alpha_lower : 3 / 4 ≤ alpha u n m
  alpha_upper : alpha u n m ≤ 2 * A
  size : ∀ val ∈ rows u n sample ∪ pool u ρ n,
    (m : ℝ) ^ alpha u n m ≤ val ∧ (val : ℝ) ≤ (m : ℝ) ^ (2 * (A : ℝ))
  height : ∀ val ∈ pool u ρ n, (val : ℝ) ≤ (m : ℝ) ^ (alpha u n m + β)

theorem alpha_power (hu : GoodSeq u) (hm : (1 : ℝ) < m) (n : ℕ) :
    (m : ℝ) ^ alpha u n m = u (n / 100) := by
  have hmin : (1 : ℝ) < u (n / 100) := by
    exact_mod_cast (show 1 < u (n / 100) from two_le_u hu.1 hu.2.1 _)
  exact Real.rpow_logb (by linarith) hm.ne' (by linarith)

set_option maxHeartbeats 600000 in
theorem row_bounds (hu : GoodSeq u) (rates : Rates A β η ρ τ ξ) (hn : 10000 ≤ n)
    (hg : 100 ≤ (n : ℝ) ^ ((1 : ℝ) / 4)) (hf : Flat u η ρ n)
    (hy : (u (topIndex ρ n) : ℝ) ≤ (n : ℝ) ^ A)
    (hsizes : Sizes η n count total k m) (hs : sample ∈ (core u h n).powersetCard m) :
    RowBounds u A β ρ n m sample := by
  obtain ⟨hm, hsq⟩ := compare_bases hn hsizes.m_large
  have hmn : m ≤ n := hsizes.m_hi.trans (Nat.div_le_self _ _)
  have hr := rows_card hu hsizes.m_lo hn hs
  have hsub : rows u n sample ⊆ core u h n :=
    (Finset.filter_subset _ _).trans (Finset.mem_powersetCard.mp hs).1
  have hsub' : rows u n sample ∪ pool u ρ n ⊆ core u h n ∪ pool u ρ n :=
    Finset.union_subset_union hsub (Finset.Subset.refl _)
  have hsmall (val) (hv : val ∈ pool u ρ n) : u (n / 100) ≤ val ∧ val ≤ u (topIndex ρ n) := by
    obtain ⟨idx, hlo, hhi, rfl⟩ := pool_member hv
    exact ⟨hu.2.1.monotone (hf.lower.le.trans hlo), hu.2.1.monotone hhi⟩
  have hup : (u (topIndex ρ n) : ℝ) ≤ (m : ℝ) ^ (2 * (A : ℝ)) := by
    apply hy.trans
    rw [← Real.rpow_natCast]
    exact rpow_transfer hm hsq (by positivity) le_rfl
  have halpha := alpha_power hu hm n
  refine ⟨hr.1, hr.2, Disjoint.mono_left hsub (core_pool_disjoint hu h n ρ),
    (joint_coprime hu h n ρ).mono (show (↑(rows u n sample ∪ pool u ρ n) : Set ℕ) ⊆ _ from hsub'),
    ?_, ?_, ?_, ?_⟩
  · apply (Real.rpow_le_rpow_left_iff hm).mp
    rw [halpha]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have he : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = n := by
      rw [← Real.rpow_add hn0, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
    refine (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hmn) (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans ?_
    linarith [hf.start, mul_le_mul_of_nonneg_left hg
      (by positivity : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4))]
  · apply (Real.rpow_le_rpow_left_iff hm).mp
    rw [halpha]
    exact (Nat.cast_le.mpr (hu.2.1.monotone (hf.lower.trans hf.upper).le)).trans hup
  · intro val hv
    rw [halpha]
    have hval : u (n / 100) ≤ val ∧ val ≤ u (topIndex ρ n) := by
      rcases Finset.mem_union.mp hv with hi | hi
      · obtain ⟨idx, hidx, _, heq⟩ := core_member (hsub hi)
        have hb : boundary n ≤ n := by unfold boundary; omega
        exact ⟨(Finset.mem_filter.mp hi).2, heq ▸ hu.2.1.monotone (hidx.le.trans (hb.trans hf.upper.le))⟩
      · exact hsmall val hi
    exact ⟨Nat.cast_le.mpr hval.1, (Nat.cast_le.mpr hval.2).trans hup⟩
  · intro val hv
    rw [Real.rpow_add (by linarith : (0 : ℝ) < m), halpha, mul_comm]
    exact ((Nat.cast_le.mpr (hsmall val hv).2).trans hf.ratio).trans
      (mul_le_mul_of_nonneg_right (rpow_transfer hm hsq rates.eta_pos.le rates.loss) (by positivity))

private def used (u : ℕ → ℕ) (cut h n : ℕ) : Finset ℕ := Finset.range cut ∪ coreIndices u h n

private theorem base_factors (hu : GoodSeq u) (hc : cut ≤ n / 100) (hh : u (cut - 1) < h) :
    used u cut h n ⊆ Finset.range (boundary n) ∧
    (used u cut h n).card = cut + (core u h n).card ∧
    baseMod u cut h n = ∏ idx ∈ used u cut h n, u idx := by
  have hd : Disjoint (Finset.range cut) (coreIndices u h n) := by
    apply Finset.disjoint_left.mpr
    intro idx hi hj
    have hi' := Finset.mem_range.mp hi
    have hgt := (Finset.mem_filter.mp hj).2
    exact hgt.not_ge ((hu.2.1.monotone (show idx ≤ cut - 1 by omega)).trans hh.le)
  refine ⟨Finset.union_subset (Finset.range_mono (by unfold boundary; omega))
    (Finset.filter_subset _ _), ?_, ?_⟩
  · rw [used, Finset.card_union_of_disjoint hd, Finset.card_range, core_card hu]
  · rw [used, Finset.prod_union hd, baseMod, core, Finset.prod_image hu.2.1.injective.injOn]
    rfl

theorem modulus_gt (hu : GoodSeq u) (hc : cut ≤ n / 100) (hh : u (cut - 1) < h)
    (hmore : n < cut + (core u h n).card + k) (hs : sel ∈ (pool u ρ n).powersetCard k) :
    prefixProd u n < modulus u cut h n sel := by
  obtain ⟨hsub, hcard, hprod⟩ := base_factors hu hc hh
  obtain ⟨hsu, hsc⟩ := Finset.mem_powersetCard.mp hs
  have hsub' := hsub.trans (Finset.range_mono (show boundary n ≤ n by unfold boundary; omega))
  let rest := Finset.range n \ used u cut h n
  have hnum : rest.card < k := by
    have hh' := Finset.card_sdiff_add_card_eq_card hsub'
    rw [Finset.card_range, hcard] at hh'
    unfold rest
    omega
  have hex : prefixProd u n = baseMod u cut h n * ∏ idx ∈ rest, u idx := by
    rw [hprod, mul_comm, Finset.prod_sdiff hsub']
    rfl
  have hbase : 0 < baseMod u cut h n := by
    rw [hprod]
    exact Finset.prod_pos fun idx _ => Nat.zero_lt_of_lt (show 1 < u idx from two_le_u hu.1 hu.2.1 _)
  rw [hex, modulus]
  apply mul_lt_mul_of_pos_left _ hbase
  calc
    _ ≤ ∏ _idx ∈ rest, u n := Finset.prod_le_prod fun idx hi =>
      hu.2.1.monotone (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1).le
    _ = u n ^ rest.card := Finset.prod_const _
    _ < u n ^ k := pow_lt_pow_right₀ (show 1 < u n from two_le_u hu.1 hu.2.1 n) hnum
    _ = ∏ _val ∈ sel, u n := by rw [Finset.prod_const, hsc]
    _ ≤ ∏ val ∈ sel, val := by
      apply Finset.prod_le_prod
      intro val hv
      obtain ⟨idx, hi, _, rfl⟩ := pool_member (hsu hv)
      exact hu.2.1.monotone hi

theorem base_bound (hu : GoodSeq u) (hc : cut ≤ n / 100) (hh : u (cut - 1) < h) :
    baseMod u cut h n * u (n / 100) ^ (n - boundary n) ≤ prefixProd u n := by
  obtain ⟨hsub, _, hprod⟩ := base_factors hu hc hh
  have hle : baseMod u cut h n ≤ prefixProd u (boundary n) := by
    rw [hprod]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun idx _ _ =>
      (show 1 < u idx from two_le_u hu.1 hu.2.1 _).le
  have hb : boundary n ≤ n := by unfold boundary; omega
  have heq : prefixProd u n = prefixProd u (boundary n) *
      ∏ idx ∈ Finset.range (n - boundary n), u (boundary n + idx) := by
    unfold prefixProd
    rw [← Finset.prod_range_add, Nat.add_sub_of_le hb]
  rw [heq]
  apply Nat.mul_le_mul hle
  simpa only [Finset.prod_const, Finset.card_range] using
    (Finset.prod_le_prod (s := Finset.range (n - boundary n))
      (f := fun _ => u (n / 100)) (g := fun idx => u (boundary n + idx))
      fun idx _ => hu.2.1.monotone (by unfold boundary; omega))

private theorem scale_product {base start goal : ℕ} (ha : 2 ≤ A) (hn : 1 ≤ n) (he : 0 < η)
    (hbase : base * start ^ (n - boundary n) ≤ goal)
    (hstart : (start : ℝ) ≤ (n : ℝ) ^ A) (hsize : Sizes η n count total k m) :
    (base : ℝ) * ((n : ℝ) ^ η * start) ^ k ≤ goal * (n : ℝ) ^ (6 * A * η * n) := by
  let gap := n - boundary n
  have hg : gap ≤ k := by
    have hh := hsize.more
    have hc := hsize.count_le
    unfold gap
    omega
  have hx : (base : ℝ) * (start : ℝ) ^ gap ≤ goal := by exact_mod_cast hbase
  have hstart' : (start : ℝ) ^ k = (start : ℝ) ^ gap * (start : ℝ) ^ (k - gap) := by
    rw [← pow_add, Nat.add_sub_of_le hg]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha' : (2 : ℝ) ≤ A := by exact_mod_cast ha
  have hk : (k : ℝ) ≤ n := by exact_mod_cast hsize.k_hi.le.trans (Nat.div_le_self _ _)
  have hpow : ((n : ℝ) ^ η) ^ k * ((n : ℝ) ^ A) ^ (k - gap) ≤
      (n : ℝ) ^ (6 * A * η * n) := by
    rw [← Real.rpow_natCast _ A, ← Real.rpow_mul_natCast hn0.le,
      ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hn'
    have hgap : ((k - gap : ℕ) : ℝ) ≤ 5 * η * n := hsize.excess
    linarith [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_left hk he.le, mul_le_mul_of_nonneg_right ha'
        (by positivity : (0 : ℝ) ≤ η * n)]
  rw [mul_pow, hstart']
  calc
    _ = (base * (start : ℝ) ^ gap) * (((n : ℝ) ^ η) ^ k * (start : ℝ) ^ (k - gap)) := by ring
    _ ≤ (goal : ℝ) * (((n : ℝ) ^ η) ^ k * ((n : ℝ) ^ A) ^ (k - gap)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem modulus_bound (hu : GoodSeq u) (rates : Rates A β η ρ τ ξ)
    (hc : cut ≤ n / 100) (hh : u (cut - 1) < h) (hf : Flat u η ρ n)
    (hy : (u (topIndex ρ n) : ℝ) ≤ (n : ℝ) ^ A) (hsize : Sizes η n count total k m)
    (hs : sel ∈ (pool u ρ n).powersetCard k) :
    (modulus u cut h n sel : ℝ) ≤ prefixProd u n * (n : ℝ) ^ (6 * A * η * n) := by
  have hstart := (Nat.cast_le.mpr (hu.2.1.monotone (hf.lower.trans hf.upper).le)).trans hy
  refine le_trans ?_ (scale_product rates.degree (Nat.zero_lt_of_lt hf.lower) rates.eta_pos
    (base_bound hu hc hh) hstart hsize)
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have hsel : (∏ val ∈ sel, val) ≤ u (topIndex ρ n) ^ k := by
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro val hv
    obtain ⟨idx, _, hi, rfl⟩ := pool_member (hsub hv)
    exact hu.2.1.monotone hi
  rw [modulus, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hsel
  rw [Nat.cast_pow] at hcast
  exact hcast.trans (pow_le_pow_left₀ (by positivity) hf.ratio _)

private theorem four_square (hn : 10 ≤ n) : 4 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ num hnum ih =>
    rw [pow_succ (2 : ℕ)]
    nlinarith [Nat.mul_le_mul_right num hnum]

theorem width_bounds (hu : GoodSeq u) (hn : 10 ≤ n) :
    3 ≤ width u n ∧ n ^ 2 * width u n < prefixProd u n ∧
      prefixProd u n ≤ 2 * n ^ 2 * width u n := by
  have hp : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hx := (four_square hn).trans (pow_two_le_prefixProd hu.1 hu.2.1 n)
  have hw : 3 ≤ width u n := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hlo : n ^ 2 * width u n ≤ prefixProd u n - 1 := Nat.mul_div_le _ _
  have hhi := (Nat.div_lt_iff_lt_mul hp).mp (show (prefixProd u n - 1) / n ^ 2 < width u n + 1
    from Nat.lt_succ_self _)
  rw [add_mul, one_mul, mul_comm (width u n)] at hhi
  have haux := Nat.mul_le_mul_left (n ^ 2) hw
  rw [mul_comm _ (3 : ℕ)] at haux
  refine ⟨hw, by omega, ?_⟩
  rw [mul_assoc]
  omega

private theorem ceil_estimate {big windowSize : ℕ} (hw : 3 ≤ windowSize) (hb : 6 ≤ big) :
    let freq := ⌈(big : ℝ) / windowSize⌉₊
    big ≤ freq * windowSize ∧ 2 * freq < big := by
  have hw' : (3 : ℝ) ≤ windowSize := by exact_mod_cast hw
  have hb' : (6 : ℝ) ≤ big := by exact_mod_cast hb
  have hw0 : (0 : ℝ) < windowSize := by linarith
  let freq := ⌈(big : ℝ) / windowSize⌉₊
  have hc : (big : ℝ) / windowSize ≤ freq := Nat.le_ceil _
  have hhi : (freq : ℝ) < (big : ℝ) / windowSize + 1 := Nat.ceil_lt_add_one (by positivity)
  have hthird : (big : ℝ) / windowSize ≤ (big : ℝ) / 3 := by gcongr
  exact ⟨by exact_mod_cast (div_le_iff₀ hw0).mp hc,
    by exact_mod_cast (show 2 * (freq : ℝ) < big by linarith)⟩

set_option maxHeartbeats 500000 in
theorem frequency_le (hu : GoodSeq u) (rates : Rates A β η ρ τ ξ)
    (hn : 10 ≤ n) (hbudget : 3 ≤ 2 * (A : ℝ) * η * n)
    (hub : (modulus u cut h n sel : ℝ) ≤ prefixProd u n * (n : ℝ) ^ (6 * A * η * n)) :
    2 * frequency u cut h n sel ≤ cutoff τ n := by
  let big := modulus u cut h n sel
  let gain := (n : ℝ) ^ (6 * A * η * n)
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have he := rates.eta_pos
  have hg : 1 ≤ gain := Real.one_le_rpow (by linarith) (by positivity)
  obtain ⟨hw, _, hx⟩ := width_bounds hu hn
  have hw0 : (0 : ℝ) < width u n := by exact_mod_cast (show 0 < width u n by omega)
  have hx' : (prefixProd u n : ℝ) ≤ 2 * (n : ℝ) ^ 2 * width u n := by exact_mod_cast hx
  have hdiv : (big : ℝ) / width u n ≤ 2 * (n : ℝ) ^ 2 * gain := by
    apply (div_le_iff₀ hw0).mpr
    refine hub.trans ((mul_le_mul_of_nonneg_right hx' (by unfold gain; positivity : 0 ≤ gain)).trans ?_)
    exact (mul_right_comm _ _ _).le
  have hceil : (frequency u cut h n sel : ℝ) < (big : ℝ) / width u n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hh : 1 ≤ (n : ℝ) ^ 2 * gain := one_le_mul_of_one_le_of_one_le (by nlinarith) hg
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ 6 * (n : ℝ) ^ 2 * gain := by linarith
    _ ≤ (n : ℝ) ^ 3 * gain := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      rw [pow_succ' (n : ℝ) 2]
      gcongr
      linarith
    _ ≤ (n : ℝ) ^ (τ * n) := by
      unfold gain
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hn0]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      rw [rates.tau_eq]
      push_cast
      linarith

structure ModulusBounds (u : ℕ → ℕ) (A : ℕ) (η τ : ℝ) (cut h n : ℕ) (sel : Finset ℕ) : Prop where
  larger : prefixProd u n < modulus u cut h n sel
  upper : (modulus u cut h n sel : ℝ) ≤ prefixProd u n * (n : ℝ) ^ (6 * A * η * n)
  covered : modulus u cut h n sel ≤ frequency u cut h n sel * width u n
  short : 2 * frequency u cut h n sel < modulus u cut h n sel
  limit : 2 * frequency u cut h n sel ≤ cutoff τ n

structure Parameters (u : ℕ → ℕ) (A : ℕ) (β η ρ τ ξ : ℝ)
    (cut n h total count k m : ℕ) : Prop where
  rates_ok : Rates A β η ρ τ ξ
  large : 10000 ≤ n
  cut_pos : 1 ≤ cut
  cut_le : cut ≤ n / 100
  density : partialDensity u cut ≤ (1 + η) * densityProd u
  window_eq : h = window u η n
  window_large : u (cut - 1) < h
  total_eq : total = (offsets u cut h).card
  count_eq : count = (core u h n).card
  flat : Flat u η ρ n
  endpoint : (u (topIndex ρ n) : ℝ) ≤ (n : ℝ) ^ A
  sizes : Sizes η n count total k m
  more : n < cut + count + k
  separate : Disjoint (core u h n) (pool u ρ n)
  coprime : (↑(core u h n ∪ pool u ρ n) : Set ℕ).Pairwise Nat.Coprime
  separate_base : Disjoint ((Finset.range cut).image u) (core u h n ∪ pool u ρ n)
  coprime_base : ∀ val ∈ core u h n ∪ pool u ρ n, Nat.Coprime val (prefixProd u cut)
  pool_large : k ≤ (pool u ρ n).card
  width_lower : 3 ≤ width u n
  width_upper : n ^ 2 * width u n < prefixProd u n
  moduli : ∀ sel ∈ (pool u ρ n).powersetCard k, ModulusBounds u A η τ cut h n sel
  cutoff_bound : (cutoff τ n : ℝ) ≤ (m : ℝ) ^ (β * m)
  samples : ∀ sample ∈ (core u h n).powersetCard m, RowBounds u A β ρ n m sample
  remainder : ∀ slots ≤ m / 4, ∀ removed ∈ (pool u ρ n).powersetCard (k - slots),
    (m : ℝ) ^ (1 + ξ) ≤ ((pool u ρ n \ removed).card : ℝ)
  resolution_le : 1 / (resolution n : ℝ) ≤ (m : ℝ) ^ (-(1 : ℝ) + 1 / 20000)

abbrev Bundle (u : ℕ → ℕ) (A : ℕ) (β η ρ τ ξ : ℝ) (cut n : ℕ) : Prop :=
  let len := window u η n
  let total := (offsets u cut len).card
  let count := (core u len n).card
  Parameters u A β η ρ τ ξ cut n len total count (total - count + spare η n) (count / 32)

abbrev AtScale (u : ℕ → ℕ) (A : ℕ) (β : ℝ) (cut n : ℕ) : Prop :=
  let loss := eta A β
  let growth := rho A loss
  Bundle u A β loss growth (tau A loss) (growth / 2) cut n

private theorem pool_card_large (hu : GoodSeq u) (rates : Rates A β η ρ τ ξ)
    (hone : (1 : ℝ) ≤ n) (hg : 3 ≤ (n : ℝ) ^ ξ) : n ≤ (pool u ρ n).card := by
  have hlow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ξ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hone
      (show (1 : ℝ) ≤ 1 + ξ by linarith [rates.xi_pos])
  have hrem := pool_remainder hu rates.xi_eq rates.xi_pos hone hg le_rfl
    (show (∅ : Finset ℕ).card ≤ n by simp)
  rw [Finset.sdiff_empty] at hrem
  exact_mod_cast hlow.trans hrem

set_option maxHeartbeats 800000 in
theorem assemble (hu : GoodSeq u) (rates : Rates A β η ρ τ ξ)
    (hc : 1 ≤ cut) (hcut : partialDensity u cut ≤ (1 + η) * densityProd u)
    (hn : 10000 ≤ n) (hc' : cut ≤ n / 100) (hh : u (cut - 1) < h)
    (heq : h = window u η n) (hf : Flat u η ρ n)
    (hy : (u (topIndex ρ n) : ℝ) ≤ (n : ℝ) ^ A)
    (hg : 100 ≤ (n : ℝ) ^ ((1 : ℝ) / 4)) (hx : 3 ≤ (n : ℝ) ^ ξ)
    (hbudget : 3 ≤ 2 * (A : ℝ) * η * n)
    (hs : Sizes η n (core u h n).card (offsets u cut h).card k m) :
    Parameters u A β η ρ τ ξ cut n h (offsets u cut h).card (core u h n).card k m := by
  have hmn := hs.m_hi.trans (Nat.div_le_self _ _)
  have hkn := hs.k_hi.le.trans (Nat.div_le_self _ _)
  have hm : 1 ≤ m := by have := hs.m_lo; omega
  have hmore : n < cut + (core u h n).card + k := by have := hs.more; omega
  have h10 : 10 ≤ n := by omega
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hsep, hcop⟩ := prefix_separation hu (hc'.trans (Nat.div_le_self _ _)) hh ρ
  obtain ⟨hwidth, hwidth', _⟩ := width_bounds hu h10
  refine ⟨rates, hn, hc, hc', hcut, heq, hh, rfl, rfl, hf, hy, hs, hmore,
    core_pool_disjoint hu h n ρ, joint_coprime hu h n ρ, hsep, hcop,
    hkn.trans (pool_card_large hu rates hone hx), hwidth, hwidth', ?_,
    cutoff_upper rates hn hs.m_large, fun _ hi => row_bounds hu rates hn hg hf hy hs hi,
    ?_, resolution_bound hm hmn⟩
  · intro choice hchoice
    have hgt := modulus_gt hu hc' hh hmore hchoice
    have hub := modulus_bound hu rates hc' hh hf hy hs hchoice
    have hid : n ≤ prefixProd u n := (prefixProd_strictMono hu.1 hu.2.1).id_le n
    have hbig : 6 ≤ modulus u cut h n choice := (show 6 ≤ n by omega).trans (hid.trans hgt.le)
    have hceil := ceil_estimate hwidth hbig
    exact ⟨hgt, hub, hceil.1, hceil.2, frequency_le hu rates h10 hbudget hub⟩
  · intro slots _ removed hrem
    apply pool_remainder hu rates.xi_eq rates.xi_pos hone hx hmn
    rw [(Finset.mem_powersetCard.mp hrem).2]
    exact (Nat.sub_le _ _).trans hkn

set_option maxHeartbeats 800000 in
theorem parameters_frequently (hu : GoodSeq u) (rates : Rates A β η ρ τ ξ)
    (hp : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ (n : ℝ) ^ A)
    (hcap : ∀ᶠ n : ℕ in atTop, (u (topIndex ρ n) : ℝ) ≤ (n : ℝ) ^ A)
    (hc : 1 ≤ cut) (hcut : partialDensity u cut ≤ (1 + η) * densityProd u) :
    ∃ᶠ n : ℕ in atTop, Bundle u A β η ρ τ ξ cut n := by
  have he := rates.eta_pos
  have ha : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by have := rates.degree; omega)
  have hready : ∀ᶠ num : ℕ in atTop, Flat u η ρ num → Bundle u A β η ρ τ ξ cut num := by
    filter_upwards [eventually_ge_atTop 10000, eventually_ge_atTop (100 * cut),
      eventually_gt_atTop (u (cut - 1)), hcap,
      eventually_pow (by norm_num : (0 : ℝ) < 1 / 4) 100, eventually_pow rates.xi_pos 3,
      eventually_real (3 / (2 * A * η)), eventually_offsets hu he rates.eta_small hc hcut,
      core_error hu he he] with num hn hc' hh hy hg hx hcost hr hsmall
    intro hf
    let len := window u η num
    have hlen : u (cut - 1) < len := hh.trans_le (window_bounds hu he num).1
    have hb : 3 ≤ 2 * (A : ℝ) * η * num := by
      rw [mul_comm _ (num : ℝ)]
      exact (div_le_iff₀ (by positivity)).mp hcost
    have hs := sizes_of_counts hn he rates.eta_small (core_card_bounds hu len num).1 hsmall hr.1 hr.2
    exact assemble hu rates hc hcut hn (by omega) hlen rfl hf hy hg hx hb hs
  exact ((flat_scales hu hp rates.rho_pos rates.flat).and_eventually hready).mono
    (fun _ hboth => hboth.2 hboth.1)

theorem flat_scales_with_cap (hu : GoodSeq u) {coeff : ℝ} (hc : 0 < coeff)
    (hp : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ coeff * (n : ℝ) ^ d)
    (hr : 0 < ρ) (hgap : 2 * ρ * ((d : ℝ) + 2) < η) (hloss : ρ * d ≤ 1 / 2) :
    ∀ start : ℕ, ∃ num ≥ start, Flat u η ρ num ∧
      (u (topIndex ρ num) : ℝ) ≤ (num : ℝ) ^ (d + 1) := by
  apply frequently_atTop.mp
  have hgap' : 2 * ρ * (((d + 1 : ℕ) : ℝ) + 1) < η := by push_cast; linarith
  exact (flat_scales hu (polynomial_bound hu hp).2 hr hgap').and_eventually
    (endpoint_bound hc hp hr hloss)

theorem master_parameters (hu : GoodSeq u) {coeff : ℝ} (hc : 0 < coeff)
    (hp : ∀ᶠ n : ℕ in atTop, (u n : ℝ) ≤ coeff * (n : ℝ) ^ d) (hb : 0 < β) :
    ∃ cut ≥ 1, partialDensity u cut ≤ (1 + eta (d + 1) β) * densityProd u ∧
      ∀ start : ℕ, ∃ num ≥ start, AtScale u (d + 1) β cut num := by
  obtain ⟨hd, hpow⟩ := polynomial_bound hu hp
  have hr := rates (show 2 ≤ d + 1 by omega) hb
  obtain ⟨base, hbase, hdens⟩ := choose_prefix hu hr.eta_pos
  have hloss : rho (d + 1) (eta (d + 1) β) * d ≤ 1 / 2 := by
    have hf := hr.flat
    push_cast at hf
    linarith [hr.rho_pos, hr.eta_small]
  exact ⟨base, hbase, hdens, frequently_atTop.mp (parameters_frequently hu hr hpow
    (endpoint_bound hc hp hr.rho_pos hloss) hbase hdens)⟩

end

end Conjectures.Erdos.P1101.Scale
