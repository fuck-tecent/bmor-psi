import Mathlib

/- EulerFactors.  -/
section
namespace HalfGapEuler

noncomputable def factor (q m : ℕ) : ℝ :=
  (1 - (if q ∣ m then 1 else 3 : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 3

noncomputable def base (q : ℕ) : ℝ := 1 - (3 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 3

theorem factor_split {q m : ℕ} (hq : 3 < q) :
    factor q m = base q * (if q ∣ m then ((q : ℝ) - 1) / (q - 3) else 1) := by
  have h : (3 : ℝ) < q := by exact_mod_cast hq
  have h0 : (q : ℝ) ≠ 0 := by linarith
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (q : ℝ) - 3 ≠ 0 := by linarith
  unfold factor base
  by_cases hm : q ∣ m
  · simp only [if_pos hm]
    field_simp
    ring
  · simp only [if_neg hm, mul_one]
    field_simp
    ring

theorem small_factors {m : ℕ} (hm : 6 ∣ m) : factor 2 m * factor 3 m = 9 := by
  have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 6) hm
  have h3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 6) hm
  norm_num [factor, h2, h3]

theorem singular_series_factorization (X m : ℕ) :
    let primes := (Finset.Icc 5 X).filter Nat.Prime
    9 * (∏ q ∈ primes, factor q m) =
      9 * (∏ q ∈ primes, base q) *
        ∏ q ∈ primes.filter (fun q => q ∣ m), ((q : ℝ) - 1) / (q - 3) := by
  classical
  dsimp only
  rw [Finset.prod_filter (fun q : ℕ => q ∣ m), mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  apply factor_split
  have hlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  omega

end HalfGapEuler
end

/- BaseTail.  -/
section
open Finset
namespace HalfGapEuler

noncomputable def B (X : ℕ) : ℝ := ∏ p ∈ (Icc 5 X).filter Nat.Prime, base p

theorem base_bounds {p : ℕ} (hp : 5 ≤ p) : 0 ≤ base p ∧ base p ≤ 1 := by
  have h : 5 ≤ (p : ℝ) := by exact_mod_cast hp
  have h0 : 0 < (p : ℝ)-1 := by linarith
  unfold base
  constructor
  · rw [sub_nonneg, div_le_one (pow_pos h0 _)]
    nlinarith [mul_nonneg (sq_nonneg ((p:ℝ)-1)) (show 0 ≤ (p:ℝ)-3 by linarith),
      sq_nonneg ((p:ℝ)-3)]
  · have : 0 ≤ (3*(p:ℝ)-1)/(p-1)^3 := div_nonneg (by linarith) (pow_nonneg h0.le _)
    linarith

theorem B_bounds (X : ℕ) : 0 ≤ B X ∧ B X ≤ 1 := by
  have hf : ∀ p ∈ (Icc 5 X).filter Nat.Prime, 0 ≤ base p ∧ base p ≤ 1 :=
    fun _ hp => base_bounds (mem_Icc.mp (mem_filter.mp hp).1).1
  exact ⟨prod_nonneg (fun p hp => (hf p hp).1),
    prod_le_one₀ (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)⟩

private theorem drop {p : ℕ} (hp : 5 ≤ p) :
    1 - base p ≤ 6 * (1 / ((p:ℝ)-1) - 1/(p:ℝ)) := by
  unfold base
  have h : 5 ≤ (p : ℝ) := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  rw [sub_sub_cancel]
  have h' : 1/((p:ℝ)-1) - 1/(p:ℝ) = 1/(((p:ℝ)-1)*(p:ℝ)) := by field_simp; ring
  rw [h', mul_one_div, div_le_div_iff₀ (pow_pos h1 _) (mul_pos h1 h0)]
  have hv : (3*(p:ℝ)-1)*p ≤ 6*((p:ℝ)-1)^2 := by
    nlinarith [sq_nonneg ((p:ℝ)-3)]
  nlinarith [mul_le_mul_of_nonneg_right hv h1.le]

theorem B_diff {w X : ℕ} (hw : 5 ≤ w) (hx : w ≤ X) :
    0 ≤ B w - B X ∧ B w - B X ≤ 6*(1/(w:ℝ)-1/(X:ℝ)) := by
  induction X, hx using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h5 : 5 ≤ n+1 := by omega
    have hi : insert (n+1) (Icc 5 n) = Icc 5 (n+1) := insert_Icc_right_eq_Icc_succ h5
    have hb : B (n+1) = (if (n+1).Prime then base (n+1) else 1) * B n := by
      unfold B
      rw [← hi, filter_insert]
      split_ifs with h
      · rw [prod_insert (by simp)]
      · simp
    have inc : 0 ≤ B n - B (n+1) ∧ B n - B (n+1) ≤ 6*(1/(n:ℝ)-1/(n+1)) := by
      rw [hb]
      split_ifs
      · have h := drop h5
        push_cast at h
        rw [add_sub_cancel_right] at h
        have hb := base_bounds h5
        have hj : B n - base (n+1) * B n = (1-base (n+1))*B n := by ring
        rw [hj]
        exact ⟨mul_nonneg (by linarith) (B_bounds n).1,
          (mul_le_of_le_one_right (by linarith) (B_bounds n).2).trans h⟩
      · simp only [one_mul, sub_self]
        have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
        exact ⟨le_rfl, mul_nonneg (by norm_num) (sub_nonneg.mpr
          (one_div_le_one_div_of_le hn' (by linarith)))⟩
    push_cast
    constructor <;> linarith [inc.1, inc.2, ih.1, ih.2]

theorem B_diff_simple {w X : ℕ} (hw : 5 ≤ w) (hx : w ≤ X) :
    0 ≤ B w - B X ∧ B w - B X ≤ 6/(w:ℝ) := by
  obtain ⟨hn,hu⟩ := B_diff hw hx
  refine ⟨hn,hu.trans ?_⟩
  rw [mul_sub, mul_one_div, mul_one_div]
  exact sub_le_self _ (by positivity)

end HalfGapEuler
end

/- EulerLower.  -/
section
namespace HalfGapEuler

private theorem base_eq {q : ℕ} (hq : 3 < q) :
    base q = (q : ℝ)^2 * (q - 3) / (q - 1)^3 := by
  have hq' : (3 : ℝ) < q := by exact_mod_cast hq
  unfold base
  have : (q : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

private theorem base_pos_le_one {q : ℕ} (hq : 3 < q) : 0 < base q ∧ base q ≤ 1 := by
  have hq' : (3 : ℝ) < q := by exact_mod_cast hq
  constructor
  · rw [base_eq hq]
    exact div_pos (mul_pos (by positivity) (by linarith)) (pow_pos (by linarith) _)
  · unfold base
    have ht : 0 ≤ (3 * (q : ℝ) - 1) / (q - 1)^3 :=
      div_nonneg (by linarith) (pow_nonneg (by linarith) _)
    linarith

theorem product_all_integers {X : ℕ} (hX : 4 ≤ X) :
    ∏ q ∈ Finset.Icc 5 X, base q = 3 * (X : ℝ)^2 / (8 * (X-2) * (X-1)) := by
  induction X, hX using Nat.le_induction with
  | base => norm_num [Finset.Icc_eq_empty_of_lt]
  | succ k hk ih =>
    have ha : 5 ≤ k.succ := by omega
    have hi : insert k.succ (Finset.Icc 5 k) = Finset.Icc 5 k.succ :=
      Finset.insert_Icc_right_eq_Icc_succ ha
    have hn : k.succ ∉ Finset.Icc 5 k := by simp
    rw [← hi, Finset.prod_insert hn, ih, base_eq (by omega)]
    push_cast
    have hkr : 4 ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (k : ℝ) - 2 ≠ 0 := by linarith
    have h3 : (k : ℝ) + 1 - 1 ≠ 0 := by linarith
    have h4 : (k : ℝ) + 1 - 2 ≠ 0 := by linarith
    field_simp
    ring

theorem singular_series_lower (X m : ℕ) (hX : 4 ≤ X) :
    27 / 8 ≤ 9 * ∏ q ∈ (Finset.Icc 5 X).filter Nat.Prime, factor q m := by
  let s := Finset.Icc 5 X
  let p := s.filter Nat.Prime
  have hq : ∀ q ∈ s, 3 < q := by
    intro q h
    have := (Finset.mem_Icc.mp h).1
    omega
  have hA : (3/8 : ℝ) ≤ ∏ q ∈ s, base q := by
    rw [show s = Finset.Icc 5 X from rfl, product_all_integers hX]
    have hr : 4 ≤ (X : ℝ) := by exact_mod_cast hX
    apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))).2
    nlinarith
  have hB : (∏ q ∈ s, base q) ≤ ∏ q ∈ p, base q :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.filter_subset _ _)
      (fun q h => (base_pos_le_one (hq q h)).1.le)
      (fun q h _ => (base_pos_le_one (hq q h)).2)
  have hC : 1 ≤ ∏ q ∈ p.filter (fun q => q ∣ m), ((q : ℝ) - 1) / (q - 3) := by
    apply Finset.one_le_prod₀
    intro q h
    have ltq := hq q (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    have ltq' : (3 : ℝ) < q := by exact_mod_cast ltq
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [singular_series_factorization]
  change _ ≤ (9 * ∏ q ∈ p, base q) * _
  have hB' := hA.trans hB
  calc
    27/8 ≤ (9 * ∏ q ∈ p, base q) := by linarith
    _ ≤ _ := le_mul_of_one_le_right (by linarith) hC

end HalfGapEuler
end

/- Diagonal.  -/
section
open Filter Finset
open scoped Topology

namespace PrimeHalfGap

noncomputable def weight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
noncomputable def width (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (11 / 20 : ℝ)⌋₊
noncomputable def term (m d : ℕ) : ℝ := weight d * weight (m - d) * weight (m + d)
noncomputable def diagonal (M H : ℕ) : ℝ :=
  ∑ m ∈ (Ioc M (M+H)).filter (fun m => 6 ∣ m), ∑ d ∈ Ioc H (2*H), (term m d)^2

lemma width_le {X : ℕ} (hX : 1 ≤ X) : width X ≤ X := by
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (11/20 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at h
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (X : ℝ) ^ (11/20 : ℝ))).trans h

lemma weight_bounds {n X : ℕ} (hX : 5 ≤ X) (hn : n ≤ 5*X) :
    0 ≤ weight n ∧ weight n ≤ 2 * Real.log X := by
  unfold weight
  split_ifs with hp
  · refine ⟨Real.log_natCast_nonneg _, ?_⟩
    have h : n ≤ X^2 := hn.trans (by nlinarith)
    have h' : (n : ℝ) ≤ (X : ℝ)^2 := by exact_mod_cast h
    simpa using Real.log_le_log (Nat.cast_pos.mpr hp.pos) h'
  · exact ⟨by simp, by positivity⟩

theorem diagonal_le (X M H : ℕ) (hX : 5 ≤ X) (hM : M ≤ 2*X) (hH : H ≤ X) :
    diagonal M H ≤ (H : ℝ)^2 * (2 * Real.log X)^6 := by
  classical
  let A := (Ioc M (M+H)).filter (fun m => 6 ∣ m)
  have ha : A.card ≤ H := (card_filter_le ..).trans (by simp)
  have hb : (Ioc H (2*H)).card = H := by rw [Nat.card_Ioc]; omega
  have ht m (hm : m ∈ A) d (hd : d ∈ Ioc H (2*H)) :
      (term m d)^2 ≤ (2 * Real.log X)^6 := by
    have hmh := (mem_Ioc.mp (mem_filter.mp hm).1).2
    have hdh := (mem_Ioc.mp hd).2
    obtain ⟨ha,ha'⟩ := weight_bounds hX (show d ≤ 5*X by omega)
    obtain ⟨hb,hb'⟩ := weight_bounds hX (show m-d ≤ 5*X by omega)
    obtain ⟨hc,hc'⟩ := weight_bounds hX (show m+d ≤ 5*X by omega)
    have hn : 0 ≤ 2 * Real.log X := by positivity
    have ht : term m d ≤ (2 * Real.log X)^3 := by
      dsimp [term]
      rw [pow_succ, pow_two]
      gcongr
    calc
      (term m d)^2 ≤ ((2 * Real.log X)^3)^2 := by
        apply pow_le_pow_left₀ _ ht
        dsimp [term]
        positivity
      _ = _ := by ring
  change (∑ m ∈ A, _) ≤ _
  calc
    _ ≤ ∑ m ∈ A, ∑ _d ∈ Ioc H (2*H), (2 * Real.log X)^6 :=
      sum_le_sum (fun m hm => sum_le_sum (fun d hd => ht m hm d hd))
    _ = (A.card : ℝ) * ((H : ℝ) * (2 * Real.log X)^6) := by simp [hb]
    _ ≤ _ := by rw [pow_two (H : ℝ), mul_assoc]; gcongr

theorem diagonal_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ M ≤ 2*X, diagonal M (width X) ≤ ε * (width X : ℝ)^3 := by
  have h₁ := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num : 0 < (11/20 : ℝ))).bound
    (show 0 < ε / 128 by positivity)
  have h₂ := (tendsto_rpow_atTop (by norm_num : 0 < (11/20 : ℝ))).eventually_ge_atTop 2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h₁, tendsto_natCast_atTop_atTop.eventually h₂,
    eventually_ge_atTop (5 : ℕ)] with X hx hlarge hX
  have hl : 0 ≤ Real.log X := Real.log_natCast_nonneg _
  have hp : 0 ≤ (X : ℝ) ^ (11/20 : ℝ) := by positivity
  change 2 ≤ (X : ℝ) ^ (11/20 : ℝ) at hlarge
  change ‖Real.log X ^ (6 : ℝ)‖ ≤ ε / 128 * ‖(X : ℝ) ^ (11/20 : ℝ)‖ at hx
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp] at hx
  have hw : (X : ℝ) ^ (11/20 : ℝ) ≤ 2 * (width X : ℝ) := by
    have h := Nat.lt_floor_add_one ((X : ℝ) ^ (11/20 : ℝ))
    dsimp [width]
    linarith
  have hi := mul_le_mul_of_nonneg_left hw hε.le
  have hb : (2 * Real.log X)^6 ≤ ε * (width X : ℝ) := by
    rw [mul_pow]
    linarith
  intro M hM
  calc
    _ ≤ _ := diagonal_le X M _ hX hM (width_le (by omega))
    _ ≤ (width X : ℝ)^2 * (ε * (width X : ℝ)) := by gcongr
    _ = _ := by ring

end PrimeHalfGap
end

/- Reduction.  -/
section
open Filter Finset
open scoped Topology
namespace PrimeHalfGap

noncomputable def centers (M H : ℕ) := (Ioc M (M+H)).filter (fun m => 6 ∣ m)
noncomputable def localModel (X m : ℕ) : ℝ :=
  9 * ∏ q ∈ (Icc 5 X).filter Nat.Prime,
    (1 - (if q ∣ m then 1 else 3 : ℝ) / (q : ℝ)) / (1 - 1 / (q : ℝ)) ^ 3
noncomputable def count (H m : ℕ) : ℝ := ∑ d ∈ Ioc H (2*H), term m d
noncomputable def variance (X M H : ℕ) : ℝ :=
  ∑ m ∈ centers M H, (count H m - H * localModel X m)^2
noncomputable def distinctPairs (H m : ℕ) : ℝ :=
  ∑ d ∈ Ioc H (2*H), ∑ e ∈ (Ioc H (2*H)).erase d, term m d * term m e
noncomputable def remainder (X M H : ℕ) : ℝ :=
  ∑ m ∈ centers M H, (distinctPairs H m - 2*(H * localModel X m)*(count H m)
     + (H * localModel X m)^2)

theorem square_count_eq (H m : ℕ) :
    (count H m)^2 = (∑ d ∈ Ioc H (2*H), (term m d)^2) + distinctPairs H m := by
  rw [count, pow_two, sum_mul, distinctPairs, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum, ← add_sum_erase _ (fun e => term m d * term m e) hd, pow_two]

theorem variance_eq (X M H : ℕ) :
    variance X M H = diagonal M H + remainder X M H := by
  unfold variance diagonal remainder centers
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  rw [sub_sq, square_count_eq]
  ring

theorem sufficient_and_necessary :
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      variance X M (width X) ≤ ε * (width X : ℝ)^3) ↔
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      remainder X M (width X) ≤ ε * (width X : ℝ)^3) := by
  constructor
  · intro h ε hε
    obtain ⟨T, hT, hb⟩ := h ε hε
    refine ⟨T, hT, ?_⟩
    intro X hX M hM hM'
    have ht := hb X hX M hM hM'
    rw [variance_eq] at ht
    have hn : 0 ≤ diagonal M (width X) := by unfold diagonal; positivity
    linarith
  · intro h ε hε
    have he : 0 < ε/2 := by linarith
    obtain ⟨T,hT,hb⟩ := h (ε/2) he
    obtain ⟨U,hu⟩ := Filter.eventually_atTop.1 (diagonal_negligible (ε/2) he)
    refine ⟨max T U, hT.trans (le_max_left _ _), ?_⟩
    intro X hX M hM hM'
    have h₁ := hb X ((le_max_left _ _).trans hX) M hM hM'
    have h₂ := hu X ((le_max_right _ _).trans hX) M hM'
    rw [variance_eq]
    linarith

end PrimeHalfGap
end

/- EulerTruncate.  -/
section
open Finset

namespace HalfGapEuler

def primeSupport (X m : ℕ) : Finset ℕ :=
  ((Icc 5 X).filter Nat.Prime).filter (fun p => p ∣ m)

noncomputable def correction (p : ℕ) : ℝ := ((p : ℝ)-1)/(p-3)

noncomputable def Z (X m : ℕ) : ℝ := ∏ p ∈ primeSupport X m, correction p

noncomputable def a (p : ℕ) : ℝ := (correction p)^2 - 1

def tailSets (X w m : ℕ) : Finset (Finset ℕ) :=
  (primeSupport X m).powerset \ (primeSupport w m).powerset

@[simp] theorem mem_primeSupport {p X m : ℕ} :
    p ∈ primeSupport X m ↔ 5 ≤ p ∧ p ≤ X ∧ p.Prime ∧ p ∣ m := by
  simp only [primeSupport, mem_filter, mem_Icc, and_assoc]

theorem localModel_eq_Z (X m : ℕ) : PrimeHalfGap.localModel X m =
    9 * (∏ p ∈ (Icc 5 X).filter Nat.Prime, base p) * Z X m :=
  singular_series_factorization X m

theorem primeSupport_mono {w X : ℕ} (hw : w ≤ X) (m : ℕ) :
    primeSupport w m ⊆ primeSupport X m := by
  intro p hp
  obtain ⟨hp5,hpw,hprime,hdiv⟩ := mem_primeSupport.mp hp
  exact mem_primeSupport.mpr ⟨hp5, hpw.trans hw, hprime, hdiv⟩

theorem one_le_correction {p : ℕ} (hp : 5 ≤ p) : 1 ≤ correction p := by
  have h : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold correction
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem a_bounds {p : ℕ} (hp : 5 ≤ p) : 0 ≤ a p ∧ a p ≤ 20 / p := by
  have h : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < (p : ℝ) := by linarith
  have h3 : 0 < (p : ℝ)-3 := by linarith
  have he : a p = 4*((p:ℝ)-2) / ((p:ℝ)-3)^2 := by
    unfold a correction
    field_simp
    ring
  rw [he]
  constructor
  · exact div_nonneg (by linarith) (sq_nonneg _)
  · rw [div_le_div_iff₀ (sq_pos_of_pos h3) h0]
    nlinarith [sq_nonneg ((p : ℝ)-5)]

theorem squarefree_weight_nonneg {X m : ℕ} {T : Finset ℕ} (hT : T ⊆ primeSupport X m) :
    0 ≤ ∏ p ∈ T, a p :=
  Finset.prod_nonneg fun _ hp => (a_bounds (mem_primeSupport.mp (hT hp)).1).1

theorem one_le_Z (X m : ℕ) : 1 ≤ Z X m :=
  Finset.one_le_prod₀ fun _ hp => one_le_correction (mem_primeSupport.mp hp).1

theorem Z_mono {w X : ℕ} (hw : w ≤ X) (m : ℕ) : Z w m ≤ Z X m :=
  Finset.prod_le_prod_of_subset_of_one_le₀ (primeSupport_mono hw m)
    (fun _ hp => (one_le_correction (mem_primeSupport.mp hp).1).trans' zero_le_one)
    (fun _ hp _ => one_le_correction (mem_primeSupport.mp hp).1)

theorem Z_sub_sq_le {w X : ℕ} (hw : w ≤ X) (m : ℕ) :
    (Z X m - Z w m)^2 ≤ (Z X m)^2 - (Z w m)^2 := by
  have h0 : 0 ≤ Z w m := zero_le_one.trans (one_le_Z w m)
  have hd : 0 ≤ Z X m - Z w m := sub_nonneg.mpr (Z_mono hw m)
  nlinarith [mul_nonneg h0 hd]

theorem Z_sq_eq (X m : ℕ) : (Z X m)^2 =
    ∑ T ∈ (primeSupport X m).powerset, ∏ p ∈ T, a p := by
  rw [← Finset.prod_one_add]
  unfold Z a
  rw [← Finset.prod_pow]
  simp

theorem Z_sq_sub_eq {w X : ℕ} (hw : w ≤ X) (m : ℕ) :
    (Z X m)^2 - (Z w m)^2 = ∑ T ∈ tailSets X w m, ∏ p ∈ T, a p := by
  rw [Z_sq_eq, Z_sq_eq, sub_eq_iff_eq_add]
  exact (Finset.sum_sdiff (Finset.powerset_mono.mpr (primeSupport_mono hw m))).symm

theorem mem_tailSets_iff {X w m : ℕ} {T : Finset ℕ} :
    T ∈ tailSets X w m ↔ T ⊆ primeSupport X m ∧ ∃ p ∈ T, w < p := by
  classical
  simp only [tailSets, mem_sdiff, mem_powerset]
  constructor
  · rintro ⟨hT, hbad⟩
    refine ⟨hT, ?_⟩
    by_contra! hsmall
    apply hbad
    intro p hp
    obtain ⟨hl, _, hpr, hd⟩ := mem_primeSupport.mp (hT hp)
    exact mem_primeSupport.mpr ⟨hl, hsmall p hp, hpr, hd⟩
  · rintro ⟨hT, p, hp, hlarge⟩
    exact ⟨hT, fun h => hlarge.not_ge (mem_primeSupport.mp (h hp)).2.1⟩

theorem tailSet_divisor {X w m : ℕ} {T : Finset ℕ} (h : T ∈ tailSets X w m) :
    T.Nonempty ∧ Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ∣ m := by
  obtain ⟨hT, p, hp, _⟩ := mem_tailSets_iff.mp h
  have hpr : ∀ q ∈ T, Nat.Prime q := fun q hq => (mem_primeSupport.mp (hT hq)).2.2.1
  have he := Nat.primeFactors_prod hpr
  have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ T, p)
  rw [he] at hsq
  refine ⟨⟨p,hp⟩, hsq, ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  have hsub : T ⊆ m.primeFactors := by
    intro q hq
    exact (Nat.mem_primeFactors_of_ne_zero hm).mpr ⟨hpr q hq, (mem_primeSupport.mp (hT hq)).2.2.2⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)

theorem mem_tailSets_iff_dvd {X w m : ℕ} {T : Finset ℕ} :
    T ∈ tailSets X w m ↔ T ∈ tailSets X w 0 ∧ (∏ p ∈ T, p) ∣ m := by
  constructor
  · intro h
    obtain ⟨hT, hex⟩ := mem_tailSets_iff.mp h
    refine ⟨mem_tailSets_iff.mpr ⟨?_, hex⟩, (tailSet_divisor h).2.2⟩
    intro p hp
    obtain ⟨hl, hu, hp', _⟩ := mem_primeSupport.mp (hT hp)
    exact mem_primeSupport.mpr ⟨hl, hu, hp', dvd_zero _⟩
  · rintro ⟨h, hd⟩
    obtain ⟨hT, hex⟩ := mem_tailSets_iff.mp h
    refine mem_tailSets_iff.mpr ⟨?_, hex⟩
    intro p hp
    obtain ⟨hl, hu, hp', _⟩ := mem_primeSupport.mp (hT hp)
    exact mem_primeSupport.mpr ⟨hl, hu, hp', (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp).trans hd⟩

theorem Z_sq_sub_eq_indicator {w X : ℕ} (hw : w ≤ X) (m : ℕ) :
    (Z X m)^2 - (Z w m)^2 =
      ∑ T ∈ tailSets X w 0, if (∏ p ∈ T, p) ∣ m then (∏ p ∈ T, a p) else 0 := by
  classical
  rw [Z_sq_sub_eq hw, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext T
  simpa only [Finset.mem_filter] using (mem_tailSets_iff_dvd (X := X) (w := w) (m := m) (T := T))

theorem tailSet_prod_injective {X w m : ℕ} :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (tailSets X w m : Set (Finset ℕ)) := by
  intro T hT U hU he
  have ht := (mem_tailSets_iff.mp hT).1
  have hu := (mem_tailSets_iff.mp hU).1
  simpa only [Nat.primeFactors_prod (fun _ hp => (mem_primeSupport.mp (ht hp)).2.2.1),
    Nat.primeFactors_prod (fun _ hp => (mem_primeSupport.mp (hu hp)).2.2.1)]
    using congrArg Nat.primeFactors he

theorem tailSet_prod_gt {X w m : ℕ} {T : Finset ℕ} (hT : T ∈ tailSets X w m) :
    w < ∏ p ∈ T, p := by
  obtain ⟨hsub, p, hp, hbig⟩ := mem_tailSets_iff.mp hT
  have hz : 0 < ∏ n ∈ T, n := Finset.prod_pos fun _ hn => (mem_primeSupport.mp (hsub hn)).2.2.1.pos
  exact hbig.trans_le (Nat.le_of_dvd hz (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp))

end HalfGapEuler
end

/- ModelDifference.  -/
section
open Finset Filter
namespace HalfGapEuler

theorem model_pointwise {w X : ℕ} (hw : 5 ≤ w) (hx : w ≤ X) (m : ℕ) :
    (PrimeHalfGap.localModel X m - PrimeHalfGap.localModel w m)^2 ≤
      162 * ((Z X m)^2 - (Z w m)^2 + (6/(w:ℝ))^2*(Z X m)^2) := by
  have hX := B_bounds X
  have hd := B_diff_simple hw hx
  have hz := Z_mono hx m
  have hpos := one_le_Z w m
  have hd' : (B w - B X)^2 ≤ (6/(w:ℝ))^2 := pow_le_pow_left₀ hd.1 hd.2 _
  have hz' : (Z w m)^2 ≤ (Z X m)^2 := pow_le_pow_left₀ (by linarith) hz _
  have hb' : (B X)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hX.1 hX.2 2
  let u := B X * (Z X m - Z w m)
  let v := (B w - B X) * Z w m
  have hu : u^2 ≤ (Z X m)^2 - (Z w m)^2 := by
    dsimp [u]; rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hb').trans (Z_sub_sq_le hx m)
  have hv : v^2 ≤ (6/(w:ℝ))^2 * (Z X m)^2 := by
    dsimp [v]; rw [mul_pow]
    exact mul_le_mul hd' hz' (sq_nonneg _) (sq_nonneg _)
  have he : PrimeHalfGap.localModel X m - PrimeHalfGap.localModel w m = 9*(u-v) := by
    simp only [localModel_eq_Z]; change 9*B X*Z X m - 9*B w*Z w m = _
    dsimp [u,v]; ring
  rw [he]
  nlinarith only [sq_nonneg (u+v), hu, hv]

theorem model_window {w X : ℕ} (hw : 5 ≤ w) (hx : w ≤ X) (M H : ℕ) :
    (∑ m ∈ PrimeHalfGap.centers M H, (PrimeHalfGap.localModel X m - PrimeHalfGap.localModel w m)^2)
    ≤ 162 * ((∑ m ∈ Ioc M (M+H), ((Z X m)^2 - (Z w m)^2)) +
      (6/(w:ℝ))^2 * ∑ m ∈ Ioc M (M+H), (Z X m)^2) := by
  classical
  calc
    _ ≤ ∑ m ∈ Ioc M (M+H), (PrimeHalfGap.localModel X m - PrimeHalfGap.localModel w m)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => sq_nonneg _)
    _ ≤ ∑ m ∈ Ioc M (M+H), 162 * ((Z X m)^2 - (Z w m)^2 + (6/(w:ℝ))^2*(Z X m)^2) :=
      sum_le_sum (fun m _ => model_pointwise hw hx m)
    _ = _ := by rw [← mul_sum, sum_add_distrib, ← mul_sum]

end HalfGapEuler
end

/- FrozenBridge.  -/
section
open Filter Finset
namespace PrimeHalfGap

theorem frozen_iff_distinct_estimate : (by
  classical
  exact
    let H : ℕ → ℕ := fun X => ⌊Real.rpow (X : ℝ) (11 / 20 : ℝ)⌋₊
    let w : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
    let R : ℕ → ℕ → ℝ := fun X m =>
      ∑ d ∈ Finset.Ioc (H X) (2 * H X), w d * w (m - d) * w (m + d)
    let S : ℕ → ℕ → ℝ := fun X m =>
      9 * ∏ q ∈ (Finset.Icc 5 X).filter Nat.Prime,
        (1 - (if q ∣ m then 1 else 3 : ℝ) / (q : ℝ)) /
          (1 - 1 / (q : ℝ)) ^ 3
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ M : ℕ, X ≤ M → M ≤ 2 * X →
        (∑ m ∈ (Finset.Ioc M (M + H X)).filter (fun m => 6 ∣ m),
          (R X m - (H X : ℝ) * S X m) ^ 2) ≤ ε * (H X : ℝ) ^ 3) ↔
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      remainder X M (width X) ≤ ε * (width X : ℝ)^3) := by
  exact sufficient_and_necessary

end PrimeHalfGap
end

/- VarianceTransfer.  -/
section
open Filter Finset

namespace PrimeHalfGap

noncomputable def modelDifference (u v M H : ℕ) : ℝ :=
  ∑ m ∈ centers M H, (localModel u m - localModel v m)^2

def TruncationControl : Prop :=
  ∀ η : ℝ, 0 < η → ∃ w₀ : ℕ, ∀ w ≥ w₀,
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2 * X →
      modelDifference X w M (width X) ≤ η * (width X : ℝ)

def FixedModelEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ W : ℕ, ∃ w ≥ W,
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2 * X →
      variance w M (width X) ≤ ε * (width X : ℝ)^3

theorem modelDifference_comm (u v M H : ℕ) :
    modelDifference u v M H = modelDifference v u M H := by
  unfold modelDifference
  exact sum_congr rfl fun _ _ => by ring

theorem variance_change_cutoff (u v M H : ℕ) :
    variance u M H ≤ 2 * variance v M H + 2 * (H : ℝ)^2 * modelDifference u v M H := by
  unfold variance modelDifference
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro m _
  nlinarith only [sq_nonneg
    (count H m - (H : ℝ) * localModel v m + H * (localModel u m - localModel v m))]

private theorem change_cutoff_at_error {ε : ℝ} {u v M H : ℕ}
    (hv : variance v M H ≤ (ε / 4) * (H : ℝ)^3)
    (hd : modelDifference u v M H ≤ (ε / 4) * (H : ℝ)) :
    variance u M H ≤ ε * (H : ℝ)^3 := by
  calc
    _ ≤ _ := variance_change_cutoff u v M H
    _ ≤ 2 * ((ε / 4) * (H : ℝ)^3) + 2 * (H : ℝ)^2 * ((ε / 4) * (H : ℝ)) := by
      gcongr
    _ = _ := by ring

theorem frozen_iff_fixed_model (hc : TruncationControl) :
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧
      ∀ X ≥ X₀, ∀ M : ℕ, X ≤ M → M ≤ 2 * X →
        variance X M (width X) ≤ ε * (width X : ℝ)^3) ↔ FixedModelEstimate := by
  constructor
  · intro h ε hε W
    have hq : 0 < ε / 4 := by positivity
    obtain ⟨w₀, hw⟩ := hc (ε / 4) hq
    obtain ⟨T, _, hT⟩ := h (ε / 4) hq
    refine ⟨max W w₀, le_max_left _ _, ?_⟩
    filter_upwards [hw (max W w₀) (le_max_right _ _), eventually_ge_atTop T] with X hd hX
    intro M hM hM'
    apply change_cutoff_at_error (v := X) (hT X hX M hM hM')
    rw [modelDifference_comm]
    exact hd M hM hM'
  · intro h ε hε
    have hq : 0 < ε / 4 := by positivity
    obtain ⟨w₀, hw⟩ := hc (ε / 4) hq
    obtain ⟨w, hww₀, hv⟩ := h (ε / 4) hq w₀
    have hfull : ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2 * X →
        variance X M (width X) ≤ ε * (width X : ℝ)^3 := by
      filter_upwards [hv, hw w hww₀] with X hvX hdX
      intro M hM hM'
      exact change_cutoff_at_error (hvX M hM hM') (hdX M hM hM')
    obtain ⟨T, hT⟩ := eventually_atTop.1 hfull
    exact ⟨max 10 T, le_max_left _ _, fun X hX => hT X ((le_max_right _ _).trans hX)⟩

end PrimeHalfGap
end

/- ModelScale.  -/
section
open Finset Filter
namespace HalfGapEuler

theorem quarter_negligible (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (3*(X:ℝ))^(1/4:ℝ) ≤ δ * (PrimeHalfGap.width X : ℝ) := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/10)).comp tendsto_natCast_atTop_atTop
  have hc : 0 < (3:ℝ)^(1/4:ℝ) := by positivity
  have hh := ht.eventually (gt_mem_nhds (show 0 < δ/(2*(3:ℝ)^(1/4:ℝ)) by positivity))
  filter_upwards [hh, eventually_ge_atTop (4:ℕ)] with X h hX
  have hx : 4 ≤ (X:ℝ) := by exact_mod_cast hX
  have hpos : (0:ℝ) < X := by linarith
  change (X:ℝ)^(-(3/10):ℝ) < δ/(2*(3:ℝ)^(1/4:ℝ)) at h
  have hbig : 2 ≤ (X:ℝ)^(11/20:ℝ) := by
    calc
      (2:ℝ) = (4:ℝ)^(1/2:ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
      _ ≤ (X:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hfloor := Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ))
  have hwidth : (X:ℝ)^(11/20:ℝ)/2 ≤ (PrimeHalfGap.width X:ℝ) := by
    unfold PrimeHalfGap.width; linarith
  have hr : (X:ℝ)^(1/4:ℝ) / (X:ℝ)^(11/20:ℝ) = (X:ℝ)^(-(3/10):ℝ) := by
    rw [← Real.rpow_sub hpos]; norm_num
  rw [← hr, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  rw [Real.mul_rpow (by norm_num) hpos.le]
  nlinarith only [h.le, mul_le_mul_of_nonneg_left hwidth hd.le]

theorem model_scalar {w H R C : ℝ} (hw : 6 ≤ w) (hH : 0 ≤ H) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    162*(C*(H/w+R)+(6/w)^2*(C*(H+R))) ≤ (10000*C)*(H/w + R) := by
  have hw0 : 0 < w := by linarith
  have h6 : 0 ≤ 6/w := by positivity
  have h1 : 6/w ≤ 1 := (div_le_one hw0).mpr hw
  have hs : (6/w)^2 ≤ 6/w := by nlinarith [mul_nonneg h6 (sub_nonneg.mpr h1)]
  have m1 : (6/w)^2 * H ≤ 6*(H/w) := by
    calc
      _ ≤ (6/w)*H := mul_le_mul_of_nonneg_right hs hH
      _ = _ := by ring
  have m2 := mul_le_mul_of_nonneg_right (hs.trans h1) hR
  have hHw : 0 ≤ H/w := by positivity
  have p : 162*((H/w+R)+(6/w)^2*(H+R)) ≤ 10000*(H/w+R) := by nlinarith only [m1,m2,hHw,hR]
  convert mul_le_mul_of_nonneg_left p hC using 1 <;> ring

theorem truncation_from_moments {C : ℝ} (hC : 0 < C)
    (h₁ : ∀ (w X M H : ℕ), 1 ≤ w → w ≤ X → M ≤ 2*X → H ≤ X →
      (∑ m ∈ Ioc M (M+H), ((Z X m)^2 - (Z w m)^2)) ≤ C*((H:ℝ)/w+(3*(X:ℝ))^(1/4:ℝ)))
    (h₂ : ∀ (X M H : ℕ), 1 ≤ X → M ≤ 2*X → H ≤ X →
      (∑ m ∈ Ioc M (M+H), (Z X m)^2) ≤ C*((H:ℝ)+(3*(X:ℝ))^(1/4:ℝ))) :
    PrimeHalfGap.TruncationControl := by
  intro η hη
  let K : ℝ := 10000*C
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨W,hW⟩ := exists_nat_gt (2*K/η)
  refine ⟨max 6 W, ?_⟩
  intro w hw
  have h6 : 6 ≤ w := (le_max_left ..).trans hw
  have hw' : 2*K/η ≤ (w:ℝ) := hW.le.trans (by exact_mod_cast ((le_max_right ..).trans hw : W ≤ w))
  have hw0 : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hkw : K/(w:ℝ) ≤ η/2 := by
    rw [div_le_iff₀ hw0]
    have t := (div_le_iff₀ hη).mp hw'; linarith
  filter_upwards [quarter_negligible (η/(2*K)) (by positivity), eventually_ge_atTop w] with X hR hx
  intro M hM hM'
  let H := PrimeHalfGap.width X
  have hh : H ≤ X := PrimeHalfGap.width_le (by omega)
  let R := (3*(X:ℝ))^(1/4:ℝ)
  have t₁ := h₁ w X M H (by omega) hx hM' hh
  have t₂ := h₂ X M H (by omega) hM' hh
  have hb := model_window (w := w) (X := X) (by omega) hx M H
  change _ ≤ η*(H:ℝ)
  calc
    _ ≤ _ := hb
    _ ≤ 162*(C*((H:ℝ)/w+R)+(6/(w:ℝ))^2*(C*((H:ℝ)+R))) := by gcongr
    _ ≤ K*((H:ℝ)/w + R) := model_scalar (by exact_mod_cast h6) (by positivity) (by dsimp [R]; positivity) hC.le
    _ = (K/w)*(H:ℝ) + K*R := by ring
    _ ≤ (η/2)*(H:ℝ) + K*((η/(2*K))*(H:ℝ)) := by
      apply add_le_add (mul_le_mul_of_nonneg_right hkw (by positivity))
      exact mul_le_mul_of_nonneg_left hR hK.le
    _ = _ := by field_simp; ring

end HalfGapEuler
end

/- DivisorAverage.  -/
section
open Finset
open scoped BigOperators

namespace HalfGapDivisors

def count (M H d : ℕ) : ℕ := ((Ioc M (M + H)).filter (d ∣ ·)).card

theorem count_add_prefix (M H d : ℕ) : M / d + count M H d = (M + H) / d := by
  have hu := Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le M) (Nat.le_add_right M H)
  have hD : Disjoint ((Ioc 0 M).filter (d ∣ ·)) ((Ioc M (M + H)).filter (d ∣ ·)) := by
    simp only [Finset.disjoint_left]
    intro n h h'
    exact (not_lt_of_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2)
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp h').1).1
  have he := congrArg (fun s : Finset ℕ => (s.filter (d ∣ ·)).card) hu
  simpa only [Finset.filter_union, Finset.card_union_of_disjoint hD,
    Nat.Ioc_filter_dvd_card_eq_div, count] using he

theorem count_bounds (M H d : ℕ) (hd : 0 < d) :
    (H : ℝ) / d - 1 ≤ count M H d ∧ (count M H d : ℝ) ≤ (H : ℝ) / d + 1 := by
  have hC : ((M / d : ℕ) : ℝ) + (count M H d : ℝ) = (((M + H) / d : ℕ) : ℝ) :=
    by exact_mod_cast count_add_prefix M H d
  have h₁ : ((M % d : ℕ) : ℝ) + (d : ℝ) * ((M / d : ℕ) : ℝ) = M :=
    by exact_mod_cast Nat.mod_add_div M d
  have h₂ : (((M + H) % d : ℕ) : ℝ) + (d : ℝ) * (((M + H) / d : ℕ) : ℝ) = (M : ℝ) + H :=
    by exact_mod_cast Nat.mod_add_div (M + H) d
  have r₁ : ((M % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt M hd
  have r₂ : (((M + H) % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt (M + H) hd
  have e : (count M H d : ℝ) * d - H = ((M % d : ℕ) : ℝ) - (((M + H) % d : ℕ) : ℝ) := by
    linear_combination (d : ℝ) * hC + h₂ - h₁
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hd']
    nlinarith only [e, r₂, Nat.cast_nonneg (α := ℝ) (M % d)]
  · rw [← sub_le_iff_le_add, le_div_iff₀ hd']
    nlinarith only [e, r₁, Nat.cast_nonneg (α := ℝ) ((M + H) % d)]

theorem prod_dvd_iff (s : Finset ℕ) (m : ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ∣ m ↔ ∀ p ∈ s, p ∣ m := by
  constructor
  · intro h p hps
    exact (Finset.dvd_prod_of_mem id hps).trans h
  · intro h
    by_cases hm : m = 0
    · simp [hm]
    have hs : s ⊆ m.primeFactors := fun p hp' => Nat.mem_primeFactors.mpr ⟨hp p hp', h p hp', hm⟩
    exact (Finset.prod_dvd_prod_of_subset s m.primeFactors id hs).trans m.prod_primeFactors_dvd

theorem window_dvd_le {M H X m d : ℕ} (hM : M ≤ 2 * X) (hH : H ≤ X)
    (hm : m ∈ Ioc M (M + H)) (hdm : d ∣ m) : d ≤ 3 * X := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
  have h := Nat.le_of_dvd (show 0 < m by omega) hdm
  omega

theorem weighted_identity {ι : Type*} (A : Finset ι) (D : ι → ℕ) (a : ι → ℝ)
    (M H : ℕ) :
    (∑ m ∈ Ioc M (M + H), ∑ i ∈ A, if D i ∣ m then a i else 0) =
      ∑ i ∈ A, a i * count M H (D i) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  simp [count, mul_comm]

theorem weighted_bounds {ι : Type*} (A : Finset ι) (D : ι → ℕ) (a : ι → ℝ)
    (M H : ℕ) (hd : ∀ i ∈ A, 0 < D i) (ha : ∀ i ∈ A, 0 ≤ a i) :
    (∑ i ∈ A, a i * ((H : ℝ) / D i - 1)) ≤
      (∑ m ∈ Ioc M (M + H), ∑ i ∈ A, if D i ∣ m then a i else 0) ∧
    (∑ m ∈ Ioc M (M + H), ∑ i ∈ A, if D i ∣ m then a i else 0) ≤
      ∑ i ∈ A, a i * ((H : ℝ) / D i + 1) := by
  rw [weighted_identity]
  exact ⟨sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (count_bounds M H _ (hd i hi)).1 (ha i hi),
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (count_bounds M H _ (hd i hi)).2 (ha i hi)⟩

theorem truncate_weighted {ι : Type*} (A : Finset ι) (D : ι → ℕ) (a : ι → ℝ)
    {M H X : ℕ} (hM : M ≤ 2 * X) (hH : H ≤ X) :
    (∑ m ∈ Ioc M (M + H), ∑ i ∈ A, if D i ∣ m then a i else 0) =
    (∑ m ∈ Ioc M (M + H), ∑ i ∈ A.filter (fun i => D i ≤ 3*X), if D i ∣ m then a i else 0) := by
  classical
  apply sum_congr rfl
  intro m hm
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hi'
  exact ite_eq_right fun h => hi' (mem_filter.mpr ⟨hi, window_dvd_le hM hH hm h⟩)

end HalfGapDivisors
end
