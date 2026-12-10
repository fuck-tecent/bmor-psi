import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Spec
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## Elementary facts on the objects -/

lemma sN_nonneg (N : ℕ) : 0 ≤ sN N := by
  unfold sN
  exact Finset.sum_nonneg (fun p _ => by positivity)

lemma C2_nonneg : 0 ≤ C2 := by
  unfold C2
  apply tprod_nonneg
  intro p
  split_ifs with h
  · have hp : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast h.2
    have h1 : (1:ℝ) ≤ ((p:ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p:ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h1
    linarith
  · norm_num

lemma Sstar_nonneg (N : ℕ) : 0 ≤ Sstar N := by
  unfold Sstar
  apply mul_nonneg (mul_nonneg (by norm_num) C2_nonneg)
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  apply div_nonneg <;> linarith

lemma lt_pR (R : ℝ) : R < (pR R : ℝ) := by
  have hne : {p : ℕ | Nat.Prime p ∧ R < (p:ℝ)}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (⌈R⌉₊ + 1)
    refine ⟨p, hp2, ?_⟩
    have h1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have h2 : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ (p:ℝ) := by exact_mod_cast hp1
    push_cast at h2
    linarith
  exact (Nat.sInf_mem hne).2

/-- the common lower bound `Q` for `Rq` -/
def Qr (R : ℝ) : ℝ := min (R + 1) ((R + (pR R : ℝ)) / 2)

lemma R_lt_Qr (R : ℝ) : R < Qr R := by
  unfold Qr
  have := lt_pR R
  apply lt_min <;> linarith

lemma Qr_le_Rq (flat : Bool) (R : ℝ) : Qr R ≤ Rq flat R := by
  unfold Qr Rq
  cases flat
  · simp only [Bool.false_eq_true, if_false]; exact min_le_right _ _
  · simp only [if_true]; exact min_le_left _ _

lemma R_le_Rq (flat : Bool) (R : ℝ) : R ≤ Rq flat R :=
  (R_lt_Qr R).le.trans (Qr_le_Rq flat R)

/-! ## The size of `s_N` (Mertens) -/

lemma sN_le_split (N : ℕ) (hN : N ≠ 0) (Y : ℝ) (hY : 2 ≤ Y) :
    sN N ≤ Erdos12Proof.primeReciprocalSum Y + Real.log (N:ℝ) / (Y * Real.log 2) := by
  have hY0 : 0 < Y := by linarith
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hd0 : 0 < Y * Real.log 2 := mul_pos hY0 hl2
  set D := N.primeFactors.filter (fun p => 2 < p) with hD
  have hsmall : (∑ p ∈ D, if (p : ℝ) ≤ Y then 1/(p : ℝ) else 0) ≤
      Erdos12Proof.primeReciprocalSum Y := by
    rw [← Finset.sum_filter]
    unfold Erdos12Proof.primeReciprocalSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpD, hpy⟩ := Finset.mem_filter.mp hp
      have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpD).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpP.pos, ?_⟩, hpP⟩
      exact (Nat.le_floor_iff hY0.le).mpr hpy
    · intro p _ _
      positivity
  have hlogs : (∑ p ∈ D, Real.log (p : ℝ)) ≤ Real.log (N : ℝ) := by
    have h1 : (∑ p ∈ D, Real.log (p : ℝ)) ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun p _ _ => Real.log_natCast_nonneg p)
    refine h1.trans ?_
    rw [← Real.log_prod (fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod]
    apply Real.log_le_log
    · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have hpwise (p : ℕ) (hp : p ∈ D) :
      1/(p : ℝ) ≤ (if (p : ℝ) ≤ Y then 1/(p : ℝ) else 0) +
        Real.log (p : ℝ)/(Y*Real.log 2) := by
    have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    by_cases hpy : (p : ℝ) ≤ Y
    · rw [if_pos hpy]
      have hn := div_nonneg (Real.log_natCast_nonneg p) hd0.le
      linarith
    · rw [if_neg hpy, zero_add]
      calc
        1/(p : ℝ) ≤ 1/Y := one_div_le_one_div_of_le hY0 (le_of_not_ge hpy)
        _ = Real.log 2/(Y*Real.log 2) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right
          (Real.log_le_log (by norm_num) (by exact_mod_cast hpP.two_le)) hd0.le
  calc
    sN N = ∑ p ∈ D, 1/(p:ℝ) := rfl
    _ ≤ ∑ p ∈ D, ((if (p : ℝ) ≤ Y then 1/(p : ℝ) else 0) +
        Real.log (p : ℝ)/(Y*Real.log 2)) := Finset.sum_le_sum hpwise
    _ = (∑ p ∈ D, if (p : ℝ) ≤ Y then 1/(p : ℝ) else 0) +
        (∑ p ∈ D, Real.log (p : ℝ))/(Y*Real.log 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ _ := add_le_add hsmall (div_le_div_of_nonneg_right hlogs hd0.le)

/-- `s_N^2 = o(log log N)`. -/
lemma sN_sq_small (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    1 ≤ Real.log (Real.log (N:ℝ)) ∧ sN N ^ 2 ≤ δ * Real.log (Real.log (N:ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := Erdos12Proof.prime_reciprocal_error_bound
  set C' : ℝ := C + 1 / Real.log 2 with hC'
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (c := δ / 4) (by positivity)
  have hev : ∀ᶠ u : ℝ in atTop, 1 ≤ u ∧ ‖Real.log u ^ 2‖ ≤ δ / 4 * ‖id u‖ ∧
      2 * C' ^ 2 ≤ δ / 2 * u := by
    filter_upwards [eventually_ge_atTop (1:ℝ), hlo,
      eventually_ge_atTop (4 * C' ^ 2 / δ)] with u h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    rw [div_le_iff₀ hδ] at h3
    linarith
  have htend : Tendsto (fun N : ℕ => Real.log (Real.log (N:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (htend.eventually hev)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₀ N hN
  set u := Real.log (Real.log (N:ℝ)) with hu
  refine ⟨h1, ?_⟩
  have hx : 1 < Real.log (N:ℝ) := by
    by_contra hcon
    push_neg at hcon
    have : u ≤ 0 := by
      rw [hu]
      exact Real.log_nonpos (Real.log_natCast_nonneg N) hcon
    linarith
  have hx2 : 2 ≤ Real.log (N:ℝ) := by
    have he : Real.exp 1 ≤ Real.log (N:ℝ) := by
      rw [← Real.exp_log (by linarith : 0 < Real.log (N:ℝ))]
      exact Real.exp_le_exp.mpr h1
    have := Real.exp_one_gt_d9
    linarith
  have hN0 : N ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hsplit := sN_le_split N hN0 (Real.log (N:ℝ)) hx2
  have htail : Real.log (N:ℝ) / (Real.log (N:ℝ) * Real.log 2) = 1 / Real.log 2 := by
    field_simp
  rw [htail] at hsplit
  have hmer := (abs_le.mp (hC (Real.log (N:ℝ)) hx2)).2
  have hs : sN N ≤ Real.log u + C' := by rw [hC']; linarith
  have hs0 := sN_nonneg N
  have hsq : sN N ^ 2 ≤ (Real.log u + C') ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have hlog2 : Real.log u ^ 2 ≤ δ / 4 * u := by
    have hu0 : 0 ≤ u := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg hu0] at h2
    exact h2
  nlinarith [sq_nonneg (Real.log u - C')]

/-- `s_N ≤ τ L₂` and `s_N^2 ≤ τ L₂` for large `N`. -/
lemma sN_small (τ : ℝ) (hτ : 0 < τ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    1 ≤ Real.log (Real.log (N:ℝ)) ∧ sN N ≤ τ * Real.log (Real.log (N:ℝ)) ∧
      sN N ^ 2 ≤ τ * Real.log (Real.log (N:ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := sN_sq_small (min τ (τ ^ 2)) (lt_min hτ (by positivity))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  set L := Real.log (Real.log (N:ℝ))
  have hs0 := sN_nonneg N
  have ha : sN N ^ 2 ≤ τ * L := h2.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hb : sN N ^ 2 ≤ τ ^ 2 * L := h2.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
  refine ⟨h1, ?_, ha⟩
  have hc : sN N ^ 2 ≤ (τ * L) ^ 2 := by
    have : τ ^ 2 * L ≤ τ ^ 2 * L ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg τ); nlinarith
    nlinarith
  exact (pow_le_pow_iff_left₀ hs0 (by positivity) two_ne_zero).mp hc

/-- `α = r'/m ≤ Rq` once `s_N ≤ τ_R L₂`. -/
lemma alpha_le (R : ℝ) (hR : 0 < R) (flat : Bool) {L s r : ℝ} (hL : 1 ≤ L)
    (hs : s ≤ (Qr R - R) / Qr R * L) (hr : r ≤ R * L) :
    0 < L - s ∧ r / (L - s) ≤ Rq flat R := by
  have hQ := R_lt_Qr R
  have hQ0 : 0 < Qr R := by linarith
  have hkey : Qr R * s ≤ (Qr R - R) * L := by
    have := mul_le_mul_of_nonneg_left hs hQ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hQ0.ne'] at this
  have hm : 0 < L - s := by nlinarith
  refine ⟨hm, ?_⟩
  rw [div_le_iff₀ hm]
  have : r ≤ Qr R * (L - s) := by nlinarith
  exact this.trans (mul_le_mul_of_nonneg_right (Qr_le_Rq flat R) hm.le)

/-! ## `main_of_decomp` -/

lemma lam_bound (lam : ℝ) (hlam : 0 < lam) :
    lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) ≤ 162 * lam := by
  set u : ℝ := 1 / (3 * lam) with hu
  have hu0 : 0 < u := by positivity
  have he : u ^ 3 / 6 ≤ Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu0.le 3
    simpa [Nat.factorial] using this
  have hneg : Real.exp (-1 / (3 * lam)) = (Real.exp u)⁻¹ := by
    rw [← Real.exp_neg, hu, neg_div]
  rw [hneg, ← div_eq_mul_inv]
  calc lam⁻¹ ^ 2 / Real.exp u ≤ lam⁻¹ ^ 2 / (u ^ 3 / 6) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) he
    _ = 162 * lam := by
        rw [hu]; field_simp; ring

lemma main_core {π S H A η err K K1 ε' : ℝ} (hH : 0 ≤ H) (hA0 : 0 ≤ A) (hA1 : A ≤ K1)
    (hη : 0 ≤ η) (herr : 0 ≤ err) (hK : 0 ≤ K)
    (h1 : |S - H * ((1 - 2 * η) * A)| ≤ (err + ε') * H) (h2 : S ≤ π + ε' * H)
    (h3 : π ≤ S + (err + K * η + ε') * H) :
    |π - H * A| ≤ (2 * err + (K + 2 * K1) * η + 2 * ε') * H := by
  have h1' := abs_le.mp h1
  have hp1 : 0 ≤ η * (H * A) := mul_nonneg hη (mul_nonneg hH hA0)
  have hp2 : η * (H * A) ≤ η * (H * K1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 hH) hη
  have hp3 : 0 ≤ err * H := mul_nonneg herr hH
  have hp4 : 0 ≤ K * η * H := mul_nonneg (mul_nonneg hK hη) hH
  have hp5 : 0 ≤ K1 * η * H := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

theorem main_of_decomp_proof (hE : BlkEuler) (hD : BlkDecomp) : BlkMain := by
  intro R hR
  obtain ⟨K1, hK1, hE'⟩ := hE R hR
  obtain ⟨γ, hγ, K, hK, hD'⟩ := hD R hR
  refine ⟨γ / 3, by positivity, 2 * K, by positivity, ?_⟩
  intro ε hε
  set η : ℝ := min (1/4) (ε / (4 * (K + 2 * K1))) with hηdef
  set lam : ℝ := min (1/8) (ε / (1296 * K)) with hlamdef
  have hK0 : 0 < K := by linarith
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hD' η hη0 (min_le_left _ _) lam hlam0 (min_le_left _ _) (ε / 8)
    (by positivity)
  set τ : ℝ := (Qr R - R) / Qr R with hτdef
  have hQ := R_lt_Qr R
  have hτ0 : 0 < τ := div_pos (by linarith) (by linarith)
  obtain ⟨N₂, hN₂⟩ := sN_small τ hτ0
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN flat hdiv j hj1 hjR
  obtain ⟨hL1, hsτ, _⟩ := hN₂ N (le_of_max_le_right hN)
  obtain ⟨W, _, h1120, hle, hge⟩ := hN₁ N (le_of_max_le_left hN) flat hdiv j hj1 hjR
  set r : ℕ := j - 1 - varpi N with hr
  have hrR : (r:ℝ) ≤ R * Real.log (Real.log (N:ℝ)) := by
    have : ((r:ℕ):ℝ) = (j:ℝ) - 1 - (varpi N : ℝ) := by
      rw [hr]
      have h3 : varpi N + 1 ≤ j := by omega
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [this]; exact hjR
  obtain ⟨hm, hαR⟩ := alpha_le R hR flat hL1 hsτ hrR
  have hmN : mN N = Real.log (Real.log (N:ℝ)) - sN N := rfl
  have hN1 : 1 ≤ N := by
    by_contra hcon
    push_neg at hcon
    interval_cases N
    norm_num at hL1
  have hα0 : 0 ≤ (r:ℝ) / mN N := by rw [hmN]; positivity
  obtain ⟨_, hAlo, hAhi⟩ := (hE' flat N hN1 hdiv).1 ((r:ℝ) / mN N) hα0 (by rw [hmN]; exact hαR)
  have hK1pos : 0 < 1 / K1 := by positivity
  have hH : 0 ≤ Hstar N r := by
    unfold Hstar
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg (Sstar_nonneg N) (Nat.cast_nonneg _))
      apply pow_nonneg; rw [← hmN] at hm; exact hm.le
    · positivity
  have hcore := main_core (π := (piSel flat j N : ℝ)) hH (hK1pos.le.trans hAlo) hAhi hη0.le
    (by positivity) hK0.le h1120 hle hge
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hH)
  have hlb := lam_bound lam hlam0
  have hlam1 : lam ≤ ε / (1296 * K) := min_le_right _ _
  have hη1 : η ≤ ε / (4 * (K + 2 * K1)) := min_le_right _ _
  have hA : 2 * (K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam))) ≤ ε / 4 := by
    have : 2 * (K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam))) ≤ 2 * K * (162 * lam) := by
      rw [mul_assoc K, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hlb (by positivity)
    have h2 : 2 * K * (162 * lam) ≤ 2 * K * (162 * (ε / (1296 * K))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 2 * K * (162 * (ε / (1296 * K))) = ε / 4 := by field_simp; ring
    linarith
  have hB : (K + 2 * K1) * η ≤ ε / 4 := by
    have hpos : 0 < K + 2 * K1 := by linarith
    calc (K + 2 * K1) * η ≤ (K + 2 * K1) * (ε / (4 * (K + 2 * K1))) :=
          mul_le_mul_of_nonneg_left hη1 hpos.le
      _ = ε / 4 := by field_simp
  have hexp : Real.exp (-γ * (r:ℝ) / 3) = Real.exp (-(γ / 3) * (r:ℝ)) := by
    congr 1; ring
  rw [hexp]
  linarith

/-! ## `convert` -/

lemma one_sub_pow_le_exp (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    (1 - t) ^ n ≤ Real.exp (-((n:ℝ) * t)) := by
  have h : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  calc (1 - t) ^ n ≤ Real.exp (-t) ^ n := pow_le_pow_left₀ (by linarith) h n
    _ = Real.exp (-((n:ℝ) * t)) := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma exp_mul_le_one_sub_pow (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    Real.exp (-((n:ℝ) * t)) * (1 - (n:ℝ) * t ^ 2 / (1 - t)) ≤ (1 - t) ^ n := by
  have h1t : 0 < 1 - t := by linarith
  have hb : Real.exp (-(t / (1 - t))) ≤ 1 - t := by
    have h := Real.add_one_le_exp (t / (1 - t))
    have heq : t / (1 - t) + 1 = (1 - t)⁻¹ := by field_simp; ring
    rw [heq] at h
    rw [Real.exp_neg]
    calc (Real.exp (t / (1 - t)))⁻¹ ≤ ((1 - t)⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) h
      _ = 1 - t := inv_inv _
  have hpow : Real.exp (-((n:ℝ) * (t / (1 - t)))) ≤ (1 - t) ^ n := by
    calc Real.exp (-((n:ℝ) * (t / (1 - t)))) = Real.exp (-(t / (1 - t))) ^ n := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - t) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hb n
  have hsplit : -((n:ℝ) * (t / (1 - t))) = -((n:ℝ) * t) + -((n:ℝ) * t ^ 2 / (1 - t)) := by
    field_simp; ring
  rw [hsplit, Real.exp_add] at hpow
  have hl : 1 - (n:ℝ) * t ^ 2 / (1 - t) ≤ Real.exp (-((n:ℝ) * t ^ 2 / (1 - t))) := by
    linarith [Real.add_one_le_exp (-((n:ℝ) * t ^ 2 / (1 - t)))]
  calc Real.exp (-((n:ℝ) * t)) * (1 - (n:ℝ) * t ^ 2 / (1 - t))
      ≤ Real.exp (-((n:ℝ) * t)) * Real.exp (-((n:ℝ) * t ^ 2 / (1 - t))) :=
        mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
    _ ≤ _ := hpow

lemma convert_core {π X μ E Aα Aξ K1 e ε' D δ : ℝ}
    (hX : 0 ≤ X) (hK1 : 1 ≤ K1) (hE0 : 0 ≤ E) (hμ0 : 0 ≤ μ) (hμE : μ ≤ E)
    (hμlow : E * (1 - D) ≤ μ) (hD : D ≤ δ)
    (hAα0 : 0 ≤ Aα) (hAα1 : Aα ≤ K1) (hAξ : 1 / K1 ≤ Aξ) (hLip : |Aα - Aξ| ≤ K1 * δ)
    (he : 0 ≤ e) (hε' : 0 ≤ ε')
    (hmain : |π - X * μ * Aα| ≤ (e + ε') * (X * μ)) :
    |π - X * (E * Aξ)| ≤ (K1 * e + K1 * ε' + 2 * K1 ^ 2 * δ) * (X * (E * Aξ)) := by
  have hK0 : 0 < K1 := by linarith
  have hAξ1 : 1 ≤ K1 * Aξ := by
    have := mul_le_mul_of_nonneg_left hAξ hK0.le
    rwa [mul_one_div_cancel hK0.ne'] at this
  have hAξ0 : 0 ≤ Aξ := le_trans (by positivity) hAξ
  set P := E * Aξ with hP
  have hEP : E ≤ K1 * P := by
    calc E = E * 1 := (mul_one E).symm
      _ ≤ E * (K1 * Aξ) := mul_le_mul_of_nonneg_left hAξ1 hE0
      _ = K1 * P := by rw [hP]; ring
  have hP0 : 0 ≤ P := mul_nonneg hE0 hAξ0
  -- |μ Aα - P|
  have hdiff : |μ * Aα - P| ≤ 2 * K1 ^ 2 * δ * P := by
    have hE_mu : E - μ ≤ E * δ := by nlinarith
    have hδ0 : 0 ≤ δ := by
      have : 0 ≤ D ∨ D < 0 := le_or_gt 0 D
      rcases this with h | h
      · linarith
      · have := abs_nonneg (Aα - Aξ)
        nlinarith
    have h1 : |(μ - E) * Aα| ≤ E * δ * K1 := by
      rw [abs_mul, abs_of_nonneg hAα0, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact mul_le_mul hE_mu hAα1 hAα0 (by positivity)
    have h2 : |E * (Aα - Aξ)| ≤ E * (K1 * δ) := by
      rw [abs_mul, abs_of_nonneg hE0]
      exact mul_le_mul_of_nonneg_left hLip hE0
    have heq : μ * Aα - P = (μ - E) * Aα + E * (Aα - Aξ) := by rw [hP]; ring
    rw [heq]
    calc |(μ - E) * Aα + E * (Aα - Aξ)| ≤ |(μ - E) * Aα| + |E * (Aα - Aξ)| := abs_add_le _ _
      _ ≤ E * δ * K1 + E * (K1 * δ) := add_le_add h1 h2
      _ = 2 * K1 * δ * E := by ring
      _ ≤ 2 * K1 * δ * (K1 * P) := mul_le_mul_of_nonneg_left hEP (by positivity)
      _ = 2 * K1 ^ 2 * δ * P := by ring
  have hXμ : X * μ ≤ K1 * (X * P) := by
    calc X * μ ≤ X * E := mul_le_mul_of_nonneg_left hμE hX
      _ ≤ X * (K1 * P) := mul_le_mul_of_nonneg_left hEP hX
      _ = K1 * (X * P) := by ring
  have hsplit : π - X * P = (π - X * μ * Aα) + X * (μ * Aα - P) := by ring
  rw [hsplit]
  calc |(π - X * μ * Aα) + X * (μ * Aα - P)|
      ≤ |π - X * μ * Aα| + |X * (μ * Aα - P)| := abs_add_le _ _
    _ ≤ (e + ε') * (X * μ) + X * (2 * K1 ^ 2 * δ * P) := by
        refine add_le_add hmain ?_
        rw [abs_mul, abs_of_nonneg hX]
        exact mul_le_mul_of_nonneg_left hdiff hX
    _ ≤ (e + ε') * (K1 * (X * P)) + X * (2 * K1 ^ 2 * δ * P) :=
        (add_le_add (mul_le_mul_of_nonneg_left hXμ (by linarith)) le_rfl)
    _ = (K1 * e + K1 * ε' + 2 * K1 ^ 2 * δ) * (X * P) := by ring

/-- `convert` in terms of the Spec objects. -/
theorem convert_clean (hE : BlkEuler) (hM : BlkMain) :
    ∀ R : ℝ, 0 < R → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ flat : Bool, DivCond flat R N →
      ∀ j : ℕ, 1 ≤ j - 1 - varpi N →
        ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
        Tendsto (fun y : ℕ => GpSel flat N
            (((j - 1 - varpi N : ℕ) : ℝ) / Real.log (Real.log (N:ℝ))) y) atTop
          (nhds (Glim flat N (((j - 1 - varpi N : ℕ) : ℝ) / Real.log (Real.log (N:ℝ))))) ∧
        |(piSel flat j N : ℝ) - Sstar N / Real.Gamma (1 +
            ((j - 1 - varpi N : ℕ) : ℝ) / Real.log (Real.log (N:ℝ))) *
            Glim flat N (((j - 1 - varpi N : ℕ) : ℝ) / Real.log (Real.log (N:ℝ))) *
            ((N:ℝ) * Real.log (Real.log (N:ℝ)) ^ (j - 1 - varpi N) /
              (((Nat.factorial (j - 1 - varpi N) : ℝ)) * (Real.log (N:ℝ)) ^ 2))|
          ≤ (K * Real.exp (-c * ((j - 1 - varpi N : ℕ) : ℝ)) + ε) *
            (Sstar N / Real.Gamma (1 +
            ((j - 1 - varpi N : ℕ) : ℝ) / Real.log (Real.log (N:ℝ))) *
            Glim flat N (((j - 1 - varpi N : ℕ) : ℝ) / Real.log (Real.log (N:ℝ))) *
            ((N:ℝ) * Real.log (Real.log (N:ℝ)) ^ (j - 1 - varpi N) /
              (((Nat.factorial (j - 1 - varpi N) : ℝ)) * (Real.log (N:ℝ)) ^ 2))) := by
  intro R hR
  obtain ⟨K1, hK1, hE'⟩ := hE R hR
  obtain ⟨c, hc, K, hK, hM'⟩ := hM R hR
  refine ⟨c, hc, K * K1, by positivity, ?_⟩
  intro ε hε
  have hK0 : 0 < K1 := by linarith
  obtain ⟨N₁, hN₁⟩ := hM' (ε / (2 * K1)) (by positivity)
  have hQ := R_lt_Qr R
  set τ : ℝ := min (min (1/2) ((Qr R - R) / Qr R)) (ε / (8 * R * K1 ^ 2)) with hτdef
  have hτ0 : 0 < τ := lt_min (lt_min (by norm_num) (div_pos (by linarith) (by linarith)))
    (by positivity)
  have hτ1 : τ ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ (Qr R - R) / Qr R := (min_le_left _ _).trans (min_le_right _ _)
  have hτ3 : τ ≤ ε / (8 * R * K1 ^ 2) := min_le_right _ _
  obtain ⟨N₂, hN₂⟩ := sN_small τ hτ0
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN flat hdiv j hj1 hjR
  obtain ⟨hL1, hsτ, hs2⟩ := hN₂ N (le_of_max_le_right hN)
  have hmainN := hN₁ N (le_of_max_le_left hN) flat hdiv j hj1 hjR
  set r : ℕ := j - 1 - varpi N with hr
  set L : ℝ := Real.log (Real.log (N:ℝ)) with hLdef
  set s : ℝ := sN N with hsdef
  have hL0 : 0 < L := by linarith
  have hs0 : 0 ≤ s := sN_nonneg N
  have hrR : (r:ℝ) ≤ R * L := by
    have : ((r:ℕ):ℝ) = (j:ℝ) - 1 - (varpi N : ℝ) := by
      rw [hr]
      have h3 : varpi N + 1 ≤ j := by omega
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [this]; exact hjR
  have hsτ' : s ≤ (Qr R - R) / Qr R * L :=
    hsτ.trans (mul_le_mul_of_nonneg_right hτ2 hL0.le)
  obtain ⟨hm, hαR⟩ := alpha_le R hR flat hL1 hsτ' hrR
  have hmN : mN N = L - s := rfl
  have hN1 : 1 ≤ N := by
    by_contra hcon
    push_neg at hcon
    interval_cases N
    norm_num [hLdef] at hL1
  set ξ : ℝ := (r:ℝ) / L with hξ
  set α : ℝ := (r:ℝ) / mN N with hα
  have hξ0 : 0 ≤ ξ := by positivity
  have hξR : ξ ≤ R := by rw [hξ, div_le_iff₀ hL0]; exact hrR
  have hξq : ξ ≤ Rq flat R := hξR.trans (R_le_Rq flat R)
  have hα0 : 0 ≤ α := by rw [hα, hmN]; positivity
  have hαq : α ≤ Rq flat R := by rw [hα, hmN]; exact hαR
  have hEul := hE' flat N hN1 hdiv
  obtain ⟨hTend, hAξlo, _⟩ := hEul.1 ξ hξ0 hξq
  obtain ⟨_, hAαlo, hAαhi⟩ := hEul.1 α hα0 hαq
  have hLip := hEul.2 α ξ hα0 hαq hξ0 hξq
  refine ⟨hTend, ?_⟩
  -- the pieces
  set t : ℝ := s / L with ht
  have ht0 : 0 ≤ t := by positivity
  have htτ : t ≤ τ := by rw [ht, div_le_iff₀ hL0]; exact hsτ
  have ht1 : t ≤ 1/2 := htτ.trans hτ1
  set M : ℝ := (N:ℝ) * L ^ r / (((Nat.factorial r : ℝ)) * (Real.log (N:ℝ)) ^ 2) with hMdef
  have hM0 : 0 ≤ M := by positivity
  set X : ℝ := Sstar N * M with hX
  have hX0 : 0 ≤ X := mul_nonneg (Sstar_nonneg N) hM0
  set E : ℝ := Real.exp (-(s * ξ)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hnt : (r:ℝ) * t = s * ξ := by rw [ht, hξ]; field_simp
  have hHstar : Hstar N r = X * (1 - t) ^ r := by
    rw [hX, hMdef]
    unfold Hstar
    rw [hmN]
    have : L - s = L * (1 - t) := by rw [ht]; field_simp
    rw [this, mul_pow]
    field_simp
  have hμE : (1 - t) ^ r ≤ E := by
    have := one_sub_pow_le_exp t ht0 (by linarith) r
    rwa [hnt] at this
  have hμlow : E * (1 - (r:ℝ) * t ^ 2 / (1 - t)) ≤ (1 - t) ^ r := by
    have := exp_mul_le_one_sub_pow t ht0 (by linarith) r
    rwa [hnt] at this
  have hRt : (r:ℝ) * t ^ 2 ≤ R * τ := by
    have h1 : (r:ℝ) * s ^ 2 ≤ (R * L) * (τ * L) :=
      calc (r:ℝ) * s ^ 2 ≤ (R * L) * s ^ 2 := mul_le_mul_of_nonneg_right hrR (sq_nonneg _)
        _ ≤ (R * L) * (τ * L) := mul_le_mul_of_nonneg_left hs2 (by positivity)
    rw [ht, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have he : (R * L) * (τ * L) = R * τ * L ^ 2 := by ring
    linarith
  have hD : (r:ℝ) * t ^ 2 / (1 - t) ≤ 2 * R * τ := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ R * τ := by positivity
    have h2 : 0 ≤ R * τ * (1 - 2 * t) := mul_nonneg this (by linarith)
    linarith
  have hαξ : |α - ξ| ≤ 2 * R * τ := by
    have hm' : 0 < L - s := hm
    have hdiff : α - ξ = (r:ℝ) * s / ((L - s) * L) := by
      rw [hα, hξ, hmN]; field_simp; ring
    rw [hdiff, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : (r:ℝ) * s ≤ (R * L) * (τ * L) :=
      mul_le_mul hrR hsτ hs0 (by positivity)
    have h2 : L ≤ 2 * (L - s) := by
      have : s ≤ L / 2 := by
        calc s ≤ τ * L := hsτ
          _ ≤ (1/2) * L := mul_le_mul_of_nonneg_right hτ1 hL0.le
          _ = L / 2 := by ring
      linarith
    have : 0 ≤ R * τ * L := by positivity
    have h3 : 0 ≤ R * τ * L * (2 * (L - s) - L) := mul_nonneg this (by linarith)
    have he : (R * L) * (τ * L) = R * τ * L * L := by ring
    linarith
  have hLip' : |Afun flat N α - Afun flat N ξ| ≤ K1 * (2 * R * τ) :=
    hLip.trans (mul_le_mul_of_nonneg_left hαξ hK0.le)
  have hmain : |(piSel flat j N : ℝ) - X * (1 - t) ^ r * Afun flat N α|
      ≤ (K * Real.exp (-c * (r:ℝ)) + ε / (2 * K1)) * (X * (1 - t) ^ r) := by
    rw [← hHstar]; exact hmainN
  have hcore := convert_core (π := (piSel flat j N : ℝ)) hX0 hK1 hE0 (pow_nonneg (by linarith) r) hμE hμlow hD
    (le_trans (by positivity) hAαlo) hAαhi hAξlo hLip' (by positivity) (by positivity) hmain
  -- identify the frozen main term
  have hΓ : 0 < Real.Gamma (1 + ξ) := Real.Gamma_pos_of_pos (by linarith)
  have hFM : Sstar N / Real.Gamma (1 + ξ) * Glim flat N ξ * M = X * (E * Afun flat N ξ) := by
    have hexp : Real.exp (-(s * ξ)) * Real.exp (s * ξ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hA : E * Afun flat N ξ = Glim flat N ξ / Real.Gamma (1 + ξ) := by
      unfold Afun
      rw [← hsdef, hEdef, ← mul_div_assoc, ← mul_assoc, hexp, one_mul]
    rw [hA, hX]
    ring
  rw [hFM]
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hX0 (mul_nonneg hE0
    (le_trans (by positivity) hAξlo))))
  have h1 : K1 * (ε / (2 * K1)) = ε / 2 := by field_simp
  have h2 : 2 * K1 ^ 2 * (2 * R * τ) ≤ ε / 2 := by
    have : 2 * K1 ^ 2 * (2 * R * τ) ≤ 2 * K1 ^ 2 * (2 * R * (ε / (8 * R * K1 ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ3 (by positivity)) (by positivity)
    have h3 : 2 * K1 ^ 2 * (2 * R * (ε / (8 * R * K1 ^ 2))) = ε / 2 := by
      field_simp; ring
    linarith
  have h3 : K1 * (K * Real.exp (-c * (r:ℝ))) = K * K1 * Real.exp (-c * (r:ℝ)) := by ring
  linarith

theorem convert_proof (hE : BlkEuler) (hM : BlkMain) : FrozenStmt := by
  have hC := convert_clean hE hM
  unfold FrozenStmt
  intro _ C₂' Ss' vp' pj' pjb' ph' phb' R hR
  obtain ⟨c, hc, K, hK, h⟩ := hC R hR
  refine ⟨c, hc, K, hK, fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h ε hε
  refine ⟨N₀, fun N hN => ⟨fun j hj1 hjR hdiv => ?_, fun j hj1 hjR => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hN₀ N hN false (Or.inr hdiv) j hj1 hjR
    exact ⟨_, h1, h2⟩
  · obtain ⟨h1, h2⟩ := hN₀ N hN true (Or.inl rfl) j hj1 hjR
    exact ⟨_, h1, h2⟩

end

end KcSatheTarget
