import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C043Raising

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Gram.PrimeSupply
/-! # Counts for the auxiliary prime bands

Omit primes dividing the actual upper block length. Their total log
mass costs at most the logarithm of that length.
-/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {x M : ℕ} {ξ : ℝ}

/-- The upper count suffices without a narrow-interval error term. -/
lemma dyadic_upper (hx : 0 < x) : ((primes x).card:ℝ) * log x ≤ 4*x := by
  let S := Nat.primesLE (2*x)
  have hsub : primes x ⊆ S := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨(mem_primes.mp h).1.2.le, (mem_primes.mp h).2⟩
  have ht : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ = ∑ _p ∈ primes x, log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ primes x, log p := sum_le_sum fun p h =>
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_primes.mp h).1.1)
    _ ≤ ∑ p ∈ S, log p := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ = Chebyshev.theta (↑(2*x):ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ log 4 * (↑(2*x):ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 4*x := by
      push_cast
      linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) x)]

/-- A dyadic lower bound from the same theta input as the narrow count. -/
lemma dyadic_lower (hθ : Theta) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 8*log x*(primes x).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hθ
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually_ge_atTop N, hn.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 4] with x hN' hx hl
  change 4 ≤ log (x:ℝ) at hl
  have hpos : 0 < (x:ℝ) := by linarith
  let y := 3*(x:ℝ)/2
  have hxy : (x:ℝ) ≤ y := by unfold y; linarith
  have hy : y < 2*x := by unfold y; linarith
  have hclose {z : ℝ} (hz : (x:ℝ) ≤ z) : |Chebyshev.theta z - z| ≤ z/16 := by
    have hh := hl.trans (Real.log_le_log hpos hz)
    exact (hN z (hN'.trans hz)).trans (div_le_div_of_nonneg_left
      (hpos.le.trans hz) (by norm_num) (by nlinarith))
  have hmass : (x:ℝ)/4 ≤ Chebyshev.theta y - Chebyshev.theta x := by
    have h₁ := (abs_le.mp (hclose le_rfl)).2
    have h₂ := (abs_le.mp (hclose hxy)).1
    unfold y at *
    linarith
  let S := Nat.primesLE x
  let T := Nat.primesLE ⌊y⌋₊
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.trans (Nat.le_floor hxy),hp⟩
  have hd : T \ S ⊆ primes x := by
    intro p h
    obtain ⟨ht,hs⟩ := mem_sdiff.mp h
    obtain ⟨hpy,hp⟩ := Nat.mem_primesLE.mp ht
    have hlt : x < p := lt_of_not_ge (fun hh => hs (Nat.mem_primesLE.mpr ⟨hh,hp⟩))
    have hu : (p:ℝ) < 2*x := ((Nat.le_floor_iff (hpos.le.trans hxy)).mp hpy).trans_lt hy
    exact mem_primes.mpr ⟨⟨hlt.le,by exact_mod_cast hu⟩,hp⟩
  have hu : Chebyshev.theta y - Chebyshev.theta x ≤
      (primes x).card * (2 * log x) := by
    rw [Chebyshev.theta_eq_sum_primesLE y,Chebyshev.theta_eq_sum_primesLE_log x,
      ← sum_sdiff_eq_sub hsub]
    refine (sum_le_sum_of_subset_of_nonneg hd (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (old_prime x p hp).one_le))).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have h₁ := (old_prime x p hp).pos
    have h₂ : (p:ℝ) < 2*x := by exact_mod_cast (mem_primes.mp hp).1.2
    have h₃ := Real.log_le_log (by positivity : 0 < (p:ℝ))
      (show (p:ℝ) ≤ (x:ℝ)^2 by nlinarith)
    simpa using h₃
  linarith only [hu,hmass]

/-- Open narrow interval, before excluding prime divisors of M. -/
def strip (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  (primes x).filter (fun p => x < p ∧ (p:ℝ) < x*(2:ℝ)^ξ)

/-- The selected band omits all divisors of the upper block length. -/
def band (x M : ℕ) (ξ : ℝ) : Finset ℕ := strip x ξ \ M.primeFactors

lemma strip_subset (x : ℕ) (ξ : ℝ) : strip x ξ ⊆ primes x :=
  filter_subset _ _

lemma band_subset (x M : ℕ) (ξ : ℝ) : band x M ξ ⊆ primes x :=
  sdiff_subset.trans (strip_subset x ξ)

lemma band_range (x M : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) :
    x < p ∧ (p:ℝ) < x*(2:ℝ)^ξ :=
  by
    have h := (mem_sdiff.mp hp).1
    rw [strip, mem_filter] at h
    exact h.2

lemma band_prime (x M : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) : p.Prime :=
  old_prime x p (band_subset x M ξ hp)

lemma band_coprime (hM : 0 < M) (x : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) :
    p.Coprime M := by
  have hh := band_prime x M ξ p hp
  exact hh.coprime_iff_not_dvd.mpr (fun hd => (mem_sdiff.mp hp).2
    (Nat.mem_primeFactors.mpr ⟨hh,hd,hM.ne'⟩))

lemma eventually_strip (hθ : Theta) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ)*ξ ≤ 32 * (strip x ξ).card * log x := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (100/ξ)
  filter_upwards [hn.eventually hθ.count,hh] with x hc hlog
  change 100/ξ ≤ log (x:ℝ) at hlog
  have hl : 1 ≤ log (x:ℝ) := le_trans ((le_div_iff₀ hξ).mpr (by linarith)) hlog
  apply hc ξ _ ((div_le_iff₀ (by positivity : 0 < log (x:ℝ)^2)).mpr ?_) hξ'
  · intro p hp h₁ h₂
    have hu : (p:ℝ) < 2*x := h₂.trans_le (by
      rw [mul_comm (2:ℝ) (x:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ')
    have hlt : x < p := by exact_mod_cast h₁
    exact mem_filter.mpr ⟨mem_primes.mpr ⟨⟨hlt.le,by exact_mod_cast hu⟩,hp⟩,hlt,h₂⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hξ).mp (hlog.trans (le_self_pow₀ hl (by decide)))

lemma removed_log (hx : 0 < x) (hM : 0 < M) (ξ : ℝ) :
    ((strip x ξ ∩ M.primeFactors).card:ℝ) * log x ≤ log M := by
  let S := strip x ξ ∩ M.primeFactors
  have hsub : S ⊆ M.primeFactors := inter_subset_right
  have prodpos : 0 < ∏ p ∈ M.primeFactors, (p:ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ = ∑ _p ∈ S, log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, log p := sum_le_sum fun p hp =>
      Real.log_le_log (by positivity) (Nat.cast_le.mpr
        (mem_primes.mp (strip_subset x ξ (mem_inter.mp hp).1)).1.1)
    _ ≤ ∑ p ∈ M.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = log (∏ p ∈ M.primeFactors, (p:ℝ)) := by
      rw [Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    _ ≤ log M := Real.log_le_log prodpos (by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)))

lemma band_count (hx : 0 < x) (hM : 0 < M)
    (hc : (x:ℝ)*ξ ≤ 32*(strip x ξ).card*log x) (hcost : 64*log M ≤ x*ξ) :
    (x:ℝ)*ξ ≤ 64 * (band x M ξ).card * log x := by
  have hcard : ((band x M ξ).card:ℝ) + (strip x ξ ∩ M.primeFactors).card =
      (strip x ξ).card := by exact_mod_cast card_sdiff_add_card_inter (strip x ξ) M.primeFactors
  linarith only [congrArg (fun t => t*log x) hcard, hc, hcost, removed_log hx hM ξ]

end Chowla.Gram
end
end

-- Chowla.Gram.Density
/-! # From a short-interval prime count to densities and reciprocal masses -/

noncomputable section
noncomputable section
open Finset
open Real (log)

namespace Chowla.Gram
open Levels Levels.Band
open Law (primes mem_primes)

structure Dense (P : Finset ℕ) (x : ℕ) (ξ : ℝ) : Prop where
  base : 2 ≤ x
  pos : 0 < ξ
  subset : P ⊆ primes x
  count : (x:ℝ)*ξ ≤ 64*(P.card:ℝ)*log x

namespace Dense

variable {P : Finset ℕ} {x k H : ℕ} {ξ R : ℝ} (hp : Dense P x ξ)
include hp

lemma x_pos : 0 < x := lt_of_lt_of_le (by decide) hp.base

lemma log_pos : 0 < log (x:ℝ) :=
  Real.log_pos (by exact_mod_cast hp.base)

lemma prime (p : ℕ) (h : p ∈ P) : p.Prime := old_prime x p (hp.subset h)

lemma nonempty : P.Nonempty := by
  have hx := hp.x_pos
  have he := hp.pos
  have hc := hp.count
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hc
  exact (not_lt_of_ge hc) (by positivity)

lemma positive : 0 < mass P := mass_pos hp.prime hp.nonempty

lemma small : mass P ≤ 1 := by
  have hx := hp.x_pos
  have hc : P.card ≤ x := by
    apply le_trans (card_le_card (hp.subset.trans (filter_subset _ _)))
    rw [Nat.card_Ico]
    omega
  calc
    _ ≤ ∑ _p ∈ P, 1/(x:ℝ) := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (mem_primes.mp (hp.subset h)).1.1)
    _ = (P.card:ℝ) / x := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hc)

lemma count_le_mass : (P.card:ℝ) ≤ 2*x*mass P := by
  rw [mass,mul_sum]
  calc
    _ = ∑ _p ∈ P, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p h => ?_
      have hh := (hp.prime p h).pos
      rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast (mem_primes.mp (hp.subset h)).1.2.le

lemma mass_lower : ξ ≤ 128*mass P*log x := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.x_pos : 0 < (x:ℝ))
  linarith only [hp.count,mul_le_mul_of_nonneg_right hp.count_le_mass hp.log_pos.le]

lemma reciprocal (hx : x ≤ H) (hR : 128 * oldBound H * log H ≤ R * ξ) :
    oldBound H / mass P ≤ R := by
  have hu : ξ ≤ 128*mass P*log H := hp.mass_lower.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hp.x_pos)
      (Nat.cast_le.mpr hx)) (by have := hp.positive; positivity))
  have h : 0 ≤ oldBound H := by unfold oldBound; positivity
  rw [div_le_iff₀ hp.positive]
  apply le_of_mul_le_mul_right _ hp.pos
  linarith only [mul_le_mul_of_nonneg_left hu h,
    mul_le_mul_of_nonneg_left hR hp.positive.le]

lemma lower_weight (hk : 0 < k) (hl : log x ≤ 2*(k:ℝ)) :
    ξ / (256*k) ≤ mass P := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [hp.mass_lower,mul_le_mul_of_nonneg_left hl hp.positive.le]

lemma density : ((primes x).card:ℝ) ≤ (256/ξ)*P.card := by
  have h := hp.pos
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  apply le_of_mul_le_mul_right _ hp.log_pos
  linarith only [hp.count,mul_le_mul_of_nonneg_right (dyadic_upper hp.x_pos) h.le]

lemma density' : ((primes x).card:ℝ) ≤ (512/ξ)*P.card := by
  have h := hp.pos
  exact hp.density.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) h.le) (Nat.cast_nonneg _))

lemma cap (p : ℕ) (h : p ∈ P) : weight P p * (primes x).card ≤ 512/ξ := by
  have hh := (hp.prime p h).pos
  have hd := hp.positive
  have hv : (x:ℝ) ≤ p := Nat.cast_le.mpr (mem_primes.mp (hp.subset h)).1.1
  have hc : (P.card:ℝ) ≤ 2*((p:ℝ)*mass P) := by
    linarith only [hp.count_le_mass,mul_le_mul_of_nonneg_right hv hd.le]
  have he := hp.pos
  rw [weight, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [hp.density,mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 256/ξ by positivity),show 512/ξ = 2*(256/ξ) by ring,
    show ((p:ℝ)*mass P)*(512/ξ) = (256/ξ)*(2*((p:ℝ)*mass P)) by ring]

end Dense
end Chowla.Gram
end
end

-- Chowla.Gram.Grid
/-! # A finite logarithmic supply of disjoint dyadic slots

Begin at an exponent close to (log log H)². For any fixed number of
doublings the last slot remains below H to any fixed positive power.
The first slot exceeds every fixed power of log H.
-/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram

/-- Lower weight common to the two matched families. -/
def slotWeight (ξ : ℝ) (k : ℕ) : ℝ := ξ / (256*k)

lemma slot_block {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ξ/512 ≤ ∑ k ∈ Ico m (2*m), slotWeight ξ k := by
  calc
    _ = ∑ _k ∈ Ico m (2*m), ξ / (256*(↑(2*m):ℝ)) := by
      rw [sum_const, Nat.card_Ico,show 2*m-m = m by omega,nsmul_eq_mul]
      push_cast
      field_simp; ring
    _ ≤ _ := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
      have hh := hm.trans_le h₁
      exact div_le_div_of_nonneg_left hξ (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂.le) (by norm_num))

lemma slot_sum {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) (J : ℕ) :
    (J:ℝ)*(ξ/512) ≤ ∑ k ∈ Ico m (2^J*m), slotWeight ξ k := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hh : 0 < 2^J*m := by positivity
    have hlo : m ≤ 2^J*m := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc,← sum_Ico_consecutive _ hlo (by omega : 2^J*m ≤ 2*(2^J*m)),
      Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (slot_block hh hξ)

def firstSlot (H : ℕ) : ℕ := ⌈log (log H)^2⌉₊

def slots (H J : ℕ) := Ico (firstSlot H) (2^J * firstSlot H)

lemma log_atTop : Tendsto (fun H : ℕ => log H) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma loglog_atTop : Tendsto (fun H : ℕ => log (log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_atTop

lemma firstSlot_atTop : Tendsto firstSlot atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [loglog_atTop.eventually_ge_atTop m, loglog_atTop.eventually_ge_atTop 1]
    with H h h'
  exact_mod_cast h.trans ((le_self_pow₀ h' (by decide : 2 ≠ 0)).trans
    (Nat.le_ceil (log (log (H:ℝ))^2)))

lemma eventually_slot_sum {ξ ε : ℝ} (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ᶠ H : ℕ in atTop, 10^6 < (∑ k ∈ slots H J, slotWeight ξ k)*ε^2 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (10^6 / (ξ/512 * ε^2))
  have h := (div_lt_iff₀ (by positivity : 0 < ξ/512*ε^2)).mp hJ
  rw [← mul_assoc] at h
  refine ⟨J,?_⟩
  filter_upwards [firstSlot_atTop.eventually_gt_atTop 0] with H hH
  exact h.trans_le (mul_le_mul_of_nonneg_right (slot_sum hH hξ.le J) (sq_nonneg _))

lemma slot_power_lower (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ k : ℕ, firstSlot H ≤ k → log H ^ A ≤ (↑(2^k:ℕ):ℝ) := by
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    loglog_atTop.eventually_ge_atTop (2*A)] with H hH hl
  intro k hk
  have h : log (log (H:ℝ))^2 ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hl' : 0 ≤ log (log (H:ℝ)) := le_trans (by positivity) hl
  have hlog : 1/2 ≤ log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← Real.log_le_log_iff (pow_pos hH A) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow,Real.log_pow]
  linarith only [h,mul_le_mul_of_nonneg_right hl hl',
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

lemma slot_power_upper {B : ℕ} (hb : 0 < B) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ k ∈ slots H J, (↑(2*(2^k*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ) := by
  let K : ℝ := 2^J
  have hK : 0 < K := by unfold K; positivity
  have hh := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (show 0 < 1/(200*K) by positivity)
  filter_upwards [eventually_gt_atTop 0, log_atTop.eventually hh,
    log_atTop.eventually_ge_atTop (200 * (log 2 + log B + K)),
    log_atTop.eventually_ge_atTop 0] with H hH hlog hlarge hpos
  intro k hmem
  change ‖log (log (H:ℝ))^2‖ ≤ 1/(200*K)*‖log (H:ℝ)‖ at hlog
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hpos] at hlog
  have hk : (k:ℝ) ≤ K * (firstSlot H:ℝ) := by
    unfold K
    exact_mod_cast (mem_Ico.mp hmem).2.le
  have he : (firstSlot H:ℝ) ≤ log (log H)^2 + 1 :=
    (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have h₁ := hk.trans (mul_le_mul_of_nonneg_left he hK.le)
  have h₂ : K * log (log H)^2 ≤ log H / 200 := by
    apply (mul_le_mul_of_nonneg_left hlog hK.le).trans
    exact le_of_eq (by field_simp)
  have h₃ : (k:ℝ) * log 2 ≤ k :=
    mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_rpow (by positivity)]
  linarith only [h₁,h₂,h₃,hlarge]

end Chowla.Gram
end
end

-- Chowla.Gram.Growth
/-! # The common entropy and moment scale at two fixed-ratio lengths -/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels
open Law (primes)

variable {W : Waves} {B H h A : ℕ} {ξ ε ρ : ℝ}

lemma old_supply (hθ : Theta) :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ oldBound H ≤ 17*log H := by
  filter_upwards [dyadic_lower hθ, eventually_gt_atTop 0, log_atTop.eventually_ge_atTop 1]
    with H hc hh hl
  have hs : (primes H).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty,Nat.cast_zero,mul_zero] at hc
    exact (not_lt_of_ge hc) (by positivity)
  have hpos : 0 < (primes H).card := card_pos.mpr hs
  refine ⟨hs, ?_⟩
  have he : 2*(H:ℝ)/(primes H).card ≤ 16*log H := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold oldBound
  linarith

lemma eventually_log_power (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, 3 * (log H ^ A)^9 ≤ H := by
  have hs := (Real.isLittleO_pow_log_id_atTop (n := A*9)).def
    (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,log_atTop.eventually_ge_atTop 0]
    with H ht hl
  change ‖log (H:ℝ)^(A*9)‖ ≤ 1/3 * ‖(H:ℝ)‖ at ht
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),pow_mul] at ht
  linarith only [ht]

private lemma compare_mesh (hH : 1 ≤ log (H:ℝ)) (h₂ : 0 < h)
    (hu : h ≤ H^2) (hl : log 4 + 2*(2:ℝ)^A ≤ log H) :
    log 4 + 2*log h ^ A ≤ log H ^ (A+3) := by
  have hb : log (h:ℝ) ≤ 2*log H := by
    have ht := Real.log_le_log (by positivity : 0 < (h:ℝ))
      (by exact_mod_cast hu : (h:ℝ) ≤ (H:ℝ)^2)
    simpa using ht
  have hn : 0 ≤ log (h:ℝ) := Real.log_nonneg (by exact_mod_cast h₂)
  have he := pow_le_pow_left₀ hn hb A
  rw [mul_pow] at he
  have hlog : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ (log 4 + 2*(2:ℝ)^A) * log H ^ A := by
      linarith only [he,le_mul_of_one_le_right hlog (one_le_pow₀ hH (n := A))]
    _ ≤ log H * log H ^ A := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hH (by omega)

lemma eventually_loose (hnet : PolyNet W) (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ A : ℕ, 3 ≤ A ∧ ∀ᶠ H : ℕ in atTop,
      LooseNet W (3*H) (log H ^ A) ρ ∧ LooseNet W (3*(B*H)) (log H ^ A) ρ := by
  obtain ⟨M,hM⟩ := hnet.cover ρ hρ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hM
  refine ⟨M+3,by omega,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,eventually_ge_atTop (3*B),
    log_atTop.eventually_ge_atTop 1,log_atTop.eventually_ge_atTop (log 4+2*(2:ℝ)^M)]
    with H hn hh hb hl hd
  have h (k : ℕ) (hk : H ≤ k) (hk' : k ≤ H^2) :
      LooseNet W k (log H^(M+3)) ρ :=
    loose_of_atom hnet.relative (hN _ (hn.trans hk)) hρ.le
      (compare_mesh hl (hh.trans_le hk) hk' hd)
  have h₁ : 3*H ≤ 3*(B*H) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hB)
  have h₂ : 3*(B*H) ≤ H^2 := by rw [← mul_assoc,sq]; exact Nat.mul_le_mul_right H hb
  exact ⟨h _ (by omega) (h₁.trans h₂), h _ (by omega) h₂⟩

/-- A single exponent A suffices for both nets and the moment allowance.
The mesh is fixed at a value dictated by the requested removal error. -/
theorem eventually_parameters (hθ : Theta) (hnet : PolyNet W) (hB : 0 < B)
    (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ (A : ℕ) (ρ : ℝ), 10^8*ρ ≤ ε^2 ∧
      ∀ᶠ H : ℕ in atTop, WeightedWindows W H H (B*H) (log H ^ A) ρ ∧
        (primes H).Nonempty ∧ 128 * oldBound H * log H ≤ log H ^ A * ξ ∧
        10^8/(log H ^ A) ≤ ε^2 := by
  let ρ := ε^2 / 10^8
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A,hA,hmesh⟩ := eventually_loose hnet hρ hB
  refine ⟨A,ρ,by unfold ρ; linarith,?_⟩
  filter_upwards [hmesh, eventually_log_power A, old_supply hθ,
    log_atTop.eventually_ge_atTop 1,log_atTop.eventually_ge_atTop (2176/ξ),
    log_atTop.eventually_ge_atTop (10^8/ε^2)] with H hn hh ho hl hlarge he'
  have hpos : 0 < log (H:ℝ) := zero_lt_one.trans_le hl
  have hR : 1 ≤ log (H:ℝ)^A := one_le_pow₀ hl
  refine ⟨⟨hR,hh,le_rfl,Nat.le_mul_of_pos_left H hB,hn.1,hn.2⟩,ho.1,?_,?_⟩
  · have h₁ : (2176:ℝ) ≤ log H * ξ := (div_le_iff₀ hξ).mp hlarge
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (log H))
    have h₃ := mul_le_mul_of_nonneg_right ho.2 hpos.le
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hA) hξ.le
    linarith only [h₂,h₃,h₄]
  · have h₁ := he'.trans (le_self_pow₀ hl (show A ≠ 0 by omega))
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp h₁

end Chowla.Gram
end
end

-- Chowla.Gram.Slot
/-! # Uniformly valid paired bands throughout the finite schedule -/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

def first (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2^k*B) ((2^k*B)*H) ξ

def second (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2^k) ((2^k*B)*H) ξ

/-- All numerical conditions required of one matched pair. -/
structure Slot (B H : ℕ) (ξ R : ℝ) (L k : ℕ) : Prop where
  kpos : 0 < k
  base : 2 ≤ 2^k
  large : log H ^ L ≤ (↑(2^k:ℕ):ℝ)
  small : (↑(2*(2^k*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ)
  below : 2*(2^k*B) ≤ H
  above : 3*R^9 ≤ (↑(2^k:ℕ):ℝ)
  slope : log (↑(2^k*B):ℝ) ≤ 2*k
  dense : Dense (first B H ξ k) (2^k*B) ξ
  dense' : Dense (second B H ξ k) (2^k) ξ
  count : (↑(2^k*B):ℝ) ≤ 8 * log (↑(2^k*B):ℝ) * (primes (2^k*B)).card

variable {B H k L J : ℕ} {ξ R : ℝ}

private lemma slot_log (hB : 0 < B) (hk : B ≤ k) :
    log (↑(2^k*B):ℝ) ≤ 2*k := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have ht : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k),
    Real.log_le_self (Nat.cast_nonneg (α:=ℝ) B), Nat.cast_le (α:=ℝ) |>.mpr hk]

private lemma slot_cost (hB : 0 < B) (hH : 0 < H) (hu : 2^k*B ≤ H)
    (hξ : 0 < ξ) (hlog : 128/ξ ≤ log H)
    (hl : log H ^ 2 ≤ (↑(2^k:ℕ):ℝ)) :
    64*log (↑((2^k*B)*H):ℝ) ≤ (↑(2^k:ℕ):ℝ)*ξ := by
  have h₁ := Real.log_le_log (by positivity : 0 < (↑(2^k*B):ℝ)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul _ H,Real.log_mul (by positivity) (by positivity)]
  have h₂ := (div_le_iff₀ hξ).mp hlog
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg (by exact_mod_cast hH : (1:ℝ) ≤ H))
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hl hξ.le]

theorem eventually_slots (hθ : Theta) (hB : 0 < B) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (J L A : ℕ) : ∀ᶠ H : ℕ in atTop, ∀ k ∈ slots H J, Slot B H ξ (log H ^ A) L k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_strip hθ hξ hξ').and (dyadic_lower hθ))
  filter_upwards [firstSlot_atTop.eventually_ge_atTop B,slot_power_lower L,
    slot_power_lower 1,slot_power_lower 2, slot_power_lower (A*9+1), slot_power_upper hB J,
    log_atTop.eventually_ge_atTop 3, log_atTop.eventually_ge_atTop (128/ξ),
    log_atTop.eventually_ge_atTop N,eventually_gt_atTop 0] with
    H hJ hL h₁ h₂ hA hub hlog ht hn hH
  intro k hk
  have he := (mem_Ico.mp hk).1
  have hBk : B ≤ k := hJ.trans he
  have hkp : 0 < k := hB.trans_le hBk
  have hp : 2 ≤ 2^k := le_self_pow₀ (by decide) hkp.ne'
  have hx : N ≤ 2^k := by
    have hh := hn.trans (by simpa only [pow_one] using h₁ k he : log H ≤ (↑(2^k:ℕ):ℝ))
    exact_mod_cast hh
  have hx' : 2^k ≤ 2^k*B := Nat.le_mul_of_pos_right _ hB
  have hu : 2*(2^k*B) ≤ H := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH : (1:ℝ) ≤ H)
      (by norm_num : (1/100:ℝ) ≤ 1)
    rw [Real.rpow_one] at hh
    exact_mod_cast (hub k hk).trans hh
  have hv := slot_cost hB hH (by omega : 2^k*B ≤ H) hξ ht (h₂ k he)
  have hv' := hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx') hξ.le)
  obtain ⟨hc,hd⟩ := hN _ (hx.trans hx')
  obtain ⟨hc',_⟩ := hN _ hx
  refine ⟨hkp,hp,hL k he,hub k hk,hu,?_,slot_log hB hBk,
    ⟨hp.trans hx',hξ,band_subset ..,band_count (by positivity) (by positivity) hc hv'⟩,
    ⟨hp,hξ,band_subset ..,band_count (by positivity) (by positivity) hc' hv⟩,hd⟩
  apply le_trans _ (hA k he)
  rw [pow_succ' (log (H:ℝ)) (A*9),pow_mul]
  have hpos : 0 < log (H:ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right hlog (by positivity)

end Chowla.Gram
end
end

-- Chowla.Gram.Families
/-! # Simultaneous admissibility of the two prime families -/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {B H k L : ℕ} {ξ R : ℝ} {s : Finset ℕ}

lemma dyadic_disjoint {P Q : Finset ℕ} {x y : ℕ}
    (hp : P ⊆ primes x) (hq : Q ⊆ primes y) (hxy : 2*x ≤ y) : Disjoint P Q :=
  disjoint_left.mpr fun _ h h' =>
    (mem_primes.mp (hp h)).1.2.not_ge (hxy.trans (mem_primes.mp (hq h')).1.1)

lemma Slot.separate (hB : 2 ≤ B) : Disjoint (first B H ξ k) (second B H ξ k) :=
  (dyadic_disjoint (band_subset ..) (band_subset ..)
    (show 2*2^k ≤ 2^k*B by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hB)).symm

lemma family_disjoint (P : ℕ → Finset ℕ) (B : ℕ)
    (hp : ∀ i ∈ s, P i ⊆ primes (2^i*B)) : Set.PairwiseDisjoint (↑s) P := by
  have he (i j : ℕ) (h : i < j) : 2*(2^i*B) ≤ 2^j*B := by
    rw [← Nat.mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) h)
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact dyadic_disjoint (hp i hi) (hp j hj) (he i j h)
  · exact (dyadic_disjoint (hp j hj) (hp i hi) (he j i h)).symm

lemma paired_bands (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i) :
    Bands s (first B H ξ) (slotWeight ξ) ∧ Bands s (second B H ξ) (slotWeight ξ) := by
  constructor
  · exact ⟨fun i hi => (h i hi).dense.prime, fun i hi => (h i hi).dense.nonempty,
      fun i hi => (h i hi).dense.small,
      family_disjoint _ B (fun i hi => (h i hi).dense.subset),
      fun i hi => (h i hi).dense.lower_weight (h i hi).kpos (h i hi).slope⟩
  · refine ⟨fun i hi => (h i hi).dense'.prime, fun i hi => (h i hi).dense'.nonempty,
      fun i hi => (h i hi).dense'.small,
      family_disjoint _ 1 (fun i hi => by simpa using (h i hi).dense'.subset), ?_⟩
    intro i hi
    refine (h i hi).dense'.lower_weight (h i hi).kpos (le_trans ?_ (h i hi).slope)
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hB))

lemma paired_auxiliary (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i)
    (hr : 128 * oldBound H * log H ≤ R*ξ) :
    Auxiliary s (first B H ξ) H R ∧ Auxiliary s (second B H ξ) H R := by
  have h₁ (i : ℕ) : 2^i ≤ 2^i*B := Nat.le_mul_of_pos_right _ hB
  have h₂ (i : ℕ) (hi : i ∈ s) : 2^i*B ≤ H :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans (h i hi).below
  constructor
  · refine ⟨fun i hi => (h i hi).dense.reciprocal (h₂ i hi) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr ((h₁ i).trans hlow))
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense.subset hp)).1.2.trans_le (h i hi).below
  · refine ⟨fun i hi => (h i hi).dense'.reciprocal ((h₁ i).trans (h₂ i hi)) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense'.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr hlow)
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense'.subset hp)).1.2.trans_le
        ((Nat.mul_le_mul_left 2 (h₁ i)).trans (h i hi).below)

end Chowla.Gram
end
end

-- Chowla.Gram.Schedule
/-! # A simultaneous schedule for weighted removal

Fix any integer ratio B at least two. First choose a small fixed mesh.
The prime bands then grow with H and remain disjoint within each family.
Only the threshold for the harmonic centers depends on their periods.
-/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band Levels.Harmonic

variable {W : Waves} {B H L k : ℕ} {δ R X : ℝ}

private lemma choice_at_slot (hB : 2 ≤ B) (hH : 0 < H)
    (hs : Slot B H (width δ) R L k)
    (ha : Removes W (Wave.weighted H) (first B H (width δ) k) X H (goal δ))
    (hb : Removes W (Wave.weighted H) (second B H (width δ) k) X H (goal δ))
    (hc : Removes W (Wave.weighted H) (first B H (width δ) k) ((B:ℝ)*X) (B*H) (goal δ))
    (hd : Removes W (Wave.weighted H) (second B H (width δ) k) ((B:ℝ)*X) (B*H) (goal δ)) :
    Choice W B H X δ L (512/width δ) (2^k)
      (first B H (width δ) k) (second B H (width δ) k) := by
  have hM : 0 < 2^k*B*H := by positivity
  exact ⟨hs.base, hs.large, hs.small, hs.dense.prime, hs.dense'.prime, hs.dense.nonempty,
    hs.dense'.nonempty, Slot.separate hB, band_range _ _ _, band_range _ _ _,
    band_coprime hM _ _, band_coprime hM _ _, hs.dense.density', hs.dense.cap, hs.count,
    ha,hb,hc,hd⟩

/-- Explicit constant for the comparison with the full dyadic band. -/
theorem schedule_explicit (hθ : Theta) (hnet : PolyNet W) (hB : 2 ≤ B)
    (hd : Small δ) (L : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∃ (C : ℕ) (P Q : Finset ℕ),
      Choice W B H X δ L (512/width δ) C P Q := by
  have hB' : 0 < B := by omega
  have hξ : 0 < width δ := pow_pos hd.pos _
  have he := goal_pos δ
  obtain ⟨A,ρ,hρ,hpar⟩ := eventually_parameters hθ hnet hB' hξ he
  obtain ⟨J,hJ⟩ := eventually_slot_sum hξ he
  filter_upwards [hpar, hJ, eventually_slots hθ hB' hξ hd.width_one J L A,
    eventually_gt_atTop 0] with H hp hsum hs hH
  obtain ⟨hwin,hpr,hr,hR⟩ := hp
  obtain ⟨hp,hq⟩ := paired_bands hB' hs
  obtain ⟨hl,hl'⟩ := paired_auxiliary hB' hs hr
  have hw (i : ℕ) (_ : i ∈ slots H J) : 0 ≤ slotWeight (width δ) i :=
    div_nonneg hξ.le (by positivity)
  have hS : 0 < ∑ i ∈ slots H J, slotWeight (width δ) i :=
    pos_of_mul_pos_left ((show (0:ℝ)<10^6 by norm_num).trans hsum) (sq_nonneg _)
  have hb := weighted_budget hS hsum hR hρ
  filter_upwards [weightedFour hw he.le hp hq hwin hpr hl hl' hb,
    eventually_gt_atTop 0] with X hsel hX
  have hx : X ≤ (B:ℝ)*X := le_mul_of_one_le_left hX.le (by exact_mod_cast hB')
  obtain ⟨k,hk,ha,hb,hc,hd⟩ := hsel _ hx
  exact ⟨_,_,_,choice_at_slot hB hH (hs k hk) ha hb hc hd⟩

/-- Simultaneous choices after H, then the first center X, are large. -/
theorem schedule (hθ : Theta) (hnet : PolyNet W) (hB : 2 ≤ B) (hd : Small δ) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      ∃ (C : ℕ) (P Q : Finset ℕ), Choice W B H X δ L κ C P Q :=
  ⟨512 / width δ, div_pos (by norm_num) (pow_pos hd.pos _),
    schedule_explicit hθ hnet hB hd L⟩

end Chowla.Gram
end
end

-- Chowla.Raising.Uniform
/-! # Uniform raising and the weight cap for the approximation theorem

The count required of the prime set is a lower bound in a narrow band.
The density of its reciprocal weights in the full dyadic prime interval
is then at most the exponential of twice the cost parameter.
-/

noncomputable section
noncomputable section
open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band
open Law (primes mem_primes)

variable {H B j J : ℕ} {P : Finset ℕ} {Z c ξ z δ : ℝ} {W : Waves}

theorem scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

namespace Large

variable (h : Large H B P Z ξ z)
include h

lemma valid : (atLevel H B P Z ξ 0).Valid :=
  (h.parameters (by simpa using (show (4:ℝ) ≤ scale H by linarith [h.large]))
    le_rfl (zero_le_one.trans h.scale_one)).1

lemma sub : P ⊆ primes B := by
  intro p hp
  refine mem_primes.mpr ⟨⟨(h.left p hp).le,?_⟩,h.prime p hp⟩
  have hle : p ≤ 2*B := h.valid.prime_le hp
  refine hle.lt_of_ne ?_
  intro heq
  have hd : 2 ∣ p := heq.symm ▸ dvd_mul_right _ _
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (h.prime p hp)).mp hd
  have hB : 1 < (B:ℝ) := by
    have hpos : (0:ℝ) < B := by exact_mod_cast h.base
    linarith [Real.log_le_sub_one_of_pos hpos, h.log_one]
  have hB' : 1 < B := by exact_mod_cast hB
  omega

lemma dyadic_card : (2:ℝ) * (primes B).card ≤ exp (2*z) * P.card := by
  have hz : 256 ≤ exp z := by
    have ha := Real.add_one_le_exp (z/2)
    have hb : 16 ≤ exp (z/2) := by linarith [h.height]
    rw [show z = z/2+z/2 by ring, Real.exp_add]
    nlinarith
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h.log_one)
  calc
    _ ≤ 8 * (B:ℝ) := by linarith only [Gram.dyadic_upper h.base]
    _ ≤ 8 * (32 * exp z * log B * P.card) :=
      mul_le_mul_of_nonneg_left h.count (by norm_num)
    _ = 256 * (exp z * P.card * log B) := by ring
    _ ≤ exp z * (exp z * P.card * log B) :=
      mul_le_mul_of_nonneg_right hz
        (mul_nonneg (by positivity) (zero_le_one.trans h.log_one))
    _ = _ := by rw [two_mul, Real.exp_add]; ring

theorem cap (p : P) :
    ((primes B).card:ℝ) * weight P p ≤ exp (2*z) := by
  have hw : weight P p ≤ 2 / (P.card:ℝ) := by
    rw [← Fintype.card_coe]
    exact h.valid.weight_max p
  refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr h.nonempty)),
    mul_comm]
  exact h.dyadic_card

end Large

/-- The input from Part D specialized to the parameters of the walk. -/
def LargeApprox (W : Waves) (c : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ : ℝ),
    Large H B P Z ξ ((Ladder.triple H)^c) →
    ∀ j : ℕ, (j:ℝ)+4 ≤ scale H →
      Approximation W P (H*B^(j+1)) (exp (-((Ladder.triple H)^c)))

/-- All constants in the one-step bound can be fixed before the prime
set, level, and center have been chosen. -/
theorem WaveNets.uniform (hn : WaveNets W) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ z : ℝ),
      Large H B P Z ξ z → ∀ j : ℕ, (j:ℝ)+4 ≤ scale H →
      Approximation W P (H*B^(j+1)) (exp (-z)) →
      Ladder.Raised W P (Z*(B:ℝ)^j) (Z*(B:ℝ)^(j+1))
        (H*B^j) (H*B^(j+1)) ξ z := by
  obtain ⟨C,hC,he⟩ := hn.cover
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  filter_upwards [scale_tendsto.eventually_ge_atTop C, eventually_ge_atTop M] with H hu hm
  intro B P Z ξ z h j hj ha
  exact h.raised hj hC hu hn.relative (hM _ (hm.trans (h.length_large j))) ha

/-- The quantitative conclusion with the actual threshold of the walk. -/
theorem WaveNets.raised (hn : WaveNets W) (ha : LargeApprox W c) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ : ℝ),
      Large H B P Z ξ (Ladder.z (Ladder.threshold c H)) →
      ∀ j : ℕ, j ≤ J →
      Ladder.Raised W P (Z*(B:ℝ)^j) (Z*(B:ℝ)^(j+1))
        (H*B^j) (H*B^(j+1)) ξ (Ladder.z (Ladder.threshold c H)) := by
  filter_upwards [hn.uniform,ha,scale_tendsto.eventually_ge_atTop ((J:ℝ)+4),
    Ladder.triple_tendsto.eventually_gt_atTop 0] with H h₁ h₂ h₃ ht
  rw [Ladder.threshold_z c ht]
  intro B P Z ξ h j hj
  have hj' := (add_le_add_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ J) 4).trans h₃
  intros r k a hr hr' hk hk' hw hcost
  exact h₁ B P Z ξ _ h j hj' (h₂ B P Z ξ h j hj') hr hr' hk hk' hw hcost

theorem WaveNets.raising (hn : WaveNets W) (ha : LargeApprox W c) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z : ℝ),
      Large H B P Z ((Ladder.threshold c H)^10) (Ladder.z (Ladder.threshold c H)) →
      Raising W P J H B Z (Ladder.threshold c H) (Ladder.z (Ladder.threshold c H)) := by
  filter_upwards [hn.raised ha J] with H h
  intro B P Z hh
  exact Ladder.raising_of_raised fun j hj => h B P Z _ hh j (by omega)

end Chowla.Raise
end
end

-- Chowla.Raising.Early
/-! # Supplying the raising input at the earlier lengths

The polynomial dictionaries suffice for both the four removal estimates
and the ascent. The sole prime-count input is the same theta estimate
used by the selection argument.
-/

noncomputable section
noncomputable section
open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels
open Ladder (Small width z goal threshold triple)

variable {W : Waves} {c Z ξ η δ : ℝ} {B H k : ℕ} {P : Finset ℕ}

theorem WaveNets.nets (hn : WaveNets W) : Ladder.Nets W := by
  obtain ⟨C,hC,hcov⟩ := hn.cover
  refine ⟨1+4*C,by positivity,?_⟩
  filter_upwards [hcov,eventually_ge_atTop 4] with m h hm
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hl := Real.log_le_log (by norm_num) hm'
  rw [one_div]
  refine Gram.loose_of_atom hn.relative h (by positivity) ?_
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith [mul_le_mul_of_nonneg_left hl hC]

/-- Conditions shared by the two choices of narrow prime bands. -/
structure Ready (H : ℕ) (δ : ℝ) : Prop where
  pos : 0 < H
  small : Small δ
  large : 100 ≤ scale H
  height : 100 ≤ z δ
  cost : exp (z δ) ≤ scale H

theorem ready_eventually (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Ready H (threshold c H) := by
  filter_upwards [Ladder.usable_eventually hc hc', Ladder.room_eventually,
    scale_tendsto.eventually_ge_atTop 100,
    Ladder.log_smaller 1 (by norm_num) (by norm_num : (0:ℝ) < 1/100)]
    with H hu hr hs hl
  refine ⟨hu.pos,hu.ready.small,hs,?_,?_⟩
  · unfold z
    linarith [hu.ready.small.inv_sq_large (m := 100) (by decide)]
  · rw [Ladder.threshold_z c (by linarith [hr.third])]
    have hh : (triple H)^c ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr.third hc'.le
    have he : exp (triple H) = Ladder.R H := Real.exp_log (zero_lt_one.trans_le hr.loglog)
    exact (Real.exp_le_exp.mpr hh).trans (he.trans_le (hr.loglog_le.trans (by
      simpa [scale] using hl)))

namespace Ready

variable (h : Ready H δ)
include h

lemma log_lower (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) : scale H ≤ log B :=
  (le_self_pow₀ (show 1 ≤ scale H by linarith [h.large]) (by decide : 5 ≠ 0)).trans
    ((scale_fifth H).trans_le hl)

lemma width_lower (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) :
    100 / (log B)^2 ≤ exp (-z δ) := by
  have hg := h.log_lower hl
  have hp : 0 < log B := by linarith [h.large]
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _),
    one_mul, sq]
  exact mul_le_mul (h.large.trans hg) (h.cost.trans hg) (Real.exp_pos _).le hp.le

/-- The prime set may occupy any smaller subinterval at the lower
endpoint, as long as the log-width is at least exp(-z). -/
theorem of_band (hZ : 0 < Z) (hB : 0 < B) (he : Even B)
    (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) (hu : log B ≤ (H:ℝ)^(1/10:ℝ))
    (hfit : (B:ℝ) ≤ Real.sqrt (log Z))
    (hη : exp (-z δ) ≤ η) (hξ : η ≤ ξ) (hξ' : ξ ≤ 1)
    (ht : Ladder.CountAt B)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, (B:ℝ) ≤ p ∧ (p:ℝ) ≤ B*(2:ℝ)^ξ)
    (hf : ∀ p : ℕ, Nat.Prime p → (B:ℝ) < p → (p:ℝ) < B*(2:ℝ)^η → p ∈ P) :
    Large H B P Z ξ (z δ) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  refine ⟨h.pos,hB,h.large,h.height,h.cost,hl,hu,hη.trans hξ,hξ',hZ,hfit,hprime,
    ?_,fun p hp => (hr p hp).2,?_⟩
  · intro p hp
    have hle : B ≤ p := by exact_mod_cast (hr p hp).1
    refine hle.lt_of_ne ?_
    intro hbp
    have hd : 2 ∣ p := hbp ▸ even_iff_two_dvd.mp he
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime p hp)).mp hd
    have hbig : (2:ℝ) < B := by
      linarith [h.log_lower hl,h.large,Real.log_le_sub_one_of_pos hb]
    have hbig' : 2 < B := by exact_mod_cast hbig
    omega
  · have hc := ht η P ((h.width_lower hl).trans hη) (hξ.trans hξ') hf
    calc
      _ = exp (z δ) * (B * exp (-z δ)) := by
        rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      _ ≤ exp (z δ) * (B * η) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hb.le) (Real.exp_pos _).le
      _ ≤ exp (z δ) * (32 * (P.card:ℝ) * log B) :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = _ := by ring

theorem dyadic (hZ : 0 < Z) (hn : Ladder.Narrow P k (width δ))
    (hf : Ladder.Full P k (width δ)) (hl : (H:ℝ)^(1/20:ℝ) ≤ log ((2:ℝ)^k))
    (hu : log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ))
    (hfit : (2:ℝ)^k ≤ Real.sqrt (log Z)) (ht : Ladder.CountAt ((2:ℝ)^k)) :
    Large H (2^k) P Z (width δ) (z δ) := by
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero,Real.log_one] at hl
    have hp := h.pos
    exact (by positivity : 0 < (H:ℝ)^(1/20:ℝ)).not_ge hl
  have hw : exp (-z δ) ≤ goal δ := Real.exp_le_exp.mpr (by linarith [h.height])
  refine h.of_band hZ (by positivity) (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hk)
    (by push_cast; exact hl) (by push_cast; exact hu) (by push_cast; exact hfit)
    (hw.trans h.small.goal_le_width) le_rfl h.small.width_one (by push_cast; exact ht)
    hn.prime ?_ ?_
  · intro p hp
    push_cast
    exact ⟨(hn.range p hp).1,(hn.range p hp).2.le⟩
  · push_cast
    exact fun p hp hlo hhi => hf p hp hlo.le hhi

end Ready

/-- Supply the input to the early length iteration in §A.6. -/
theorem WaveNets.earlyRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hθ : Ladder.Theta) (hc : 0 < c) (hc' : c < 1) : Ladder.EarlyRaising W c := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hθ.count
  filter_upwards [hn.raised ha 0,ready_eventually hc hc',
    scale_tendsto.eventually_ge_atTop M] with H h hr hH
  intro Z hz _ _ _ k P _ hP hf hl hu hfit _ _
  have hB : M ≤ (2:ℝ)^k := by
    have hl' : (H:ℝ)^(1/20:ℝ) ≤ log ((↑(2^k:ℕ)):ℝ) := by push_cast; exact hl
    have hm := hH.trans (hr.log_lower hl')
    push_cast at hm
    exact hm.trans (Real.log_le_self (by positivity))
  have hg := hr.dyadic (zero_lt_one.trans hz) hP hf hl hu hfit (hM _ hB)
  intros r K a
  have hrise := @h (2^k) P Z _ hg 0 le_rfl r K a
  simpa only [pow_zero,mul_one,one_mul,zero_add,pow_one,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm Z,mul_comm H] using hrise

end Chowla.Raise
end
end

-- Chowla.Raising.Late
/-! # The ascent at the terminal prime ranges

For each even lower endpoint in the fixed first range, the chosen primes
fill the strip of width δ^10/32. We apply the same count and ascent as
at the earlier dyadic endpoints. The actual radius increment is charged
at the full width δ^10.
-/

noncomputable section
noncomputable section
open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels
open Ladder (threshold z height R make narrow FixedBands)

variable {W : Waves} {a A D b c X Z δ : ℝ} {H i : ℕ}

/-- The loss of a factor 32 in the width is absorbed by the cost. -/
theorem Ready.final_width (h : Ready H δ) : exp (-z δ) ≤ δ^10/32 := by
  have hp := h.small.pos
  have hw : 32 ≤ (1/δ)^90 :=
    (show 32 ≤ 1/δ by linarith [h.small.inv_large]).trans
      (le_self_pow₀ h.small.inv_one (by decide : 90 ≠ 0))
  have hl : 32*(1/δ)^10 ≤ exp (z δ) := by
    calc
      _ ≤ (1/δ)^90 * (1/δ)^10 := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = z δ := by rw [← pow_add]; rfl
      _ ≤ _ := by linarith [Real.add_one_le_exp (z δ)]
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hl
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num),one_mul,mul_comm]
  exact hl

/-- Compare log-endpoints of the final bands with the base length. -/
theorem final_range (ha : 0 < a) (hr : 2 ≤ R X) (hra : 2 / a^20 ≤ R X)
    (hh : H ≤ height X) (hh' : height X < 2*H) :
    (H:ℝ)^(1/20:ℝ) ≤ a * R X ∧ R X / 3 ≤ (H:ℝ)^(1/10:ℝ) := by
  have hp : 1 ≤ R X := by linarith
  have hrp : 0 < R X := by linarith
  have hr₁ : 2 ≤ a^20 * (R X)^8 := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hra.trans (le_self_pow₀ hp (by decide : 8 ≠ 0)))
  have hH : (H:ℝ) ≤ (a * R X)^20 := by
    calc
      _ ≤ 2 * (R X)^12 := (Nat.cast_le.mpr hh).trans (Ladder.height_upper hp)
      _ ≤ a^20 * (R X)^8 * (R X)^12 := mul_le_mul_of_nonneg_right hr₁ (by positivity)
      _ = _ := by ring
  have hh₂ : (height X:ℝ) < 2*H := by exact_mod_cast hh'
  have ht : (R X)^10 ≤ (H:ℝ) := by
    have h₁ : 2 ≤ (R X)^2 := hr.trans (le_self_pow₀ hp (by decide))
    have h₂ : 2*(R X)^10 ≤ (height X:ℝ) := by
      calc
        _ ≤ (R X)^2*(R X)^10 := mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = (R X)^12 := by ring
        _ ≤ _ := Nat.le_ceil _
    linarith
  constructor
  · refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hH (by norm_num : (0:ℝ) ≤ 1/20)).trans ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  · have hl := Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 1/10)
    rw [← Real.rpow_natCast_mul hrp.le] at hl
    norm_num at hl
    linarith

/-- The entire final range also lies below sqrt(log Z). -/
theorem final_fit (hx : 1 < X) (hz : 2*X ≤ Z) (hi : 0 < i)
    (hr : 0 < R X) (hle : log i ≤ R X / 3) : (i:ℝ) ≤ Real.sqrt (log Z) := by
  have hXZ : X ≤ Z := by linarith
  have hlog := Real.log_pos (hx.trans_le hXZ)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt hlog.le]
  have hR : R X ≤ log (log Z) :=
    Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hXZ)
  linarith

theorem Ready.final_band (h : Ready H δ)
    (hx : 1 < X) (hz : 2*X ≤ Z) (hl : (H:ℝ)^(1/20:ℝ) ≤ a*R X)
    (hu : R X / 3 ≤ (H:ℝ)^(1/10:ℝ))
    (d : FixedBands X b a A D (δ^10)) (hi : i ∈ (make a A D (R X) (δ^10)).s) :
    Large H i (narrow (δ^10) i) Z (δ^10) (z δ) := by
  obtain ⟨hl',hu'⟩ := d.edge_bounds hi
  obtain ⟨he,hg⟩ := d.edge_even hi
  have hip : 0 < i := by omega
  have hcount : Ladder.CountAt (i:ℝ) := by
    obtain ⟨k,hk,hk'⟩ := Finset.mem_biUnion.mp hi
    exact d.first.count k hk i ((d.first.grid k hk).inside hk').1
  have hsub : δ^10/32 ≤ δ^10 := by linarith [show 0 ≤ δ^10 by positivity]
  have hfit := final_fit hx hz hip d.pos hu'
  refine h.of_band (by linarith) hip he (hl.trans hl') (hu'.trans hu)
    hfit h.final_width hsub d.small hcount (Ladder.strip_prime _ _) ?_ ?_
  · intro p hp
    obtain ⟨_,h₁,h₂⟩ := (Ladder.mem_strip (hsub.trans d.small)).mp hp
    exact ⟨h₁,h₂.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsub) (Nat.cast_nonneg _))⟩
  · intro p hp h₁ h₂
    exact (Ladder.mem_strip (hsub.trans d.small)).mpr ⟨hp,h₁.le,h₂⟩

/-- The raising component of the two last estimates for the fixed bands. -/
theorem WaveNets.lateRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (ha₀ : 0 < a) (J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, H ≤ height X → height X < 2*H →
    ∀ Z : ℝ, 2*X ≤ Z → FixedBands X b a A D ((threshold c H)^10) →
    ∀ i ∈ (make a A D (R X) ((threshold c H)^10)).s,
      ∀ j : ℕ, j+1 < J →
      Ladder.Raised W (narrow ((threshold c H)^10) i) (Z*(i:ℝ)^j) (Z*(i:ℝ)^(j+1))
        (H*i^j) (H*i^(j+1)) ((threshold c H)^10) (z (threshold c H)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hn.raised ha J).and (ready_eventually hc hc'))
  filter_upwards [Ladder.height_tendsto.eventually_ge_atTop (2*M),
    Ladder.R_tendsto.eventually_ge_atTop (2/a^20),eventually_gt_atTop 1] with X hX hr hx
  intro H hh hh' Z hz d i hi j hj
  obtain ⟨hrise,h⟩ := hM H (by omega)
  obtain ⟨hl,hu⟩ := final_range ha₀ (by linarith [d.positive]) hr hh hh'
  have hg := h.final_band hx hz hl hu d hi
  intros r K u
  exact @hrise i _ Z _ hg j (by omega) r K u

end Chowla.Raise
end
end

-- Chowla.Waves.Auxiliary
/-! # Uniformity over the auxiliary bands -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Ladder Band Real

variable {W : Waves} {D H B C L : ℕ} {P Q : Finset ℕ} {κ X δ : ℝ}

theorem Strip.all_lt (s : Strip D H P δ κ) (h : 1 ≤ root H) (hd : Small δ)
    (p : ℕ) (hp : p ∈ P) : p < H := by
  have h₂ : (2:ℝ) ^ width δ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd.width_one
  have h₁ := (s.range p hp).2.trans_le (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg D))
  have h₃ : p < 2*D := by rw [mul_comm] at h₁; exact_mod_cast h₁
  exact h₃.trans_le (s.twice h)

theorem strips_eventually (hd : Small δ) (κ : ℝ) (hH : 0 < H) (h : 1 ≤ root H) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, ∀ P : Finset ℕ, Strip D H P δ κ →
      (stage D H P X δ).Valid ∧ (stage D H P X δ).drift * D^2 ≤ exp (-z δ) := by

  let s := Iic H
  have haux : ∀ᶠ X : ℝ in atTop, ∀ D ∈ s, ∀ P ∈ s.powerset, Strip D H P δ κ →
      (stage D H P X δ).Valid ∧ (stage D H P X δ).drift * D^2 ≤ exp (-z δ) := by
    refine (eventually_all_finset s).mpr fun D _ =>
      (eventually_all_finset s.powerset).mpr fun P _ => ?_
    by_cases hy : Strip D H P δ κ
    · exact (strip_drift hy hd hH _ (exp_pos _)).mono fun X hx _ => hx
    · exact Eventually.of_forall fun _ h' => (hy h').elim
  filter_upwards [haux] with X hx
  intro D P hs
  have ht := hs.twice h
  exact hx D (mem_Iic.mpr (by omega)) P
    (mem_powerset.mpr fun p hp => mem_Iic.mpr (hs.all_lt h hd p hp).le) hs

theorem raised_eventually (hnet : Gram.PolyNet W) (happ : SmallApprox W)
    (hd : Small δ) (hk : 0 < κ) :
    ∃ M : ℕ, ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      ∀ D : ℕ, log H ^ M ≤ (D:ℝ) → ∀ P : Finset ℕ, Strip D H P δ κ →
        Raised W P X (D*X) H (D*H) (width δ) (z δ) := by
  obtain ⟨L,hL⟩ := happ δ hd κ hk
  obtain ⟨A,hA⟩ := hnet.cover (exp (-z δ)) (exp_pos _)
  refine ⟨max L (degree A), ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := hlog.atTop_mul_const (by positivity : 0 < exp (-z δ)^2)
  filter_upwards [hA,hL,root_tendsto.eventually_ge_atTop 1,eventually_ge_atTop 4,
    hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (8*κ),he.eventually_ge_atTop 9]
    with H ha hl hr hH h₁ h₂ h₃
  filter_upwards [strips_eventually hd κ (by omega : 0 < H) hr] with X hx
  intro D hD P s
  obtain ⟨hv,hg⟩ := hx D P s

  have hc := strip_budget s hd hr hH h₁ h₂
    ((pow_le_pow_right₀ h₁ (le_max_right L (degree A))).trans hD) h₃ hg
  have hf : Approximation W P (D*H) (exp (-z δ)) := hl D ((pow_le_pow_right₀ h₁ (le_max_left L (degree A))).trans hD) P s
  intro r k a
  exact hv.raised hnet.relative hc ha hf

theorem strip_of_choice (ch : Gram.Choice W B H X δ L κ C P Q) (hb : 2 ≤ B) :
    Strip (C*B) H P δ κ := by
  have := ch.base
  exact ⟨Nat.mul_pos (by omega) (by omega),ch.prime,ch.nonempty,ch.range,ch.coprime,
    ch.small,ch.count,ch.dense,ch.cap⟩

theorem change_one (ch : Gram.Choice W B H X δ L κ C P Q)
    (hd : Small δ) (hb : 2 ≤ B) (hH : 0 < H) (hX : 0 < X) (h : 4 ≤ root H)
    {ρ Y : ℝ} (hs : ShortData W H (short H) δ (root H) ρ)
    (hY : 64 * (short H:ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H):ℝ) ≤ Y)
    (hxy : (H:ℝ)*Y ≤ X)
    (hr : Raised W P X ((C*B:ℕ)*X) H ((C*B)*H) (width δ) (z δ)) :
    δ ≤ best W (weighted H) X H 1 →
      goal δ ≤ best W (weighted H) (B*X) (B*H) (target 1 δ) := by
  have hc := ch.base
  have hB : 0 < B := by omega
  have hC : 0 < C := by omega
  have st := strip_of_choice ch hb
  have hroot : 1 ≤ root H := by linarith
  have h₁ := Edge.of_band ch.prime ch.nonempty hX hH st.pos rfl rfl
    (width_nonneg δ) hd.width_one (fun p hp =>
      ⟨by exact_mod_cast (ch.range p hp).1.le,(ch.range p hp).2.le⟩)
  have h₂ := Edge.of_band ch.prime' ch.nonempty' (by positivity : 0 < (B:ℝ)*X)
    (by positivity : 0 < B*H) hC
    (show (↑(C*B):ℝ)*X = C*(B*X) by push_cast; ring)
    (show (C*B)*H = C*(B*H) by ring) (width_nonneg δ) hd.width_one
    (fun p hp => ⟨by exact_mod_cast (ch.range' p hp).1.le,(ch.range' p hp).2.le⟩)

  have htw : (2:ℝ)^width δ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd.width_one
  have hup (p : ℕ) (hp : p ∈ P) : p*short H ≤ H := by
    have h₃ := (ch.range p hp).2.le.trans
      (mul_le_mul_of_nonneg_left htw (Nat.cast_nonneg _))
    have h₄ : (p:ℝ) ≤ root H := h₃.trans (by rw [mul_comm]; simpa only [root,Nat.cast_mul, Nat.cast_ofNat] using ch.small)
    exact_mod_cast (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _)).trans (short_le h)
  have hq' (q : ℕ) (hq : q ∈ Q) : q < H := by
    have h₃ := (ch.range' q hq).2.trans_le
      (mul_le_mul_of_nonneg_left htw (Nat.cast_nonneg _))
    have h₄ : q < 2*C := by rw [mul_comm] at h₃; exact_mod_cast h₃
    exact h₄.trans_le ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right C hB)).trans
      (st.twice hroot))
  have hD : Ladder.Inputs W (weighted H) P Q X (B*X) ((C*B:ℕ)*X) H (B*H)
      ((C*B)*H) δ (goal δ) :=
    ⟨h₁,h₂,ch.separate,fun p hp => weighted_sign (ch.prime p hp) (st.all_lt hroot hd p hp),
     fun q hq => weighted_sign (ch.prime' q hq) (hq' q hq),hd,hH,by positivity,le_rfl,
     hs.bound ch.prime ch.nonempty hup hxy hY hq,ch.remove,ch.cross₁,ch.cross₂,hr⟩
  exact hD.change le_rfl (by norm_num)

theorem change (hθ : Theta) {A : Source} (hnet : Gram.PolyNet A.system)
    (happ : SmallApprox A.system) : Change A := by
  intro δ hd B hb
  have hB : 0 < B := by omega
  have hk : 0 < 512/width δ := div_pos (by norm_num) (pow_pos hd.pos _)
  obtain ⟨M,hM⟩ := raised_eventually hnet happ hd hk
  filter_upwards [hM,Gram.schedule_explicit hθ hnet hb hd M,
    root_tendsto.eventually_ge_atTop 4, eventually_gt_atTop 0,short_eventually hnet hd.pos]
    with H hm hs hr hH hu
  obtain ⟨ρ,hρ⟩ := hu
  refine ⟨hρ.nonempty,?_⟩
  let Y := max (64 * (short H:ℝ)) (32 * (Erase.modulus (primes H):ℝ))
  filter_upwards [hs,hm,eventually_ge_atTop (H*Y),eventually_gt_atTop 0] with X hx h₁ h₂ h₃
  obtain ⟨C,P,Q,ch⟩ := hx
  have h₄ : log H ^ M ≤ (↑(C*B):ℝ) := ch.large.trans
    (by exact_mod_cast Nat.le_mul_of_pos_right C hB)
  refine change_one ch hd hb hH h₃ hr hρ (le_max_left ..) (le_max_right ..) h₂ ?_
  intro s k a
  exact h₁ (C*B) h₄ P (strip_of_choice ch hb)

end Chowla.Wave
end
end
