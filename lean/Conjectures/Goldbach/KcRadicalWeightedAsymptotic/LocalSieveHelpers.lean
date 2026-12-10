import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorComparison

/-! Local auxiliary sieve and dyadic box lemmas. -/

namespace KcRadWAsym.Loc

open Finset Filter Asymptotics KcSieveInterior KcSieveParameters
open scoped BigOperators Classical Topology

noncomputable section

/-! ### Combinatorial multiplier helpers (from `InteriorAFacts`) -/

theorem kc_sqf_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs a ha) (hs b hb)).mpr hab)
  · intro i hi
    exact (hs i hi).prime.irreducible.squarefree

theorem kc_comb (k N : ℕ) (P : Fin k → Finset ℕ) (hP : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hbound : ∀ f ∈ Fintype.piFinset P, ∏ i, f i ≤ N) (F : ℕ → ℝ) :
    (∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)), F a)
      = ∑ f ∈ Fintype.piFinset P, F (∏ i, f i) := by
  have hinj : ∀ f ∈ Fintype.piFinset P, Function.Injective f := by
    intro f hf i j hij
    by_contra hne
    have hi := Fintype.mem_piFinset.mp hf i
    have hj := Fintype.mem_piFinset.mp hf j
    rw [hij] at hi
    exact Finset.disjoint_left.mp (hdisj i j hne) hi hj
  have hprime : ∀ f ∈ Fintype.piFinset P, ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro f hf p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact hP i _ (Fintype.mem_piFinset.mp hf i)
  have hprodeq : ∀ f ∈ Fintype.piFinset P, ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    intro f hf
    rw [Finset.prod_image (fun x _ y _ h => hinj f hf h)]
  have hpf : ∀ f ∈ Fintype.piFinset P, (∏ i, f i).primeFactors = Finset.univ.image f := by
    intro f hf
    rw [hprodeq f hf, Nat.primeFactors_prod (hprime f hf)]
  have hfilt : ∀ f ∈ Fintype.piFinset P, ∀ i, (Finset.univ.image f).filter (fun ℓ => ℓ ∈ P i) = {f i} := by
    intro f hf i
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      by_contra hne
      have hji : j ≠ i := fun h => hne (h ▸ rfl)
      exact Finset.disjoint_left.mp (hdisj j i hji) (Fintype.mem_piFinset.mp hf j) hj
    · rintro rfl
      exact ⟨⟨i, rfl⟩, Fintype.mem_piFinset.mp hf i⟩
  symm
  refine Finset.sum_nbij' (fun f => ∏ i, f i)
    (fun a i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), p) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    have hf' : f ∈ Fintype.piFinset P := hf
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hbound f hf'⟩, ?_, ?_, ?_⟩
    · rw [hprodeq f hf']
      exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime f hf' p hp).ne_zero))
    · rw [hprodeq f hf']; exact kc_sqf_prod _ (hprime f hf')
    · rw [hpf f hf', Finset.card_image_of_injective _ (hinj f hf')]; simp
    · intro i; rw [hpf f hf', hfilt f hf' i]; simp
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (ha.2.2.2 i)
    rw [hx, Finset.sum_singleton]
    have : x ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by rw [hx]; simp
    exact (Finset.mem_filter.mp this).2
  · intro f hf
    have hf' : f ∈ Fintype.piFinset P := hf
    funext i
    show (∑ p ∈ (∏ i, f i).primeFactors.filter (fun ℓ => ℓ ∈ P i), p) = f i
    rw [hpf f hf', hfilt f hf' i, Finset.sum_singleton]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨-, hsq, hcard, hone⟩ := ha
    set g : Fin k → ℕ := fun i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), p with hg
    have hgmem : ∀ i, g i ∈ a.primeFactors ∧ g i ∈ P i := by
      intro i
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hone i)
      have hxm : x ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by rw [hx]; simp
      have : g i = x := by simp only [hg]; rw [hx, Finset.sum_singleton]
      rw [this]; exact Finset.mem_filter.mp hxm
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have h1 := (hgmem i).2
      rw [hij] at h1
      exact Finset.disjoint_left.mp (hdisj i j hne) h1 (hgmem j).2
    have himg : Finset.univ.image g = a.primeFactors := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        exact (hgmem i).1
      · rw [Finset.card_image_of_injective _ hginj, hcard]; simp
    show ∏ i, g i = a
    rw [show ∏ i, g i = ∏ p ∈ Finset.univ.image g, p from (Finset.prod_image (f := fun p : ℕ => p) (s := Finset.univ) (fun x _ y _ h => hginj h)).symm, himg, Nat.prod_primeFactors_of_squarefree hsq]
  · intro _ _
    rfl

theorem aFacts_eventually_const_rpow_le (K s t : ℝ) (hst : s < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      K * Real.log (N : ℝ) ^ s ≤ Real.log (N : ℝ) ^ t := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (t - s)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, K ≤ Real.log (N : ℝ) ^ (t - s) :=
    (h1.comp h2).eventually (Filter.eventually_ge_atTop K)
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) < Real.log (N : ℝ) :=
    h2.eventually (Filter.eventually_gt_atTop 1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h3.and h5)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hK, hL⟩ := hN₀ N hN
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hs : 0 < Real.log (N : ℝ) ^ s := Real.rpow_pos_of_pos hL0 s
  calc K * Real.log (N : ℝ) ^ s ≤ Real.log (N : ℝ) ^ (t - s) * Real.log (N : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right hK hs.le
    _ = Real.log (N : ℝ) ^ t := by
        rw [← Real.rpow_add hL0]; congr 1; ring

theorem aFacts_eventually_log_gt (c : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c < Real.log (N : ℝ) := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp (h2.eventually (Filter.eventually_gt_atTop c))

def MertensBand : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ T : ℝ, 3 ≤ T ∧ ∀ y : ℝ, T ≤ y →
    |(∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
        (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) - Real.log 2| ≤ τ

theorem aFacts_card_primeFactors_le (N : ℕ) (hN : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have h3 : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast le_trans h1 h2
  have h4 : Real.log ((2 : ℝ) ^ N.primeFactors.card) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h6 : (0 : ℝ) ≤ (N.primeFactors.card : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg h6 (sub_nonneg.mpr h5.le)]

theorem aFacts_range_sum (N : ℕ) (hN : 0 < N) (y : ℝ) (hy : 0 < y) (hyN : y ^ 2 ≤ (N : ℝ)) :
    |(∑ ℓ ∈ (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y < (ℓ : ℝ) ∧
          (ℓ : ℝ) ≤ y ^ 2), (1 : ℝ) / (ℓ : ℝ))
      - ∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
          (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)|
      ≤ 2 * Real.log (N : ℝ) / y := by
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, F = (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
      (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)) := ⟨_, rfl⟩
  have hsplit : (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ y ^ 2) = F.filter (fun p => ¬ (p ∣ N)) := by
    ext ℓ
    simp only [hF, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hp, hnd, hy1, hy2⟩
      exact ⟨⟨⟨h1, Nat.le_floor hy2⟩, hp, hy1⟩, hnd⟩
    · rintro ⟨⟨⟨h1, hfl⟩, hp, hy1⟩, hnd⟩
      have hy2 : (ℓ : ℝ) ≤ y ^ 2 := (Nat.le_floor_iff (sq_nonneg y)).mp hfl
      have hℓN : ℓ ≤ N := by exact_mod_cast le_trans hy2 hyN
      exact ⟨⟨h1, hℓN⟩, hp, hnd, hy1, hy2⟩
  have hsum := Finset.sum_filter_add_sum_filter_not F (fun p => p ∣ N) (fun p => (1 : ℝ) / (p : ℝ))
  have hbad : ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (N : ℝ) / y := by
    have hsub : F.filter (fun p => p ∣ N) ⊆ N.primeFactors := by
      intro p hp
      rw [Finset.mem_filter, hF, Finset.mem_filter] at hp
      rw [Nat.mem_primeFactors]
      exact ⟨hp.1.2.1, hp.2, hN.ne'⟩
    have h1 : ∀ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) ≤ 1 / y := by
      intro p hp
      rw [Finset.mem_filter, hF, Finset.mem_filter] at hp
      exact one_div_le_one_div_of_le hy hp.1.2.2.le
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    rw [nsmul_eq_mul] at h2
    have h3 : ((F.filter (fun p => p ∣ N)).card : ℝ) ≤ 2 * Real.log (N : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) (aFacts_card_primeFactors_le N hN)
    calc ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ)
        ≤ ((F.filter (fun p => p ∣ N)).card : ℝ) * (1 / y) := h2
      _ ≤ 2 * Real.log (N : ℝ) * (1 / y) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * Real.log (N : ℝ) / y := by ring
  have hnonneg : 0 ≤ ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg (fun p _ => by positivity)
  rw [hsplit, ← hF, abs_le]
  constructor <;> linarith

/-! ### Mertens short adapter (from `InteriorMertensAdapter`) -/

def MertensShortEstimate : Prop :=
    ∀ β₀ : ℝ, β₀ < 1 → (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y →
      |(∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) - Real.log 2| ≤
        C * y ^ (max ((1 + β₀) / 2) (5 / 6) - 1) * (Real.log y) ^ 2

theorem mertensBand_of_short (hshort : MertensShortEstimate) (hZ : ZeroFree) : MertensBand := by
  intro τ hτ
  obtain ⟨β₀, hβ₀, hzf⟩ := hZ
  obtain ⟨C, hC, hM⟩ := hshort β₀ hβ₀ hzf
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - max ((1 + β₀) / 2) (5 / 6) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    have h0 : max ((1 + β₀) / 2) (5 / 6) < 1 := max_lt (by linarith) (by norm_num)
    linarith
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x ^ (2 : ℝ) / x ^ δ) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop 2 hδpos).tendsto_div_nhds_zero
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ (2 : ℝ) / x ^ δ < τ / C :=
    h1.eventually_lt_const (div_pos hτ hC)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max T₀ 3, le_max_right _ _, fun y hy => ?_⟩
  have hy3 : 3 ≤ y := le_trans (le_max_right _ _) hy
  have h3 := hT₀ y (le_trans (le_max_left _ _) hy)
  have h4 := hM y hy3
  have hypos : 0 < y := by linarith
  have h5 : y ^ (max ((1 + β₀) / 2) (5 / 6) - 1) = (y ^ δ)⁻¹ := by
    rw [← Real.rpow_neg hypos.le]
    congr 1; rw [hδ]; ring
  have h7 : C * y ^ (max ((1 + β₀) / 2) (5 / 6) - 1) * (Real.log y) ^ 2
      = C * (Real.log y ^ (2 : ℝ) / y ^ δ) := by
    rw [h5, Real.rpow_two]; ring
  rw [h7] at h4
  refine le_trans h4 ?_
  calc C * (Real.log y ^ (2 : ℝ) / y ^ δ) ≤ C * (τ / C) :=
        mul_le_mul_of_nonneg_left h3.le hC.le
    _ = τ := by field_simp

/-! ### Mean-square bounds (from `InteriorMeanSquare`) -/

theorem c1_norm_le_one (N n : ℕ) : ‖c1 N n‖ ≤ 1 := by
  unfold c1
  split_ifs with h
  · have hn : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h.1.one_lt
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.2.2
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (hn.trans_le hnN)
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.log_pos hn).le hlogN.le)]
    exact (div_le_one hlogN).2 (Real.log_le_log (by positivity) hnN)
  · simp

theorem c2_norm_le_one (N n : ℕ) : ‖c2 N n‖ ≤ 1 := by
  unfold c2; split_ifs <;> simp

theorem c1_eq_zero_of_not_coprime (N n : ℕ) (h : ¬ Nat.Coprime n N) : c1 N n = 0 := by
  unfold c1; refine ite_eq_right ?_
  rintro ⟨hp, hdiv, _⟩; exact h (hp.coprime_iff_not_dvd.mpr hdiv)

theorem c2_eq_zero_of_not_coprime (N n : ℕ) (h : ¬ Nat.Coprime n N) : c2 N n = 0 := by
  simp [c2, h]

private theorem prime_square_sum_le (c : ℕ → ℂ) (hnorm : ∀ n, ‖c n‖ ≤ 1)
    (hprime : ∀ n, ¬ n.Prime → c n = 0) (U : ℕ) :
    ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 ≤ (U.primeCounting : ℝ) := by
  have hset : (Finset.Icc 1 U).filter Nat.Prime = U.primesLE := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩⟩
  calc
    ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 = ∑ n ∈ (Finset.Icc 1 U).filter Nat.Prime, ‖c n‖ ^ 2 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun n _ => by by_cases h : n.Prime <;> simp [h, hprime])
    _ ≤ ∑ _n ∈ (Finset.Icc 1 U).filter Nat.Prime, (1 : ℝ) :=
      Finset.sum_le_sum (fun n _ => by nlinarith [norm_nonneg (c n), hnorm n])
    _ = (U.primeCounting : ℝ) := by
      rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]

theorem eventually_c1_mean_square : ∀ᶠ N : ℕ in atTop, ∀ U : ℕ,
    (N : ℝ) ^ (1 / 2 : ℝ) ≤ (U : ℝ) →
    ∑ n ∈ Finset.Icc 1 U, ‖c1 N n‖ ^ 2 ≤
      (2 * (Real.log 4 + 1)) * (U : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop X₀, eventually_ge_atTop (2 : ℕ)] with N hX hN U hNU
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
  have hlogU : Real.log (N : ℝ) / 2 ≤ Real.log (U : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hNU
    rwa [Real.log_rpow (by positivity : 0 < (N : ℝ)), one_div, inv_mul_eq_div] at h
  have hcount := hX₀ (U : ℝ) (hX.trans hNU)
  rw [Nat.floor_natCast] at hcount
  calc
    ∑ n ∈ Finset.Icc 1 U, ‖c1 N n‖ ^ 2 ≤ (U.primeCounting : ℝ) :=
      prime_square_sum_le (c1 N) (c1_norm_le_one N) (fun n hn => by simp [c1, hn]) U
    _ ≤ (Real.log 4 + 1) * (U : ℝ) / Real.log (U : ℝ) := hcount
    _ ≤ (Real.log 4 + 1) * (U : ℝ) / (Real.log (N : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlogU
    _ = (2 * (Real.log 4 + 1)) * (U : ℝ) / Real.log (N : ℝ) := by ring

theorem c2_mean_square (N U : ℕ) : ∑ n ∈ Finset.Icc 1 U, ‖c2 N n‖ ^ 2 ≤ (U : ℝ) := by
  calc
    ∑ n ∈ Finset.Icc 1 U, ‖c2 N n‖ ^ 2 ≤ ∑ _n ∈ Finset.Icc 1 U, (1 : ℝ) :=
      Finset.sum_le_sum (fun n _ => by nlinarith [norm_nonneg (c2 N n), c2_norm_le_one N n])
    _ = (U : ℝ) := by simp [Nat.card_Icc]

/-! ### Dyadic boxes and normalized Vaughan coefficient (from `InteriorNormalizedBoxes`) -/

theorem typeII_dyadic (g : ℕ → ℂ) (D n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x =
      ∑ x ∈ Finset.Ioc D (D * 2 ^ n), g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : D * 2 ^ (n + 1) = 2 * (D * 2 ^ n) := by ring
    rw [Finset.sum_range_succ, ih, h]
    exact Finset.sum_Ioc_consecutive g (Nat.le_mul_of_pos_right D (Nat.two_pow_pos n))
      (Nat.le_mul_of_pos_left _ (by norm_num))

theorem typeII_sum_dyadic (g : ℕ → ℂ) (D N n : ℕ) (hN : N ≤ D * 2 ^ n)
    (hg : ∀ x, N < x → g x = 0) :
    ∑ x ∈ Finset.Icc (D + 1) N, g x =
      ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x := by
  rw [typeII_dyadic, Finset.Icc_add_one_left_eq_Ioc]
  refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hN) (fun x hx hx' => hg x ?_)
  rw [Finset.mem_Ioc] at hx hx'
  exact lt_of_not_ge (fun h => hx' ⟨hx.1, h⟩)

theorem typeII_sum_dyadic2 (f : ℕ → ℕ → ℂ) (D R N n : ℕ)
    (hND : N ≤ D * 2 ^ n) (hNR : N ≤ R * 2 ^ n)
    (hf : ∀ d r, 1 ≤ d → 1 ≤ r → (N < d ∨ N < r) → f d r = 0) :
    ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (R * 2 ^ j) (2 * (R * 2 ^ j)), f d r := by
  have h1 : ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
        ∑ r ∈ Finset.Icc (R + 1) N, f d r := by
    refine typeII_sum_dyadic (fun d => ∑ r ∈ Finset.Icc (R + 1) N, f d r) D N n hND
      (fun d hd => Finset.sum_eq_zero (fun r hr => ?_))
    have hr1 : 1 ≤ r := le_trans (Nat.le_add_left 1 R) (Finset.mem_Icc.mp hr).1
    exact hf d r (by omega) hr1 (Or.inl hd)
  rw [h1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
  exact typeII_sum_dyadic (fun r => f d r) R N n hNR (fun r hr => hf d r hd1 (by omega) (Or.inr hr))

theorem typeII_eventually : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    2 ≤ N ∧ (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((D0 N : ℕ) : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((R0 N : ℕ) : ℝ) ∧ 3 ≤ Real.log (N : ℝ) := by
  refine ⟨2 ^ 100, fun N hN => ?_⟩
  have hN' : ((2 : ℝ) ^ (100 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hN'
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
    have h : ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) := h.symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hN' (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hN1 (by norm_num)
  have h3 : (N : ℝ) ^ ((3 : ℝ) / 50) = (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [← Real.rpow_add hN0]; congr 1; norm_num
  have h4 : (N : ℝ) ^ ((2 : ℝ) / 5) = (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((7 : ℝ) / 20) := by
    rw [← Real.rpow_add hN0]; congr 1; norm_num
  have h5 : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ ((7 : ℝ) / 20) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h6 : (N : ℝ) ^ ((3 : ℝ) / 50) < ((D0 N : ℕ) : ℝ) + 1 := by unfold D0 U0; exact Nat.lt_floor_add_one _
  have h7 : (N : ℝ) ^ ((2 : ℝ) / 5) < ((R0 N : ℕ) : ℝ) + 1 := by unfold R0 V0; exact Nat.lt_floor_add_one _
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := le_trans zero_le_one h1
  refine ⟨le_trans (by norm_num) hN, ?_, ?_, ?_⟩
  · rw [h3] at h6; linarith [mul_le_mul_of_nonneg_left h2 h0]
  · rw [h4] at h7; linarith [mul_le_mul_of_nonneg_left (le_trans h2 h5) h0]
  · have h8 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN'
    rw [Real.log_pow] at h8; have h9 := Real.log_two_gt_d9; push_cast at h8; linarith

theorem typeII_count (N : ℕ) (hN : 2 ≤ N) (hL : 3 ≤ Real.log (N : ℝ)) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
  push_cast; linarith

theorem typeII_norm_cV_le (V₀ : ℝ) (n : ℕ) : ‖cV V₀ n‖ ≤ Real.log (n : ℝ) := by
  have h1 : ∀ ℓ : ℕ, ‖((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ)‖ =
      ArithmeticFunction.vonMangoldt ℓ := fun ℓ => by
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  unfold cV
  refine (norm_sum_le _ _).trans ?_
  simp only [h1]
  rw [← ArithmeticFunction.vonMangoldt_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem typeII_norm_Rz_le (z : ℝ) (n : ℕ) : ‖Rz z n‖ ≤ 1 := by
  unfold Rz; split_ifs <;> simp

theorem typeII_nu_eq (z : ℝ) (m : ℕ) :
    nu z m = (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) := by
  unfold nu Rz
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  by_cases h1 : m = 1
  · subst h1; simp
  have hiff : (∀ p ∈ m.primeFactors, z < (p : ℝ)) ↔ z < (m.minFac : ℝ) := by
    constructor
    · intro h; exact h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd m, hm.ne'⟩)
    · intro h p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have hle' : ((m.minFac : ℕ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
      exact lt_of_lt_of_le h hle'
  by_cases h : z < (m.minFac : ℝ)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left (Or.inr h), mul_one]
  · have hor : ¬ (m = 1 ∨ z < (m.minFac : ℝ)) := by rintro (h' | h') <;> [exact h1 h'; exact h h']
    rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right hor, mul_zero]

def vaughanBeta (ζ : ℝ) (N R r : ℕ) : ℂ :=
  if R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ r ≤ N then
    (cV (V0 N) r * Rz (zz ζ N) r) / (Real.log (N : ℝ) : ℂ)
  else 0

theorem vaughanBeta_norm_le_one {ζ : ℝ} {N : ℕ} (hN : 2 ≤ N) (R r : ℕ) :
    ‖vaughanBeta ζ N R r‖ ≤ 1 := by
  unfold vaughanBeta
  split_ifs with h
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast show 1 ≤ r by omega
    have hrN : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.2.2.2
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, div_le_one hL]
    calc ‖cV (V0 N) r‖ * ‖Rz (zz ζ N) r‖ ≤ Real.log (r : ℝ) * 1 :=
          mul_le_mul (typeII_norm_cV_le _ _) (typeII_norm_Rz_le _ _) (norm_nonneg _) (Real.log_nonneg hr1)
      _ ≤ Real.log (N : ℝ) := by simpa using Real.log_le_log (by positivity) hrN
  · simp

theorem vaughanBeta_support {ζ : ℝ} {N R r : ℕ} (h : vaughanBeta ζ N R r ≠ 0) :
    R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ (r = 1 ∨ zz ζ N < (r.minFac : ℝ)) := by
  unfold vaughanBeta at h
  split_ifs at h with hR
  · refine ⟨hR.1, hR.2.1, hR.2.2.1, ?_⟩
    by_contra! hbad
    have hp : r.minFac ∈ r.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hbad.1, Nat.minFac_dvd r, by omega⟩
    have hzero : Rz (zz ζ N) r = 0 := by
      unfold Rz; exact ite_eq_right fun hall => (not_lt.mpr hbad.2) (hall _ hp)
    simp [hzero] at h
  · exact False.elim (h rfl)

end

end KcRadWAsym.Loc
