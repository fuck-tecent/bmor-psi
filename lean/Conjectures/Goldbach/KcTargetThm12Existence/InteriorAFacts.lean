import Conjectures.Goldbach.KcTargetThm12Existence.InteriorTypeDefs

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/

/-!
Structure of the multiplier set for large even `N`.
-/

namespace KcSieveInterior

open Finset KcSieveParameters

variable {ζ : ℝ}

lemma kc_sqf_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs a ha) (hs b hb)).mpr hab)
  · intro i hi
    exact (hs i hi).prime.irreducible.squarefree

lemma kc_comb (k N : ℕ) (P : Fin k → Finset ℕ) (hP : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hbound : ∀ f ∈ Fintype.piFinset P, ∏ i, f i ≤ N) (F : ℕ → ℝ) :
    (∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)), F a)
      = ∑ f ∈ Fintype.piFinset P, F (∏ i, f i) := by
  -- facts on f in piFinset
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
  · intro f hf
    rfl

/-! ### Facts for large `N` -/

/-- `K * (log N) ^ s ≤ (log N) ^ t` for large `N`, when `s < t`. -/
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

/-- `c < log N` for large `N`. -/
theorem aFacts_eventually_log_gt (c : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c < Real.log (N : ℝ) := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp (h2.eventually (Filter.eventually_gt_atTop c))

/-- `exp ((log N) ^ (ε / 2))` exceeds any bound for large `N`. -/
theorem aFacts_eventually_exp_ge (ε : ℝ) (hε : 0 < ε) (T : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → T ≤ Real.exp (Real.log (N : ℝ) ^ (ε / 2)) := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp h2
  have h4 : Filter.Tendsto (fun N : ℕ => Real.exp (Real.log (N : ℝ) ^ (ε / 2)))
      Filter.atTop Filter.atTop := Real.tendsto_exp_atTop.comp h3
  exact Filter.eventually_atTop.mp (h4.eventually (Filter.eventually_ge_atTop T))

/-- `2 * log N / exp ((log N) ^ (ε / 2))` is small for large `N`. -/
theorem aFacts_eventually_log_div_exp (ε : ℝ) (hε : 0 < ε) (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * Real.log (N : ℝ) / Real.exp (Real.log (N : ℝ) ^ (ε / 2)) ≤ τ := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp h2
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (2 / ε) * Real.exp (-1 * x)) Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / ε) 1 one_pos
  have h4 : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ) ^ (ε / 2)) ^ (2 / ε) * Real.exp (-1 * Real.log (N : ℝ) ^ (ε / 2)) < τ / 2 :=
    (h1.comp h3).eventually_lt_const (by positivity)
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℝ) < Real.log (N : ℝ) :=
    h2.eventually (Filter.eventually_gt_atTop 0)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h4.and h5)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hlt, hL⟩ := hN₀ N hN
  have h6 : (Real.log (N : ℝ) ^ (ε / 2)) ^ (2 / ε) = Real.log (N : ℝ) := by
    rw [← Real.rpow_mul hL.le]
    have h7 : ε / 2 * (2 / ε) = 1 := by field_simp
    rw [h7, Real.rpow_one]
  have hE : 0 < Real.exp (Real.log (N : ℝ) ^ (ε / 2)) := Real.exp_pos _
  rw [h6, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hE] at hlt
  rw [div_le_iff₀ hE]
  linarith

/-! ### The scales -/

/-- The scale written with a natural power of `7`. -/
theorem aFacts_lam_eq (ε : ℝ) (N j : ℕ) :
    lam ε N j = (7 : ℝ) ^ (j - 1) * Real.log (N : ℝ) ^ (ε / 2) := by
  unfold lam
  rw [Real.rpow_natCast]

theorem aFacts_lam_one (ε : ℝ) (N : ℕ) : lam ε N 1 = Real.log (N : ℝ) ^ (ε / 2) := by
  rw [aFacts_lam_eq]
  simp

theorem aFacts_lam_pos (ε : ℝ) (N j : ℕ) (hL : 0 < Real.log (N : ℝ)) : 0 < lam ε N j := by
  rw [aFacts_lam_eq]
  have h1 : 0 < Real.log (N : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hL (ε / 2)
  positivity

theorem aFacts_lam_mono (ε : ℝ) (N : ℕ) (hL : 0 < Real.log (N : ℝ)) {i j : ℕ} (hij : i ≤ j) :
    lam ε N i ≤ lam ε N j := by
  rw [aFacts_lam_eq, aFacts_lam_eq]
  have h1 : (7 : ℝ) ^ (i - 1) ≤ (7 : ℝ) ^ (j - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hL (ε / 2)).le

theorem aFacts_lam_succ (ε : ℝ) (N j : ℕ) (hj : 1 ≤ j) : lam ε N (j + 1) = 7 * lam ε N j := by
  rw [aFacts_lam_eq, aFacts_lam_eq]
  have h1 : j + 1 - 1 = (j - 1) + 1 := by omega
  rw [h1, pow_succ]
  ring

/-- The inequalities between the scales and `log N` that hold for large `N`. -/
theorem aFacts_eventually_scales (ε : ℝ) (hε2 : ε < 1 / 2) (hζ : ε / 2 < ζ) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 < Real.log (N : ℝ) ∧
      2 * lam ε N k ≤ Real.log (N : ℝ) ^ ζ ∧
      2 * (k : ℝ) * lam ε N k ≤ Real.log (N : ℝ) / 100 ∧
      2 * lam ε N k ≤ Real.log (N : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := aFacts_eventually_log_gt 1
  obtain ⟨N₂, hN₂⟩ := aFacts_eventually_const_rpow_le (2 * (7 : ℝ) ^ (k - 1)) (ε / 2)
    ζ hζ
  obtain ⟨N₃, hN₃⟩ := aFacts_eventually_const_rpow_le (200 * (k : ℝ) * (7 : ℝ) ^ (k - 1)) (ε / 2)
    1 (by linarith)
  obtain ⟨N₄, hN₄⟩ := aFacts_eventually_const_rpow_le (2 * (7 : ℝ) ^ (k - 1)) (ε / 2)
    1 (by linarith)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have h2 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have h3 := hN₃ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have h4 := hN₄ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  rw [Real.rpow_one] at h3 h4
  rw [aFacts_lam_eq]
  refine ⟨h1, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-! ### The ranges -/

theorem aFacts_mem_Pset {ε : ℝ} {N k : ℕ} {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ Pset ε N k i ↔ (1 ≤ ℓ ∧ ℓ ≤ N) ∧ ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
      Real.exp (lam ε N ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ε N ((i : ℕ) + 1)) := by
  unfold Pset
  rw [Finset.mem_filter, Finset.mem_Icc]

/-- The elements of a range are primes not dividing `N`, larger than `exp (L ^ (ε / 2))` and
at most `exp (2 * lam k)`. -/
theorem aFacts_Pset_bounds {ε : ℝ} {N k : ℕ} (hL : 0 < Real.log (N : ℝ)) {i : Fin k} {ℓ : ℕ}
    (hℓ : ℓ ∈ Pset ε N k i) :
    ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ Real.exp (Real.log (N : ℝ) ^ (ε / 2)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ε N k) := by
  obtain ⟨_, hp, hnd, hlo, hhi⟩ := aFacts_mem_Pset.mp hℓ
  have hik : (i : ℕ) + 1 ≤ k := i.isLt
  refine ⟨hp, hnd, ?_, ?_⟩
  · have h1 : lam ε N 1 ≤ lam ε N ((i : ℕ) + 1) := aFacts_lam_mono ε N hL (by omega)
    rw [aFacts_lam_one] at h1
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr h1) hlo
  · have h1 : lam ε N ((i : ℕ) + 1) ≤ lam ε N k := aFacts_lam_mono ε N hL hik
    exact le_trans hhi (Real.exp_le_exp.mpr (by linarith))

/-- The ranges are pairwise disjoint. -/
theorem aFacts_Pset_disjoint (ε : ℝ) (N k : ℕ) (hL : 0 < Real.log (N : ℝ)) :
    ∀ i j : Fin k, i ≠ j → Disjoint (Pset ε N k i) (Pset ε N k j) := by
  have key : ∀ i j : Fin k, (i : ℕ) < (j : ℕ) → Disjoint (Pset ε N k i) (Pset ε N k j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro ℓ hi hj
    obtain ⟨_, _, _, _, hhi⟩ := aFacts_mem_Pset.mp hi
    obtain ⟨_, _, _, hlo, _⟩ := aFacts_mem_Pset.mp hj
    have h1 : lam ε N ((i : ℕ) + 1 + 1) ≤ lam ε N ((j : ℕ) + 1) :=
      aFacts_lam_mono ε N hL (by omega)
    have h2 : lam ε N ((i : ℕ) + 1 + 1) = 7 * lam ε N ((i : ℕ) + 1) :=
      aFacts_lam_succ ε N _ (by omega)
    have h3 : 0 < lam ε N ((i : ℕ) + 1) := aFacts_lam_pos ε N _ hL
    have h4 : 2 * lam ε N ((i : ℕ) + 1) < lam ε N ((j : ℕ) + 1) := by linarith
    have h5 := Real.exp_lt_exp.mpr h4
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- Every prime factor of a multiplier lies in one of the ranges. -/
theorem aFacts_primeFactor_mem {ε : ℝ} {N k : ℕ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pset ε N k i) (Pset ε N k j))
    {a : ℕ} (ha : a ∈ Aset ε N k) {p : ℕ} (hp : p ∈ a.primeFactors) :
    ∃ i : Fin k, p ∈ Pset ε N k i := by
  obtain ⟨_, _, hcard, hone⟩ := mem_Aset.mp ha
  have hSd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i => a.primeFactors.filter (fun ℓ => ℓ ∈ Pset ε N k i)) := by
    intro i _ j _ hij
    exact Finset.disjoint_filter.mpr
      (fun x _ hx1 hx2 => (Finset.disjoint_left.mp (hdisj i j hij)) hx1 hx2)
  have hU : ((Finset.univ : Finset (Fin k)).biUnion
      (fun i => a.primeFactors.filter (fun ℓ => ℓ ∈ Pset ε N k i))).card = k := by
    rw [Finset.card_biUnion hSd]
    simp only [hone]
    simp
  have hsub : (Finset.univ : Finset (Fin k)).biUnion
      (fun i => a.primeFactors.filter (fun ℓ => ℓ ∈ Pset ε N k i)) ⊆ a.primeFactors := by
    intro q hq
    obtain ⟨i, _, hqi⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqi).1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hU, hcard])
  rw [← heq] at hp
  obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
  exact ⟨i, (Finset.mem_filter.mp hpi).2⟩

/-- A power of the top of the last range against `N ^ (1 / 100)`. -/
theorem aFacts_exp_pow_le (ε : ℝ) (N k : ℕ) (hN : 0 < N)
    (h : 2 * (k : ℝ) * lam ε N k ≤ Real.log (N : ℝ) / 100) :
    Real.exp (2 * lam ε N k) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hN']
  apply Real.exp_le_exp.mpr
  have h1 : (k : ℝ) * (2 * lam ε N k) = 2 * (k : ℝ) * lam ε N k := by ring
  rw [h1]
  linarith

/-- A squarefree number is the product of its prime factors (in the reals). -/
theorem aFacts_cast_eq_prod {a : ℕ} (hsq : Squarefree a) :
    (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) := by
  have h0 := Nat.prod_primeFactors_of_squarefree hsq
  have h2 : ((∏ p ∈ a.primeFactors, p : ℕ) : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) :=
    Nat.cast_prod _ _
  rw [h0] at h2
  exact h2

/-- A multiplier is at most the `k`-th power of the top of the last range. -/
theorem aFacts_small {ε : ℝ} {N k : ℕ} (hL : 0 < Real.log (N : ℝ))
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pset ε N k i) (Pset ε N k j))
    {a : ℕ} (ha : a ∈ Aset ε N k) :
    (a : ℝ) ≤ Real.exp (2 * lam ε N k) ^ k := by
  have hcard := Aset_card_primeFactors ha
  have h1 : (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) :=
    aFacts_cast_eq_prod (Aset_squarefree ha)
  calc (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) := h1
    _ ≤ ∏ _p ∈ a.primeFactors, Real.exp (2 * lam ε N k) :=
        Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => by
          obtain ⟨i, hi⟩ := aFacts_primeFactor_mem hdisj ha hp
          exact (aFacts_Pset_bounds hL hi).2.2.2)
    _ = Real.exp (2 * lam ε N k) ^ k := by rw [Finset.prod_const, hcard]

/-- The cardinality of the multiplier set. -/
theorem aFacts_card_le {ε : ℝ} {N k : ℕ}
    (hsmall : ∀ a ∈ Aset ε N k, (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)) :
    ((Aset ε N k).card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
  have hsub : Aset ε N k ⊆ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 100))) := by
    intro a ha
    rw [Finset.mem_Icc]
    exact ⟨Aset_pos ha, Nat.le_floor (hsmall a ha)⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : (Aset ε N k).card ≤ Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 100)) := by omega
  have h3 : ((Aset ε N k).card : ℝ) ≤ ((Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 100)) : ℕ) : ℝ) := by
    exact_mod_cast h2
  exact le_trans h3 (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _))

/-- The sum over the multipliers of a product over the prime factors factorises. -/
theorem aFacts_prod_formula {ε : ℝ} {N k : ℕ} (hL : 0 < Real.log (N : ℝ))
    (hbound : Real.exp (2 * lam ε N k) ^ k ≤ (N : ℝ)) (f : ℕ → ℝ) :
    ∑ a ∈ Aset ε N k, ∏ p ∈ a.primeFactors, f p = ∏ i : Fin k, ∑ ℓ ∈ Pset ε N k i, f ℓ := by
  have hdisj := aFacts_Pset_disjoint ε N k hL
  have hP : ∀ i : Fin k, ∀ p ∈ Pset ε N k i, p.Prime :=
    fun i p hp => (aFacts_mem_Pset.mp hp).2.1
  have hb : ∀ g ∈ Fintype.piFinset (Pset ε N k), ∏ i, g i ≤ N := by
    intro g hg
    rw [Fintype.mem_piFinset] at hg
    have h1 : ((∏ i, g i : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin k, (g i : ℝ) ≤ ∏ _i : Fin k, Real.exp (2 * lam ε N k) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg (g i))
              (fun i _ => (aFacts_Pset_bounds hL (hg i)).2.2.2)
        _ = Real.exp (2 * lam ε N k) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (N : ℝ) := hbound
    exact_mod_cast h1
  have h := kc_comb k N (Pset ε N k) hP hdisj hb (fun a => ∏ p ∈ a.primeFactors, f p)
  have hA : ∑ a ∈ Aset ε N k, ∏ p ∈ a.primeFactors, f p
      = ∑ g ∈ Fintype.piFinset (Pset ε N k), ∏ p ∈ (∏ i, g i).primeFactors, f p := by
    refine Eq.trans ?_ h
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    unfold Aset
    refine @Finset.filter_congr ℕ _ _ (_) (_) _ (fun a _ => ?_)
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact ⟨h2, h3, fun i => by convert h4 i⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨h2, h3, fun i => by convert h4 i⟩
  rw [hA, Finset.prod_univ_sum (Pset ε N k) (fun _ ℓ => f ℓ)]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  rw [Fintype.mem_piFinset] at hg
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hj : g i ∈ Pset ε N k j := by rw [hij]; exact hg j
    exact (Finset.disjoint_left.mp (hdisj i j hne)) (hg i) hj
  have h1 : ∏ i, g i = ∏ p ∈ Finset.univ.image g, p :=
    (Finset.prod_image (s := Finset.univ) (g := g) (f := fun p => p)
      (fun i _ j _ h => hinj h)).symm
  have h2 : (∏ i, g i).primeFactors = Finset.univ.image g := by
    rw [h1]
    apply Nat.primeFactors_prod
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hP i _ (hg i)
  rw [h2, Finset.prod_image (s := Finset.univ) (g := g) (f := f) (fun i _ j _ h => hinj h)]

/-- The sum of the reciprocals of the multipliers. -/
theorem aFacts_sum_inv {ε : ℝ} {N k : ℕ} (hL : 0 < Real.log (N : ℝ))
    (hbound : Real.exp (2 * lam ε N k) ^ k ≤ (N : ℝ)) :
    ∑ a ∈ Aset ε N k, (1 : ℝ) / (a : ℝ) = Vn ε N k := by
  have h := aFacts_prod_formula hL hbound (fun p => (1 : ℝ) / (p : ℝ))
  unfold Vn
  rw [← h]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have h1 : (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) :=
    aFacts_cast_eq_prod (Aset_squarefree ha)
  rw [Finset.prod_div_distrib, Finset.prod_const_one, ← h1]

/-- Bounds for the normalisation when every range carries a mass close to `log 2`. -/
theorem aFacts_V_bounds {ε : ℝ} {N k : ℕ}
    (h : ∀ i : Fin k, |∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ) - Real.log 2| ≤ 1 / 10) :
    (1 / 2 : ℝ) ^ k ≤ Vn ε N k ∧ Vn ε N k ≤ 1 := by
  have hlog1 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlo : ∀ i : Fin k, (1 / 2 : ℝ) ≤ ∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ) := by
    intro i
    have h1 := (abs_le.mp (h i)).1
    linarith
  have hhi : ∀ i : Fin k, ∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ) ≤ 1 := by
    intro i
    have h1 := (abs_le.mp (h i)).2
    linarith
  unfold Vn
  constructor
  · calc (1 / 2 : ℝ) ^ k = ∏ _i : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin k, ∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => by norm_num) (fun i _ => hlo i)
  · exact Finset.prod_le_one₀ (fun i _ => le_trans (by norm_num) (hlo i)) (fun i _ => hhi i)

/-! ### The mass of a range -/

/-- The prime-reciprocal band estimate delivered by Mertens under the frozen hypothesis. -/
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

/-- Removing the primes dividing `N` from the primes between `y` and `y ^ 2` changes the sum of
the reciprocals by at most `2 * log N / y`. -/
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
  have hsum := Finset.sum_filter_add_sum_filter_not F (fun p => p ∣ N)
    (fun p => (1 : ℝ) / (p : ℝ))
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

/-- Each range carries the mass `log 2` in the limit (without the parity hypothesis). -/
theorem aFacts_Pset_sum_close (hMertens : MertensBand) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (k : ℕ)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ i : Fin k, |∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ) - Real.log 2| ≤ τ := by
  obtain ⟨T, _, hT⟩ := hMertens (τ / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := aFacts_eventually_scales (ζ := 1) ε hε2 (by linarith) k
  obtain ⟨N₂, hN₂⟩ := aFacts_eventually_exp_ge ε hε T
  obtain ⟨N₃, hN₃⟩ := aFacts_eventually_log_div_exp ε hε (τ / 2) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun N hN i => ?_⟩
  obtain ⟨hL1, _, _, hlamL⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  have hTy := hN₂ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hrem := hN₃ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hL : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hL
      simp at hL
    · exact h
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hik : (i : ℕ) + 1 ≤ k := i.isLt
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp (lam ε N ((i : ℕ) + 1)) := ⟨_, rfl⟩
  have hy0 : Real.exp (Real.log (N : ℝ) ^ (ε / 2)) ≤ y := by
    have h1 : lam ε N 1 ≤ lam ε N ((i : ℕ) + 1) := aFacts_lam_mono ε N hL (by omega)
    rw [aFacts_lam_one] at h1
    rw [hy]
    exact Real.exp_le_exp.mpr h1
  have hyT : T ≤ y := le_trans hTy hy0
  have hypos : 0 < y := by rw [hy]; exact Real.exp_pos _
  have hy2 : y ^ 2 = Real.exp (2 * lam ε N ((i : ℕ) + 1)) := by
    rw [hy, ← Real.exp_nat_mul]
    norm_num
  have hyN : y ^ 2 ≤ (N : ℝ) := by
    rw [hy2]
    have h1 : lam ε N ((i : ℕ) + 1) ≤ lam ε N k := aFacts_lam_mono ε N hL hik
    calc Real.exp (2 * lam ε N ((i : ℕ) + 1)) ≤ Real.exp (Real.log (N : ℝ)) :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans hlamL)
      _ = (N : ℝ) := Real.exp_log hN'
  have hP : Pset ε N k i = (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
      y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2) := by
    ext ℓ
    rw [aFacts_mem_Pset, Finset.mem_filter, Finset.mem_Icc, hy2, hy]
  have h1 := aFacts_range_sum N hNpos y hypos hyN
  rw [← hP] at h1
  have h2 := hT y hyT
  have h3 : 2 * Real.log (N : ℝ) / y ≤ τ / 2 :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hy0) hrem
  have h4 := abs_sub_le (∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ))
    (∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
      (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) (Real.log 2)
  linarith

/-! ### The two results -/

theorem aGood_eventually (hMertens : MertensBand) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hζ : ε / 2 < ζ)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ζ ε N k := by
  obtain ⟨N₁, hN₁⟩ := aFacts_eventually_scales ε hε2 hζ k
  obtain ⟨N₂, hN₂⟩ := aFacts_Pset_sum_close hMertens ε hε hε2 k (1 / 10) (by norm_num)
  refine ⟨max N₁ N₂, fun N hN _ => ?_⟩
  obtain ⟨hL1, hzz, hsmall, _⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  have hV := hN₂ N (le_trans (le_max_right _ _) hN)
  have hL : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hL
      simp at hL
    · exact h
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hdisj := aFacts_Pset_disjoint ε N k hL
  have hpow : Real.exp (2 * lam ε N k) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
    aFacts_exp_pow_le ε N k hNpos hsmall
  have hpowN : Real.exp (2 * lam ε N k) ^ k ≤ (N : ℝ) := by
    refine le_trans hpow ?_
    calc (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hmem : ∀ a ∈ Aset ε N k, ∀ p ∈ a.primeFactors, p.Prime ∧ ¬ (p ∣ N) ∧
      Real.exp (Real.log (N : ℝ) ^ (ε / 2)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * lam ε N k) := by
    intro a ha p hp
    obtain ⟨i, hi⟩ := aFacts_primeFactor_mem hdisj ha hp
    exact aFacts_Pset_bounds hL hi
  have hsm : ∀ a ∈ Aset ε N k, (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
    fun a ha => le_trans (aFacts_small hL hdisj ha) hpow
  obtain ⟨hVlo, hVhi⟩ := aFacts_V_bounds hV
  -- the hypothesis on `k` is not needed below; this line only records it as used
  have hk' : 0 < k := hk
  exact
    { cop := fun a ha => Nat.coprime_of_dvd (fun p hp hpa =>
        (hmem a ha p (Nat.mem_primeFactors.mpr
          ⟨hp, hpa, Nat.pos_iff_ne_zero.mp (Aset_pos ha)⟩)).2.1)
      small := hsm
      pf_lo := fun a ha p hp => (hmem a ha p hp).2.2.1
      pf_hi := fun a ha p hp =>
        le_trans (hmem a ha p hp).2.2.2 (Real.exp_le_exp.mpr hzz)
      card_le := aFacts_card_le hsm
      prod_formula := aFacts_prod_formula hL hpowN
      sum_inv := aFacts_sum_inv hL hpowN
      V_lo := hVlo
      V_hi := hVhi }

/-- Each range carries the mass `log 2` in the limit. -/
theorem Pset_sum_tendsto (hMertens : MertensBand) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (k : ℕ)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ i : Fin k, |∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ) - Real.log 2| ≤ τ := by
  obtain ⟨N₀, hN₀⟩ := aFacts_Pset_sum_close hMertens ε hε hε2 k τ hτ
  exact ⟨N₀, fun N hN _ i => hN₀ N hN i⟩

end KcSieveInterior
