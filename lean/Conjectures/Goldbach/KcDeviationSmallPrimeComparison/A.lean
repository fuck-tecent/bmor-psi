import Mathlib
import Main
import Conjectures.Goldbach.DynShiftSieve
import Conjectures.Goldbach.FourthEnergy
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.GrhProgressionError

namespace KcSPC

open Finset

-- @@ defs

/-- prime weight: log p on primes, 0 elsewhere -/
noncomputable def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- the density factor V / phi V -/
noncomputable def kap (V : ℕ) : ℝ := (V : ℝ) / (Nat.totient V : ℝ)

/-- centred initial-segment weight on 1..x : w t minus kap V times the indicator of gcd (t, V) = 1 -/
noncomputable def A (V x : ℕ) (t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ x then w t - (if Nat.Coprime t V then kap V else 0) else 0

/-- additive character e(x) -/
noncomputable def eF (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- exponential sum of a coefficient sequence over 0..H -/
noncomputable def expo (H : ℕ) (a : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ k ∈ range (H + 1), (a k : ℂ) * eF ((k : ℝ) * α)

/-- correlation of a coefficient sequence at shift d, summed over 0..H -/
noncomputable def corr (H : ℕ) (a : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ t ∈ range (H + 1), a t * a (t + d)

/-- twin singular factor: product over odd primes p dividing d of (p-1)/(p-2) -/
noncomputable def S2 (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- the major arc model kernel -/
noncomputable def Kf (x : ℕ) (β : ℝ) : ℂ := ∑ k ∈ Icc 1 x, eF ((k : ℝ) * β)

/-- major arc parameter, matching arcsPoly 22 of VinogradovPolylogMinorSaving (A = 3) -/
def Qp (x : ℕ) : ℕ := (Nat.log 2 (x + 2)) ^ 22

/-- major arc coefficient of the centred weight: zero when q divides V -/
noncomputable def mcoef (V q : ℕ) : ℂ :=
  if q ∣ V then 0 else ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)

-- @@ interval

lemma interval_lmono (lo : ℝ) (lc : Bool) (a b : ℕ) (hab : a ≤ b)
    (h : if lc = true then lo ≤ (a : ℝ) else lo < (a : ℝ)) :
    (if lc = true then lo ≤ (b : ℝ) else lo < (b : ℝ)) := by
  have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  cases lc <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith

lemma interval_rmono (hi : ℝ) (rc : Bool) (a b : ℕ) (hab : a ≤ b)
    (h : if rc = true then (b : ℝ) ≤ hi else (b : ℝ) < hi) :
    (if rc = true then (a : ℝ) ≤ hi else (a : ℝ) < hi) := by
  have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  cases rc <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith

lemma interval_Ioc (H : ℕ) (lo hi : ℝ) (lc rc : Bool) (hlo : 0 ≤ lo) :
    ∃ x1 x2 : ℕ, x1 ≤ x2 ∧ x2 ≤ H ∧ ∀ t : ℕ,
      ((t ∈ Icc 1 H ∧ ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
          (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))) ↔ (x1 < t ∧ t ≤ x2)) := by
  classical
  set S := (Icc 1 H).filter (fun t : ℕ => (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
          (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) with hS
  have hmem : ∀ t, t ∈ S ↔ (t ∈ Icc 1 H ∧ ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
          (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))) := by
    intro t; simp only [hS, Finset.mem_filter]
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, 0, le_refl _, Nat.zero_le _, fun t => ?_⟩
    rw [← hmem, hE]
    simp only [Finset.notMem_empty, false_iff, not_and, not_le]
    omega
  · have hu := S.min'_mem hne
    have hv := S.max'_mem hne
    have huv : S.min' hne ≤ S.max' hne := S.min'_le _ hv
    have hu' := (hmem _).1 hu
    have hv' := (hmem _).1 hv
    have hu1 := (Finset.mem_Icc.1 hu'.1)
    have hv1 := (Finset.mem_Icc.1 hv'.1)
    refine ⟨S.min' hne - 1, S.max' hne, by omega, hv1.2, fun t => ?_⟩
    rw [← hmem]
    constructor
    · intro ht
      have a1 := S.min'_le t ht
      have a2 := S.le_max' t ht
      omega
    · rintro ⟨h1, h2⟩
      have a1 : S.min' hne ≤ t := by omega
      rw [hmem]
      refine ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
      · exact interval_lmono lo lc _ _ a1 hu'.2.1
      · exact interval_rmono hi rc _ _ h2 hv'.2.2

lemma bracket_eq (H V x1 x2 : ℕ) (hx : x1 ≤ x2) (hx2 : x2 ≤ H) (TS TS' : Finset ℕ)
    (hTS : ∀ t, t ∈ TS ↔ (x1 < t ∧ t ≤ x2))
    (hTS' : ∀ t, t ∈ TS' ↔ ((x1 < t ∧ t ≤ x2) ∧ Nat.Coprime t V)) (f : ℕ → ℝ) :
    (∑ t ∈ TS, w t * f t) - kap V * (∑ t ∈ TS', f t) =
      ∑ t ∈ range (H + 1), (A V x2 t - A V x1 t) * f t := by
  classical
  have hpt : ∀ t, (A V x2 t - A V x1 t) * f t =
      if (x1 < t ∧ t ≤ x2) then (w t * f t - (if Nat.Coprime t V then kap V * f t else 0)) else 0 := by
    intro t
    unfold A
    split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl (fun t _ => hpt t), ← Finset.sum_filter]
  have hfil : (range (H + 1)).filter (fun t => x1 < t ∧ t ≤ x2) = TS := by
    ext t
    rw [Finset.mem_filter, Finset.mem_range, hTS]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  have hfil' : TS.filter (fun t => Nat.Coprime t V) = TS' := by
    ext t
    rw [Finset.mem_filter, hTS, hTS']
  rw [hfil, Finset.sum_sub_distrib, ← Finset.sum_filter, hfil', Finset.mul_sum]

-- @@ quad

lemma quad_expand (R T : Finset ℕ) (a : ℕ → ℝ) (b : ℕ → ℕ → ℝ) :
    ∑ n ∈ R, (∑ t ∈ T, a t * b n t) ^ 2 =
      ∑ t ∈ T, ∑ t' ∈ T, a t * a t' * ∑ n ∈ R, b n t * b n t' := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

lemma quad_upper_inner (H : ℕ) (a g : ℕ → ℝ) (ha : ∀ t, H < t → a t = 0) (t : ℕ) (ht : t ≤ H) :
    ∑ t' ∈ range (H + 1), (if t < t' then a t' * g (t' - t) else 0) =
      ∑ d ∈ Icc 1 H, a (t + d) * g d := by
  rw [← Finset.sum_filter]
  have h1 : (range (H + 1)).filter (fun t' => t < t') = Ico (t + 1) (H + 1) := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  have h2 : Icc 1 H = Ico 1 (H + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [h1, h2, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  have h3 : H + 1 - 1 = H := by omega
  rw [h3]
  have hsub : range (H + 1 - (t + 1)) ⊆ range H := by
    intro x; simp; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have : t + 1 + k - t = 1 + k := by omega
    rw [this, add_assoc]
  · intro k _ hk
    simp at hk
    rw [ha (t + (1 + k)) (by omega), zero_mul]

lemma quad_toeplitz (H : ℕ) (a g : ℕ → ℝ) (ha : ∀ t, H < t → a t = 0) :
    ∑ t ∈ range (H + 1), ∑ t' ∈ range (H + 1),
        a t * a t' * (if t' ≤ t then g (t - t') else g (t' - t)) =
      corr H a 0 * g 0 + 2 * ∑ d ∈ Icc 1 H, corr H a d * g d := by
  have hpt : ∀ t t' : ℕ, a t * a t' * (if t' ≤ t then g (t - t') else g (t' - t)) =
      (if t = t' then a t * a t * g 0 else 0) + (if t < t' then a t * (a t' * g (t' - t)) else 0) +
        (if t' < t then a t' * (a t * g (t - t')) else 0) := by
    intro t t'
    rcases lt_trichotomy t t' with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega)]; ring
    · subst h; simp
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos h]; ring
  simp_rw [hpt, Finset.sum_add_distrib]
  have hP : ∀ t ∈ range (H + 1), ∑ t' ∈ range (H + 1), (if t < t' then a t * (a t' * g (t' - t)) else 0)
      = a t * ∑ d ∈ Icc 1 H, a (t + d) * g d := by
    intro t ht
    rw [← quad_upper_inner H a g ha t (by simp at ht; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    split_ifs <;> simp
  have hQ : ∑ t ∈ range (H + 1), ∑ t' ∈ range (H + 1), (if t' < t then a t' * (a t * g (t - t')) else 0)
      = ∑ t ∈ range (H + 1), ∑ t' ∈ range (H + 1), (if t < t' then a t * (a t' * g (t' - t)) else 0) := by
    rw [Finset.sum_comm]
  rw [hQ, Finset.sum_congr rfl hP]
  have hD : ∑ t ∈ range (H + 1), ∑ t' ∈ range (H + 1), (if t = t' then a t * a t * g 0 else 0)
      = corr H a 0 * g 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_range, corr, Finset.sum_mul, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [if_pos (Finset.mem_range.mp ht)]
  rw [hD]
  have hU : ∑ t ∈ range (H + 1), a t * ∑ d ∈ Icc 1 H, a (t + d) * g d =
      ∑ d ∈ Icc 1 H, corr H a d * g d := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [corr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hU]; ring

lemma quad_G_minus (H M : ℕ) (L : ℕ → ℝ) (hL0 : L 0 = 0) (hLM : ∀ m, M < m → L m = 0)
    (t t' : ℕ) (ht : t ≤ H) (h : t' ≤ t) :
    ∑ n ∈ range (M + H + 1), L (n - t) * L (n - t') = corr M L (t - t') := by
  have e : M + H + 1 = t + (M + H + 1 - t) := by omega
  rw [e, Finset.sum_range_add]
  have z : ∑ n ∈ range t, L (n - t) * L (n - t') = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    simp only [Finset.mem_range] at hn
    rw [Nat.sub_eq_zero_of_le hn.le, hL0, zero_mul]
  rw [z, zero_add, corr]
  have hsub : range (M + 1) ⊆ range (t + (M + H + 1 - t) - t) := by
    intro x; simp only [Finset.mem_range]; omega
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr (by congr 1; omega) fun k _ => ?_
    have e1 : t + k - t = k := by omega
    have e2 : t + k - t' = k + (t - t') := by omega
    rw [e1, e2]
  · intro k _ hk
    simp only [Finset.mem_range] at hk
    rw [hLM k (by omega), zero_mul]

lemma quad_G_plus (H M : ℕ) (L : ℕ → ℝ) (hLlow : ∀ m, m ≤ H → L m = 0)
    (hLM : ∀ m, M < m → L m = 0)
    (t t' : ℕ) (ht' : t' ≤ H) (h : t' ≤ t) :
    ∑ n ∈ range (M + 1), L (n + t) * L (n + t') = corr M L (t - t') := by
  rw [corr]
  have hsub : range (M + 1) ⊆ range (t' + (M + 1)) := by
    intro x; simp only [Finset.mem_range]; omega
  have hext : ∑ m ∈ range (M + 1), L m * L (m + (t - t')) =
      ∑ m ∈ range (t' + (M + 1)), L m * L (m + (t - t')) := by
    refine Finset.sum_subset hsub fun k _ hk => ?_
    simp only [Finset.mem_range] at hk
    rw [hLM k (by omega), zero_mul]
  have z : ∑ m ∈ range t', L m * L (m + (t - t')) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [hLlow m (by omega), zero_mul]
  rw [hext, Finset.sum_range_add (fun m => L m * L (m + (t - t'))) t' (M + 1), z, zero_add]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e1 : t' + n + (t - t') = n + t := by omega
  rw [e1, add_comm t' n, mul_comm]

lemma quad_abs_bound (H : ℕ) (c g : ℕ → ℝ) :
    c 0 * g 0 + 2 * ∑ d ∈ Icc 1 H, c d * g d ≤
      c 0 * g 0 + 2 * ∑ d ∈ Icc 1 H, |c d| * |g d| := by
  have : ∑ d ∈ Icc 1 H, c d * g d ≤ ∑ d ∈ Icc 1 H, |c d| * |g d| :=
    Finset.sum_le_sum fun d _ => by rw [← abs_mul]; exact le_abs_self _
  linarith

lemma quad_le_minus (H M : ℕ) (a L : ℕ → ℝ) (S : Finset ℕ)
    (ha : ∀ t, H < t → a t = 0) (hL0 : L 0 = 0) (hLM : ∀ m, M < m → L m = 0)
    (hS : ∀ n ∈ S, n ≤ M + H) :
    ∑ n ∈ S, (∑ t ∈ range (H + 1), a t * L (n - t)) ^ 2 ≤
      corr H a 0 * corr M L 0 + 2 * ∑ d ∈ Icc 1 H, |corr H a d| * |corr M L d| := by
  have hsub : S ⊆ range (M + H + 1) := by
    intro n hn; have := hS n hn; simp only [Finset.mem_range]; omega
  calc ∑ n ∈ S, (∑ t ∈ range (H + 1), a t * L (n - t)) ^ 2
      ≤ ∑ n ∈ range (M + H + 1), (∑ t ∈ range (H + 1), a t * L (n - t)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ∑ t ∈ range (H + 1), ∑ t' ∈ range (H + 1), a t * a t' *
          (if t' ≤ t then corr M L (t - t') else corr M L (t' - t)) := by
        rw [quad_expand]
        refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun t' ht' => ?_
        simp only [Finset.mem_range] at ht ht'
        congr 1
        split_ifs with h
        · exact quad_G_minus H M L hL0 hLM t t' (by omega) h
        · rw [← quad_G_minus H M L hL0 hLM t' t (by omega) (by omega)]
          exact Finset.sum_congr rfl fun n _ => mul_comm _ _
    _ = corr H a 0 * corr M L 0 + 2 * ∑ d ∈ Icc 1 H, corr H a d * corr M L d :=
        quad_toeplitz H a (corr M L) ha
    _ ≤ _ := quad_abs_bound H (corr H a) (corr M L)

lemma quad_le_plus (H M : ℕ) (a L : ℕ → ℝ) (S : Finset ℕ)
    (ha : ∀ t, H < t → a t = 0) (hLlow : ∀ m, m ≤ H → L m = 0) (hLM : ∀ m, M < m → L m = 0)
    (hS : ∀ n ∈ S, n ≤ M) :
    ∑ n ∈ S, (∑ t ∈ range (H + 1), a t * L (n + t)) ^ 2 ≤
      corr H a 0 * corr M L 0 + 2 * ∑ d ∈ Icc 1 H, |corr H a d| * |corr M L d| := by
  have hsub : S ⊆ range (M + 1) := by
    intro n hn; have := hS n hn; simp only [Finset.mem_range]; omega
  calc ∑ n ∈ S, (∑ t ∈ range (H + 1), a t * L (n + t)) ^ 2
      ≤ ∑ n ∈ range (M + 1), (∑ t ∈ range (H + 1), a t * L (n + t)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ∑ t ∈ range (H + 1), ∑ t' ∈ range (H + 1), a t * a t' *
          (if t' ≤ t then corr M L (t - t') else corr M L (t' - t)) := by
        rw [quad_expand]
        refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun t' ht' => ?_
        simp only [Finset.mem_range] at ht ht'
        congr 1
        split_ifs with h
        · exact quad_G_plus H M L hLlow hLM t t' (by omega) h
        · rw [← quad_G_plus H M L hLlow hLM t' t (by omega) (by omega)]
          exact Finset.sum_congr rfl fun n _ => mul_comm _ _
    _ = corr H a 0 * corr M L 0 + 2 * ∑ d ∈ Icc 1 H, corr H a d * corr M L d :=
        quad_toeplitz H a (corr M L) ha
    _ ≤ _ := quad_abs_bound H (corr H a) (corr M L)

-- @@ diag

lemma diag_w_nonneg (m : ℕ) : 0 ≤ w m := by
  unfold w
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_refl _

lemma diag_w_le (m X : ℕ) (hm : m ≤ X) : w m ≤ Real.log (X : ℝ) := by
  unfold w
  split_ifs with h
  · exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hm)
  · exact Real.log_natCast_nonneg X

lemma diag_theta (X : ℕ) : ∑ m ∈ Icc 1 X, w m ≤ (X : ℝ) * Real.log 4 := by
  have h1 : ∑ m ∈ Icc 1 X, w m = ∑ p ∈ filter Nat.Prime (range (X + 1)), Real.log (p : ℝ) := by
    have : ∑ m ∈ Icc 1 X, w m = ∑ m ∈ range (X + 1), w m := by
      rw [Finset.range_eq_Ico]
      have hs : Finset.Ico 0 (X + 1) = insert 0 (Icc 1 X) := by
        ext t; simp; omega
      rw [hs, Finset.sum_insert (by simp)]
      simp [w, Nat.not_prime_zero]
    rw [this, Finset.sum_filter]
    rfl
  have h2 : ∑ p ∈ filter Nat.Prime (range (X + 1)), Real.log (p : ℝ) =
      Real.log ((primorial X : ℕ) : ℝ) := by
    show _ = Real.log (((∏ p ∈ filter Nat.Prime (range (X + 1)), p : ℕ)) : ℝ)
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact_mod_cast hp.2.ne_zero
  rw [h1, h2]
  have h3 : ((primorial X : ℕ) : ℝ) ≤ (4 : ℝ) ^ X := by
    exact_mod_cast primorial_le_four_pow X
  have h4 : (0 : ℝ) < ((primorial X : ℕ) : ℝ) := by exact_mod_cast primorial_pos X
  calc Real.log ((primorial X : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ X) := Real.log_le_log h4 h3
    _ = (X : ℝ) * Real.log 4 := by rw [Real.log_pow]

lemma diag_count (H V : ℕ) (hV : 1 ≤ V) :
    (((Icc 1 H).filter (fun t => Nat.Coprime t V)).card : ℝ) ≤
      (H : ℝ) * (Nat.totient V : ℝ) / V + Nat.totient V := by
  have hper : Function.Periodic (fun t => Nat.Coprime t V) V := by
    intro x
    exact propext Nat.coprime_add_self_left
  have h := Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.periodic_Ico_count_discrepancy
    (p := fun t => Nat.Coprime t V) (by omega) hper 1 H
  have hc : Nat.count (fun t => Nat.Coprime t V) V = Nat.totient V := by
    rw [Nat.count_eq_card_filter_range, Nat.totient_eq_card_coprime]
    congr 1
    ext t
    simp [Nat.coprime_comm]
  have hI : Finset.Ico 1 (1 + H) = Icc 1 H := by
    ext t; simp; omega
  rw [hc, hI] at h
  have := (abs_le.mp h).2
  linarith

lemma diag_A : ∃ C : ℝ, 0 < C ∧ ∀ H V : ℕ, 2 ≤ H → 1 ≤ V → (V : ℝ) ≤ 2 * Real.log (H : ℝ) →
    ∑ t ∈ range (H + 1), (A V H t) ^ 2 ≤ C * (H : ℝ) * Real.log (H : ℝ) := by
  refine ⟨2 * Real.log 4 + 12, by have := Real.log_pos (show (1 : ℝ) < 4 by norm_num); linarith,
    fun H V hH hV hVl => ?_⟩
  set I := Icc 1 H with hIdef
  set J := I.filter (fun t => Nat.Coprime t V) with hJdef
  have hsub : I ⊆ range (H + 1) := by
    intro t ht; simp [hIdef] at ht; simp; omega
  have hJsub : J ⊆ range (H + 1) := fun t ht => hsub (Finset.mem_filter.mp ht).1
  have hpt : ∀ t ∈ range (H + 1), (A V H t) ^ 2 ≤
      2 * (if t ∈ I then (w t) ^ 2 else 0) + 2 * (if t ∈ J then (kap V) ^ 2 else 0) := by
    intro t _
    have hk2 := sq_nonneg (kap V)
    have hw2 := sq_nonneg (w t)
    unfold A
    by_cases h1 : 1 ≤ t ∧ t ≤ H
    · have hI : t ∈ I := by simp [hIdef]; omega
      by_cases h2 : Nat.Coprime t V
      · have hJ : t ∈ J := Finset.mem_filter.mpr ⟨hI, h2⟩
        rw [if_pos h1, if_pos h2, if_pos hI, if_pos hJ]
        nlinarith [sq_nonneg (w t + kap V)]
      · have hJ : t ∉ J := fun h => h2 (Finset.mem_filter.mp h).2
        rw [if_pos h1, if_neg h2, if_pos hI, if_neg hJ]
        nlinarith
    · have hI : t ∉ I := by simp [hIdef]; omega
      have hJ : t ∉ J := fun h => hI (Finset.mem_filter.mp h).1
      rw [if_neg h1, if_neg hI, if_neg hJ]
      norm_num
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.inter_eq_right.mpr hJsub,
    Finset.sum_const, nsmul_eq_mul] at hsum
  obtain ⟨C1, hC1, hw⟩ : ∃ C1 : ℝ, C1 = Real.log 4 ∧
      ∑ m ∈ I, (w m) ^ 2 ≤ C1 * (H : ℝ) * Real.log (H : ℝ) := by
    refine ⟨Real.log 4, rfl, ?_⟩
    have h1 : ∑ m ∈ I, (w m) ^ 2 ≤ ∑ m ∈ I, Real.log (H : ℝ) * w m := by
      apply Finset.sum_le_sum
      intro m hm
      have hmX : m ≤ H := (Finset.mem_Icc.mp hm).2
      have := diag_w_le m H hmX
      have := diag_w_nonneg m
      nlinarith
    rw [← Finset.mul_sum] at h1
    have h2 := diag_theta H
    have h3 := Real.log_natCast_nonneg H
    nlinarith
  have hcnt := diag_count H V hV
  rw [← hJdef] at hcnt
  have hphi : (0 : ℝ) < (Nat.totient V : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphiV : (Nat.totient V : ℝ) ≤ V := by exact_mod_cast Nat.totient_le V
  have hVpos : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have hkap : kap V = (V : ℝ) / (Nat.totient V : ℝ) := rfl
  have hkapnn : 0 ≤ kap V := by rw [hkap]; positivity
  have hkapV : kap V ≤ V := by
    rw [hkap, div_le_iff₀ hphi]
    have : (1 : ℝ) ≤ (Nat.totient V : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    nlinarith
  have hkey : (kap V) ^ 2 * ((H : ℝ) * (Nat.totient V : ℝ) / V + Nat.totient V) =
      kap V * H + kap V * V := by
    rw [hkap]; field_simp
  have hJb : (kap V) ^ 2 * (J.card : ℝ) ≤ kap V * H + kap V * V := by
    rw [← hkey]
    exact mul_le_mul_of_nonneg_left hcnt (sq_nonneg _)
  have hHpos : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hlogle : Real.log (H : ℝ) ≤ H := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H by linarith); linarith
  have hHlog : 0 ≤ (H : ℝ) * Real.log (H : ℝ) := by positivity
  have e1 : kap V * H ≤ 2 * (H * Real.log H) := by nlinarith
  have e2 : kap V * V ≤ 4 * (H * Real.log H) := by
    have : kap V * V ≤ (V : ℝ) * V := by nlinarith
    nlinarith
  rw [hC1] at hw
  nlinarith

lemma sq_w_sum : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    ∑ m ∈ Icc 1 X, (w m) ^ 2 ≤ C * (X : ℝ) * Real.log (X : ℝ) := by
  refine ⟨Real.log 4, Real.log_pos (by norm_num), fun X _ => ?_⟩
  have h1 : ∑ m ∈ Icc 1 X, (w m) ^ 2 ≤ ∑ m ∈ Icc 1 X, Real.log (X : ℝ) * w m := by
    apply Finset.sum_le_sum
    intro m hm
    have hmX : m ≤ X := (Finset.mem_Icc.mp hm).2
    have := diag_w_le m X hmX
    have := diag_w_nonneg m
    nlinarith
  rw [← Finset.mul_sum] at h1
  have h2 := diag_theta X
  have h3 := Real.log_natCast_nonneg X
  nlinarith

-- @@ sieve

noncomputable def sieve_g (p : ℕ) : ℝ := (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 - 1

lemma sieve_g_nonneg (p : ℕ) (hp : 2 < p) : 0 ≤ sieve_g p := by
  unfold sieve_g
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  have h1 : 1 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith

lemma sieve_g_le (p : ℕ) (hp : 2 < p) : sieve_g p ≤ 9 / (p : ℝ) := by
  unfold sieve_g
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  rw [div_pow, show (((p : ℝ) - 1) ^ 2 / ((p : ℝ) - 2) ^ 2 - 1) =
    (2 * (p : ℝ) - 3) / ((p : ℝ) - 2) ^ 2 by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

lemma sieve_S2_sq (d : ℕ) : S2 d ^ 2 =
    ∑ s ∈ (d.primeFactors.filter (fun p => 2 < p)).powerset, ∏ p ∈ s, sieve_g p := by
  rw [← Finset.prod_one_add, S2, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  unfold sieve_g; ring

lemma sieve_count (H : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    ((#{d ∈ Icc 1 H | s ⊆ d.primeFactors.filter (fun p => 2 < p)} : ℕ) : ℝ) ≤
      (H : ℝ) / ∏ p ∈ s, (p : ℝ) := by
  have hq : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => hs p hp)
  have hsub : {d ∈ Icc 1 H | s ⊆ d.primeFactors.filter (fun p => 2 < p)} ⊆
      {x ∈ Ioc 0 H | (∏ p ∈ s, p) ∣ x} := by
    intro d hd
    rw [mem_filter] at hd ⊢
    obtain ⟨hd1, hd2⟩ := hd
    rw [mem_Icc] at hd1
    refine ⟨mem_Ioc.mpr ⟨by omega, hd1.2⟩, ?_⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p)
      (hd2.trans (filter_subset _ _))).trans (Nat.prod_primeFactors_dvd d)
  have hc := (card_le_card hsub).trans (Nat.Ioc_filter_dvd_card_eq_div H _).le
  have : ((#{d ∈ Icc 1 H | s ⊆ d.primeFactors.filter (fun p => 2 < p)} : ℕ) : ℝ) ≤
      ((H / ∏ p ∈ s, p : ℕ) : ℝ) := by exact_mod_cast hc
  refine this.trans ?_
  rw [← Nat.cast_prod]
  exact Nat.cast_div_le

lemma sieve_w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w; split
  · exact Real.log_natCast_nonneg n
  · rfl

lemma sieve_w_le_log (n : ℕ) : w n ≤ Real.log (n : ℝ) := by
  unfold w; split
  · rfl
  · exact Real.log_natCast_nonneg n

lemma sieve_w_le_self (n : ℕ) : w n ≤ (n : ℝ) := by
  refine (sieve_w_le_log n).trans ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast h); linarith

lemma sieve_S2_one_le (d : ℕ) : 1 ≤ S2 d := by
  apply Finset.one_le_prod₀
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith)]; linarith

lemma sieve_odd (X d : ℕ) (hX : 2 ≤ X) (hd : 1 ≤ d) (hdX : d ≤ X) (hodd : d % 2 = 1) :
    ∑ m ∈ Icc 1 X, w m * w (m + d) ≤ 2 * (X : ℝ) := by
  rw [Finset.sum_eq_single 2]
  · have h1 : w 2 ≤ 1 := by
      have := sieve_w_le_log 2
      have := Real.log_two_lt_d9
      push_cast at *; linarith
    have h2 : w (2 + d) ≤ (X : ℝ) + 1 := by
      have := sieve_w_le_log (2 + d)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((2 + d : ℕ) : ℝ) by positivity)
      have : ((2 + d : ℕ) : ℝ) ≤ (X : ℝ) + 2 := by push_cast; exact_mod_cast (show 2 + d ≤ X + 2 by omega)
      linarith
    have h0 := sieve_w_nonneg 2
    have h0' := sieve_w_nonneg (2 + d)
    have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  · intro b _ hb2
    unfold w
    by_cases hb : b.Prime
    · by_cases hbd : (b + d).Prime
      · exfalso
        have h1 := hb.eq_two_or_odd
        have h2 := hbd.eq_two_or_odd
        have h3 := hb.two_le
        omega
      · simp [hbd]
    · simp [hb]
  · intro h; exfalso; exact h (mem_Icc.mpr ⟨by norm_num, hX⟩)

lemma sieve_trivial (X d : ℕ) (hd : d ≤ X) :
    ∑ m ∈ Icc 1 X, w m * w (m + d) ≤ 2 * (X : ℝ) ^ 3 := by
  have hb : ∀ m ∈ Icc 1 X, w m * w (m + d) ≤ (X : ℝ) * (2 * X) := by
    intro m hm
    have hm' := (mem_Icc.mp hm).2
    have a1 := sieve_w_le_self m
    have a2 := sieve_w_le_self (m + d)
    have a3 : (m : ℝ) ≤ X := by exact_mod_cast hm'
    have a4 : ((m + d : ℕ) : ℝ) ≤ 2 * X := by push_cast; exact_mod_cast (show m + d ≤ 2 * X by omega)
    exact mul_le_mul (a1.trans a3) (a2.trans a4) (sieve_w_nonneg _) (by positivity)
  refine (sum_le_sum hb).trans ?_
  rw [sum_const]; simp; nlinarith [sq_nonneg (X : ℝ)]

open Conjectures.Goldbach.ShiftPairSieve Conjectures.Goldbach.ShiftPairSieve.Foundation
  OAI.Problem337 CentralSelberg in
lemma sieve_paircount (X d y : ℕ) (hd : 1 ≤ d) :
    (((Icc 1 X).filter (fun m => m.Prime ∧ (m + d).Prime)).card : ℝ) ≤
    (((Ico d (d + (X + 1))).filter
      (fun t => (primorial y).Coprime (t * (t - d)))).card : ℝ) + y := by
  classical
  let A := (Icc 1 X).filter (fun m => m.Prime ∧ (m + d).Prime)
  let F := (Ico d (d + (X + 1))).filter (fun t => (primorial y).Coprime (t * (t - d)))
  have hsmall : (A.filter (fun m => m ≤ y)).card ≤ y := by
    apply le_trans (Finset.card_le_card_of_injOn (s := A.filter (fun m => m ≤ y))
      (t := Icc 1 y) (fun m => m) ?_ ?_) (by simp)
    · intro m hm
      obtain ⟨hmA, hmy⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hmA).1).1, hmy⟩
    · intro n _ m _ h; exact h
  have hlarge : (A.filter (fun m => ¬ m ≤ y)).card ≤ F.card := by
    apply Finset.card_le_card_of_injOn (fun m => m + d)
    · intro m hm
      obtain ⟨hmA, hmy⟩ := mem_filter.mp hm
      obtain ⟨hI, h1, h2⟩ := mem_filter.mp hmA
      obtain ⟨_, hmax⟩ := mem_Icc.mp hI
      change m + d ∈ (Ico d (d + (X + 1))).filter _
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show m + d - d = m by omega]
      exact (h2.coprime_iff_not_dvd.mpr (fun hd' => by have := h2.dvd_primorial_iff.mp hd'; omega)).symm.mul_right
        (h1.coprime_iff_not_dvd.mpr (fun hd' => hmy (h1.dvd_primorial_iff.mp hd'))).symm
    · intro n _ m _ h
      change n + d = m + d at h
      omega
  have hsplit := Finset.card_filter_add_card_filter_not (fun m : ℕ => m ≤ y) (s := A)
  change (A.card : ℝ) ≤ F.card + y
  exact_mod_cast (show A.card ≤ F.card + y by omega)

open Filter Conjectures.Goldbach.ShiftPairSieve Conjectures.Goldbach.ShiftPairSieve.Foundation
  OAI.Problem337 CentralSelberg in
lemma sieve_even_large : ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ X d : ℕ, X0 ≤ X → 1 ≤ d → d ≤ X → 2 ∣ d →
    ∑ m ∈ Icc 1 X, w m * w (m + d) ≤ 16420 * (X : ℝ) * S2 d := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp CentralSelberg.scales
  refine ⟨max N 16, le_max_right _ _, ?_⟩
  intro X d hX hd1 hdX he
  have h16 : 16 ≤ X := (le_max_right ..).trans hX
  have hd : 0 < d := hd1
  obtain ⟨y, hy, hlog, herr⟩ := hN X ((le_max_left ..).trans hX)
  let D := GoldbachSelberg.denominator d (primorial y) (y ^ 8)
  have hz : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hD : 0 < D := GoldbachSelberg.denominator_pos d _ he (squarefree_primorial _) hz
  have hsing := singular_one_le d
  have hS : singular d = S2 d := by
    apply prod_congr rfl
    intro l hl
    have hl2 : (2 : ℝ) < l := by exact_mod_cast (mem_filter.mp hl).2
    field_simp
    ring
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hDen : (Real.log X) ^ 2 ≤ 4096 * singular d * D := by
    have hsq := pow_le_pow_left₀ hL.le hlog 2
    have hEu := euler_mass d y he hd
    have hcut := retained d y he hy
    change _ ≤ 2 * singular d * mass d y at hEu
    change mass d y ≤ 2 * D at hcut
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := singular d) (by linarith)]
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hmain : (((X + 1 : ℕ) : ℝ) / D) * (Real.log X) ^ 2 ≤ 8192 * (X : ℝ) * singular d := by
    calc
      _ ≤ (((X + 1 : ℕ) : ℝ) / D) * (4096 * singular d * D) :=
          mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = 4096 * ((X : ℝ) + 1) * singular d := by push_cast; field_simp
      _ ≤ _ := by nlinarith
  have hcount := sieve_paircount X d y hd1
  have hs := sifted_bound d (X + 1) (primorial y) (y ^ 8) he (squarefree_primorial _) hz
  let A := (Icc 1 X).filter (fun m => m.Prime ∧ (m + d).Prime)
  have hK : (A.card : ℝ) ≤ ((X + 1 : ℕ) : ℝ) / D + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log (y ^ 8 : ℕ)) ^ 4 + y := by
    have := hcount
    linarith
  have hcardlog : (A.card : ℝ) * (Real.log X) ^ 2 ≤ 8210 * (X : ℝ) * singular d := by
    have hK' := mul_le_mul_of_nonneg_right hK (sq_nonneg (Real.log X))
    have hXsing := mul_le_mul_of_nonneg_left hsing (Nat.cast_nonneg (α := ℝ) X)
    nlinarith only [hmain, hK', herr, hXsing, mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (sq_nonneg (Real.log X))]
  have hsumA : ∑ m ∈ Icc 1 X, w m * w (m + d) = ∑ m ∈ A, w m * w (m + d) := by
    symm
    apply Finset.sum_filter_of_ne
    intro m _ hne
    unfold w at hne
    constructor
    · by_contra h; simp [h] at hne
    · by_contra h; simp [h] at hne
  have hterm : ∀ m ∈ A, w m * w (m + d) ≤ 2 * (Real.log X) ^ 2 := by
    intro m hm
    have hmX := (mem_Icc.mp (mem_filter.mp hm).1)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmX.1
    have a1 : w m ≤ Real.log X :=
      (sieve_w_le_log m).trans (Real.log_le_log (by linarith) (by exact_mod_cast hmX.2))
    have a2 : w (m + d) ≤ Real.log 2 + Real.log X := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      refine (sieve_w_le_log _).trans (Real.log_le_log (by push_cast; linarith) ?_)
      push_cast
      have : (m : ℝ) + d ≤ 2 * X := by exact_mod_cast (show m + d ≤ 2 * X by omega)
      linarith
    have a3 : Real.log 2 ≤ Real.log X :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
    have b1 := sieve_w_nonneg m
    have b2 := sieve_w_nonneg (m + d)
    nlinarith
  rw [hsumA]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, ← hS]
  nlinarith


lemma pair_sieve : ∃ C : ℝ, 0 < C ∧ ∀ X d : ℕ, 2 ≤ X → 1 ≤ d → d ≤ X →
    ∑ m ∈ Icc 1 X, w m * w (m + d) ≤ C * (X : ℝ) * S2 d := by
  obtain ⟨X0, hX0, hbig⟩ := sieve_even_large
  refine ⟨16420 + 2 * (X0 : ℝ) ^ 2, by positivity, ?_⟩
  intro X d hX hd1 hdX
  have hS := sieve_S2_one_le d
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hXS : (X : ℝ) ≤ X * S2 d := by nlinarith
  have hC : (16420 + 2 * (X0 : ℝ) ^ 2) * (X : ℝ) * S2 d =
      (16420 + 2 * (X0 : ℝ) ^ 2) * ((X : ℝ) * S2 d) := by ring
  rw [hC]
  rcases Nat.even_or_odd d with he | ho
  · have he2 : 2 ∣ d := even_iff_two_dvd.mp he
    by_cases hlarge : X0 ≤ X
    · have := hbig X d hlarge hd1 hdX he2
      have hXS0 : 0 ≤ (X : ℝ) * S2 d := by positivity
      nlinarith
    · have ht := sieve_trivial X d hdX
      have hlt : (X : ℝ) ≤ X0 := by exact_mod_cast (show X ≤ X0 by omega)
      have : 2 * (X : ℝ) ^ 3 ≤ 2 * (X0 : ℝ) ^ 2 * X := by
        have : (X : ℝ) ^ 2 ≤ (X0 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hlt 2
        nlinarith
      nlinarith
  · have ho2 : d % 2 = 1 := Nat.odd_iff.mp ho
    have := sieve_odd X d hX hd1 hdX ho2
    nlinarith

lemma S2_sq_sum : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, ∑ d ∈ Icc 1 H, (S2 d) ^ 2 ≤ C * (H : ℝ) := by
  refine ⟨Real.exp 18, Real.exp_pos _, ?_⟩
  intro H
  classical
  let Pr := (Icc 1 H).filter (fun p => 2 < p)
  let P := fun d : ℕ => d.primeFactors.filter (fun p => 2 < p)
  have hPsub : ∀ d ∈ Icc 1 H, P d ⊆ Pr := by
    intro d hd p hp
    rw [mem_Icc] at hd
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    have hpd := Nat.le_of_mem_primeFactors hp1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp2⟩
  have hGnn : ∀ s ∈ Pr.powerset, 0 ≤ ∏ p ∈ s, sieve_g p := by
    intro s hs
    apply prod_nonneg
    intro p hp
    exact sieve_g_nonneg p (mem_filter.mp (mem_powerset.mp hs hp)).2
  have step1 : ∀ d ∈ Icc 1 H, S2 d ^ 2 =
      ∑ s ∈ Pr.powerset, if s ⊆ P d then ∏ p ∈ s, sieve_g p else 0 := by
    intro d hd
    rw [sieve_S2_sq]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [mem_powerset, mem_filter, P]
    constructor
    · intro h; exact ⟨h.trans (hPsub d hd), h⟩
    · intro h; exact h.2
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step2 : ∀ s ∈ Pr.powerset,
      (∑ d ∈ Icc 1 H, if s ⊆ P d then ∏ p ∈ s, sieve_g p else 0) ≤
        (H : ℝ) * ∏ p ∈ s, (9 / ((p : ℝ) ^ 2)) := by
    intro s hs
    have hs' := mem_powerset.mp hs
    have hs1 : ∀ p ∈ s, 1 ≤ p := fun p hp => (mem_Icc.mp (mem_filter.mp (hs' hp)).1).1
    have hs2 : ∀ p ∈ s, 2 < p := fun p hp => (mem_filter.mp (hs' hp)).2
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have hc := sieve_count H s hs1
    have hprodpos : 0 < ∏ p ∈ s, (p : ℝ) :=
      prod_pos (fun p hp => by have := hs1 p hp; positivity)
    calc _ ≤ ((H : ℝ) / ∏ p ∈ s, (p : ℝ)) * ∏ p ∈ s, sieve_g p :=
          mul_le_mul_of_nonneg_right hc (hGnn s hs)
      _ = (H : ℝ) * ∏ p ∈ s, (sieve_g p / p) := by
          rw [prod_div_distrib]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply Finset.prod_le_prod₀
          · intro p hp
            have := sieve_g_nonneg p (hs2 p hp)
            positivity
          · intro p hp
            have hp3 : (0 : ℝ) < p := by have := hs1 p hp; positivity
            rw [div_le_div_iff₀ hp3 (by positivity)]
            have := sieve_g_le p (hs2 p hp)
            rw [le_div_iff₀ hp3] at this
            nlinarith
  refine (sum_le_sum step2).trans ?_
  rw [← mul_sum, ← Finset.prod_one_add, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  calc _ ≤ ∏ p ∈ Pr, Real.exp (9 / ((p : ℝ) ^ 2)) := by
        apply Finset.prod_le_prod₀
        · intro p _; positivity
        · intro p _; linarith [Real.add_one_le_exp (9 / ((p : ℝ) ^ 2))]
    _ = Real.exp (9 * ∑ p ∈ Pr, ((p : ℝ) ^ 2)⁻¹) := by
        rw [← Real.exp_sum, mul_sum]; simp only [div_eq_mul_inv]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hsub : Pr ⊆ Ioo 0 (H + 1) := by
          intro p hp
          have := mem_Icc.mp (mem_filter.mp hp).1
          exact mem_Ioo.mpr ⟨by omega, by omega⟩
        have h1 := sum_le_sum_of_subset_of_nonneg hsub
          (f := fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) (fun _ _ _ => by positivity)
        have h2 := sum_Ioo_inv_sq_le (α := ℝ) 0 (H + 1)
        norm_num at h2
        linarith

-- @@ fourier

lemma fourier_eF_add (x y : ℝ) : eF (x + y) = eF x * eF y := by
  unfold eF
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma fourier_norm_eF (x : ℝ) : ‖eF x‖ = 1 := by
  unfold eF
  exact Complex.norm_exp_ofReal_mul_I _

lemma fourier_conj_eF (x : ℝ) : (starRingEnd ℂ) (eF x) = eF (-x) := by
  unfold eF
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma fourier_expo_cont (H : ℕ) (a : ℕ → ℝ) : Continuous (expo H a) := by
  unfold expo eF
  fun_prop

lemma fourier_expo_poly (H : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    expo H a t = GoldbachFourthEnergy.poly H a (t : AddCircle (1:ℝ)) := by
  rw [GoldbachFourthEnergy.poly_coe]
  rfl

lemma fourier_norm_le (H : ℕ) (a : ℕ → ℝ) (α : ℝ) :
    ‖expo H a α‖ ≤ ∑ k ∈ range (H + 1), |a k| := by
  unfold expo
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro k _
  rw [norm_mul, fourier_norm_eF, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma fourier_expo_mul (H : ℕ) (a b : ℕ → ℝ) (α : ℝ) :
    expo H a α * expo H b α = expo (2 * H)
      (fun s => ∑ k ∈ (range (H + 1)).filter (fun k => k ≤ s ∧ s - k ≤ H), a k * b (s - k)) α := by
  unfold expo
  rw [Finset.sum_mul_sum, GoldbachFourthEnergy.convolution_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hks : k ≤ s := (Finset.mem_filter.mp hk).2.1
  have he : eF ((k : ℝ) * α) * eF (((s - k : ℕ) : ℝ) * α) = eF ((s : ℝ) * α) := by
    rw [← fourier_eF_add, Nat.cast_sub hks]
    congr 1
    ring
  push_cast
  rw [← he]
  ring

lemma fourier_expo_refl (H : ℕ) (a : ℕ → ℝ) (α : ℝ) :
    expo H (fun l => a (H - l)) α = eF ((H : ℝ) * α) * (starRingEnd ℂ) (expo H a α) := by
  unfold expo
  rw [map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ H := by rw [Finset.mem_range] at hk; omega
  have h1 : H + 1 - 1 - k = H - k := by omega
  have h2 : H - (H - k) = k := by omega
  dsimp only
  rw [h1, h2, map_mul, Complex.conj_ofReal, fourier_conj_eF, Nat.cast_sub hk']
  have : eF (((H : ℝ) - (k : ℝ)) * α) = eF ((H : ℝ) * α) * eF (-((k : ℝ) * α)) := by
    rw [← fourier_eF_add]
    congr 1
    ring
  rw [this]
  ring

lemma fourier_corr_short (H : ℕ) (a : ℕ → ℝ) (ha : ∀ t, H < t → a t = 0) (d : ℕ) (hd : d ≤ H) :
    corr H a d = ∑ t ∈ range (H + 1 - d), a t * a (t + d) := by
  unfold corr
  have hs : H + 1 = (H + 1 - d) + d := by omega
  rw [hs, Finset.sum_range_add]
  have hz : ∑ x ∈ range d, a (H + 1 - d + x) * a (H + 1 - d + x + d) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [ha (H + 1 - d + x + d) (by omega), mul_zero]
  rw [hz, add_zero]
  have : H + 1 - d + d - d = H + 1 - d := by omega
  rw [this]

lemma fourier_sum_split (H : ℕ) (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∑ d ∈ Icc 1 H, (f (H + d) + f (H - d)) ≤ ∑ s ∈ range (2 * H + 1), f s := by
  rw [Finset.sum_add_distrib]
  have hi1 : Set.InjOn (fun d => H + d) (Icc 1 H : Set ℕ) := by
    intro x _ y _ h
    simp only at h
    omega
  have hi2 : Set.InjOn (fun d => H - d) (Icc 1 H : Set ℕ) := by
    intro x hx y hy h
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
    simp only at h
    omega
  rw [← Finset.sum_image (f := f) (fun x hx y hy h => hi1 hx hy h),
    ← Finset.sum_image (f := f) (fun x hx y hy h => hi2 hx hy h)]
  have hdisj : Disjoint ((Icc 1 H).image (fun d => H + d)) ((Icc 1 H).image (fun d => H - d)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_image, Finset.mem_Icc] at hs1 hs2
    obtain ⟨x, hx, rfl⟩ := hs1
    obtain ⟨y, hy, hxy⟩ := hs2
    omega
  rw [← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    rcases hs with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> omega
  · intro s _ _
    exact hf s


lemma parseval (H : ℕ) (a : ℕ → ℝ) :
    ∫ α in (0 : ℝ)..1, ‖expo H a α‖ ^ 2 = ∑ k ∈ range (H + 1), (a k) ^ 2 := by
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1:ℝ))) =
      AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    norm_num
  calc ∫ α in (0:ℝ)..1, ‖expo H a α‖ ^ 2
      = ∫ α in (0:ℝ)..1, ‖GoldbachFourthEnergy.poly H a (α : AddCircle (1:ℝ))‖ ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [fourier_expo_poly]
    _ = ∫ x : AddCircle (1:ℝ), ‖GoldbachFourthEnergy.poly H a x‖ ^ 2 := by
        simpa using AddCircle.intervalIntegral_preimage (1:ℝ) 0
          (fun x => ‖GoldbachFourthEnergy.poly H a x‖ ^ 2)
    _ = _ := by
        rw [hvol]
        exact GoldbachFourthEnergy.poly_parseval H a

lemma energy_le_integral (H : ℕ) (a : ℕ → ℝ) (ha : ∀ t, H < t → a t = 0) :
    2 * ∑ d ∈ Icc 1 H, (corr H a d) ^ 2 ≤ ∫ α in (0 : ℝ)..1, ‖expo H a α‖ ^ 4 := by
  set cc : ℕ → ℝ := fun s => ∑ k ∈ (range (H + 1)).filter (fun k => k ≤ s ∧ s - k ≤ H),
      a k * a (H - (s - k)) with hcc
  have hpt : ∀ α, ‖expo H a α‖ ^ 4 = ‖expo (2 * H) cc α‖ ^ 2 := by
    intro α
    have key := fourier_expo_mul H a (fun l => a (H - l)) α
    beta_reduce at key
    rw [hcc, ← key, fourier_expo_refl, norm_mul, norm_mul, fourier_norm_eF,
      Complex.norm_conj]
    ring
  rw [intervalIntegral.integral_congr (fun α _ => hpt α), parseval]
  have hp : ∀ d ∈ Icc 1 H, cc (H + d) = corr H a d := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [fourier_corr_short H a ha d hd.2]
    have hset : (range (H + 1)).filter (fun k => k ≤ H + d ∧ H + d - k ≤ H) =
        (range (H + 1 - d)).image (fun t => t + d) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro h
        exact ⟨k - d, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩
        omega
    rw [hcc]
    simp only
    rw [hset, Finset.sum_image (fun x _ y _ h => by simpa using h)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have : H - (H + d - (t + d)) = t := by omega
    rw [this, mul_comm]
  have hm : ∀ d ∈ Icc 1 H, cc (H - d) = corr H a d := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [fourier_corr_short H a ha d hd.2]
    have hset : (range (H + 1)).filter (fun k => k ≤ H - d ∧ H - d - k ≤ H) =
        range (H + 1 - d) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hcc]
    simp only
    rw [hset]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have : H - (H - d - t) = t + d := by omega
    rw [this]
  calc 2 * ∑ d ∈ Icc 1 H, (corr H a d) ^ 2
      = ∑ d ∈ Icc 1 H, ((fun s => cc s ^ 2) (H + d) + (fun s => cc s ^ 2) (H - d)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        simp only
        rw [hp d hd, hm d hd]
        ring
    _ ≤ _ := fourier_sum_split H (fun s => cc s ^ 2) (fun s => sq_nonneg _)

lemma fourth_trivial (H : ℕ) (a : ℕ → ℝ) :
    ∫ α in (0 : ℝ)..1, ‖expo H a α‖ ^ 4 ≤
      (∑ k ∈ range (H + 1), |a k|) ^ 2 * ∑ k ∈ range (H + 1), (a k) ^ 2 := by
  have hpt : ∀ α ∈ Set.Icc (0:ℝ) 1, ‖expo H a α‖ ^ 4 ≤
      (∑ k ∈ range (H + 1), |a k|) ^ 2 * ‖expo H a α‖ ^ 2 := by
    intro α _
    have h1 := fourier_norm_le H a α
    have h0 := norm_nonneg (expo H a α)
    have h2 : ‖expo H a α‖ ^ 2 ≤ (∑ k ∈ range (H + 1), |a k|) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 : 0 ≤ ‖expo H a α‖ ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    calc ‖expo H a α‖ ^ 4 = ‖expo H a α‖ ^ 2 * ‖expo H a α‖ ^ 2 := by ring
      _ ≤ _ := h4
  have hc := fourier_expo_cont H a
  calc ∫ α in (0:ℝ)..1, ‖expo H a α‖ ^ 4
      ≤ ∫ α in (0:ℝ)..1, (∑ k ∈ range (H + 1), |a k|) ^ 2 * ‖expo H a α‖ ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hc.norm.pow 4).intervalIntegrable 0 1)
          ((continuous_const.mul (hc.norm.pow 2)).intervalIntegrable 0 1) hpt
    _ = _ := by rw [intervalIntegral.integral_const_mul, parseval]

lemma fourth_sub (H : ℕ) (f g : ℕ → ℝ) :
    ∫ α in (0 : ℝ)..1, ‖expo H (fun t => f t - g t) α‖ ^ 4 ≤
      8 * ((∫ α in (0 : ℝ)..1, ‖expo H f α‖ ^ 4) + ∫ α in (0 : ℝ)..1, ‖expo H g α‖ ^ 4) := by
  have he : ∀ α, expo H (fun t => f t - g t) α = expo H f α - expo H g α := by
    intro α
    unfold expo
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  have hpt : ∀ α ∈ Set.Icc (0:ℝ) 1, ‖expo H (fun t => f t - g t) α‖ ^ 4 ≤
      8 * (‖expo H f α‖ ^ 4 + ‖expo H g α‖ ^ 4) := by
    intro α _
    rw [he]
    have h1 := norm_sub_le (expo H f α) (expo H g α)
    have hu := norm_nonneg (expo H f α)
    have hv := norm_nonneg (expo H g α)
    have h0 := norm_nonneg (expo H f α - expo H g α)
    have h2 := pow_le_pow_left₀ h0 h1 4
    generalize ‖expo H f α‖ = u at *
    generalize ‖expo H g α‖ = v at *
    have h3 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
    have h4 : (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    have h5 : ((u + v) ^ 2) ^ 2 ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h3 2
    nlinarith
  have hc0 := fourier_expo_cont H (fun t => f t - g t)
  have hcf := fourier_expo_cont H f
  have hcg := fourier_expo_cont H g
  have i1 : IntervalIntegrable (fun α => ‖expo H f α‖ ^ 4) MeasureTheory.volume 0 1 :=
    (hcf.norm.pow 4).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun α => ‖expo H g α‖ ^ 4) MeasureTheory.volume 0 1 :=
    (hcg.norm.pow 4).intervalIntegrable 0 1
  calc ∫ α in (0:ℝ)..1, ‖expo H (fun t => f t - g t) α‖ ^ 4
      ≤ ∫ α in (0:ℝ)..1, 8 * (‖expo H f α‖ ^ 4 + ‖expo H g α‖ ^ 4) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hc0.norm.pow 4).intervalIntegrable 0 1)
          ((continuous_const.mul ((hcf.norm.pow 4).add (hcg.norm.pow 4))).intervalIntegrable 0 1) hpt
    _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2]

lemma expo_prefix (V x H : ℕ) (hx : x ≤ H) : expo H (A V x) = expo x (A V x) := by
  funext α
  unfold expo
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k _ hk
    rw [Finset.mem_range] at hk
    have : A V x k = 0 := by
      unfold A
      have hn : ¬ (1 ≤ k ∧ k ≤ x) := by omega
      simp only [hn, ite_false]
    rw [this]
    simp

-- @@ minor

lemma minor_mob (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  exact h

lemma minor_ind (V k : ℕ) (hV : 1 ≤ V) :
    (if 1 ≤ k ∧ Nat.Coprime k V then (1 : ℂ) else 0) =
      ∑ e ∈ V.divisors, (if 1 ≤ k ∧ e ∣ k then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0) := by
  by_cases hk : 1 ≤ k
  · simp only [hk, true_and]
    rw [← Finset.sum_filter]
    have hg : 0 < Nat.gcd k V := Nat.gcd_pos_of_pos_right _ (by omega)
    have hf : V.divisors.filter (fun e => e ∣ k) = (Nat.gcd k V).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h3, h1⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨⟨h2, by omega⟩, h1⟩
    rw [hf, ← Int.cast_sum, minor_mob]
    by_cases hc : Nat.Coprime k V
    · simp [hc]
    · simp [hc]
  · simp [hk]

lemma minor_inner (x e : ℕ) (he : 1 ≤ e) (c : ℂ) (α : ℝ) :
    ∑ k ∈ range (x + 1), (if 1 ≤ k ∧ e ∣ k then c else 0) * eF ((k : ℝ) * α) =
      c * ∑ m ∈ Ico 1 (x / e + 1), eF ((m : ℝ) * ((e : ℝ) * α)) := by
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum]
  have he0 : 0 < e := by omega
  apply Finset.sum_nbij' (fun k => k / e) (fun m => m * e)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨hax, h1, ⟨c', rfl⟩⟩ := ha
    simp only [Finset.mem_Ico]
    rw [Nat.mul_div_cancel_left c' he0]
    have hc1 : 1 ≤ c' := by
      rcases Nat.eq_zero_or_pos c' with h | h
      · subst h; simp at h1
      · exact h
    refine ⟨hc1, ?_⟩
    have : c' ≤ x / e := (Nat.le_div_iff_mul_le he0).mpr (by rw [mul_comm]; omega)
    omega
  · intro m hm
    simp only [Finset.mem_Ico] at hm
    simp only [Finset.mem_filter, Finset.mem_range]
    have : m * e ≤ x := (Nat.le_div_iff_mul_le he0).mp (by omega)
    refine ⟨by omega, ?_, Dvd.intro_left m rfl⟩
    exact Nat.mul_le_mul hm.1 he
  · intro a ha
    simp only [Finset.mem_filter] at ha
    exact Nat.div_mul_cancel ha.2.2
  · intro m _
    exact Nat.mul_div_cancel m he0
  · intro a ha
    simp only [Finset.mem_filter] at ha
    congr 2
    rw [Nat.cast_div ha.2.2 (by exact_mod_cast he0.ne')]
    have : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
    field_simp

lemma minor_geo (n : ℕ) (θ : ℝ) :
    ‖∑ m ∈ Ico 1 (n + 1), eF ((m : ℝ) * θ)‖ ≤ OAI.Problem337.RealPhase.envelope n θ := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := OAI.Problem337.RealPhase.norm_sum_shift_phase_le_envelope θ 0 1 n
  have hn : n + 1 - 1 = n := by omega
  rw [hn]
  convert h using 3 with k _
  unfold eF OAI.Problem337.RealPhase.phase
  congr 1
  push_cast
  ring

lemma minor_env (n : ℕ) (θ : ℝ) (h : 0 < OAI.Problem337.RealPhase.integerDistance θ) :
    OAI.Problem337.RealPhase.envelope n θ ≤ 1 / (2 * OAI.Problem337.RealPhase.integerDistance θ) := by
  unfold OAI.Problem337.RealPhase.envelope
  split_ifs with h0
  · exact absurd h0 (ne_of_gt h)
  · exact min_le_right _ _

lemma minor_dist (x Q e : ℕ) (α : ℝ) (hx : 1 ≤ x) (he : 1 ≤ e) (heQ : e ≤ Q)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (x : ℝ))) :
    (Q : ℝ) / (x : ℝ) < OAI.Problem337.RealPhase.integerDistance ((e : ℝ) * α) := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨hα0, hα1⟩ := hα
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hb0 : 0 ≤ round ((e : ℝ) * α) := by
    rw [round_eq]
    apply Int.floor_nonneg.mpr
    positivity
  have hbe : round ((e : ℝ) * α) ≤ (e : ℤ) := by
    rw [round_eq]
    have : (e : ℝ) * α + 1 / 2 < (((e : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      nlinarith
    have := Int.floor_lt.mpr this
    omega
  obtain ⟨bn, hbn_eq⟩ : ∃ bn : ℕ, round ((e : ℝ) * α) = (bn : ℤ) :=
    ⟨(round ((e : ℝ) * α)).toNat, (Int.toNat_of_nonneg hb0).symm⟩
  have hbn : bn ≤ e := by rw [hbn_eq] at hbe; exact_mod_cast hbe
  have hdist : |(e : ℝ) * α - (bn : ℝ)| ≤ (Q : ℝ) / x := by
    have : OAI.Problem337.RealPhase.integerDistance ((e : ℝ) * α) = |(e : ℝ) * α - (bn : ℝ)| := by
      unfold OAI.Problem337.RealPhase.integerDistance
      rw [hbn_eq]
      push_cast
      rfl
    rw [← this]
    exact hcon
  set g := Nat.gcd bn e with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgb : g ∣ bn := Nat.gcd_dvd_left bn e
  have hge : g ∣ e := Nat.gcd_dvd_right bn e
  apply hnot
  refine ⟨e / g, bn / g, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) hge) hg
  · exact le_trans (Nat.div_le_self e g) heQ
  · exact Nat.div_le_div_right hbn
  · exact Nat.coprime_div_gcd_div_gcd hg
  · have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    have heR0 : (e : ℝ) ≠ 0 := by positivity
    have hq : ((e / g : ℕ) : ℝ) = (e : ℝ) / g := Nat.cast_div hge hgR
    have ha : ((bn / g : ℕ) : ℝ) = (bn : ℝ) / g := Nat.cast_div hgb hgR
    have hqle : ((e / g : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.div_le_self e g
    have hqpos : (0 : ℝ) < ((e / g : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd (by omega) hge) hg
    have hrat : ((bn / g : ℕ) : ℝ) / ((e / g : ℕ) : ℝ) = (bn : ℝ) / e := by
      rw [hq, ha]
      field_simp
    rw [hrat]
    have h1 : α - (bn : ℝ) / e = ((e : ℝ) * α - bn) / e := by
      field_simp
    rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < e), div_le_iff₀ (by positivity)]
    calc |(e : ℝ) * α - (bn : ℝ)| ≤ (Q : ℝ) / x := hdist
      _ ≤ (Q : ℝ) / (((e / g : ℕ) : ℝ) * x) * e := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hQ0 : (0 : ℝ) ≤ Q := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hqle (mul_nonneg hQ0 (by positivity : (0:ℝ) ≤ x))]

lemma minor_L (x : ℕ) (hx : 2 ≤ x) :
    2 ≤ Nat.log 2 (x + 2) ∧ Real.log (x : ℝ) ≤ (Nat.log 2 (x + 2) : ℝ) + 1 := by
  refine ⟨Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega), ?_⟩
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (x + 2)
  have h2 : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 (x + 2) + 1) := by
    have : x < 2 ^ (Nat.log 2 (x + 2) + 1) := by
      rw [Nat.succ_eq_add_one] at h1; omega
    exact_mod_cast this
  have hx0 : (0 : ℝ) < x := by positivity
  have h3 := Real.log_lt_log hx0 h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_lt_d9
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 (x + 2) + 1 : ℕ) : ℝ) := by positivity
  push_cast at h3 h5
  nlinarith

lemma minor_pow (L : ℕ) (hL : 2 ≤ L) : 2 * (L + 1) ^ 5 ≤ L ^ 22 := by
  calc 2 * (L + 1) ^ 5 ≤ 2 * (2 * L) ^ 5 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by omega) 5
    _ = 64 * L ^ 5 := by ring
    _ ≤ 2 ^ 17 * L ^ 5 := by apply Nat.mul_le_mul_right; norm_num
    _ ≤ L ^ 17 * L ^ 5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL 17)
    _ = L ^ 22 := by ring

lemma minor_A_eq (V x k : ℕ) (hk : k ∈ range (x + 1)) :
    ((A V x k : ℝ) : ℂ) = ((w k : ℝ) : ℂ) -
      ((kap V : ℝ) : ℂ) * (if 1 ≤ k ∧ Nat.Coprime k V then (1 : ℂ) else 0) := by
  have hkx : k ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases h1 : 1 ≤ k
  · unfold A
    simp only [h1, true_and]
    split_ifs <;> push_cast <;> ring
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [A, w, Nat.not_prime_zero]

lemma minor_T (x V : ℕ) (hV : 1 ≤ V) (α B : ℝ)
    (hB : ∀ e ∈ V.divisors, ‖∑ m ∈ Ico 1 (x / e + 1), eF ((m : ℝ) * ((e : ℝ) * α))‖ ≤ B) :
    ‖∑ k ∈ range (x + 1), (if 1 ≤ k ∧ Nat.Coprime k V then (1 : ℂ) else 0) * eF ((k : ℝ) * α)‖ ≤
      (V : ℝ) * B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 1 (by simp; omega))
  simp_rw [minor_ind V _ hV, Finset.sum_mul]
  rw [Finset.sum_comm]
  have he : ∀ e ∈ V.divisors, ∑ k ∈ range (x + 1),
      (if 1 ≤ k ∧ e ∣ k then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0) * eF ((k : ℝ) * α) =
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ∑ m ∈ Ico 1 (x / e + 1), eF ((m : ℝ) * ((e : ℝ) * α)) := by
    intro e hev
    exact minor_inner x e (Nat.pos_of_mem_divisors hev) _ α
  rw [Finset.sum_congr rfl he]
  calc _ ≤ ∑ e ∈ V.divisors, ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ∑ m ∈ Ico 1 (x / e + 1), eF ((m : ℝ) * ((e : ℝ) * α))‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ V.divisors, B := by
      apply Finset.sum_le_sum
      intro e hev
      rw [norm_mul]
      have hmu : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      calc _ ≤ 1 * B := mul_le_mul hmu (hB e hev) (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    _ = (V.divisors.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (V : ℝ) * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast Nat.card_divisors_le_self V


lemma minor_sup : ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → ∀ V : ℕ, 1 ≤ V → (V : ℝ) ≤ 2 * Real.log (x : ℝ) →
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Qp x ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |α - (a : ℝ) / (q : ℝ)| ≤ (Qp x : ℝ) / ((q : ℝ) * (x : ℝ))) →
      ‖expo x (A V x) α‖ ≤ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 3 := by
  obtain ⟨N0, hN0⟩ := Conjectures.Goldbach.VinogradovPolylogMinorSaving 3 (by norm_num)
  refine ⟨max N0 2, ?_⟩
  intro x hx V hV hVx α hα hnot
  have hxN : N0 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hL2, hlogL⟩ := minor_L x hx2
  set L := Nat.log 2 (x + 2) with hLdef
  have hQ : (Qp x : ℝ) = (L : ℝ) ^ 22 := by
    simp only [Qp, hLdef]
    push_cast
    rfl
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hlx : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hpow := minor_pow L hL2
  have hpowR : 2 * ((L : ℝ) + 1) ^ 5 ≤ (L : ℝ) ^ 22 := by exact_mod_cast hpow
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  have hQpos : (0 : ℝ) < Qp x := by
    rw [hQ]
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    positivity
  have hlog5 : 2 * Real.log (x : ℝ) ^ 5 ≤ (Qp x : ℝ) := by
    rw [hQ]
    have := pow_le_pow_left₀ hlx.le hlogL 5
    linarith
  have hVQ : (V : ℝ) ≤ (Qp x : ℝ) := by
    rw [hQ]
    have h1 : ((L : ℝ) + 1) ≤ ((L : ℝ) + 1) ^ 5 := le_self_pow₀ hL1 (by norm_num)
    linarith
  -- prime part
  have h22 : 2 * ⌈(3 : ℝ)⌉₊ + 16 = 22 := by norm_num
  have hS := (hN0 x hxN α hα (by
    intro hmem
    apply hnot
    simp only [Set.mem_ofPred_eq, h22] at hmem
    exact hmem)).2
  have hSeq : ∑ k ∈ range (x + 1), ((w k : ℝ) : ℂ) * eF ((k : ℝ) * α) =
      ∑ k ∈ Finset.range (x + 1),
        (((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ)) : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I) := rfl
  have hrp : Real.log (x : ℝ) ^ (-(3 : ℝ)) = 1 / Real.log (x : ℝ) ^ 3 := by
    rw [Real.rpow_neg hlx.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hSb : ‖∑ k ∈ range (x + 1), ((w k : ℝ) : ℂ) * eF ((k : ℝ) * α)‖ ≤
      (x : ℝ) / Real.log (x : ℝ) ^ 3 := by
    rw [hSeq]
    refine le_trans hS (le_of_eq ?_)
    rw [hrp]
    ring
  -- model part
  have hB : ∀ e ∈ V.divisors, ‖∑ m ∈ Ico 1 (x / e + 1), eF ((m : ℝ) * ((e : ℝ) * α))‖ ≤
      (x : ℝ) / (2 * (Qp x : ℝ)) := by
    intro e hev
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors hev
    have heV : e ≤ V := Nat.divisor_le hev
    have heQ : e ≤ Qp x := by
      have : (e : ℝ) ≤ (Qp x : ℝ) := le_trans (by exact_mod_cast heV) hVQ
      exact_mod_cast this
    have hd := minor_dist x (Qp x) e α (by omega) he1 heQ hα hnot
    have hd0 : 0 < OAI.Problem337.RealPhase.integerDistance ((e : ℝ) * α) :=
      lt_trans (by positivity) hd
    refine le_trans (minor_geo _ _) (le_trans (minor_env _ _ hd0) ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxpos : (0 : ℝ) < x := by linarith
    have := (div_lt_iff₀ hxpos).mp hd
    nlinarith
  have hT := minor_T x V hV α _ hB
  have hexpo : expo x (A V x) α = ∑ k ∈ range (x + 1), ((w k : ℝ) : ℂ) * eF ((k : ℝ) * α) -
      ((kap V : ℝ) : ℂ) * ∑ k ∈ range (x + 1),
        (if 1 ≤ k ∧ Nat.Coprime k V then (1 : ℂ) else 0) * eF ((k : ℝ) * α) := by
    unfold expo
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [minor_A_eq V x k hk]
    ring
  have hkap0 : 0 ≤ kap V := by unfold kap; positivity
  have hkapV : kap V ≤ V := by
    unfold kap
    have : (1 : ℝ) ≤ Nat.totient V := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ V := by positivity
    nlinarith
  rw [hexpo]
  have hV0 : (0 : ℝ) ≤ V := by positivity
  have hmodel : ‖((kap V : ℝ) : ℂ) * ∑ k ∈ range (x + 1),
        (if 1 ≤ k ∧ Nat.Coprime k V then (1 : ℂ) else 0) * eF ((k : ℝ) * α)‖ ≤
      (x : ℝ) / Real.log (x : ℝ) ^ 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkap0]
    have hxd : (0 : ℝ) ≤ (x : ℝ) / (2 * (Qp x : ℝ)) := by positivity
    calc _ ≤ (V : ℝ) * ((V : ℝ) * ((x : ℝ) / (2 * (Qp x : ℝ)))) :=
          mul_le_mul hkapV hT (norm_nonneg _) hV0
      _ ≤ (2 * Real.log (x : ℝ)) * ((2 * Real.log (x : ℝ)) * ((x : ℝ) / (2 * (Qp x : ℝ)))) := by
          gcongr
      _ ≤ (x : ℝ) / Real.log (x : ℝ) ^ 3 := by
          rw [show (2 * Real.log (x : ℝ)) * ((2 * Real.log (x : ℝ)) * ((x : ℝ) / (2 * (Qp x : ℝ))))
              = (2 * Real.log (x : ℝ) ^ 2 * x) / (Qp x : ℝ) by field_simp]
          rw [div_le_div_iff₀ hQpos (by positivity)]
          have hx0 : (0 : ℝ) ≤ x := by positivity
          calc 2 * Real.log (x : ℝ) ^ 2 * x * Real.log (x : ℝ) ^ 3
              = x * (2 * Real.log (x : ℝ) ^ 5) := by ring
            _ ≤ x * (Qp x : ℝ) := mul_le_mul_of_nonneg_left hlog5 hx0
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ (x : ℝ) / Real.log (x : ℝ) ^ 3 + (x : ℝ) / Real.log (x : ℝ) ^ 3 := add_le_add hSb hmodel
    _ = 2 * (x : ℝ) / Real.log (x : ℝ) ^ 3 := by ring

end KcSPC
