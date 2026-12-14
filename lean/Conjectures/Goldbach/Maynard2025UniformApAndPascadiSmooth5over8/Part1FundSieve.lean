import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1FundAnalytic

/-!
`Part1FundSieve`: Brun pure sieve (`brunSieve*`) and exact Selberg upper sieve (`selbergLambda`,
`selbergWeight`, `selberg_quadratic_form_eq`, `selbergWeight_sum_le`) for Part 1.
-/

namespace MaynardPascadi.Part1Fund

open Complex Finset ArithmeticFunction Real
open scoped BigOperators Classical
open MaynardPascadi

noncomputable section

/-! ### 3. Brun pure sieve (`brunSievePlus` / `brunSieveMinus`) -/

private theorem sum_le_sum_of_inj_map {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {g : α → ℝ} {h : β → ℝ}
    (f : α → β)
    (hf_mem : ∀ a ∈ s, f a ∈ t)
    (hf_inj : Set.InjOn f (s : Set α))
    (hh_nn : ∀ b ∈ t, 0 ≤ h b)
    (hgh : ∀ a ∈ s, g a ≤ h (f a)) :
    ∑ a ∈ s, g a ≤ ∑ b ∈ t, h b := by
  calc ∑ a ∈ s, g a
      ≤ ∑ a ∈ s, h (f a) := Finset.sum_le_sum hgh
    _ = ∑ b ∈ s.image f, h b := (Finset.sum_image (fun x hx y hy hxy => hf_inj hx hy hxy)).symm
    _ ≤ ∑ b ∈ t, h b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_mem) (fun b hb _ => hh_nn b hb)

private theorem factorization_eq_one_of_squarefree {r p : ℕ} (hr : Squarefree r) (hp : p ∈ r.primeFactors) :
    r.factorization p = 1 := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv_pos : 1 ≤ r.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
  have hv_le : r.factorization p ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hdvd : p ^ 2 ∣ r := (hpr.pow_dvd_iff_le_factorization hr0).mpr hgt
    exact hpr.not_isUnit (hr p (by simpa [sq] using hdvd))
  omega

private theorem prod_primeFactors_of_squarefree {r : ℕ} (hr : Squarefree r) :
    ∏ p ∈ r.primeFactors, p = r := by
  have h1 := Nat.prod_factorization_pow_eq_self hr.ne_zero
  unfold Finsupp.prod at h1
  rw [Nat.support_factorization] at h1
  conv_rhs => rw [← h1]
  refine Finset.prod_congr rfl fun p hp => ?_
  dsimp only
  rw [factorization_eq_one_of_squarefree hr hp, pow_one]

/-- Prime set `P(z₀) = {p ∈ [2, z₀] : p.Prime}`. -/
def primeSetUpTo (z₀ : ℕ) : Finset ℕ := (Finset.Icc 2 z₀).filter Nat.Prime

/-- Product of a finite set of primes. -/
def setProd (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem setProd_pos_of_subset_primes {z₀ : ℕ} {s : Finset ℕ} (hs : s ⊆ primeSetUpTo z₀) :
    1 ≤ setProd s :=
  Finset.one_le_prod fun _p hp => (Finset.mem_filter.mp (hs hp)).2.one_le

theorem setProd_dvd_iff_subset {z₀ m : ℕ} {s : Finset ℕ} (hs : s ⊆ primeSetUpTo z₀) :
    setProd s ∣ m ↔ ∀ p ∈ s, p ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp [setProd]
  | @insert p t hpt ih =>
    have hp_pr : p.Prime := (Finset.mem_filter.mp (hs (Finset.mem_insert_self p t))).2
    have ht_sub : t ⊆ primeSetUpTo z₀ := fun q hq => hs (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (setProd t) := by
      unfold setProd
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      have hq_pr : q.Prime := (Finset.mem_filter.mp (ht_sub hq)).2
      exact (Nat.coprime_primes hp_pr hq_pr).mpr (fun h => hpt (h ▸ hq))
    rw [setProd, Finset.prod_insert hpt]
    change p * setProd t ∣ m ↔ ∀ q ∈ insert p t, q ∣ m
    constructor
    · intro hd q hq
      rcases Finset.mem_insert.mp hq with rfl | hqt
      · exact dvd_of_mul_right_dvd hd
      · exact (ih ht_sub).mp (dvd_of_mul_left_dvd hd) q hqt
    · intro h
      exact hcop.mul_dvd_of_dvd_of_dvd (h p (Finset.mem_insert_self p t))
        ((ih ht_sub).mpr fun q hq => h q (Finset.mem_insert_of_mem hq))

theorem setProd_primeFactors_eq {z₀ : ℕ} {s : Finset ℕ} (hs : s ⊆ primeSetUpTo z₀) :
    (setProd s).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp [setProd]
  | @insert p t hpt ih =>
    have hp_pr : p.Prime := (Finset.mem_filter.mp (hs (Finset.mem_insert_self p t))).2
    have ht_sub : t ⊆ primeSetUpTo z₀ := fun q hq => hs (Finset.mem_insert_of_mem hq)
    have ht_pos : setProd t ≠ 0 := by have := setProd_pos_of_subset_primes ht_sub; omega
    rw [setProd, Finset.prod_insert hpt]
    change (p * setProd t).primeFactors = insert p t
    rw [Nat.primeFactors_mul hp_pr.ne_zero ht_pos, hp_pr.primeFactors, ih ht_sub]
    ext q; simp

theorem setProd_injOn_powerset (z₀ : ℕ) :
    Set.InjOn setProd ((primeSetUpTo z₀).powerset : Set (Finset ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have h1 := setProd_primeFactors_eq (Finset.mem_powerset.mp hs₁)
  have h2 := setProd_primeFactors_eq (Finset.mem_powerset.mp hs₂)
  rw [← h1, ← h2, heq]

theorem setProd_le_pow {z₀ : ℕ} {s : Finset ℕ} (hs : s ⊆ primeSetUpTo z₀) :
    setProd s ≤ z₀ ^ s.card := by
  unfold setProd
  calc ∏ p ∈ s, p ≤ ∏ _p ∈ s, z₀ := by
        gcongr with p hp
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hs hp)).1).2
    _ = z₀ ^ s.card := by simp

/-- Alternating binomial truncated sum: `∑_{j=0}^r (-1)^j C(N, j) = (-1)^r C(N - 1, r)` for `N ≥ 1`. -/
theorem sum_alternating_choose_succ (N r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), ((-1 : ℝ) ^ j) * ((N + 1).choose j : ℝ) =
      ((-1 : ℝ) ^ r) * (N.choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
    ring

/-- Brun pure sieve weight of cutoff `r`: `∑_{s ⊆ P(z₀), |s| ≤ r, setProd s ∣ m} (-1)^|s|`. -/
def brunSieve (z₀ r m : ℕ) : ℝ :=
  ∑ s ∈ (primeSetUpTo z₀).powerset.filter (fun s => s.card ≤ r ∧ setProd s ∣ m),
    ((-1 : ℝ) ^ s.card)

/-- `brunSieve` equals the alternating binomial sum over prime factors of `m` in `[2, z₀]`. -/
theorem brunSieve_eq_alt_choose (z₀ r m : ℕ) :
    brunSieve z₀ r m =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℝ) ^ j) * (((primeSetUpTo z₀).filter (fun p => p ∣ m)).card.choose j : ℝ) := by
  set S := (primeSetUpTo z₀).filter (fun p => p ∣ m)
  have hfilt : (primeSetUpTo z₀).powerset.filter (fun s => s.card ≤ r ∧ setProd s ∣ m) =
      S.powerset.filter (fun s => s.card ≤ r) := by
    ext s; simp only [S, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hs, hcard, hdvd⟩
      refine ⟨fun p hp => Finset.mem_filter.mpr ⟨hs hp, (setProd_dvd_iff_subset hs).mp hdvd p hp⟩, hcard⟩
    · rintro ⟨hs, hcard⟩
      have hsP : s ⊆ primeSetUpTo z₀ := fun p hp => (Finset.mem_filter.mp (hs hp)).1
      exact ⟨hsP, hcard, (setProd_dvd_iff_subset hsP).mpr fun p hp => (Finset.mem_filter.mp (hs hp)).2⟩
  unfold brunSieve
  rw [hfilt]
  have hmaps : ∀ s ∈ S.powerset.filter (fun s => s.card ≤ r), s.card ∈ Finset.range (r + 1) :=
    fun s hs => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hs).2; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfib : (S.powerset.filter (fun s => s.card ≤ r)).filter (fun s => s.card = j) =
      S.powersetCard j := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hs, _⟩, rfl⟩; exact ⟨hs, rfl⟩
    · rintro ⟨hs, rfl⟩; exact ⟨⟨hs, hjr⟩, rfl⟩
  rw [hfib]
  trans ∑ _s ∈ S.powersetCard j, ((-1 : ℝ) ^ j)
  · refine Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]

/-- Pointwise Brun upper/lower sieve sandwich:
`brunSieve z₀ (2*k - 1) m ≤ 1_{∀ p ∈ m.primeFactors, z₀ < p} ≤ brunSieve z₀ (2*k) m` (`1 ≤ k, 1 ≤ m`). -/
theorem brunSieve_sandwich {z₀ k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    brunSieve z₀ (2 * k - 1) m ≤
      (if ∀ p ∈ m.primeFactors, z₀ < p then (1 : ℝ) else 0) ∧
    (if ∀ p ∈ m.primeFactors, z₀ < p then (1 : ℝ) else 0) ≤
      brunSieve z₀ (2 * k) m := by
  set S := (primeSetUpTo z₀).filter (fun p => p ∣ m)
  have hrough_iff : (∀ p ∈ m.primeFactors, z₀ < p) ↔ S.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h p hp
      obtain ⟨hpP, hpm⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hpP
      have hgt := h p (Nat.mem_primeFactors.mpr ⟨hpr, hpm, by omega⟩)
      have hle := (Finset.mem_Icc.mp hpI).2
      omega
    · intro h p hp
      obtain ⟨hpr, hpm, _⟩ := Nat.mem_primeFactors.mp hp
      by_contra hle; push Not at hle
      exact h p (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hle⟩, hpr⟩, hpm⟩)
  rw [brunSieve_eq_alt_choose, brunSieve_eq_alt_choose]
  by_cases h0 : S.card = 0
  · rw [ite_eq_left (hrough_iff.mpr h0), h0]
    have hval : ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1), ((-1 : ℝ) ^ j) * ((0 : ℕ).choose j : ℝ) = 1 := by
      intro r; induction r with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_zero_succ]; simp
    rw [hval (2 * k - 1), hval (2 * k)]
    exact ⟨le_rfl, le_rfl⟩
  · rw [ite_eq_right (mt hrough_iff.mp h0)]
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hN, sum_alternating_choose_succ, sum_alternating_choose_succ]
    have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
      have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      rw [h1, pow_succ, pow_mul]; norm_num
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hodd, heven]
    constructor
    · have : (0 : ℝ) ≤ (N.choose (2 * k - 1) : ℝ) := Nat.cast_nonneg _
      linarith only [this]
    · have : (0 : ℝ) ≤ (N.choose (2 * k) : ℝ) := Nat.cast_nonneg _
      linarith only [this]

/-- Exact Brun difference: `brunSieve z₀ (2*k) m - brunSieve z₀ (2*k - 1) m = #{s ⊆ P(z₀) : |s| = 2k ∧ setProd s ∣ m}`. -/
theorem brunSieve_diff {z₀ k m : ℕ} (hk : 1 ≤ k) :
    brunSieve z₀ (2 * k) m - brunSieve z₀ (2 * k - 1) m =
      ∑ s ∈ (primeSetUpTo z₀).powerset.filter (fun s => s.card = 2 * k ∧ setProd s ∣ m), (1 : ℝ) := by
  unfold brunSieve
  have hdisj : Disjoint
      ((primeSetUpTo z₀).powerset.filter (fun s => s.card ≤ 2 * k - 1 ∧ setProd s ∣ m))
      ((primeSetUpTo z₀).powerset.filter (fun s => s.card = 2 * k ∧ setProd s ∣ m)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hu : (primeSetUpTo z₀).powerset.filter (fun s => s.card ≤ 2 * k ∧ setProd s ∣ m) =
      (primeSetUpTo z₀).powerset.filter (fun s => s.card ≤ 2 * k - 1 ∧ setProd s ∣ m) ∪
      (primeSetUpTo z₀).powerset.filter (fun s => s.card = 2 * k ∧ setProd s ∣ m) := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hs, hle, hd⟩
      by_cases heq : s.card = 2 * k
      · exact Or.inr ⟨hs, heq, hd⟩
      · exact Or.inl ⟨hs, by omega, hd⟩
    · rintro (⟨hs, hle, hd⟩ | ⟨hs, heq, hd⟩) <;> exact ⟨hs, by omega, hd⟩
  rw [hu, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.mp hs).2.1, pow_mul]; norm_num

/-- Elementary symmetric sum bound: `t! * ∑_{s ⊆ P, |s| = t} (1 / setProd s) ≤ (∑_{p ∈ P} 1/p)^t`. -/
theorem factorial_mul_sum_inv_setProd_le (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (t : ℕ) :
    (t.factorial : ℝ) * ∑ s ∈ P.powersetCard t, (1 / (setProd s : ℝ)) ≤
      (∑ p ∈ P, (1 / (p : ℝ))) ^ t := by
  induction t with
  | zero => simp [setProd]
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ s ∈ P.powersetCard (k + 1), (1 / (setProd s : ℝ)) ≤
        (∑ s' ∈ P.powersetCard k, (1 / (setProd s' : ℝ))) * (∑ p ∈ P, (1 / (p : ℝ))) := by
      have h1 : ((k + 1 : ℕ) : ℝ) * ∑ s ∈ P.powersetCard (k + 1), (1 / (setProd s : ℝ)) =
          ∑ s ∈ P.powersetCard (k + 1), ∑ p ∈ s, (1 / (setProd (s.erase p) : ℝ)) * (1 / (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hcard : s.card = k + 1 := (Finset.mem_powersetCard.mp hs).2
        trans ∑ _p ∈ s, (1 / (setProd s : ℝ))
        · rw [Finset.sum_const, nsmul_eq_mul, hcard]
        · refine Finset.sum_congr rfl fun p hp => ?_
          unfold setProd
          rw [← Finset.mul_prod_erase s (fun x => x) hp, Nat.cast_mul]
          ring
      rw [h1, Finset.sum_mul_sum, ← Finset.sum_product']
      set dom := (P.powersetCard (k + 1)).sigma (fun s => s)
      have hrew : ∑ s ∈ P.powersetCard (k + 1), ∑ p ∈ s,
            (1 / (setProd (s.erase p) : ℝ)) * (1 / (p : ℝ)) =
          ∑ x ∈ dom, (1 / (setProd (x.1.erase x.2) : ℝ)) * (1 / (x.2 : ℝ)) :=
        (Finset.sum_sigma (P.powersetCard (k + 1)) (fun s => s)
          (fun x => (1 / (setProd (x.1.erase x.2) : ℝ)) * (1 / (x.2 : ℝ)))).symm
      rw [hrew]
      refine sum_le_sum_of_inj_map
        (f := fun x : Σ _ : Finset ℕ, ℕ => (x.1.erase x.2, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hs, hp⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hsP, hsc⟩ := Finset.mem_powersetCard.mp hs
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset x.2 x.1).trans hsP, by rw [Finset.card_erase_of_mem hp, hsc]; omega⟩,
          hsP hp⟩
      · intro x hx y hy heq
        have h1 : x.1.erase x.2 = y.1.erase y.2 := congrArg Prod.fst heq
        have h2 : x.2 = y.2 := congrArg Prod.snd heq
        have hpx : x.2 ∈ x.1 := (Finset.mem_sigma.mp hx).2
        have hpy : y.2 ∈ y.1 := (Finset.mem_sigma.mp hy).2
        have hs_eq : x.1 = y.1 := by
          rw [← Finset.insert_erase hpx, ← Finset.insert_erase hpy, h1, h2]
        cases x; cases y; simp only at hs_eq h2; subst hs_eq; subst h2; rfl
      · intro _ _; positivity
      · intro _ _; exact le_rfl
    have hsum_nn : 0 ≤ ∑ p ∈ P, (1 / (p : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * ∑ s ∈ P.powersetCard (k + 1), (1 / (setProd s : ℝ))
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ s ∈ P.powersetCard (k + 1), (1 / (setProd s : ℝ))) := by ring
      _ ≤ (k.factorial : ℝ) * ((∑ s' ∈ P.powersetCard k, (1 / (setProd s' : ℝ))) *
            (∑ p ∈ P, (1 / (p : ℝ)))) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = ((k.factorial : ℝ) * ∑ s' ∈ P.powersetCard k, (1 / (setProd s' : ℝ))) *
            (∑ p ∈ P, (1 / (p : ℝ))) := by ring
      _ ≤ (∑ p ∈ P, (1 / (p : ℝ))) ^ k * (∑ p ∈ P, (1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_right ih hsum_nn

/-- Stirling-type elementary bound `1 / t! ≤ (exp 1 / t)^t` for `1 ≤ t`. -/
theorem inv_factorial_le_exp_div_pow (t : ℕ) (ht : 1 ≤ t) :
    1 / (t.factorial : ℝ) ≤ (Real.exp 1 / (t : ℝ)) ^ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hterm : ((t : ℝ) ^ t) / (t.factorial : ℝ) ≤ Real.exp (t : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos.le (t + 1)
    have hsingle : (t : ℝ) ^ t / (t.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (t + 1), (t : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (t : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self t))
    exact hsingle.trans hsum
  have hexp : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hterm
  rw [div_pow, le_div_iff₀ (pow_pos ht_pos t)]
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  rw [div_le_iff₀ hfac_pos] at hterm
  rw [one_div, inv_mul_le_iff₀ hfac_pos]
  linarith only [hterm]

/-- Brun sieve summed difference bound:
`∑_{m ∈ Icc 1 M} (brunSieve z₀ (2*k) m - brunSieve z₀ (2*k - 1) m) ≤ M * (exp 1 * H(z₀) / (2*k))^(2*k)`. -/
theorem brunSieve_diff_sum_le (z₀ k M : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 M, (brunSieve z₀ (2 * k) m - brunSieve z₀ (2 * k - 1) m) ≤
      (M : ℝ) * (Real.exp 1 * (∑ p ∈ primeSetUpTo z₀, (1 / (p : ℝ))) / ((2 * k : ℕ) : ℝ)) ^ (2 * k) := by
  have hswap : ∑ m ∈ Finset.Icc 1 M, (brunSieve z₀ (2 * k) m - brunSieve z₀ (2 * k - 1) m) =
      ∑ s ∈ (primeSetUpTo z₀).powersetCard (2 * k),
        (((Finset.Icc 1 M).filter (fun m : ℕ => setProd s ∣ m)).card : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 M, (brunSieve z₀ (2 * k) m - brunSieve z₀ (2 * k - 1) m)
        = ∑ m ∈ Finset.Icc 1 M,
            ∑ s ∈ (primeSetUpTo z₀).powersetCard (2 * k), if setProd s ∣ m then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [brunSieve_diff hk, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]; tauto
      _ = ∑ s ∈ (primeSetUpTo z₀).powersetCard (2 * k),
            ∑ m ∈ Finset.Icc 1 M, if setProd s ∣ m then (1 : ℝ) else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_filter]; simp
  rw [hswap]
  have hcard_dvd : ∀ s ∈ (primeSetUpTo z₀).powersetCard (2 * k),
      (((Finset.Icc 1 M).filter (fun m : ℕ => setProd s ∣ m)).card : ℝ) ≤ (M : ℝ) / (setProd s : ℝ) := by
    intro s hs
    have hsP : s ⊆ primeSetUpTo z₀ := (Finset.mem_powersetCard.mp hs).1
    have hd_pos : 1 ≤ setProd s := setProd_pos_of_subset_primes hsP
    have hfilt_eq : (Finset.Icc 1 M).filter (fun m : ℕ => setProd s ∣ m) =
        (Finset.Icc 1 (M / setProd s)).image (fun q => setProd s * q) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, ⟨q, rfl⟩⟩
        have hq1 : 1 ≤ q := by
          by_contra h; push Not at h
          have hq0 : q = 0 := by omega
          subst hq0; simp at hm1
        have hqle : q ≤ M / setProd s := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmM)
        exact ⟨q, ⟨hq1, hqle⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
        have hle : setProd s * q ≤ M := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hqle
        exact ⟨⟨Nat.mul_pos hd_pos hq1, hle⟩, ⟨q, rfl⟩⟩
    rw [hfilt_eq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)), Nat.card_Icc]
    rw [Nat.add_sub_cancel (M / setProd s) 1, le_div_iff₀ (by exact_mod_cast hd_pos)]
    exact_mod_cast Nat.div_mul_le_self M (setProd s)
  have hfac := factorial_mul_sum_inv_setProd_le (primeSetUpTo z₀)
    (fun p hp => (Finset.mem_filter.mp hp).2.one_le) (2 * k)
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * k)
  have hsum_inv : ∑ s ∈ (primeSetUpTo z₀).powersetCard (2 * k), (1 / (setProd s : ℝ)) ≤
      (1 / ((2 * k).factorial : ℝ)) * (∑ p ∈ primeSetUpTo z₀, (1 / (p : ℝ))) ^ (2 * k) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hfac_pos]; exact hfac
  have hstirl := inv_factorial_le_exp_div_pow (2 * k) (by omega)
  calc ∑ s ∈ (primeSetUpTo z₀).powersetCard (2 * k),
          (((Finset.Icc 1 M).filter (fun m : ℕ => setProd s ∣ m)).card : ℝ)
      ≤ ∑ s ∈ (primeSetUpTo z₀).powersetCard (2 * k), (M : ℝ) / (setProd s : ℝ) :=
        Finset.sum_le_sum hcard_dvd
    _ = (M : ℝ) * ∑ s ∈ (primeSetUpTo z₀).powersetCard (2 * k), (1 / (setProd s : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ (M : ℝ) * ((1 / ((2 * k).factorial : ℝ)) * (∑ p ∈ primeSetUpTo z₀, (1 / (p : ℝ))) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hsum_inv (Nat.cast_nonneg M)
    _ ≤ (M : ℝ) * ((Real.exp 1 / ((2 * k : ℕ) : ℝ)) ^ (2 * k) *
          (∑ p ∈ primeSetUpTo z₀, (1 / (p : ℝ))) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstirl (pow_nonneg
          (Finset.sum_nonneg fun _ _ => by positivity) _)) (Nat.cast_nonneg M)
    _ = (M : ℝ) * (Real.exp 1 * (∑ p ∈ primeSetUpTo z₀, (1 / (p : ℝ))) / ((2 * k : ℕ) : ℝ)) ^ (2 * k) := by
        rw [← mul_pow]; congr 2; ring

/-! ### 4. Exact Selberg upper sieve (`selbergLambda`, `selbergWeight`) -/

/-- Selberg denominator `G(R) = ∑_{e ∈ [1, R], Squarefree e} 1 / φ(e)`. -/
def selbergG (R : ℕ) : ℝ :=
  ∑ e ∈ (Finset.Icc 1 R).filter Squarefree, (1 / (Nat.totient e : ℝ))

/-- Optimal Selberg sieve weights `λ_d` supported on squarefree `d ∈ [1, R]`. -/
def selbergLambda (R d : ℕ) : ℝ :=
  if d ∈ (Finset.Icc 1 R).filter Squarefree then
    ((moebius d : ℝ) * (d : ℝ) / ((Nat.totient d : ℝ) * selbergG R)) *
      ∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
        (1 / (Nat.totient k : ℝ))
  else 0

/-- Selberg upper-bound sieve weight `g_Sel(m) = (∑_{d ∈ Icc 1 R, d ∣ m} λ_d)²`. -/
def selbergWeight (R m : ℕ) : ℝ :=
  (∑ d ∈ (Finset.Icc 1 R).filter (fun d : ℕ => d ∣ m), selbergLambda R d) ^ 2

/-- For squarefree `r ≥ 1`, `φ(r) = ∏_{p ∈ r.primeFactors} (p - 1)`. -/
theorem totient_of_squarefree {r : ℕ} (hr : Squarefree r) :
    Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  rw [Nat.totient_eq_prod_factorization hr0]
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [factorization_eq_one_of_squarefree hr hp]; simp

/-- For squarefree `d ≥ 1`, `∑_{t ∣ d} 1 / φ(t) = d / φ(d)`. -/
theorem sum_divisors_inv_totient_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∑ t ∈ d.divisors, (1 / (Nat.totient t : ℝ)) = (d : ℝ) / (Nat.totient d : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hd_prod : d = ∏ p ∈ d.primeFactors, p := (prod_primeFactors_of_squarefree hd).symm
  -- Biject `d.divisors` with `d.primeFactors.powerset` via `s ↦ ∏ p ∈ s, p`
  have hbij : ∑ t ∈ d.divisors, (1 / (Nat.totient t : ℝ)) =
      ∑ s ∈ d.primeFactors.powerset, ∏ p ∈ s, (1 / ((p - 1 : ℕ) : ℝ)) := by
    symm
    refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
    · intro s hs
      have hs_sub := Finset.mem_powerset.mp hs
      refine Nat.mem_divisors.mpr ⟨?_, hd0⟩
      rw [hd_prod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hs_sub
    · intro s₁ hs₁ s₂ hs₂ heq
      have hpf : ∀ s ∈ d.primeFactors.powerset, (∏ p ∈ s, p).primeFactors = s := by
        intro s hs
        have hsub : s ⊆ primeSetUpTo d := fun p hp => by
          have hp_d := Finset.mem_powerset.mp hs hp
          have hpr := Nat.prime_of_mem_primeFactors hp_d
          have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_d)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hle⟩, hpr⟩
        exact setProd_primeFactors_eq hsub
      rw [← hpf s₁ hs₁, ← hpf s₂ hs₂, heq]
    · intro t ht
      have htd : t ∣ d := Nat.dvd_of_mem_divisors ht
      have ht_sqf : Squarefree t := hd.squarefree_of_dvd htd
      exact ⟨t.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono htd hd0),
        prod_primeFactors_of_squarefree ht_sqf⟩
    · intro s hs
      have hs_sub := Finset.mem_powerset.mp hs
      have htd : (∏ p ∈ s, p) ∣ d := by rw [hd_prod]; exact Finset.prod_dvd_prod_of_subset _ _ _ hs_sub
      have ht_sqf : Squarefree (∏ p ∈ s, p) := hd.squarefree_of_dvd htd
      have hpf : (∏ p ∈ s, p).primeFactors = s := by
        have hsub : s ⊆ primeSetUpTo d := fun p hp => by
          have hp_d := hs_sub hp
          have hpr := Nat.prime_of_mem_primeFactors hp_d
          have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_d)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hle⟩, hpr⟩
        exact setProd_primeFactors_eq hsub
      rw [totient_of_squarefree ht_sqf, hpf, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by rw [one_div]
  rw [hbij, ← Finset.prod_one_add, totient_of_squarefree hd]
  have hd_cast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hd]
  rw [hd_cast, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by have := hpr.two_le; omega)
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hpr.one_le
  rw [hcast] at hp1 ⊢
  field_simp [hp1.ne']; ring

/-- Lower bound `selbergG R ≥ Real.log (R + 1)` for `1 ≤ R`. -/
theorem selbergG_ge_log (R : ℕ) (hR : 1 ≤ R) : Real.log ((R + 1 : ℕ) : ℝ) ≤ selbergG R := by
  -- Step 1: `∑_{n ∈ Icc 1 R} 1/n ≥ log(R + 1)`
  have hharm : Real.log ((R + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 R, (1 / (n : ℝ)) := by
    have htele : ∀ K : ℕ,
        ∑ n ∈ Finset.Icc 1 K, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
        Real.log ((K + 1 : ℕ) : ℝ) := by
      intro K; induction K with
      | zero => simp
      | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
    rw [← htele R]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [← Real.log_div (by positivity) hn_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
    have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    linarith only [h1, h2]
  -- Step 2: Fiber `n ∈ Icc 1 R` by its radical `rad n := ∏ p ∈ n.primeFactors, p`
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_mem : ∀ n ∈ Finset.Icc 1 R, rad n ∈ (Finset.Icc 1 R).filter Squarefree := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnR : n ≤ R := (Finset.mem_Icc.mp hn).2
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hpos : 1 ≤ rad n := Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
    have hle : rad n ≤ R := (Nat.le_of_dvd (by omega) hdvd).trans hnR
    have hsqf : Squarefree (rad n) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hmul : p * p ∣ ∏ q ∈ n.primeFactors, q := by simpa [sq] using hpp
      by_cases hpm : p ∈ n.primeFactors
      · rw [← Finset.mul_prod_erase _ _ hpm] at hmul
        have hd2 : p ∣ ∏ q ∈ n.primeFactors.erase p, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
        have hcop : Nat.Coprime p (∏ q ∈ n.primeFactors.erase p, q) := by
          refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
          have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
          have hqpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
          exact (Nat.coprime_primes hp hqpr).mpr hqne.symm
        exact hp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hd2))))
      · have hcop : Nat.Coprime p (∏ q ∈ n.primeFactors, q) := by
          refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
          have hqpr := Nat.prime_of_mem_primeFactors hq
          exact (Nat.coprime_primes hp hqpr).mpr (fun h => hpm (h ▸ hq))
        have hd1 : p ∣ ∏ q ∈ n.primeFactors, q := (dvd_mul_right p p).trans hmul
        exact hp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hd1))))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hsqf⟩
  refine hharm.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  unfold selbergG
  refine Finset.sum_le_sum fun r hr => ?_
  obtain ⟨hrI, hr_sqf⟩ := Finset.mem_filter.mp hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  -- Bound `∑_{n ≤ R, rad n = r} 1/n ≤ (1/r) * ∏_{p ∈ r.primeFactors} (∑_{e=0}^R 1/p^e) ≤ 1/φ(r)`
  have hgeom : ∀ p ∈ r.primeFactors,
      ∑ e ∈ Finset.range (R + 1), (1 / ((p : ℝ) ^ e)) ≤ (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
    have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    have h1 : ∑ e ∈ Finset.range (R + 1), (1 / ((p : ℝ) ^ e)) =
        ∑ e ∈ Finset.range (R + 1), ((p : ℝ)⁻¹) ^ e :=
      Finset.sum_congr rfl fun e _ => by rw [one_div, inv_pow]
    rw [h1, geom_sum_eq hinv_lt1.ne]
    have hnum : ((p : ℝ)⁻¹) ^ (R + 1) - 1 ≤ 0 := by
      have : ((p : ℝ)⁻¹) ^ (R + 1) ≤ 1 := pow_le_one₀ (by positivity) hinv_lt1.le
      linarith only [this]
    have hden_neg : (p : ℝ)⁻¹ - 1 < 0 := by linarith only [hinv_lt1]
    have hrew : (((p : ℝ)⁻¹) ^ (R + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
        (1 - ((p : ℝ)⁻¹) ^ (R + 1)) / (1 - (p : ℝ)⁻¹) := by
      rw [← neg_div_neg_eq]; ring
    rw [hrew]
    have hsub : 1 - ((p : ℝ)⁻¹) ^ (R + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ (R + 1) := by positivity
      linarith only [this]
    have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith only [hinv_lt1]
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hpr.one_le
    calc (1 - ((p : ℝ)⁻¹) ^ (R + 1)) / (1 - (p : ℝ)⁻¹)
        ≤ 1 / (1 - (p : ℝ)⁻¹) := div_le_div_of_nonneg_right hsub hden_pos.le
      _ = (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
          rw [hcast]; field_simp [(by linarith only [hp_gt1] : (p : ℝ) ≠ 0),
            (by linarith only [hp_gt1] : (p : ℝ) - 1 ≠ 0)]
  let E := r.primeFactors.pi (fun _ => Finset.range (R + 1))
  have hprod_sum : ∏ p ∈ r.primeFactors, (∑ e ∈ Finset.range (R + 1), (1 / ((p : ℝ) ^ e))) =
      ∑ f ∈ E, ∏ p ∈ r.primeFactors.attach, (1 / ((p.1 : ℝ) ^ (f p.1 p.2))) := by
    rw [Finset.prod_sum]
  have hmap_inj : ∑ n ∈ (Finset.Icc 1 R).filter (fun n => rad n = r), (1 / (n : ℝ)) ≤
      (1 / (r : ℝ)) * ∑ f ∈ E, ∏ p ∈ r.primeFactors.attach, (1 / ((p.1 : ℝ) ^ (f p.1 p.2))) := by
    rw [Finset.mul_sum]
    have hr_pf : ∀ n ∈ (Finset.Icc 1 R).filter (fun n => rad n = r), n.primeFactors = r.primeFactors := by
      intro n hn
      have hrad_eq : rad n = r := (Finset.mem_filter.mp hn).2
      have hsub : n.primeFactors ⊆ primeSetUpTo n := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩, hpr⟩
      rw [← hrad_eq]
      exact (setProd_primeFactors_eq hsub).symm
    refine sum_le_sum_of_inj_map
      (f := fun n (p : ℕ) (_ : p ∈ r.primeFactors) => n.factorization p - 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_range]
      have hnR : n ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpow_le : 2 ^ (n.factorization p) ≤ n := by
        have h1 : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        exact (Nat.pow_le_pow_left hpr.two_le _).trans (Nat.le_of_dvd (by omega) h1)
      have hlt_pow : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      have hn1_pos : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega
      have hn2_pos : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega
      have hpf1 := hr_pf n₁ hn₁
      have hpf2 := hr_pf n₂ hn₂
      apply Nat.eq_of_factorization_eq hn1_pos hn2_pos
      intro p
      by_cases hp : p ∈ r.primeFactors
      · have h1 : n₁.factorization p - 1 = n₂.factorization p - 1 := congrFun (congrFun heq p) hp
        have hv1 : 1 ≤ n₁.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization, hpf1]; exact hp))
        have hv2 : 1 ≤ n₂.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization, hpf2]; exact hp))
        omega
      · have h1 : n₁.factorization p = 0 := by
          by_contra hne; exact hp (hpf1 ▸ (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne))
        have h2 : n₂.factorization p = 0 := by
          by_contra hne; exact hp (hpf2 ▸ (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne))
        rw [h1, h2]
    · intro _ _; positivity
    · intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hpf := hr_pf n hn
      have hrad_eq : rad n = r := (Finset.mem_filter.mp hn).2
      have hn_eq : (n : ℝ) = (r : ℝ) * ∏ p ∈ r.primeFactors.attach, ((p.1 : ℝ) ^ (n.factorization p.1 - 1)) := by
        have hnat : n = r * ∏ p ∈ r.primeFactors.attach, (p.1 ^ (n.factorization p.1 - 1)) := by
          have hfac := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
          unfold Finsupp.prod at hfac
          rw [Nat.support_factorization, hpf] at hfac
          have hr_eq : r = ∏ p ∈ r.primeFactors.attach, p.1 := by
            conv_lhs => rw [← prod_primeFactors_of_squarefree hr_sqf]
            exact (Finset.prod_attach r.primeFactors (fun x : ℕ => x)).symm
          conv_rhs => lhs; rw [hr_eq]
          rw [← Finset.prod_mul_distrib]
          conv_lhs => rw [← hfac]
          rw [← Finset.prod_attach r.primeFactors (fun p => p ^ n.factorization p)]
          refine Finset.prod_congr rfl fun p _ => ?_
          have hv : 1 ≤ n.factorization p.1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by rw [Nat.support_factorization, hpf]; exact p.2))
          rw [← pow_succ', Nat.sub_add_cancel hv]
        conv_lhs => rw [hnat]
        rw [Nat.cast_mul, Nat.cast_prod]
        congr 1
        refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
      rw [hn_eq, one_div, mul_inv, ← Finset.prod_inv_distrib, one_div]
      apply le_of_eq
      congr 1
      refine Finset.prod_congr rfl fun p _ => by rw [one_div]
  have hr_prod : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hr_sqf]
  calc ∑ n ∈ (Finset.Icc 1 R).filter (fun n => rad n = r), (1 / (n : ℝ))
      ≤ (1 / (r : ℝ)) * ∏ p ∈ r.primeFactors, (∑ e ∈ Finset.range (R + 1), (1 / ((p : ℝ) ^ e))) := by
        rwa [← hprod_sum] at hmap_inj
    _ ≤ (1 / (r : ℝ)) * ∏ p ∈ r.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        gcongr with p hp
        exact hgeom p hp
    _ = 1 / (Nat.totient r : ℝ) := by
        rw [Finset.prod_div_distrib, ← hr_prod, totient_of_squarefree hr_sqf, Nat.cast_prod]
        field_simp [hr_pos.ne']

theorem selbergG_pos {R : ℕ} (hR : 1 ≤ R) : 0 < selbergG R := by
  have h1 : (1 : ℕ) ∈ (Finset.Icc 1 R).filter Squarefree :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one⟩
  have hge : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ selbergG R :=
    Finset.single_le_sum (f := fun e => 1 / (Nat.totient e : ℝ)) (fun _ _ => by positivity) h1
  rw [Nat.totient_one, Nat.cast_one, div_one] at hge
  linarith only [hge]

theorem selbergLambda_one {R : ℕ} (hR : 1 ≤ R) : selbergLambda R 1 = 1 := by
  unfold selbergLambda
  have h1 : (1 : ℕ) ∈ (Finset.Icc 1 R).filter Squarefree :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one⟩
  rw [ite_eq_left h1, moebius_apply_one, Nat.totient_one]
  have hfilt : (Finset.Icc 1 (R / 1)).filter (fun k => Squarefree k ∧ Nat.Coprime k 1) =
      (Finset.Icc 1 R).filter Squarefree := by
    ext k; simp [Nat.div_one]
  rw [hfilt]
  change (1 * 1 / (1 * selbergG R)) * selbergG R = 1
  have hG := (selbergG_pos hR).ne'
  field_simp [hG]

/-- Uniform bound `|selbergLambda R d| ≤ 1` for all `d`. -/
theorem abs_selbergLambda_le_one (R d : ℕ) (hR : 1 ≤ R) : |selbergLambda R d| ≤ 1 := by
  unfold selbergLambda
  by_cases hd : d ∈ (Finset.Icc 1 R).filter Squarefree
  · rw [ite_eq_left hd]
    obtain ⟨hdI, hd_sqf⟩ := Finset.mem_filter.mp hd
    have hG_pos := selbergG_pos hR
    have hmu : |(moebius d : ℝ)| ≤ 1 := by
      have : |(moebius d : ℤ)| ≤ 1 := by
        rw [moebius_apply_of_squarefree hd_sqf]
        simp [abs_pow]
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
        (1 / (Nat.totient k : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
    have hprod_pos : 0 < (Nat.totient d : ℝ) * selbergG R :=
      mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp hdI).1)) hG_pos
    have hd_abs : |(d : ℝ)| = (d : ℝ) := abs_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hdI).1)
    rw [abs_mul, abs_div, abs_mul, hd_abs, abs_of_pos hprod_pos, abs_of_nonneg hsum_nn]
    have hprod_le : ((d : ℝ) / (Nat.totient d : ℝ)) *
        (∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
          (1 / (Nat.totient k : ℝ))) ≤ selbergG R := by
      rw [← sum_divisors_inv_totient_of_squarefree hd_sqf, Finset.sum_mul_sum, ← Finset.sum_product']
      unfold selbergG
      refine sum_le_sum_of_inj_map (f := fun tk : ℕ × ℕ => tk.1 * tk.2) ?_ ?_ ?_ ?_
      · intro tk htk
        obtain ⟨ht, hk⟩ := Finset.mem_product.mp htk
        obtain ⟨hkI, hk_sqf, hk_cop⟩ := Finset.mem_filter.mp hk
        have htd : tk.1 ∣ d := Nat.dvd_of_mem_divisors ht
        have ht_pos : 1 ≤ tk.1 := Nat.pos_of_dvd_of_pos htd (Finset.mem_Icc.mp hdI).1
        have hk_pos : 1 ≤ tk.2 := (Finset.mem_Icc.mp hkI).1
        have hcop_tk : tk.1.Coprime tk.2 := (hk_cop.coprime_dvd_right htd).symm
        have hsqf : Squarefree (tk.1 * tk.2) :=
          (Nat.squarefree_mul hcop_tk).mpr ⟨hd_sqf.squarefree_of_dvd htd, hk_sqf⟩
        have hle : tk.1 * tk.2 ≤ R := by
          have ht_le : tk.1 ≤ d := Nat.le_of_dvd (Finset.mem_Icc.mp hdI).1 htd
          have hk_le : tk.2 ≤ R / d := (Finset.mem_Icc.mp hkI).2
          exact (Nat.mul_le_mul ht_le hk_le).trans (Nat.mul_div_le R d)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ht_pos hk_pos, hle⟩, hsqf⟩
      · intro x hx y hy heq
        dsimp only at heq
        obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
        obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
        have hx1d : x.1 ∣ d := Nat.dvd_of_mem_divisors hx1
        have hy1d : y.1 ∣ d := Nat.dvd_of_mem_divisors hy1
        have hx2c : x.2.Coprime d := (Finset.mem_filter.mp hx2).2.2
        have hy2c : y.2.Coprime d := (Finset.mem_filter.mp hy2).2.2
        have hg1 : Nat.gcd (x.1 * x.2) d = x.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel x.1 hx2c, Nat.gcd_eq_left hx1d]
        have hg2 : Nat.gcd (y.1 * y.2) d = y.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel y.1 hy2c, Nat.gcd_eq_left hy1d]
        have hf1 : x.1 = y.1 := by rw [← hg1, ← hg2, heq]
        have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx1d (Finset.mem_Icc.mp hdI).1
        have hf2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (hf1 ▸ heq)
        exact Prod.ext hf1 hf2
      · intro _ _; positivity
      · intro tk htk
        obtain ⟨ht, hk⟩ := Finset.mem_product.mp htk
        have hcop_tk : tk.1.Coprime tk.2 :=
          ((Finset.mem_filter.mp hk).2.2.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)).symm
        rw [Nat.totient_mul hcop_tk, Nat.cast_mul]; ring_nf; exact le_rfl
    have hstep : (d : ℝ) / ((Nat.totient d : ℝ) * selbergG R) *
        (∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
          (1 / (Nat.totient k : ℝ))) ≤ 1 := by
      have hrew : (d : ℝ) / ((Nat.totient d : ℝ) * selbergG R) *
          (∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
            (1 / (Nat.totient k : ℝ))) =
          (((d : ℝ) / (Nat.totient d : ℝ)) *
            (∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
              (1 / (Nat.totient k : ℝ)))) / selbergG R := by ring
      rw [hrew, div_le_one hG_pos]; exact hprod_le
    calc |(moebius d : ℝ)| * (d : ℝ) / ((Nat.totient d : ℝ) * selbergG R) *
            (∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
              (1 / (Nat.totient k : ℝ)))
        = |(moebius d : ℝ)| * ((d : ℝ) / ((Nat.totient d : ℝ) * selbergG R) *
            (∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
              (1 / (Nat.totient k : ℝ)))) := by ring
      _ ≤ 1 * 1 := mul_le_mul hmu hstep (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · rw [ite_eq_right hd, abs_zero]; exact zero_le_one

/-- `selbergWeight R m ≥ 0` always, and `selbergWeight R p = 1` for every prime `p > R`. -/
theorem selbergWeight_nonneg (R m : ℕ) : 0 ≤ selbergWeight R m := sq_nonneg _

theorem selbergWeight_prime_eq_one {R p : ℕ} (hR : 1 ≤ R) (hp : p.Prime) (hgt : R < p) :
    selbergWeight R p = 1 := by
  unfold selbergWeight
  have hfilt : (Finset.Icc 1 R).filter (fun d : ℕ => d ∣ p) = {1} := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd1, hdR⟩, hdp⟩
      rcases (Nat.dvd_prime hp).mp hdp with rfl | rfl
      · rfl
      · omega
    · rintro rfl; exact ⟨⟨le_rfl, hR⟩, one_dvd p⟩
  rw [hfilt, Finset.sum_singleton, selbergLambda_one hR, one_pow]

/-- Exact Selberg diagonalization:
`∑_{d₁, d₂ ∈ Icc 1 R} λ_{d₁} λ_{d₂} / lcm(d₁, d₂) = 1 / selbergG R`. -/
theorem selberg_quadratic_form_eq {R : ℕ} (hR : 1 ≤ R) :
    ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
      selbergLambda R d₁ * selbergLambda R d₂ / (Nat.lcm d₁ d₂ : ℝ) =
    1 / selbergG R := by
  -- Step 1: Verify the Möbius-inverted linear form `∑_{d ≤ R, e ∣ d} λ_d / d = ξ_e`
  let ξ : ℕ → ℝ := fun e =>
    if e ∈ (Finset.Icc 1 R).filter Squarefree then
      (moebius e : ℝ) / ((Nat.totient e : ℝ) * selbergG R)
    else 0
  have hlin : ∀ e ∈ Finset.Icc 1 R,
      ∑ d ∈ (Finset.Icc 1 R).filter (fun d => e ∣ d), selbergLambda R d / (d : ℝ) = ξ e := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hlam_eq : ∀ d ∈ Finset.Icc 1 R,
        selbergLambda R d / (d : ℝ) =
          ∑ k ∈ Finset.Icc 1 (R / d), (moebius k : ℝ) * ξ (d * k) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      unfold selbergLambda
      by_cases hdsqf : Squarefree d
      · have hdm : d ∈ (Finset.Icc 1 R).filter Squarefree := Finset.mem_filter.mpr ⟨hd, hdsqf⟩
        rw [ite_eq_left hdm]
        have hrew : ((moebius d : ℝ) * (d : ℝ) / ((Nat.totient d : ℝ) * selbergG R)) *
            (∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
              (1 / (Nat.totient k : ℝ))) / (d : ℝ) =
            ∑ k ∈ (Finset.Icc 1 (R / d)).filter (fun k => Squarefree k ∧ Nat.Coprime k d),
              (moebius d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient k : ℝ) * selbergG R) := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => by field_simp [hd_pos.ne']
        rw [hrew]
        symm
        rw [← Finset.sum_filter_of_ne (p := fun k => Squarefree k ∧ Nat.Coprime k d)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          obtain ⟨hkI, hk_sqf, hk_cop⟩ := Finset.mem_filter.mp hk
          have hdk_sqf : Squarefree (d * k) := (Nat.squarefree_mul hk_cop.symm).mpr ⟨hdsqf, hk_sqf⟩
          have hdk_le : d * k ≤ R := (Nat.mul_le_mul_left d (Finset.mem_Icc.mp hkI).2).trans (Nat.mul_div_le R d)
          have hdk_mem : d * k ∈ (Finset.Icc 1 R).filter Squarefree :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 (Finset.mem_Icc.mp hkI).1, hdk_le⟩, hdk_sqf⟩
          dsimp only [ξ]
          rw [ite_eq_left hdk_mem, Nat.totient_mul hk_cop.symm, Nat.cast_mul]
          have hmu_mul : (moebius (d * k) : ℤ) = (moebius d : ℤ) * (moebius k : ℤ) :=
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hk_cop.symm
          have hmu_k_sq : (moebius k : ℝ) * (moebius k : ℝ) = 1 := by
            have h1 : (moebius k : ℤ) * (moebius k : ℤ) = 1 := by
              rw [moebius_apply_of_squarefree hk_sqf, ← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
            exact_mod_cast h1
          have hmuR : (moebius (d * k) : ℝ) = (moebius d : ℝ) * (moebius k : ℝ) := by exact_mod_cast hmu_mul
          rw [hmuR, mul_div_assoc', mul_comm (moebius d : ℝ), ← mul_assoc, hmu_k_sq, one_mul]
        · intro k hk hne
          dsimp only [ξ] at hne
          have hdk_mem : d * k ∈ (Finset.Icc 1 R).filter Squarefree := by
            by_contra hnot; rw [ite_eq_right hnot, mul_zero] at hne; exact hne rfl
          have hdk_sqf : Squarefree (d * k) := (Finset.mem_filter.mp hdk_mem).2
          have hcop : d.Coprime k := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hg1
            obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
            have hpp : p * p ∣ d * k := mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left d k)) (hpg.trans (Nat.gcd_dvd_right d k))
            exact hp.not_isUnit (hdk_sqf p hpp)
          exact ⟨hdk_sqf.squarefree_of_dvd (dvd_mul_left k d), hcop.symm⟩
      · have hnot : d ∉ (Finset.Icc 1 R).filter Squarefree := fun h => hdsqf (Finset.mem_filter.mp h).2
        rw [ite_eq_right hnot, zero_div]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp only [ξ]
        have hnot2 : d * k ∉ (Finset.Icc 1 R).filter Squarefree := fun h =>
          hdsqf ((Finset.mem_filter.mp h).2.squarefree_of_dvd (dvd_mul_right d k))
        rw [ite_eq_right hnot2, mul_zero]
    -- Substitute `hlam_eq` and reindex by `t = (d / e) * k ∈ Icc 1 (R / e)`
    have h1 : ∑ d ∈ (Finset.Icc 1 R).filter (fun d => e ∣ d), selbergLambda R d / (d : ℝ) =
        ∑ m ∈ Finset.Icc 1 (R / e), ∑ k ∈ Finset.Icc 1 (R / (e * m)), (moebius k : ℝ) * ξ (e * (m * k)) := by
      have hbij : (Finset.Icc 1 R).filter (fun d => e ∣ d) =
          (Finset.Icc 1 (R / e)).image (fun m => e * m) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hd1, hdR⟩, ⟨m, rfl⟩⟩
          have hm1 : 1 ≤ m := by
            by_contra h; push Not at h
            have hm0 : m = 0 := by omega
            subst hm0; simp at hd1
          exact ⟨m, ⟨hm1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hdR)⟩, rfl⟩
        · rintro ⟨m, ⟨hm1, hmR⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos he1 hm1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hmR⟩, ⟨m, rfl⟩⟩
      rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he1 h)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hem_mem : e * m ∈ Finset.Icc 1 R :=
        Finset.mem_Icc.mpr ⟨Nat.mul_pos he1 (Finset.mem_Icc.mp hm).1,
          by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp (Finset.mem_Icc.mp hm).2⟩
      rw [hlam_eq (e * m) hem_mem]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
    rw [h1]
    -- Group pairs `(m, k)` with `m * k = t ∈ Icc 1 (R / e)`
    have hgroup : ∑ m ∈ Finset.Icc 1 (R / e), ∑ k ∈ Finset.Icc 1 (R / (e * m)),
          (moebius k : ℝ) * ξ (e * (m * k)) =
        ∑ t ∈ Finset.Icc 1 (R / e), (∑ k ∈ t.divisors, (moebius k : ℝ)) * ξ (e * t) := by
      -- Map `(m, k)` to `t = m * k` via `sum_sigma` + `sum_fiberwise_of_maps_to`
      set S := (Finset.Icc 1 (R / e)).sigma (fun m => Finset.Icc 1 (R / (e * m)))
      have hsig : ∑ m ∈ Finset.Icc 1 (R / e), ∑ k ∈ Finset.Icc 1 (R / (e * m)),
            (moebius k : ℝ) * ξ (e * (m * k)) =
          ∑ x ∈ S, (moebius x.2 : ℝ) * ξ (e * (x.1 * x.2)) :=
        (Finset.sum_sigma (Finset.Icc 1 (R / e)) (fun m => Finset.Icc 1 (R / (e * m)))
          (fun x => (moebius x.2 : ℝ) * ξ (e * (x.1 * x.2)))).symm
      rw [hsig]
      have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ Finset.Icc 1 (R / e) := by
        intro x hx
        obtain ⟨hm, hk⟩ := Finset.mem_sigma.mp hx
        have hm1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hm).1
        have hk1 : 1 ≤ x.2 := (Finset.mem_Icc.mp hk).1
        have hle : e * (x.1 * x.2) ≤ R := by
          rw [← mul_assoc]
          exact (Nat.mul_le_mul_left (e * x.1) (Finset.mem_Icc.mp hk).2).trans (Nat.mul_div_le R (e * x.1))
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · intro x hx
        have hprod : x.1 * x.2 = t := (Finset.mem_filter.mp hx).2
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        exact Nat.mem_divisors.mpr ⟨⟨x.1, by rw [mul_comm]; exact hprod.symm⟩, by omega⟩
      · intro x hx y hy heq
        have hxprod : x.1 * x.2 = t := (Finset.mem_filter.mp hx).2
        have hyprod : y.1 * y.2 = t := (Finset.mem_filter.mp hy).2
        have hx2_pos : 0 < x.2 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2).1
        have h1 : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right hx2_pos (by rw [hxprod, ← hyprod, heq])
        cases x; cases y; simp only at h1 heq; subst h1; subst heq; rfl
      · intro k hk
        have hkt : k ∣ t := Nat.dvd_of_mem_divisors hk
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have htR : t ≤ R / e := (Finset.mem_Icc.mp ht).2
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkt ht1
        have hm1 : 1 ≤ t / k := Nat.div_pos (Nat.le_of_dvd ht1 hkt) hk1
        have hmR : t / k ≤ R / e := (Nat.div_le_self t k).trans htR
        have hkR : k ≤ R / (e * (t / k)) := by
          refine (Nat.le_div_iff_mul_le (Nat.mul_pos he1 hm1)).mpr ?_
          have : k * (e * (t / k)) = e * t := by
            calc k * (e * (t / k)) = e * (t / k * k) := by ring
              _ = e * t := by rw [Nat.div_mul_cancel hkt]
          rw [this, mul_comm]; exact (Nat.le_div_iff_mul_le he1).mp htR
        refine ⟨⟨t / k, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨hm1, hmR⟩, Finset.mem_Icc.mpr ⟨hk1, hkR⟩⟩,
          Nat.div_mul_cancel hkt⟩, rfl⟩
      · intro x hx
        have hprod : x.1 * x.2 = t := (Finset.mem_filter.mp hx).2
        rw [hprod]
    rw [hgroup]
    have hmob : ∀ t : ℕ, 1 ≤ t → ∑ k ∈ t.divisors, (moebius k : ℝ) = if t = 1 then 1 else 0 := by
      intro t ht1
      have h1 := congrArg (fun f : ArithmeticFunction ℤ => f t) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
      have h2 : ∑ x ∈ t.divisorsAntidiagonal, (moebius x.1 : ℤ) * ((zeta : ArithmeticFunction ℤ) x.2) =
          ∑ k ∈ t.divisors, (moebius k : ℤ) := by
        rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℤ) * ((zeta : ArithmeticFunction ℤ) b))]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hdiv_pos : 0 < t / k :=
          Nat.div_pos (Nat.le_of_dvd ht1 (Nat.dvd_of_mem_divisors hk))
            (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hk) ht1)
        simp [ArithmeticFunction.zeta_apply, hdiv_pos.ne']
      rw [h2] at h1
      have hcast : (∑ k ∈ t.divisors, (moebius k : ℝ)) = ((∑ k ∈ t.divisors, (moebius k : ℤ) : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast, h1]; split_ifs <;> simp
    have h1_mem : 1 ∈ Finset.Icc 1 (R / e) :=
      Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le he1).mpr (by simpa using (Finset.mem_Icc.mp he).2)⟩
    rw [Finset.sum_eq_single 1]
    · rw [hmob 1 le_rfl, ite_eq_left rfl, one_mul, mul_one]
    · intro t ht ht1
      rw [hmob t (Finset.mem_Icc.mp ht).1, ite_eq_right ht1, zero_mul]
    · intro h; exact absurd h1_mem h
  -- Step 2: Expand `1 / lcm(d₁, d₂) = (∑_{e ∣ gcd(d₁, d₂)} φ(e)) / (d₁ * d₂)`
  have hexpand : ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        selbergLambda R d₁ * selbergLambda R d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ e ∈ Finset.Icc 1 R, (Nat.totient e : ℝ) *
        (∑ d ∈ (Finset.Icc 1 R).filter (fun d => e ∣ d), selbergLambda R d / (d : ℝ)) ^ 2 := by
    have hterm : ∀ d₁ ∈ Finset.Icc 1 R, ∀ d₂ ∈ Finset.Icc 1 R,
        selbergLambda R d₁ * selbergLambda R d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ e ∈ Finset.Icc 1 R,
          if e ∣ d₁ ∧ e ∣ d₂ then
            (Nat.totient e : ℝ) * (selbergLambda R d₁ / (d₁ : ℝ)) * (selbergLambda R d₂ / (d₂ : ℝ))
          else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp hd₁).1
      have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp hd₂).1
      have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
      have hfilt : (Finset.Icc 1 R).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext e; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨Nat.dvd_gcd h1 h2, hgcd_pos.ne'⟩
        · rintro ⟨heg, _⟩
          have h1 := heg.trans (Nat.gcd_dvd_left d₁ d₂)
          have h2 := heg.trans (Nat.gcd_dvd_right d₁ d₂)
          exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hd1_pos, (Nat.le_of_dvd hd1_pos h1).trans (Finset.mem_Icc.mp hd₁).2⟩, h1, h2⟩
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← Finset.sum_mul]
      have htot : (∑ e ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient e : ℝ)) = (Nat.gcd d₁ d₂ : ℝ) := by
        exact_mod_cast Nat.sum_totient (Nat.gcd d₁ d₂)
      rw [htot]
      have hgl : ((Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ)) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have hlcm_pos : (0 : ℝ) < (Nat.lcm d₁ d₂ : ℝ) := Nat.cast_pos.mpr (Nat.lcm_pos hd1_pos hd2_pos)
      have hd1R : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd1_pos
      have hd2R : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr hd2_pos
      field_simp [hlcm_pos.ne', hd1R.ne', hd2R.ne']
      linear_combination selbergLambda R d₁ * selbergLambda R d₂ * hgl.symm
    calc ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
            selbergLambda R d₁ * selbergLambda R d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (Nat.totient e : ℝ) * (selbergLambda R d₁ / (d₁ : ℝ)) * (selbergLambda R d₂ / (d₂ : ℝ))
            else 0 :=
          Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
      _ = ∑ d₁ ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (Nat.totient e : ℝ) * (selbergLambda R d₁ / (d₁ : ℝ)) * (selbergLambda R d₂ / (d₂ : ℝ))
            else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e ∈ Finset.Icc 1 R, ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (Nat.totient e : ℝ) * (selbergLambda R d₁ / (d₁ : ℝ)) * (selbergLambda R d₂ / (d₂ : ℝ))
            else 0 := Finset.sum_comm
      _ = ∑ e ∈ Finset.Icc 1 R, (Nat.totient e : ℝ) *
            (∑ d ∈ (Finset.Icc 1 R).filter (fun d => e ∣ d), selbergLambda R d / (d : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          have h1 : ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
              (if e ∣ d₁ ∧ e ∣ d₂ then
                (Nat.totient e : ℝ) * (selbergLambda R d₁ / (d₁ : ℝ)) * (selbergLambda R d₂ / (d₂ : ℝ))
              else 0) =
              ∑ d₁ ∈ (Finset.Icc 1 R).filter (fun d => e ∣ d),
                ∑ d₂ ∈ (Finset.Icc 1 R).filter (fun d => e ∣ d),
                  (Nat.totient e : ℝ) * (selbergLambda R d₁ / (d₁ : ℝ)) * (selbergLambda R d₂ / (d₂ : ℝ)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.sum_filter]
            by_cases h1 : e ∣ d₁
            · rw [ite_eq_left h1]
              refine Finset.sum_congr rfl fun d₂ _ => by
                by_cases h2 : e ∣ d₂ <;> simp [h1, h2]
            · rw [ite_eq_right h1]
              refine Finset.sum_eq_zero fun d₂ _ => by simp [h1]
          rw [h1]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => by ring
  rw [hexpand]
  calc ∑ e ∈ Finset.Icc 1 R, (Nat.totient e : ℝ) *
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => e ∣ d), selbergLambda R d / (d : ℝ)) ^ 2
      = ∑ e ∈ Finset.Icc 1 R, (Nat.totient e : ℝ) * (ξ e) ^ 2 :=
        Finset.sum_congr rfl fun e he => by rw [hlin e he]
    _ = ∑ e ∈ (Finset.Icc 1 R).filter Squarefree,
          (1 / (Nat.totient e : ℝ)) / (selbergG R) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        dsimp only [ξ]
        by_cases hsq : Squarefree e
        · have hem : e ∈ (Finset.Icc 1 R).filter Squarefree := Finset.mem_filter.mpr ⟨he, hsq⟩
          rw [ite_eq_left hsq, ite_eq_left hem]
          have hmu2 : (moebius e : ℝ) ^ 2 = 1 := by
            have h1 : (moebius e : ℤ) ^ 2 = 1 := by
              rw [moebius_apply_of_squarefree hsq, ← pow_mul, mul_comm, pow_mul]; norm_num
            exact_mod_cast h1
          have hphi_pos : (0 : ℝ) < (Nat.totient e : ℝ) :=
            Nat.cast_pos.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp he).1)
          have hG_pos := selbergG_pos hR
          rw [div_pow, hmu2, mul_pow]
          field_simp [hphi_pos.ne', hG_pos.ne']
        · have hem : e ∉ (Finset.Icc 1 R).filter Squarefree := fun h => hsq (Finset.mem_filter.mp h).2
          rw [ite_eq_right hsq, ite_eq_right hem]; simp
    _ = selbergG R / (selbergG R) ^ 2 := by rw [← Finset.sum_div]; rfl
    _ = 1 / selbergG R := by
        have hG := (selbergG_pos hR).ne'
        field_simp [hG]

/-- Summed Selberg upper sieve bound:
`∑_{m ∈ Icc 1 M} selbergWeight R m ≤ M / Real.log (R + 1) + R^2` for `1 ≤ R`. -/
theorem selbergWeight_sum_le (R M : ℕ) (hR : 1 ≤ R) :
    ∑ m ∈ Finset.Icc 1 M, selbergWeight R m ≤
      (M : ℝ) / Real.log ((R + 1 : ℕ) : ℝ) + ((R : ℝ) ^ 2) := by
  have hswap : ∑ m ∈ Finset.Icc 1 M, selbergWeight R m =
      ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        selbergLambda R d₁ * selbergLambda R d₂ *
          (((Finset.Icc 1 M).filter (fun m : ℕ => Nat.lcm d₁ d₂ ∣ m)).card : ℝ) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, selbergWeight R m =
        ∑ m ∈ Finset.Icc 1 M, ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
          if Nat.lcm d₁ d₂ ∣ m then selbergLambda R d₁ * selbergLambda R d₂ else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold selbergWeight
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ m
      · rw [ite_eq_left h1]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ m
        · rw [ite_eq_left h2, ite_eq_left (Nat.lcm_dvd h1 h2)]
        · rw [ite_eq_right h2, ite_eq_right (fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h))]
      · rw [ite_eq_right h1]
        symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        rw [ite_eq_right (fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h))]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  have hcard_eq : ∀ d₁ ∈ Finset.Icc 1 R, ∀ d₂ ∈ Finset.Icc 1 R,
      |(((Finset.Icc 1 M).filter (fun m : ℕ => Nat.lcm d₁ d₂ ∣ m)).card : ℝ) -
        (M : ℝ) / (Nat.lcm d₁ d₂ : ℝ)| ≤ 1 := by
    intro d₁ hd₁ d₂ hd₂
    have hl_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.lcm_pos (Finset.mem_Icc.mp hd₁).1 (Finset.mem_Icc.mp hd₂).1
    have hfilt : (Finset.Icc 1 M).filter (fun m : ℕ => Nat.lcm d₁ d₂ ∣ m) =
        (Finset.Icc 1 (M / Nat.lcm d₁ d₂)).image (fun q => Nat.lcm d₁ d₂ * q) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, ⟨q, rfl⟩⟩
        have hq1 : 1 ≤ q := by
          by_contra h; push Not at h
          have hq0 : q = 0 := by omega
          subst hq0; simp at hm1
        exact ⟨q, ⟨hq1, (Nat.le_div_iff_mul_le hl_pos).mpr (by rw [mul_comm]; exact hmM)⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hl_pos hq1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hl_pos).mp hqle⟩, ⟨q, rfl⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)), Nat.card_Icc]
    rw [Nat.add_sub_cancel (M / Nat.lcm d₁ d₂) 1]
    have hlo : ((M / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ (M : ℝ) / (Nat.lcm d₁ d₂ : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hl_pos)]; exact_mod_cast Nat.div_mul_le_self M (Nat.lcm d₁ d₂)
    have hhi : (M : ℝ) / (Nat.lcm d₁ d₂ : ℝ) < ((M / Nat.lcm d₁ d₂ : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by exact_mod_cast hl_pos)]
      have h1 : M < Nat.lcm d₁ d₂ * (M / Nat.lcm d₁ d₂ + 1) := Nat.lt_mul_div_succ M hl_pos
      have h2 : (M : ℝ) < (Nat.lcm d₁ d₂ : ℝ) * (((M / Nat.lcm d₁ d₂ : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith only [h2]
    rw [abs_le]; constructor <;> linarith only [hlo, hhi]
  have hsplit : (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        selbergLambda R d₁ * selbergLambda R d₂ *
          (((Finset.Icc 1 M).filter (fun m : ℕ => Nat.lcm d₁ d₂ ∣ m)).card : ℝ)) =
      (M : ℝ) * (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        selbergLambda R d₁ * selbergLambda R d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
      (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        selbergLambda R d₁ * selbergLambda R d₂ *
          ((((Finset.Icc 1 M).filter (fun m : ℕ => Nat.lcm d₁ d₂ ∣ m)).card : ℝ) -
            (M : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => by ring
  rw [hsplit, selberg_quadratic_form_eq hR]
  have hmain : (M : ℝ) * (1 / selbergG R) ≤ (M : ℝ) / Real.log ((R + 1 : ℕ) : ℝ) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg M)
      (Real.log_pos (by exact_mod_cast (show 1 < R + 1 by omega)))
      (selbergG_ge_log R hR)
  have herr : (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        selbergLambda R d₁ * selbergLambda R d₂ *
          ((((Finset.Icc 1 M).filter (fun m : ℕ => Nat.lcm d₁ d₂ ∣ m)).card : ℝ) -
            (M : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) ≤ (R : ℝ) ^ 2 := by
    calc _ ≤ ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul]
          have h1 := abs_selbergLambda_le_one R d₁ hR
          have h2 := abs_selbergLambda_le_one R d₂ hR
          have h3 := hcard_eq d₁ hd₁ d₂ hd₂
          have h12 : |selbergLambda R d₁| * |selbergLambda R d₂| ≤ 1 := by
            have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one; linarith only [this]
          have := mul_le_mul h12 h3 (abs_nonneg _) zero_le_one
          linarith only [this]
      _ = (R : ℝ) ^ 2 := by
          simp [Nat.card_Icc, sq]
  linarith only [hmain, herr]


end
end MaynardPascadi.Part1Fund
