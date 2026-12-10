import Mathlib

/- Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.Base.
Source SHA256 8f1f293b11684ac8a3354fd64a66ee3e108e4a705f265a5daedff74d10e5644e; Git blob f365c034f404f60e89afa08bb88f910eeb8b615c.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! B-Min-5 (bad-state removal), part Base: reference lemmas and definitions.

Forked from Conjectures.Goldbach.ChowlaHadicBadStateRemoval (origin/main 4e849daa5, verified).
Changes: the dyadic marks `2^j L^(ε/8)` are replaced by abstract scales `Λ j` (see `MH`),
the exponent `1/100` by `δ`, the fiber exponent `1/10000` by `c₀`. -/

namespace KcThm26.BadB

open scoped BigOperators

/-! Region Ref -/

lemma one_lt_log_of_four_le {H : ℕ} (hH : 4 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have hHreal : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma rpow_le_const_mul_exp {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x ^ p ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x + 1 := by
  by_cases hx1 : x ≤ 1
  · have hle1 : x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp
    have hnonneg : 0 ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x := by positivity
    linarith
  · push Not at hx1
    set m : ℕ := Nat.ceil p
    have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
    have h1 : x ^ p ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hpm
    rw [Real.rpow_natCast] at h1
    have h2 : x ^ m / (m.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have h3 : x ^ m ≤ (m.factorial : ℝ) * Real.exp x := by
      rwa [div_le_iff₀ hfac, mul_comm] at h2
    linarith

lemma exists_rpow_le_exp_rpow {α P : ℝ} (hα : 0 < α) (hP : 0 ≤ P) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, L ^ P ≤ Real.exp (L ^ α) := by
  let Q : ℝ := P / α + 1
  have hQ0 : 0 ≤ Q := by simp only [Q]; positivity
  let M : ℝ := ((Nat.ceil Q).factorial : ℝ) + 1
  have hMpos : 0 < M := by simp only [M]; positivity
  refine ⟨max 1 (M ^ (1 / α)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hLpos α
  have hLα_ge : M ≤ L ^ α := by
    have h1 : M ^ (1 / α) ≤ L := le_trans (le_max_right _ _) hL
    have h2 : (M ^ (1 / α)) ^ α ≤ L ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
    rwa [← Real.rpow_mul hMpos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (L ^ α) := Real.one_le_exp hLα_pos.le
  have hfac := rpow_le_const_mul_exp (x := L ^ α) (p := Q) hLα_pos.le hQ0
  have hmul : (L ^ α) ^ Q = L ^ P * L ^ α := by
    rw [← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
    congr 1
    simp only [Q]
    field_simp [hα.ne']
  have hstep : M * L ^ P ≤ M * Real.exp (L ^ α) := by
    calc
      M * L ^ P ≤ L ^ α * L ^ P := mul_le_mul_of_nonneg_right hLα_ge (Real.rpow_pos_of_pos hLpos P).le
      _ = (L ^ α) ^ Q := by rw [hmul, mul_comm]
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 := hfac
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 * Real.exp (L ^ α) := by linarith
      _ = M * Real.exp (L ^ α) := by simp only [M]; ring
  exact le_of_mul_le_mul_left hstep hMpos

lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hid⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Abstract mark data, replacing the dyadic marks `2^j L^(ε/8)` of the source: the scales
`Λ j` are at least `T ≥ 40`, grow by a factor `≥ 7`, and `∑_{j ∈ Jp} 2 Λ j ≤ K ≤ log H`. -/
def MH (H k : ℕ) (Λ : ℕ → ℝ) (Jp : Finset ℕ) (T K : ℝ) : Prop :=
  Jp.card = k ∧ 40 ≤ T ∧ (∀ j, T ≤ Λ j) ∧ (∀ j, 7 * Λ j ≤ Λ (j + 1)) ∧
    ∑ j ∈ Jp, 2 * Λ j ≤ K ∧ K ≤ Real.log (H : ℝ) ∧
    2 * Real.log (H : ℝ) * Real.exp (-T) ≤ 1 / 120

lemma MH.card {H k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MH H k Λ Jp T K) :
    Jp.card = k := h.1

lemma MH.T40 {H k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MH H k Λ Jp T K) :
    40 ≤ T := h.2.1

lemma MH.lo {H k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MH H k Λ Jp T K) :
    ∀ j, T ≤ Λ j := h.2.2.1

lemma MH.sum {H k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MH H k Λ Jp T K) :
    ∑ j ∈ Jp, 2 * Λ j ≤ K := h.2.2.2.2.1

lemma MH.KL {H k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MH H k Λ Jp T K) :
    K ≤ Real.log (H : ℝ) := h.2.2.2.2.2.1

lemma MH.sub {H k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MH H k Λ Jp T K) :
    2 * Real.log (H : ℝ) * Real.exp (-T) ≤ 1 / 120 := h.2.2.2.2.2.2

lemma MH.sp7 {H k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MH H k Λ Jp T K)
    {j₁ j₂ : ℕ} (hlt : j₁ < j₂) : 7 * Λ j₁ ≤ Λ j₂ := by
  induction j₂ with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
    · have hm := ih h1
      have h0 : 0 ≤ Λ m := by linarith [h.lo m, h.T40]
      linarith [h.2.2.2.1 m]
    · subst h1; exact h.2.2.2.1 j₁

lemma MH.sp2 {H k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MH H k Λ Jp T K) :
    ∀ j₁ j₂ : ℕ, j₁ < j₂ → 2 * Λ j₁ ≤ Λ j₂ := by
  intro j₁ j₂ hlt
  have := h.sp7 hlt
  have h0 : 0 ≤ Λ j₁ := by linarith [h.lo j₁, h.T40]
  linarith

lemma MH.le_K {H k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MH H k Λ Jp T K)
    {j : ℕ} (hj : j ∈ Jp) : 2 * Λ j ≤ K := by
  refine le_trans ?_ h.sum
  exact Finset.single_le_sum (f := fun j => 2 * Λ j)
    (fun i _ => by have := h.lo i; have := h.T40; linarith) hj

lemma inInt_disjoint {Λ : ℕ → ℝ} (hΛ2 : ∀ j₁ j₂ : ℕ, j₁ < j₂ → 2 * Λ j₁ ≤ Λ j₂)
    {j₁ j₂ p : ℕ} (hne : j₁ ≠ j₂)
    (h1 : Real.exp (Λ j₁) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Λ j₁))
    (h2 : Real.exp (Λ j₂) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Λ j₂)) :
    False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hexp : Real.exp (2 * Λ j₁) ≤ Real.exp (Λ j₂) := Real.exp_le_exp.mpr (hΛ2 _ _ hlt)
    linarith [h1.2, h2.1, hexp]
  · have hexp : Real.exp (2 * Λ j₂) ≤ Real.exp (Λ j₁) := Real.exp_le_exp.mpr (hΛ2 _ _ hgt)
    linarith [h2.2, h1.1, hexp]
lemma squarefree_prod_distinct_primes {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hprime : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) ∧
      (∏ i ∈ s, f i).primeFactors = s.image f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) := hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := prime_dvd_finset_prod hpa hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_⟩
    rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
    ext x; simp

lemma activeProd_props {H k : ℕ} {Λ : ℕ → ℝ} {T K : ℝ} (hH : 4 ≤ H)
    (hk : 1 ≤ k) {Jp : Finset ℕ} (hMH : MH H k Λ Jp T K) {a : ℕ} :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    (∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j) →
    Squarefree a ∧
      Nat.Coprime a H ∧
      (∀ p : ℕ, p.Prime → p ∣ a → ∃ j ∈ Jp, inInt j p) ∧
      Real.exp T < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp K := by
  classical
  intro L inInt ⟨f, hf, ha_eq⟩
  have hJp_card := hMH.card
  have hΛ2 := hMH.sp2
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    by_contra hne
    have h1 := hf j₁ hj₁
    have h2 := hf j₂ hj₂
    rw [hfeq] at h1
    exact inInt_disjoint hΛ2 hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes Jp f (fun j hj => (hf j hj).1) hinj
  rw [← ha_eq] at hsq hpf
  have ha0 : a ≠ 0 := hsq.ne_zero
  have hcopH : Nat.Coprime a H := by
    rw [ha_eq]
    exact Nat.Coprime.prod_left fun j hj => (hf j hj).1.coprime_iff_not_dvd.mpr (hf j hj).2.1
  refine ⟨hsq, hcopH, ?_, ?_, ?_⟩
  · intro p hp hpa
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    rw [hpf] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
    exact ⟨j, hj, hf j hj⟩
  · have hne : Jp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j₀, hj₀⟩
    have hfj₀ : Real.exp T < (f j₀ : ℝ) := by
      have h1 := (hf j₀ hj₀).2.2.1
      have hexp : Real.exp T ≤ Real.exp (Λ j₀) := Real.exp_le_exp.mpr (hMH.lo j₀)
      linarith
    have hle_a : f j₀ ≤ a := by
      rw [ha_eq]
      exact Nat.le_of_dvd (Finset.prod_pos fun j hj => (hf j hj).1.pos)
        (Finset.dvd_prod_of_mem f hj₀)
    have hle_r : (f j₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle_a
    linarith
  · have hprod_le : (a : ℝ) ≤ Real.exp (∑ j ∈ Jp, 2 * Λ j) := by
      rw [ha_eq, Nat.cast_prod]
      calc
        ∏ j ∈ Jp, (f j : ℝ)
            ≤ ∏ j ∈ Jp, Real.exp (2 * Λ j) :=
              prod_le_prod_nonneg (fun _ _ => by positivity) (fun j hj => (hf j hj).2.2.2)
        _ = Real.exp (∑ j ∈ Jp, 2 * Λ j) := (Real.exp_sum _ _).symm
    exact le_trans hprod_le (Real.exp_le_exp.mpr hMH.sum)
open Classical in
lemma sum_inv_primes_dyadic_le {x : ℝ} (hx : 4 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      (2 * Real.log 4) / Real.log x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hsum :
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
          Real.log (p : ℝ) / (x * Real.log x) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hpf := (Finset.mem_filter.mp hp).2
    have hpx : x ≤ (p : ℝ) := hpf.2
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp : Real.log x ≤ Real.log (p : ℝ) := Real.log_le_log hxpos hpx
    rw [div_le_div_iff₀ hppos (mul_pos hxpos hlogx)]
    nlinarith
  have hsub :
      (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)) ⊆
        (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hI).2⟩, hpr⟩
  have htheta :
      ∑ p ∈ (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta (2 * x) :=
    (Chebyshev.theta_eq_sum_Icc (2 * x)).symm
  have hle_theta :
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ) ≤
        Real.log 4 * (2 * x) := by
    calc
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      _ = Chebyshev.theta (2 * x) := htheta
      _ ≤ Real.log 4 * (2 * x) := Chebyshev.theta_le_log4_mul_x (by linarith)
  calc
    ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ (∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ)) /
            (x * Real.log x) := by
          simpa [Finset.sum_div] using hsum
    _ ≤ (Real.log 4 * (2 * x)) / (x * Real.log x) :=
          div_le_div_of_nonneg_right hle_theta (by positivity)
    _ = (2 * Real.log 4) / Real.log x := by field_simp [hxpos.ne', hlogx.ne']

lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    exact le_trans hunion (add_le_add le_rfl ih)

open Classical in
lemma sum_inv_primes_exp_interval_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ 6 := by
  set m : ℕ := ⌊T / Real.log 2⌋₊ + 1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  let piece := fun r : ℕ =>
    (Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ r * Real.exp T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (2 : ℝ) ^ r * Real.exp T ≤ (p : ℝ))
  have hcov :
      (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) ⊆
        (Finset.range m).biUnion piece := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hratio_gt : 1 < (p : ℝ) / Real.exp T := (one_lt_div (Real.exp_pos T)).mpr hgt
    have hlog_nonneg : 0 ≤ Real.log ((p : ℝ) / Real.exp T) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hratio_gt.le) hlog2.le
    set r : ℕ := ⌊Real.log ((p : ℝ) / Real.exp T) / Real.log 2⌋₊
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hr_lt : r < m := by
      have hlog_le : Real.log ((p : ℝ) / Real.exp T) ≤ T := by
        rw [Real.log_div hp_pos.ne' (Real.exp_pos T).ne', Real.log_exp]
        have h1 : Real.log (p : ℝ) ≤ 2 * T := by
          rw [Real.log_le_iff_le_exp hp_pos]; exact hp_le
        linarith
      have hdiv_le : Real.log ((p : ℝ) / Real.exp T) / Real.log 2 ≤ T / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_le hlog2.le
      have hfl : r ≤ ⌊T / Real.log 2⌋₊ := Nat.floor_mono hdiv_le
      omega
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    have hr_le : (r : ℝ) * Real.log 2 ≤ Real.log ((p : ℝ) / Real.exp T) :=
      (le_div_iff₀ hlog2).mp (Nat.floor_le hlog_nonneg)
    have hr_gt : Real.log ((p : ℝ) / Real.exp T) < ((r : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
    have h2r_le : (2 : ℝ) ^ r ≤ (p : ℝ) / Real.exp T := by
      calc (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp (Real.log ((p : ℝ) / Real.exp T)) := Real.exp_le_exp.mpr hr_le
        _ = (p : ℝ) / Real.exp T := Real.exp_log (by linarith)
    have h2r_lt : (p : ℝ) / Real.exp T < 2 * (2 : ℝ) ^ r := by
      have h1 : (p : ℝ) / Real.exp T < Real.exp (((r : ℝ) + 1) * Real.log 2) := by
        rw [← Real.exp_log (by linarith : 0 < (p : ℝ) / Real.exp T)]
        exact Real.exp_lt_exp.mpr hr_gt
      have h2 : Real.exp (((r : ℝ) + 1) * Real.log 2) = 2 * (2 : ℝ) ^ r := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm (r : ℝ),
          Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_comm]
      linarith
    have hlow : (2 : ℝ) ^ r * Real.exp T ≤ (p : ℝ) := (le_div_iff₀ (Real.exp_pos T)).mp h2r_le
    have hhi : (p : ℝ) ≤ 2 * ((2 : ℝ) ^ r * Real.exp T) := by
      have := (div_lt_iff₀ (Real.exp_pos T)).mp h2r_lt
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hlow⟩
    exact Nat.le_floor hhi
  have hexp4 : (4 : ℝ) ≤ Real.exp T := by
    have h1 : T + 1 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    linarith
  have hpiece_bd : ∀ r ∈ Finset.range m,
      ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) ≤ (2 * Real.log 4) / T := by
    intro r _
    have hx4 : (4 : ℝ) ≤ (2 : ℝ) ^ r * Real.exp T := by
      have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    have hlogx : T ≤ Real.log ((2 : ℝ) ^ r * Real.exp T) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos T).ne', Real.log_exp]
      have : 0 ≤ Real.log ((2 : ℝ) ^ r) := Real.log_nonneg (one_le_pow₀ (by norm_num))
      linarith
    exact (sum_inv_primes_dyadic_le hx4).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hlogx)
  have hm_le : (m : ℝ) ≤ T / Real.log 2 + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ T) hlog2.le)]
  calc
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range m).biUnion piece, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ r ∈ Finset.range m, ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) :=
          sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _r ∈ Finset.range m, (2 * Real.log 4) / T := Finset.sum_le_sum hpiece_bd
    _ = (m : ℝ) * ((2 * Real.log 4) / T) := by simp
    _ ≤ (T / Real.log 2 + 1) * ((2 * Real.log 4) / T) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = 4 + (4 * Real.log 2) / T := by
          rw [hlog4]; field_simp [hlog2.ne', (by linarith : T ≠ 0)]; ring
    _ ≤ 6 := by
          have h1 : (4 * Real.log 2) / T ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          linarith

open Classical in
lemma sum_inv_primes_quad_ge {x : ℝ} (hx : (10 : ℝ) ^ 16 ≤ x) :
    (1 : ℝ) / (4 * Real.log (4 * x)) ≤
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
  have hxpos : (0 : ℝ) < x := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 16 by norm_num]
  have hx16 : (10 : ℝ) ^ 16 ≤ x := hx
  have hlog2_ge : (6 : ℝ) / 10 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  set N : ℕ := ⌊4 * x⌋₊
  have hN_ge : 4 * x - 1 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one (4 * x)]
  have hN_le : (N : ℝ) ≤ 4 * x := Nat.floor_le (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (10 : ℝ) ^ 16 ≤ x := hx
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 16 by norm_num]
  have hsqrtN : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt x := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt hN_le
      _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
      _ = 2 * Real.sqrt x := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge : (10 : ℝ) ^ 8 ≤ Real.sqrt x := by
    have h1 : ((10 : ℝ) ^ 8) ^ 2 ≤ x := by norm_num at hx16 ⊢; linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 8)] using Real.sqrt_le_sqrt h1
  have hq_ge : (10 : ℝ) ^ 4 ≤ Real.sqrt (Real.sqrt x) := by
    have h1 : ((10 : ℝ) ^ 4) ^ 2 ≤ Real.sqrt x := by norm_num at hsqrt_ge ⊢; linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 4)] using Real.sqrt_le_sqrt h1
  have hlog4x : Real.log (4 * x) ≤ 8 * Real.sqrt (Real.sqrt x) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 4 * x) ((1 : ℝ) / 4))
    rw [Real.log_rpow (by linarith : 0 < 4 * x)] at h1
    have hpow4 : (4 * x) ^ ((1 : ℝ) / 4) ≤ 2 * Real.sqrt (Real.sqrt x) := by
      have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        have h4a : (4 : ℝ) ≤ 2 ^ 4 := by norm_num
        have h4b : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) h4a (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h4b
        norm_num at h4b; exact h4b
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      have hxx : x ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt x) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
      rw [hxx]
      exact mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
    linarith
  have hlogN_le : Real.log (N : ℝ) ≤ 8 * Real.sqrt (Real.sqrt x) :=
    (Real.log_le_log hN_pos hN_le).trans hlog4x
  have hlogNp1_le : Real.log ((N : ℝ) + 1) ≤ 8 * Real.sqrt (Real.sqrt x) + 1 := by
    have h1 : (N : ℝ) + 1 ≤ 2 * (4 * x) := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 16 by norm_num]
    calc Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (4 * x)) := Real.log_le_log (by linarith) h1
      _ = Real.log 2 + Real.log (4 * x) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 1 + 8 * Real.sqrt (Real.sqrt x) := by linarith
      _ = 8 * Real.sqrt (Real.sqrt x) + 1 := by ring
  have hsqrt_prod : 32 * Real.sqrt x * Real.sqrt (Real.sqrt x) ≤ x / 100 := by
    have hsq1 : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
      Real.mul_self_sqrt (Real.sqrt_nonneg x)
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    have h3200 : (3200 : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
      have : (3200 : ℝ) ≤ (10 : ℝ) ^ 4 := by norm_num
      linarith
    have h1 : (3200 : ℝ) * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
      conv_rhs => rw [← hsq1]
      exact mul_le_mul_of_nonneg_right h3200 (Real.sqrt_nonneg _)
    have h2 : (3200 : ℝ) * Real.sqrt x * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x * Real.sqrt x := by
      calc (3200 : ℝ) * Real.sqrt x * Real.sqrt (Real.sqrt x)
          = Real.sqrt x * ((3200 : ℝ) * Real.sqrt (Real.sqrt x)) := by ring
        _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    rw [hsq2] at h2
    linarith
  have htheta_diff : x ≤ Chebyshev.theta (4 * x) - Chebyshev.theta x := by
    have hge := Chebyshev.theta_ge N
    rw [← Chebyshev.theta_eq_theta_coe_floor (4 * x)] at hge
    have hle := Chebyshev.theta_le_log4_mul_x hxpos.le
    rw [hlog4] at hle
    have h2s : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        32 * Real.sqrt x * Real.sqrt (Real.sqrt x) := by
      have hnn2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
        linarith)
      calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
          ≤ 2 * (2 * Real.sqrt x) * (8 * Real.sqrt (Real.sqrt x)) :=
            mul_le_mul (by linarith) hlogN_le hnn2 (by positivity)
        _ = 32 * Real.sqrt x * Real.sqrt (Real.sqrt x) := by ring
    have hsmall : 8 * Real.sqrt (Real.sqrt x) + 1 ≤ x / 100 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt x := by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
        linarith
      nlinarith [hsqrt_prod, Real.sqrt_nonneg (Real.sqrt x)]
    have h1x : (1 : ℝ) ≤ x / 100 := by
      have : (100 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
      linarith
    nlinarith [hge, hle, hN_ge, hlog2_ge, hlog2_le, h2s, hsqrt_prod, hlogNp1_le, hsmall, h1x]
  have hdiff_eq : Chebyshev.theta (4 * x) - Chebyshev.theta x =
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc (4 * x), Chebyshev.theta_eq_sum_Icc x]
    have h0a : Finset.Icc 0 ⌊4 * x⌋₊ = insert 0 (Finset.Icc 1 ⌊4 * x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0b : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0a, h0b, Finset.filter_insert, Finset.filter_insert]
    simp only [Nat.not_prime_zero, ↓reduceIte]
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊4 * x⌋₊).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
        le_trans (Finset.mem_Icc.mp hI).2 (Nat.floor_mono (by linarith))⟩, hpr⟩
    rw [← Finset.sum_sdiff hsub]
    have hsdiff : (Finset.Icc 1 ⌊4 * x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
        (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, not_and]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hnot⟩
        refine ⟨⟨h1, h2⟩, hpr, ?_⟩
        by_contra hle
        push Not at hle
        exact hnot ⟨h1, Nat.le_floor hle⟩ hpr
      · rintro ⟨⟨h1, h2⟩, hpr, hgt⟩
        refine ⟨⟨⟨h1, h2⟩, hpr⟩, fun hI _ => ?_⟩
        have hle : (p : ℝ) ≤ x := le_trans (by exact_mod_cast hI.2) (Nat.floor_le hxpos.le)
        linarith
    rw [hsdiff]; ring
  have hlog4x_pos : (0 : ℝ) < Real.log (4 * x) := Real.log_pos (by
    have : (1 : ℝ) < (10 : ℝ) ^ 16 := by norm_num
    linarith [hx16])
  have hterm :
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), Real.log (p : ℝ) ≤
        (4 * x * Real.log (4 * x)) *
          ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp_le : (p : ℝ) ≤ 4 * x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) hN_le
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (4 * x) := Real.log_le_log hp_pos hp_le
    rw [mul_one_div, le_div_iff₀ hp_pos]
    nlinarith [Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ (p : ℝ))]
  rw [hdiff_eq] at htheta_diff
  have h1 : x ≤ (4 * x * Real.log (4 * x)) *
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
    le_trans htheta_diff hterm
  rw [div_le_iff₀ (by positivity)]
  have h2 : (4 * x * Real.log (4 * x)) *
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) =
      x * ((4 * Real.log (4 * x)) *
        ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ)) := by
    ring
  rw [h2] at h1
  exact le_of_mul_le_mul_left (by linarith) hxpos

open Classical in
lemma sum_inv_primes_exp_interval_ge {T : ℝ} (hT : 40 ≤ T) :
    (1 : ℝ) / 24 ≤
      ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
  have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_le : Real.log 4 ≤ (3 : ℝ) / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 : Real.log 2 < (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
    linarith
  set m : ℕ := ⌊T / Real.log 4⌋₊
  let piece := fun r : ℕ =>
    (Finset.Icc 1 ⌊4 * ((4 : ℝ) ^ r * Real.exp T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (4 : ℝ) ^ r * Real.exp T < (p : ℝ))
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) piece := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_filter.mp hp1 with ⟨hI1, _, hgt1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hI2, _, hgt2⟩
    have hle1 : (p : ℝ) ≤ 4 * ((4 : ℝ) ^ r₁ * Real.exp T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI1).2) (Nat.floor_le (by positivity))
    have hle2 : (p : ℝ) ≤ 4 * ((4 : ℝ) ^ r₂ * Real.exp T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI2).2) (Nat.floor_le (by positivity))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h4 : (4 : ℝ) * (4 : ℝ) ^ r₁ ≤ (4 : ℝ) ^ r₂ := by
        calc (4 : ℝ) * (4 : ℝ) ^ r₁ = (4 : ℝ) ^ (r₁ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ (4 : ℝ) ^ r₂ := pow_le_pow_right₀ (by norm_num) hlt
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos T).le
      linarith
    · have h4 : (4 : ℝ) * (4 : ℝ) ^ r₂ ≤ (4 : ℝ) ^ r₁ := by
        calc (4 : ℝ) * (4 : ℝ) ^ r₂ = (4 : ℝ) ^ (r₂ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ (4 : ℝ) ^ r₁ := pow_le_pow_right₀ (by norm_num) hgt
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos T).le
      linarith
  have hsub : (Finset.range m).biUnion piece ⊆
      (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
    rcases Finset.mem_filter.mp hpr with ⟨hI, hprime, hgt⟩
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ T / Real.log 4 := by
      have : r + 1 ≤ m := hr_lt
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (div_nonneg (by linarith) hlog4_pos.le))
    have h4r1 : 4 * ((4 : ℝ) ^ r * Real.exp T) ≤ Real.exp (2 * T) := by
      have h1 : (4 : ℝ) ^ (r + 1) ≤ Real.exp T := by
        have hlog : ((r + 1 : ℕ) : ℝ) * Real.log 4 ≤ T := (le_div_iff₀ hlog4_pos).mp hr1_le
        calc (4 : ℝ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 4) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
          _ ≤ Real.exp T := Real.exp_le_exp.mpr hlog
      have h2 : 4 * ((4 : ℝ) ^ r * Real.exp T) = (4 : ℝ) ^ (r + 1) * Real.exp T := by
        rw [pow_succ]; ring
      rw [h2, show 2 * T = T + T by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos T).le
    have hgtT : Real.exp T < (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith [Real.exp_pos T]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
      le_trans (Finset.mem_Icc.mp hI).2 (Nat.floor_mono h4r1)⟩, hprime, hgtT⟩
  have hexp40 : (10 : ℝ) ^ 16 ≤ Real.exp T := by
    have h1 : (10 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
      have h5 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h5
      linarith
    calc (10 : ℝ) ^ 16 ≤ (Real.exp (5 / 2 : ℝ)) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
      _ = Real.exp (16 * (5 / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp 40 := by norm_num
      _ ≤ Real.exp T := Real.exp_le_exp.mpr hT
  have hpiece_ge : ∀ r ∈ Finset.range m, (1 : ℝ) / (8 * T) ≤ ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ T / Real.log 4 :=
      le_trans (by exact_mod_cast hr_lt) (Nat.floor_le (div_nonneg (by linarith) hlog4_pos.le))
    have h4r1 : 4 * ((4 : ℝ) ^ r * Real.exp T) ≤ Real.exp (2 * T) := by
      have h1 : (4 : ℝ) ^ (r + 1) ≤ Real.exp T := by
        have hlog : ((r + 1 : ℕ) : ℝ) * Real.log 4 ≤ T := (le_div_iff₀ hlog4_pos).mp hr1_le
        calc (4 : ℝ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 4) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
          _ ≤ Real.exp T := Real.exp_le_exp.mpr hlog
      have h2 : 4 * ((4 : ℝ) ^ r * Real.exp T) = (4 : ℝ) ^ (r + 1) * Real.exp T := by
        rw [pow_succ]; ring
      rw [h2, show 2 * T = T + T by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos T).le
    have hx16 : (10 : ℝ) ^ 16 ≤ (4 : ℝ) ^ r * Real.exp T := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith [Real.exp_pos T]
    have hlog_le : Real.log (4 * ((4 : ℝ) ^ r * Real.exp T)) ≤ 2 * T := by
      rw [Real.log_le_iff_le_exp (by positivity)]; exact h4r1
    have hlog_pos : 0 < Real.log (4 * ((4 : ℝ) ^ r * Real.exp T)) :=
      Real.log_pos (by linarith [show (1 : ℝ) < (10 : ℝ) ^ 16 by norm_num])
    exact le_trans (by
      rw [show (8 : ℝ) * T = 4 * (2 * T) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
      (sum_inv_primes_quad_ge hx16)
  have hm_ge : T / 3 ≤ (m : ℝ) := by
    have h1 : T / Real.log 4 - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (T / Real.log 4)]
    have h2 : (2 : ℝ) / 3 * T ≤ T / Real.log 4 := by
      rw [le_div_iff₀ hlog4_pos]; nlinarith
    linarith
  calc
    (1 : ℝ) / 24 = (T / 3) * ((1 : ℝ) / (8 * T)) := by field_simp [(by linarith : T ≠ 0)]; ring
    _ ≤ (m : ℝ) * ((1 : ℝ) / (8 * T)) := mul_le_mul_of_nonneg_right hm_ge (by positivity)
    _ = ∑ _r ∈ Finset.range m, (1 : ℝ) / (8 * T) := by simp
    _ ≤ ∑ r ∈ Finset.range m, ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hpiece_ge
    _ = ∑ p ∈ (Finset.range m).biUnion piece, (1 : ℝ) / (p : ℝ) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

open Classical in
lemma prodCard_sum_inv_le {H k m N : ℕ} {Λ : ℕ → ℝ}
    (hΛ2 : ∀ j₁ j₂ : ℕ, j₁ < j₂ → 2 * Λ j₁ ≤ Λ j₂)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤ V ^ m := by
  intro L inInt P_j V_j V isProdCard
  have hsingle : ∀ j ∈ Jp,
      (Nat.factorial m : ℝ) *
        ∑ S ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (V_j j) ^ m := by
    intro j _
    have hgen : ∀ (n : ℕ) (A : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ A, 0 ≤ f x) →
        (Nat.factorial n : ℝ) * ∑ S ∈ A.powersetCard n, ∏ x ∈ S, f x ≤ (∑ x ∈ A, f x) ^ n := by
      intro n
      induction n with
      | zero =>
        intro A f _
        simp [Finset.powersetCard_zero]
      | succ r ih =>
        intro A f hf
        have hstep :
            ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x ≤
              (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x := by
          have h1 : ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]
          rw [h1]
          have h2 : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mul_prod_erase S f hx]
          rw [h2]
          let dom := (A.powersetCard (r + 1)).sigma (fun S => S)
          have hsigma : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y =
              ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y :=
            (Finset.sum_sigma (A.powersetCard (r + 1)) (fun S => S)
              (fun u => f u.2 * ∏ y ∈ u.1.erase u.2, f y)).symm
          rw [hsigma]
          have hprod : (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ y ∈ T, f y =
              ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y := by
            rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
          rw [hprod]
          let g : (Σ _ : Finset ℕ, ℕ) → ℕ × Finset ℕ := fun u => (u.2, u.1.erase u.2)
          have hinj : Set.InjOn g (dom : Set _) := by
            intro u₁ hu₁ u₂ hu₂ heq
            rcases Finset.mem_sigma.mp hu₁ with ⟨_, hx1⟩
            rcases Finset.mem_sigma.mp hu₂ with ⟨_, hx2⟩
            have hfst : u₁.2 = u₂.2 := congrArg Prod.fst heq
            have hsnd : u₁.1.erase u₁.2 = u₂.1.erase u₂.2 := congrArg Prod.snd heq
            have hS : u₁.1 = u₂.1 := by
              calc u₁.1 = insert u₁.2 (u₁.1.erase u₁.2) := (Finset.insert_erase hx1).symm
                _ = insert u₂.2 (u₂.1.erase u₂.2) := by rw [hsnd, hfst]
                _ = u₂.1 := Finset.insert_erase hx2
            cases u₁; cases u₂; simp only at hS hfst; subst hS; subst hfst; rfl
          have hsub : dom.image g ⊆ A ×ˢ A.powersetCard r := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
            rcases Finset.mem_sigma.mp hu with ⟨hS, hxS⟩
            rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
            refine Finset.mem_product.mpr ⟨hSA hxS, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
            · exact Finset.Subset.trans (Finset.erase_subset _ _) hSA
            · rw [Finset.card_erase_of_mem hxS, hScard]; omega
          calc
            ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y
                = ∑ p ∈ dom.image g, f p.1 * ∏ y ∈ p.2, f y :=
                  (Finset.sum_image (f := fun p : ℕ × Finset ℕ => f p.1 * ∏ y ∈ p.2, f y) hinj).symm
            _ ≤ ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
                    rcases Finset.mem_product.mp hp with ⟨hxA, hT⟩
                    exact mul_nonneg (hf p.1 hxA)
                      (Finset.prod_nonneg fun y hy => hf y ((Finset.mem_powersetCard.mp hT).1 hy))
        rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        calc
          ((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x)
              = (Nat.factorial r : ℝ) * (((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x) := by ring
          _ ≤ (Nat.factorial r : ℝ) * ((∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (∑ x ∈ A, f x) * ((Nat.factorial r : ℝ) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) := by ring
          _ ≤ (∑ x ∈ A, f x) * (∑ x ∈ A, f x) ^ r :=
                mul_le_mul_of_nonneg_left (ih A f hf) (Finset.sum_nonneg hf)
          _ = (∑ x ∈ A, f x) ^ (r + 1) := by rw [pow_succ']
    have hres := hgen m (P_j j) (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
    convert hres using 2
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
  let piSet := Jp.pi (fun j => (P_j j).powersetCard m)
  have hsum_c :
      ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤
        ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    let toPi : ℕ → (j : ℕ) → j ∈ Jp → Finset ℕ :=
      fun c j _ => c.primeFactors.filter (inInt j)
    have hprod_eq : ∀ c ∈ (Finset.Icc 1 N).filter isProdCard,
        toPi c ∈ piSet ∧ c = ∏ j ∈ Jp.attach, ∏ p ∈ toPi c j.1 j.2, p := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨S, hS, hc_eq⟩
      have hpf_c : c.primeFactors = Jp.biUnion S := by
        rw [hc_eq]
        have hpos : ∀ j ∈ Jp, (∏ p ∈ S j, p) ≠ 0 := fun j hj =>
          (Finset.prod_pos fun p hp =>
            (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2.1.pos).ne'
        have hpf_prod : ∀ s : Finset ℕ, (∀ j ∈ s, (∏ p ∈ S j, p) ≠ 0) →
            (∏ j ∈ s, ∏ p ∈ S j, p).primeFactors = s.biUnion (fun j => (∏ p ∈ S j, p).primeFactors) := by
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp
          | @insert j₀ s hj₀ ih =>
            intro hs_pos
            have hj₀_pos : (∏ p ∈ S j₀, p) ≠ 0 := hs_pos j₀ (Finset.mem_insert_self _ _)
            have hs_pos' : ∀ j ∈ s, (∏ p ∈ S j, p) ≠ 0 := fun j hj => hs_pos j (Finset.mem_insert_of_mem hj)
            have hprod_s_pos : (∏ j ∈ s, ∏ p ∈ S j, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_pos'
            rw [Finset.prod_insert hj₀, Nat.primeFactors_mul hj₀_pos hprod_s_pos, ih hs_pos', Finset.biUnion_insert]
        rw [hpf_prod Jp hpos]
        refine Finset.biUnion_congr rfl fun j hj => ?_
        have hsq := squarefree_prod_distinct_primes (S j) id
          (fun p hp => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2.1)
          (Set.injOn_id _)
        simpa using hsq.2
      have hrec : ∀ j (hj : j ∈ Jp), toPi c j hj = S j := by
        intro j hj
        ext p
        simp only [toPi, Finset.mem_filter, hpf_c, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨j', hj', hpj'⟩, hpin⟩
          have heq : j' = j := by
            by_contra hne
            have h1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j' hj')).1 hpj')).2
            exact inInt_disjoint hΛ2 hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨hpin.2.2.1, hpin.2.2.2⟩
          rwa [heq] at hpj'
        · intro hpj
          exact ⟨⟨j, hj, hpj⟩, (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpj)).2⟩
      refine ⟨Finset.mem_pi.mpr fun j hj => by rw [hrec j hj]; exact hS j hj, ?_⟩
      conv_lhs => rw [hc_eq]
      rw [← Finset.prod_attach Jp]
      refine Finset.prod_congr rfl fun j _ => by rw [hrec j.1 j.2]
    let valPi : ((j : ℕ) → j ∈ Jp → Finset ℕ) → ℝ :=
      fun S => ∏ j ∈ Jp.attach, (1 : ℝ) / ((∏ p ∈ S j.1 j.2, p : ℕ) : ℝ)
    have hsum_pi :
        ∑ S ∈ piSet, valPi S =
          ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      simp only [valPi, piSet, Finset.prod_sum]
    have hinj : Set.InjOn toPi (((Finset.Icc 1 N).filter isProdCard : Finset ℕ) : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [(hprod_eq c₁ hc₁).2, (hprod_eq c₂ hc₂).2, heq]
    have hsub_pi : ((Finset.Icc 1 N).filter isProdCard).image toPi ⊆ piSet := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨c, hc, rfl⟩
      exact (hprod_eq c hc).1
    calc
      ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ)
          = ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, valPi (toPi c) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have heq := (hprod_eq c hc).2
            conv_lhs => rw [heq]
            simp only [valPi, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      _ = ∑ S ∈ ((Finset.Icc 1 N).filter isProdCard).image toPi, valPi S :=
            (Finset.sum_image (f := valPi) hinj).symm
      _ ≤ ∑ S ∈ piSet, valPi S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := hsum_pi
  calc
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ)
        ≤ ((Nat.factorial m : ℝ) ^ k) *
            ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_c (by positivity)
    _ = ∏ j ∈ Jp, ((Nat.factorial m : ℝ) *
          ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hJp_card]
    _ ≤ ∏ j ∈ Jp, (V_j j) ^ m :=
          prod_le_prod_nonneg (fun _ _ => by positivity) hsingle
    _ = V ^ m := by rw [Finset.prod_pow]

lemma fourier_orthogonality_Icc (k : ℤ) :
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ))) =
      if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right (fun h => (hk h).elim)]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hfn : (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ))) =
        (fun θ : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (θ : ℂ))) := by
      ext θ; congr 1; ring
    rw [hfn, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((1 : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp1]
    simp

lemma major_arc_measurable_and_vol (Q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ}
    MeasurableSet M_arc ∧
      M_arc ⊆ Set.Icc (0 : ℝ) 1 ∧
      MeasureTheory.volume M_arc ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
  intro M_arc
  have hsub : M_arc ⊆ Set.Icc (0 : ℝ) 1 := fun θ hθ => ⟨hθ.1, hθ.2.1⟩
  let cell := fun (q : ℕ) (j : ℤ) =>
    Set.Icc ((j : ℝ) / (q : ℝ) - δ) ((j : ℝ) / (q : ℝ) + δ)
  have hEq : M_arc = Set.Icc (0 : ℝ) 1 ∩
      ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
        ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
          cell q j := by
    ext θ
    simp only [M_arc, cell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iUnion,
      Finset.mem_coe, Finset.mem_filter, abs_sub_le_iff]
    constructor
    · rintro ⟨h0, h1, q, hq, j, hj, hgcd, hle1, hle2⟩
      exact ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, hle1, hle2⟩
      exact ⟨h0, h1, q, hq, j, hj, hgcd, by linarith, by linarith⟩
  have hmeas : MeasurableSet M_arc := by
    rw [hEq]
    refine measurableSet_Icc.inter ?_
    refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 Q)) fun q _ => ?_
    refine MeasurableSet.biUnion
      (Finset.countable_toSet ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)))
      fun j _ => measurableSet_Icc
  have hvol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
    rw [hEq]
    calc
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩
          ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
            ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
              cell q j)
          ≤ MeasureTheory.volume
              (⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
                ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
                  cell q j) :=
            MeasureTheory.measure_mono Set.inter_subset_right
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            MeasureTheory.volume
              (⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
                cell q j) := MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            ∑ j ∈ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1),
              MeasureTheory.volume (cell q j) :=
            Finset.sum_le_sum fun q _ => MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ q ∈ Finset.Icc 1 Q,
            ∑ _j ∈ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1),
              ENNReal.ofReal (2 * δ) := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [cell, Real.volume_Icc]
            congr 1; ring
      _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ENNReal.ofReal ((3 * (Q : ℝ) + 1) * (2 * δ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by linarith))
            have hcard : ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)).card ≤
                3 * Q + 1 := by
              calc
                ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)).card
                    ≤ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).card := Finset.card_filter_le _ _
                _ = (2 * (q : ℤ) + 1 - -(q : ℤ)).toNat := Int.card_Icc _ _
                _ = 3 * q + 1 := by omega
                _ ≤ 3 * Q + 1 := by have := (Finset.mem_Icc.mp hq).2; omega
            exact_mod_cast hcard
      _ = ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show Q + 1 - 1 = Q by omega,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
  exact ⟨hmeas, hsub, hvol⟩

lemma norm_H_maj_le {H Y : ℕ} {ψ : ℝ → ℝ} (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {M_arc : Set ℝ} {V_arc : ℝ} (hV0 : 0 ≤ V_arc)
    (hvol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc) (t : ℤ) (a b : ℕ) :
    ‖if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0‖ ≤ if (H : ℤ) ∣ t then V_arc else 0 := by
  split_ifs with hH
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ01 _).1]
    have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict M_arc) := by
      constructor
      rw [MeasureTheory.Measure.restrict_apply_univ]
      exact lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
    have hint : ‖MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))‖ ≤ V_arc := by
      have hbd : ∀ θ : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))‖ ≤ 1 := by
        intro θ
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ) =
            ((2 * Real.pi * θ * ((t / (H : ℤ) - (b : ℤ) + (a : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
        (μ := MeasureTheory.volume.restrict M_arc) (C := (1 : ℝ))
        (MeasureTheory.ae_of_all _ hbd)
      rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
      have h2 : (MeasureTheory.volume M_arc).toReal ≤ V_arc := by
        calc (MeasureTheory.volume M_arc).toReal
            ≤ (ENNReal.ofReal V_arc).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
          _ = V_arc := ENNReal.toReal_ofReal hV0
      exact h1.trans h2
    calc ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) * ‖MeasureTheory.integral _ _‖
        ≤ 1 * V_arc := mul_le_mul (hψ01 _).2 hint (norm_nonneg _) zero_le_one
      _ = V_arc := one_mul _
  · simp

open Classical in
lemma exact_arc_split_coprime {H Y a b m n r s : ℕ}
    {ψ : ℝ → ℝ} (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1)
    {M_arc : Set ℝ} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : ℝ) 1)
    (hY : 1 ≤ Y) (hH : 1 ≤ H)
    (haY : Y ≤ a ∧ a ≤ 4 * Y) (hbY : Y ≤ b ∧ b ≤ 4 * Y)
    (hmn : m * n < H) (hrs : r * s < H) (hcop : Nat.Coprime a b) :
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let t : ℤ := (b : ℤ) * m * n - (a : ℤ) * r * s
    let H_maj : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let H_min : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0) -
        H_maj = H_min := by
  classical
  intro m_arc t H_maj H_min
  -- First show equivalence: (∃ q ∈ Icc 1 H, H - m*n = a*q ∧ H - r*s = b*q) ↔ t = H * (b - a)
  have hiff : (∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q) ↔
      t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := by
    constructor
    · rintro ⟨q, _, h1, h2⟩
      have h1z : (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q := by
        have := congrArg (Nat.cast : ℕ → ℤ) h1
        rw [Nat.cast_sub hmn.le, Nat.cast_mul, Nat.cast_mul] at this
        exact this
      have h2z : (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q := by
        have := congrArg (Nat.cast : ℕ → ℤ) h2
        rw [Nat.cast_sub hrs.le, Nat.cast_mul, Nat.cast_mul] at this
        exact this
      dsimp only [t]
      linear_combination (a : ℤ) * h2z - (b : ℤ) * h1z
    · intro ht
      have heq_z : (b : ℤ) * ((H : ℤ) - (m : ℤ) * n) = (a : ℤ) * ((H : ℤ) - (r : ℤ) * s) := by
        dsimp only [t] at ht; linear_combination -ht
      have heq_n : b * (H - m * n) = a * (H - r * s) := by
        have h1 : ((b * (H - m * n) : ℕ) : ℤ) = ((a * (H - r * s) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub hmn.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrs.le,
            Nat.cast_mul]
          exact heq_z
        exact_mod_cast h1
      have ha_dvd : a ∣ H - m * n := hcop.dvd_of_dvd_mul_left ⟨H - r * s, heq_n⟩
      set q := (H - m * n) / a
      have haq : H - m * n = a * q := (Nat.mul_div_cancel' ha_dvd).symm
      have ha_pos : 0 < a := by omega
      have hq_pos : 1 ≤ q := by
        refine Nat.pos_of_ne_zero fun hq0 => ?_
        rw [hq0, mul_zero] at haq
        exact (Nat.sub_pos_of_lt hmn).ne' haq
      have hq_le : q ≤ H := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
      have hbq : H - r * s = b * q := by
        have hmul : a * (H - r * s) = a * (b * q) := by
          calc a * (H - r * s) = b * (H - m * n) := heq_n.symm
            _ = b * (a * q) := by rw [haq]
            _ = a * (b * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left ha_pos hmul
      exact ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, haq, hbq⟩
  have hdisj : Disjoint M_arc m_arc := disjoint_sdiff_self_right
  have hunion : M_arc ∪ m_arc = Set.Icc (0 : ℝ) 1 := Set.union_sdiff_cancel hM_sub
  have hm_meas : MeasurableSet m_arc := measurableSet_Icc.diff hM_meas
  by_cases hH_dvd : (H : ℤ) ∣ t
  · set k_t : ℤ := t / (H : ℤ) - (b : ℤ) + (a : ℤ)
    have hcont : Continuous (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) := by
      fun_prop
    have hint_Icc : MeasureTheory.IntegrableOn
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ)))
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hcont.continuousOn.integrableOn_Icc
    have hsum_int :
        MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) +
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) =
          if k_t = 0 then 1 else 0 := by
      rw [← MeasureTheory.setIntegral_union hdisj hm_meas (hint_Icc.mono_set hM_sub)
          (hint_Icc.mono_set Set.sdiff_subset), hunion]
      exact fourier_orthogonality_Icc k_t
    have hk0 : k_t = 0 ↔ t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := by
      rcases hH_dvd with ⟨w, hw⟩
      have hH0 : (H : ℤ) ≠ 0 := by omega
      have hdiv : t / (H : ℤ) = w := by rw [hw, Int.mul_ediv_cancel_left _ hH0]
      have hk_eq : k_t = w - (b : ℤ) + (a : ℤ) := by dsimp only [k_t]; rw [hdiv]
      rw [hk_eq, hw]
      constructor
      · intro h
        have hw_eq : w = (b : ℤ) - (a : ℤ) := by linarith
        rw [hw_eq]
      · intro h
        have hw_eq : w = (b : ℤ) - (a : ℤ) := mul_left_cancel₀ hH0 h
        linarith
    dsimp only [H_maj, H_min]
    simp only [hH_dvd, ↓reduceIte]
    by_cases hkt : k_t = 0
    · have ht_eq : t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := hk0.mp hkt
      have hcond : ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q := hiff.mpr ht_eq
      simp only [hcond, ↓reduceIte]
      have hψ_eq : ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) = 1 := by
        apply hψ1
        have ht_r : (t : ℝ) = (H : ℝ) * ((b : ℝ) - (a : ℝ)) := by exact_mod_cast ht_eq
        rw [ht_r]
        have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
        have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
        have hsimp : (H : ℝ) * ((b : ℝ) - (a : ℝ)) / ((H : ℝ) * (Y : ℝ)) =
            ((b : ℝ) - (a : ℝ)) / (Y : ℝ) := by field_simp [hHpos.ne', hYpos.ne']
        rw [hsimp, abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos, abs_le]
        have ha1 : (Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast haY.1
        have ha2 : (a : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast haY.2
        have hb1 : (Y : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbY.1
        have hb2 : (b : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hbY.2
        constructor <;> linarith
      rw [hψ_eq]
      simp only [Complex.ofReal_one, one_mul]
      simp only [hkt, ↓reduceIte] at hsum_int
      have hkt' : t / (H : ℤ) - (b : ℤ) + (a : ℤ) = 0 := hkt
      rw [hkt']
      linear_combination -hsum_int
    · have hnot : ¬ (∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q) := by
        intro hc; exact hkt (hk0.mpr (hiff.mp hc))
      simp only [hnot, ↓reduceIte]
      simp only [hkt, ↓reduceIte] at hsum_int
      have hmul := congrArg (fun z : ℂ => ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) * z) hsum_int
      simp only [mul_add, mul_zero] at hmul
      change (0 : ℂ) - ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) =
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ)))
      linear_combination -hmul
  · have hnot : ¬ (∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q) := by
      intro hc
      have ht := hiff.mp hc
      exact hH_dvd ⟨(b : ℤ) - (a : ℤ), ht⟩
    dsimp only [H_maj, H_min]
    simp only [hnot, hH_dvd, ↓reduceIte, sub_zero]

lemma H_min_conj_symm {H Y : ℕ} {ψ : ℝ → ℝ} (hψ_even : ∀ u, ψ (-u) = ψ u)
    {m_arc : Set ℝ} (t : ℤ) (a b : ℕ) :
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    H_min (-t) b a = star (H_min t a b) := by
  intro H_min
  dsimp only [H_min]
  by_cases hH : (H : ℤ) ∣ t
  · have hHneg : (H : ℤ) ∣ (-t) := dvd_neg.mpr hH
    simp only [hHneg, hH, ↓reduceIte]
    have hψ_eq : ψ (((-t : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) = ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) := by
      rw [Int.cast_neg, neg_div, hψ_even]
    have hdiv_neg : (-t) / (H : ℤ) = -(t / (H : ℤ)) := by
      rcases hH with ⟨w, rfl⟩
      by_cases hH0 : (H : ℤ) = 0
      · simp [hH0]
      · rw [show -((H : ℤ) * w) = (H : ℤ) * (-w) by ring, Int.mul_ediv_cancel_left _ hH0,
          Int.mul_ediv_cancel_left _ hH0]
    have hconj :
        (starRingEnd ℂ) (MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))) =
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              ((((-t) / (H : ℤ) - (a : ℤ) + (b : ℤ)) : ℤ) : ℂ))) := by
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
      dsimp only
      rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_mul]
      simp only [Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, hdiv_neg]
      congr 1; push_cast; ring
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hψ_eq, hconj]
  · have hHneg : ¬ ((H : ℤ) ∣ (-t)) := fun h => hH (dvd_neg.mp h)
    simp only [hHneg, hH, ↓reduceIte, star_zero]

lemma fiber_box_card_le {H D Y M N₀ α : ℕ}
    (hH : 1 ≤ H) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hMN : M * N₀ < H) :
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    (B_D.filter inFiber).card ≤ 1040 * D * Y := by
  intro B_D inFiber
  by_cases hne : (B_D.filter inFiber).Nonempty
  · rcases hne with ⟨v₀, hv₀⟩
    rcases Finset.mem_filter.mp hv₀ with ⟨hv₀B, hv₀_dvd, hv₀_gcd⟩
    rcases Finset.mem_product.mp hv₀B with ⟨hx₀I, hy₀I⟩
    set x₀ : ℤ := (v₀.1 : ℤ)
    set y₀ : ℤ := (v₀.2 : ℤ)
    set z₀ : ℤ := (y₀ - (α : ℤ) * x₀) / (H : ℤ)
    have hH0 : (H : ℤ) ≠ 0 := by omega
    have hHpos : (0 : ℤ) < (H : ℤ) := by omega
    have hy₀_eq : y₀ = (α : ℤ) * x₀ + (H : ℤ) * z₀ := by
      rcases hv₀_dvd with ⟨w, hw⟩
      have hz₀ : z₀ = w := by dsimp only [z₀]; rw [hw, Int.mul_ediv_cancel_left _ hH0]
      rw [hz₀]; linarith
    -- Build reduced basis (x', y') with det = -H using Int.gcd_eq_gcd_ab
    set x' : ℤ := Int.gcdB x₀ z₀
    set z' : ℤ := -Int.gcdA x₀ z₀
    set y' : ℤ := (α : ℤ) * x' + (H : ℤ) * z'
    have hbez : z₀ * x' - x₀ * z' = 1 := by
      have hg := Int.gcd_eq_gcd_ab x₀ z₀
      rw [hv₀_gcd] at hg
      push_cast at hg
      dsimp only [x', z']
      linarith
    have hdet : x₀ * y' - y₀ * x' = -(H : ℤ) := by
      linear_combination x₀ * (rfl : y' = (α : ℤ) * x' + (H : ℤ) * z') - x' * hy₀_eq - (H : ℤ) * hbez
    -- Define coordinate map v ↦ (w₁, w₂)
    let w2 : ℕ × ℕ → ℤ := fun v => -((x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ)) / (H : ℤ))
    let w1 : ℕ × ℕ → ℤ := fun v => -((y' * (v.1 : ℤ) - x' * (v.2 : ℤ)) / (H : ℤ))
    have hcoords : ∀ v ∈ B_D.filter inFiber,
        (v.1 : ℤ) = x₀ * w1 v + x' * w2 v ∧
        (v.2 : ℤ) = y₀ * w1 v + y' * w2 v ∧
        |w2 v| ≤ 32 * (D : ℤ) * (Y : ℤ) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvB, hv_dvd, _⟩
      rcases Finset.mem_product.mp hvB with ⟨hxI, hyI⟩
      rcases hv_dvd with ⟨zv, hzv⟩
      have hyv : (v.2 : ℤ) = (α : ℤ) * (v.1 : ℤ) + (H : ℤ) * zv := by linarith
      have hdvd2 : (H : ℤ) ∣ x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ) := by
        refine ⟨x₀ * zv - z₀ * (v.1 : ℤ), ?_⟩
        linear_combination x₀ * hyv - (v.1 : ℤ) * hy₀_eq
      have hdvd1 : (H : ℤ) ∣ y' * (v.1 : ℤ) - x' * (v.2 : ℤ) := by
        refine ⟨z' * (v.1 : ℤ) - x' * zv, ?_⟩
        linear_combination (v.1 : ℤ) * (rfl : y' = (α : ℤ) * x' + (H : ℤ) * z') - x' * hyv
      have hw2_mul : (H : ℤ) * w2 v = -(x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ)) := by
        dsimp only [w2]; rw [mul_neg, Int.mul_ediv_cancel' hdvd2]
      have hw1_mul : (H : ℤ) * w1 v = -(y' * (v.1 : ℤ) - x' * (v.2 : ℤ)) := by
        dsimp only [w1]; rw [mul_neg, Int.mul_ediv_cancel' hdvd1]
      have hx_eq : (v.1 : ℤ) = x₀ * w1 v + x' * w2 v := by
        apply mul_left_cancel₀ hH0
        linear_combination -x₀ * hw1_mul - x' * hw2_mul + (v.1 : ℤ) * hdet
      have hy_eq : (v.2 : ℤ) = y₀ * w1 v + y' * w2 v := by
        apply mul_left_cancel₀ hH0
        linear_combination -y₀ * hw1_mul - y' * hw2_mul + (v.2 : ℤ) * hdet
      have hw2_bd : |w2 v| ≤ 32 * (D : ℤ) * (Y : ℤ) := by
        have hx₀_nn : (0 : ℤ) ≤ x₀ := Nat.cast_nonneg _
        have hy₀_nn : (0 : ℤ) ≤ y₀ := Nat.cast_nonneg _
        have hx_nn : (0 : ℤ) ≤ (v.1 : ℤ) := Nat.cast_nonneg _
        have hy_nn : (0 : ℤ) ≤ (v.2 : ℤ) := Nat.cast_nonneg _
        have hx₀_le : x₀ ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
          dsimp only [x₀]; exact_mod_cast (Finset.mem_Icc.mp hx₀I).2
        have hy₀_le : y₀ ≤ 2 * (N₀ : ℤ) := by
          dsimp only [y₀]; exact_mod_cast (Finset.mem_Icc.mp hy₀I).2
        have hx_le : (v.1 : ℤ) ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
          exact_mod_cast (Finset.mem_Icc.mp hxI).2
        have hy_le : (v.2 : ℤ) ≤ 2 * (N₀ : ℤ) := by
          exact_mod_cast (Finset.mem_Icc.mp hyI).2
        have hMN_z : (M : ℤ) * (N₀ : ℤ) ≤ (H : ℤ) := by exact_mod_cast hMN.le
        have hprod1 : x₀ * (v.2 : ℤ) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) := by
          have h1 : x₀ * (v.2 : ℤ) ≤ (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) * (2 * (N₀ : ℤ)) :=
            mul_le_mul hx₀_le hy_le hy_nn (by positivity)
          have h2 : (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) * (2 * (N₀ : ℤ)) =
              32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) := by ring
          have h3 : 32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) :=
            mul_le_mul_of_nonneg_left hMN_z (by positivity)
          linarith
        have hprod2 : y₀ * (v.1 : ℤ) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) := by
          have h1 : y₀ * (v.1 : ℤ) ≤ (2 * (N₀ : ℤ)) * (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) :=
            mul_le_mul hy₀_le hx_le hx_nn (by positivity)
          have h2 : (2 * (N₀ : ℤ)) * (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) =
              32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) := by ring
          have h3 : 32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) :=
            mul_le_mul_of_nonneg_left hMN_z (by positivity)
          linarith
        have habs_mul : (H : ℤ) * |w2 v| ≤ (H : ℤ) * (32 * (D : ℤ) * (Y : ℤ)) := by
          rw [← abs_of_pos hHpos, ← abs_mul, abs_of_pos hHpos, hw2_mul, abs_neg, abs_le]
          constructor <;> nlinarith [mul_nonneg hx₀_nn hy_nn, mul_nonneg hy₀_nn hx_nn]
        exact le_of_mul_le_mul_left habs_mul hHpos
      exact ⟨hx_eq, hy_eq, hw2_bd⟩
    -- Count by fibers over w2 ∈ Icc (-32*D*Y) (32*D*Y): each fiber has ≤ 16 elements!
    let W2Set := Finset.Icc (-(32 * (D : ℤ) * (Y : ℤ))) (32 * (D : ℤ) * (Y : ℤ))
    have hfib := Finset.card_eq_sum_card_fiberwise (s := B_D.filter inFiber) (t := W2Set) (f := w2)
      (fun v hv => Finset.mem_Icc.mpr (abs_le.mp (hcoords v hv).2.2))
    rw [hfib]
    have hper_w2 : ∀ k ∈ W2Set, ((B_D.filter inFiber).filter (fun v => w2 v = k)).card ≤ 16 := by
      intro k _
      by_cases hkne : ((B_D.filter inFiber).filter (fun v => w2 v = k)).Nonempty
      · rcases hkne with ⟨v₁, hv₁⟩
        obtain ⟨vmin, hvmin_mem, hvmin_le⟩ :=
          ((B_D.filter inFiber).filter (fun v => w2 v = k)).exists_min_image w1 ⟨v₁, hv₁⟩
        have hvmin_in := (Finset.mem_filter.mp hvmin_mem).1
        have hvmin_w2 := (Finset.mem_filter.mp hvmin_mem).2
        have hDYM_pos : (0 : ℤ) < (D : ℤ) * (Y : ℤ) * (M : ℤ) := by positivity
        have hx₀_ge : (D : ℤ) * (Y : ℤ) * (M : ℤ) ≤ x₀ := by
          dsimp only [x₀]; exact_mod_cast (Finset.mem_Icc.mp hx₀I).1
        have hmap_to : ∀ v ∈ (B_D.filter inFiber).filter (fun v => w2 v = k),
            (w1 v - w1 vmin).toNat ∈ Finset.range 16 := by
          intro v hv
          have hv_in := (Finset.mem_filter.mp hv).1
          have hv_w2 := (Finset.mem_filter.mp hv).2
          have hge : w1 vmin ≤ w1 v := hvmin_le v hv
          have hxv := (hcoords v hv_in).1
          have hxvm := (hcoords vmin hvmin_in).1
          have hdiff : (v.1 : ℤ) - (vmin.1 : ℤ) = x₀ * (w1 v - w1 vmin) := by
            rw [hxv, hxvm, hv_w2, hvmin_w2]; ring
          have hv1_le : (v.1 : ℤ) ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv_in).1).1).2
            exact_mod_cast this
          have hvm1_ge : (D : ℤ) * (Y : ℤ) * (M : ℤ) ≤ (vmin.1 : ℤ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hvmin_in).1).1).1
            exact_mod_cast this
          have hlt16 : w1 v - w1 vmin < 16 := by
            by_contra hge16
            push Not at hge16
            have h1 : 16 * ((D : ℤ) * (Y : ℤ) * (M : ℤ)) ≤ x₀ * (w1 v - w1 vmin) := by
              nlinarith only [hx₀_ge, hge16, hDYM_pos]
            linarith only [hdiff, hv1_le, hvm1_ge, h1, hDYM_pos]
          rw [Finset.mem_range]
          omega
        have hinj : Set.InjOn (fun v => (w1 v - w1 vmin).toNat)
            (((B_D.filter inFiber).filter (fun v => w2 v = k) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro u hu v hv huv
          have hu_in := (Finset.mem_filter.mp hu).1
          have hv_in := (Finset.mem_filter.mp hv).1
          have hu_w2 := (Finset.mem_filter.mp hu).2
          have hv_w2 := (Finset.mem_filter.mp hv).2
          have hge_u : w1 vmin ≤ w1 u := hvmin_le u hu
          have hge_v : w1 vmin ≤ w1 v := hvmin_le v hv
          dsimp only at huv
          have hw1_eq : w1 u = w1 v := by omega
          have hx_eq : (u.1 : ℤ) = (v.1 : ℤ) := by
            rw [(hcoords u hu_in).1, (hcoords v hv_in).1, hw1_eq, hu_w2, hv_w2]
          have hy_eq : (u.2 : ℤ) = (v.2 : ℤ) := by
            rw [(hcoords u hu_in).2.1, (hcoords v hv_in).2.1, hw1_eq, hu_w2, hv_w2]
          exact Prod.ext (by exact_mod_cast hx_eq) (by exact_mod_cast hy_eq)
        calc
          ((B_D.filter inFiber).filter (fun v => w2 v = k)).card
              ≤ (Finset.range 16).card := Finset.card_le_card_of_injOn _ hmap_to hinj
          _ = 16 := Finset.card_range 16
      · rw [Finset.not_nonempty_iff_eq_empty.mp hkne, Finset.card_empty]
        exact Nat.zero_le 16
    calc
      ∑ k ∈ W2Set, ((B_D.filter inFiber).filter (fun v => w2 v = k)).card
          ≤ ∑ _k ∈ W2Set, 16 := Finset.sum_le_sum hper_w2
      _ = W2Set.card * 16 := by simp
      _ ≤ (65 * D * Y) * 16 := by
            refine Nat.mul_le_mul_right 16 ?_
            have hW2 : W2Set.card = 64 * D * Y + 1 := by
              dsimp only [W2Set]
              rw [Int.card_Icc]
              have hval : 32 * (D : ℤ) * (Y : ℤ) + 1 - -(32 * (D : ℤ) * (Y : ℤ)) =
                  ((64 * D * Y + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [hval, Int.toNat_natCast]
            have hDY : 1 ≤ D * Y := Nat.mul_pos hD hY
            rw [hW2]
            nlinarith only [hDY]
      _ = 1040 * D * Y := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma primeFactors_card_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hprod_le : 2 ^ n.primeFactors.card ≤ n := by
    have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
      calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ n.primeFactors, p :=
              Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : ∏ p ∈ n.primeFactors, p ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    exact h1.trans h2
  have hreal : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast hprod_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card := by positivity
  have hlog : Real.log ((2 : ℝ) ^ n.primeFactors.card) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpos hreal
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card]

open Classical in
lemma Vj_bounds {H k : ℕ} {Λ : ℕ → ℝ} {T K : ℝ} (hH : 4 ≤ H)
    {Jp : Finset ℕ} (hMH : MH H k Λ Jp T K) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j ∧ V_j j ≤ 6) ∧
      ((1 : ℝ) / 30) ^ k ≤ V ∧ V ≤ (6 : ℝ) ^ k := by
  intro L inInt P_j V_j V
  have hJp_card := hMH.card
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hper : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j ∧ V_j j ≤ 6 := by
    intro j hj
    set T' : ℝ := Λ j with hT'
    have hT_ge : 40 ≤ T' := by linarith [hMH.lo j, hMH.T40]
    have h2T_le : 2 * T' ≤ L := le_trans (hMH.le_K hj) hMH.KL
    have hexp2T_le_H : Real.exp (2 * T') ≤ (H : ℝ) := by
      calc Real.exp (2 * T') ≤ Real.exp L := Real.exp_le_exp.mpr h2T_le
        _ = (H : ℝ) := Real.exp_log (by positivity)
    set Full : Finset ℕ := (Finset.Icc 1 ⌊Real.exp (2 * T')⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp T' < (p : ℝ))
    have hPsub : P_j j ⊆ Full := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _, hgt, hle⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt⟩
      exact Nat.le_floor hle
    have hFsub : Full ⊆ P_j j ∪ (H.primeFactors.filter (fun p : ℕ => Real.exp T' < (p : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
      have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T') :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
      have hp_le_H : p ≤ H := by
        have : (p : ℝ) ≤ (H : ℝ) := hp_le_exp.trans hexp2T_le_H
        exact_mod_cast this
      by_cases hdvd : p ∣ H
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩, hgt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hp_le_H⟩, hpr, hdvd, hgt, hp_le_exp⟩)
    have hupper : V_j j ≤ 6 := by
      calc V_j j ≤ ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity
        _ ≤ 6 := sum_inv_primes_exp_interval_le (by linarith : 4 ≤ T')
    set Hbad : Finset ℕ := H.primeFactors.filter (fun p : ℕ => Real.exp T' < (p : ℝ))
    have hdiv_sum : ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ 1 / 120 := by
      have hterm : ∀ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ Real.exp (-T) := by
        intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        have hge : Real.exp T < (p : ℝ) := by
          have h1 : Real.exp T ≤ Real.exp T' := Real.exp_le_exp.mpr (hMH.lo j)
          linarith
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) hge.le
      calc
        ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ Hbad, Real.exp (-T) := Finset.sum_le_sum hterm
        _ = (Hbad.card : ℝ) * Real.exp (-T) := by simp
        _ ≤ (H.primeFactors.card : ℝ) * Real.exp (-T) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ ≤ (2 * L) * Real.exp (-T) :=
              mul_le_mul_of_nonneg_right (primeFactors_card_le_two_log (by omega)) (by positivity)
        _ ≤ 1 / 120 := hMH.sub
    have hlower : (1 : ℝ) / 30 ≤ V_j j := by
      have hF_ge := sum_inv_primes_exp_interval_ge hT_ge
      have hF_le : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤ V_j j + ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) := by
        have h1 : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P_j j ∪ Hbad, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity
        have hunion := Finset.sum_union_inter (s₁ := P_j j) (s₂ := Hbad) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        have hinter : 0 ≤ ∑ p ∈ P_j j ∩ Hbad, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      linarith
    exact ⟨hlower, hupper⟩
  refine ⟨hper, ?_, ?_⟩
  · calc ((1 : ℝ) / 30) ^ k = ∏ _j ∈ Jp, ((1 : ℝ) / 30) := by rw [Finset.prod_const, hJp_card]
      _ ≤ ∏ j ∈ Jp, V_j j := prod_le_prod_nonneg (fun _ _ => by positivity) (fun j hj => (hper j hj).1)
  · calc ∏ j ∈ Jp, V_j j ≤ ∏ _j ∈ Jp, (6 : ℝ) :=
          prod_le_prod_nonneg (fun j hj => by linarith [(hper j hj).1]) (fun j hj => (hper j hj).2)
      _ = (6 : ℝ) ^ k := by rw [Finset.prod_const, hJp_card]
open Classical in
lemma prodCard_props {H k m c : ℕ} {Λ : ℕ → ℝ} {T : ℝ} (hH : 4 ≤ H) (hk : 1 ≤ k)
    (hΛ2 : ∀ j₁ j₂ : ℕ, j₁ < j₂ → 2 * Λ j₁ ≤ Λ j₂) (hΛT : ∀ j, T ≤ Λ j)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    isProdCard c →
      Squarefree c ∧
      Nat.Coprime c H ∧
      c.primeFactors.card = k * m ∧
      (∀ p : ℕ, p.Prime → p ∣ c → ∃ j ∈ Jp, p ∈ P_j j) ∧
      Real.exp ((m : ℝ) * T) ≤ (c : ℝ) := by
  intro L inInt P_j isProdCard ⟨S, hS, hc_eq⟩
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hdisj : Set.PairwiseDisjoint (Jp : Set ℕ) S := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₁ hj₁)).1 hp1)
    have hp2' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₂ hj₂)).1 hp2)
    exact inInt_disjoint hΛ2 hne ⟨hp1'.2.2.2.1, hp1'.2.2.2.2⟩ ⟨hp2'.2.2.2.1, hp2'.2.2.2.2⟩
  set U : Finset ℕ := Jp.biUnion S
  have hc_U : c = ∏ p ∈ U, p := by
    rw [hc_eq, Finset.prod_biUnion hdisj]
  have hU_pr : ∀ p ∈ U, p.Prime := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpS⟩
    exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpS)).2.1
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes U id hU_pr (fun _ _ _ _ h => h)
  dsimp only [id] at hsq hpf
  rw [Finset.image_id] at hpf
  rw [← hc_U] at hsq hpf
  have hc0 : c ≠ 0 := hsq.ne_zero
  have hcopH : Nat.Coprime c H := by
    rw [hc_U]
    refine Nat.Coprime.prod_left fun p hp => ?_
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpS⟩
    have hfilt := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpS)).2
    exact hfilt.1.coprime_iff_not_dvd.mpr hfilt.2.1
  have hcard : c.primeFactors.card = k * m := by
    rw [hpf, Finset.card_biUnion hdisj]
    have hsum : ∑ j ∈ Jp, (S j).card = ∑ _j ∈ Jp, m :=
      Finset.sum_congr rfl fun j hj => (Finset.mem_powersetCard.mp (hS j hj)).2
    rw [hsum, Finset.sum_const, smul_eq_mul, hJp_card]
  have hmemP : ∀ p : ℕ, p.Prime → p ∣ c → ∃ j ∈ Jp, p ∈ P_j j := by
    intro p hp hpc
    have hmem : p ∈ U := by rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hp, hpc, hc0⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hpS⟩
    exact ⟨j, hj, (Finset.mem_powersetCard.mp (hS j hj)).1 hpS⟩
  have hge : Real.exp ((m : ℝ) * T) ≤ (c : ℝ) := by
    have hne : Jp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j₀, hj₀⟩
    have hSj₀_sub : S j₀ ⊆ U := Finset.subset_biUnion_of_mem S hj₀
    have hdiv : (∏ p ∈ S j₀, p) ∣ c := by
      rw [hc_U]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hSj₀_sub
    have hle_c : ((∏ p ∈ S j₀, p : ℕ) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdiv
    have hprod_ge : Real.exp ((m : ℝ) * T) ≤ ((∏ p ∈ S j₀, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      have hcard_j₀ : (S j₀).card = m := (Finset.mem_powersetCard.mp (hS j₀ hj₀)).2
      calc
        Real.exp ((m : ℝ) * T)
            = (Real.exp T) ^ m := by rw [← Real.exp_nat_mul]
        _ = ∏ _p ∈ S j₀, Real.exp T := by rw [Finset.prod_const, hcard_j₀]
        _ ≤ ∏ p ∈ S j₀, (p : ℝ) := by
              refine prod_le_prod_nonneg (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
              have hp_in := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₀ hj₀)).1 hp)).2
              have hexp_le : Real.exp T ≤ Real.exp (Λ j₀) := Real.exp_le_exp.mpr (hΛT j₀)
              linarith [hp_in.2.2.1]
    exact hprod_ge.trans hle_c
  exact ⟨hsq, hcopH, hcard, hmemP, hge⟩

lemma abs_moebius_real_le_one (x : ℕ) : |(ArithmeticFunction.moebius x : ℝ)| ≤ 1 := by
  have hi : |(ArithmeticFunction.moebius x : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast hi

open Classical in
lemma KA_herm {J k D Y : ℕ} {V : ℝ} {η : ℝ → ℝ}
    (_hD : 1 ≤ D)
    {A_Y : Finset ℕ}
    {H_min : ℤ → ℕ → ℕ → ℂ} (hHmin_symm : ∀ t a b, H_min (-t) b a = star (H_min t a b))
    {goodState : ℕ → ℝ → Prop} [∀ c r, Decidable (goodState c r)] {r_fib : (ℕ × ℕ) → ℝ}
    (u u' : (ℕ × ℕ) × ℕ) :
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let K_A := fun (u u' : (ℕ × ℕ) × ℕ) =>
      if goodState u.2 (r_fib u.1) ∧ goodState u'.2 (r_fib u'.1) then K_T u u' else 0
    K_A u' u = star (K_A u u') := by
  intro K_T K_A
  dsimp only [K_A, K_T]
  by_cases hg : goodState u.2 (r_fib u.1) ∧ goodState u'.2 (r_fib u'.1)
  · simp only [hg.1, hg.2, and_self, ↓reduceIte]
    set d := Nat.gcd u.2 u'.2
    have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
    set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
      dsimp only [detv]; ring
    simp only [hd_symm, hdet_symm]
    by_cases hcond : u.2 / d ∈ A_Y ∧ u'.2 / d ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv
    · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
      simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hneg_dvd,
        and_self, ↓reduceIte]
      have hd0 : (d : ℤ) ≠ 0 := by have := hcond.2.2.1; omega
      have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := by
        rcases hcond.2.2.2.2 with ⟨w, hw⟩
        rw [hw, show -((d : ℤ) * w) = (d : ℤ) * (-w) by ring,
          Int.mul_ediv_cancel_left _ hd0, Int.mul_ediv_cancel_left _ hd0]
      rw [hdiv_neg, hHmin_symm (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
      simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal]
      ring
    · have hcond' : ¬ (u'.2 / d ∈ A_Y ∧ u.2 / d ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ (-detv)) := by
        intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
      simp only [hcond, hcond', ↓reduceIte, star_zero]
  · have hg' : ¬ (goodState u'.2 (r_fib u'.1) ∧ goodState u.2 (r_fib u.1)) :=
      fun h => hg ⟨h.2, h.1⟩
    simp only [hg, hg', ↓reduceIte, star_zero]

/-! Region Defs -/

-- Per-cell base-point count supplied by the fiber equidistribution theorem
-- (box A = D*Y*M, B0 = N0, S = c*a, line data (1,0) on p | c and (j0, j1) on p | a,
-- r-window [i/G, (i+1)/G]).
open Classical in
def CellProp (H : ℕ) (δ c₀ C_F : ℝ) : Prop :=
  ∀ D Y M N₀ c a G i : ℕ, ∀ j₁ j₀ : ℤ,
    1 ≤ D → 1 ≤ Y → (H : ℝ) ^ δ ≤ (M : ℝ) →
    (H : ℝ) ^ δ ≤ (N₀ : ℝ) →
    (H : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
    Squarefree c → Squarefree a → Nat.Coprime c a → Nat.Coprime c H → Nat.Coprime a H →
    ((c * a : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀ →
    (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) →
    1 ≤ G → i < G →
    ((((Finset.range H) ×ˢ (Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ
        Finset.Icc N₀ (2 * N₀))).filter
      (fun t : ℕ × (ℕ × ℕ) =>
        (H : ℤ) ∣ (t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ) ∧
        Int.gcd (t.2.1 : ℤ) (((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ)) = 1 ∧
        c ∣ t.2.1 ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) +
          j₁ * ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) : ZMod t.2.1)⁻¹).val : ℕ) : ℤ) ∧
        (i : ℝ) / (G : ℝ) ≤
          (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ∧
        (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ≤ ((i : ℝ) + 1) / (G : ℝ))).card : ℝ) ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀))

-- Upper bound for the number of bad cells (main density times G plus a lower-order term).
noncomputable def NBmaxB (k J Y D G : ℕ) (T K : ℝ) : ℝ :=
  (G : ℝ) * (10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) *
        Real.exp (-(1 / 12) * T)) +
    100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) *
      Real.exp (10 * K)

-- The final normalised bound: RS ≤ D*Y*M*N0 * PhiB.
noncomputable def PhiB (H k J Y D G : ℕ) (T K A₀ c₀ C_F V κ : ℝ) : ℝ :=
  180 * (1 + 176 * Real.log (H : ℝ) ^ (3 * A₀)) * (NBmaxB k J Y D G T K / (G : ℝ)) +
    κ * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * Real.log (H : ℝ) ^ (3 * A₀)) / V * 18 *
      NBmaxB k J Y D G T K * C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)

-- Coordinates (b, a, m, j0) of u' relative to the base point u in the fiber α,
-- where j1 = d * m, d = gcd(c, c'), z = (y - α x)/H, x0 = z⁻¹ mod x, z0 = (z x0 - 1)/x,
-- j1 = z x' - x z', j0 = x0 z' - z0 x'.
def tupleOf (H α : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℕ × ℕ × ℤ × ℤ :=
  let d := Nat.gcd u.2 u'.2
  let x : ℤ := (u.1.1 : ℤ)
  let x' : ℤ := (u'.1.1 : ℤ)
  let zz : ℤ := ((u.1.2 : ℤ) - (α : ℤ) * x) / (H : ℤ)
  let zz' : ℤ := ((u'.1.2 : ℤ) - (α : ℤ) * x') / (H : ℤ)
  let x₀ : ℤ := ((((zz : ZMod u.1.1)⁻¹).val : ℕ) : ℤ)
  let z₀ : ℤ := (zz * x₀ - 1) / x
  let j₁ : ℤ := zz * x' - x * zz'
  let j₀ : ℤ := x₀ * zz' - z₀ * x'
  (u.2 / d, u'.2 / d, j₁ / (d : ℤ), j₀)

end KcThm26.BadB

end SourcePart001

