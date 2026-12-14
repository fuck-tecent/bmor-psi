import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.SelbergEffectiveLower

namespace Conjectures.Goldbach.AlpogeLiuChenMixedSelbergDenominatorAux

noncomputable def cE (E : Finset ℕ) : ℝ := ∏ p ∈ E, 1/((p : ℝ)-2)

noncomputable def N (H : Finset ℕ) (lam : ℝ) : ℝ :=
  ∑ E ∈ H.powerset, cE E * max 0 (lam - ∑ p ∈ E, Real.log (p : ℝ))

noncomputable def γ (H : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ H then (2 : ℝ)/((p : ℝ)-2) else 1/((p : ℝ)-1)

noncomputable def W (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g p

noncomputable def T (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ)^2 * W g d

noncomputable def A (g : ℕ → ℝ) (q n : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ q ∣ d),
    (ArithmeticFunction.moebius d : ℝ)^2 * W g d

theorem three_le {p : ℕ} (hp : p.Prime) (ho : Odd p) : (3 : ℝ) ≤ (p : ℝ) := by
  have h2 := hp.two_le
  rcases ho with ⟨k, hk⟩
  have : 3 ≤ p := by omega
  exact_mod_cast this

theorem γ_nonneg (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) (p : ℕ) (hp : p.Prime) :
    0 ≤ γ H p := by
  unfold γ
  split_ifs with h
  · have := three_le (hH p h).1 (hH p h).2
    exact div_nonneg (by norm_num) (by linarith)
  · have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    exact div_nonneg (by norm_num) (by linarith)

theorem W_nonneg (g : ℕ → ℝ) (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) (d : ℕ) : 0 ≤ W g d :=
  Finset.prod_nonneg (fun p hp => hg p (Nat.prime_of_mem_primeFactors hp))

theorem term_nonneg (g : ℕ → ℝ) (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) (d : ℕ) :
    0 ≤ (ArithmeticFunction.moebius d : ℝ)^2 * W g d :=
  mul_nonneg (sq_nonneg _) (W_nonneg g hg d)

theorem A_mono (g : ℕ → ℝ) (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) (q : ℕ) {m n : ℕ}
    (h : m ≤ n) : A g q m ≤ A g q n := by
  unfold A
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨hd.1.1, hd.1.2.trans h⟩, hd.2⟩
  · intro d _ _
    exact term_nonneg g hg d

theorem A_congr (g g' : ℕ → ℝ) (q : ℕ) (h : ∀ p, p ≠ q → g p = g' p) (n : ℕ) :
    A g q n = A g' q n := by
  unfold A
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_filter] at hd
  congr 1
  unfold W
  apply Finset.prod_congr rfl
  intro p hp
  apply h
  rintro rfl
  exact hd.2 (Nat.dvd_of_mem_primeFactors hp)

theorem term_mul (g : ℕ → ℝ) (q : ℕ) (hq : q.Prime) (m : ℕ) :
    (ArithmeticFunction.moebius (q*m) : ℝ)^2 * W g (q*m) =
      if ¬ q ∣ m then g q * ((ArithmeticFunction.moebius m : ℝ)^2 * W g m) else 0 := by
  by_cases hqm : q ∣ m
  · rw [if_neg (not_not.mpr hqm)]
    have hns : ¬ Squarefree (q*m) := by
      intro hs
      have := hs q (mul_dvd_mul_left q hqm)
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp this)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
    simp
  · rw [if_pos hqm]
    have hcop : Nat.Coprime q m := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqm
    have hmu : ArithmeticFunction.moebius (q*m) = -ArithmeticFunction.moebius m := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hq]
      ring
    have hW : W g (q*m) = g q * W g m := by
      unfold W
      rw [Nat.Coprime.primeFactors_mul hcop, hq.primeFactors, Finset.prod_union,
        Finset.prod_singleton]
      exact Finset.disjoint_singleton_left.mpr
        (fun h => hqm (Nat.dvd_of_mem_primeFactors h))
    rw [hmu, hW]
    push_cast
    ring

theorem T_split (g : ℕ → ℝ) (q : ℕ) (hq : q.Prime) (n : ℕ) :
    T g n = A g q n + g q * A g q (n / q) := by
  unfold T A
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun d => ¬ q ∣ d)]
  congr 1
  have hR : g q * ∑ m ∈ (Finset.Icc 1 (n/q)).filter (fun m => ¬ q ∣ m),
      (ArithmeticFunction.moebius m : ℝ)^2 * W g m =
      ∑ m ∈ Finset.Icc 1 (n/q), (ArithmeticFunction.moebius (q*m) : ℝ)^2 * W g (q*m) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    exact (term_mul g q hq m).symm
  rw [hR]
  symm
  apply Finset.sum_bij (fun m _ => q*m)
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    have h1 := (Nat.le_div_iff_mul_le hq.pos).mp hm.2
    have h2 : 0 < q * m := Nat.mul_pos hq.pos (by omega)
    exact ⟨⟨h2, by rw [mul_comm]; exact h1⟩, not_not.mpr (dvd_mul_right q m)⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hq.pos h
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨m, rfl⟩ := not_not.mp hd.2
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        simp at hd
      · exact h
    · exact (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [mul_comm]; exact hd.1.2)
  · intro m _
    rfl

theorem N_insert (H : Finset ℕ) (q : ℕ) (hq : q ∉ H) (lam : ℝ) :
    N (insert q H) lam = N H lam + 1/((q : ℝ)-2) * N H (lam - Real.log (q : ℝ)) := by
  unfold N
  rw [Finset.sum_powerset_insert hq, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro E hE
  have hqE : q ∉ E := fun h => hq (Finset.mem_powerset.mp hE h)
  unfold cE
  rw [Finset.prod_insert hqE, Finset.sum_insert hqE]
  have e : lam - (Real.log (q : ℝ) + ∑ p ∈ E, Real.log (p : ℝ)) =
      lam - Real.log (q : ℝ) - ∑ p ∈ E, Real.log (p : ℝ) := by ring
  rw [e]
  ring

theorem N_le_T (hbase : ∀ x : ℝ, 0 < x → max 0 (Real.log x) ≤ T (γ ∅) ⌊x⌋₊)
    (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) :
    ∀ x : ℝ, 0 < x → N H (Real.log x) ≤ T (γ H) ⌊x⌋₊ := by
  induction H using Finset.induction_on with
  | empty =>
    intro x hx
    have e : N ∅ (Real.log x) = max 0 (Real.log x) := by simp [N, cE]
    rw [e]
    exact hbase x hx
  | @insert q H hqH ih =>
    intro x hx
    have hq := hH q (Finset.mem_insert_self q H)
    have hH' : ∀ p ∈ H, p.Prime ∧ Odd p := fun p hp => hH p (Finset.mem_insert_of_mem hp)
    have ih' := ih hH'
    have hq3 := three_le hq.1 hq.2
    have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
    have hgnn := γ_nonneg H hH'
    have ih1 := ih' x hx
    have ih2 := ih' (x/(q : ℝ)) (div_pos hx hqpos)
    rw [Nat.floor_div_natCast, Real.log_div hx.ne' hqpos.ne'] at ih2
    rw [T_split (γ H) q hq.1] at ih1 ih2
    have hcong : ∀ p, p ≠ q → γ (insert q H) p = γ H p := by
      intro p hp
      simp [γ, Finset.mem_insert, hp]
    have hg1 : γ (insert q H) q = 2/((q : ℝ)-2) := by simp [γ]
    have hg2 : γ H q = 1/((q : ℝ)-1) := by simp [γ, hqH]
    rw [N_insert H q hqH, T_split (γ (insert q H)) q hq.1,
      A_congr (γ (insert q H)) (γ H) q hcong, A_congr (γ (insert q H)) (γ H) q hcong, hg1]
    rw [hg2] at ih1 ih2
    have hmono := A_mono (γ H) hgnn q (Nat.div_le_self (⌊x⌋₊ / q) q)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1/((q : ℝ)-2) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1/((q : ℝ)-1) := ⟨_, rfl⟩
    have htpos : 0 < t := by rw [ht]; exact div_pos one_pos (by linarith)
    have hspos : 0 < s := by rw [hs]; exact div_pos one_pos (by linarith)
    have e1 : s + t + t*s = 2*t := by
      rw [ht, hs]
      have h1 : (q : ℝ) - 2 ≠ 0 := by linarith
      have h2 : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have e2 : (2 : ℝ)/((q : ℝ)-2) = 2*t := by rw [ht]; ring
    rw [e2, ← ht]
    rw [← hs] at ih1 ih2
    have h2 := mul_le_mul_of_nonneg_left ih2 htpos.le
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hspos.le) htpos.le
    have e3 : A (γ H) q ⌊x⌋₊ + s * A (γ H) q (⌊x⌋₊ / q) +
        t * (A (γ H) q (⌊x⌋₊ / q) + s * A (γ H) q (⌊x⌋₊ / q)) =
        A (γ H) q ⌊x⌋₊ + 2*t * A (γ H) q (⌊x⌋₊ / q) := by
      rw [← e1]
      ring
    linarith

theorem sum_cE (H : Finset ℕ) : ∑ E ∈ H.powerset, cE E = ∏ p ∈ H, (1 + 1/((p : ℝ)-2)) := by
  unfold cE
  rw [Finset.prod_one_add]

theorem moment (H : Finset ℕ) (a : ℕ → ℝ) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) :
    ∑ E ∈ H.powerset, cE E * (∑ p ∈ E, a p) =
      (∏ p ∈ H, (1 + 1/((p : ℝ)-2))) * ∑ p ∈ H, a p/((p : ℝ)-1) := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert q H hqH ih =>
    have hq := hH q (Finset.mem_insert_self q H)
    have hH' : ∀ p ∈ H, p.Prime ∧ Odd p := fun p hp => hH p (Finset.mem_insert_of_mem hp)
    have hq3 := three_le hq.1 hq.2
    have h1 : (q : ℝ) - 2 ≠ 0 := by linarith
    have h2 : (q : ℝ) - 1 ≠ 0 := by linarith
    rw [Finset.sum_powerset_insert hqH, ih hH', Finset.prod_insert hqH, Finset.sum_insert hqH]
    have hsum : ∑ E ∈ H.powerset, cE (insert q E) * (∑ p ∈ insert q E, a p) =
        1/((q : ℝ)-2) * a q * (∏ p ∈ H, (1 + 1/((p : ℝ)-2))) +
        1/((q : ℝ)-2) * ((∏ p ∈ H, (1 + 1/((p : ℝ)-2))) * ∑ p ∈ H, a p/((p : ℝ)-1)) := by
      rw [← ih hH', ← sum_cE H, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro E hE
      have hqE : q ∉ E := fun h => hqH (Finset.mem_powerset.mp hE h)
      unfold cE
      rw [Finset.prod_insert hqE, Finset.sum_insert hqE]
      ring
    rw [hsum]
    field_simp
    ring

theorem V_mul (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) :
    (∏ p ∈ H, ((p : ℝ)-2)/((p : ℝ)-1)) * ∏ p ∈ H, (1 + 1/((p : ℝ)-2)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p hp
  have hq3 := three_le (hH p hp).1 (hH p hp).2
  have h1 : (p : ℝ) - 2 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem prob_eq (H E : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) (hE : E ⊆ H) :
    (∏ p ∈ E, 1/((p : ℝ)-1)) *
        (∏ p ∈ (H.filter (fun q => q ∉ E)), (1 - 1 / ((p : ℝ) - 1))) =
      (∏ p ∈ H, ((p : ℝ)-2)/((p : ℝ)-1)) * cE E := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not H (fun q => q ∈ E)
    (fun p => ((p : ℝ)-2)/((p : ℝ)-1))
  have hfe : H.filter (fun q => q ∈ E) = E := by
    rw [Finset.filter_mem_eq_inter]
    exact Finset.inter_eq_right.mpr hE
  rw [hfe] at hsplit
  rw [← hsplit]
  have h1 : ∏ p ∈ E, 1/((p : ℝ)-1) =
      (∏ p ∈ E, ((p : ℝ)-2)/((p : ℝ)-1)) * cE E := by
    unfold cE
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hq3 := three_le (hH p (hE hp)).1 (hH p (hE hp)).2
    have h1 : (p : ℝ) - 2 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have h2 : ∏ p ∈ (H.filter (fun q => q ∉ E)), (1 - 1 / ((p : ℝ) - 1)) =
      ∏ p ∈ (H.filter (fun q => q ∉ E)), ((p : ℝ)-2)/((p : ℝ)-1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpH := (Finset.mem_filter.mp hp).1
    have hq3 := three_le (hH p hpH).1 (hH p hpH).2
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h1, h2]
  ring

theorem cE_nonneg (H E : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) (hE : E ⊆ H) :
    0 ≤ cE E := by
  unfold cE
  apply Finset.prod_nonneg
  intro p hp
  have hq3 := three_le (hH p (hE hp)).1 (hH p (hE hp)).2
  exact div_nonneg zero_le_one (by linarith)

theorem V_nonneg (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) :
    0 ≤ ∏ p ∈ H, ((p : ℝ)-2)/((p : ℝ)-1) := by
  apply Finset.prod_nonneg
  intro p hp
  have hq3 := three_le (hH p hp).1 (hH p hp).2
  exact div_nonneg (by linarith) (by linarith)

theorem N_lower (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) (lam : ℝ) :
    (∏ p ∈ H, (1 + 1/((p : ℝ)-2))) * (lam - ∑ p ∈ H, Real.log (p : ℝ)/((p : ℝ)-1)) ≤
      N H lam := by
  have h1 : ∑ E ∈ H.powerset, cE E * (lam - ∑ p ∈ E, Real.log (p : ℝ)) ≤ N H lam := by
    unfold N
    apply Finset.sum_le_sum
    intro E hE
    exact mul_le_mul_of_nonneg_left (le_max_right _ _)
      (cE_nonneg H E hH (Finset.mem_powerset.mp hE))
  have h2 : ∑ E ∈ H.powerset, cE E * (lam - ∑ p ∈ E, Real.log (p : ℝ)) =
      (∏ p ∈ H, (1 + 1/((p : ℝ)-2))) * (lam - ∑ p ∈ H, Real.log (p : ℝ)/((p : ℝ)-1)) := by
    have e : ∀ E ∈ H.powerset, cE E * (lam - ∑ p ∈ E, Real.log (p : ℝ)) =
        cE E * lam - cE E * (∑ p ∈ E, Real.log (p : ℝ)) := fun E _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_cE,
      moment H (fun p => Real.log (p : ℝ)) hH]
    ring
  rw [← h2]
  exact h1

theorem N_ge (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) (lam : ℝ) : lam ≤ N H lam := by
  have h1 : cE ∅ * max 0 (lam - ∑ p ∈ (∅ : Finset ℕ), Real.log (p : ℝ)) ≤ N H lam := by
    unfold N
    exact Finset.single_le_sum
      (f := fun E => cE E * max 0 (lam - ∑ p ∈ E, Real.log (p : ℝ)))
      (fun E hE => mul_nonneg (cE_nonneg H E hH (Finset.mem_powerset.mp hE)) (le_max_left _ _))
      (Finset.empty_mem_powerset H)
  have h2 : cE ∅ * max 0 (lam - ∑ p ∈ (∅ : Finset ℕ), Real.log (p : ℝ)) = max 0 lam := by
    simp [cE]
  rw [h2] at h1
  exact (le_max_right 0 lam).trans h1

theorem parts (hbase : ∀ x : ℝ, 0 < x → max 0 (Real.log x) ≤ T (γ ∅) ⌊x⌋₊)
    (H : Finset ℕ) (R : ℝ) (hR : 1 ≤ R) (hH : ∀ p ∈ H, p.Prime ∧ Odd p) :
    (Real.log R - ∑ p ∈ H, Real.log (p : ℝ)/((p : ℝ)-1)) ≤
        ∑ E ∈ H.powerset, ((∏ p ∈ E, 1/((p : ℝ)-1)) *
          (∏ p ∈ (H.filter (fun q => q ∉ E)), (1 - 1 / ((p : ℝ) - 1)))) *
          max 0 (Real.log R - ∑ p ∈ E, Real.log (p : ℝ)) ∧
      (∑ E ∈ H.powerset, ((∏ p ∈ E, 1/((p : ℝ)-1)) *
          (∏ p ∈ (H.filter (fun q => q ∉ E)), (1 - 1 / ((p : ℝ) - 1)))) *
          max 0 (Real.log R - ∑ p ∈ E, Real.log (p : ℝ))) ≤
        (∏ p ∈ H, ((p : ℝ)-2)/((p : ℝ)-1)) * T (γ H) ⌊R⌋₊ ∧
      Real.log R ≤ T (γ H) ⌊R⌋₊ := by
  have hM : (∑ E ∈ H.powerset, ((∏ p ∈ E, 1/((p : ℝ)-1)) *
          (∏ p ∈ (H.filter (fun q => q ∉ E)), (1 - 1 / ((p : ℝ) - 1)))) *
          max 0 (Real.log R - ∑ p ∈ E, Real.log (p : ℝ))) =
      (∏ p ∈ H, ((p : ℝ)-2)/((p : ℝ)-1)) * N H (Real.log R) := by
    unfold N
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E hE
    rw [prob_eq H E hH (Finset.mem_powerset.mp hE)]
    ring
  have hNT := N_le_T hbase H hH R (by linarith)
  have hV := V_nonneg H hH
  rw [hM]
  refine ⟨?_, mul_le_mul_of_nonneg_left hNT hV, (N_ge H hH _).trans hNT⟩
  have h1 := mul_le_mul_of_nonneg_left (N_lower H hH (Real.log R)) hV
  rw [← mul_assoc, V_mul H hH, one_mul] at h1
  exact h1

theorem T_empty_eq (x : ℝ) :
    T (γ ∅) ⌊x⌋₊ = AnalyticNumberTheory.SieveMethods.selbergDenominator x := by
  unfold T AnalyticNumberTheory.SieveMethods.selbergDenominator
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hs : Squarefree d
  · rw [if_pos hs]
    have hmu : ((ArithmeticFunction.moebius d : ℤ) : ℝ)^2 = 1 := by
      have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
      exact_mod_cast h
    rw [hmu, one_mul]
    have hd0 : d ≠ 0 := hs.ne_zero
    have hphi : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
      have h1 := Nat.totient_mul_prod_primeFactors d
      rw [Nat.prod_primeFactors_of_squarefree hs] at h1
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) (by rw [mul_comm]; exact h1)
    unfold W γ
    rw [hphi, Nat.cast_prod, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    simp [Nat.cast_sub hp1]
  · rw [if_neg hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp

theorem base (x : ℝ) (hx : 0 < x) : max 0 (Real.log x) ≤ T (γ ∅) ⌊x⌋₊ := by
  have hnn : ∀ p : ℕ, p.Prime → 0 ≤ γ ∅ p := γ_nonneg ∅ (by simp)
  have hT0 : 0 ≤ T (γ ∅) ⌊x⌋₊ := Finset.sum_nonneg (fun d _ => term_nonneg _ hnn d)
  apply max_le hT0
  rcases lt_or_ge x 6 with h6 | h6
  · rcases lt_or_ge x 1 with h1 | h1
    · exact (Real.log_nonpos hx.le h1.le).trans hT0
    · rcases lt_or_ge x 2 with h2 | h2
      · have hmem : 1 ∈ Finset.Icc 1 ⌊x⌋₊ :=
          Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast h1)⟩
        have hs : (ArithmeticFunction.moebius 1 : ℝ)^2 * W (γ ∅) 1 ≤ T (γ ∅) ⌊x⌋₊ := by
          unfold T
          exact Finset.single_le_sum
            (f := fun d => (ArithmeticFunction.moebius d : ℝ)^2 * W (γ ∅) d)
            (fun d _ => term_nonneg _ hnn d) hmem
        have e : (ArithmeticFunction.moebius 1 : ℝ)^2 * W (γ ∅) 1 = 1 := by simp [W]
        have hl := Real.log_le_sub_one_of_pos hx
        linarith
      · have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h2)
        have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 ⌊x⌋₊ := by
          intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rw [Finset.mem_Icc]
          omega
        have hs : ∑ d ∈ ({1, 2} : Finset ℕ),
            (ArithmeticFunction.moebius d : ℝ)^2 * W (γ ∅) d ≤ T (γ ∅) ⌊x⌋₊ := by
          unfold T
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun d _ _ => term_nonneg _ hnn d)
        have e : ∑ d ∈ ({1, 2} : Finset ℕ),
            (ArithmeticFunction.moebius d : ℝ)^2 * W (γ ∅) d = 2 := by
          rw [Finset.sum_pair (by norm_num)]
          simp [W, γ, Nat.prime_two.primeFactors,
            ArithmeticFunction.moebius_apply_prime Nat.prime_two]
          norm_num
        have hl : Real.log x ≤ 2 := by
          rw [Real.log_le_iff_le_exp hx]
          have he := Real.exp_one_gt_d9
          have h2e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]
            norm_num
          have h7 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
          linarith
        linarith
  · rw [T_empty_eq]
    have h := AnalyticNumberTheory.SieveMethods.selbergDenominator_ge_log_surplus h6
    linarith

end Conjectures.Goldbach.AlpogeLiuChenMixedSelbergDenominatorAux

theorem Conjectures.Goldbach.AlpogeLiuChenMixedSelbergDenominator : (by
  classical
  exact
    let V := fun (H : Finset ℕ) => ∏ p ∈ H, ((p : ℝ)-2)/((p : ℝ)-1)
    let G := fun (H : Finset ℕ) (R : ℝ) =>
      ∑ d ∈ Finset.Icc 1 ⌊R⌋₊,
        (ArithmeticFunction.moebius d : ℝ)^2 *
          (∏ p ∈ d.primeFactors,
            if p ∈ H then (2 : ℝ)/((p : ℝ)-2) else 1/((p : ℝ)-1))
    let prob := fun (H E : Finset ℕ) =>
      (∏ p ∈ E, 1/((p : ℝ)-1)) *
        (∏ p ∈ (H.filter (fun q => q ∉ E)), (1 - 1 / ((p : ℝ) - 1)))
    ∀ (H : Finset ℕ) (R : ℝ), 1 ≤ R →
      (∀ p ∈ H, p.Prime ∧ Odd p) →
      let M := ∑ E ∈ H.powerset,
        prob H E * max 0 (Real.log R - ∑ p ∈ E, Real.log (p : ℝ))
      (Real.log R - ∑ p ∈ H, Real.log (p : ℝ)/((p : ℝ)-1)) ≤ M ∧
      M ≤ V H * G H R ∧ Real.log R ≤ G H R) := by
  intro V G prob H R hR hH M
  exact Conjectures.Goldbach.AlpogeLiuChenMixedSelbergDenominatorAux.parts Conjectures.Goldbach.AlpogeLiuChenMixedSelbergDenominatorAux.base H R hR hH
