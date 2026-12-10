import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118

/-!
# Proposition 11.8, Type II part (KOB)

`T3(F) ≪ N L^(1 - AH) + N^(1 - λ/2)`.

* Terms where `d r` shares a prime `l` with `N`: since `F(v) ≠ 0` forces `l` to be the large
  prime `P⁺((N - v)/a) > N^λ`, there are few of them; with `|F| ≤ 2^ω ≤ N^(λ/10)` and a harmonic
  count of pairs `(d, r)` with `l ∣ d r` they give `O(N^(1 - λ/2))`.
* The other terms: dyadic blocks `(U 2^i, U 2^(i+1)]` for `d` and `r`; only `O_η(L)` pairs of
  blocks meet `I`, and each is bounded by `HypHT`.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace TypeII

/-! ## Elementary lemmas -/

lemma sum_Ioc_dyadic (f : ℕ → ℂ) (U : ℕ) (K : ℕ) :
    ∑ x ∈ Ioc U (U * 2 ^ (K + 1)), f x
      = ∑ i ∈ range (K + 1), ∑ x ∈ Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), f x := by
  induction K with
  | zero => simp [mul_comm]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : U ≤ U * 2 ^ (K + 1) := Nat.le_mul_of_pos_right U (by positivity)
    have h2 : U * 2 ^ (K + 1) ≤ U * 2 ^ (K + 1 + 1) :=
      Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← Finset.sum_Ioc_consecutive f h1 h2,
      show 2 * (U * 2 ^ (K + 1)) = U * 2 ^ (K + 1 + 1) by ring]

lemma V_nonneg_le (lam : ℝ) (N r : ℕ) :
    0 ≤ (∑ l ∈ r.divisors.filter (fun l : ℕ => (N:ℝ) ^ (lam / 10) < (l:ℝ)),
        ArithmeticFunction.vonMangoldt l) ∧
    (∑ l ∈ r.divisors.filter (fun l : ℕ => (N:ℝ) ^ (lam / 10) < (l:ℝ)),
        ArithmeticFunction.vonMangoldt l) ≤ Real.log r := by
  constructor
  · exact Finset.sum_nonneg (fun l _ => ArithmeticFunction.vonMangoldt_nonneg)
  · rw [← ArithmeticFunction.vonMangoldt_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun l _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma V_cast (lam : ℝ) (N r : ℕ) :
    (∑ l ∈ r.divisors.filter (fun l : ℕ => (N:ℝ) ^ (lam / 10) < (l:ℝ)),
        ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ))
      = (((∑ l ∈ r.divisors.filter (fun l : ℕ => (N:ℝ) ^ (lam / 10) < (l:ℝ)),
        ArithmeticFunction.vonMangoldt l : ℝ)) : ℂ) := by
  push_cast; rfl

lemma rough_iff (z : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    (∀ p ∈ d.primeFactors, z < (p:ℝ)) ↔ z < (d.minFac : ℝ) := by
  have hd1 : d ≠ 1 := by omega
  have hd0 : d ≠ 0 := by omega
  constructor
  · intro h
    exact h _ (Nat.mem_primeFactors.2 ⟨Nat.minFac_prime hd1, Nat.minFac_dvd d, hd0⟩)
  · intro h p hp
    have hp' := Nat.mem_primeFactors.1 hp
    have : d.minFac ≤ p := Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
    have : (d.minFac : ℝ) ≤ p := by exact_mod_cast this
    linarith

lemma mu_Rz_eq (ζ : ℝ) (N : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rzf (zcut ζ N) d = ((nuz ζ N d : ℝ) : ℂ) := by
  unfold Rzf nuz
  have hd1 : d ≠ 1 := by omega
  by_cases h : zcut ζ N < (d.minFac : ℝ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((rough_iff _ hd).2 h)),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inr h))]
    simp
  · have h3 : ¬ (∀ p ∈ d.primeFactors, zcut ζ N < (p:ℝ)) := fun h' => h ((rough_iff _ hd).1 h')
    simp only [h3, hd1, h, or_self, ite_false]
    simp

lemma norm_Rzf_le (z : ℝ) (n : ℕ) : ‖Rzf z n‖ ≤ 1 := by
  unfold Rzf; split_ifs <;> simp

lemma abs_cLam_le (lam : ℝ) (N : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, |cs d| ≤ 1) (n : ℕ) :
    |cLam lam N cs n| ≤ 1 := by
  unfold cLam; split_ifs
  · exact hcs _
  · simp

/-- the large prime that a common prime factor of `v` and `N` must be -/
lemma bad_prime (lam : ℝ) (N : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, cs d ≠ 0 → Nat.Coprime d N)
    (a v l : ℕ) (haN : Nat.Coprime a N) (hav : a ∣ N - v)
    (hc : cLam lam N cs ((N - v) / a) ≠ 0) (hl : l.Prime) (hlN : l ∣ N) (hlv : l ∣ v)
    (h1 : 1 ≤ (N:ℝ) ^ lam) : (N:ℝ) ^ lam < (l:ℝ) := by
  set k := (N - v) / a with hkdef
  unfold cLam at hc
  by_cases hP : (N:ℝ) ^ lam < (Pplus k : ℝ)
  · simp only [hP, ite_true] at hc
    have hcop := hcs _ hc
    have hk : N - v = a * k := (Nat.mul_div_cancel' hav).symm
    have hlk : l ∣ a * k := hk ▸ Nat.dvd_sub hlN hlv
    have hla : ¬ l ∣ a := fun h => hl.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h haN) hlN)
    have hlk' : l ∣ k := (hl.dvd_mul.1 hlk).resolve_left hla
    have hne : k.primeFactors.Nonempty := by
      by_contra hemp
      have : Pplus k = 1 := by unfold Pplus; simp only [hemp, dite_false]
      rw [this] at hP
      push_cast at hP
      linarith
    have hPdef : Pplus k = k.primeFactors.max' hne := by unfold Pplus; simp only [hne, dite_true]
    have hPmem : Pplus k ∈ k.primeFactors := hPdef ▸ Finset.max'_mem _ _
    have hPm := Nat.mem_primeFactors.1 hPmem
    have hkP : k = Pplus k * (k / Pplus k) := (Nat.mul_div_cancel' hPm.2.1).symm
    have hl2 : l ∣ Pplus k * (k / Pplus k) := hkP ▸ hlk'
    rcases hl.dvd_mul.1 hl2 with h | h
    · have : l = Pplus k := (Nat.prime_dvd_prime_iff_eq hl hPm.1).1 h
      rw [this]; exact hP
    · exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h hcop) hlN) hl.one_lt.ne'
  · simp only [hP, ite_false] at hc
    exact absurd rfl hc

/-! ## Counting lemmas -/

lemma card_A_dvd (ζ : ℝ) (N : ℕ) (Aset : Finset ℕ) (hA : AdmA ζ N Aset) (m : ℕ) (hm : m ≠ 0) :
    (Aset.filter (fun a => a ∣ m)).card
      ≤ 2 ^ (m.primeFactors.filter (fun p : ℕ => Real.log (N:ℝ) < (p:ℝ))).card := by
  set S := m.primeFactors.filter (fun p : ℕ => Real.log (N:ℝ) < (p:ℝ))
  calc (Aset.filter (fun a => a ∣ m)).card ≤ S.powerset.card := by
        apply Finset.card_le_card_of_injOn Nat.primeFactors
        · intro a ha
          have ha' := Finset.mem_filter.1 ha
          rw [Finset.mem_coe, Finset.mem_powerset]
          intro p hp
          refine Finset.mem_filter.2 ⟨Nat.primeFactors_mono ha'.2 hm hp, ?_⟩
          exact ((hA.1 a ha'.1).2.2.2 p hp).1
        · intro a ha b hb hab
          have ha' := (hA.1 a (Finset.mem_filter.1 ha).1).2.1
          have hb' := (hA.1 b (Finset.mem_filter.1 hb).1).2.1
          rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb']
          rw [hab]
    _ = 2 ^ S.card := Finset.card_powerset S

lemma card_S_bound (N m : ℕ) (hm : m ≠ 0) (hmN : m ≤ N) (hL : 1 < Real.log (N:ℝ)) :
    ((m.primeFactors.filter (fun p : ℕ => Real.log (N:ℝ) < (p:ℝ))).card : ℝ)
        * Real.log (Real.log (N:ℝ)) ≤ Real.log (N:ℝ) := by
  set S := m.primeFactors.filter (fun p : ℕ => Real.log (N:ℝ) < (p:ℝ))
  set L := Real.log (N:ℝ)
  have hprod : (∏ p ∈ S, (p:ℝ)) ≤ (N:ℝ) := by
    have h1 : (∏ p ∈ S, p) ∣ m :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd m)
    have h2 : (∏ p ∈ S, p) ≤ N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h1).trans hmN
    rw [← Nat.cast_prod]; exact_mod_cast h2
  have hpow : L ^ S.card ≤ ∏ p ∈ S, (p:ℝ) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro _ _; linarith
    · intro p hp; exact (Finset.mem_filter.1 hp).2.le
  have hNpos : (0:ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; norm_num [L] at hL
    · exact_mod_cast h
  have := Real.log_le_log (by positivity) (hpow.trans hprod)
  rw [Real.log_pow] at this
  exact this

lemma harm_le (n : ℕ) : (∑ e ∈ Icc 1 n, (1:ℝ) / (e:ℝ)) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

lemma harm_le' (n N : ℕ) (hn : n ≤ N) : (∑ e ∈ Icc 1 n, (1:ℝ) / (e:ℝ)) ≤ 1 + Real.log N := by
  calc (∑ e ∈ Icc 1 n, (1:ℝ) / (e:ℝ)) ≤ ∑ e ∈ Icc 1 N, (1:ℝ) / (e:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hn)
          (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log N := harm_le N

lemma Icc_one_eq (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

lemma inner_count (N l d : ℕ) (hl : l.Prime) (hd : 1 ≤ d) :
    (∑ r ∈ Icc 1 N, (if l ∣ d * r ∧ d * r ≤ N then (1:ℝ) else 0))
      ≤ (if l ∣ d then (N:ℝ) / d else 0) + (N:ℝ) / ((d:ℝ) * l) := by
  rw [Finset.sum_boole]
  have hsub : (Icc 1 N).filter (fun r => l ∣ d * r ∧ d * r ≤ N)
      ⊆ ((Icc 1 (N / d)).filter (fun _ => l ∣ d)) ∪ ((Icc 1 (N / d)).filter (fun r => l ∣ r)) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    have hr2 : r ≤ N / d := (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact hr.2.2)
    rcases hl.dvd_mul.1 hr.2.1 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr.1.1, hr2⟩, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr.1.1, hr2⟩, h⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hlpos : (0:ℝ) < l := by exact_mod_cast hl.pos
  have h1 : (((Icc 1 (N / d)).filter (fun _ => l ∣ d)).card : ℝ) ≤ (if l ∣ d then (N:ℝ) / d else 0) := by
    by_cases h : l ∣ d
    · rw [Finset.filter_true_of_mem (fun _ _ => h), Nat.card_Icc]
      simp only [h, ite_true]
      simp only [add_tsub_cancel_right]
      exact Nat.cast_div_le
    · rw [Finset.filter_false_of_mem (fun _ _ => h)]
      simp only [h, ite_false]
      simp
  have h2 : (((Icc 1 (N / d)).filter (fun r => l ∣ r)).card : ℝ) ≤ (N:ℝ) / ((d:ℝ) * l) := by
    rw [Icc_one_eq, Nat.Ioc_filter_dvd_card_eq_div]
    calc (((N / d) / l : ℕ) : ℝ) ≤ ((N / d : ℕ) : ℝ) / l := Nat.cast_div_le
      _ ≤ ((N:ℝ) / d) / l := by gcongr; exact Nat.cast_div_le
      _ = (N:ℝ) / ((d:ℝ) * l) := by rw [div_div]
  calc (((Icc 1 N).filter (fun r => l ∣ d * r ∧ d * r ≤ N)).card : ℝ)
      ≤ (((Icc 1 (N / d)).filter (fun _ => l ∣ d)).card : ℝ)
        + (((Icc 1 (N / d)).filter (fun r => l ∣ r)).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := add_le_add h1 h2

lemma pair_count (N l : ℕ) (hl : l.Prime) :
    (∑ d ∈ Icc 1 N, ∑ r ∈ Icc 1 N, (if l ∣ d * r ∧ d * r ≤ N then (1:ℝ) else 0))
      ≤ 2 * ((N:ℝ) / l) * (1 + Real.log N) := by
  have hlpos : (0:ℝ) < l := by exact_mod_cast hl.pos
  have hNl : (0:ℝ) ≤ (N:ℝ) / l := by positivity
  calc (∑ d ∈ Icc 1 N, ∑ r ∈ Icc 1 N, (if l ∣ d * r ∧ d * r ≤ N then (1:ℝ) else 0))
      ≤ ∑ d ∈ Icc 1 N, ((if l ∣ d then (N:ℝ) / d else 0) + (N:ℝ) / ((d:ℝ) * l)) :=
        Finset.sum_le_sum (fun d hd => inner_count N l d hl (Finset.mem_Icc.1 hd).1)
    _ = (∑ d ∈ (Icc 1 N).filter (fun d => l ∣ d), (N:ℝ) / d)
          + ((N:ℝ) / l) * ∑ d ∈ Icc 1 N, (1:ℝ) / d := by
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        field_simp
    _ ≤ ((N:ℝ) / l) * (1 + Real.log N) + ((N:ℝ) / l) * (1 + Real.log N) := by
        apply add_le_add
        · have hsub : (Icc 1 N).filter (fun d => l ∣ d) ⊆ (Icc 1 (N / l)).image (fun e => l * e) := by
            intro d hd
            rw [Finset.mem_filter, Finset.mem_Icc] at hd
            obtain ⟨e, rfl⟩ := hd.2
            refine Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
            · rcases Nat.eq_zero_or_pos e with h | h
              · subst h; simp at hd
              · exact h
            · exact (Nat.le_div_iff_mul_le hl.pos).2 (by rw [mul_comm]; exact hd.1.2)
          calc (∑ d ∈ (Icc 1 N).filter (fun d => l ∣ d), (N:ℝ) / d)
              ≤ ∑ d ∈ (Icc 1 (N / l)).image (fun e => l * e), (N:ℝ) / d :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = ∑ e ∈ Icc 1 (N / l), (N:ℝ) / ((l * e : ℕ) : ℝ) := by
                rw [Finset.sum_image]
                intro x _ y _ hxy
                exact Nat.eq_of_mul_eq_mul_left hl.pos hxy
            _ = ((N:ℝ) / l) * ∑ e ∈ Icc 1 (N / l), (1:ℝ) / e := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro e _
                push_cast
                field_simp
            _ ≤ ((N:ℝ) / l) * (1 + Real.log N) :=
                mul_le_mul_of_nonneg_left (harm_le' _ _ (Nat.div_le_self _ _)) hNl
        · exact mul_le_mul_of_nonneg_left (harm_le N) hNl
    _ = 2 * ((N:ℝ) / l) * (1 + Real.log N) := by ring

lemma card_big (lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 1 < N) :
    ((N.primeFactors.filter (fun l : ℕ => (N:ℝ) ^ lam < (l:ℝ))).card : ℝ) ≤ 1 / lam := by
  set P := N.primeFactors.filter (fun l : ℕ => (N:ℝ) ^ lam < (l:ℝ))
  have hN1 : (1:ℝ) < N := by exact_mod_cast hN
  have hprod : (∏ p ∈ P, (p:ℝ)) ≤ (N:ℝ) := by
    have h1 : (∏ p ∈ P, p) ∣ N :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd N)
    rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (by omega) h1
  have hpow : ((N:ℝ) ^ lam) ^ P.card ≤ ∏ p ∈ P, (p:ℝ) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro _ _; positivity
    · intro p hp; exact (Finset.mem_filter.1 hp).2.le
  rw [← Real.rpow_mul_natCast (by positivity)] at hpow
  have h3 : (N:ℝ) ^ (lam * P.card) ≤ (N:ℝ) ^ (1:ℝ) := by rw [Real.rpow_one]; linarith
  rw [Real.rpow_le_rpow_left_iff hN1] at h3
  rw [le_div_iff₀ hlam]
  linarith

lemma card_spread (T : Finset ℕ) (D : ℕ) (h : ∀ a ∈ T, ∀ b ∈ T, a ≤ b → b - a < D) :
    T.card ≤ D := by
  by_cases hT : T.Nonempty
  · set a0 := T.min' hT
    have hsub : T ⊆ Ico a0 (a0 + D) := by
      intro b hb
      have h1 : a0 ≤ b := Finset.min'_le T b hb
      have h2 := h a0 (Finset.min'_mem T hT) b hb h1
      rw [Finset.mem_Ico]; omega
    calc T.card ≤ (Ico a0 (a0 + D)).card := Finset.card_le_card hsub
      _ = D := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.1 hT]; simp

lemma pow_spread (X w : ℝ) (j1 j2 : ℕ) (h12 : j1 ≤ j2) (h1 : X ≤ (2:ℝ) ^ j1)
    (h2 : (2:ℝ) ^ j2 < w * X) (hw : 0 < w) : j2 - j1 < Nat.log 2 (Nat.ceil w) + 1 := by
  have hsplit : (2:ℝ) ^ j2 = 2 ^ j1 * 2 ^ (j2 - j1) := by
    rw [← pow_add, Nat.add_sub_cancel' h12]
  have hpos : (0:ℝ) < 2 ^ j1 := by positivity
  have h3 : (2:ℝ) ^ (j2 - j1) < w := by
    have : (2:ℝ) ^ j1 * 2 ^ (j2 - j1) < (2:ℝ) ^ j1 * w := by
      rw [← hsplit]; nlinarith
    exact lt_of_mul_lt_mul_left this hpos.le
  have h4 : (2:ℝ) ^ (j2 - j1) < (Nat.ceil w : ℝ) := lt_of_lt_of_le h3 (Nat.le_ceil w)
  have h5 : 2 ^ (j2 - j1) < Nat.ceil w := by exact_mod_cast h4
  have h6 : Nat.ceil w < 2 ^ (Nat.log 2 (Nat.ceil w) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℕ) < 2)).1 (h5.trans h6)

/-! ## The function `F` -/

lemma Fv_ne_zero {lam η : ℝ} {N : ℕ} {Aset : Finset ℕ} {cs : ℕ → ℝ} {v : ℕ}
    (h : Fv lam η N Aset cs v ≠ 0) :
    η * (N:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ (1 - η) * (N:ℝ) ∧
      ∃ a ∈ Aset, a ∣ N - v ∧ cLam lam N cs ((N - v) / a) ≠ 0 := by
  unfold Fv at h
  by_cases hI : η * (N:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ (1 - η) * (N:ℝ)
  · simp only [hI, and_self, ite_true] at h
    refine ⟨hI.1, hI.2, ?_⟩
    have hs : (∑ a ∈ Aset.filter (fun a => a ∣ N - v), cLam lam N cs ((N - v) / a)) ≠ 0 := by
      intro h0; apply h; rw [h0]; simp
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2, hne⟩
  · simp only [hI, ite_false] at h
    exact absurd rfl h

lemma Fv_zero_of_gt {lam η : ℝ} (hη : 0 ≤ η) {N : ℕ} {Aset : Finset ℕ} {cs : ℕ → ℝ} {v : ℕ}
    (hv : N < v) : Fv lam η N Aset cs v = 0 := by
  by_contra h
  have h1 := (Fv_ne_zero h).2.1
  have h2 : (N:ℝ) < v := by exact_mod_cast hv
  have h3 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith

lemma norm_Fv_le {lam η : ℝ} (hη : 0 < η) {N : ℕ} (hN : 1 ≤ N) {Aset : Finset ℕ} {cs : ℕ → ℝ}
    (hcs : ∀ d, |cs d| ≤ 1) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ m, 1 ≤ m → m ≤ N → ((Aset.filter (fun a => a ∣ m)).card : ℝ) ≤ B) (v : ℕ) :
    ‖Fv lam η N Aset cs v‖ ≤ B := by
  unfold Fv
  by_cases hI : η * (N:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ (1 - η) * (N:ℝ)
  · simp only [hI, and_self, ite_true]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hvN : v < N := by
      have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      have h2 : (v:ℝ) < N := by nlinarith [hI.2]
      exact_mod_cast h2
    calc |∑ a ∈ Aset.filter (fun a => a ∣ N - v), cLam lam N cs ((N - v) / a)|
        ≤ ∑ a ∈ Aset.filter (fun a => a ∣ N - v), |cLam lam N cs ((N - v) / a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Aset.filter (fun a => a ∣ N - v), (1:ℝ) :=
          Finset.sum_le_sum (fun a _ => abs_cLam_le lam N cs hcs _)
      _ = ((Aset.filter (fun a => a ∣ N - v)).card : ℝ) := by simp
      _ ≤ B := hB (N - v) (by omega) (by omega)
  · simp only [hI, ite_false, norm_zero]
    exact hB0

/-- a block of `T3` (coprime part) written in the form of `HypHT` -/
lemma block_eq (ζ lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) (hη2 : η ≤ 1/2)
    (M₁ M₂ : ℕ) (β : ℕ → ℂ) :
    (∑ m ∈ Ioc M₁ (2 * M₁), ∑ n ∈ Ioc M₂ (2 * M₂),
        ((nuz ζ N m : ℝ) : ℂ) * (if Nat.Coprime m N then (1:ℂ) else 0) *
          (β n * Fv lam η N Aset cs (m * n)))
      = ∑ m ∈ Ioc M₁ (2 * M₁), ((nuz ζ N m : ℝ) : ℂ) * (if Nat.Coprime m N then (1:ℂ) else 0) *
          ∑ n ∈ (Ioc M₂ (2 * M₂)).filter
              (fun n => Nat.ceil (η * (N:ℝ)) ≤ m * n ∧ m * n ≤ Nat.floor ((1 - η) * (N:ℝ))),
            (if n ∈ Ioc M₂ (2 * M₂) then β n else 0) *
              ∑ a ∈ Aset.filter (fun a => a ∣ N - m * n),
                ((cLam lam N cs ((N - m * n) / a) : ℝ) : ℂ) := by
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have h0 : (0:ℝ) ≤ (1 - η) * (N:ℝ) := by
    have : (0:ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  have hiff : (η * (N:ℝ) ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (1 - η) * (N:ℝ)) ↔
      (Nat.ceil (η * (N:ℝ)) ≤ m * n ∧ m * n ≤ Nat.floor ((1 - η) * (N:ℝ))) := by
    rw [Nat.ceil_le, Nat.le_floor_iff h0]
  simp only [hn, ite_true]
  unfold Fv
  by_cases hP : Nat.ceil (η * (N:ℝ)) ≤ m * n ∧ m * n ≤ Nat.floor ((1 - η) * (N:ℝ))
  · have hI := hiff.2 hP
    simp only [hP, and_self, ite_true]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hI)]
    push_cast
    ring
  · have hI : ¬ (η * (N:ℝ) ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (1 - η) * (N:ℝ)) :=
      fun h => hP (hiff.1 h)
    simp only [hP, ite_false]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hI)]
    ring

/-! ## Asymptotic inputs -/

lemma eventually_conds (lam : ℝ) (hlam : 0 < lam) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      3 ≤ N ∧ 2 ≤ (N:ℝ) ^ (lam / 110) ∧
      10 * Real.log 2 / lam ≤ Real.log (Real.log (N:ℝ)) ∧
      Real.log (N:ℝ) ^ (2:ℝ) ≤ lam / 4 * (N:ℝ) ^ (2 * lam / 5) := by
  have e1 : ∀ᶠ N : ℕ in atTop, 3 ≤ N := eventually_ge_atTop 3
  have e2 : ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ) ^ (lam / 110) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  have e3 : ∀ᶠ N : ℕ in atTop, 10 * Real.log 2 / lam ≤ Real.log (Real.log (N:ℝ)) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop _)
  have e4 : ∀ᶠ N : ℕ in atTop,
      Real.log (N:ℝ) ^ (2:ℝ) ≤ lam / 4 * (N:ℝ) ^ (2 * lam / 5) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by positivity : (0:ℝ) < 2 * lam / 5)).bound
      (by positivity : (0:ℝ) < lam / 4)
    have ho' := tendsto_natCast_atTop_atTop.eventually ho
    filter_upwards [ho'] with N hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ) ^ (2 * lam / 5))] at hN
    exact (le_abs_self _).trans hN
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  exact ⟨N₀, hN₀⟩

/-! ## The block -/

set_option maxHeartbeats 1000000 in
theorem main (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1/2) (ζ : ℝ) (lam : ℝ) (hlam : 0 < lam)
    (AH : ℝ) (N₀ : ℕ)
    (hN₀ : ∀ N : ℕ, N₀ ≤ N →
      3 ≤ N ∧ 2 ≤ (N:ℝ) ^ (lam / 110) ∧
      10 * Real.log 2 / lam ≤ Real.log (Real.log (N:ℝ)) ∧
      Real.log (N:ℝ) ^ (2:ℝ) ≤ lam / 4 * (N:ℝ) ^ (2 * lam / 5))
    (N : ℕ) (hN : N₀ ≤ N) (Aset : Finset ℕ) (hA : AdmA ζ N Aset)
    (hH : HypHT ζ (lam / 11) AH η N Aset) (cs : ℕ → ℝ) (hcs : ∀ d, |cs d| ≤ 1)
    (hcsN : ∀ d, cs d ≠ 0 → Nat.Coprime d N) :
    ‖T3 ζ lam η N Aset cs‖ ≤
      (3 * ((Nat.log 2 (Nat.ceil (4 / η)) + 1 : ℕ) : ℝ) + 1) * (N:ℝ) * Real.log (N:ℝ) ^ (1 - AH)
        + (3 * ((Nat.log 2 (Nat.ceil (4 / η)) + 1 : ℕ) : ℝ) + 1) * (N:ℝ) ^ (1 - lam / 2) := by
  obtain ⟨hN3, hE2, hE3, hE4⟩ := hN₀ N hN
  set D₀ : ℕ := Nat.log 2 (Nat.ceil (4 / η)) + 1 with hD₀
  set L : ℝ := Real.log (N:ℝ) with hLdef
  set z : ℝ := zcut ζ N with hz
  set U : ℕ := Ucut lam N with hUdef
  set K : ℕ := Nat.log 2 N with hK
  set X : ℕ := U * 2 ^ (K + 1) with hX
  set B : ℝ := (N:ℝ) ^ (lam / 10) with hBdef
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL1 : 1 < L := by
    rw [hLdef, Real.lt_log_iff_exp_lt hNpos]
    have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN3
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  -- the cut `U`
  have hU : (N:ℝ) ^ (lam / 11) ≤ (U:ℝ) := by
    have ha : (1:ℝ) ≤ (N:ℝ) ^ (lam / 11) := Real.one_le_rpow hN1 (by positivity)
    have hsplit : (N:ℝ) ^ (lam / 10) = (N:ℝ) ^ (lam / 11) * (N:ℝ) ^ (lam / 110) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have hfl := Nat.sub_one_lt_floor ((N:ℝ) ^ (lam / 10))
    have : (N:ℝ) ^ (lam / 10) ≥ 2 * (N:ℝ) ^ (lam / 11) := by rw [hsplit]; nlinarith
    rw [hUdef]; unfold Ucut
    linarith
  have hU1 : 1 ≤ U := by
    have : (1:ℝ) ≤ U := (Real.one_le_rpow hN1 (by positivity)).trans hU
    exact_mod_cast this
  have hNX : N < X := by
    have h1 : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h2 : 2 ^ (K + 1) ≤ X := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- the bound for `|F|`
  have hBnn : 0 ≤ B := by positivity
  have hBcount : ∀ m, 1 ≤ m → m ≤ N → ((Aset.filter (fun a => a ∣ m)).card : ℝ) ≤ B := by
    intro m hm1 hmN
    have h1 := card_A_dvd ζ N Aset hA m (by omega)
    set S := m.primeFactors.filter (fun p : ℕ => Real.log (N:ℝ) < (p:ℝ))
    have h2 := card_S_bound N m (by omega) hmN hL1
    have hlog2 : Real.log 2 ≤ lam / 10 * Real.log (Real.log (N:ℝ)) := by
      have := (div_le_iff₀ hlam).1 hE3
      linarith
    have h3 : (S.card : ℝ) * Real.log 2 ≤ lam / 10 * L := by
      have hS0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
      calc (S.card : ℝ) * Real.log 2 ≤ (S.card : ℝ) * (lam / 10 * Real.log (Real.log (N:ℝ))) :=
            mul_le_mul_of_nonneg_left hlog2 hS0
        _ = lam / 10 * ((S.card : ℝ) * Real.log (Real.log (N:ℝ))) := by ring
        _ ≤ lam / 10 * L := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (2:ℝ) ^ S.card ≤ B := by
      rw [hBdef, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos hNpos]
      apply Real.exp_le_exp.2
      rw [← hLdef]; linarith
    calc ((Aset.filter (fun a => a ∣ m)).card : ℝ) ≤ ((2 ^ S.card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2:ℝ) ^ S.card := by push_cast; ring
      _ ≤ B := h4
  have hFv : ∀ v, ‖Fv lam η N Aset cs v‖ ≤ B :=
    norm_Fv_le hη (by omega) hcs B hBnn hBcount
  -- the decomposition
  let Vr : ℕ → ℝ := fun r => ∑ l ∈ r.divisors.filter (fun l : ℕ => (N:ℝ) ^ (lam / 10) < (l:ℝ)),
    ArithmeticFunction.vonMangoldt l
  let term : ℕ → ℕ → ℂ := fun d r =>
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rzf z d *
      (∑ l ∈ r.divisors.filter (fun l : ℕ => (N:ℝ) ^ (lam / 10) < (l:ℝ)),
        ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ)) * Rzf z r * Fv lam η N Aset cs (d * r)
  let β : ℕ → ℂ := fun r => if r ≤ N ∧ Nat.Coprime r N then ((Vr r : ℝ) : ℂ) * Rzf z r else 0
  let good : ℕ → ℕ → ℂ := fun d r =>
    ((nuz ζ N d : ℝ) : ℂ) * (if Nat.Coprime d N then (1:ℂ) else 0) *
      (β r * Fv lam η N Aset cs (d * r))
  let bad : ℕ → ℕ → ℂ := fun d r => if Nat.Coprime d N ∧ Nat.Coprime r N then 0 else term d r
  have hT3 : T3 ζ lam η N Aset cs = ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, term d r := rfl
  have hsplit : ∀ d ∈ Icc (U + 1) N, ∀ r ∈ Icc (U + 1) N, term d r = good d r + bad d r := by
    intro d hd r hr
    have hd2 : 2 ≤ d := by rw [Finset.mem_Icc] at hd; omega
    have hrN : r ≤ N := (Finset.mem_Icc.1 hr).2
    by_cases hc : Nat.Coprime d N ∧ Nat.Coprime r N
    · have hb : bad d r = 0 := by
        show (if _ then _ else _) = _
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      rw [hb, add_zero]
      have e1 : (if Nat.Coprime d N then (1:ℂ) else 0) = 1 := by simp [hc.1]
      have e2 : β r = (((∑ l ∈ r.divisors.filter (fun l : ℕ => (N:ℝ) ^ (lam / 10) < (l:ℝ)),
          ArithmeticFunction.vonMangoldt l : ℝ)) : ℂ) * Rzf z r := by
        show (if _ then _ else _) = _
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hrN, hc.2⟩)]
      show _ = ((nuz ζ N d : ℝ) : ℂ) * (if Nat.Coprime d N then (1:ℂ) else 0) *
        (β r * Fv lam η N Aset cs (d * r))
      rw [e1, e2, ← mu_Rz_eq ζ N hd2, ← V_cast]
      ring
    · have hg : good d r = 0 := by
        simp only [good, β]
        by_cases h1 : Nat.Coprime d N
        · have h2 : ¬ Nat.Coprime r N := fun h2 => hc ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      have hb : bad d r = term d r := by
        show (if _ then _ else _) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      rw [hg, hb, zero_add]
  have hdecomp : T3 ζ lam η N Aset cs
      = (∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, good d r)
        + ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, bad d r := by
    rw [hT3, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun r hr => hsplit d hd r hr)
  -- the coprime part
  have hIcc : Icc (U + 1) N = Ioc U N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hgood_r : ∀ d r, N < r → good d r = 0 := by
    intro d r hr
    have : ¬ (r ≤ N ∧ Nat.Coprime r N) := fun h => absurd h.1 (by omega)
    simp only [good, β, this, ite_false, zero_mul, mul_zero]
  have hgood_d : ∀ d r, N < d → 1 ≤ r → good d r = 0 := by
    intro d r hd hr
    have : N < d * r := lt_of_lt_of_le hd (Nat.le_mul_of_pos_right d hr)
    simp only [good, Fv_zero_of_gt hη.le this, mul_zero]
  have hext : (∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, good d r)
      = ∑ d ∈ Ioc U X, ∑ r ∈ Ioc U X, good d r := by
    rw [hIcc]
    have hsub : Ioc U N ⊆ Ioc U X := Finset.Ioc_subset_Ioc_right hNX.le
    calc (∑ d ∈ Ioc U N, ∑ r ∈ Ioc U N, good d r)
        = ∑ d ∈ Ioc U N, ∑ r ∈ Ioc U X, good d r := by
          apply Finset.sum_congr rfl
          intro d _
          apply Finset.sum_subset hsub
          intro r hr hrn
          apply hgood_r
          rw [Finset.mem_Ioc] at hr hrn
          omega
      _ = ∑ d ∈ Ioc U X, ∑ r ∈ Ioc U X, good d r := by
          apply Finset.sum_subset hsub
          intro d hd hdn
          apply Finset.sum_eq_zero
          intro r hr
          rw [Finset.mem_Ioc] at hd hdn hr
          exact hgood_d d r (by omega) (by omega)
  let S : ℕ → ℕ → ℂ := fun i j =>
    ∑ d ∈ Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), ∑ r ∈ Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)), good d r
  have hdy : (∑ d ∈ Ioc U X, ∑ r ∈ Ioc U X, good d r)
      = ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), S i j := by
    rw [hX, sum_Ioc_dyadic (fun d => ∑ r ∈ Ioc U (U * 2 ^ (K + 1)), good d r) U K]
    apply Finset.sum_congr rfl
    intro i _
    simp only [S]
    calc (∑ d ∈ Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), ∑ r ∈ Ioc U (U * 2 ^ (K + 1)), good d r)
        = ∑ d ∈ Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), ∑ j ∈ range (K + 1),
            ∑ r ∈ Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)), good d r :=
          Finset.sum_congr rfl (fun d _ => sum_Ioc_dyadic (good d) U K)
      _ = _ := Finset.sum_comm
  -- bounds for the blocks
  have hη0 : (0:ℝ) ≤ (1 - η) * (N:ℝ) := by nlinarith
  let cond : ℕ → ℕ → Prop := fun i j =>
    η * (N:ℝ) / 4 ≤ ((U * 2 ^ i : ℕ) : ℝ) * ((U * 2 ^ j : ℕ) : ℝ) ∧
      ((U * 2 ^ i : ℕ) : ℝ) * ((U * 2 ^ j : ℕ) : ℝ) < N
  set BH : ℝ := (N:ℝ) * L ^ (-AH) with hBH
  have hBH0 : 0 ≤ BH := by positivity
  have hM : ∀ k, (N:ℝ) ^ (lam / 11) ≤ ((U * 2 ^ k : ℕ) : ℝ) := fun k =>
    hU.trans (by exact_mod_cast Nat.le_mul_of_pos_right U (by positivity))
  have hS : ∀ i j, ‖S i j‖ ≤ if cond i j then BH else 0 := by
    intro i j
    by_cases hc : cond i j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      let βb : ℕ → ℂ := fun n => if n ∈ Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)) then β n else 0
      have hβn : ∀ n, ‖βb n‖ ≤ 2 * Real.log (N:ℝ) := by
        intro n
        simp only [βb, β]
        split_ifs with h1 h2
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hv : 0 ≤ Vr n ∧ Vr n ≤ Real.log n := V_nonneg_le lam N n
          have hn1 : 1 ≤ n := by
            have := (Finset.mem_Ioc.1 h1).1
            have : 1 ≤ U * 2 ^ j := Nat.le_mul_of_pos_right U (by positivity) |>.trans' hU1
            omega
          have hlog : Real.log n ≤ Real.log N :=
            Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast h2.1)
          rw [abs_of_nonneg hv.1]
          calc Vr n * ‖Rzf z n‖ ≤ Real.log N * 1 :=
                mul_le_mul (hv.2.trans hlog) (norm_Rzf_le z n) (norm_nonneg _) (by linarith)
            _ ≤ 2 * Real.log N := by linarith
        · simp only [norm_zero]; linarith
        · simp only [norm_zero]; linarith
      have hβs : ∀ n, βb n ≠ 0 → U * 2 ^ j < n ∧ n ≤ 2 * (U * 2 ^ j) ∧
          (n = 1 ∨ zcut ζ N < (n.minFac : ℝ)) ∧ Nat.Coprime n N := by
        intro n hn
        simp only [βb, β] at hn
        split_ifs at hn with h1 h2
        · have hR : Rzf z n ≠ 0 := fun h0 => hn (by rw [h0, mul_zero])
          have hrough : ∀ p ∈ n.primeFactors, z < (p:ℝ) := by
            by_contra hh
            apply hR
            unfold Rzf
            rw [ite_eq_right_of_eq_false _ _ (eq_false hh)]
          have h1' := Finset.mem_Ioc.1 h1
          have hn2 : 2 ≤ n := by
            have : 1 ≤ U * 2 ^ j := Nat.le_mul_of_pos_right U (by positivity) |>.trans' hU1
            omega
          exact ⟨h1'.1, h1'.2, Or.inr ((rough_iff z hn2).1 hrough), h2.2⟩
        · exact absurd rfl hn
        · exact absurd rfl hn
      let c : ℕ → ℂ := fun k => ((cLam lam N cs k : ℝ) : ℂ)
      have hcn : ∀ k, ‖c k‖ ≤ 1 := fun k => by
        simp only [c, Complex.norm_real, Real.norm_eq_abs]; exact abs_cLam_le lam N cs hcs k
      have key := hH (U * 2 ^ i) (U * 2 ^ j) (hM i) (hM j) (Nat.ceil (η * (N:ℝ)))
        (Nat.floor ((1 - η) * (N:ℝ))) (Nat.le_ceil _) (Nat.floor_le hη0) βb hβn hβs c hcn
      have heq := block_eq ζ lam η N Aset cs hη2 (U * 2 ^ i) (U * 2 ^ j) β
      simp only [S, good]
      rw [heq]
      exact key
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), norm_le_zero_iff]
      apply Finset.sum_eq_zero
      intro d hd
      apply Finset.sum_eq_zero
      intro r hr
      have hF : Fv lam η N Aset cs (d * r) = 0 := by
        by_contra hF
        obtain ⟨h1, h2, -⟩ := Fv_ne_zero hF
        apply hc
        rw [Finset.mem_Ioc] at hd hr
        have hlt : (U * 2 ^ i) * (U * 2 ^ j) < d * r := Nat.mul_lt_mul'' hd.1 hr.1
        have hle : d * r ≤ 4 * ((U * 2 ^ i) * (U * 2 ^ j)) := by
          have := Nat.mul_le_mul hd.2 hr.2
          calc d * r ≤ 2 * (U * 2 ^ i) * (2 * (U * 2 ^ j)) := this
            _ = 4 * ((U * 2 ^ i) * (U * 2 ^ j)) := by ring
        have hlt' : (((U * 2 ^ i) * (U * 2 ^ j) : ℕ) : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hlt
        have hle' : ((d * r : ℕ) : ℝ) ≤ 4 * (((U * 2 ^ i) * (U * 2 ^ j) : ℕ) : ℝ) := by
          exact_mod_cast hle
        simp only [cond]
        push_cast at hlt' hle' h1 h2 ⊢
        constructor <;> nlinarith
      simp only [good, hF, mul_zero]
  -- counting the pairs of blocks
  have hcount : ∀ i ∈ range (K + 1),
      (∑ j ∈ range (K + 1), (if cond i j then BH else 0)) ≤ (D₀ : ℝ) * BH := by
    intro i _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hBH0
    have hcard : ((range (K + 1)).filter (fun j => cond i j)).card ≤ D₀ := by
      apply card_spread
      intro j1 hj1 j2 hj2 h12
      have c1 := (Finset.mem_filter.1 hj1).2
      have c2 := (Finset.mem_filter.1 hj2).2
      have hUpos : (0:ℝ) < U := by exact_mod_cast hU1
      set cc : ℝ := (U:ℝ) ^ 2 * 2 ^ i with hcc
      have hccpos : 0 < cc := by positivity
      have hprod : ∀ j, ((U * 2 ^ i : ℕ) : ℝ) * ((U * 2 ^ j : ℕ) : ℝ) = cc * 2 ^ j := by
        intro j; rw [hcc]; push_cast; ring
      apply pow_spread (η * (N:ℝ) / (4 * cc)) (4 / η) j1 j2 h12
      · rw [div_le_iff₀ (by positivity)]
        have := c1.1
        rw [hprod] at this
        calc η * (N:ℝ) ≤ 4 * (cc * 2 ^ j1) := by linarith
          _ = 2 ^ j1 * (4 * cc) := by ring
      · have h2 := c2.2
        rw [hprod] at h2
        have : 4 / η * (η * (N:ℝ) / (4 * cc)) = (N:ℝ) / cc := by field_simp
        rw [this, lt_div_iff₀ hccpos]
        linarith
      · positivity
    exact_mod_cast hcard
  have hgood_bound : ‖∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, good d r‖
      ≤ ((K:ℝ) + 1) * (D₀ * BH) := by
    rw [hext, hdy]
    calc ‖∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), S i j‖
        ≤ ∑ i ∈ range (K + 1), ‖∑ j ∈ range (K + 1), S i j‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), ‖S i j‖ :=
          Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), (if cond i j then BH else 0) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hS i j))
      _ ≤ ∑ i ∈ range (K + 1), ((D₀ : ℝ) * BH) := Finset.sum_le_sum hcount
      _ = ((K:ℝ) + 1) * (D₀ * BH) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hKL : ((K:ℝ) + 1) ≤ 3 * L := by
    have h1 : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2:ℝ) ^ K ≤ N := by exact_mod_cast h1
    have h3 : (K:ℝ) * Real.log 2 ≤ L := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
    have h4 := Real.log_two_gt_d9
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  have hLAH : L ^ (1 - AH) = L * L ^ (-AH) := by
    rw [show 1 - AH = 1 + (-AH) by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hgood : ‖∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, good d r‖
      ≤ 3 * (D₀ : ℝ) * (N:ℝ) * L ^ (1 - AH) := by
    calc ‖∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, good d r‖
        ≤ ((K:ℝ) + 1) * (D₀ * BH) := hgood_bound
      _ ≤ (3 * L) * (D₀ * BH) := mul_le_mul_of_nonneg_right hKL (by positivity)
      _ = 3 * (D₀ : ℝ) * (N:ℝ) * L ^ (1 - AH) := by rw [hLAH, hBH]; ring
  -- the terms sharing a prime with `N`
  set P := N.primeFactors.filter (fun l : ℕ => (N:ℝ) ^ lam < (l:ℝ)) with hP
  let f : ℕ → ℕ → ℕ → ℝ := fun l d r => if l ∣ d * r ∧ d * r ≤ N then 1 else 0
  have hf0 : ∀ l d r, 0 ≤ f l d r := fun l d r => by simp only [f]; split_ifs <;> norm_num
  have hbad1 : ∀ d ∈ Icc (U + 1) N, ∀ r ∈ Icc (U + 1) N,
      ‖bad d r‖ ≤ L * B * ∑ l ∈ P, f l d r := by
    intro d hd r hr
    have hfnn : 0 ≤ ∑ l ∈ P, f l d r := Finset.sum_nonneg (fun l _ => hf0 l d r)
    by_cases hc : Nat.Coprime d N ∧ Nat.Coprime r N
    · have hb : bad d r = 0 := by
        show (if _ then _ else _) = _
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      rw [hb, norm_zero]; positivity
    · have hb : bad d r = term d r := by
        show (if _ then _ else _) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      rw [hb]
      by_cases hF : Fv lam η N Aset cs (d * r) = 0
      · simp only [term, hF, mul_zero, norm_zero]; positivity
      · obtain ⟨hI1, hI2, a, haA, hadv, hcne⟩ := Fv_ne_zero hF
        have hvN : d * r ≤ N := by
          have : ((d * r : ℕ) : ℝ) ≤ N := by nlinarith
          exact_mod_cast this
        obtain ⟨l, hl, hlv, hlN⟩ : ∃ l, l.Prime ∧ l ∣ d * r ∧ l ∣ N := by
          rcases not_and_or.1 hc with h | h
          · obtain ⟨l, hl, hld, hlN⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
            exact ⟨l, hl, dvd_mul_of_dvd_left hld r, hlN⟩
          · obtain ⟨l, hl, hlr, hlN⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
            exact ⟨l, hl, dvd_mul_of_dvd_right hlr d, hlN⟩
        have hbig := bad_prime lam N cs hcsN a (d * r) l ((hA.1 a haA).2.2.1) hadv hcne hl hlN hlv
          (Real.one_le_rpow hN1 hlam.le)
        have hlP : l ∈ P := Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hl, hlN, by omega⟩, hbig⟩
        have hone : 1 ≤ ∑ l ∈ P, f l d r := by
          have h1 := Finset.single_le_sum (f := fun l => f l d r) (fun l _ => hf0 l d r) hlP
          have h2 : f l d r = 1 := by
            show (if _ then _ else _) = _
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlv, hvN⟩)]
          rw [h2] at h1
          exact h1
        have hμ : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hrN : r ≤ N := (Finset.mem_Icc.1 hr).2
        have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.1 hr).1; omega
        have hV : ‖∑ l ∈ r.divisors.filter (fun l : ℕ => (N:ℝ) ^ (lam / 10) < (l:ℝ)),
            ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ)‖ ≤ L := by
          rw [V_cast, Complex.norm_real, Real.norm_eq_abs]
          have hv := V_nonneg_le lam N r
          rw [abs_of_nonneg hv.1]
          exact hv.2.trans (Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast hrN))
        have hterm : ‖term d r‖ ≤ L * B := by
          simp only [term]
          rw [norm_mul, norm_mul, norm_mul, norm_mul]
          have := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hμ (norm_Rzf_le z d)
            (norm_nonneg _) zero_le_one) hV (norm_nonneg _) (by norm_num)) (norm_Rzf_le z r)
            (norm_nonneg _) (by positivity)) (hFv (d * r)) (norm_nonneg _) (by positivity)
          linarith
        calc ‖term d r‖ ≤ L * B := hterm
          _ = L * B * 1 := by ring
          _ ≤ L * B * ∑ l ∈ P, f l d r := mul_le_mul_of_nonneg_left hone (by positivity)
  have hNl : ∀ l ∈ P, (N:ℝ) / l ≤ (N:ℝ) ^ (1 - lam) := by
    intro l hl
    have h1 : (N:ℝ) ^ lam < l := (Finset.mem_filter.1 hl).2
    have h2 : (0:ℝ) < (N:ℝ) ^ lam := by positivity
    rw [Real.rpow_sub hNpos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hNpos.le h2 h1.le
  have hinner : ∀ l ∈ P, (∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, f l d r)
      ≤ 2 * (N:ℝ) ^ (1 - lam) * (1 + L) := by
    intro l hl
    have hlp : l.Prime := (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hl).1).1
    have hsub : Icc (U + 1) N ⊆ Icc 1 N := Finset.Icc_subset_Icc (by omega) le_rfl
    calc (∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, f l d r)
        ≤ ∑ d ∈ Icc 1 N, ∑ r ∈ Icc (U + 1) N, f l d r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun d _ _ => Finset.sum_nonneg (fun r _ => hf0 l d r))
      _ ≤ ∑ d ∈ Icc 1 N, ∑ r ∈ Icc 1 N, f l d r :=
          Finset.sum_le_sum (fun d _ => Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun r _ _ => hf0 l d r))
      _ ≤ 2 * ((N:ℝ) / l) * (1 + Real.log N) := pair_count N l hlp
      _ ≤ 2 * (N:ℝ) ^ (1 - lam) * (1 + L) := by
          have := hNl l hl
          have h1L : 0 ≤ 1 + L := by linarith
          rw [← hLdef]
          nlinarith
  have hbad2 : ‖∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, bad d r‖ ≤ (N:ℝ) ^ (1 - lam / 2) := by
    have hcardP := card_big lam hlam N (by omega)
    have hE4' : 2 / lam * L * (1 + L) ≤ (N:ℝ) ^ (2 * lam / 5) := by
      have h1 : L ^ (2:ℝ) = L ^ 2 := by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      rw [h1] at hE4
      have h2 : 2 / lam * L * (1 + L) ≤ 4 / lam * L ^ 2 := by
        have : 2 / lam * L * (1 + L) = (2 / lam) * (L + L ^ 2) := by ring
        rw [this]
        have h3' : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hLpos.le hL1.le
        have h3 : L + L ^ 2 ≤ 2 * L ^ 2 := by linarith only [h3']
        have h4 : 0 ≤ 2 / lam := by positivity
        calc 2 / lam * (L + L ^ 2) ≤ 2 / lam * (2 * L ^ 2) := mul_le_mul_of_nonneg_left h3 h4
          _ = 4 / lam * L ^ 2 := by ring
      calc 2 / lam * L * (1 + L) ≤ 4 / lam * L ^ 2 := h2
        _ ≤ 4 / lam * (lam / 4 * (N:ℝ) ^ (2 * lam / 5)) :=
            mul_le_mul_of_nonneg_left hE4 (by positivity)
        _ = (N:ℝ) ^ (2 * lam / 5) := by field_simp
    have hexp : (N:ℝ) ^ (2 * lam / 5) * (B * (N:ℝ) ^ (1 - lam)) = (N:ℝ) ^ (1 - lam / 2) := by
      rw [hBdef, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      ring_nf
    have hW : 0 ≤ 2 * (N:ℝ) ^ (1 - lam) * (1 + L) := by
      have : 0 ≤ 1 + L := by linarith
      positivity
    calc ‖∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, bad d r‖
        ≤ ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, ‖bad d r‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => norm_sum_le _ _))
      _ ≤ ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, L * B * ∑ l ∈ P, f l d r :=
          Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun r hr => hbad1 d hd r hr))
      _ = L * B * ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, ∑ l ∈ P, f l d r := by
          simp only [Finset.mul_sum]
      _ = L * B * ∑ l ∈ P, ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, f l d r := by
          congr 1
          calc (∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, ∑ l ∈ P, f l d r)
              = ∑ d ∈ Icc (U + 1) N, ∑ l ∈ P, ∑ r ∈ Icc (U + 1) N, f l d r :=
                Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
            _ = _ := Finset.sum_comm
      _ ≤ L * B * ∑ l ∈ P, 2 * (N:ℝ) ^ (1 - lam) * (1 + L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
      _ = L * B * ((P.card : ℝ) * (2 * (N:ℝ) ^ (1 - lam) * (1 + L))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * B * (1 / lam * (2 * (N:ℝ) ^ (1 - lam) * (1 + L))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardP hW) (by positivity)
      _ = (2 / lam * L * (1 + L)) * (B * (N:ℝ) ^ (1 - lam)) := by ring
      _ ≤ (N:ℝ) ^ (2 * lam / 5) * (B * (N:ℝ) ^ (1 - lam)) :=
          mul_le_mul_of_nonneg_right hE4' (by positivity)
      _ = (N:ℝ) ^ (1 - lam / 2) := hexp
  -- assembly
  rw [hdecomp]
  have h1 : 0 ≤ (N:ℝ) * L ^ (1 - AH) := by positivity
  have h2 : 0 ≤ (N:ℝ) ^ (1 - lam / 2) := by positivity
  have hD : 0 ≤ (D₀ : ℝ) := Nat.cast_nonneg _
  calc ‖(∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, good d r)
        + ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, bad d r‖
      ≤ ‖∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, good d r‖
        + ‖∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (U + 1) N, bad d r‖ := norm_add_le _ _
    _ ≤ 3 * (D₀ : ℝ) * (N:ℝ) * L ^ (1 - AH) + (N:ℝ) ^ (1 - lam / 2) := add_le_add hgood hbad2
    _ ≤ (3 * (D₀ : ℝ) + 1) * (N:ℝ) * L ^ (1 - AH) + (3 * (D₀ : ℝ) + 1) * (N:ℝ) ^ (1 - lam / 2) := by
        linarith only [mul_nonneg hD h2, h1]

end TypeII

theorem blk118TypeII_proof : Blk118TypeII := by
  intro η hη hη2 ζ _ _ lam hlam _ AH _
  obtain ⟨N₀, hN₀⟩ := TypeII.eventually_conds lam hlam
  refine ⟨3 * ((Nat.log 2 (Nat.ceil (4 / η)) + 1 : ℕ) : ℝ) + 1, by positivity, N₀, ?_⟩
  intro N hN Aset hA hH cs hcs hcsN
  exact TypeII.main η hη hη2 ζ lam hlam AH N₀ hN₀ N hN Aset hA hH cs hcs hcsN

end

end KcSatheTarget
