import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

open scoped BigOperators

namespace Conjectures.Goldbach.Paley1932Aux

/-! ### Section 1: CRT and Squarefree Modulus Construction -/

private def oddPrimes (X : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter Nat.Prime

private def modSet (X : ℕ) : Finset ℕ :=
  insert 8 (oddPrimes X)

private def targetRes (m : ℕ) : ℕ :=
  if m = 8 then 7 else if m % 4 = 1 then 1 else m - 1

private lemma eight_not_mem_oddPrimes (X : ℕ) : 8 ∉ oddPrimes X := by
  simp only [oddPrimes, Finset.mem_filter, not_and]
  intro _ h8
  exact absurd h8 (by decide)

private lemma coprime_eight_of_mem_oddPrimes {X p : ℕ} (hp : p ∈ oddPrimes X) :
    Nat.Coprime 8 p := by
  have hfilter := Finset.mem_filter.mp hp
  have h3 : 3 ≤ p := (Finset.mem_Icc.mp hfilter.1).1
  have hprime : p.Prime := hfilter.2
  have h2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
      intro hdvd
      rcases hprime.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega)
  simpa using h2p.pow_left 3

private lemma modSet_ne_zero {X m : ℕ} (hm : m ∈ modSet X) : m ≠ 0 := by
  rcases Finset.mem_insert.mp hm with rfl | hodd
  · decide
  · have h3 : 3 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hodd).1).1
    omega

private lemma modSet_pairwise_coprime (X : ℕ) :
    (↑(modSet X) : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
  intro m hm n hn hmn
  simp only [Function.onFun, id]
  rcases Finset.mem_insert.mp hm with rfl | hm_odd
  · rcases Finset.mem_insert.mp hn with rfl | hn_odd
    · exact absurd rfl hmn
    · exact coprime_eight_of_mem_oddPrimes hn_odd
  · rcases Finset.mem_insert.mp hn with rfl | hn_odd
    · exact (coprime_eight_of_mem_oddPrimes hm_odd).symm
    · exact (Nat.coprime_primes (Finset.mem_filter.mp hm_odd).2
        (Finset.mem_filter.mp hn_odd).2).mpr hmn

private lemma targetRes_lt {X m : ℕ} (hm : m ∈ modSet X) : targetRes m < m := by
  rcases Finset.mem_insert.mp hm with rfl | hodd
  · simp [targetRes]
  · have h3 : 3 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hodd).1).1
    have hm8 : m ≠ 8 := fun h => eight_not_mem_oddPrimes X (h ▸ hodd)
    unfold targetRes
    simp only [hm8, ↓reduceIte]
    split_ifs <;> omega

private lemma targetRes_coprime {X m : ℕ} (hm : m ∈ modSet X) :
    Nat.Coprime (targetRes m) m := by
  rcases Finset.mem_insert.mp hm with rfl | hodd
  · decide
  · have h3 : 3 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hodd).1).1
    have hprime : m.Prime := (Finset.mem_filter.mp hodd).2
    have hm8 : m ≠ 8 := fun h => eight_not_mem_oddPrimes X (h ▸ hodd)
    unfold targetRes
    simp only [hm8, ↓reduceIte]
    split_ifs
    · exact Nat.coprime_one_left m
    · refine ((hprime.coprime_iff_not_dvd).mpr ?_).symm
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega

private lemma exists_crt_base (X : ℕ) :
    let M₀ := ∏ m ∈ modSet X, m
    8 ≤ M₀ ∧ 8 ∣ M₀ ∧
    ∃ a : ℕ, a < M₀ ∧ Nat.Coprime a M₀ ∧ a % 8 = 7 ∧
      ∀ p ∈ oddPrimes X, a % p = (if p % 4 = 1 then 1 else p - 1) := by
  intro M₀
  have h8mem : 8 ∈ modSet X := Finset.mem_insert_self 8 _
  have h8dvd : 8 ∣ M₀ := Finset.dvd_prod_of_mem _ h8mem
  have hMpos : 0 < M₀ := Finset.prod_pos fun m hm => Nat.pos_of_ne_zero (modSet_ne_zero hm)
  have h8le : 8 ≤ M₀ := Nat.le_of_dvd hMpos h8dvd
  let sol := Nat.chineseRemainderOfFinset targetRes id (modSet X)
    (fun m hm => modSet_ne_zero hm) (modSet_pairwise_coprime X)
  let a := sol.val % M₀
  have ha_mod : ∀ m ∈ modSet X, a % m = targetRes m := by
    intro m hm
    have hmdvd : m ∣ M₀ := Finset.dvd_prod_of_mem _ hm
    have h1 : a % m = sol.val % m := Nat.mod_mod_of_dvd sol.val hmdvd
    have h2 : sol.val % m = targetRes m % m := sol.property m hm
    rw [h1, h2, Nat.mod_eq_of_lt (targetRes_lt hm)]
  have ha_cop : Nat.Coprime a M₀ := by
    refine Nat.Coprime.prod_right fun m hm => ?_
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, ha_mod m hm]
    exact targetRes_coprime hm
  refine ⟨h8le, h8dvd, a, Nat.mod_lt _ hMpos, ha_cop, ?_, ?_⟩
  · simpa [targetRes] using ha_mod 8 h8mem
  · intro p hp
    have hm8 : p ≠ 8 := fun h => eight_not_mem_oddPrimes X (h ▸ hp)
    have h := ha_mod p (Finset.mem_insert_of_mem hp)
    simpa [targetRes, hm8] using h

private lemma card_progression_div_le (X T a M₀ d : ℕ) (_hd : 0 < d) (hcop : Nat.Coprime d M₀) :
    ((Finset.Icc (X + 1) (X + T)).filter (fun t => d ∣ a + M₀ * t)).card ≤ T / d + 1 := by
  set S := (Finset.Icc (X + 1) (X + T)).filter (fun t => d ∣ a + M₀ * t)
  rcases S.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · let t₀ := S.min' hne
    have ht₀_mem : t₀ ∈ S := Finset.min'_mem S hne
    have ht₀_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₀_mem).1
    have ht₀_dvd : d ∣ a + M₀ * t₀ := (Finset.mem_filter.mp ht₀_mem).2
    let f : ℕ → ℕ := fun t => (t - t₀) / d
    have hmaps : ∀ t ∈ S, f t ∈ Finset.range (T / d + 1) := by
      intro t ht
      have ht_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
      have hsub : t - t₀ ≤ T := by omega
      have hdiv : (t - t₀) / d ≤ T / d := Nat.div_le_div_right hsub
      dsimp [f]
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn f (S : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ hfeq
      have hle₁ : t₀ ≤ t₁ := Finset.min'_le S t₁ ht₁
      have hle₂ : t₀ ≤ t₂ := Finset.min'_le S t₂ ht₂
      have hd₁ : d ∣ a + M₀ * t₁ := (Finset.mem_filter.mp ht₁).2
      have hd₂ : d ∣ a + M₀ * t₂ := (Finset.mem_filter.mp ht₂).2
      have hsub₁ : a + M₀ * t₁ - (a + M₀ * t₀) = M₀ * (t₁ - t₀) := by
        rw [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
      have hsub₂ : a + M₀ * t₂ - (a + M₀ * t₀) = M₀ * (t₂ - t₀) := by
        rw [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
      have hdvd₁ : d ∣ t₁ - t₀ := by
        have h := Nat.dvd_sub hd₁ ht₀_dvd
        rw [hsub₁] at h
        exact hcop.dvd_of_dvd_mul_left h
      have hdvd₂ : d ∣ t₂ - t₀ := by
        have h := Nat.dvd_sub hd₂ ht₀_dvd
        rw [hsub₂] at h
        exact hcop.dvd_of_dvd_mul_left h
      have heq₁ : t₁ - t₀ = d * f t₁ := (Nat.mul_div_cancel' hdvd₁).symm
      have heq₂ : t₂ - t₀ = d * f t₂ := (Nat.mul_div_cancel' hdvd₂).symm
      rw [hfeq] at heq₁
      omega
    calc S.card ≤ (Finset.range (T / d + 1)).card :=
          Finset.card_le_card_of_injOn f hmaps hinj
      _ = T / d + 1 := Finset.card_range _

private lemma sum_inv_sq_Icc_three_le (K : ℕ) :
    ∑ r ∈ Finset.Icc 3 K, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 / 2 := by
  by_cases hK : K < 3
  · have hemp : Finset.Icc 3 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp]
    norm_num
  · push Not at hK
    suffices h : ∑ r ∈ Finset.Icc 3 K, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 / 2 - 1 / (K : ℝ) by
      have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
      have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
      linarith
    induction K, hK using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      norm_num
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hkpos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

private lemma exists_squarefree_in_progression (X a M₀ : ℕ)
    (hX : 100 ≤ X) (h8le : 8 ≤ M₀) (h8dvd : 8 ∣ M₀) (ha_lt : a < M₀) (ha_cop : Nat.Coprime a M₀) :
    let U := X + M₀
    ∃ t ∈ Finset.Icc (X + 1) (X + U ^ 3),
      Squarefree (a + M₀ * t) ∧ a + M₀ * t ≤ 4 * U ^ 4 := by
  intro U
  set T := U ^ 3
  set I := Finset.Icc (X + 1) (X + T)
  have hU_ge : 108 ≤ U := by dsimp [U]; omega
  have hI_card : I.card = T := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hmax_bound : ∀ t ∈ I, a + M₀ * t ≤ 4 * U ^ 4 := by
    intro t ht
    have ht_le : t ≤ X + U ^ 3 := (Finset.mem_Icc.mp ht).2
    have haU : a ≤ U := by dsimp [U]; omega
    have hMU : M₀ ≤ U := by dsimp [U]; omega
    have hXU : X ≤ U := by dsimp [U]; omega
    have htU : t ≤ U + U ^ 3 := le_trans ht_le (Nat.add_le_add_right hXU _)
    calc a + M₀ * t ≤ U + U * (U + U ^ 3) :=
          Nat.add_le_add haU (Nat.mul_le_mul hMU htU)
      _ = U + U ^ 2 + U ^ 4 := by ring
      _ ≤ U ^ 4 + U ^ 4 + 2 * U ^ 4 := by
          have h1 : U ≤ U ^ 4 := by
            calc U = U ^ 1 := (pow_one U).symm
              _ ≤ U ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          have h2 : U ^ 2 ≤ U ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
      _ = 4 * U ^ 4 := by ring
  let Rset := (Finset.Icc 3 (2 * U ^ 2)).filter (fun r => Nat.Coprime (r * r) M₀)
  let bad := I.filter (fun t => ¬Squarefree (a + M₀ * t))
  have hbad_sub : bad ⊆ Rset.biUnion (fun r => I.filter (fun t => r * r ∣ a + M₀ * t)) := by
    intro t ht
    have htI : t ∈ I := (Finset.mem_filter.mp ht).1
    have hnsq : ¬Squarefree (a + M₀ * t) := (Finset.mem_filter.mp ht).2
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨r, hr_prime, hrr_dvd⟩ := hnsq
    have hr_not_dvd_M : ¬(r ∣ M₀) := by
      intro hrM
      have hr_qt : r ∣ a + M₀ * t := dvd_trans (dvd_mul_right r r) hrr_dvd
      have hr_Mt : r ∣ M₀ * t := dvd_mul_of_dvd_left hrM t
      have hr_a : r ∣ a := (Nat.dvd_add_iff_left hr_Mt).mpr hr_qt
      have hr_gcd : r ∣ Nat.gcd a M₀ := Nat.dvd_gcd hr_a hrM
      rw [ha_cop.gcd_eq_one] at hr_gcd
      exact hr_prime.not_dvd_one hr_gcd
    have hr_cop : Nat.Coprime r M₀ := (hr_prime.coprime_iff_not_dvd).mpr hr_not_dvd_M
    have hrr_cop : Nat.Coprime (r * r) M₀ := hr_cop.mul_left hr_cop
    have hr_ne_two : r ≠ 2 := by
      intro h2
      subst h2
      exact hr_not_dvd_M (dvd_trans (by decide : 2 ∣ 8) h8dvd)
    have hr_ge_3 : 3 ≤ r := by
      have := hr_prime.two_le
      omega
    have hqt_pos : 0 < a + M₀ * t := by
      have ht_lo := (Finset.mem_Icc.mp htI).1
      have : 0 < M₀ * t := Nat.mul_pos (by omega) (by omega)
      omega
    have hrr_le : r * r ≤ (2 * U ^ 2) * (2 * U ^ 2) := by
      calc r * r ≤ a + M₀ * t := Nat.le_of_dvd hqt_pos hrr_dvd
        _ ≤ 4 * U ^ 4 := hmax_bound t htI
        _ = (2 * U ^ 2) * (2 * U ^ 2) := by ring
    have hr_le : r ≤ 2 * U ^ 2 := Nat.mul_self_le_mul_self_iff.mp hrr_le
    refine Finset.mem_biUnion.mpr ⟨r, ?_, Finset.mem_filter.mpr ⟨htI, hrr_dvd⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_ge_3, hr_le⟩, hrr_cop⟩
  have hbad_lt : bad.card < I.card := by
    have h1 : bad.card ≤ ∑ r ∈ Rset, (I.filter (fun t => r * r ∣ a + M₀ * t)).card :=
      le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
    have h2 : (bad.card : ℝ) ≤
        ∑ r ∈ Rset, ((I.filter (fun t => r * r ∣ a + M₀ * t)).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ r ∈ Rset, ((I.filter (fun t => r * r ∣ a + M₀ * t)).card : ℝ) ≤
        ∑ r ∈ Rset, ((T : ℝ) / ((r : ℝ) ^ 2) + 1) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_Icc := (Finset.mem_filter.mp hr).1
      have hr_cop := (Finset.mem_filter.mp hr).2
      have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr_Icc).1
      have hcard := card_progression_div_le X T a M₀ (r * r) (by positivity) hr_cop
      have hcast : ((I.filter (fun t => r * r ∣ a + M₀ * t)).card : ℝ) ≤
          ((T / (r * r) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      have hdiv : ((T / (r * r) : ℕ) : ℝ) ≤ (T : ℝ) / ((r * r : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at hcast hdiv ⊢
      rw [sq]
      linarith
    set K : ℕ := 2 * U ^ 2
    have h4 : ∑ r ∈ Rset, ((T : ℝ) / ((r : ℝ) ^ 2) + 1) ≤
        ∑ r ∈ Finset.Icc 3 K, ((T : ℝ) / ((r : ℝ) ^ 2) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun r : ℕ => Nat.Coprime (r * r) M₀) (Finset.Icc 3 K))
        (fun r _ _ => by positivity)
    have h5 : ∑ r ∈ Finset.Icc 3 K, ((T : ℝ) / ((r : ℝ) ^ 2) + 1) ≤
        (T : ℝ) * (1 / 2) + 2 * (U : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have hs1 : ∑ r ∈ Finset.Icc 3 K, (T : ℝ) / ((r : ℝ) ^ 2) =
          (T : ℝ) * ∑ r ∈ Finset.Icc 3 K, (1 : ℝ) / ((r : ℝ) ^ 2) := by
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
      have hs2 : ∑ _r ∈ Finset.Icc 3 K, (1 : ℝ) ≤ 2 * (U : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        have hle : K + 1 - 3 ≤ 2 * U ^ 2 := by dsimp [K]; omega
        exact_mod_cast hle
      have hinv := sum_inv_sq_Icc_three_le K
      rw [hs1]
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := by positivity
      nlinarith
    have hcomb : (bad.card : ℝ) ≤ (T : ℝ) * (1 / 2) + 2 * (U : ℝ) ^ 2 :=
      le_trans h2 (le_trans h3 (le_trans h4 h5))
    have hU_real : (108 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge
    have hT_eq : (T : ℝ) = (U : ℝ) ^ 3 := by dsimp [T]; push_cast; rfl
    have hlt_real : (bad.card : ℝ) < (I.card : ℝ) := by
      rw [hI_card, hT_eq]
      rw [hT_eq] at hcomb
      have hU2 : (0 : ℝ) < (U : ℝ) ^ 2 := by positivity
      nlinarith
    exact_mod_cast hlt_real
  have hdiff_ne : (I \ bad).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hemp
    have hsub : I ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hbad_lt)
  obtain ⟨t, ht⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at ht
  have hsq : Squarefree (a + M₀ * t) := by
    by_contra hnsq
    exact ht.2 (Finset.mem_filter.mpr ⟨ht.1, hnsq⟩)
  exact ⟨t, ht.1, hsq, hmax_bound t ht.1⟩

private lemma log_log_q_le_three_log_X {X q : ℕ} (hX : 100 ≤ X) (hq_lo : 100 ≤ q)
    (hq_hi : q ≤ 4 * (X + ∏ m ∈ modSet X, m) ^ 4) :
    Real.log (Real.log (q : ℝ)) ≤ 3 * Real.log (X : ℝ) := by
  have hM_eq : ∏ m ∈ modSet X, m = 8 * ∏ p ∈ oddPrimes X, p :=
    Finset.prod_insert (eight_not_mem_oddPrimes X)
  have hsub : oddPrimes X ⊆ Finset.Icc 1 X := by
    intro p hp
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
  have hcard : (oddPrimes X).card ≤ X := by
    calc (oddPrimes X).card ≤ (Finset.Icc 1 X).card := Finset.card_le_card hsub
      _ = X := by rw [Nat.card_Icc]; omega
  have hprod_le : ∏ p ∈ oddPrimes X, p ≤ X ^ X := by
    calc ∏ p ∈ oddPrimes X, p ≤ ∏ _p ∈ oddPrimes X, X :=
          Finset.prod_le_prod (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      _ = X ^ (oddPrimes X).card := by rw [Finset.prod_const]
      _ ≤ X ^ X := Nat.pow_le_pow_right (by omega) hcard
  have hX_le_pow : X ≤ X ^ X := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ X := Nat.pow_le_pow_right (by omega) (by omega)
  have hU_le : X + ∏ m ∈ modSet X, m ≤ 9 * X ^ X := by
    rw [hM_eq]
    omega
  have h26244 : 4 * 9 ^ 4 ≤ X ^ X := by
    calc 4 * 9 ^ 4 = 26244 := by norm_num
      _ ≤ 100 ^ 3 := by norm_num
      _ ≤ X ^ 3 := Nat.pow_le_pow_left hX 3
      _ ≤ X ^ X := Nat.pow_le_pow_right (by omega) (by omega)
  have hq_pow : q ≤ X ^ (5 * X) := by
    calc q ≤ 4 * (9 * X ^ X) ^ 4 := le_trans hq_hi (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hU_le 4))
      _ = (4 * 9 ^ 4) * (X ^ X) ^ 4 := by ring
      _ ≤ (X ^ X) * (X ^ X) ^ 4 := Nat.mul_le_mul_right _ h26244
      _ = X ^ (5 * X) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_real : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hq_real : (100 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hlogq_le1 : Real.log (q : ℝ) ≤ (5 * X : ℝ) * Real.log (X : ℝ) := by
    have hqr : (q : ℝ) ≤ ((X : ℝ) ^ (5 * X)) := by exact_mod_cast hq_pow
    have hl := Real.log_le_log hq_pos hqr
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have hlogX_le_X : Real.log (X : ℝ) ≤ (X : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hX_pos]
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hlogq_le_cube : Real.log (q : ℝ) ≤ (X : ℝ) ^ 3 := by
    calc Real.log (q : ℝ) ≤ 5 * (X : ℝ) * Real.log (X : ℝ) := by linarith
      _ ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) := by
          have h5X : (5 : ℝ) * (X : ℝ) ≤ (X : ℝ) * (X : ℝ) := by nlinarith
          exact le_trans (mul_le_mul_of_nonneg_right h5X hlogX_nonneg)
            (mul_le_mul_of_nonneg_left hlogX_le_X (by positivity))
      _ = (X : ℝ) ^ 3 := by ring
  calc Real.log (Real.log (q : ℝ)) ≤ Real.log ((X : ℝ) ^ 3) :=
        Real.log_le_log hlogq_pos hlogq_le_cube
    _ = 3 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num

/-! ### Section 2: Jacobi Character Properties and Small-Prime Positivity -/

private def chi (q n : ℕ) : ℝ :=
  (jacobiSym (n : ℤ) q : ℝ)

private lemma chi_one (q : ℕ) : chi q 1 = 1 := by
  simp [chi]

private lemma chi_mul (q m n : ℕ) : chi q (m * n) = chi q m * chi q n := by
  simp only [chi, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]

private lemma chi_add_q (q n : ℕ) : chi q (n + q) = chi q n := by
  unfold chi
  congr 1
  apply jacobiSym.mod_left'
  push_cast
  exact Int.add_emod_right (n : ℤ) (q : ℤ)

private lemma chi_mod (q n : ℕ) : chi q (n % q) = chi q n := by
  unfold chi
  congr 1
  rw [jacobiSym.mod_left (n : ℤ) q, Int.natCast_emod]

private lemma chi_coprime_dichotomy {q n : ℕ} (hcop : Nat.Coprime n q) :
    chi q n = 1 ∨ chi q n = -1 := by
  unfold chi
  have hgcd : Int.gcd (n : ℤ) q = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcop
  rcases jacobiSym.eq_one_or_neg_one hgcd with h | h
  · left; simp [h]
  · right; simp [h]

private lemma chi_not_coprime {q n : ℕ} (hq : 3 ≤ q) (hncop : ¬Nat.Coprime n q) :
    chi q n = 0 := by
  unfold chi
  have hgcd : Int.gcd (n : ℤ) q ≠ 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hncop
  have hz : jacobiSym (n : ℤ) q = 0 := jacobiSym.eq_zero_iff.mpr ⟨by omega, hgcd⟩
  simp [hz]

private lemma chi_q_sub {q r : ℕ} (_hq3 : 3 ≤ q) (hq4 : q % 4 = 3) (_hr1 : 1 ≤ r) (hrq : r ≤ q) :
    chi q (q - r) = -chi q r := by
  have hodd : Odd q := Nat.odd_iff.mpr (by omega)
  unfold chi
  have hmod : ((q - r : ℕ) : ℤ) % (q : ℤ) = (-(r : ℤ)) % (q : ℤ) := by
    rw [Nat.cast_sub hrq]
    have : ((q : ℤ) - (r : ℤ)) = -(r : ℤ) + 1 * (q : ℤ) := by ring
    rw [this, Int.add_mul_emod_self_right]
  rw [jacobiSym.mod_left' hmod, jacobiSym.neg (r : ℤ) hodd, ZMod.χ₄_nat_three_mod_four hq4]
  push_cast
  ring

private lemma chi_q_sub_one_neg_one {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q % 4 = 3) :
    Nat.Coprime (q - 1) q ∧ chi q (q - 1) = -1 := by
  refine ⟨?_, ?_⟩
  · have h : Nat.Coprime (q - 1) ((q - 1) + 1) := by simp
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
  · rw [chi_q_sub hq3 hq4 (by omega) (by omega), chi_one]

private lemma chi_eq_one_on_primes_le_X {X a M₀ t : ℕ}
    (hM₀ : M₀ = ∏ m ∈ modSet X, m) (ha8 : a % 8 = 7) (h8dvd : 8 ∣ M₀)
    (ha_odd : ∀ p ∈ oddPrimes X, a % p = (if p % 4 = 1 then 1 else p - 1)) :
    let q := a + M₀ * t
    ∀ p : ℕ, p.Prime → p ≤ X → chi q p = 1 := by
  intro q p hp hpX
  have hq8 : q % 8 = 7 := by
    obtain ⟨k, hk⟩ := h8dvd
    have : a + M₀ * t = a + 8 * (k * t) := by rw [hk]; ring
    omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hq4 : q % 4 = 3 := by omega
  rcases eq_or_ne p 2 with rfl | hp2
  · unfold chi
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiSym.at_two hq_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    have h1 : q % 2 ≠ 0 := by omega
    have h2 : q % 8 = 1 ∨ q % 8 = 7 := Or.inr hq8
    simp only [h1, h2, ↓reduceIte]
    norm_num
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hpmem : p ∈ oddPrimes X :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpX⟩, hp⟩
    have hpdvd : p ∣ M₀ := by
      rw [hM₀]
      exact Finset.dvd_prod_of_mem (fun m => m) (Finset.mem_insert_of_mem hpmem)
    have hqp_mod : q % p = a % p := by
      dsimp [q]
      obtain ⟨k, hk⟩ := hpdvd
      rw [hk, mul_assoc, Nat.add_mul_mod_self_left]
    have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
    have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hqp_modZ : (q : ℤ) % (p : ℤ) = ((a % p : ℕ) : ℤ) % (p : ℤ) := by
      rw [← Int.natCast_emod, hqp_mod, ← Int.natCast_emod, Nat.mod_mod]
    unfold chi
    rcases Nat.odd_mod_four_iff.mp hp_mod2 with hp1 | hp3_mod
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hp1 hq_odd,
        jacobiSym.mod_left' hqp_modZ, ha_odd p hpmem]
      simp only [hp1, ↓reduceIte]
      simp
    · have hp_ne1 : p % 4 ≠ 1 := by omega
      rw [jacobiSym.quadratic_reciprocity_three_mod_four hp3_mod hq4,
        jacobiSym.mod_left' hqp_modZ, ha_odd p hpmem]
      simp only [hp_ne1, ↓reduceIte]
      have hsub_mod : ((p - 1 : ℕ) : ℤ) % (p : ℤ) = (-1 : ℤ) % (p : ℤ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have : ((p : ℤ) - 1) = (-1 : ℤ) + 1 * (p : ℤ) := by ring
        rw [this, Int.add_mul_emod_self_right]
      rw [jacobiSym.mod_left' hsub_mod, jacobiSym.at_neg_one hp_odd,
        ZMod.χ₄_nat_three_mod_four hp3_mod]
      norm_num

private lemma chi_eq_one_on_Icc {X q : ℕ}
    (hprimes : ∀ p : ℕ, p.Prime → p ≤ X → chi q p = 1) :
    ∀ n ∈ Finset.Icc 1 X, chi q n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    obtain ⟨hm1, hmX⟩ := Finset.mem_Icc.mp hm
    rcases eq_or_ne m 1 with rfl | hm_ne1
    · exact chi_one q
    · have hm2 : 2 ≤ m := by omega
      let p := m.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hm_ne1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp_le_m : p ≤ m := Nat.le_of_dvd (by omega) hp_dvd
      obtain ⟨k, hk⟩ := hp_dvd
      have hk_pos : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk; omega
        · omega
      have hk_lt : k < m := by
        have hp2 : 2 ≤ p := hp_prime.two_le
        nlinarith
      have hk_mem : k ∈ Finset.Icc 1 X :=
        Finset.mem_Icc.mpr ⟨hk_pos, le_trans (le_of_lt hk_lt) hmX⟩
      rw [hk, chi_mul, hprimes p hp_prime (le_trans hp_le_m hmX),
        ih k hk_lt hk_mem, mul_one]

private lemma sum_chi_Icc_q_sub_one {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q % 4 = 3) :
    ∑ r ∈ Finset.Icc 1 (q - 1), chi q r = 0 := by
  have hrefl : ∑ r ∈ Finset.Icc 1 (q - 1), chi q r =
      ∑ r ∈ Finset.Icc 1 (q - 1), chi q (q - r) := by
    refine Finset.sum_bij (fun r _ => q - r) ?_ ?_ ?_ ?_
    · intro r hr
      have := Finset.mem_Icc.mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have := Finset.mem_Icc.mp hr₁
      have := Finset.mem_Icc.mp hr₂
      omega
    · intro b hb
      have := Finset.mem_Icc.mp hb
      exact ⟨q - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      have := Finset.mem_Icc.mp hr
      rw [show q - (q - r) = r by omega]
  have hneg : ∑ r ∈ Finset.Icc 1 (q - 1), chi q (q - r) =
      -(∑ r ∈ Finset.Icc 1 (q - 1), chi q r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hI := Finset.mem_Icc.mp hr
    exact chi_q_sub hq3 hq4 hI.1 (by omega)
  linarith

/-! ### Section 3: Gauss Sum Factorization and Exact Magnitude -/

private noncomputable def e_q (q : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (q : ℂ))

private lemma e_q_periodic {q : ℕ} (hq : 0 < q) (k : ℤ) :
    e_q q (k % (q : ℤ)) = e_q q k := by
  unfold e_q
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdiv : (k : ℤ) = k % (q : ℤ) + (q : ℤ) * (k / (q : ℤ)) :=
    (Int.emod_add_mul_ediv k q).symm
  conv_rhs => rw [hdiv]
  push_cast
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((k % (q : ℤ) : ℤ) + (q : ℂ) * ((k / (q : ℤ) : ℤ) : ℂ)) / (q : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((k % (q : ℤ) : ℤ) : ℂ) / (q : ℂ) +
        ((k / (q : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hq0]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma e_q_mod_nat {q : ℕ} (hq : 0 < q) (m : ℕ) :
    e_q q ((m % q : ℕ) : ℤ) = e_q q (m : ℤ) := by
  rw [Int.natCast_emod, e_q_periodic hq]

private noncomputable def gaussSum (q n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range q, (chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ)

private lemma sum_range_mul_mod_eq {α : Type*} [AddCommMonoid α] {q u : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime u q) (f : ℕ → α) :
    ∑ r ∈ Finset.range q, f ((u * r) % q) = ∑ x ∈ Finset.range q, f x := by
  let g : ℕ → ℕ := fun r => (u * r) % q
  have hsub : (Finset.range q).image g ⊆ Finset.range q := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hinj : Set.InjOn g (Finset.range q : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    dsimp [g] at heq
    wlog hle : r₂ ≤ r₁ generalizing r₁ r₂
    · exact (this hr₂ hr₁ heq.symm (by omega)).symm
    have hmod : u * r₁ ≡ u * r₂ [MOD q] := heq
    have hdvd : q ∣ u * r₁ - u * r₂ := by
      rw [← Nat.modEq_iff_dvd' (Nat.mul_le_mul_left u hle)]
      exact hmod.symm
    rw [← Nat.mul_sub_left_distrib] at hdvd
    have hdvd_diff : q ∣ r₁ - r₂ := hcop.symm.dvd_of_dvd_mul_left hdvd
    rcases eq_or_ne (r₁ - r₂) 0 with h0 | hne
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_diff
      omega
  have hcard : ((Finset.range q).image g).card = (Finset.range q).card :=
    Finset.card_image_of_injOn hinj
  have himg : (Finset.range q).image g = Finset.range q :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  calc ∑ r ∈ Finset.range q, f ((u * r) % q)
      = ∑ x ∈ (Finset.range q).image g, f x := (Finset.sum_image hinj).symm
    _ = ∑ x ∈ Finset.range q, f x := by rw [himg]

private lemma exists_nonsquare_jacobi_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g : ℕ, Nat.Coprime g p ∧ jacobiSym (g : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have hjac : jacobiSym (a.val : ℤ) p = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    simpa [ZMod.natCast_zmod_val] using ha
  have hcop : Nat.Coprime a.val p := by
    by_contra hnc
    have hgcd : Int.gcd (a.val : ℤ) p ≠ 1 := by
      rw [Int.gcd_natCast_natCast]; exact hnc
    have hz := jacobiSym.eq_zero_iff.mpr ⟨hp.ne_zero, hgcd⟩
    omega
  exact ⟨a.val, hcop, hjac⟩

private lemma gaussSum_eq_chi_mul {q : ℕ} (hq3 : 3 ≤ q) (hq_odd : Odd q)
    (hq_sqf : Squarefree q) (n : ℕ) :
    gaussSum q n = (chi q n : ℂ) * gaussSum q 1 := by
  have hq_pos : 0 < q := by omega
  by_cases hcop : Nat.Coprime n q
  · have hrew : gaussSum q 1 = (chi q n : ℂ) * gaussSum q n := by
      unfold gaussSum
      rw [← sum_range_mul_mod_eq hq_pos hcop]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [one_mul]
      rw [chi_mod q (n * r), chi_mul q n r, e_q_mod_nat hq_pos (n * r)]
      push_cast
      ring
    have hsq : (chi q n : ℂ) * (chi q n : ℂ) = 1 := by
      rcases chi_coprime_dichotomy hcop with h | h <;> simp [h]
    rw [hrew, ← mul_assoc, hsq, one_mul]
  · rw [chi_not_coprime hq3 hcop, Complex.ofReal_zero, zero_mul]
    have hgcd_ne1 : Nat.gcd n q ≠ 1 := hcop
    obtain ⟨p, hp_prime, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
    have hp_n : p ∣ n := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left n q)
    have hp_q : p ∣ q := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right n q)
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have : Even q := even_iff_two_dvd.mpr hp_q
      exact (Nat.not_even_iff_odd.mpr hq_odd) this
    obtain ⟨m, hqm⟩ := hp_q
    have hm_pos : 0 < m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hqm; omega
      · omega
    have hpm_cop : Nat.Coprime p m := by
      refine (hp_prime.coprime_iff_not_dvd).mpr fun hpm => ?_
      obtain ⟨k, hk⟩ := hpm
      have hpp : p * p ∣ q := ⟨k, by rw [hqm, hk]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hq_sqf p hp_prime) hpp
    obtain ⟨g, hgp_cop, hgp_jac⟩ := exists_nonsquare_jacobi_neg_one hp_prime hp_ne2
    let crt := Nat.chineseRemainder hpm_cop g 1
    let u := crt.val + q
    have hu_ge1 : 1 ≤ u := by dsimp [u]; omega
    have hu_mod_p : u % p = g % p := by
      dsimp [u]
      rw [hqm, Nat.add_mul_mod_self_left]
      exact crt.property.1
    have hu_mod_m : u % m = 1 % m := by
      dsimp [u]
      rw [hqm, mul_comm p m, Nat.add_mul_mod_self_left]
      exact crt.property.2
    have hu_cop_p : Nat.Coprime u p := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hu_mod_p, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hgp_cop
    have hu_cop_m : Nat.Coprime u m := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hu_mod_m, ← Nat.gcd_rec, Nat.gcd_comm]
      exact Nat.coprime_one_left m
    have hu_cop_q : Nat.Coprime u q := by
      rw [hqm]
      exact hu_cop_p.mul_right hu_cop_m
    have hchi_u : chi q u = -1 := by
      unfold chi
      have hmod_p : (u : ℤ) % (p : ℤ) = (g : ℤ) % (p : ℤ) := by
        exact_mod_cast hu_mod_p
      have hmod_m : (u : ℤ) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by
        exact_mod_cast hu_mod_m
      rw [hqm, jacobiSym.mul_right' (u : ℤ) hp_prime.ne_zero hm_pos.ne',
        jacobiSym.mod_left' hmod_p, hgp_jac,
        jacobiSym.mod_left' hmod_m, jacobiSym.one_left]
      norm_num
    have hq_dvd_nu : q ∣ n * (u - 1) := by
      obtain ⟨kn, hkn⟩ := hp_n
      have hm_u1 : m ∣ u - 1 := by
        rw [← Nat.modEq_iff_dvd' hu_ge1]
        exact hu_mod_m.symm
      obtain ⟨km, hkm⟩ := hm_u1
      refine ⟨kn * km, ?_⟩
      rw [hqm, hkn, hkm]
      ring
    have heq_phase : ∀ r : ℕ, e_q q ((n * ((u * r) % q) : ℕ) : ℤ) = e_q q ((n * r : ℕ) : ℤ) := by
      intro r
      rw [← e_q_mod_nat hq_pos (n * ((u * r) % q)), ← e_q_mod_nat hq_pos (n * r)]
      congr 2
      have h1 : (n * ((u * r) % q)) % q = (n * (u * r)) % q := Nat.mul_mod_mod n (u * r) q
      rw [h1]
      apply Nat.ModEq.symm
      have hle_ur : n * r ≤ n * (u * r) :=
        Nat.mul_le_mul_left n (Nat.le_mul_of_pos_left r (by omega : 0 < u))
      rw [Nat.modEq_iff_dvd' hle_ur]
      have hdiff : n * (u * r) - n * r = n * (u - 1) * r := by
        calc n * (u * r) - n * r = (n * u - n * 1) * r := by
              rw [Nat.sub_mul, mul_assoc]
              simp
          _ = n * (u - 1) * r := by rw [← Nat.mul_sub_left_distrib]
      rw [hdiff]
      exact dvd_mul_of_dvd_left hq_dvd_nu r
    have hself_neg : gaussSum q n = -gaussSum q n := by
      unfold gaussSum
      conv_lhs => rw [← sum_range_mul_mod_eq hq_pos hu_cop_q]
      have : ∀ r ∈ Finset.range q,
          (chi q ((u * r) % q) : ℂ) * e_q q ((n * ((u * r) % q) : ℕ) : ℤ) =
          -((chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ)) := by
        intro r _
        rw [chi_mod, chi_mul, hchi_u, heq_phase r]
        push_cast
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * gaussSum q n = 0 := by
      calc (2 : ℂ) * gaussSum q n = gaussSum q n + gaussSum q n := two_mul _
        _ = gaussSum q n + (-gaussSum q n) := by conv_rhs => rw [← hself_neg]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma sum_e_q_orthogonality {q r s : ℕ} (hq : 0 < q) (hr : r < q) (hs : s < q) :
    ∑ n ∈ Finset.range q, e_q q ((n * r : ℕ) : ℤ) * star (e_q q ((n * s : ℕ) : ℤ)) =
      if r = s then (q : ℂ) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let d : ℤ := (r : ℤ) - (s : ℤ)
  let z : ℂ := e_q q d
  have hterm : ∀ n : ℕ, e_q q ((n * r : ℕ) : ℤ) * star (e_q q ((n * s : ℕ) : ℤ)) = z ^ n := by
    intro n
    unfold e_q
    have hconj : star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n * s : ℕ) : ℤ) : ℂ) / (q : ℂ))) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (((n * s : ℕ) : ℤ) : ℂ) / (q : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [div_eq_mul_inv, map_ofNat, mul_comm, mul_left_comm, mul_assoc]
    rw [hconj, ← Complex.exp_add]
    dsimp [z, e_q, d]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hq0]
    ring
  simp_rw [hterm]
  by_cases hrs : r = s
  · subst hrs
    have hz1 : z = 1 := by simp [z, d, e_q]
    simp [hz1]
  · simp only [hrs, ↓reduceIte]
    have hzq : z ^ q = 1 := by
      dsimp [z, e_q]
      rw [← Complex.exp_nat_mul]
      have hcancel : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (q : ℂ)) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hq0]
      rw [hcancel]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hzne1 : z ≠ 1 := by
      intro hz1
      dsimp [z, e_q] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨m, hm⟩ := hz1
      have hpi0 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heqC : (d : ℂ) = (m : ℂ) * (q : ℂ) := by
        have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (q : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          calc (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (q : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (q : ℂ) := by ring
            _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
            _ = (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by ring
        have h2 : (d : ℂ) / (q : ℂ) = (m : ℂ) := mul_left_cancel₀ hpi0 h1
        exact (div_eq_iff hq0).mp h2
      have heqZ : d = m * (q : ℤ) := by exact_mod_cast heqC
      have hd_ne : d ≠ 0 := by dsimp [d]; omega
      have hm_ne : m ≠ 0 := fun h => hd_ne (by simp [heqZ, h])
      have habs : d.natAbs = m.natAbs * q := by
        rw [heqZ, Int.natAbs_mul, Int.natAbs_natCast]
      have hge : q ≤ d.natAbs := by
        rw [habs]
        exact Nat.le_mul_of_pos_left q (Int.natAbs_pos.mpr hm_ne)
      have hlt : d.natAbs < q := by dsimp [d]; omega
      omega
    rw [geom_sum_eq hzne1, hzq, sub_self, zero_div]

private lemma norm_gaussSum_one_sq {q : ℕ} (hq3 : 3 ≤ q) (hq_odd : Odd q)
    (hq_sqf : Squarefree q) :
    ‖gaussSum q 1‖ ^ 2 = (q : ℝ) := by
  have hq_pos : 0 < q := by omega
  let S2 : ℝ := ∑ n ∈ Finset.range q, (chi q n) ^ 2
  have hS2_pos : 0 < S2 := by
    have h1mem : (1 : ℕ) ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    have h1pos : (0 : ℝ) < (chi q 1) ^ 2 := by rw [chi_one]; norm_num
    exact lt_of_lt_of_le h1pos (Finset.single_le_sum (fun n _ => sq_nonneg (chi q n)) h1mem)
  have hlhs : ∑ n ∈ Finset.range q, ‖gaussSum q n‖ ^ 2 = ‖gaussSum q 1‖ ^ 2 * S2 := by
    calc ∑ n ∈ Finset.range q, ‖gaussSum q n‖ ^ 2
        = ∑ n ∈ Finset.range q, ‖(chi q n : ℂ) * gaussSum q 1‖ ^ 2 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [gaussSum_eq_chi_mul hq3 hq_odd hq_sqf n]
      _ = ∑ n ∈ Finset.range q, (chi q n) ^ 2 * ‖gaussSum q 1‖ ^ 2 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      _ = ‖gaussSum q 1‖ ^ 2 * S2 := by
            rw [← Finset.sum_mul, mul_comm]
  have hrhs_C : (∑ n ∈ Finset.range q, ((‖gaussSum q n‖ ^ 2 : ℝ) : ℂ)) =
      ((q : ℝ) : ℂ) * (S2 : ℂ) := by
    have hnormC : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hstar_real : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := by
      intro x
      rw [Complex.star_def, Complex.conj_ofReal]
    have hstep1 : (∑ n ∈ Finset.range q, ((‖gaussSum q n‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n ∈ Finset.range q, ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
          (chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ) *
            ((chi q s : ℂ) * star (e_q q ((n * s : ℕ) : ℤ))) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hnormC, gaussSum, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [star_mul, hstar_real]
      ring
    rw [hstep1, Finset.sum_comm]
    calc ∑ r ∈ Finset.range q, ∑ n ∈ Finset.range q, ∑ s ∈ Finset.range q,
          (chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ) * ((chi q s : ℂ) * star (e_q q ((n * s : ℕ) : ℤ)))
        = ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
            (chi q r : ℂ) * (chi q s : ℂ) *
              ∑ n ∈ Finset.range q, e_q q ((n * r : ℕ) : ℤ) * star (e_q q ((n * s : ℕ) : ℤ)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
            (chi q r : ℂ) * (chi q s : ℂ) * (if r = s then (q : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [sum_e_q_orthogonality hq_pos (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)]
      _ = ((q : ℝ) : ℂ) * (S2 : ℂ) := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
            dsimp [S2]
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrmem : r < q := Finset.mem_range.mp hr
            simp only [hrmem, ↓reduceIte]
            ring
  have hrhs : ∑ n ∈ Finset.range q, ‖gaussSum q n‖ ^ 2 = (q : ℝ) * S2 := by
    exact_mod_cast hrhs_C
  nlinarith

private noncomputable def sinTransform (q n : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (q - 1),
    chi q r * Real.sin (2 * Real.pi * (n : ℝ) * (r : ℝ) / (q : ℝ))

private lemma gaussSum_eq_I_mul_sinTransform {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q % 4 = 3) (n : ℕ) :
    gaussSum q n = Complex.I * (sinTransform q n : ℂ) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hrange : gaussSum q n =
      ∑ r ∈ Finset.Icc 1 (q - 1), (chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ) := by
    unfold gaussSum
    have h0 : chi q 0 = 0 := chi_not_coprime hq3 (by
      rw [Nat.coprime_zero_left]
      omega)
    have hsplit : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), h0]
    simp
  have hrefl : ∑ r ∈ Finset.Icc 1 (q - 1), (chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ) =
      ∑ r ∈ Finset.Icc 1 (q - 1), (chi q (q - r) : ℂ) * e_q q ((n * (q - r) : ℕ) : ℤ) := by
    refine Finset.sum_bij (fun r _ => q - r) ?_ ?_ ?_ ?_
    · intro r hr; have := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega
    · intro b hb; have := Finset.mem_Icc.mp hb
      exact ⟨q - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; have := Finset.mem_Icc.mp hr; rw [show q - (q - r) = r by omega]
  have hphase : ∀ r ∈ Finset.Icc 1 (q - 1),
      e_q q ((n * (q - r) : ℕ) : ℤ) =
        Complex.exp (-(((2 * Real.pi * (n : ℝ) * (r : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    intro r hr
    have hI := Finset.mem_Icc.mp hr
    have hmod : ((n * (q - r) : ℕ) : ℤ) % (q : ℤ) = (-(n * r : ℤ)) % (q : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      have : (n : ℤ) * ((q : ℤ) - (r : ℤ)) = -((n : ℤ) * (r : ℤ)) + (n : ℤ) * (q : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_right]
    rw [← e_q_periodic (by omega) ((n * (q - r) : ℕ) : ℤ), hmod, e_q_periodic (by omega)]
    unfold e_q
    congr 1
    push_cast
    ring
  have hpos_phase : ∀ r ∈ Finset.Icc 1 (q - 1),
      e_q q ((n * r : ℕ) : ℤ) =
        Complex.exp (((2 * Real.pi * (n : ℝ) * (r : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro r _
    unfold e_q
    congr 1
    push_cast
    ring
  have h2 : (2 : ℂ) * gaussSum q n =
      (2 : ℂ) * (Complex.I * (sinTransform q n : ℂ)) := by
    rw [two_mul, hrange, ← Finset.sum_add_distrib]
    conv_lhs => rw [show ∑ r ∈ Finset.Icc 1 (q - 1),
        ((chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ) + (chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ)) =
      (∑ r ∈ Finset.Icc 1 (q - 1), (chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ)) +
      (∑ r ∈ Finset.Icc 1 (q - 1), (chi q r : ℂ) * e_q q ((n * r : ℕ) : ℤ)) from
        Finset.sum_add_distrib]
    conv_lhs => rhs; rw [hrefl]
    rw [← Finset.sum_add_distrib]
    unfold sinTransform
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hI := Finset.mem_Icc.mp hr
    rw [chi_q_sub hq3 hq4 hI.1 (by omega), hpos_phase r hr, hphase r hr]
    set θ : ℝ := 2 * Real.pi * (n : ℝ) * (r : ℝ) / (q : ℝ)
    rw [Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
    have hinv : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)⁻¹ =
        Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
      have hmul : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
          (Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I) = 1 := by
        have : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
            (Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I) =
            Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 := by
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [this, Complex.cos_sq_add_sin_sq]
      exact inv_eq_of_mul_eq_one_right hmul
    rw [hinv, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  exact mul_left_cancel₀ two_ne_zero h2

private lemma sinTransform_eq_chi_mul {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q % 4 = 3)
    (hq_sqf : Squarefree q) (n : ℕ) :
    sinTransform q n = chi q n * sinTransform q 1 := by
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have h := gaussSum_eq_chi_mul hq3 hq_odd hq_sqf n
  rw [gaussSum_eq_I_mul_sinTransform hq3 hq4 n, gaussSum_eq_I_mul_sinTransform hq3 hq4 1] at h
  have h' : Complex.I * (sinTransform q n : ℂ) =
      Complex.I * (((chi q n * sinTransform q 1 : ℝ) : ℂ)) := by
    rw [h]
    push_cast
    ring
  have hC := mul_left_cancel₀ Complex.I_ne_zero h'
  exact_mod_cast hC

private lemma abs_sinTransform_one {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q % 4 = 3)
    (hq_sqf : Squarefree q) :
    |sinTransform q 1| = Real.sqrt (q : ℝ) := by
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hnorm := norm_gaussSum_one_sq hq3 hq_odd hq_sqf
  rw [gaussSum_eq_I_mul_sinTransform hq3 hq4 1, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnorm
  rw [← Real.sqrt_sq_eq_abs, hnorm]

/-! ### Section 4: Fejer-Smoothed Sawtooth and Total Variation Without Integration -/

private noncomputable def sigmaSaw (X : ℕ) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X,
    (1 - (n : ℝ) / ((X : ℝ) + 1)) * (Real.sin ((n : ℝ) * θ) / (n : ℝ))

private noncomputable def sigmaSawDeriv (X : ℕ) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X,
    (1 - (n : ℝ) / ((X : ℝ) + 1)) * Real.cos ((n : ℝ) * θ)

private lemma fejer_nonneg_core (X : ℕ) (θ : ℝ) :
    ((X : ℝ) + 1) + 2 * ∑ n ∈ Finset.Icc 1 X, (((X : ℝ) + 1) - (n : ℝ)) * Real.cos ((n : ℝ) * θ) =
      (∑ j ∈ Finset.range (X + 1), Real.cos ((j : ℝ) * θ)) ^ 2 +
      (∑ j ∈ Finset.range (X + 1), Real.sin ((j : ℝ) * θ)) ^ 2 := by
  induction X with
  | zero =>
    simp
  | succ k ih =>
    have hsplit_lhs :
        (((k + 1 : ℕ) : ℝ) + 1) +
          2 * ∑ n ∈ Finset.Icc 1 (k + 1), ((((k + 1 : ℕ) : ℝ) + 1) - (n : ℝ)) * Real.cos ((n : ℝ) * θ) =
        (((k : ℝ) + 1) + 2 * ∑ n ∈ Finset.Icc 1 k, (((k : ℝ) + 1) - (n : ℝ)) * Real.cos ((n : ℝ) * θ)) +
          (1 + 2 * ∑ n ∈ Finset.Icc 1 (k + 1), Real.cos ((n : ℝ) * θ)) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hLast : (k : ℝ) + 1 + 1 - ((k : ℝ) + 1) = 1 := by ring
      rw [hLast, one_mul]
      have hsum : ∑ x ∈ Finset.Icc 1 k, ((k : ℝ) + 1 + 1 - (x : ℝ)) * Real.cos ((x : ℝ) * θ) =
          (∑ x ∈ Finset.Icc 1 k, ((k : ℝ) + 1 - (x : ℝ)) * Real.cos ((x : ℝ) * θ)) +
          (∑ x ∈ Finset.Icc 1 k, Real.cos ((x : ℝ) * θ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsum, Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring
    have hsplit_rhs :
        (∑ j ∈ Finset.range (k + 2), Real.cos ((j : ℝ) * θ)) ^ 2 +
        (∑ j ∈ Finset.range (k + 2), Real.sin ((j : ℝ) * θ)) ^ 2 =
        ((∑ j ∈ Finset.range (k + 1), Real.cos ((j : ℝ) * θ)) ^ 2 +
         (∑ j ∈ Finset.range (k + 1), Real.sin ((j : ℝ) * θ)) ^ 2) +
        (1 + 2 * ∑ j ∈ Finset.range (k + 1), Real.cos ((((k + 1 : ℕ) : ℝ) - (j : ℝ)) * θ)) := by
      rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1)]
      set Ck := ∑ j ∈ Finset.range (k + 1), Real.cos ((j : ℝ) * θ)
      set Sk := ∑ j ∈ Finset.range (k + 1), Real.sin ((j : ℝ) * θ)
      have hcs : Real.cos (((k + 1 : ℕ) : ℝ) * θ) ^ 2 + Real.sin (((k + 1 : ℕ) : ℝ) * θ) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      have hcross : Ck * Real.cos (((k + 1 : ℕ) : ℝ) * θ) + Sk * Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
          ∑ j ∈ Finset.range (k + 1), Real.cos ((((k + 1 : ℕ) : ℝ) - (j : ℝ)) * θ) := by
        dsimp [Ck, Sk]
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sub_mul, Real.cos_sub]
        ring
      nlinarith [hcs, hcross]
    have hreindex : ∑ j ∈ Finset.range (k + 1), Real.cos ((((k + 1 : ℕ) : ℝ) - (j : ℝ)) * θ) =
        ∑ n ∈ Finset.Icc 1 (k + 1), Real.cos ((n : ℝ) * θ) := by
      refine Finset.sum_bij (fun j _ => k + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        have := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have := Finset.mem_range.mp hj₁
        have := Finset.mem_range.mp hj₂
        omega
      · intro n hn
        have := Finset.mem_Icc.mp hn
        exact ⟨k + 1 - n, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hlt := Finset.mem_range.mp hj
        rw [Nat.cast_sub (by omega)]
    rw [hsplit_lhs, ih, hsplit_rhs, hreindex]

private lemma two_sigmaSawDeriv_add_one_nonneg (X : ℕ) (θ : ℝ) :
    0 ≤ 2 * sigmaSawDeriv X θ + 1 := by
  have hXpos : (0 : ℝ) < (X : ℝ) + 1 := by positivity
  have hid : ((X : ℝ) + 1) * (2 * sigmaSawDeriv X θ + 1) =
      ((X : ℝ) + 1) + 2 * ∑ n ∈ Finset.Icc 1 X, (((X : ℝ) + 1) - (n : ℝ)) * Real.cos ((n : ℝ) * θ) := by
    unfold sigmaSawDeriv
    rw [mul_add, mul_one, ← mul_assoc, mul_comm ((X : ℝ) + 1) 2, mul_assoc, Finset.mul_sum]
    have hsum : ∑ n ∈ Finset.Icc 1 X,
        ((X : ℝ) + 1) * ((1 - (n : ℝ) / ((X : ℝ) + 1)) * Real.cos ((n : ℝ) * θ)) =
        ∑ n ∈ Finset.Icc 1 X, (((X : ℝ) + 1) - (n : ℝ)) * Real.cos ((n : ℝ) * θ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp [hXpos.ne']
    rw [hsum]
    ring
  have hsq : 0 ≤ ((X : ℝ) + 1) * (2 * sigmaSawDeriv X θ + 1) := by
    rw [hid, fejer_nonneg_core]
    positivity
  exact nonneg_of_mul_nonneg_right hsq hXpos

private lemma hasDerivAt_sigmaSaw (X : ℕ) (θ : ℝ) :
    HasDerivAt (sigmaSaw X) (sigmaSawDeriv X θ) θ := by
  unfold sigmaSaw sigmaSawDeriv
  refine HasDerivAt.fun_sum fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hmul : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
  have hsin : HasDerivAt (fun t : ℝ => Real.sin ((n : ℝ) * t))
      (Real.cos ((n : ℝ) * θ) * (n : ℝ)) θ :=
    (Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ hmul
  have hdiv : HasDerivAt (fun t : ℝ => Real.sin ((n : ℝ) * t) / (n : ℝ))
      (Real.cos ((n : ℝ) * θ)) θ := by
    convert hsin.div_const (n : ℝ) using 1
    field_simp [hn0]
  exact hdiv.const_mul (1 - (n : ℝ) / ((X : ℝ) + 1))

private lemma monotone_two_sigmaSaw_add_id (X : ℕ) :
    Monotone (fun θ : ℝ => 2 * sigmaSaw X θ + θ) := by
  have hdiff : Differentiable ℝ (fun θ : ℝ => 2 * sigmaSaw X θ + θ) := fun θ =>
    (((hasDerivAt_sigmaSaw X θ).const_mul 2).add (hasDerivAt_id θ)).differentiableAt
  refine monotone_of_deriv_nonneg hdiff fun θ => ?_
  have hd : HasDerivAt (fun t : ℝ => 2 * sigmaSaw X t + t) (2 * sigmaSawDeriv X θ + 1) θ :=
    ((hasDerivAt_sigmaSaw X θ).const_mul 2).add (hasDerivAt_id θ)
  rw [hd.deriv]
  exact two_sigmaSawDeriv_add_one_nonneg X θ

private lemma abs_sigmaSaw_sub_le (X : ℕ) {a b : ℝ} (hab : a ≤ b) :
    |sigmaSaw X b - sigmaSaw X a| ≤ (sigmaSaw X b + b) - (sigmaSaw X a + a) := by
  have hmono := monotone_two_sigmaSaw_add_id X hab
  dsimp at hmono
  rw [abs_le]
  constructor <;> linarith

private lemma sigmaSaw_zero (X : ℕ) : sigmaSaw X 0 = 0 := by
  unfold sigmaSaw
  simp

private lemma sigmaSaw_two_pi (X : ℕ) : sigmaSaw X (2 * Real.pi) = 0 := by
  unfold sigmaSaw
  refine Finset.sum_eq_zero fun n _ => ?_
  have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (n : ℝ) * (2 * Real.pi) = (((2 * n : ℕ) : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi _
  simp [hsin]

private lemma sum_variation_sigmaSaw_le_two_pi (X q : ℕ) (hq3 : 3 ≤ q) :
    let θ : ℕ → ℝ := fun r => 2 * Real.pi * (r : ℝ) / (q : ℝ)
    ∑ r ∈ Finset.Icc 1 (q - 2), |sigmaSaw X (θ (r + 1)) - sigmaSaw X (θ r)| ≤ 2 * Real.pi := by
  intro θ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let g : ℝ → ℝ := fun t => sigmaSaw X t + t
  have hg_mono : Monotone g := by
    intro a b hab
    have h1 := monotone_two_sigmaSaw_add_id X hab
    dsimp [g] at h1 ⊢
    linarith
  have hθ_mono : ∀ r : ℕ, θ r ≤ θ (r + 1) := by
    intro r
    dsimp [θ]
    have : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
    exact div_le_div_of_nonneg_right (by nlinarith) hq_pos.le
  have hsum_le : ∑ r ∈ Finset.Icc 1 (q - 2), |sigmaSaw X (θ (r + 1)) - sigmaSaw X (θ r)| ≤
      ∑ r ∈ Finset.Icc 1 (q - 2), (g (θ (r + 1)) - g (θ r)) :=
    Finset.sum_le_sum fun r _ => abs_sigmaSaw_sub_le X (hθ_mono r)
  have htelescope : ∀ K : ℕ, 1 ≤ K →
      ∑ r ∈ Finset.Icc 1 K, (g (θ (r + 1)) - g (θ r)) = g (θ (K + 1)) - g (θ 1) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      ring
  have htel := htelescope (q - 2) (by omega)
  rw [show q - 2 + 1 = q - 1 by omega] at htel
  have hθ1_ge : 0 ≤ θ 1 := by dsimp [θ]; positivity
  have hθlast_le : θ (q - 1) ≤ 2 * Real.pi := by
    dsimp [θ]
    rw [div_le_iff₀ hq_pos]
    have hle : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    nlinarith
  have hg0 : g 0 = 0 := by simp [g, sigmaSaw_zero]
  have hg2pi : g (2 * Real.pi) = 2 * Real.pi := by simp [g, sigmaSaw_two_pi]
  calc ∑ r ∈ Finset.Icc 1 (q - 2), |sigmaSaw X (θ (r + 1)) - sigmaSaw X (θ r)|
      ≤ g (θ (q - 1)) - g (θ 1) := htel ▸ hsum_le
    _ ≤ g (2 * Real.pi) - g 0 := sub_le_sub (hg_mono hθlast_le) (hg_mono hθ1_ge)
    _ = 2 * Real.pi := by rw [hg2pi, hg0, sub_zero]

/-! ### Section 5: Abel Summation and Harmonic Lower Bound -/

private lemma abel_sum_Icc (q : ℕ) (hq3 : 3 ≤ q) (a f : ℕ → ℝ) :
    let S : ℕ → ℝ := fun m => ∑ r ∈ Finset.Icc 1 m, a r
    S (q - 1) = 0 →
    ∑ r ∈ Finset.Icc 1 (q - 1), a r * f r =
      ∑ r ∈ Finset.Icc 1 (q - 2), S r * (f r - f (r + 1)) := by
  intro S hSq
  have hgeneral : ∀ K : ℕ, 1 ≤ K →
      ∑ r ∈ Finset.Icc 1 K, a r * f r =
        (∑ r ∈ Finset.Icc 1 (K - 1), S r * (f r - f (r + 1))) + S K * f K := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      simp [S]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      have hSk : S (k + 1) = S k + a (k + 1) := by
        dsimp [S]
        exact Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1) _
      rw [show k + 1 - 1 = k by omega]
      have hR : ∑ r ∈ Finset.Icc 1 k, S r * (f r - f (r + 1)) =
          (∑ r ∈ Finset.Icc 1 (k - 1), S r * (f r - f (r + 1))) + S k * (f k - f (k + 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1)]
        rw [show (k - 1) + 1 = k by omega]
      rw [hR, hSk]
      ring
  have h := hgeneral (q - 1) (by omega)
  rw [show q - 1 - 1 = q - 2 by omega, hSq, zero_mul, add_zero] at h
  exact h

private lemma fejer_harmonic_lower {X : ℕ} (hX : 100 ≤ X) :
    (1 / 2 : ℝ) * Real.log (X : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 X, (1 - (n : ℝ) / ((X : ℝ) + 1)) / (n : ℝ) := by
  have hharm : Real.log ((X : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
    have hind : ∀ K : ℕ, 1 ≤ K → Real.log ((K : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        norm_num
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
        have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
            (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          have heq1 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [heq1, ← Real.log_div hk2_pos.ne' hk1_pos.ne']
          have hbound := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
          have hdiff : (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) - 1 =
              (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            field_simp [hk1_pos.ne']
            ring
          linarith
        linarith
    exact hind X (by omega)
  have hsplit : ∑ n ∈ Finset.Icc 1 X, (1 - (n : ℝ) / ((X : ℝ) + 1)) / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) - (X : ℝ) / ((X : ℝ) + 1) := by
    have hX1 : (X : ℝ) + 1 ≠ 0 := by positivity
    have hterm : ∀ n ∈ Finset.Icc 1 X,
        (1 - (n : ℝ) / ((X : ℝ) + 1)) / (n : ℝ) = (1 : ℝ) / (n : ℝ) - 1 / ((X : ℝ) + 1) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0, hX1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, show X + 1 - 1 = X by omega, nsmul_eq_mul]
    ring
  have hfrac_le1 : (X : ℝ) / ((X : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hlogX_lt : Real.log (X : ℝ) ≤ Real.log ((X : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h13 : (1 / 3 : ℝ) ≤ Real.exp (-2 / 3) := by
      linarith [Real.add_one_le_exp (-2 / 3)]
    have hexp23 : Real.exp (2 / 3) ≤ 3 := by
      have hmul : (1 / 3 : ℝ) * Real.exp (2 / 3) ≤ Real.exp (-2 / 3) * Real.exp (2 / 3) :=
        mul_le_mul_of_nonneg_right h13 (Real.exp_nonneg _)
      rw [← Real.exp_add, show (-2 / 3 : ℝ) + 2 / 3 = 0 by ring, Real.exp_zero] at hmul
      linarith
    have he2 : Real.exp 2 = Real.exp (2 / 3) * Real.exp (2 / 3) * Real.exp (2 / 3) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have h0 : 0 ≤ Real.exp (2 / 3) := Real.exp_nonneg _
    have hsq : Real.exp (2 / 3) * Real.exp (2 / 3) ≤ 9 := by nlinarith
    have hcube : Real.exp 2 ≤ 27 := by nlinarith
    have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  rw [hsplit]
  linarith

end Conjectures.Goldbach.Paley1932Aux

theorem Conjectures.Goldbach.Paley1932CharacterSumOmegaLogLog : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ Q0 : ℕ, ∃ q : ℕ, Q0 ≤ q ∧ 3 ≤ q ∧
    ∃ χ : ℕ → ℝ,
      χ 1 = 1 ∧
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) ∧
      (∀ n : ℕ, χ (n + q) = χ n) ∧
      (∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1) ∧
      (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) ∧
      (∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1) ∧
      ∃ M : ℕ, 1 ≤ M ∧ M ≤ q ∧
        c * Real.sqrt (q : ℝ) * Real.log (Real.log (q : ℝ)) ≤
          |Finset.sum (Finset.Icc 1 M) χ|) := by
  open Conjectures.Goldbach.Paley1932Aux in
  refine ⟨1 / (12 * Real.pi), by positivity, ?_⟩
  intro Q0
  let X : ℕ := max 100 Q0
  have hX100 : 100 ≤ X := le_max_left 100 Q0
  have hXQ0 : Q0 ≤ X := le_max_right 100 Q0
  let M₀ : ℕ := ∏ m ∈ modSet X, m
  obtain ⟨h8le, h8dvd, a, ha_lt, ha_cop, ha8, ha_odd⟩ := exists_crt_base X
  obtain ⟨t, ht_mem, hq_sqf, hq_hi⟩ :=
    exists_squarefree_in_progression X a M₀ hX100 h8le h8dvd ha_lt ha_cop
  let q : ℕ := a + M₀ * t
  have ht_lo : X + 1 ≤ t := (Finset.mem_Icc.mp ht_mem).1
  have hq_ge_X : X < q := by
    dsimp [q]
    have : 8 * (X + 1) ≤ M₀ * t := Nat.mul_le_mul h8le ht_lo
    omega
  have hq100 : 100 ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  have hqQ0 : Q0 ≤ q := by omega
  have hq8 : q % 8 = 7 := by
    dsimp [q, M₀]
    obtain ⟨k, hk⟩ := h8dvd
    have : a + (∏ m ∈ modSet X, m) * t = a + 8 * (k * t) := by rw [hk]; ring
    omega
  have hq4 : q % 4 = 3 := by omega
  refine ⟨q, hqQ0, hq3, chi q, chi_one q, chi_mul q, chi_add_q q,
    fun n h => chi_coprime_dichotomy h, fun n h => chi_not_coprime hq3 h, ?_, ?_⟩
  · obtain ⟨hcop1, hval1⟩ := chi_q_sub_one_neg_one hq3 hq4
    exact ⟨q - 1, hcop1, hval1⟩
  · let S : ℕ → ℝ := fun m => ∑ r ∈ Finset.Icc 1 m, chi q r
    have hIcc_ne : (Finset.Icc 1 q).Nonempty := Finset.nonempty_Icc.mpr (by omega)
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image (Finset.Icc 1 q) (fun m => |S m|) hIcc_ne
    obtain ⟨hM1, hMq⟩ := Finset.mem_Icc.mp hM_mem
    refine ⟨M, hM1, hMq, ?_⟩
    set B : ℝ := |S M|
    have hB_nonneg : 0 ≤ B := abs_nonneg _
    let θ : ℕ → ℝ := fun r => 2 * Real.pi * (r : ℝ) / (q : ℝ)
    have hSq1 : S (q - 1) = 0 := sum_chi_Icc_q_sub_one hq3 hq4
    have habel := abel_sum_Icc q hq3 (chi q) (fun r => sigmaSaw X (θ r)) hSq1
    have hupper : |∑ r ∈ Finset.Icc 1 (q - 1), chi q r * sigmaSaw X (θ r)| ≤ 2 * Real.pi * B := by
      rw [habel]
      calc |∑ r ∈ Finset.Icc 1 (q - 2), S r * (sigmaSaw X (θ r) - sigmaSaw X (θ (r + 1)))|
          ≤ ∑ r ∈ Finset.Icc 1 (q - 2), |S r * (sigmaSaw X (θ r) - sigmaSaw X (θ (r + 1)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.Icc 1 (q - 2), |S r| * |sigmaSaw X (θ (r + 1)) - sigmaSaw X (θ r)| := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [abs_mul, abs_sub_comm]
        _ ≤ ∑ r ∈ Finset.Icc 1 (q - 2), B * |sigmaSaw X (θ (r + 1)) - sigmaSaw X (θ r)| := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrI := Finset.mem_Icc.mp hr
            have hrM : r ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨hrI.1, by omega⟩
            exact mul_le_mul_of_nonneg_right (hM_max r hrM) (abs_nonneg _)
        _ = B * ∑ r ∈ Finset.Icc 1 (q - 2), |sigmaSaw X (θ (r + 1)) - sigmaSaw X (θ r)| := by
            rw [← Finset.mul_sum]
        _ ≤ B * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_left (sum_variation_sigmaSaw_le_two_pi X q hq3) hB_nonneg
        _ = 2 * Real.pi * B := by ring
    have hswap : ∑ r ∈ Finset.Icc 1 (q - 1), chi q r * sigmaSaw X (θ r) =
        sinTransform q 1 *
          ∑ n ∈ Finset.Icc 1 X, (1 - (n : ℝ) / ((X : ℝ) + 1)) / (n : ℝ) := by
      unfold sigmaSaw
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hprimes := chi_eq_one_on_primes_le_X (M₀ := M₀) (t := t) rfl ha8 h8dvd ha_odd
      have hon1 : ∀ n ∈ Finset.Icc 1 X, chi q n = 1 := chi_eq_one_on_Icc hprimes
      refine Finset.sum_congr rfl fun n hn => ?_
      have hsin_eq : ∑ r ∈ Finset.Icc 1 (q - 1),
          chi q r * ((1 - (n : ℝ) / ((X : ℝ) + 1)) * (Real.sin ((n : ℝ) * θ r) / (n : ℝ))) =
          ((1 - (n : ℝ) / ((X : ℝ) + 1)) / (n : ℝ)) * sinTransform q n := by
        unfold sinTransform
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [θ]
        have : (n : ℝ) * (2 * Real.pi * (r : ℝ) / (q : ℝ)) =
            2 * Real.pi * (n : ℝ) * (r : ℝ) / (q : ℝ) := by ring
        rw [this]
        ring
      rw [hsin_eq, sinTransform_eq_chi_mul hq3 hq4 hq_sqf n, hon1 n hn, one_mul, mul_comm]
    have hlower : (1 / 6 : ℝ) * Real.sqrt (q : ℝ) * Real.log (Real.log (q : ℝ)) ≤
        |∑ r ∈ Finset.Icc 1 (q - 1), chi q r * sigmaSaw X (θ r)| := by
      rw [hswap, abs_mul, abs_sinTransform_one hq3 hq4 hq_sqf]
      have hharm := fejer_harmonic_lower hX100
      have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
      have hsum_pos : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (1 - (n : ℝ) / ((X : ℝ) + 1)) / (n : ℝ) :=
        le_trans (by positivity) hharm
      rw [abs_of_nonneg hsum_pos]
      have hll := log_log_q_le_three_log_X hX100 hq100 hq_hi
      have h1 : (1 / 6 : ℝ) * Real.log (Real.log (q : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by
        linarith
      calc (1 / 6 : ℝ) * Real.sqrt (q : ℝ) * Real.log (Real.log (q : ℝ))
          = Real.sqrt (q : ℝ) * ((1 / 6 : ℝ) * Real.log (Real.log (q : ℝ))) := by ring
        _ ≤ Real.sqrt (q : ℝ) * ((1 / 2 : ℝ) * Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (q : ℝ) * ∑ n ∈ Finset.Icc 1 X, (1 - (n : ℝ) / ((X : ℝ) + 1)) / (n : ℝ) :=
            mul_le_mul_of_nonneg_left hharm (Real.sqrt_nonneg _)
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hcomb : (1 / 6 : ℝ) * Real.sqrt (q : ℝ) * Real.log (Real.log (q : ℝ)) ≤ 2 * Real.pi * B :=
      le_trans hlower hupper
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 12 * Real.pi)]
    linarith
