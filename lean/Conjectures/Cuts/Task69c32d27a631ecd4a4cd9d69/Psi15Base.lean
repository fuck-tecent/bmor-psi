import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime
import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.ThetaCommon
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.PsiSubThetaTight

noncomputable section

namespace M69c.Psi15

open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiLogGrid ChebyshevRangeA94d.PsiHybrid
open ChebyshevRangeA94d.PsiAffine ChebyshevRangeA94d.PsiVariantWalk
open M69c.ThetaCommon M69c.PsiSubTheta
open scoped Classical

abbrev A0 : ℕ := 1000002830352
abbrev B : ℕ := 1873002119184
abbrev startLo : ℕ := 59267177206817862083
abbrev startHi : ℕ := 59267178021332456153
abbrev pCap5 : ℕ := 3326824368
abbrev tCap5 : ℕ := 5909101
abbrev qCap5 : ℕ := 10495

abbrev KS : ℕ := 463571621
abbrev NG : ℕ := 41
abbrev GK : ℕ := 261632
abbrev WN : ℕ := 10726928
abbrev CW : ℕ := 26563699
abbrev TA : ℕ := 106254796
abbrev HP1 : ℕ := 132818495
abbrev HP2 : ℕ := 159382194
abbrev TP : ℕ := 185945893
abbrev TM : ℕ := 239073291
abbrev TT : ℕ := 261590425
abbrev TQ : ℕ := 155334443
abbrev EX : ℕ := 12
abbrev NM : ℕ := 65170000
abbrev K0 : ℕ := 463571629
abbrev K1 : ℕ := 474298523
abbrev SPAN : ℕ := 1023
abbrev F_SCALE : ℕ := 16777216
abbrev S_SCALE : ℕ := 4194304
abbrev WORD : ℕ := 3145728

/-! ## Extended tag bounds (up to 3,400,000,000) reusing Psi14.tg -/

theorem p6a_page_ext {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 3400000000) :
    Psi14.pageStart n ≤ n ∧ 704 * (n - Psi14.pageStart n) ≤ Psi14.pageStart n ∧
      n - Psi14.pageStart n ≤ 98303 := by
  by_cases h : n ≤ 2147483647
  · exact Psi14.p6a_page h1 h
  · have hlen : Psi14.pageLen n = 98304 := by
      rw [Psi14.p6a_pageLen, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [Psi14.p6a_pageStart, hlen]
    have hmod : (n - 1) % 98304 < 98304 := Nat.mod_lt _ (by decide)
    have hdiv : 98304 * ((n - 1) / 98304) + (n - 1) % 98304 = n - 1 := Nat.div_add_mod _ _
    omega

set_option maxRecDepth 5000 in
theorem p6a_raw_ext {n : ℕ} (hn : 64 ≤ n) (hcap : n ≤ 3400000000) :
    ((Psi14.raw2 n).1 : ℝ) ≤ (PsiWalkFive.D : ℝ) * Real.log n ∧
    (PsiWalkFive.D : ℝ) * Real.log n ≤ ((Psi14.raw2 n).2 : ℝ) ∧
    (Psi14.raw2 n).2 ≤ (Psi14.raw2 n).1 + 101000000000000000000 := by
  by_cases hsmall : n ≤ 2147483647
  · exact Psi14.p6a_raw hn hsmall
  · let b := n.log2 - 5
    let d := 2 ^ b
    let m := n / d
    let t := n % d
    have hn0 : n ≠ 0 := by omega
    have helo : 6 ≤ n.log2 := (Nat.le_log2 hn0).mpr (by omega)
    have hehi : n.log2 < 32 := (Nat.log2_lt hn0).mpr (by omega)
    have hb26 : b ≤ 26 := by dsimp [b]; omega
    have he : n.log2 = b + 5 := by dsimp [b]; omega
    have dp : 0 < d := Nat.two_pow_pos _
    have hr := (Nat.log2_eq_iff hn0).mp (rfl : n.log2 = n.log2)
    rw [he, pow_add] at hr
    have hm : 32 ≤ m := by
      apply (Nat.le_div_iff_mul_le dp).mpr
      change 32 * 2 ^ b ≤ n
      simpa only [Nat.reducePow, Nat.mul_comm] using hr.1
    have hm' : m < 64 := by
      apply (Nat.div_lt_iff_lt_mul dp).mpr
      have hu := hr.2
      rw [pow_succ, pow_add] at hu
      change n < 64 * 2 ^ b
      nlinarith only [hu]
    have ht : t < d := Nat.mod_lt _ dp
    have ha : 0 < m * d := Nat.mul_pos (by omega) dp
    have hv := PsiLogGrid.incr_width ha (show 32 * t ≤ m * d from Nat.mul_le_mul hm ht.le)
    have hwidth := Psi14.p6a_tab_width (m - 32) (by omega)
    have hwide : (Psi14.raw2 n).2 ≤ (Psi14.raw2 n).1 + 101000000000000000000 := by
      change b * Psi14.hi2 + PsiLogGrid.tableEntry Psi14.tabHi2 (m - 32) + PsiWalkFive.logIncHi (m * d) t ≤
        b * Psi14.lo2 + PsiLogGrid.tableEntry Psi14.tabLo2 (m - 32) + PsiWalkFive.logIncLo (m * d) t + _
      unfold Psi14.hi2 Psi14.lo2
      omega
    have hed : n / 2 ^ b * 2 ^ b + n % 2 ^ b = n := Nat.div_add_mod' _ _
    have hs := Psi14.p6a_bucket b (n / 2 ^ b) (n % 2 ^ b) hm hm'
    rw [hed] at hs
    change ((Psi14.raw2 n).1 : ℝ) ≤ (PsiWalkFive.D : ℝ) * Real.log n ∧
      (PsiWalkFive.D : ℝ) * Real.log n ≤ ((Psi14.raw2 n).2 : ℝ) at hs
    exact ⟨hs.1, hs.2, hwide⟩

theorem tg_bound_ext {n : ℕ} (h1 : 385 ≤ n) (h2 : n ≤ 3400000000) :
    (Psi14.tg n : ℝ) ≤ (Psi14.S' : ℝ) * Real.log n + 1 / 32 ∧
      (Psi14.S' : ℝ) * Real.log n < (Psi14.tg n : ℝ) + 1 := by
  by_cases hsmall : n ≤ 2147483647
  · exact Psi14.tg_bound h1 hsmall
  · obtain ⟨hp1, hp2, hp3⟩ := p6a_page_ext (by omega : 1 ≤ n) h2
    have htg := Psi14.p6a_tg n
    obtain ⟨n0, hn0⟩ : ∃ n0, n0 = Psi14.pageStart n := ⟨_, rfl⟩
    rw [← hn0] at hp1 hp2 hp3 htg
    obtain ⟨u, hu⟩ : ∃ u, u = n - n0 := ⟨_, rfl⟩
    rw [← hu] at hp2 hp3 htg
    have hn : n = n0 + u := by omega
    have hn64 : 64 ≤ n0 := by omega
    obtain ⟨hr1, hr2, hr3⟩ := p6a_raw_ext hn64 (by omega : n0 ≤ 3400000000)
    obtain ⟨bq, hbq⟩ : ∃ bq, bq = 4722366482869645213696 * (Psi14.raw2 n0).1 / PsiWalkFive.D := ⟨_, rfl⟩
    have hbase : Psi14.base72 n0 = bq + 8796093022208 := by rw [hbq]; exact Psi14.p6a_base n0
    have hb1 : bq * PsiWalkFive.D ≤ 4722366482869645213696 * (Psi14.raw2 n0).1 := by
      rw [hbq]; exact Nat.div_mul_le_self _ _
    have hb2 : 4722366482869645213696 * (Psi14.raw2 n0).1 < bq * PsiWalkFive.D + PsiWalkFive.D := by
      rw [hbq]; exact Nat.lt_div_mul_add (by decide)
    have hl1 : Psi14.lin72 n0 * n0 ≤ 4722366482869645213696 := Nat.div_mul_le_self _ _
    have hl2 : 4722366482869645213696 < Psi14.lin72 n0 * n0 + n0 := Nat.lt_div_mul_add (by omega)
    have hM : 0 < n0 * n0 := Nat.mul_pos (by omega) (by omega)
    have hq1 : Psi14.quad71 n0 * (n0 * n0) ≤ 2361183241434822606848 + (n0 * n0 - 1) :=
      Nat.div_mul_le_self _ _
    have hq2 : 2361183241434822606848 + (n0 * n0 - 1) < Psi14.quad71 n0 * (n0 * n0) + n0 * n0 :=
      Nat.lt_div_mul_add hM
    have hq1' : 2361183241434822606848 ≤ Psi14.quad71 n0 * (n0 * n0) := by omega
    have hq2' : Psi14.quad71 n0 * (n0 * n0) ≤ 2361183241434822606848 + n0 * n0 := by omega
    obtain ⟨ph, hph⟩ : ∃ ph, ph = Psi14.base72 n0 + Psi14.lin72 n0 * u - Psi14.quad71 n0 * (u * u) := ⟨_, rfl⟩
    rw [← hph] at htg
    have hphA : Psi14.base72 n0 + Psi14.lin72 n0 * u ≤ ph + Psi14.quad71 n0 * (u * u) := by omega
    have hphC : ph = 0 ∨ ph + Psi14.quad71 n0 * (u * u) = Psi14.base72 n0 + Psi14.lin72 n0 * u := by omega
    have ht1 : Psi14.tg n * 281474976710656 ≤ ph := by rw [htg]; exact Nat.div_mul_le_self _ _
    have ht2 : ph < Psi14.tg n * 281474976710656 + 281474976710656 := by
      rw [htg]; exact Nat.lt_div_mul_add (by norm_num)
    have hS : ((Psi14.S' : ℕ) : ℝ) = 16777216 := by norm_num [Psi14.S']
    have hD : ((PsiWalkFive.D : ℕ) : ℝ) = 1000000000000000000000000000000 := by
      norm_num [PsiWalkFive.D]
    have hbaser : (Psi14.base72 n0 : ℝ) = (bq : ℝ) + 8796093022208 := by exact_mod_cast hbase
    have hb1r : (bq : ℝ) * (PsiWalkFive.D : ℝ)
        ≤ 4722366482869645213696 * ((Psi14.raw2 n0).1 : ℝ) := by exact_mod_cast hb1
    have hb2r : 4722366482869645213696 * ((Psi14.raw2 n0).1 : ℝ)
        < (bq : ℝ) * (PsiWalkFive.D : ℝ) + (PsiWalkFive.D : ℝ) := by exact_mod_cast hb2
    have hr3r : ((Psi14.raw2 n0).2 : ℝ)
        ≤ ((Psi14.raw2 n0).1 : ℝ) + 101000000000000000000 := by exact_mod_cast hr3
    rw [hD] at hr1 hr2 hb1r hb2r
    have hl1r : (Psi14.lin72 n0 : ℝ) * (n0 : ℝ) ≤ 4722366482869645213696 := by exact_mod_cast hl1
    have hl2r : (4722366482869645213696 : ℝ) ≤ ((Psi14.lin72 n0 : ℝ) + 1) * (n0 : ℝ) := by
      have h : (4722366482869645213696 : ℝ) < (Psi14.lin72 n0 : ℝ) * (n0 : ℝ) + (n0 : ℝ) := by
        exact_mod_cast hl2
      linarith
    have hq1r : (2361183241434822606848 : ℝ) ≤ (Psi14.quad71 n0 : ℝ) * ((n0 : ℝ) * (n0 : ℝ)) := by
      exact_mod_cast hq1'
    have hq2r : (Psi14.quad71 n0 : ℝ) * ((n0 : ℝ) * (n0 : ℝ))
        ≤ 2361183241434822606848 + (n0 : ℝ) * (n0 : ℝ) := by exact_mod_cast hq2'
    have hN : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast (by omega : 0 < n0)
    have hU : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    have hUN : 704 * (u : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast hp2
    obtain ⟨c1, c2⟩ := Psi14.p6a_core hN hU hUN hl1r hl2r hq1r hq2r
    have hlogn : Real.log (n : ℝ) = Real.log ((n0 : ℝ) + (u : ℝ)) := by rw [hn, Nat.cast_add]
    have hl0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have e1 : (bq : ℝ) ≤ 4722366482869645213696 * Real.log (n0 : ℝ) := by linarith
    have e2 : 4722366482869645213696 * Real.log (n0 : ℝ) ≤ (bq : ℝ) + 1 + 477000000000 := by
      linarith
    have ht1r : (Psi14.tg n : ℝ) * 281474976710656 ≤ (ph : ℝ) := by exact_mod_cast ht1
    have ht2r : (ph : ℝ) < (Psi14.tg n : ℝ) * 281474976710656 + 281474976710656 := by exact_mod_cast ht2
    have hphAr : (Psi14.base72 n0 : ℝ) + (Psi14.lin72 n0 : ℝ) * (u : ℝ)
        ≤ (ph : ℝ) + (Psi14.quad71 n0 : ℝ) * ((u : ℝ) * (u : ℝ)) := by exact_mod_cast hphA
    have hu1 : (u : ℝ) ≤ 98303 := by exact_mod_cast hp3
    have hu2 : (u : ℝ) * (u : ℝ) ≤ 98303 * 98303 := mul_le_mul hu1 hu1 hU (by norm_num)
    rw [hS, hlogn]
    rw [hlogn] at hl0
    constructor
    · rcases hphC with h0 | h0
      · have h0r : (ph : ℝ) = 0 := by exact_mod_cast h0
        linarith
      · have h0r : (ph : ℝ) + (Psi14.quad71 n0 : ℝ) * ((u : ℝ) * (u : ℝ))
            = (Psi14.base72 n0 : ℝ) + (Psi14.lin72 n0 : ℝ) * (u : ℝ) := by exact_mod_cast h0
        linarith
    · linarith

theorem p6a_strict_ext {a b : ℕ} (ha : 385 ≤ a) (hab : a < b) (hb : b ≤ 3400000000)
    (hgap : 33 * b ≤ (b - a) * 536870912) : Psi14.tg a < Psi14.tg b := by
  have t1 := (tg_bound_ext ha (by omega)).1
  have t2 := (tg_bound_ext (by omega : 385 ≤ b) hb).2
  have hS : ((Psi14.S' : ℕ) : ℝ) = 16777216 := by norm_num [Psi14.S']
  rw [hS] at t1 t2
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlg : ((b : ℝ) - (a : ℝ)) / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne', inv_div] at h1
    have eq1 : 1 - (a : ℝ) / (b : ℝ) = ((b : ℝ) - (a : ℝ)) / (b : ℝ) := by field_simp
    linarith
  have hdiff : ((33 : ℝ) / 32) ≤ 16777216 * (Real.log (b : ℝ) - Real.log (a : ℝ)) := by
    have hgap_r : 33 * (b : ℝ) ≤ ((b : ℝ) - (a : ℝ)) * 536870912 := by
      rw [← Nat.cast_sub hab.le]
      exact_mod_cast hgap
    have : 33 / 32 ≤ 16777216 * (((b : ℝ) - (a : ℝ)) / (b : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hb0]; nlinarith
    linarith [mul_le_mul_of_nonneg_left hlg (by norm_num : (0 : ℝ) ≤ 16777216)]
  by_contra hc
  have hc' : Psi14.tg b ≤ Psi14.tg a := by omega
  have hc'' : (Psi14.tg b : ℝ) ≤ (Psi14.tg a : ℝ) := by exact_mod_cast hc'
  linarith

theorem tg_fiber_ext (k : ℕ) : occ (atoms pCap5) Psi14.tg k < 64 := by
  unfold occ
  by_contra hcon
  have hpos : 0 < (Finset.filter (fun a => Psi14.tg a = k) (atoms pCap5)).card := by omega
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image _ (fun a : ℕ => a) (Finset.card_pos.mp hpos)
  obtain ⟨ha0m, ha0k⟩ := Finset.mem_filter.mp ha0
  obtain ⟨c1, c2, c3⟩ := W11bMoment.atoms_bounds ha0m
  have hcap : pCap5 ≤ 3400000000 := by decide
  have hcard30 : ∀ r < 30, ((Finset.range 216).filter
      (fun i => (r + i) % 2 = 1 ∧ (r + i) % 3 ≠ 0 ∧ (r + i) % 5 ≠ 0)).card < 64 := by decide
  have hsub : Finset.filter (fun a => Psi14.tg a = k) (atoms pCap5)
      ⊆ ((Finset.range 216).filter (fun i =>
          (a0 % 30 + i) % 2 = 1 ∧ (a0 % 30 + i) % 3 ≠ 0 ∧ (a0 % 30 + i) % 5 ≠ 0)).image (fun i => a0 + i) := by
    intro a ha
    obtain ⟨ham, hak⟩ := Finset.mem_filter.mp ha
    have hale := hmin a ha
    obtain ⟨d1, d2, _⟩ := W11bMoment.atoms_bounds ham
    have d3 : Rough 562 a := (mem_atoms.mp ham).2.2
    have hlt216 : a < a0 + 216 := by
      by_contra hge
      have hgap : 33 * a ≤ (a - a0) * 536870912 := by omega
      have htg_lt := p6a_strict_ext (by omega : 385 ≤ a0) (by omega) (by omega) hgap
      omega
    have hodd : a % 2 = 1 := by
      by_contra he
      exact absurd (d3 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero (by omega))) (by decide)
    have hnd3 : a % 3 ≠ 0 := fun h => absurd (d3 3 (by decide) (Nat.dvd_of_mod_eq_zero h)) (by decide)
    have hnd5 : a % 5 ≠ 0 := fun h => absurd (d3 5 (by decide) (Nat.dvd_of_mod_eq_zero h)) (by decide)
    refine Finset.mem_image.mpr ⟨a - a0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    have hm2 : (a0 % 30 + (a - a0)) % 2 = a % 2 := by omega
    have hm3 : (a0 % 30 + (a - a0)) % 3 = a % 3 := by omega
    have hm5 : (a0 % 30 + (a - a0)) % 5 = a % 5 := by omega
    omega
  have hle := Finset.card_le_card hsub
  have him := Finset.card_image_le (f := fun i => a0 + i)
    (s := (Finset.range 216).filter (fun i =>
      (a0 % 30 + i) % 2 = 1 ∧ (a0 % 30 + i) % 3 ≠ 0 ∧ (a0 % 30 + i) % 5 ≠ 0))
  have h30 := hcard30 (a0 % 30) (Nat.mod_lt a0 (by decide))
  omega

theorem tg_lt_ext {n : ℕ} (h1 : 385 ≤ n) (h2 : n ≤ 3400000000) : Psi14.tg n < 4294967296 := by
  have t1 := (tg_bound_ext h1 h2).1
  have hS : ((Psi14.S' : ℕ) : ℝ) = 16777216 := by norm_num [Psi14.S']
  rw [hS] at t1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (n : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) := by
    have h' : (n : ℝ) ≤ 4294967296 := by exact_mod_cast (by omega : n ≤ 4294967296)
    have e : (2 : ℝ) ^ (32 : ℕ) = 4294967296 := by norm_num
    rw [e]; exact h'
  have hlog : Real.log (n : ℝ) ≤ 32 * Real.log 2 := by
    have h' := Real.log_le_log hn0 hn1
    rw [Real.log_pow] at h'
    have e : ((32 : ℕ) : ℝ) = 32 := by norm_num
    rw [e] at h'
    exact h'
  have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  by_contra hc
  have hc' : 4294967296 ≤ Psi14.tg n := by omega
  have hc'' : (4294967296 : ℝ) ≤ (Psi14.tg n : ℝ) := by exact_mod_cast hc'
  linarith

abbrev TagBound5 (tg : ℕ → ℕ) : Prop :=
  ∀ a ∈ atoms pCap5, (tg a : ℝ) ≤ (Psi14.S' : ℝ) * Real.log a + 1 / 32 ∧
    (Psi14.S' : ℝ) * Real.log a < (tg a : ℝ) + 1

theorem tagBound5 : TagBound5 Psi14.tg := by
  intro a ha
  obtain ⟨h1, h2, _⟩ := W11bMoment.atoms_bounds ha
  exact tg_bound_ext (by omega) (h2.trans (by decide : pCap5 ≤ 3400000000))

/-! ## Room constants (monotone 20e9 buckets covering [1e12, 1.90e12]) -/

def rTable : List ℕ := [1314361, 1369639, 1425136, 1480845, 1536760, 1592875, 1649184, 1705682, 1762362, 1819221, 1876253, 1933453, 1990818, 2048343, 2106023, 2163855, 2221835, 2279960, 2338225, 2396628, 2455165, 2513834, 2572631, 2631553, 2690597, 2749761, 2809043, 2868439, 2927947, 2987566, 3047291, 3107122, 3167057, 3227092, 3287227, 3347459, 3407786, 3468207, 3528720, 3589322, 3650013, 3710791, 3771654, 3832600, 3893628]

def bucketIdx (n : ℕ) : ℕ := min 44 ((n - 1000000000000) / 20000000000)

def roomConst (n : ℕ) : ℕ := rTable.getD (bucketIdx n) 0

theorem bucketIdx_mono {a b : ℕ} (hab : a ≤ b) : bucketIdx a ≤ bucketIdx b :=
  min_le_min_left 44 (Nat.div_le_div_right (Nat.sub_le_sub_right hab _))

def rTableMonoOK : Bool :=
  (List.range 45).all fun i =>
    (List.range 45).all fun j =>
      Nat.blt j i || Nat.ble (rTable.getD i 0) (rTable.getD j 0)

theorem rTableMonoOK_true : rTableMonoOK = true := by decide +kernel

theorem rTable_mono {i j : ℕ} (hij : i ≤ j) (hj : j < 45) :
    rTable.getD i 0 ≤ rTable.getD j 0 := by
  have h := rTableMonoOK_true
  simp only [rTableMonoOK, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Nat.blt_eq, Nat.ble_eq] at h
  rcases h i (lt_of_le_of_lt hij hj) j hj with hlt | hle
  · omega
  · exact hle

theorem roomConst_mono {a b : ℕ} (hab : a ≤ b) : roomConst a ≤ roomConst b := by
  unfold roomConst
  exact rTable_mono (bucketIdx_mono hab) (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide))

def bucketBoxOK (idx : ℕ) : Bool :=
  let B0 := 1000000000000 + idx * 20000000000
  let B1 := B0 + 20000000000
  let q1 := B1 / 1000
  let R := rTable.getD idx 0
  let L1 := (Psi14.raw2 1000).2 + (Psi14.raw2 q1).2
  let s1 := Nat.sqrt B1 + 1
  let c1 := icbrtHi B1
  let lhs := 8400 * L1 * ((R * 1000000 + 2409295 * s1) * 10 ^ 30 + (2 * c1 + 3) * 1000000 * L1)
  let rhs := 1000000 * B0 * 10 ^ 60
  Nat.ble lhs rhs

def bucketBoxAllOK : Bool := (List.range 45).all bucketBoxOK

theorem bucketBoxAllOK_true : bucketBoxAllOK = true := by decide +kernel

theorem bucketBoxOK_all (idx : ℕ) (hidx : idx < 45) : bucketBoxOK idx = true := by
  have h := bucketBoxAllOK_true
  simp only [bucketBoxAllOK, List.all_eq_true, List.mem_range] at h
  exact h idx hidx

private theorem log_1000_mul {q : ℕ} (hq1 : 1000000000 ≤ q) (hq2 : q ≤ 2000000000) :
    (((Psi14.raw2 1000).1 + (Psi14.raw2 q).1 : ℕ) : ℝ) / (10 ^ 30 : ℝ) ≤ Real.log ((1000 * q : ℕ) : ℝ) ∧
    Real.log ((1000 * q : ℕ) : ℝ) ≤ (((Psi14.raw2 1000).2 + (Psi14.raw2 q).2 : ℕ) : ℝ) / (10 ^ 30 : ℝ) := by
  have h1 := Psi14.p6a_raw (n := 1000) (by decide) (by decide)
  have h2 := Psi14.p6a_raw (n := q) (by omega) (by omega)
  have hD : (PsiWalkFive.D : ℝ) = 10 ^ 30 := by norm_num [PsiWalkFive.D]
  have hlm : Real.log ((1000 * q : ℕ) : ℝ) = Real.log (1000 : ℝ) + Real.log (q : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) (by exact_mod_cast (by omega : q ≠ 0))]
    norm_num
  rw [hD] at h1 h2
  norm_num at h1
  rw [hlm]
  push_cast
  constructor <;> linarith [h1.1, h1.2.1, h2.1, h2.2.1]

theorem roomConst_valid {n : ℕ} (h1 : 1000000000000 ≤ n) (h2 : n ≤ B) :
    ((roomConst n : ℝ) + (1023 / 1000 : ℝ) * √(n : ℝ)) ≤ thetaBudget (n : ℝ) := by
  let idx := bucketIdx n
  have hidx_lt : idx < 45 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
  have hB_le : B < 1000000000000 + 45 * 20000000000 := by decide
  have hdiv_lt : (n - 1000000000000) / 20000000000 ≤ 44 := by omega
  have hidx_eq : idx = (n - 1000000000000) / 20000000000 := Nat.min_eq_right hdiv_lt
  let B0 := 1000000000000 + idx * 20000000000
  let B1 := B0 + 20000000000
  have hn_ge : B0 ≤ n := by dsimp [B0]; rw [hidx_eq]; omega
  have hn_le : n ≤ B1 := by dsimp [B1, B0]; rw [hidx_eq]; omega
  let q0 := B0 / 1000
  let q1 := B1 / 1000
  have hB0_eq : B0 = 1000 * q0 := by dsimp [q0, B0]; omega
  have hB1_eq : B1 = 1000 * q1 := by dsimp [q1, B1, B0]; omega
  have hl0 := log_1000_mul (q := q0) (by dsimp [q0, B0]; omega) (by dsimp [q0, B0]; omega)
  have hl1 := log_1000_mul (q := q1) (by dsimp [q1, B1, B0]; omega) (by dsimp [q1, B1, B0]; omega)
  rw [← hB0_eq] at hl0
  rw [← hB1_eq] at hl1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB0_pos : (0 : ℝ) < (B0 : ℝ) := by exact_mod_cast (by dsimp [B0]; omega)
  have hB0_gt1 : (1 : ℝ) < (B0 : ℝ) := by exact_mod_cast (by dsimp [B0]; omega)
  have hlog_ge : Real.log (B0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hB0_pos (by exact_mod_cast hn_ge)
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (B1 : ℝ) := Real.log_le_log hn_pos (by exact_mod_cast hn_le)
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.log_pos hB0_gt1) hlog_ge
  let L1 := (Psi14.raw2 1000).2 + (Psi14.raw2 q1).2
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := by nlinarith [hl1.2, hlog_le]
  have hsqrt : √(n : ℝ) ≤ ((Nat.sqrt B1 + 1 : ℕ) : ℝ) := sqrt_le_succ_sqrt hn_le
  have hcbrt : (n : ℝ) ^ (1 / 3 : ℝ) ≤ ((icbrtHi B1 : ℕ) : ℝ) := cbrt_le_icbrtHi hn_le
  have hlog4 := log_four_le_rat
  have hchk : 8400 * L1 * ((rTable.getD idx 0 * 1000000 + 2409295 * (Nat.sqrt B1 + 1)) * 10 ^ 30 +
      (2 * icbrtHi B1 + 3) * 1000000 * L1) ≤ 1000000 * B0 * 10 ^ 60 :=
    Nat.le_of_ble_eq_true (bucketBoxOK_all idx hidx_lt)
  have hchk_r : (8400 : ℝ) * (L1 : ℝ) * ((((rTable.getD idx 0 : ℕ) : ℝ) * 1000000 +
      2409295 * ((Nat.sqrt B1 + 1 : ℕ) : ℝ)) * 10 ^ 30 +
      (2 * ((icbrtHi B1 : ℕ) : ℝ) + 3) * 1000000 * (L1 : ℝ)) ≤
      1000000 * (B0 : ℝ) * 10 ^ 60 := by
    exact_mod_cast hchk
  have hdiv1 : (B0 : ℝ) * 10 ^ 30 / (8400 * (L1 : ℝ)) ≤ (n : ℝ) / (8400 * Real.log (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hln_le : Real.log (n : ℝ) ≤ (L1 : ℝ) / 10 ^ 30 := le_trans hlog_le hl1.2
    have hB0_r : (B0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    nlinarith [mul_le_mul_of_nonneg_left hln_le (show (0 : ℝ) ≤ 8400 * 10 ^ 30 * (B0 : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hB0_r (show (0 : ℝ) ≤ 8400 * (L1 : ℝ) by positivity)]
  have hlhs : ((roomConst n : ℝ) + (1023 / 1000 : ℝ) * √(n : ℝ)) +
      (Real.log 4 * √(n : ℝ) + 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) + 3 * Real.log (n : ℝ)) ≤
      (B0 : ℝ) * 10 ^ 30 / (8400 * (L1 : ℝ)) := by
    have hr_eq : roomConst n = rTable.getD idx 0 := rfl
    rw [hr_eq]
    have h1_bound : (1023 / 1000 + Real.log 4) * √(n : ℝ) ≤ (2409295 / 1000000 : ℝ) * ((Nat.sqrt B1 + 1 : ℕ) : ℝ) := by
      have hsq_nn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
      have hs1_nn : (0 : ℝ) ≤ ((Nat.sqrt B1 + 1 : ℕ) : ℝ) := by positivity
      calc (1023 / 1000 + Real.log 4) * √(n : ℝ)
          ≤ (2409295 / 1000000 : ℝ) * √(n : ℝ) := by nlinarith [hlog4, hsq_nn]
        _ ≤ (2409295 / 1000000 : ℝ) * ((Nat.sqrt B1 + 1 : ℕ) : ℝ) := by nlinarith [hsqrt]
    have h2_bound : (2 * (n : ℝ) ^ (1 / 3 : ℝ) + 3) * Real.log (n : ℝ) ≤
        (2 * ((icbrtHi B1 : ℕ) : ℝ) + 3) * ((L1 : ℝ) / 10 ^ 30) := by
      have hln_le : Real.log (n : ℝ) ≤ (L1 : ℝ) / 10 ^ 30 := le_trans hlog_le hl1.2
      have hcb_nn : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
      have hc1_nn : (0 : ℝ) ≤ ((icbrtHi B1 : ℕ) : ℝ) := by positivity
      exact mul_le_mul (by linarith) hln_le hlog_pos.le (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have hscaled : (((rTable.getD idx 0 : ℕ) : ℝ) + (2409295 / 1000000 : ℝ) * ((Nat.sqrt B1 + 1 : ℕ) : ℝ) +
        (2 * ((icbrtHi B1 : ℕ) : ℝ) + 3) * ((L1 : ℝ) / 10 ^ 30)) * (8400 * (L1 : ℝ)) ≤
        (B0 : ℝ) * 10 ^ 30 := by
      nlinarith [hchk_r]
    nlinarith [h1_bound, h2_bound, hscaled, hL1_pos]
  unfold thetaBudget
  linarith

/-! ## Lower-bound-only walk state, correction, and cells -/

def HoldsLo (a l : ℕ) : Prop := (l : ℝ) ≤ accum a

def RangeLo (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n ≤ b → (n : ℝ) - (roomConst n : ℝ) ≤ Chebyshev.psi (n : ℝ)

theorem RangeLo.trans {a b c : ℕ} (h1 : RangeLo a b) (h2 : RangeLo b c) : RangeLo a c := by
  intro n hn1 hn2
  by_cases h : n ≤ b
  · exact h1 n hn1 h
  · exact h2 n (by omega) hn2

def StepLo (a l b u : ℕ) : Prop := HoldsLo a l → HoldsLo b u ∧ RangeLo a b

theorem StepLo.comp {a l b u c v : ℕ} (h1 : StepLo a l b u) (h2 : StepLo b u c v) : StepLo a l c v := by
  intro hs
  obtain ⟨hb, hr1⟩ := h1 hs
  obtain ⟨hc, hr2⟩ := h2 hb
  exact ⟨hc, hr1.trans hr2⟩

noncomputable def corr5 (n : ℕ) : ℝ :=
  3 * (S : ℝ) * pairMoment pCap5 n - 2 * (S : ℝ) * tripleMoment tCap5 n +
    (3 / 2 : ℝ) * (S : ℝ) * Psi14.quadMoment qCap5 n

noncomputable def pairs5 : Finset (ℕ × ℕ) := atoms pCap5 ×ˢ atoms pCap5
noncomputable def triples5 : Finset ((ℕ × ℕ) × ℕ) := (atoms tCap5 ×ˢ atoms tCap5) ×ˢ atoms tCap5
noncomputable def quads5 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (atoms qCap5 ×ˢ atoms qCap5) ×ˢ (atoms qCap5 ×ˢ atoms qCap5)

noncomputable def N25 (tg : ℕ → ℕ) (k : ℕ) : ℕ := count pairs5 (Psi14.tag2 tg) k
noncomputable def W25 (tg : ℕ → ℕ) (k : ℕ) : ℕ := weight pairs5 (Psi14.tag2 tg) k
noncomputable def N35 (tg : ℕ → ℕ) (k : ℕ) : ℕ := count triples5 (Psi14.tag3 tg) k
noncomputable def W35 (tg : ℕ → ℕ) (k : ℕ) : ℕ := weight triples5 (Psi14.tag3 tg) k
noncomputable def N45 (tg : ℕ → ℕ) (k : ℕ) : ℕ := count quads5 (Psi14.tag4 tg) k
noncomputable def W45 (tg : ℕ → ℕ) (k : ℕ) : ℕ := weight quads5 (Psi14.tag4 tg) k

noncomputable def upPos5 (tg : ℕ → ℕ) (k : ℕ) : ℕ :=
  6 * W25 tg (k + 1) + 3 * W45 tg (k + 1) + 12 * (N25 tg (k + 1) + N45 tg (k + 1)) + N35 tg (k - 4)

noncomputable def upNeg5 (tg : ℕ → ℕ) (k : ℕ) : ℕ := 4 * W35 tg (k - 4)

def UpValid5 (tg : ℕ → ℕ) (k v : ℕ) : Prop := upPos5 tg k ≤ v + upNeg5 tg k

theorem pairs5_real (n : ℕ) : realMass pairs5 Psi14.val2 n = pairMoment pCap5 n := by
  simp [realMass, pairs5, Psi14.val2, pairMoment, sum_product]

theorem triples5_real (n : ℕ) : realMass triples5 Psi14.val3 n = tripleMoment tCap5 n := by
  simp [realMass, triples5, Psi14.val3, tripleMoment, sum_product]

theorem quads5_real (n : ℕ) : realMass quads5 Psi14.val4 n = Psi14.quadMoment qCap5 n := by
  simp [realMass, quads5, Psi14.val4, Psi14.quadMoment, sum_product]

set_option maxRecDepth 5000 in
theorem increment5 {a b : ℕ} (hab : a ≤ b) (ha : 562 ≤ a) (hb : b ≤ B) :
    Chebyshev.psi b - Chebyshev.psi a = (∑ n ∈ roughRange 562 a b, Real.log n)
      - (1 / 2 : ℝ) * (pairMoment pCap5 b - pairMoment pCap5 a)
      + (1 / 3 : ℝ) * (tripleMoment tCap5 b - tripleMoment tCap5 a)
      - (1 / 4 : ℝ) * (Psi14.quadMoment qCap5 b - Psi14.quadMoment qCap5 a) + missedPowers 562 a b := by
  have hpsi := PsiWalkFive.psi_add_nat a (b - a)
  rw [Nat.add_sub_of_le hab] at hpsi
  have hs : (∑ n ∈ Ioc a b, (ArithmeticFunction.vonMangoldt n : ℝ)) =
      (∑ n ∈ Ioc a b, mang n) + missedPowers 562 a b := by
    unfold mang missedPowers
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro n hn
    rw [clip_apply]
    by_cases hr : Rough 562 n
    · simp [hr]
    · have hnp : ¬ n.Prime := by
        intro hp; apply hr; intro d hd hdvd
        have e := (Nat.prime_dvd_prime_iff_eq hd hp).mp hdvd
        exact e ▸ ha.trans_lt (mem_Ioc.mp hn).1
      by_cases hpp : IsPrimePow n
      · simp [hr, hnp, hpp]
      · simp [hr, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  have hf : (∑ n ∈ Ioc a b, mang n) = (∑ n ∈ Ioc a b, mass n) -
      (∑ n ∈ Ioc a b, (mass * atom) n) + (∑ n ∈ Ioc a b, (mass * atom * atom) n)
        - ∑ n ∈ Ioc a b, (mass * atom * atom * atom) n := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro n hn
    exact Psi14.finite_identity4 (((mem_Ioc.mp hn).2.trans hb).trans_lt (by decide))
  have hl : (∑ n ∈ Ioc a b, mass n) = ∑ n ∈ roughRange 562 a b, Real.log n := by
    unfold roughRange; rw [sum_filter]; apply sum_congr rfl; intro n hn
    have hn1 := (mem_Ioc.mp hn).1
    simp [mass_val, show 1 < n by omega]
  rw [hpsi, hs, hf, hl, ioc_sub _ hab, ioc_sub _ hab, ioc_sub _ hab]
  have pA := pair_prefix (b := pCap5) (n := a) ((hab.trans hb).trans_lt (by decide))
  have pB := pair_prefix (b := pCap5) (n := b) (hb.trans_lt (by decide))
  have tA := triple_prefix (b := tCap5) (n := a) ((hab.trans hb).trans_lt (by decide))
  have tB := triple_prefix (b := tCap5) (n := b) (hb.trans_lt (by decide))
  have qA := Psi14.quad_prefix (b := qCap5) (n := a) ((hab.trans hb).trans_lt (by decide))
  have qB := Psi14.quad_prefix (b := qCap5) (n := b) (hb.trans_lt (by decide))
  linarith only [pA, pB, tA, tB, qA, qB]

theorem corr5_eq_corr4 {n : ℕ} (hn : n ≤ A0) : corr5 n = Psi14.corr4 n := by
  have p1 := pair_prefix (b := Psi14.pCap4) (n := n) (hn.trans_lt (by decide))
  have p2 := pair_prefix (b := pCap5) (n := n) (hn.trans_lt (by decide))
  have t1 := triple_prefix (b := Psi14.tCap4) (n := n) (hn.trans_lt (by decide))
  have t2 := triple_prefix (b := tCap5) (n := n) (hn.trans_lt (by decide))
  have q1 := Psi14.quad_prefix (b := Psi14.qCap4) (n := n) (hn.trans_lt (by decide))
  have q2 := Psi14.quad_prefix (b := qCap5) (n := n) (hn.trans_lt (by decide))
  unfold corr5 Psi14.corr4
  linarith only [p1, p2, t1, t2, q1, q2]

theorem scaled_psi5 {n : ℕ} (lo : A0 ≤ n) (hi : n ≤ B) :
    6 * (S : ℝ) * Chebyshev.psi n = accum n - corr5 n +
      6 * S * (missedPowers 562 A A0 + missedPowers 562 A0 n) := by
  have e4 := Psi14.scaled_psi4 (by decide : A ≤ A0) (by decide : A0 ≤ Psi14.B)
  have e5 := increment5 lo (by decide : 562 ≤ A0) hi
  have hc := corr5_eq_corr4 (le_refl A0)
  have had := W11bAltRoom.accum_diff (by decide : A ≤ A0) lo
  unfold accum at e4 had ⊢
  unfold corr5 at hc ⊢
  norm_num only [S, Nat.cast_ofNat] at e4 e5 hc had ⊢
  linarith only [e4, e5, hc, had]

theorem atoms_mono {b1 b2 : ℕ} (h : b1 ≤ b2) : atoms b1 ⊆ atoms b2 := by
  intro a ha
  obtain ⟨h1, h2, hr⟩ := mem_atoms.mp ha
  exact mem_atoms.mpr ⟨h1, h2.trans h, hr⟩

theorem atoms_tagged5 {tg : ℕ → ℕ} (hT : TagBound5 tg) {b : ℕ} (hb : b ≤ pCap5) :
    Psi14.Tagged4 (atoms b) tg id (1 / 32) 1 := by
  intro a ha
  have ha5 : a ∈ atoms pCap5 := atoms_mono hb ha
  obtain ⟨h1, _, _⟩ := W11bMoment.atoms_bounds ha
  exact ⟨show 0 < a by omega, (hT a ha5).1, (hT a ha5).2.le⟩

set_option maxRecDepth 5000 in
theorem enc_math_lo (tg : ℕ → ℕ) (hT : TagBound5 tg) {n x y : ℕ} (hn : A0 ≤ n) (_hB : n ≤ B)
    (hx : (x : ℝ) ≤ F * (S : ℝ) * Real.log n) (hy : F * (S : ℝ) * Real.log n ≤ y)
    (hxy : y ≤ x + 4194304) :
    ∀ v : ℕ, UpValid5 tg (y >>> 22) v → 8 * corr5 n ≤ (v : ℝ) := by
  have npos : 0 < n := lt_of_lt_of_le (by decide : 0 < A0) hn
  have n2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 2 ≤ A0) hn)
  have p22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have ex : (x >>> 22) * 4194304 ≤ x := by
    rw [Nat.shiftRight_eq_div_pow, ← p22]; exact Nat.div_mul_le_self x (2 ^ 22)
  have ey : y < (y >>> 22 + 1) * 4194304 := by
    rw [Nat.shiftRight_eq_div_pow, ← p22]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 22)).mp (Nat.lt_succ_self _)
  have kxy : y >>> 22 ≤ x >>> 22 + 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, p22]; omega
  generalize x >>> 22 = kx at ex kxy ⊢
  generalize y >>> 22 = ky at ey kxy ⊢
  have lx' : (kx : ℝ) ≤ (Psi14.S' : ℝ) * Real.log n := by
    have h1 : ((kx * 4194304 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast ex
    push_cast at h1
    norm_num only [F, S, Psi14.S', Nat.cast_ofNat] at hx ⊢
    linarith only [h1, hx]
  have ly : (Psi14.S' : ℝ) * Real.log n < (ky : ℝ) + 1 := by
    have h1 : (y : ℝ) < (((ky + 1) * 4194304 : ℕ) : ℝ) := by exact_mod_cast ey
    push_cast at h1
    norm_num only [F, S, Psi14.S', Nat.cast_ofNat] at hy ⊢
    linarith only [h1, hy]
  have s6 : (6 : ℝ) ≤ (Psi14.S' : ℝ) * Real.log n := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) n2
    norm_num only [Psi14.S', Nat.cast_ofNat] at h ⊢
    linarith only [h, Real.log_two_gt_d9]
  have kyx : (ky : ℝ) ≤ (kx : ℝ) + 1 := by exact_mod_cast kxy
  have keyy : ∀ (off : ℕ) (E : ℝ), E + 1 ≤ off → E ≤ 6 →
      ((ky - off : ℕ) : ℝ) + E ≤ (Psi14.S' : ℝ) * Real.log n := by
    intro off E h1 h2
    by_cases c : off ≤ ky
    · rw [Nat.cast_sub c]; linarith only [h1, lx', kyx]
    · rw [Nat.sub_eq_zero_of_le (by omega : ky ≤ off)]
      simp only [Nat.cast_zero, zero_add]; linarith only [h2, s6]
  have upy : ∀ d : ℝ, d ≤ 1 → (Psi14.S' : ℝ) * Real.log n + d < ((ky + 1 : ℕ) : ℝ) + 1 := by
    intro d hd
    have c : ((ky + 1 : ℕ) : ℝ) = (ky : ℝ) + 1 := by norm_cast
    linarith only [ly, hd, c]
  have t2 : Psi14.Tagged4 pairs5 (Psi14.tag2 tg) Psi14.val2 (1 / 16) 2 := by
    have ht := atoms_tagged5 hT (le_refl pCap5)
    convert Psi14.tagged4_mul ht ht using 1 <;> first | rfl | norm_num
  have t3 : Psi14.Tagged4 triples5 (Psi14.tag3 tg) Psi14.val3 (3 / 32) 3 := by
    have ht := atoms_tagged5 hT (by decide : tCap5 ≤ pCap5)
    convert Psi14.tagged4_mul (Psi14.tagged4_mul ht ht) ht using 1 <;> first | rfl | norm_num
  have t4 : Psi14.Tagged4 quads5 (Psi14.tag4 tg) Psi14.val4 (1 / 8) 4 := by
    have ht := atoms_tagged5 hT (by decide : qCap5 ≤ pCap5)
    have z := Psi14.tagged4_mul ht ht
    convert Psi14.tagged4_mul z z using 1 <;>
      first | rfl | (funext p; simp only [Psi14.val4, id]; ring) | norm_num
  have u2 : (Psi14.S' : ℝ) * pairMoment pCap5 n ≤ (W25 tg (ky + 1) : ℝ) + 2 * (N25 tg (ky + 1) : ℝ) := by
    have h := Psi14.mass4_upper t2 (by norm_num) npos (upy (1 / 16) (by norm_num))
    rw [pairs5_real] at h; exact h
  have u4 : (Psi14.S' : ℝ) * Psi14.quadMoment qCap5 n ≤ (W45 tg (ky + 1) : ℝ) + 4 * (N45 tg (ky + 1) : ℝ) := by
    have h := Psi14.mass4_upper t4 (by norm_num) npos (upy (1 / 8) (by norm_num))
    rw [quads5_real] at h; exact h
  have l3 : (W35 tg (ky - 4) : ℝ) ≤ (Psi14.S' : ℝ) * tripleMoment tCap5 n + 3 / 32 * (N35 tg (ky - 4) : ℝ) := by
    have h := Psi14.mass4_lower t3 npos (keyy 4 3 (by norm_num) (by norm_num))
    rw [triples5_real] at h; exact h
  intro v hv
  unfold UpValid5 upPos5 upNeg5 at hv
  have hv' : 6 * (W25 tg (ky + 1) : ℝ) + 3 * (W45 tg (ky + 1) : ℝ) +
      12 * ((N25 tg (ky + 1) : ℝ) + (N45 tg (ky + 1) : ℝ)) + (N35 tg (ky - 4) : ℝ) ≤
      (v : ℝ) + 4 * (W35 tg (ky - 4) : ℝ) := by
    exact_mod_cast hv
  have c3 : (0 : ℝ) ≤ (N35 tg (ky - 4) : ℝ) := Nat.cast_nonneg _
  unfold corr5
  norm_num only [S, Psi14.S', Nat.cast_ofNat] at u2 u4 l3 ⊢
  linarith only [hv', c3, u2, u4, l3]

set_option maxRecDepth 5000 in
open ChebyshevRangeA94d.PsiWalkFive in
theorem tight5 (n : ℕ) (hn : 2049 ≤ n) (hcap : n ≤ B) : tightOK n = true := by
  let b := n.log2 - 5
  let d := 2 ^ b
  let m := n / d
  let t := n % d
  have hcap' : n < 2 ^ 41 := lt_of_le_of_lt hcap (by decide : B < 2 ^ 41)
  have hn0 : n ≠ 0 := by omega
  have helo : 11 ≤ n.log2 := (Nat.le_log2 hn0).mpr (by omega)
  have hehi : n.log2 < 41 := (Nat.log2_lt hn0).mpr hcap'
  have hb6 : 6 ≤ b := by dsimp [b]; omega
  have hb35 : b ≤ 35 := by dsimp [b]; omega
  have he : n.log2 = b + 5 := by dsimp [b]; omega
  have dp : 0 < d := Nat.two_pow_pos _
  have hr := (Nat.log2_eq_iff hn0).mp (rfl : n.log2 = n.log2)
  rw [he, pow_add] at hr
  have hm : 32 ≤ m := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    change 32 * 2 ^ b ≤ n
    simpa only [Nat.reducePow, Nat.mul_comm] using hr.1
  have hm' : m < 64 := by
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    have hu := hr.2
    rw [pow_succ, pow_add] at hu
    change n < 64 * 2 ^ b
    nlinarith only [hu]
  have ht : t < d := Nat.mod_lt _ dp
  have ha : 0 < m * d := Nat.mul_pos (by omega) dp
  have hv := incr_width ha (show 32 * t ≤ m * d from Nat.mul_le_mul hm ht.le)
  obtain ⟨hbase, hwidth⟩ := table_width_checked (m - 32) (by omega)
  have hlow : 7 * D ≤ (rawBounds n).1 := by
    change 7 * D ≤ b * loTwo + tableEntry logLowTable (m - 32) + logIncLo (m * d) t
    norm_num [loTwo, D]
    omega
  have hwide : (rawBounds n).2 ≤ (rawBounds n).1 + 22500000000000000000000 := by
    change b * hiTwo + tableEntry logHighTable (m - 32) + logIncHi (m * d) t ≤
      b * loTwo + tableEntry logLowTable (m - 32) + logIncLo (m * d) t + _
    unfold hiTwo loTwo
    omega
  have denom : 0 < D := by decide
  have htag : 7 * gridScale ≤ absoluteTag n := by
    apply (Nat.le_div_iff_mul_le denom).mpr
    have hmL := Nat.mul_le_mul_left gridScale hlow
    simpa only [mul_left_comm, mul_assoc] using hmL
  have hdiv := Nat.mod_lt (gridScale * (rawBounds n).1) denom
  have heq := Nat.div_add_mod' (gridScale * (rawBounds n).1) D
  change absoluteTag n * D + gridScale * (rawBounds n).1 % D = gridScale * (rawBounds n).1 at heq
  have hsharp : 40 * gridScale * (rawBounds n).2 ≤ D * (40 * absoluteTag n + 41) := by
    norm_num [D, gridScale] at hdiv heq ⊢
    omega
  have hnormal : gridScale * (rawBounds n).2 ≤ D * (absoluteTag n + 2) := by
    norm_num [D, gridScale] at hsharp ⊢
    omega
  simp only [tightOK, tagOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hm, hm'⟩, htag⟩, hnormal⟩, hsharp⟩

def roomCheckLo (a b val : ℕ) : Bool :=
  Nat.ble (Nat.mul 2097152 (Nat.sub b (roomConst a))) val

theorem cell5Lo {a b l cu : ℕ} (ha : A0 ≤ a) (hab : a ≤ b) (ht : b ≤ B)
    (sl : (l : ℝ) ≤ accum a) (highCorr : 8 * corr5 a ≤ (cu : ℝ))
    (validLo : roomCheckLo a b ((8 * l - cu) / 96) = true) : RangeLo a b := by
  have eqA := scaled_psi5 ha (hab.trans ht)
  have miss : 0 ≤ missedPowers 562 A A0 + missedPowers 562 A0 a := by
    apply add_nonneg <;> unfold missedPowers <;> apply sum_nonneg <;> intro i _ <;>
      split_ifs <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl
  have cS : (S : ℝ) = 4194304 := by norm_num [S]
  have hdiv : ((8 * l - cu) / 96 : ℕ) * 96 ≤ 8 * l - cu := Nat.div_mul_le_self _ _
  have hr_ok := Nat.le_of_ble_eq_true validLo
  have hstep : 2097152 * (b - roomConst a) ≤ (8 * l - cu) / 96 := hr_ok
  have hlo_psi : ((b : ℝ) - (roomConst a : ℝ)) ≤ Chebyshev.psi (a : ℝ) := by
    have hp_lo : ((((8 * l - cu) / 96 : ℕ) : ℝ)) / 2097152 ≤ Chebyshev.psi (a : ℝ) := by
      by_cases ok : cu ≤ 8 * l
      · have q : ((96 * ((8 * l - cu) / 96) : ℕ) : ℝ) + (cu : ℝ) ≤ ((8 * l : ℕ) : ℝ) := by
          exact_mod_cast (show 96 * ((8 * l - cu) / 96) + cu ≤ 8 * l by omega)
        norm_num only [S, Nat.cast_ofNat, Nat.cast_mul] at eqA q ⊢
        linarith only [eqA, q, sl, highCorr, miss]
      · rw [Nat.sub_eq_zero_of_le (by omega : 8 * l ≤ cu), Nat.zero_div, Nat.cast_zero, zero_div]
        rw [ChebyshevRangeA94d.PsiWalkFive.psi_natCast]
        exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hstep_r : (2097152 : ℝ) * (((b - roomConst a : ℕ) : ℝ)) ≤ ((((8 * l - cu) / 96 : ℕ) : ℝ)) := by
      exact_mod_cast hstep
    have hsub_le : (b : ℝ) - (roomConst a : ℝ) ≤ ((b - roomConst a : ℕ) : ℝ) := by
      by_cases hbr : roomConst a ≤ b
      · rw [Nat.cast_sub hbr]
      · have hz : b - roomConst a = 0 := by omega
        have hb_le : (b : ℝ) ≤ (roomConst a : ℝ) := by exact_mod_cast (by omega : b ≤ roomConst a)
        rw [hz, Nat.cast_zero]; linarith
    linarith only [hp_lo, hstep_r, hsub_le]
  intro n hn1 hn2
  have hrc : roomConst a ≤ roomConst n := roomConst_mono hn1
  have hpsi : Chebyshev.psi (a : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
    Chebyshev.psi_mono (by exact_mod_cast hn1)
  have hn1_r : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2_r : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hn2
  have hrc_r : (roomConst a : ℝ) ≤ (roomConst n : ℝ) := by exact_mod_cast hrc
  linarith only [hlo_psi, hrc_r, hpsi, hn2_r]

theorem bumpsLo {a b l hits low : ℕ} (ha : A ≤ a) (hab : a ≤ b)
    (ql : (low : ℝ) ≤ (S : ℝ) * Real.log a)
    (st : HoldsLo a l) (hc : (roughRange 562 a b).card = hits) :
    HoldsLo b (l + 6 * hits * low) := by
  have pos : 0 < a := (by decide : 0 < A).trans_le ha
  have ps : 0 < (a : ℝ) := by exact_mod_cast pos
  have lower : (∑ _ ∈ roughRange 562 a b, (low : ℝ)) ≤ ∑ j ∈ roughRange 562 a b, (S : ℝ) * Real.log j := by
    apply sum_le_sum; intro j hj
    have ha' := (mem_Ioc.mp (mem_filter.mp hj).1).1.le
    exact ql.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ps (by exact_mod_cast ha')) (Nat.cast_nonneg _))
  rw [← mul_sum, sum_const, nsmul_eq_mul, hc] at lower
  unfold HoldsLo at st ⊢
  rw [W11bAltRoom.accum_diff ha hab]
  push_cast
  norm_num only [S, Nat.cast_ofNat] at lower
  linarith only [lower, st]

def addLo2 (a l : ℕ) (t : ℕ × ℕ) (x : ℕ) : ℕ :=
  Nat.add l (Nat.div (Nat.mul 6 (Nat.add (Nat.mul t.1 x)
    (Nat.mul t.2 (W11bAltLine.slopeL (Nat.add a 3145728) 96)))) F)

theorem roundLo {a b l i : ℕ} (start : HoldsLo a l)
    (left : (i : ℝ) ≤ F * (accum b - accum a)) : HoldsLo b (l + i / F) := by
  have fl : ((i / F : ℕ) : ℝ) ≤ (i : ℝ) / (F : ℝ) := by
    rw [le_div_iff₀ (by norm_num [F])]
    exact_mod_cast Nat.div_mul_le_self i F
  unfold HoldsLo at start ⊢
  rw [Nat.cast_add]
  norm_num only [F, Nat.cast_ofNat] at left fl
  linarith only [left, fl, start]

set_option maxRecDepth 5000 in
theorem update5Lo {a l : ℕ} (ha : A0 ≤ a) (stop : a + 3145728 ≤ B) (md : a % 6 = 0) (start : HoldsLo a l) :
    HoldsLo (a + 3145728) (addLo2 a l (W30Moment.mass (W11bMicro.fastBits a)) (Nat.mul 4 (Psi14.baseL2 a))) := by
  have hA : A ≤ a := (by decide : A ≤ A0).trans ha
  have posA : 0 < a := (by decide : 0 < A).trans_le hA
  have tight := tight5 a ((by decide : 2049 ≤ A0).trans ha) ((Nat.le_add_right _ _).trans stop)
  have p := W11bMicro.weighted (n := 32768) hA
    (fun j hj => W11bAltLine.lineBounds a (a + 3145728) 96 j posA (by omega) tight)
  rw [W11bMicro.naturalLo] at p
  have htot := W11bMicro.totals_eq md
  have hfast : W11bMicro.fastBits a = W11bMicro.bits32 a := W11bMicro.fastBits_eq a
  have hmass : W30Moment.mass (W11bMicro.fastBits a) = tinyMass (W11bMicro.bits32 a) := by
    rw [hfast, W30Moment.mass_ok md]
  rw [hmass]
  have hf1 : (tinyMass (W11bMicro.bits32 a)).1 = ∑ j ∈ range 32768, W11bMicro.bins a j := by
    rw [htot]
  have hf2 : (tinyMass (W11bMicro.bits32 a)).2 = ∑ j ∈ range 32768, j * W11bMicro.bins a j := by
    rw [htot]
  rw [Psi14.baseL2_eq]
  change HoldsLo (a + 3145728) (l + (6 * ((tinyMass (W11bMicro.bits32 a)).1 * (4 * baseL a) +
    (tinyMass (W11bMicro.bits32 a)).2 * W11bAltLine.slopeL (a + 3145728) 96)) / F)
  rw [hf1, hf2]
  rw [show 32768 * 96 = 3145728 by decide] at p
  exact roundLo start p.1

/-! ## 1-lane lower-only page/handle definitions and slot/record walk -/

def pageOutLo (N2 W2 N3 W3 N4 W4 : ℕ) : ℕ :=
  Nat.sub (Psi14.upPosV N2 W2 N3 N4 W4) (Psi14.upNegV W3)

def pageGuardLo (N2 W2 N3 W3 N4 W4 : ℕ) : Bool :=
  Nat.ble (Psi14.laneAt (Psi14.upNegV W3) 8175) (Psi14.laneAt (Psi14.upPosV N2 W2 N3 N4 W4) 0)

noncomputable def pageOfMLo (d2 d3 d4 kf st : ℕ) : ℕ :=
  pageOutLo (Psi14.lanesN (Psi14.spread96M d2) (Psi14.stF st 0))
    (Psi14.lanesWM (Psi14.spread96M d2) (Psi14.stF st 1) kf)
    (Psi14.lanesN (Psi14.spread96M d3) (Psi14.stF st 2))
    (Psi14.lanesWM (Psi14.spread96M d3) (Psi14.stF st 3) kf)
    (Psi14.lanesN (Psi14.spread96M d4) (Psi14.stF st 4))
    (Psi14.lanesWM (Psi14.spread96M d4) (Psi14.stF st 5) kf)

noncomputable def hdPackLo (k1 U : ℕ) : ℕ := Nat.add k1 (Nat.shiftLeft U 32)

noncomputable def hdCLo (pg : ℕ → ℕ) (k1 n o g : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add o n) 8176)
    (hdPackLo k1 (W11bHighBank.quickSlice (pg g) 96 o n))
    (W11bPhase.forceNat (fun g1 =>
      hdPackLo k1
        (Nat.add (W11bHighBank.quickSlice (pg g) 96 o (Nat.sub 8176 o))
          (Nat.shiftLeft (W11bHighBank.quickSlice (pg g1) 96 0 (Nat.sub (Nat.add o n) 8176))
            (Nat.mul 96 (Nat.sub 8176 o)))))
      (Nat.succ g))

noncomputable def prepCLo (pg : ℕ → ℕ) (k1 k2 : ℕ) : ℕ :=
  W11bPhase.forceNat (fun g => W11bPhase.forceNat (fun n =>
    hdCLo pg k1 n (Nat.mod (Nat.sub k1 (Nat.add KS 8)) 8176) g) (Nat.succ (Nat.sub k2 k1)))
    (Nat.div (Nat.sub k1 (Nat.add KS 8)) 8176)

def cUpLo (s : ℕ) : ℕ := Nat.sub (Nat.mul 96 (Nat.land s 4294967295)) 32

def upDLo (s k : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight s (Nat.sub (Nat.mul 96 k) (cUpLo s))) 79228162514264337593543950335

theorem hd_headerLo (U : ℕ) {k1 : ℕ} (hk : k1 < 4294967296) :
    (hdPackLo k1 U &&& 4294967295) = k1 := by
  have e32 : (4294967295 : ℕ) = 2 ^ 32 - 1 := by norm_num
  have p32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have hk' : k1 < 2 ^ 32 := lt_of_lt_of_eq hk p32.symm
  rw [e32, Nat.and_two_pow_sub_one_eq_mod]
  exact (Psi14.p4_split U hk').1

theorem hd_readLo {k1 n U j : ℕ} (hk : k1 < 4294967296) (h1 : 1 ≤ k1) (_hj : j < n) :
    upDLo (hdPackLo k1 U) (k1 + j) = digit U 96 j := by
  have hh := hd_headerLo U hk
  have e96 : (79228162514264337593543950335 : ℕ) = 2 ^ 96 - 1 := by norm_num
  have p32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have hk' : k1 < 2 ^ 32 := lt_of_lt_of_eq hk p32.symm
  have hs : (hdPackLo k1 U) >>> 32 = U := (Psi14.p4_split U hk').2
  have hsh : 96 * (k1 + j) - (96 * (hdPackLo k1 U &&& 4294967295) - 32) = 32 + 96 * j := by
    rw [hh]; omega
  show ((hdPackLo k1 U) >>> (96 * (k1 + j) - (96 * (hdPackLo k1 U &&& 4294967295) - 32))) &&&
      79228162514264337593543950335 = _
  rw [hsh, Nat.shiftRight_add, hs, e96]
  rfl

theorem hdCLo_pack (pg : ℕ → ℕ) (k1 n o g : ℕ) : ∃ U, hdCLo pg k1 n o g = hdPackLo k1 U := by
  unfold hdCLo
  cases Nat.ble (Nat.add o n) 8176
  · rw [Bool.cond_false, W11bPhase.forceNat_eq]; exact ⟨_, rfl⟩
  · rw [Bool.cond_true]; exact ⟨_, rfl⟩

theorem prepCLo_pack (pg : ℕ → ℕ) (k1 k2 : ℕ) : ∃ U, prepCLo pg k1 k2 = hdPackLo k1 U := by
  obtain ⟨U, h⟩ := hdCLo_pack pg k1 (Nat.succ (Nat.sub k2 k1)) (Nat.mod (Nat.sub k1 (Nat.add KS 8)) 8176)
    (Nat.div (Nat.sub k1 (Nat.add KS 8)) 8176)
  refine ⟨U, ?_⟩
  unfold prepCLo
  rw [W11bPhase.forceNat_eq]
  exact (W11bPhase.forceNat_eq _ _).trans h

def EncLo (prep : ℕ → ℕ → ℕ) (up : ℕ → ℕ → ℕ) : Prop :=
  ∀ k1 k2 n x y : ℕ, K0 ≤ k1 → k2 ≤ K1 → k2 ≤ k1 + SPAN → A0 ≤ n → n ≤ B →
    (x : ℝ) ≤ F * (S : ℝ) * Real.log n → F * (S : ℝ) * Real.log n ≤ y → y ≤ x + 4194304 →
    k1 ≤ x >>> 22 → y >>> 22 ≤ k2 →
    8 * corr5 n ≤ (up (prep k1 k2) (y >>> 22) : ℝ)

theorem key_mono_lo {n x y : ℕ} (hx : (x : ℝ) ≤ F * (S : ℝ) * Real.log n)
    (hy : F * (S : ℝ) * Real.log n ≤ y) : x >>> 22 ≤ y >>> 22 := by
  have xy : x ≤ y := by exact_mod_cast hx.trans hy
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right xy

theorem encLo_of_pages (tg : ℕ → ℕ) (hT : TagBound5 tg) (prep : ℕ → ℕ → ℕ) (up : ℕ → ℕ → ℕ)
    (pages : ∀ k1 k2 k : ℕ, K0 ≤ k1 → k2 ≤ K1 → k2 ≤ k1 + SPAN → k1 ≤ k → k ≤ k2 →
      UpValid5 tg k (up (prep k1 k2) k)) :
    EncLo prep up := by
  intro k1 k2 n x y h0 h1 hs hn hB hx hy hxy hk1 hk2
  have kk := key_mono_lo hx hy
  exact enc_math_lo tg hT hn hB hx hy hxy _ (pages k1 k2 _ h0 h1 hs (hk1.trans kk) hk2)

noncomputable def cellsLo (up : ℕ → ℕ → ℕ) (s sp sh mask sl su : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (fun _ _ _ _ l => some l)
    (fun _ next a bits x y l =>
      let b := Nat.add a sp
      let x' := Nat.add x sl
      let y' := Nat.add y su
      let c := Nat.mod (Nat.land bits mask) 4294967295
      let l' := Nat.add l (Nat.mul (Nat.mul 6 c) (Nat.shiftRight x 24))
      W11bWalk.boolGuard
        (Bool.and (Nat.ble y' (Nat.add x' 4194304))
          (roomCheckLo a b (Nat.div (Nat.sub (Nat.mul 8 l) (up s (Nat.shiftRight y 22))) 96)))
        (next b (Nat.shiftRight bits sh) x' y' l'))

noncomputable def cellLo3b (s cu sh : ℕ) (next : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (a bits y l b x' y' l' : ℕ) : Option ℕ :=
  Bool.rec (motive := fun _ => Option ℕ) none
    (Bool.rec (motive := fun _ => Option ℕ) none
      (next b (Nat.shiftRight bits sh) x' y' l')
      (roomCheckLo a b (Nat.div (Nat.sub (Nat.mul 8 l)
        (Nat.land (Nat.shiftRight s (Nat.sub (Nat.mul 96 (Nat.shiftRight y 22)) cu)) 79228162514264337593543950335))
        96)))
    (Nat.ble y' (Nat.add x' 4194304))

noncomputable def cellLo3a (s cu sh : ℕ) (next : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (a bits x y l b x' y' m : ℕ) : Option ℕ :=
  cellLo3b s cu sh next a bits y l b x' y' (Nat.add l (Nat.mul m (Nat.shiftRight x 24)))

noncomputable def cells3Lo (s cu sp sh mask sl su : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (fun _ _ _ _ l => some l)
    (fun _ next a bits x y l =>
      cellLo3a s cu sh next a bits x y l (Nat.add a sp) (Nat.add x sl) (Nat.add y su)
        (Nat.mul 6 (Nat.mod (Nat.land bits mask) 4294967295)))

theorem guard2_eq (A B : Bool) (Z : Option ℕ) :
    Bool.rec (motive := fun _ => Option ℕ) none (Bool.rec (motive := fun _ => Option ℕ) none Z B) A =
      W11bWalk.boolGuard (Bool.and A B) Z := by
  cases A <;> cases B <;> rfl

theorem cells3Lo_eq (s sp sh mask sl su n a bits x y l : ℕ) :
    cells3Lo s (cUpLo s) sp sh mask sl su n a bits x y l = cellsLo upDLo s sp sh mask sl su n a bits x y l := by
  induction n generalizing a bits x y l with
  | zero => rfl
  | succ n ih =>
    change cellLo3b s (cUpLo s) sh (cells3Lo s (cUpLo s) sp sh mask sl su n)
        a bits y l (Nat.add a sp) (Nat.add x sl) (Nat.add y su)
        (Nat.add l (Nat.mul (Nat.mul 6 (Nat.mod (Nat.land bits mask) 4294967295)) (Nat.shiftRight x 24))) = _
    unfold cellLo3b
    rw [guard2_eq]
    show W11bWalk.boolGuard
        (Bool.and (Nat.ble (Nat.add y su) (Nat.add (Nat.add x sl) 4194304))
          (roomCheckLo a (Nat.add a sp) (Nat.div (Nat.sub (Nat.mul 8 l) (upDLo s (Nat.shiftRight y 22))) 96)))
        (cells3Lo s (cUpLo s) sp sh mask sl su n (Nat.add a sp) (Nat.shiftRight bits sh)
          (Nat.add x sl) (Nat.add y su)
          (Nat.add l (Nat.mul (Nat.mul 6 (Nat.mod (Nat.land bits mask) 4294967295)) (Nat.shiftRight x 24)))) = _
    rw [ih]
    rfl

set_option maxRecDepth 10000 in
theorem cellsLo_ok (prep : ℕ → ℕ → ℕ) (up : ℕ → ℕ → ℕ) (enc : EncLo prep up)
    {k1 k2 sp sh mask sl su : ℕ} (hk1 : K0 ≤ k1) (hk2 : k2 ≤ K1) (hs : k2 ≤ k1 + SPAN)
    (n : ℕ) {a bits x y l u : ℕ}
    (dom : ∀ i ≤ n, A0 ≤ a + i * sp ∧ a + i * sp ≤ B ∧
      ((x + i * sl : ℕ) : ℝ) ≤ F * (S : ℝ) * Real.log ((a + i * sp : ℕ) : ℝ) ∧
      F * (S : ℝ) * Real.log ((a + i * sp : ℕ) : ℝ) ≤ ((y + i * su : ℕ) : ℝ))
    (counts : ∀ i < n, Nat.mod (Nat.land (Nat.shiftRight bits (Nat.mul sh i)) mask) 4294967295 =
      (roughRange 562 (a + i * sp) (a + (i + 1) * sp)).card)
    (keyLo : k1 ≤ x >>> 22) (keyHi : (y + n * su) >>> 22 ≤ k2) (gap : y ≤ x + 4194304)
    (ck : cellsLo up (prep k1 k2) sp sh mask sl su n a bits x y l = some u)
    (st : HoldsLo a l) :
    HoldsLo (a + n * sp) u ∧ (0 < n → RangeLo a (a + n * sp)) := by
  have mono : ∀ {p q : ℕ}, p ≤ q → p >>> 22 ≤ q >>> 22 := by
    intro p q hpq
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right hpq
  induction n generalizing a bits x y l with
  | zero =>
    change some l = some u at ck
    obtain rfl := Option.some.inj ck
    refine ⟨?_, fun q => absurd q (Nat.lt_irrefl 0)⟩
    simpa only [zero_mul, Nat.add_zero] using st
  | succ n ih =>
    let b := Nat.add a sp
    let x' := Nat.add x sl
    let y' := Nat.add y su
    let c := Nat.mod (Nat.land bits mask) 4294967295
    let mm := Nat.mul 6 c
    let l' := Nat.add l (Nat.mul mm (Nat.shiftRight x 24))
    change W11bWalk.boolGuard
        (Bool.and (Nat.ble y' (Nat.add x' 4194304))
          (roomCheckLo a b (Nat.div (Nat.sub (Nat.mul 8 l) (up (prep k1 k2) (Nat.shiftRight y 22))) 96)))
        (cellsLo up (prep k1 k2) sp sh mask sl su n b (Nat.shiftRight bits sh) x' y' l') = some u at ck
    obtain ⟨good, rest⟩ := W11bWalk.boolGuard_eq_some ck
    obtain ⟨g1, gL⟩ := Bool.and_eq_true_iff.mp good
    have gap' : y + su ≤ x + sl + 4194304 := Nat.le_of_ble_eq_true g1
    have d0 := dom 0 (Nat.zero_le _)
    have d1 := dom 1 (by omega)
    have a0 : A0 ≤ a := by simpa only [zero_mul, Nat.add_zero] using d0.1
    have aB : a ≤ B := by simpa only [zero_mul, Nat.add_zero] using d0.2.1
    have x0 : (x : ℝ) ≤ F * (S : ℝ) * Real.log ((a : ℕ) : ℝ) := by
      simpa only [zero_mul, Nat.add_zero] using d0.2.2.1
    have y0 : F * (S : ℝ) * Real.log ((a : ℕ) : ℝ) ≤ (y : ℝ) := by
      simpa only [zero_mul, Nat.add_zero] using d0.2.2.2
    have bB : a + sp ≤ B := by simpa only [one_mul] using d1.2.1
    have hc0 : (roughRange 562 a (a + sp)).card = (bits &&& mask) % 4294967295 := by
      have e := counts 0 (by omega)
      change (((bits >>> (sh * 0)) &&& mask) % 4294967295) = (roughRange 562 (a + 0 * sp) (a + (0 + 1) * sp)).card at e
      simpa only [Nat.zero_add, Nat.mul_zero, zero_mul, Nat.add_zero, one_mul, Nat.shiftRight_zero] using e.symm
    have hA : A ≤ a := (by decide : A ≤ A0).trans a0
    have ab : a ≤ a + sp := Nat.le_add_right _ _
    have low := W11bAltLine.logLo_of_scaled x0
    have hv : HoldsLo (a + sp) l' := by
      change HoldsLo (a + sp) (l + 6 * c * (x >>> 24))
      exact bumpsLo hA ab low st hc0
    have ky : y >>> 22 ≤ k2 := (mono (Nat.le_add_right y ((n + 1) * su))).trans keyHi
    have kx' : k1 ≤ (x + sl) >>> 22 := keyLo.trans (mono (Nat.le_add_right x sl))
    have eA := enc k1 k2 a x y hk1 hk2 hs a0 aB x0 y0 gap keyLo ky
    have cellR : RangeLo a (a + sp) := cell5Lo a0 ab bB st eA gL
    have dom' : ∀ i ≤ n, A0 ≤ (a + sp) + i * sp ∧ (a + sp) + i * sp ≤ B ∧
        (((x + sl) + i * sl : ℕ) : ℝ) ≤ F * (S : ℝ) * Real.log (((a + sp) + i * sp : ℕ) : ℝ) ∧
        F * (S : ℝ) * Real.log (((a + sp) + i * sp : ℕ) : ℝ) ≤ (((y + su) + i * su : ℕ) : ℝ) := by
      intro i ii
      have d := dom (i + 1) (by omega)
      have e1 : a + (i + 1) * sp = a + sp + i * sp := by ring
      have e2 : x + (i + 1) * sl = x + sl + i * sl := by ring
      have e3 : y + (i + 1) * su = y + su + i * su := by ring
      rw [e1, e2, e3] at d
      exact d
    have counts' : ∀ i < n, Nat.mod (Nat.land (Nat.shiftRight (Nat.shiftRight bits sh) (Nat.mul sh i)) mask)
        4294967295 = (roughRange 562 ((a + sp) + i * sp) ((a + sp) + (i + 1) * sp)).card := by
      intro i ii
      have e := counts (i + 1) (by omega)
      have s1 : Nat.shiftRight (Nat.shiftRight bits sh) (Nat.mul sh i) = Nat.shiftRight bits (Nat.mul sh (i + 1)) := by
        change (bits >>> sh) >>> (sh * i) = bits >>> (sh * (i + 1))
        rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]
      have e1 : a + (i + 1) * sp = a + sp + i * sp := by ring
      have e2 : a + (i + 1 + 1) * sp = a + sp + (i + 1) * sp := by ring
      rw [s1, ← e1, ← e2]
      exact e
    have keyHi' : ((y + su) + n * su) >>> 22 ≤ k2 := by
      have e : (y + su) + n * su = y + (n + 1) * su := by ring
      rw [e]; exact keyHi
    obtain ⟨hp, rs⟩ := ih dom' counts' kx' keyHi' gap' rest hv
    have e : a + sp + n * sp = a + (n + 1) * sp := by ring
    rw [e] at hp rs
    refine ⟨hp, fun _ => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ez : a + (0 + 1) * sp = a + sp := by ring
      rw [ez]; exact cellR
    · exact cellR.trans (rs hn)

noncomputable def slotEndLo (m : Bool) (a l x : ℕ) (r : ℕ) : ℕ :=
  Bool.rec r (addLo2 a l (W30Moment.mass (W11bMicro.fastBits a)) x) m

noncomputable def slotLo (prep up : ℕ → ℕ → ℕ) (m : Bool) (w a l : ℕ) : Option ℕ :=
  let sh := Nat.shiftLeft 1 w
  let sp := Nat.mul 3 sh
  let n := Nat.shiftRight 1048576 w
  let x := Nat.mul 4 (Psi14.baseL2 a)
  let y := Nat.mul 4 (Psi14.baseU2 a)
  let sl := W11bAltLine.slopeL (Nat.add a 3145728) sp
  let su := Psi14.slopeU2 a sp
  let k1 := Nat.shiftRight x 22
  let k2 := Nat.shiftRight (Nat.add y (Nat.mul n su)) 22
  Option.map (slotEndLo m a l x) (W11bWalk.boolGuard
    (Bool.and (Nat.ble K0 k1) (Bool.and (Nat.ble k2 K1) (Bool.and (Nat.ble k2 (Nat.add k1 SPAN))
      (Nat.ble y (Nat.add x 4194304)))))
    (cellsLo up (prep k1 k2) sp sh (Nat.sub (Nat.shiftLeft 1 sh) 1) sl su n a (W11bMicro.fastBits a) x y l))

noncomputable def slot3Lo (prep : ℕ → ℕ → ℕ) (m : Bool) (w a l : ℕ) : Option ℕ :=
  let sh := Nat.shiftLeft 1 w
  let sp := Nat.mul 3 sh
  let n := Nat.shiftRight 1048576 w
  let x := Nat.mul 4 (Psi14.baseL2 a)
  let y := Nat.mul 4 (Psi14.baseU2 a)
  let sl := W11bAltLine.slopeL (Nat.add a 3145728) sp
  let su := Psi14.slopeU2 a sp
  let k1 := Nat.shiftRight x 22
  let k2 := Nat.shiftRight (Nat.add y (Nat.mul n su)) 22
  Option.map (slotEndLo m a l x) (W11bWalk.boolGuard
    (Bool.and (Nat.ble K0 k1) (Bool.and (Nat.ble k2 K1) (Bool.and (Nat.ble k2 (Nat.add k1 SPAN))
      (Nat.ble y (Nat.add x 4194304)))))
    (cells3Lo (prep k1 k2) (cUpLo (prep k1 k2)) sp sh (Nat.sub (Nat.shiftLeft 1 sh) 1) sl su n a
      (W11bMicro.fastBits a) x y l))

theorem slot3Lo_eq (prep : ℕ → ℕ → ℕ) (m : Bool) (w a l : ℕ) :
    slot3Lo prep m w a l = slotLo prep upDLo m w a l := by
  unfold slot3Lo slotLo
  dsimp only []
  rw [cells3Lo_eq]

theorem stride5 {w : ℕ} (lo5 : 5 ≤ w) (hi : w ≤ 20) :
    0 < Nat.shiftRight 1048576 w ∧ Nat.shiftRight 1048576 w * Nat.mul 3 (Nat.shiftLeft 1 w) = 3145728 := by
  interval_cases w <;> decide

theorem cellCount5_ok {w a : ℕ} (lo5 : 5 ≤ w) (hi : w ≤ 20) (ha : a % 6 = 0) (i : ℕ)
    (ix : i < Nat.shiftRight 1048576 w) :
    Nat.mod (Nat.land (Nat.shiftRight (W11bMicro.fastBits a) (Nat.mul (Nat.shiftLeft 1 w) i))
      (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 w)) 1)) 4294967295 =
    (roughRange 562 (a + i * Nat.mul 3 (Nat.shiftLeft 1 w)) (a + (i + 1) * Nat.mul 3 (Nat.shiftLeft 1 w))).card := by
  have e1 : Nat.shiftLeft 1 w = 32 * 2 ^ (w - 5) := by interval_cases w <;> decide
  have e2 : Nat.mul 3 (Nat.shiftLeft 1 w) = 96 * 2 ^ (w - 5) := by
    rw [e1]; change 3 * (32 * 2 ^ (w - 5)) = 96 * 2 ^ (w - 5); omega
  have h2 : Nat.shiftRight 1048576 w * 2 ^ (w - 5) = 32768 := by interval_cases w <;> decide
  have hfit : (i + 1) * 2 ^ (w - 5) ≤ 32768 := (Nat.mul_le_mul_right _ ix).trans_eq h2
  rw [e2, e1]
  exact Psi14.cellCount_gen ha (2 ^ (w - 5)) i hfit

set_option maxRecDepth 10000 in
theorem slotLo_ok (prep up : ℕ → ℕ → ℕ) (enc : EncLo prep up) (m : Bool)
    {w a l u : ℕ} (lo5 : 5 ≤ w) (hi : w ≤ 20) (ha : A0 ≤ a) (endp : a + 3145728 ≤ B)
    (mod6 : a % 6 = 0) (ck : slotLo prep up m w a l = some u) :
    StepLo a l (a + 3145728) u := by
  let sh := Nat.shiftLeft 1 w
  let sp := Nat.mul 3 sh
  let n := Nat.shiftRight 1048576 w
  let x := Nat.mul 4 (Psi14.baseL2 a)
  let y := Nat.mul 4 (Psi14.baseU2 a)
  let sl := W11bAltLine.slopeL (Nat.add a 3145728) sp
  let su := Psi14.slopeU2 a sp
  let k1 := Nat.shiftRight x 22
  let k2 := Nat.shiftRight (Nat.add y (Nat.mul n su)) 22
  change Option.map (slotEndLo m a l x) (W11bWalk.boolGuard
    (Bool.and (Nat.ble K0 k1) (Bool.and (Nat.ble k2 K1) (Bool.and (Nat.ble k2 (Nat.add k1 SPAN))
      (Nat.ble y (Nat.add x 4194304)))))
    (cellsLo up (prep k1 k2) sp sh (Nat.sub (Nat.shiftLeft 1 sh) 1) sl su n a (W11bMicro.fastBits a) x y l))
    = some u at ck
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp ck
  obtain ⟨g, run⟩ := W11bWalk.boolGuard_eq_some hr
  obtain ⟨g1, g⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨g2, g⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨g3, g4⟩ := Bool.and_eq_true_iff.mp g
  have hk1 : K0 ≤ k1 := Nat.le_of_ble_eq_true g1
  have hk2 : k2 ≤ K1 := Nat.le_of_ble_eq_true g2
  have hs : k2 ≤ k1 + SPAN := Nat.le_of_ble_eq_true g3
  have gap : y ≤ x + 4194304 := Nat.le_of_ble_eq_true g4
  have sz : 0 < n ∧ n * sp = 3145728 := stride5 lo5 hi
  have aA : A ≤ a := (by decide : A ≤ A0).trans ha
  have a1 : 0 < a := (by decide : 0 < A).trans_le aA
  have tight := tight5 a ((by decide : 2049 ≤ A0).trans ha) ((Nat.le_add_right _ _).trans endp)
  have dom : ∀ i ≤ n, A0 ≤ a + i * sp ∧ a + i * sp ≤ B ∧
      ((x + i * sl : ℕ) : ℝ) ≤ F * (S : ℝ) * Real.log ((a + i * sp : ℕ) : ℝ) ∧
      F * (S : ℝ) * Real.log ((a + i * sp : ℕ) : ℝ) ≤ ((y + i * su : ℕ) : ℝ) := by
    intro i ii
    have endi : a + i * sp ≤ a + 3145728 := by
      have q := Nat.mul_le_mul_right sp ii
      have z := sz.2
      omega
    have d := W11bAltLine.lineBounds a (a + 3145728) sp i a1 endi tight
    dsimp only [x, y, sl, su]
    change A0 ≤ a + i * sp ∧ a + i * sp ≤ B ∧
      ((4 * Psi14.baseL2 a + i * W11bAltLine.slopeL (a + 3145728) sp : ℕ) : ℝ) ≤ F * (S : ℝ) * Real.log ((a + i * sp : ℕ) : ℝ) ∧
      F * (S : ℝ) * Real.log ((a + i * sp : ℕ) : ℝ) ≤ ((4 * Psi14.baseU2 a + i * Psi14.slopeU2 a sp : ℕ) : ℝ)
    rw [Psi14.baseL2_eq, Psi14.baseU2_eq, Psi14.slopeU2_eq]
    exact ⟨ha.trans (Nat.le_add_right _ _), endi.trans endp, d.1, d.2⟩
  have counts : ∀ i < n, Nat.mod (Nat.land (Nat.shiftRight (W11bMicro.fastBits a) (Nat.mul sh i))
      (Nat.sub (Nat.shiftLeft 1 sh) 1)) 4294967295 = (roughRange 562 (a + i * sp) (a + (i + 1) * sp)).card :=
    fun i ii => cellCount5_ok lo5 hi mod6 i ii
  intro st
  obtain ⟨hv, rr⟩ := cellsLo_ok prep up enc hk1 hk2 hs n dom counts (le_refl k1) (le_refl k2) gap run st
  rw [sz.2] at hv rr
  refine ⟨?_, rr sz.1⟩
  cases m with
  | false =>
    have e' : r = u := e
    rw [← e']; exact hv
  | true =>
    have e' : addLo2 a l (W30Moment.mass (W11bMicro.fastBits a)) x = u := e
    have q := update5Lo ha endp mod6 st
    rw [← e']; exact q

def slotsLo (prep up : ℕ → ℕ → ℕ) (m : Bool) (code : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Option ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Option ℕ)
    (fun _ _ l => some l)
    (fun _ next i a l =>
      (slotLo prep up m (Psi14.pickW code i) a l).bind
        (fun r => next (Nat.add i 1) (Nat.add a 3145728) r))

noncomputable def slots3Lo (prep : ℕ → ℕ → ℕ) (m : Bool) (code : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Option ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Option ℕ)
    (fun _ _ l => some l)
    (fun _ next i a l =>
      (slot3Lo prep m (Psi14.pickW code i) a l).bind
        (fun r => next (Nat.add i 1) (Nat.add a 3145728) r))

theorem slots3Lo_eq (prep : ℕ → ℕ → ℕ) (m : Bool) (code n i a l : ℕ) :
    slots3Lo prep m code n i a l = slotsLo prep upDLo m code n i a l := by
  induction n generalizing i a l with
  | zero => rfl
  | succ n ih =>
    change (slot3Lo prep m (Psi14.pickW code i) a l).bind
        (fun r => slots3Lo prep m code n (Nat.add i 1) (Nat.add a 3145728) r) =
      (slotLo prep upDLo m (Psi14.pickW code i) a l).bind
        (fun r => slotsLo prep upDLo m code n (Nat.add i 1) (Nat.add a 3145728) r)
    rw [slot3Lo_eq]
    exact congrArg (Option.bind _) (funext fun r => ih _ _ _)

def agreesLo : Option ℕ → ℕ → Bool
  | none, _ => false
  | some x, u => Nat.beq x u

theorem agreesLo_ok {o : Option ℕ} {u : ℕ} (h : agreesLo o u = true) : o = some u := by
  cases o with
  | none => cases h
  | some x => simp [agreesLo, Nat.beq_eq] at h; rw [h]

def recordCheckLo (prep up : ℕ → ℕ → ℕ) (m : Bool) (code n a l u : ℕ) : Bool :=
  agreesLo (slotsLo prep up m code n 0 a l) u

noncomputable def recordCheck3Lo (prep : ℕ → ℕ → ℕ) (m : Bool) (code n a l u : ℕ) : Bool :=
  agreesLo (slots3Lo prep m code n 0 a l) u

theorem recordCheck3Lo_eq (prep : ℕ → ℕ → ℕ) (m : Bool) (code n a l u : ℕ) :
    recordCheck3Lo prep m code n a l u = recordCheckLo prep upDLo m code n a l u :=
  congrArg (fun s => agreesLo s u) (slots3Lo_eq prep m code n 0 a l)

theorem slotsLo_ok (prep up : ℕ → ℕ → ℕ) (enc : EncLo prep up) (m : Bool) (code : ℕ)
    (n : ℕ) {i a l u : ℕ} (n0 : 0 < n) (ha : A0 ≤ a) (endp : a + 3145728 * n ≤ B) (mod6 : a % 6 = 0)
    (ck : slotsLo prep up m code n i a l = some u) : StepLo a l (a + 3145728 * n) u := by
  induction n generalizing i a l with
  | zero => omega
  | succ n ih =>
    change (slotLo prep up m (Psi14.pickW code i) a l).bind
      (fun r => slotsLo prep up m code n (Nat.add i 1) (Nat.add a 3145728) r) = some u at ck
    obtain ⟨l', first, rest⟩ := Option.bind_eq_some_iff.mp ck
    have ed := W11bSafe.cutSpan (n := n) ha endp mod6
    have pw := Psi14.pickW_range code i
    have left := slotLo_ok prep up enc m pw.1 pw.2 ha ed.1 mod6 first
    rcases Nat.eq_zero_or_pos n with rfl | nz
    · change some l' = some u at rest
      cases Option.some.inj rest
      simpa using left
    · have right := ih nz (i := i + 1) (a := a + 3145728) (l := l') ed.2.1 ed.2.2.1 ed.2.2.2 rest
      have c := left.comp right
      rwa [show a + 3145728 + 3145728 * n = a + 3145728 * (n + 1) by omega] at c

noncomputable def makeLo3 (prep : ℕ → ℕ → ℕ) (enc : EncLo prep upDLo) (m : Bool)
    (code n a l u : ℕ) (hb : 0 < n ∧ A0 ≤ a ∧ a + 3145728 * n ≤ B ∧ a % 6 = 0)
    (ck : recordCheck3Lo prep m code n a l u = true := by decide +kernel) :
    PLift (StepLo a l (a + 3145728 * n) u) :=
  ⟨slotsLo_ok prep upDLo enc m code n hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    (agreesLo_ok ((recordCheck3Lo_eq prep m code n a l u).symm.trans ck))⟩

/-! ## 1-slot backstep [10^12, A0] using Psi14.endState4, Psi14.encD, and Psi14.cellCount_gen -/

theorem cellBackLo {a b l cu : ℕ} (ha : A ≤ a) (hab : a ≤ b) (ht : b ≤ A0)
    (sl : (l : ℝ) ≤ accum a) (highCorr : 8 * Psi14.corr4 a ≤ (cu : ℝ))
    (validLo : roomCheckLo a b ((8 * l - cu) / 96) = true) : RangeLo a b := by
  have hA0_B : A0 ≤ Psi14.B := by decide
  have eqA := Psi14.scaled_psi4 ha (hab.trans (ht.trans hA0_B))
  have miss : 0 ≤ missedPowers 562 A a := by
    unfold missedPowers; apply sum_nonneg; intro i _
    split_ifs <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl
  have cS : (S : ℝ) = 4194304 := by norm_num [S]
  have hdiv : ((8 * l - cu) / 96 : ℕ) * 96 ≤ 8 * l - cu := Nat.div_mul_le_self _ _
  have hr_ok := Nat.le_of_ble_eq_true validLo
  have hstep : 2097152 * (b - roomConst a) ≤ (8 * l - cu) / 96 := hr_ok
  have hlo_psi : ((b : ℝ) - (roomConst a : ℝ)) ≤ Chebyshev.psi (a : ℝ) := by
    have hp_lo : ((((8 * l - cu) / 96 : ℕ) : ℝ)) / 2097152 ≤ Chebyshev.psi (a : ℝ) := by
      by_cases ok : cu ≤ 8 * l
      · have q : ((96 * ((8 * l - cu) / 96) : ℕ) : ℝ) + (cu : ℝ) ≤ ((8 * l : ℕ) : ℝ) := by
          exact_mod_cast (show 96 * ((8 * l - cu) / 96) + cu ≤ 8 * l by omega)
        norm_num only [S, Nat.cast_ofNat, Nat.cast_mul] at eqA q ⊢
        linarith only [eqA, q, sl, highCorr, miss]
      · rw [Nat.sub_eq_zero_of_le (by omega : 8 * l ≤ cu), Nat.zero_div, Nat.cast_zero, zero_div]
        rw [ChebyshevRangeA94d.PsiWalkFive.psi_natCast]
        exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hstep_r : (2097152 : ℝ) * (((b - roomConst a : ℕ) : ℝ)) ≤ ((((8 * l - cu) / 96 : ℕ) : ℝ)) := by
      exact_mod_cast hstep
    have hsub_le : (b : ℝ) - (roomConst a : ℝ) ≤ ((b - roomConst a : ℕ) : ℝ) := by
      by_cases hbr : roomConst a ≤ b
      · rw [Nat.cast_sub hbr]
      · have hz : b - roomConst a = 0 := by omega
        have hb_le : (b : ℝ) ≤ (roomConst a : ℝ) := by exact_mod_cast (by omega : b ≤ roomConst a)
        rw [hz, Nat.cast_zero]; linarith
    linarith only [hp_lo, hstep_r, hsub_le]
  intro n hn1 hn2
  have hrc : roomConst a ≤ roomConst n := roomConst_mono hn1
  have hpsi : Chebyshev.psi (a : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
    Chebyshev.psi_mono (by exact_mod_cast hn1)
  have hn2_r : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hn2
  have hrc_r : (roomConst a : ℝ) ≤ (roomConst n : ℝ) := by exact_mod_cast hrc
  linarith only [hlo_psi, hrc_r, hpsi, hn2_r]

abbrev backBase : ℕ := 999999684624
abbrev backChunk : ℕ := 196608

noncomputable def backCountAt (bits i : ℕ) : ℕ :=
  Nat.mod (Nat.land (Nat.shiftRight bits (Nat.mul 65536 i)) (Nat.sub (Nat.shiftLeft 1 65536) 1)) 4294967295

noncomputable def backTailSum (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      let idx := Nat.sub 15 j
      Nat.add (backCountAt bits idx) (backTailSum bits j)

noncomputable def backstepChunkOK (bits sh yHi a c_i : ℕ) : Bool :=
  let tail := backTailSum bits (Nat.sub 16 c_i)
  let dl := Nat.mul (Nat.mul 6 tail) yHi
  let l_c := Nat.sub startLo dl
  let x := Nat.mul 4 (Psi14.baseL2 a)
  let y := Nat.mul 4 (Psi14.baseU2 a)
  let k_x := Nat.shiftRight x 22
  let k_a := Nat.shiftRight y 22
  let cu := Psi14.upD sh k_a
  Bool.and (Nat.ble dl startLo)
    (Bool.and (Nat.ble y (Nat.add x 4194304))
      (Bool.and (Nat.ble 463571600 k_x)
        (Bool.and (Nat.ble k_a 463571659)
          (roomCheckLo a (Nat.add a backChunk) (Nat.div (Nat.sub (Nat.mul 8 l_c) cu) 96)))))

noncomputable def backstepAllOK : Bool :=
  let bits := W11bMicro.fastBits backBase
  let sh := Psi14.prepC Psi14.pageLitL 463571600 463571659
  let yA0 := Nat.mul 4 (Psi14.baseU2 A0)
  let yHi := Nat.div (Nat.add yA0 (Nat.sub F 1)) F
  Nat.rec (motive := fun _ => Bool) true
    (fun i acc => Bool.and acc (backstepChunkOK bits sh yHi (Nat.add backBase (Nat.mul (Nat.add i 1) backChunk)) (Nat.add i 1)))
    15

theorem backstep_chunks_checked : backstepAllOK = true := by
  decide +kernel

theorem backCountAt_eq (i : ℕ) (hi : i < 16) :
    backCountAt (W11bMicro.fastBits backBase) i =
      (roughRange 562 (backBase + i * backChunk) (backBase + (i + 1) * backChunk)).card := by
  have hmod6 : backBase % 6 = 0 := by decide
  have hfit : (i + 1) * 2048 ≤ 32768 := by omega
  have hg := Psi14.cellCount_gen hmod6 2048 i hfit
  have e1 : 32 * 2048 = 65536 := rfl
  have e2 : 96 * 2048 = backChunk := by decide
  rw [e1, e2] at hg
  exact hg

theorem backTailSum_eq (k : ℕ) (hk : k ≤ 15) :
    backTailSum (W11bMicro.fastBits backBase) k =
      (roughRange 562 (backBase + (16 - k) * backChunk) A0).card := by
  induction k with
  | zero =>
    have eA : backBase + (16 - 0) * backChunk = A0 := by decide
    simp only [backTailSum, eA]
    simp [roughRange, Finset.Ioc_eq_empty_of_le le_rfl]
  | succ k ih =>
    have ih' := ih (by omega)
    have hidx : 15 - k < 16 := by omega
    have hc := backCountAt_eq (15 - k) hidx
    have e1 : backBase + (16 - (k + 1)) * backChunk ≤ backBase + (16 - k) * backChunk := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have e2 : backBase + (16 - k) * backChunk ≤ A0 := by
      have hA : backBase + 16 * backChunk = A0 := by decide
      rw [← hA]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have hadd := Psi14.rough_card_add _ _ _ e1 e2
    have hEq1 : 15 - k = 16 - (k + 1) := by omega
    have hEq2 : 15 - k + 1 = 16 - k := by omega
    rw [hEq2] at hc
    rw [hEq1] at hc
    unfold backTailSum
    dsimp only
    change backCountAt (W11bMicro.fastBits backBase) (15 - k) + backTailSum (W11bMicro.fastBits backBase) k = _
    rw [hEq1, ih', hc]
    exact hadd

theorem backstep_chunk_range {c_i : ℕ} (hc1 : 1 ≤ c_i) (hc2 : c_i ≤ 15) :
    RangeLo (backBase + c_i * backChunk) (backBase + (c_i + 1) * backChunk) := by
  let bits := W11bMicro.fastBits backBase
  let sh := Psi14.prepC Psi14.pageLitL 463571600 463571659
  let yA0 := Nat.mul 4 (Psi14.baseU2 A0)
  let yHi := Nat.div (Nat.add yA0 (Nat.sub F 1)) F
  let a := backBase + c_i * backChunk
  have all_ok := backstep_chunks_checked
  have hchk : backstepChunkOK bits sh yHi a c_i = true := by
    have hrec : ∀ n, Nat.rec (motive := fun _ => Bool) true
        (fun i acc => Bool.and acc (backstepChunkOK bits sh yHi (Nat.add backBase (Nat.mul (Nat.add i 1) backChunk)) (Nat.add i 1))) n = true →
        ∀ i < n, backstepChunkOK bits sh yHi (Nat.add backBase (Nat.mul (Nat.add i 1) backChunk)) (Nat.add i 1) = true := by
      intro n hn
      induction n with
      | zero => intro i hi; omega
      | succ n ih =>
        intro i hi
        have hn' : (Nat.rec (motive := fun _ => Bool) true _ n &&
            backstepChunkOK bits sh yHi (backBase + (n + 1) * backChunk) (n + 1)) = true := hn
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn'
        by_cases he : i = n
        · subst he; exact h2
        · exact ih h1 i (by omega)
    have h_i := hrec 15 all_ok (c_i - 1) (by omega)
    have hc_eq : Nat.add (c_i - 1) 1 = c_i := by change (c_i - 1) + 1 = c_i; omega
    rw [hc_eq] at h_i
    exact h_i
  unfold backstepChunkOK at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨hdl, hgap, hk1, hk2, hroom⟩ := hchk
  have hst : Holds A0 startLo startHi := Psi14.endState4
  have haA : A ≤ a := (by decide : A ≤ backBase).trans (Nat.le_add_right _ _)
  have hbA0 : a + backChunk ≤ A0 := by
    have hA : backBase + 16 * backChunk = A0 := by decide
    have hle : (c_i + 1) * backChunk ≤ 16 * backChunk := Nat.mul_le_mul_right _ (by omega)
    dsimp [a]
    linarith only [hA, hle]
  have haA0 : a ≤ A0 := le_trans (Nat.le_add_right _ _) hbA0
  have ha_a0 : Psi14.A0 ≤ a := (by decide : Psi14.A0 ≤ backBase).trans (Nat.le_add_right _ _)
  have ha2049 : 2049 ≤ a := (by decide : 2049 ≤ backBase).trans (Nat.le_add_right _ _)
  have haB : a ≤ Psi14.B := haA0.trans (by decide : A0 ≤ Psi14.B)
  have hyA0 : F * (S : ℝ) * Real.log (A0 : ℝ) ≤ (yA0 : ℝ) := by
    have ht := Psi14.tight4 A0 (by decide) (by decide)
    have hA0pos : 0 < A0 := by decide
    have hlb := (W11bAltLine.lineBounds A0 A0 0 0 hA0pos le_rfl ht).2
    simpa [Psi14.baseU2_eq, yA0] using hlb
  have hyHi : (S : ℝ) * Real.log (A0 : ℝ) ≤ (yHi : ℝ) := by
    have hq : (yA0 : ℝ) ≤ (yHi : ℝ) * (F : ℝ) := by
      have hF : 0 < F := by decide
      have hle : yA0 ≤ yHi * F := by
        have hd := Nat.div_add_mod (yA0 + (F - 1)) F
        have hm := Nat.mod_lt (yA0 + (F - 1)) hF
        change F * yHi + (yA0 + (F - 1)) % F = yA0 + (F - 1) at hd
        have hm' : (yA0 + (F - 1)) % F ≤ F - 1 := Nat.le_pred_of_lt hm
        rw [Nat.mul_comm] at hd
        omega
      exact_mod_cast hle
    norm_num only [F, S, Nat.cast_ofNat] at hyA0 hq ⊢
    nlinarith only [hyA0, hq]
  have htail : backTailSum bits (16 - c_i) = (roughRange 562 a A0).card := by
    have ht := backTailSum_eq (16 - c_i) (by omega)
    have e16 : 16 - (16 - c_i) = c_i := by omega
    rwa [e16] at ht
  have hsl : ((startLo - 6 * backTailSum bits (16 - c_i) * yHi : ℕ) : ℝ) ≤ accum a := by
    have hdiff := W11bAltRoom.accum_diff haA haA0
    have hsum : ∑ j ∈ roughRange 562 a A0, (S : ℝ) * Real.log j ≤
        ∑ _ ∈ roughRange 562 a A0, (yHi : ℝ) := by
      apply sum_le_sum; intro j hj
      obtain ⟨hjlo, hjhi⟩ := mem_Ioc.mp (mem_filter.mp hj).1
      have ha_pos : 0 < a := lt_of_lt_of_le (by decide : 0 < A) haA
      have pj : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (ha_pos.trans hjlo)
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log pj (by exact_mod_cast hjhi))
        (Nat.cast_nonneg _)).trans hyHi
    rw [sum_const, nsmul_eq_mul, ← mul_sum, ← htail] at hsum
    have ha_le : (startLo : ℝ) ≤ accum A0 := hst.1
    have hdl' : 6 * backTailSum bits (16 - c_i) * yHi ≤ startLo := hdl
    rw [Nat.cast_sub hdl']
    push_cast
    rw [mul_assoc (6 : ℝ)]
    norm_num only [S, A0, startLo, Nat.cast_ofNat] at hsum hdiff ha_le ⊢
    linarith only [hdiff, hsum, ha_le]
  have hx0 : ((4 * Psi14.baseL2 a : ℕ) : ℝ) ≤ F * (S : ℝ) * Real.log (a : ℝ) := by
    have ht := Psi14.tight4 a ha2049 haB
    have hlb := (W11bAltLine.lineBounds a a 0 0 (lt_of_lt_of_le (by decide : 0 < A) haA) le_rfl ht).1
    simpa [Psi14.baseL2_eq] using hlb
  have hy0 : F * (S : ℝ) * Real.log (a : ℝ) ≤ ((4 * Psi14.baseU2 a : ℕ) : ℝ) := by
    have ht := Psi14.tight4 a ha2049 haB
    have hlb := (W11bAltLine.lineBounds a a 0 0 (lt_of_lt_of_le (by decide : 0 < A) haA) le_rfl ht).2
    simpa [Psi14.baseU2_eq] using hlb
  have henc := Psi14.encD 463571600 463571659 a (4 * Psi14.baseL2 a) (4 * Psi14.baseU2 a)
    (by decide) (by decide) (by decide) ha_a0 haB hx0 hy0 hgap hk1 hk2
  have hsub : a + backChunk = backBase + (c_i + 1) * backChunk := by
    dsimp [a]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  rw [← hsub]
  exact cellBackLo haA (Nat.le_add_right _ _) hbA0 hsl henc.2 hroom

theorem backstep_tail (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 15) :
    RangeLo (backBase + k * backChunk) A0 := by
  generalize hrem : 15 - k = r at *
  induction r generalizing k with
  | zero =>
    have hk15 : k = 15 := by omega
    subst hk15
    have heq : backBase + (15 + 1) * backChunk = A0 := by decide
    simpa only [heq] using backstep_chunk_range (c_i := 15) (by omega) (by omega)
  | succ r ih =>
    have h1 := backstep_chunk_range (c_i := k) hk1 hk2
    have h2 := ih (k + 1) (by omega) (by omega) (by omega)
    exact h1.trans h2

theorem backstep_rangeLo : RangeLo 1000000000000 A0 := by
  have h1 := backstep_tail 1 (by omega) (by omega)
  have hle : backBase + 1 * backChunk ≤ 1000000000000 := by decide
  intro n hn1 hn2
  exact h1 n (hle.trans hn1) hn2

end M69c.Psi15
