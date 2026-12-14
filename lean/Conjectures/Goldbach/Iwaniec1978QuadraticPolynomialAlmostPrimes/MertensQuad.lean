import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadArith

/-!
# Quadratic Polynomial Chebyshev and Mertens Estimates

Using GRH in arithmetic progressions (`Conjectures.Goldbach.GrhProgressionError` instantiated
with `LFunction_eq_zero_re`) and quadratic reciprocity for the Jacobi symbol, we prove for every
admissible irreducible quadratic `g` with `Even g.b`:
1. `∑_{p ≤ X, p ∤ g.badMod} g.rho p * log p = X + O_g(√X (log X)^2)`,
2. The linear-sieve Mertens condition `Ω₂(1, L_g)` and `V_g(z) ≍ 1 / log z`,
3. Prime-sum-to-integral comparison for Richert weights.
-/

noncomputable section

open Finset Real ArithmeticFunction
open scoped BigOperators Classical

namespace Iwaniec1978

/-- Every positive natural number factors as `s^2 * r` with `r` squarefree. -/
lemma nat_exists_sq_mul_squarefree : ∀ n : ℕ, 0 < n →
    ∃ s r : ℕ, 0 < s ∧ Squarefree r ∧ n = s ^ 2 * r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsq : Squarefree n
    · exact ⟨1, n, zero_lt_one, hsq, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      rcases hsq with ⟨p, hp, hpp⟩
      rcases hpp with ⟨m, rfl⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hn.ne' (by rw [h0, mul_zero]))
      have hp4 : 4 ≤ p * p := by nlinarith [hp.two_le]
      have hm_lt : m < p * p * m := by nlinarith
      obtain ⟨s, r, hs, hr, hm_eq⟩ := ih m hm_lt hm_pos
      refine ⟨p * s, r, Nat.mul_pos hp.pos hs, hr, ?_⟩
      rw [hm_eq]; ring

/-- Every odd prime `p` has a quadratic non-residue `u` with `jacobiSym u p = -1`. -/
lemma exists_nonresidue_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ u : ℕ, Nat.Coprime u p ∧ jacobiSym (u : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)ˣ → (ZMod p)ˣ := fun x => x ^ 2
  have hneg_ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have hZ : (-1 : ZMod p) = 1 := congrArg Units.val h
    have h2 : (2 : ZMod p) = 0 := by linear_combination -hZ
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
  have hnot_inj : ¬Function.Injective f := by
    intro hinj
    exact hneg_ne (hinj (by dsimp [f]; simp))
  have hnot_surj : ¬Function.Surjective f := fun hsurj =>
    hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  rcases hnot_surj with ⟨y, hy⟩
  let u : ℕ := (y : ZMod p).val
  have hcop : Nat.Coprime u p := (ZMod.isUnit_iff_coprime u p).mp (by
    rw [ZMod.natCast_zmod_val]; exact y.isUnit)
  have hnsq : ¬IsSquare ((u : ℤ) : ZMod p) := by
    rintro ⟨a, ha⟩
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha
      have hZ : (u : ZMod p) = 0 := by simpa using ha
      have hu : (y : ZMod p) = 0 := by rwa [← ZMod.natCast_zmod_val (y : ZMod p)]
      exact y.ne_zero hu
    let aU : (ZMod p)ˣ := Units.mk0 a ha_ne
    apply hy aU
    apply Units.ext
    change a ^ 2 = (y : ZMod p)
    have hZ : ((u : ℤ) : ZMod p) = (y : ZMod p) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [sq, ← ha, hZ]
  refine ⟨u, hcop, ?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_neg_one_iff p).mpr hnsq

/-- For any non-square integer `D ≠ 0`, setting `q = 8 * D.natAbs`, there exists `a₀` coprime
to `q` such that `jacobiSym D a₀ = -1`. -/
theorem exists_coprime_jacobiSym_eq_neg_one {D : ℤ} (hnsq : ∀ d : ℤ, d ^ 2 ≠ D) :
    let q := 8 * D.natAbs
    ∃ a₀ : ℕ, Nat.Coprime a₀ q ∧ jacobiSym D a₀ = -1 := by
  intro q
  have hD_ne : D ≠ 0 := fun h0 => hnsq 0 (by simp [h0])
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_ne
  obtain ⟨s, r, hs_pos, hr_sq, hD_fac⟩ := nat_exists_sq_mul_squarefree D.natAbs hD_pos
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 => hD_pos.ne' (by rw [hD_fac, h0, mul_zero]))
  let D₀ : ℤ := if 0 < D then (r : ℤ) else -(r : ℤ)
  have hD_eq : D = (s : ℤ) ^ 2 * D₀ := by
    dsimp only [D₀]
    split_ifs with hpos
    · have : D = (D.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos.le).symm
      rw [this, hD_fac]; push_cast; ring
    · have hneg : D < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD_ne
      have : D = -(D.natAbs : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos hneg.le; linarith
      rw [this, hD_fac]; push_cast; ring
  have hD₀_ne_one : D₀ ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hD_eq
    exact hnsq (s : ℤ) hD_eq.symm
  have hs_dvd_q : s ∣ q := dvd_mul_of_dvd_right (by rw [hD_fac, sq]; exact dvd_mul_of_dvd_left (dvd_mul_left s s) r) 8
  have hjac_red : ∀ a : ℕ, Nat.Coprime a q → jacobiSym D a = jacobiSym D₀ a := by
    intro a ha
    have hcop_s : Nat.Coprime s a := (ha.coprime_dvd_right hs_dvd_q).symm
    have hgcd_s : Int.gcd (s : ℤ) a = 1 := by simpa [Int.gcd] using hcop_s
    rw [hD_eq, jacobiSym.mul_left, jacobiSym.sq_one' hgcd_s, one_mul]
  by_cases hodd_fac : ∃ p ∈ r.primeFactors, p ≠ 2
  · rcases hodd_fac with ⟨p, hp_mem, hp2⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd_r : p ∣ r := Nat.dvd_of_mem_primeFactors hp_mem
    rcases hp_dvd_r with ⟨r', hr'⟩
    have hp_cop_r' : Nat.Coprime p r' := by
      refine hp.coprime_iff_not_dvd.mpr fun hdiv => ?_
      exact hp.not_isUnit (hr_sq p (by rw [hr']; exact mul_dvd_mul_left p hdiv))
    have hr'_pos : 0 < r' := Nat.pos_of_ne_zero (fun h0 => hr_pos.ne' (by rw [hr', h0, mul_zero]))
    obtain ⟨u, hu_cop, hu_leg⟩ := exists_nonresidue_odd_prime hp hp2
    let S_other := (q.primeFactors.erase 2).erase p
    let P : ℕ := 8 * ∏ l ∈ S_other, l
    have hcop_Pp : Nat.Coprime P p := by
      refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun l hl => ?_)
      · have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
        have : (8 : ℕ) = 2 ^ 3 := by norm_num
        rw [this]; exact h2p.pow_left 3
      · have hl_ne : l ≠ p := (Finset.mem_erase.mp hl).1
        have hl_p : l.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2
        exact (Nat.coprime_primes hl_p hp).mpr hl_ne
    let x := Nat.chineseRemainder hcop_Pp 1 u
    let a₀ : ℕ := x.val
    have ha_P : a₀ ≡ 1 [MOD P] := x.property.1
    have ha_p : a₀ ≡ u [MOD p] := x.property.2
    have ha_8 : a₀ ≡ 1 [MOD 8] := ha_P.of_dvd (dvd_mul_right 8 _)
    have ha_odd : Odd a₀ := by
      have h2 : a₀ % 2 = 1 := by
        have := ha_8.of_dvd (by norm_num : 2 ∣ 8)
        simpa [Nat.ModEq] using this
      exact Nat.odd_iff.mpr h2
    have ha_mod4 : a₀ % 4 = 1 := by
      have := ha_8.of_dvd (by norm_num : 4 ∣ 8)
      simpa [Nat.ModEq] using this
    have ha_cop_q : Nat.Coprime a₀ q := by
      refine Nat.coprime_of_dvd fun l hl hla hlq => ?_
      by_cases hl2 : l = 2
      · subst hl2
        have := Nat.odd_iff.mp ha_odd
        omega
      by_cases hlp : l = p
      · rcases hlp with rfl
        have hu0 : l ∣ u := (Nat.ModEq.dvd_iff ha_p dvd_rfl).mp hla
        exact hl.not_dvd_one (hu_cop.gcd_eq_one ▸ Nat.dvd_gcd hu0 dvd_rfl)
      · have hl_mem : l ∈ S_other := Finset.mem_erase.mpr ⟨hlp, Finset.mem_erase.mpr ⟨hl2,
          Nat.mem_primeFactors.mpr ⟨hl, hlq, by positivity⟩⟩⟩
        have hl_dvd_P : l ∣ P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hl_mem) 8
        have hl1 : l ∣ 1 := (Nat.ModEq.dvd_iff (ha_P.of_dvd hl_dvd_P) dvd_rfl).mp hla
        exact hl.not_dvd_one hl1
    refine ⟨a₀, ha_cop_q, ?_⟩
    rw [hjac_red a₀ ha_cop_q]
    have hjac_neg1 : jacobiSym (-1) a₀ = 1 := by
      rw [jacobiSym.at_neg_one ha_odd]
      have h4 : (a₀ : ZMod 4) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff a₀ 1 4).mpr (ha_8.of_dvd (by norm_num : 4 ∣ 8))
        simpa using this
      rw [h4]; decide
    have hjac_2 : jacobiSym 2 a₀ = 1 := by
      rw [jacobiSym.at_two ha_odd]
      have h8 : (a₀ : ZMod 8) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff a₀ 1 8).mpr ha_8
        simpa using this
      rw [h8]; decide
    have hjac_p : jacobiSym (p : ℤ) a₀ = -1 := by
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd ha_mod4]
      have hmod : (a₀ : ℤ) % (p : ℤ) = (u : ℤ) % (p : ℤ) := by
        exact_mod_cast ha_p
      rw [jacobiSym.mod_left' hmod, hu_leg]
    have hjac_r' : jacobiSym (r' : ℤ) a₀ = 1 := by
      have hr'_sq : Squarefree r' := (hr' ▸ hr_sq).of_mul_right
      have hr'_dvd_q : r' ∣ q := dvd_mul_of_dvd_right (by
        rw [hD_fac, hr']; exact dvd_mul_of_dvd_right (dvd_mul_left r' p) _) 8
      have haux : ∀ m : ℕ, Squarefree m → m ∣ r' → jacobiSym (m : ℤ) a₀ = 1 := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro hm_sq hm_dvd
          by_cases hm0 : m = 0
          · subst hm0; exact absurd hm_sq (by simp)
          by_cases hm1 : m = 1
          · subst hm1; exact jacobiSym.one_left a₀
          obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd hm1
          rcases hlm with ⟨t, rfl⟩
          have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h0 => hm0 (by rw [h0, mul_zero]))
          have ht_lt : t < l * t := by nlinarith [hl.two_le]
          have ht_dvd : t ∣ r' := dvd_trans (dvd_mul_left t l) hm_dvd
          have hl_dvd_r' : l ∣ r' := dvd_trans (dvd_mul_right l t) hm_dvd
          have hjac_t := ihm t ht_lt hm_sq.of_mul_right ht_dvd
          push_cast
          rw [jacobiSym.mul_left, hjac_t, mul_one]
          by_cases hl2 : l = 2
          · subst hl2; exact hjac_2
          · have hlp : l ≠ p := by
              intro hEq; subst hEq
              exact hp.not_dvd_one (hp_cop_r'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hl_dvd_r')
            have hl_odd : Odd l := hl.odd_of_ne_two hl2
            have hl_mem : l ∈ S_other := Finset.mem_erase.mpr ⟨hlp, Finset.mem_erase.mpr ⟨hl2,
              Nat.mem_primeFactors.mpr ⟨hl, dvd_trans hl_dvd_r' hr'_dvd_q, by positivity⟩⟩⟩
            have ha_l : a₀ ≡ 1 [MOD l] := ha_P.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hl_mem) 8)
            rw [jacobiSym.quadratic_reciprocity_one_mod_four' hl_odd ha_mod4]
            have hmod : (a₀ : ℤ) % (l : ℤ) = (1 : ℤ) % (l : ℤ) := by exact_mod_cast ha_l
            rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
      exact haux r' hr'_sq dvd_rfl
    have hjac_r : jacobiSym (r : ℤ) a₀ = -1 := by
      rw [hr']; push_cast; rw [jacobiSym.mul_left, hjac_p, hjac_r', mul_one]
    dsimp only [D₀]
    split_ifs
    · exact hjac_r
    · rw [show (-(r : ℤ)) = (-1) * (r : ℤ) by ring, jacobiSym.mul_left, hjac_neg1, hjac_r, one_mul]
  · push Not at hodd_fac
    have hr_cases : r = 1 ∨ r = 2 := by
      by_cases hr1 : r = 1
      · exact Or.inl hr1
      · obtain ⟨l, hl, hlr⟩ := Nat.exists_prime_and_dvd hr1
        have hl2 : l = 2 := hodd_fac l (Nat.mem_primeFactors.mpr ⟨hl, hlr, hr_pos.ne'⟩)
        subst hl2
        rcases hlr with ⟨t, ht⟩
        have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h0 => hr_pos.ne' (by rw [ht, h0, mul_zero]))
        by_cases ht1 : t = 1
        · exact Or.inr (by rw [ht, ht1, mul_one])
        · obtain ⟨l', hl', hl't⟩ := Nat.exists_prime_and_dvd ht1
          have hl'2 : l' = 2 := hodd_fac l' (Nat.mem_primeFactors.mpr
            ⟨hl', dvd_trans hl't (by rw [ht]; exact dvd_mul_left t 2), hr_pos.ne'⟩)
          subst hl'2
          exfalso
          exact Nat.prime_two.not_isUnit (hr_sq 2 (by rw [ht]; exact mul_dvd_mul_left 2 hl't))
    let S_odd := q.primeFactors.erase 2
    let P_odd : ℕ := ∏ l ∈ S_odd, l
    have hcop_8P : Nat.Coprime 8 P_odd := by
      refine Nat.Coprime.prod_right fun l hl => ?_
      have hl2 : l ≠ 2 := (Finset.mem_erase.mp hl).1
      have hlp : l.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hl).2
      have h2l : Nat.Coprime 2 l := (Nat.coprime_primes Nat.prime_two hlp).mpr hl2.symm
      have : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [this]; exact h2l.pow_left 3
    let target8 : ℕ := if D₀ = -2 then 5 else 3
    let x := Nat.chineseRemainder hcop_8P target8 1
    let a₀ : ℕ := x.val
    have ha_8 : a₀ ≡ target8 [MOD 8] := x.property.1
    have ha_P : a₀ ≡ 1 [MOD P_odd] := x.property.2
    have ha_odd : Odd a₀ := by
      have h2 : a₀ % 2 = 1 := by
        have h := ha_8.of_dvd (by norm_num : 2 ∣ 8)
        dsimp only [target8] at h
        split_ifs at h <;> (simp [Nat.ModEq] at h; omega)
      exact Nat.odd_iff.mpr h2
    have ha_cop_q : Nat.Coprime a₀ q := by
      refine Nat.coprime_of_dvd fun l hl hla hlq => ?_
      by_cases hl2 : l = 2
      · subst hl2
        have := Nat.odd_iff.mp ha_odd; omega
      · have hl_mem : l ∈ S_odd := Finset.mem_erase.mpr ⟨hl2,
          Nat.mem_primeFactors.mpr ⟨hl, hlq, by positivity⟩⟩
        have hl_dvd_P : l ∣ P_odd := Finset.dvd_prod_of_mem _ hl_mem
        have hl1 : l ∣ 1 := (Nat.ModEq.dvd_iff (ha_P.of_dvd hl_dvd_P) dvd_rfl).mp hla
        exact hl.not_dvd_one hl1
    refine ⟨a₀, ha_cop_q, ?_⟩
    rw [hjac_red a₀ ha_cop_q]
    have hD₀_cases : D₀ = -1 ∨ D₀ = 2 ∨ D₀ = -2 := by
      dsimp only [D₀] at hD₀_ne_one ⊢
      rcases hr_cases with hr1 | hr2 <;> split_ifs at hD₀_ne_one ⊢ <;> simp_all
    have haZ8 : (a₀ : ZMod 8) = (target8 : ZMod 8) :=
      (ZMod.natCast_eq_natCast_iff a₀ target8 8).mpr ha_8
    rcases hD₀_cases with h1 | h2 | h3
    · rw [h1, jacobiSym.at_neg_one ha_odd]
      have ht : target8 = 3 := by dsimp only [target8]; rw [h1]; norm_num
      have ha4 : a₀ ≡ 3 [MOD 4] := ht ▸ (ha_8.of_dvd (by norm_num : 4 ∣ 8))
      have haZ4 : (a₀ : ZMod 4) = 3 := by
        have := (ZMod.natCast_eq_natCast_iff a₀ 3 4).mpr ha4; simpa using this
      rw [haZ4]; decide
    · rw [h2, jacobiSym.at_two ha_odd]
      have ht : target8 = 3 := by dsimp only [target8]; rw [h2]; norm_num
      rw [ht] at haZ8; rw [haZ8]; decide
    · rw [h3, jacobiSym.at_neg_two ha_odd]
      have ht : target8 = 5 := by dsimp only [target8]; rw [h3]; norm_num
      rw [ht] at haZ8; rw [haZ8]; decide

private lemma coprime_mod_left {a q : ℕ} : Nat.Coprime (a % q) q ↔ Nat.Coprime a q := by
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm a q, Nat.gcd_rec q a]

/-- Character orthogonality: for non-square `D ≠ 0` and `q = 8 * D.natAbs`, the sum of
`jacobiSym D a` over all reduced residues `a ∈ [0, q)` coprime to `q` vanishes identically. -/
theorem sum_jacobiSym_reduced_eq_zero {D : ℤ} (hnsq : ∀ d : ℤ, d ^ 2 ≠ D) :
    let q := 8 * D.natAbs
    ∑ a ∈ (Finset.range q).filter (fun a : ℕ => Nat.Coprime a q), (jacobiSym D a : ℝ) = 0 := by
  intro q
  have hD_ne : D ≠ 0 := fun h0 => hnsq 0 (by simp [h0])
  have hq_pos : 0 < q := Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hD_ne)
  obtain ⟨a₀, ha₀_cop, ha₀_val⟩ := exists_coprime_jacobiSym_eq_neg_one hnsq
  let S := (Finset.range q).filter (fun a : ℕ => Nat.Coprime a q)
  have hmod_right : ∀ a : ℕ, Odd a → jacobiSym D a = jacobiSym D (a % q) := by
    intro a ha
    have h4 : 4 * D.natAbs ∣ q := ⟨2, by dsimp only [q]; ring⟩
    have ha_mod_odd : Odd (a % q) := by
      have h2q : 2 ∣ q := dvd_mul_of_dvd_left (by norm_num : 2 ∣ 8) _
      have : (a % q) % 2 = a % 2 := Nat.mod_mod_of_dvd a h2q
      rw [Nat.odd_iff, this]; exact Nat.odd_iff.mp ha
    calc jacobiSym D a = jacobiSym D (a % (4 * D.natAbs)) := jacobiSym.mod_right D ha
      _ = jacobiSym D ((a % q) % (4 * D.natAbs)) := by rw [Nat.mod_mod_of_dvd a h4]
      _ = jacobiSym D (a % q) := (jacobiSym.mod_right D ha_mod_odd).symm
  have hneg : ∑ a ∈ S, (jacobiSym D a : ℝ) = -(∑ a ∈ S, (jacobiSym D a : ℝ)) := by
    have hmul : -(∑ a ∈ S, (jacobiSym D a : ℝ)) = ∑ a ∈ S, (jacobiSym D a₀ : ℝ) * (jacobiSym D a : ℝ) := by
      rw [← Finset.mul_sum, ha₀_val]; norm_num
    rw [hmul]
    refine Finset.sum_bij (fun a _ => (a₀ * a) % q) ?_ ?_ ?_ ?_ |>.symm
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
      refine ⟨Nat.mod_lt _ hq_pos, ?_⟩
      have hcop : Nat.Coprime (a₀ * a) q := ha₀_cop.mul_left ha.2
      exact coprime_mod_left.mpr hcop
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have hmod : a₀ * a₁ ≡ a₀ * a₂ [MOD q] := heq
      have hmod' : a₁ ≡ a₂ [MOD q] := Nat.ModEq.cancel_left_of_coprime ha₀_cop.symm hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at hmod'
      exact hmod'
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_range] at hb
      have : NeZero q := ⟨hq_pos.ne'⟩
      have hu : IsUnit (a₀ : ZMod q) := (ZMod.isUnit_iff_coprime a₀ q).mpr ha₀_cop
      let aZ : ZMod q := (a₀ : ZMod q)⁻¹ * (b : ZMod q)
      have ha_cop : Nat.Coprime aZ.val q := by
        have hbu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb.2
        have hinv : IsUnit ((a₀ : ZMod q)⁻¹) := by
          have h1 : (a₀ : ZMod q) * (a₀ : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
          exact isUnit_iff_exists_inv.mpr ⟨(a₀ : ZMod q), by rw [mul_comm]; exact h1⟩
        exact (ZMod.isUnit_iff_coprime _ q).mp (by rw [ZMod.natCast_zmod_val]; exact hinv.mul hbu)
      refine ⟨aZ.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt aZ), ha_cop⟩, ?_⟩
      have hZ : ((a₀ * aZ.val : ℕ) : ZMod q) = (b : ZMod q) := by
        push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [aZ]
        rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
      have hmod : a₀ * aZ.val ≡ b [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ q).mp hZ
      rw [Nat.ModEq, Nat.mod_eq_of_lt hb.1] at hmod
      exact hmod
    · intro a ha
      have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
      have ha_ne : a ≠ 0 := by
        intro h0; subst h0
        have := ha_cop.gcd_eq_one; rw [Nat.gcd_zero_left] at this; omega
      have ha₀_ne : a₀ ≠ 0 := by
        intro h0; subst h0
        have := ha₀_cop.gcd_eq_one; rw [Nat.gcd_zero_left] at this; omega
      have ha₀a_odd : Odd (a₀ * a) := by
        have hcop2 : Nat.Coprime (a₀ * a) 2 :=
          (ha₀_cop.mul_left ha_cop).coprime_dvd_right (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 8) _)
        exact Nat.odd_iff.mpr (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop2.symm |> fun h => by omega)
      rw [← Int.cast_mul, ← jacobiSym.mul_right' D ha₀_ne ha_ne, hmod_right (a₀ * a) ha₀a_odd]
  linarith

/-- GRH Chebyshev estimate for `g.rho p`:
`∑_{p ≤ X, p ∤ g.badMod} g.rho p * log p = X + O_g(√X * (log X)^2)` for all `X ≥ 2`. -/
theorem quad_chebyshev_error (g : QuadPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ ¬(p ∣ g.badMod)),
          (g.rho p : ℝ) * Real.log (p : ℝ)) - (X : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hGRH⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  let q : ℕ := 8 * g.disc.natAbs
  have hq_pos : 0 < q := Nat.mul_pos (by norm_num) g.disc_natAbs_pos
  let S_red := (Finset.range q).filter (fun a : ℕ => Nat.Coprime a q)
  have hcard_red : S_red.card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext a; simp [S_red, Nat.coprime_comm]
  have hsum_chi : ∑ a ∈ S_red, (jacobiSym g.disc a : ℝ) = 0 :=
    sum_jacobiSym_reduced_eq_zero g.hdisc
  have hsum_weight : ∑ a ∈ S_red, (1 + (jacobiSym g.disc a : ℝ)) / (Nat.totient q : ℝ) = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hsum_chi, add_zero, hcard_red]
    have hphi : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq_pos).ne'
    exact div_self hphi
  let bad_extra : ℝ := ∑ p ∈ (Finset.range (g.badMod + 1)).filter Nat.Prime,
    (2 : ℝ) * Real.log (p : ℝ)
  have hbad_nn : 0 ≤ bad_extra := Finset.sum_nonneg fun p hp =>
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
  let C1 : ℝ := (2 * (q : ℝ) * C₀ * (1 + Real.log (2 * (q : ℝ)) / Real.log 2) ^ 2) + 8 + 4 * bad_extra + 1
  refine ⟨C1, by positivity, ?_⟩
  intro X hX
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hX2
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le hlog2 hlogX
  have hsqrtX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hlog_ratio : Real.log (2 * (q : ℝ) * (X : ℝ)) ≤
      (1 + Real.log (2 * (q : ℝ)) / Real.log 2) * Real.log (X : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have h1 : Real.log (2 * (q : ℝ)) ≤ (Real.log (2 * (q : ℝ)) / Real.log 2) * Real.log (X : ℝ) := by
      have hpos : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        linarith)
      have hle : Real.log (2 * (q : ℝ)) / Real.log 2 * Real.log 2 ≤
          Real.log (2 * (q : ℝ)) / Real.log 2 * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_left hlogX (div_nonneg hpos hlog2.le)
      rwa [div_mul_cancel₀ _ hlog2.ne'] at hle
    linarith
  -- Weighted von Mangoldt sum over reduced classes mod q
  let Λsum : ℝ := ∑ a ∈ S_red, (1 + (jacobiSym g.disc a : ℝ)) *
    ∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k
  have hΛ_err : |Λsum - (X : ℝ)| ≤
      2 * (q : ℝ) * C₀ * (1 + Real.log (2 * (q : ℝ)) / Real.log 2) ^ 2 *
        Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hX_split : (X : ℝ) = ∑ a ∈ S_red, (1 + (jacobiSym g.disc a : ℝ)) * ((X : ℝ) / (Nat.totient q : ℝ)) := by
      calc (X : ℝ) = (X : ℝ) * 1 := (mul_one _).symm
        _ = (X : ℝ) * ∑ a ∈ S_red, (1 + (jacobiSym g.disc a : ℝ)) / (Nat.totient q : ℝ) := by rw [hsum_weight]
        _ = ∑ a ∈ S_red, (1 + (jacobiSym g.disc a : ℝ)) * ((X : ℝ) / (Nat.totient q : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
    have hdiff : Λsum - (X : ℝ) = ∑ a ∈ S_red, (1 + (jacobiSym g.disc a : ℝ)) *
        ((∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
          (X : ℝ) / (Nat.totient q : ℝ)) := by
      dsimp only [Λsum]
      conv_lhs => rw [hX_split]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdiff]
    calc |∑ a ∈ S_red, _|
        ≤ ∑ a ∈ S_red, |(1 + (jacobiSym g.disc a : ℝ)) *
            ((∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
              (X : ℝ) / (Nat.totient q : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S_red, 2 * (C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [abs_mul]
          have hw_le : |1 + (jacobiSym g.disc a : ℝ)| ≤ 2 := by
            rcases jacobiSym.trichotomy g.disc a with h | h | h <;> rw [h] <;> norm_num
          have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
          have herr := hGRH q a X hq_pos hcop hX
          exact mul_le_mul hw_le herr (abs_nonneg _) (by norm_num)
      _ = (S_red.card : ℝ) * (2 * (C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (2 * (C₀ * Real.sqrt (X : ℝ) *
            ((1 + Real.log (2 * (q : ℝ)) / Real.log 2) * Real.log (X : ℝ)) ^ 2)) := by
          have hcard_le : (S_red.card : ℝ) ≤ (q : ℝ) := by
            have : S_red.card ≤ (Finset.range q).card := Finset.card_filter_le _ _
            rw [Finset.card_range] at this; exact_mod_cast this
          have hsq_le : (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 ≤
              ((1 + Real.log (2 * (q : ℝ)) / Real.log 2) * Real.log (X : ℝ)) ^ 2 := by
            have hnn : 0 ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) := Real.log_nonneg (by
              have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
              nlinarith)
            exact pow_le_pow_left₀ hnn hlog_ratio 2
          have hinner : 2 * (C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) ≤
              2 * (C₀ * Real.sqrt (X : ℝ) *
                ((1 + Real.log (2 * (q : ℝ)) / Real.log 2) * Real.log (X : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (by positivity)) (by norm_num)
          exact mul_le_mul hcard_le hinner (by positivity) (by positivity)
      _ = 2 * (q : ℝ) * C₀ * (1 + Real.log (2 * (q : ℝ)) / Real.log 2) ^ 2 *
            Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  -- Rewrite Λsum as a single sum over k ≤ X coprime to q
  have hΛ_single : Λsum = ∑ k ∈ (Finset.range (X + 1)).filter (fun k : ℕ => Nat.Coprime k q),
      (1 + (jacobiSym g.disc k : ℝ)) * Λ k := by
    dsimp only [Λsum]
    have hpull : ∀ a ∈ S_red,
        (1 + (jacobiSym g.disc a : ℝ)) *
          ∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k =
        ∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          (1 + (jacobiSym g.disc k : ℝ)) * Λ k := by
      intro a ha
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkq : k % q = a % q := (Finset.mem_filter.mp hk).2
      have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
      have hk_odd : Odd k := by
        have h2q : 2 ∣ q := dvd_mul_of_dvd_left (by norm_num : 2 ∣ 8) _
        have ha_odd : Odd a := Nat.odd_iff.mpr (by
          have hcop2 := ha_cop.coprime_dvd_right h2q
          have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop2.symm
          omega)
        have h1 : k % 2 = a % 2 := by
          rw [← Nat.mod_mod_of_dvd k h2q, hkq, Nat.mod_mod_of_dvd a h2q]
        rw [Nat.odd_iff, h1]; exact Nat.odd_iff.mp ha_odd
      have h4 : 4 * g.disc.natAbs ∣ q := ⟨2, by dsimp only [q]; ring⟩
      have ha_odd : Odd a := by
        have h2q : 2 ∣ q := dvd_mul_of_dvd_left (by norm_num : 2 ∣ 8) _
        have hcop2 := ha_cop.coprime_dvd_right h2q
        have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop2.symm
        exact Nat.odd_iff.mpr (by omega)
      have hjac_eq : jacobiSym g.disc k = jacobiSym g.disc a := by
        calc jacobiSym g.disc k = jacobiSym g.disc (k % (4 * g.disc.natAbs)) := jacobiSym.mod_right g.disc hk_odd
          _ = jacobiSym g.disc ((k % q) % (4 * g.disc.natAbs)) := by rw [Nat.mod_mod_of_dvd k h4]
          _ = jacobiSym g.disc ((a % q) % (4 * g.disc.natAbs)) := by rw [hkq]
          _ = jacobiSym g.disc (a % (4 * g.disc.natAbs)) := by rw [Nat.mod_mod_of_dvd a h4]
          _ = jacobiSym g.disc a := (jacobiSym.mod_right g.disc ha_odd).symm
      rw [hjac_eq]
    rw [Finset.sum_congr rfl hpull]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, S_red]
      constructor
      · rintro ⟨a, ⟨ha_lt, ha_cop⟩, hk_lt, hkq⟩
        refine ⟨hk_lt, ?_⟩
        rw [Nat.mod_eq_of_lt ha_lt] at hkq
        exact coprime_mod_left.mp (hkq.symm ▸ ha_cop)
      · rintro ⟨hk_lt, hk_cop⟩
        refine ⟨k % q, ⟨Nat.mod_lt k hq_pos, coprime_mod_left.mpr hk_cop⟩, hk_lt, by rw [Nat.mod_mod]⟩
    · intro a₁ ha₁ a₂ ha₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k h1 h2
      have hk1 := (Finset.mem_filter.mp h1).2
      have hk2 := (Finset.mem_filter.mp h2).2
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1)] at hk1
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1)] at hk2
      exact hne (hk1.symm.trans hk2)
  -- Compare Λsum with the prime sum over p ≤ X, p ∤ g.badMod
  let P_good := (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ ¬(p ∣ g.badMod))
  let K_cop := (Finset.range (X + 1)).filter (fun k : ℕ => Nat.Coprime k q)
  let P_cop := (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q)
  have hP_sub : P_good ⊆ P_cop := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, hp.2.1, ?_⟩
    refine hp.2.1.coprime_iff_not_dvd.mpr fun hpq => ?_
    apply hp.2.2
    unfold QuadPoly.badMod
    rcases hp.2.1.dvd_mul.mp hpq with h8 | hD
    · have h2 : p ∣ 2 := hp.2.1.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by norm_num; exact h8)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
    · exact dvd_mul_of_dvd_right hD _
  have hP_cop_sub : P_cop ⊆ K_cop := fun p hp => by
    rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
  -- On P_good, (1 + jacobiSym g.disc p) * Λ p = g.rho p * log p
  have hgood_eq : ∑ p ∈ P_good, (1 + (jacobiSym g.disc p : ℝ)) * Λ p =
      ∑ p ∈ P_good, (g.rho p : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, hp_prime, hp_nbad⟩ := Finset.mem_filter.mp hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hrho := g.rho_prime_eq_legendre hp_nbad
    rw [jacobiSym.legendreSym.to_jacobiSym] at hrho
    have hrhoR : (g.rho p : ℝ) = 1 + (jacobiSym g.disc p : ℝ) := by exact_mod_cast hrho
    rw [hrhoR, ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
  -- Bound difference between P_cop and P_good (at most primes dividing g.badMod)
  have hdiff_bad : |∑ p ∈ P_cop \ P_good, (1 + (jacobiSym g.disc p : ℝ)) * Λ p| ≤ bad_extra := by
    calc |∑ p ∈ P_cop \ P_good, _|
        ≤ ∑ p ∈ P_cop \ P_good, |(1 + (jacobiSym g.disc p : ℝ)) * Λ p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P_cop \ P_good, (2 : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_mem := (Finset.mem_sdiff.mp hp).1
          have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2.1
          rw [abs_mul, ArithmeticFunction.vonMangoldt_apply_prime hp_prime,
            abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))]
          have hw : |1 + (jacobiSym g.disc p : ℝ)| ≤ 2 := by
            rcases jacobiSym.trichotomy g.disc p with h | h | h <;> rw [h] <;> norm_num
          exact mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
      _ ≤ bad_extra := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
            mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)))
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
          obtain ⟨_, hp_prime, _⟩ := Finset.mem_filter.mp hp1
          have hpdvd : p ∣ g.badMod := by
            by_contra hnd
            exact hp2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, hp_prime, hnd⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
            (Nat.le_of_dvd g.badMod_pos hpdvd)), hp_prime⟩
  -- Bound higher prime powers K_cop \ P_cop: every nonzero term has k = p^m with m ≥ 2, so p ≤ √X and m ≤ log_2 X
  have hdiff_pow : |∑ k ∈ K_cop \ P_cop, (1 + (jacobiSym g.disc k : ℝ)) * Λ k| ≤
      4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    let S_pow := (Finset.range (X + 1)).filter (fun k : ℕ => IsPrimePow k ∧ ¬k.Prime)
    have hsub_pow : ∀ k ∈ K_cop \ P_cop, k ∉ S_pow → (1 + (jacobiSym g.disc k : ℝ)) * Λ k = 0 := by
      intro k hk hnot
      have hk1 := (Finset.mem_sdiff.mp hk).1
      have hk2 := (Finset.mem_sdiff.mp hk).2
      have hnp : ¬k.Prime := fun hp => hk2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hk1).1, hp, (Finset.mem_filter.mp hk1).2⟩)
      have hnpp : ¬IsPrimePow k := fun hpp => hnot (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hk1).1, hpp, hnp⟩)
      simp [ArithmeticFunction.vonMangoldt_apply, hnpp]
    have hbound1 : |∑ k ∈ K_cop \ P_cop, (1 + (jacobiSym g.disc k : ℝ)) * Λ k| ≤
        ∑ k ∈ S_pow, 2 * Real.log (X : ℝ) := by
      calc |∑ k ∈ K_cop \ P_cop, _|
          ≤ ∑ k ∈ K_cop \ P_cop, |(1 + (jacobiSym g.disc k : ℝ)) * Λ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ (K_cop \ P_cop) ∩ S_pow, |(1 + (jacobiSym g.disc k : ℝ)) * Λ k| := by
            rw [← Finset.sum_subset Finset.inter_subset_left]
            intro k hk hnot
            have : k ∉ S_pow := fun hs => hnot (Finset.mem_inter.mpr ⟨hk, hs⟩)
            rw [hsub_pow k hk this, abs_zero]
        _ ≤ ∑ k ∈ S_pow, 2 * Real.log (X : ℝ) := by
            refine (Finset.sum_le_sum fun k hk => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                (fun _ _ _ => by positivity))
            have hk_le : k ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).1)
            rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hw : |1 + (jacobiSym g.disc k : ℝ)| ≤ 2 := by
              rcases jacobiSym.trichotomy g.disc k with h | h | h <;> rw [h] <;> norm_num
            have hΛk : Λ k ≤ Real.log (X : ℝ) := by
              by_cases hk0 : k = 0
              · subst hk0; simp; exact hlogX_pos.le
              · exact (ArithmeticFunction.vonMangoldt_le_log).trans
                  (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by exact_mod_cast hk_le))
            exact mul_le_mul hw hΛk ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
    -- Bound S_pow.card ≤ √X * (log X / log 2) ≤ 2 √X log X
    let mMax : ℕ := Nat.floor (Real.log (X : ℝ) / Real.log 2) + 1
    let pMax : ℕ := Nat.floor (Real.sqrt (X : ℝ)) + 1
    have hcard_pow : (S_pow.card : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      have hinj : S_pow ⊆ ((Finset.Icc 2 pMax) ×ˢ (Finset.Icc 2 mMax)).image (fun pm => pm.1 ^ pm.2) := by
        intro k hk
        obtain ⟨hk_lt, hpp, hnp⟩ := Finset.mem_filter.mp hk
        have hk_le : k ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_lt)
        rw [isPrimePow_nat_iff] at hpp
        rcases hpp with ⟨p, m, hp, hm_pos, rfl⟩
        have hm2 : 2 ≤ m := by
          by_contra hm1
          have : m = 1 := by omega
          subst this; rw [pow_one] at hnp; exact hnp hp
        have hp_sq : p ^ 2 ≤ X := (Nat.pow_le_pow_right hp.pos hm2).trans hk_le
        have hp_le : p ≤ pMax := by
          have hpR : (p : ℝ) ≤ Real.sqrt (X : ℝ) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]
            exact_mod_cast hp_sq
          have : p ≤ Nat.floor (Real.sqrt (X : ℝ)) := Nat.le_floor hpR
          omega
        have hm_le : m ≤ mMax := by
          have h2m : 2 ^ m ≤ X := (Nat.pow_le_pow_left hp.two_le m).trans hk_le
          have h2mR : (2 : ℝ) ^ m ≤ (X : ℝ) := by exact_mod_cast h2m
          have hlogm : (m : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
            rw [← Real.log_pow]
            exact Real.log_le_log (by positivity) h2mR
          have hmR : (m : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlogm
          have : m ≤ Nat.floor (Real.log (X : ℝ) / Real.log 2) := Nat.le_floor hmR
          omega
        exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hm2, hm_le⟩⟩, rfl⟩
      have hcard_le : S_pow.card ≤ (Finset.Icc 2 pMax).card * (Finset.Icc 2 mMax).card := by
        calc S_pow.card ≤ (((Finset.Icc 2 pMax) ×ˢ (Finset.Icc 2 mMax)).image _).card :=
              Finset.card_le_card hinj
          _ ≤ ((Finset.Icc 2 pMax) ×ˢ (Finset.Icc 2 mMax)).card := Finset.card_image_le
          _ = (Finset.Icc 2 pMax).card * (Finset.Icc 2 mMax).card := Finset.card_product _ _
      have hp_card : ((Finset.Icc 2 pMax).card : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Nat.card_Icc]
        have hfl : (Nat.floor (Real.sqrt (X : ℝ)) : ℝ) ≤ Real.sqrt (X : ℝ) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        have hsub : pMax + 1 - 2 = Nat.floor (Real.sqrt (X : ℝ)) := by dsimp only [pMax]; omega
        rw [hsub]; exact hfl
      have hm_card : ((Finset.Icc 2 mMax).card : ℝ) ≤ 2 * Real.log (X : ℝ) := by
        rw [Nat.card_Icc]
        have hsub : mMax + 1 - 2 = Nat.floor (Real.log (X : ℝ) / Real.log 2) := by
          dsimp only [mMax]; omega
        rw [hsub]
        have hfl : (Nat.floor (Real.log (X : ℝ) / Real.log 2) : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 :=
          Nat.floor_le (div_nonneg hlogX_pos.le hlog2.le)
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
          norm_num at this; linarith
        have hdiv : Real.log (X : ℝ) / Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
          rw [div_le_iff₀ hlog2]; nlinarith
        exact hfl.trans hdiv
      calc (S_pow.card : ℝ) ≤ ((Finset.Icc 2 pMax).card : ℝ) * ((Finset.Icc 2 mMax).card : ℝ) := by
            exact_mod_cast hcard_le
        _ ≤ Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ)) :=
            mul_le_mul hp_card hm_card (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
    calc |∑ k ∈ K_cop \ P_cop, _|
        ≤ ∑ k ∈ S_pow, 2 * Real.log (X : ℝ) := hbound1
      _ = (S_pow.card : ℝ) * (2 * Real.log (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) * (2 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_pow (by positivity)
      _ = 4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  -- Combine all three estimates
  have hdecomp : Λsum - ∑ p ∈ P_good, (g.rho p : ℝ) * Real.log (p : ℝ) =
      (∑ k ∈ K_cop \ P_cop, (1 + (jacobiSym g.disc k : ℝ)) * Λ k) +
      (∑ p ∈ P_cop \ P_good, (1 + (jacobiSym g.disc p : ℝ)) * Λ p) := by
    rw [hΛ_single, ← hgood_eq]
    have h1 : ∑ k ∈ K_cop, (1 + (jacobiSym g.disc k : ℝ)) * Λ k =
        (∑ k ∈ K_cop \ P_cop, (1 + (jacobiSym g.disc k : ℝ)) * Λ k) +
        (∑ p ∈ P_cop, (1 + (jacobiSym g.disc p : ℝ)) * Λ p) := by
      rw [Finset.sum_sdiff hP_cop_sub]
    have h2 : ∑ p ∈ P_cop, (1 + (jacobiSym g.disc p : ℝ)) * Λ p =
        (∑ p ∈ P_cop \ P_good, (1 + (jacobiSym g.disc p : ℝ)) * Λ p) +
        (∑ p ∈ P_good, (1 + (jacobiSym g.disc p : ℝ)) * Λ p) := by
      rw [Finset.sum_sdiff hP_sub]
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this; linarith
  have h1_le : (1 : ℝ) ≤ 4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hsqX : 1 ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hlog_sq : 1 / 4 ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hbad_le : bad_extra ≤ 4 * bad_extra * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1_le hbad_nn
    linarith
  calc |(∑ p ∈ P_good, (g.rho p : ℝ) * Real.log (p : ℝ)) - (X : ℝ)|
      = |(Λsum - (X : ℝ)) - (Λsum - ∑ p ∈ P_good, (g.rho p : ℝ) * Real.log (p : ℝ))| := by
        congr 1; ring
    _ ≤ |Λsum - (X : ℝ)| + |Λsum - ∑ p ∈ P_good, (g.rho p : ℝ) * Real.log (p : ℝ)| := abs_sub _ _
    _ ≤ |Λsum - (X : ℝ)| +
        (|∑ k ∈ K_cop \ P_cop, (1 + (jacobiSym g.disc k : ℝ)) * Λ k| +
         |∑ p ∈ P_cop \ P_good, (1 + (jacobiSym g.disc p : ℝ)) * Λ p|) := by
        rw [hdecomp]; exact add_le_add le_rfl (abs_add_le _ _)
    _ ≤ C1 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        dsimp only [C1]
        have hpos : 0 ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
        nlinarith

/-- Local sieve density `ω_g(p) = ρ_g(p) / p` at good primes `p ∤ g.badMod`, and `0` elsewhere. -/
def omegaQuad (g : QuadPoly) (p : ℕ) : ℝ :=
  if p.Prime ∧ ¬(p ∣ g.badMod) then (g.rho p : ℝ) / (p : ℝ) else 0

/-- Sifting product `V_g(z) = ∏_{p < z, p prime} (1 - ω_g(p))`. -/
def VQuad (g : QuadPoly) (z : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p)

lemma omegaQuad_nonneg (g : QuadPoly) (p : ℕ) : 0 ≤ omegaQuad g p := by
  unfold omegaQuad
  split_ifs <;> positivity

lemma omegaQuad_lt_one (g : QuadPoly) (p : ℕ) : omegaQuad g p < 1 := by
  unfold omegaQuad
  split_ifs with h
  · rw [div_lt_one (by exact_mod_cast h.1.pos)]
    exact_mod_cast g.rho_prime_lt_prime h.1 h.2
  · norm_num

lemma omegaQuad_le_two_div (g : QuadPoly) (p : ℕ) :
    omegaQuad g p ≤ 2 / (p : ℝ) := by
  unfold omegaQuad
  split_ifs with h
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
    exact_mod_cast g.rho_prime_le_two h.1 h.2
  · positivity

lemma VQuad_pos (g : QuadPoly) (z : ℝ) : 0 < VQuad g z := by
  unfold VQuad
  exact Finset.prod_pos fun p _ => sub_pos.mpr (omegaQuad_lt_one g p)

/-- Elementary bound `log t ≤ 4 * t ^ (1/4)` for all `t ≥ 1`. -/
lemma log_le_four_rpow_quarter {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have ht_pos : 0 < t := by linarith
  have h1 : Real.log (t ^ (1 / 4 : ℝ)) ≤ t ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos _)
  rw [Real.log_rpow ht_pos] at h1
  linarith

/-- Elementary MVT comparison for `∑_{n=a}^b 1 / (n log n)` against `log(log b / log a)`. -/
lemma sum_inv_mul_log_bounds {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log (Real.log ((b + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) ≤
      ∑ n ∈ Finset.Icc a b, 1 / ((n : ℝ) * Real.log (n : ℝ)) ∧
    ∑ n ∈ Finset.Icc a b, 1 / ((n : ℝ) * Real.log (n : ℝ)) ≤
      Real.log (Real.log (b : ℝ) / Real.log ((a - 1 : ℕ) : ℝ)) := by
  have hderiv : ∀ x : ℝ, 2 ≤ x →
      HasDerivAt (fun t => Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
    intro x hx
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hx_ne : x ≠ 0 := by linarith
    have h1 := (Real.hasDerivAt_log hx_ne).log hlogx.ne'
    convert h1 using 1
    field_simp
  have hstep_lb : ∀ n : ℕ, 3 ≤ n →
      Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
        1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hcont : ContinuousOn (fun t => Real.log (Real.log t)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun x hx => (hderiv x (hn2.trans hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun t => Real.log (Real.log t)) (1 / (x * Real.log x)) x :=
      fun x hx => hderiv x (hn2.trans hx.1.le)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (Real.log t))
      (fun x => 1 / (x * Real.log x)) hlt hcont hdiff
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    rw [← hslope]
    have hc_ge : (n : ℝ) ≤ c := hc.1.le
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log c := Real.log_le_log (by linarith) hc_ge
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hc_ge hlog_le hlogn_pos.le (by linarith))
  have hstep_ub : ∀ n : ℕ, 3 ≤ n →
      1 / ((n : ℝ) * Real.log (n : ℝ)) ≤
        Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
    intro n hn
    have hn1_2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
    have hcont : ContinuousOn (fun t => Real.log (Real.log t)) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
      fun x hx => (hderiv x (hn1_2.trans hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt (fun t => Real.log (Real.log t)) (1 / (x * Real.log x)) x :=
      fun x hx => hderiv x (hn1_2.trans hx.1.le)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (Real.log t))
      (fun x => 1 / (x * Real.log x)) hlt hcont hdiff
    have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : (n - 1) + 1 = n := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub1, div_one] at hslope
    rw [← hslope]
    have hc_le : c ≤ (n : ℝ) := hc.2.le
    have hc_pos : 0 < c := by linarith [hc.1]
    have hlogc_pos : 0 < Real.log c := Real.log_pos (by linarith [hc.1])
    have hlog_le : Real.log c ≤ Real.log (n : ℝ) := Real.log_le_log hc_pos hc_le
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hc_le hlog_le hlogc_pos.le (by linarith))
  have hteles_lb :
      ∑ n ∈ Finset.Icc a b, (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
        Real.log (Real.log ((b + 1 : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; ring
  have hteles_ub :
      ∀ m : ℕ, a ≤ m →
        ∑ n ∈ Finset.Icc a m, (Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) =
          Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((a - 1 : ℕ) : ℝ)) := by
    intro m ham
    induction m, ham using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have : k + 1 - 1 = k := by omega
      rw [this]; ring
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogb1 : 0 < Real.log ((b + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b + 1))
  have hloga1 : 0 < Real.log ((a - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a - 1))
  constructor
  · rw [Real.log_div hlogb1.ne' hloga.ne', ← hteles_lb]
    exact Finset.sum_le_sum fun n hn => hstep_lb n (by rw [Finset.mem_Icc] at hn; omega)
  · rw [Real.log_div hlogb.ne' hloga1.ne', ← hteles_ub b hab]
    exact Finset.sum_le_sum fun n hn => hstep_ub n (by rw [Finset.mem_Icc] at hn; omega)

/-- Tail bound `∑_{n=a}^b (n : ℝ)^(-5/4) ≤ 16 * (a : ℝ)^(-1/4)` for `2 ≤ a ≤ b`. -/
lemma sum_rpow_neg_five_fourths_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, ((n : ℝ) ^ (-(5 / 4 : ℝ))) ≤ 16 * ((a : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        16 * ((n : ℝ) ^ (-(1 / 4 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hderiv : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (-(1 / 4 : ℝ) * x ^ (-(5 / 4 : ℝ))) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      have h := Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hx_pos.ne')
      convert h using 2
      norm_num
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-(1 / 4 : ℝ)))
      (fun x => -(1 / 4 : ℝ) * x ^ (-(5 / 4 : ℝ))) hlt
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    have hdiff_eq : (n : ℝ) ^ (-(1 / 4 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) =
        (1 / 4 : ℝ) * c ^ (-(5 / 4 : ℝ)) := by linarith
    rw [hdiff_eq]
    have hc_le : c ≤ 2 * (n : ℝ) := by
      have : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
      linarith [hc.2]
    have hc_pos : 0 < c := lt_trans hn_pos hc.1
    have hpow : (2 * (n : ℝ)) ^ (-(5 / 4 : ℝ)) ≤ c ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc_le (by norm_num)
    have hmul_pow : (2 * (n : ℝ)) ^ (-(5 / 4 : ℝ)) = (2 : ℝ) ^ (-(5 / 4 : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Real.mul_rpow (by norm_num) hn_pos.le
    have h2pow : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(5 / 4 : ℝ)) := by
      have h1 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
        have hsq : ((2 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ) = 32 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have h4 : (4 : ℝ) ^ (4 : ℕ) = 256 := by norm_num
        have hle : ((2 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ) ≤ (4 : ℝ) ^ (4 : ℕ) := by linarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hle
      rw [Real.rpow_neg (by norm_num), inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) h1
    rw [hmul_pow] at hpow
    have hn54_nn : 0 ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hn_pos.le _
    nlinarith
  have hteles :
      ∑ n ∈ Finset.Icc a b, ((n : ℝ) ^ (-(1 / 4 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) =
        (a : ℝ) ^ (-(1 / 4 : ℝ)) - ((b + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; ring
  calc ∑ n ∈ Finset.Icc a b, ((n : ℝ) ^ (-(5 / 4 : ℝ)))
      ≤ ∑ n ∈ Finset.Icc a b, 16 * ((n : ℝ) ^ (-(1 / 4 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
        Finset.sum_le_sum fun n hn => hstep n (by rw [Finset.mem_Icc] at hn; omega)
    _ = 16 * ((a : ℝ) ^ (-(1 / 4 : ℝ)) - ((b + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
        rw [← Finset.mul_sum, hteles]
    _ ≤ 16 * ((a : ℝ) ^ (-(1 / 4 : ℝ))) := by
        have hnn : 0 ≤ ((b + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by positivity) _
        linarith

/-- Discrete summation by parts on `Icc a b` (`1 ≤ a ≤ b`):
`∑_{n=a}^b (S n - S (n-1)) f n = S b * f b - S (a-1) * f a + ∑_{n=a}^{b-1} S n * (f n - f (n+1))`. -/
lemma sum_diff_mul_Icc (S f : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, (S n - S (n - 1)) * f n =
      S b * f b - S (a - 1) * f a +
        ∑ n ∈ Finset.Ico a b, S n * (f n - f (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    ring
  | succ k hak ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]; ring

set_option maxHeartbeats 800000 in
/-- Quadratic Mertens prime-reciprocal sum on `[w, z)`:
`|∑_{w ≤ p < z} ω_g(p) - log(log z / log w)| ≤ C / log w` for all `2 ≤ w ≤ z`. -/
theorem quad_mertens_sum_Ico (g : QuadPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p) -
        Real.log (Real.log z / Real.log w)| ≤ C / Real.log w := by
  obtain ⟨Cθ, hCθ, hcheb⟩ := quad_chebyshev_error g
  let θ : ℕ → ℝ := fun N =>
    ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ ¬(p ∣ g.badMod)),
      (g.rho p : ℝ) * Real.log (p : ℝ)
  have hθ_step : ∀ n : ℕ, 1 ≤ n →
      θ n - θ (n - 1) = if n.Prime ∧ ¬(n ∣ g.badMod) then (g.rho n : ℝ) * Real.log (n : ℝ) else 0 := by
    intro n hn
    dsimp only [θ]
    have hsub : Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
    have hn_eq : n - 1 + 1 = n := by omega
    rw [hn_eq, hsub, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp)]; ring
    · ring
  have hθ_err : ∀ n : ℕ, 2 ≤ n → |θ n - (n : ℝ)| ≤ Cθ * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    hcheb
  -- Integer-range Mertens bound for 5 ≤ a ≤ b
  have hint_mertens : ∀ a b : ℕ, 5 ≤ a → a ≤ b →
      |(∑ p ∈ (Finset.Icc a b).filter Nat.Prime, omegaQuad g p) -
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤
        (1000 * Cθ + 10) / Real.log (a : ℝ) := by
    intro a b ha hab
    let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
    have hsum_eq : ∑ p ∈ (Finset.Icc a b).filter Nat.Prime, omegaQuad g p =
        ∑ n ∈ Finset.Icc a b, (θ n - θ (n - 1)) * f n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn5 : 5 ≤ n := by rw [Finset.mem_Icc] at hn; omega
      rw [hθ_step n (by omega)]
      unfold omegaQuad
      dsimp only [f]
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      by_cases hp : n.Prime
      · by_cases hd : ¬ n ∣ g.badMod
        · simp [hp, hd]; field_simp
        · simp [hp, hd]
      · simp [hp]
    rw [hsum_eq]
    let E : ℕ → ℝ := fun n => θ n - (n : ℝ)
    have hsplit : ∀ n : ℕ, 1 ≤ n → θ n - θ (n - 1) = 1 + (E n - E (n - 1)) := by
      intro n hn; dsimp only [E]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
      rw [hcast]; ring
    have hmain_eq : ∑ n ∈ Finset.Icc a b, (θ n - θ (n - 1)) * f n =
        (∑ n ∈ Finset.Icc a b, f n) + ∑ n ∈ Finset.Icc a b, (E n - E (n - 1)) * f n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hsplit n (by rw [Finset.mem_Icc] at hn; omega)]; ring
    rw [hmain_eq]
    -- Bound |∑ f n - log(log b / log a)| ≤ 2 / log a
    have haR : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
    have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
    have hf_bds := sum_inv_mul_log_bounds (by omega : 3 ≤ a) hab
    have hmain_err : |(∑ n ∈ Finset.Icc a b, f n) - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤
        2 / Real.log (a : ℝ) := by
      have hlog_ub : Real.log (Real.log (b : ℝ) / Real.log ((a - 1 : ℕ) : ℝ)) -
          Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤ 2 / Real.log (a : ℝ) := by
        have hloga1 : 0 < Real.log ((a - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a - 1))
        rw [Real.log_div hlogb.ne' hloga1.ne', Real.log_div hlogb.ne' hloga.ne']
        have hdiff : Real.log (Real.log (a : ℝ)) - Real.log (Real.log ((a - 1 : ℕ) : ℝ)) =
            Real.log (Real.log (a : ℝ) / Real.log ((a - 1 : ℕ) : ℝ)) := (Real.log_div hloga.ne' hloga1.ne').symm
        have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
        have hstep1 : Real.log (a : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
          rw [← Real.log_div (by positivity) ha1_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (a : ℝ)) ha1_pos)
          have hsub : (a : ℝ) / ((a - 1 : ℕ) : ℝ) - 1 = 1 / ((a - 1 : ℕ) : ℝ) := by
            have ha1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast (by omega : a - 1 + 1 = a)
            have hne := ha1_pos.ne'
            field_simp; linarith
          linarith
        have hstep2 : Real.log (Real.log (a : ℝ) / Real.log ((a - 1 : ℕ) : ℝ)) ≤
            (Real.log (a : ℝ) - Real.log ((a - 1 : ℕ) : ℝ)) / Real.log ((a - 1 : ℕ) : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hloga hloga1)
          have h2 : Real.log (a : ℝ) / Real.log ((a - 1 : ℕ) : ℝ) - 1 =
              (Real.log (a : ℝ) - Real.log ((a - 1 : ℕ) : ℝ)) / Real.log ((a - 1 : ℕ) : ℝ) := by
            field_simp
          linarith
        have ha1_ge : (4 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ a - 1)
        have ha1_eq : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast (by omega : a - 1 + 1 = a)
        have hloga_le : Real.log (a : ℝ) ≤ 2 * Real.log ((a - 1 : ℕ) : ℝ) := by
          have hsq : (a : ℝ) ≤ ((a - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          have := Real.log_le_log (by positivity) hsq
          rw [Real.log_pow] at this; norm_num at this; linarith
        have hfin : (1 / ((a - 1 : ℕ) : ℝ)) / Real.log ((a - 1 : ℕ) : ℝ) ≤ 2 / Real.log (a : ℝ) := by
          rw [div_div, div_le_div_iff₀ (by positivity) hloga]
          nlinarith
        have hstep2' : (Real.log (a : ℝ) - Real.log ((a - 1 : ℕ) : ℝ)) / Real.log ((a - 1 : ℕ) : ℝ) ≤
            (1 / ((a - 1 : ℕ) : ℝ)) / Real.log ((a - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hstep1 hloga1.le
        linarith
      have hlog_lb : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤
          Real.log (Real.log ((b + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
        refine Real.log_le_log (div_pos hlogb hloga) ?_
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ b)) hloga.le
      rw [abs_le]; constructor <;> linarith [hf_bds.1, hf_bds.2]
    -- Bound error sum by summation by parts
    rw [sum_diff_mul_Icc E f (by omega : 1 ≤ a) hab]
    have hE_bd : ∀ n : ℕ, 4 ≤ n → |E n| * f n ≤ 64 * Cθ / Real.log (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hE := hθ_err n (by omega)
      have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) := by
        have hq := log_le_four_rpow_quarter hn1
        have hsq := pow_le_pow_left₀ hlogn.le hq 2
        have hrpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
          norm_num
        rw [mul_pow, hrpow] at hsq
        linarith
      dsimp only [E, f]
      have hf_nn : 0 ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) := by positivity
      calc |θ n - (n : ℝ)| * (1 / ((n : ℝ) * Real.log (n : ℝ)))
          ≤ (Cθ * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) * (1 / ((n : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hE hf_nn
        _ = Cθ * Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by field_simp
        _ ≤ Cθ * Real.sqrt (n : ℝ) * (16 * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) / (n : ℝ) := by
            have h1 : Real.log (n : ℝ) ≤ 16 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
              rw [le_div_iff₀ hlogn, ← sq]; exact hlog_sq
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hn_pos.le
        _ = 16 * Cθ / Real.log (n : ℝ) := by
            have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have hne1 : Real.log (n : ℝ) ≠ 0 := hlogn.ne'
            have hne2 : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hrew : Cθ * Real.sqrt (n : ℝ) * (16 * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) / (n : ℝ) =
                16 * Cθ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (Real.log (n : ℝ) * (n : ℝ)) := by ring
            rw [hrew, hsqn]; field_simp
        _ ≤ 64 * Cθ / Real.log (n : ℝ) := by
            exact div_le_div_of_nonneg_right (by linarith) hlogn.le
    have hf_diff : ∀ n : ℕ, 4 ≤ n → 0 ≤ f n - f (n + 1) ∧
        f n - f (n + 1) ≤ 2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogn1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
      have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogn hlogn1
      dsimp only [f]
      constructor
      · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul (by exact_mod_cast Nat.le_succ n) hlogn1 hlogn.le (by positivity)))
      · have h1 : 1 / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
            1 / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) +
            (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
          linarith
        have hpart1 : 1 / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
            1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
          have heq : 1 / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) =
              1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
            push_cast; field_simp; ring
          rw [heq]
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_right (by push_cast; nlinarith : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ)) hlogn.le)
        have hpart2 : 1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
            1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
          have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
            rw [← Real.log_div (by positivity) hn_pos.ne']
            have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
            have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp; ring
            linarith
          have heq : 1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
              1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
              (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
            field_simp
          rw [heq]
          have hlogn1_ge1 : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
            have h4 : (4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 1)
            have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
            have hlog4 : 1 ≤ Real.log 4 := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
              norm_num at hlog2; linarith
            exact hlog4.trans (Real.log_le_log (by norm_num) h4)
          calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
              ≤ (1 / (n : ℝ)) / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * 1) := by
                refine div_le_div₀ (by positivity) hlog_step (by positivity) ?_
                exact mul_le_mul_of_nonneg_left hlogn1_ge1 (by positivity)
            _ = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by field_simp
            _ ≤ 1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
                one_div_le_one_div_of_le (by positivity)
                  (mul_le_mul_of_nonneg_right (by push_cast; nlinarith) hlogn.le)
        have hsum2 : 1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) + 1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
            2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by ring
        linarith
    have hmid_bd : |∑ n ∈ Finset.Ico a b, E n * (f n - f (n + 1))| ≤
        512 * Cθ / Real.log (a : ℝ) := by
      calc |∑ n ∈ Finset.Ico a b, E n * (f n - f (n + 1))|
          ≤ ∑ n ∈ Finset.Ico a b, |E n * (f n - f (n + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc a b, 8 * Cθ * ((n : ℝ) ^ (-(5 / 4 : ℝ))) := by
            refine (Finset.sum_le_sum fun n hn => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (fun _ _ _ => by positivity))
            have hn5 : 5 ≤ n := by rw [Finset.mem_Ico] at hn; omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have hfd := hf_diff n (by omega)
            rw [abs_mul, abs_of_nonneg hfd.1]
            have hE := hθ_err n (by omega)
            have hlog4 := log_le_four_rpow_quarter (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))
            have hrpow_id : Real.sqrt (n : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ 2 =
                (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, ← Real.rpow_natCast,
                ← Real.rpow_sub hn_pos]
              congr 1; norm_num
            calc |E n| * (f n - f (n + 1))
                ≤ (Cθ * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) *
                    (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) :=
                  mul_le_mul hE hfd.2 hfd.1 (by positivity)
              _ = 2 * Cθ * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2) := by field_simp
              _ ≤ 2 * Cθ * (Real.sqrt (n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ 2) := by
                  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hlog4 (Real.sqrt_nonneg _)) (by positivity)) (by positivity)
              _ = 8 * Cθ * ((n : ℝ) ^ (-(5 / 4 : ℝ))) := by
                  rw [← hrpow_id]; ring
        _ = 8 * Cθ * ∑ n ∈ Finset.Icc a b, ((n : ℝ) ^ (-(5 / 4 : ℝ))) := by rw [← Finset.mul_sum]
        _ ≤ 8 * Cθ * (16 * ((a : ℝ) ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_five_fourths_le (by omega) hab) (by positivity)
        _ ≤ 512 * Cθ / Real.log (a : ℝ) := by
            have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
            have hq := log_le_four_rpow_quarter (by linarith : (1 : ℝ) ≤ (a : ℝ))
            have hinv : (a : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 4 / Real.log (a : ℝ) := by
              rw [Real.rpow_neg ha_pos.le, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos ha_pos _) hloga]
              linarith
            calc 8 * Cθ * (16 * ((a : ℝ) ^ (-(1 / 4 : ℝ))))
                = 128 * Cθ * ((a : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
              _ ≤ 128 * Cθ * (4 / Real.log (a : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
              _ = 512 * Cθ / Real.log (a : ℝ) := by ring
    have hEb := hE_bd b (by omega)
    have hfb_nn : 0 ≤ f b := by dsimp only [f]; positivity
    have hEb' : |E b * f b| ≤ 64 * Cθ / Real.log (a : ℝ) := by
      rw [abs_mul, abs_of_nonneg hfb_nn]
      exact hEb.trans (div_le_div_of_nonneg_left (by positivity) hloga (Real.log_le_log (by positivity) hbR))
    have hEa1 : |E (a - 1) * f a| ≤ 128 * Cθ / Real.log (a : ℝ) := by
      have hf_le : f a ≤ f (a - 1) := by
        dsimp only [f]
        have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
        have hloga1 : 0 < Real.log ((a - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a - 1))
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul (by exact_mod_cast Nat.sub_le a 1)
            (Real.log_le_log ha1_pos (by exact_mod_cast Nat.sub_le a 1)) hloga1.le (by positivity))
      have hloga_le : Real.log (a : ℝ) ≤ 2 * Real.log ((a - 1 : ℕ) : ℝ) := by
        have ha1 : (4 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ a - 1)
        have ha1_eq : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast (by omega : a - 1 + 1 = a)
        have hsq : (a : ℝ) ≤ ((a - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have := Real.log_le_log (by positivity) hsq
        rw [Real.log_pow] at this; norm_num at this; linarith
      have hloga1 : 0 < Real.log ((a - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a - 1))
      have hfa_nn : 0 ≤ f a := by dsimp only [f]; positivity
      rw [abs_mul, abs_of_nonneg hfa_nn]
      calc |E (a - 1)| * f a ≤ |E (a - 1)| * f (a - 1) := mul_le_mul_of_nonneg_left hf_le (abs_nonneg _)
        _ ≤ 64 * Cθ / Real.log ((a - 1 : ℕ) : ℝ) := hE_bd (a - 1) (by omega)
        _ ≤ 128 * Cθ / Real.log (a : ℝ) := by
            rw [div_le_div_iff₀ hloga1 hloga]; nlinarith
    have htri1 : |(∑ n ∈ Finset.Icc a b, f n) +
        (E b * f b - E (a - 1) * f a + ∑ n ∈ Finset.Ico a b, E n * (f n - f (n + 1))) -
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤
        |(∑ n ∈ Finset.Icc a b, f n) - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| +
        |E b * f b| + |E (a - 1) * f a| + |∑ n ∈ Finset.Ico a b, E n * (f n - f (n + 1))| := by
      have h1 := abs_add_le ((∑ n ∈ Finset.Icc a b, f n) - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)))
        (E b * f b - E (a - 1) * f a + ∑ n ∈ Finset.Ico a b, E n * (f n - f (n + 1)))
      have h2 := abs_add_le (E b * f b - E (a - 1) * f a)
        (∑ n ∈ Finset.Ico a b, E n * (f n - f (n + 1)))
      have h3 := abs_sub (E b * f b) (E (a - 1) * f a)
      have hrew : (∑ n ∈ Finset.Icc a b, f n) +
          (E b * f b - E (a - 1) * f a + ∑ n ∈ Finset.Ico a b, E n * (f n - f (n + 1))) -
          Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) =
        ((∑ n ∈ Finset.Icc a b, f n) - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) +
        (E b * f b - E (a - 1) * f a + ∑ n ∈ Finset.Ico a b, E n * (f n - f (n + 1))) := by ring
      rw [hrew]; linarith
    have hsum_num : 2 / Real.log (a : ℝ) + 64 * Cθ / Real.log (a : ℝ) +
        128 * Cθ / Real.log (a : ℝ) + 512 * Cθ / Real.log (a : ℝ) =
        (2 + 64 * Cθ + 128 * Cθ + 512 * Cθ) / Real.log (a : ℝ) := by ring
    have hadd : (2 + 64 * Cθ + 128 * Cθ + 512 * Cθ) / Real.log (a : ℝ) ≤
        (1000 * Cθ + 10) / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hloga.le
    linarith [htri1, hmain_err, hEb', hEa1, hmid_bd, hsum_num, hadd]
  -- Deduce real-interval bound for all 2 ≤ w ≤ z
  refine ⟨2000 * Cθ + 100, by positivity, ?_⟩
  intro w z hw hwz
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  by_cases hz6 : z ≤ 6
  · have hsum_le : ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p ≤ 12 := by
      have hsub : (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime ⊆ Finset.range 6 := by
        intro p hp
        have hlt : p < ⌈z⌉₊ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
        have hcz : ⌈z⌉₊ ≤ 6 := Nat.ceil_le.mpr (by exact_mod_cast hz6)
        exact Finset.mem_range.mpr (by omega)
      calc ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p
          ≤ ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (2 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
            exact (omegaQuad_le_two_div g p).trans (div_le_self (by norm_num) hp1)
        _ ≤ ∑ _p ∈ Finset.range 6, (2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
        _ = 12 := by simp; norm_num
    have hsum_nn : 0 ≤ ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p :=
      Finset.sum_nonneg fun p _ => omegaQuad_nonneg g p
    have hlog_nn : 0 ≤ Real.log (Real.log z / Real.log w) :=
      Real.log_nonneg ((one_le_div hlogw_pos).mpr (Real.log_le_log (by linarith) hwz))
    have hlog_le : Real.log (Real.log z / Real.log w) ≤ 11 := by
      have hlog6 : Real.log z ≤ 6 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log w := by
        have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at h; exact h.trans (Real.log_le_log (by norm_num) hw)
      have hrat : Real.log z / Real.log w ≤ 12 := by rw [div_le_iff₀ hlogw_pos]; nlinarith
      exact (Real.log_le_sub_one_of_pos (div_pos hlogz_pos hlogw_pos)).trans (by linarith)
    have hlogw_le6 : Real.log w ≤ 6 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hbound : 12 ≤ (2000 * Cθ + 100) / Real.log w := by
      rw [le_div_iff₀ hlogw_pos]; nlinarith
    rw [abs_le]; constructor <;> linarith
  · push Not at hz6
    let a : ℕ := max ⌈w⌉₊ 5
    let b : ℕ := ⌈z⌉₊ - 1
    have hcz7 : 7 ≤ ⌈z⌉₊ := by
      have : (6 : ℝ) < (⌈z⌉₊ : ℝ) := lt_of_lt_of_le hz6 (Nat.le_ceil z)
      exact_mod_cast (by linarith : (6 : ℝ) < (⌈z⌉₊ : ℝ))
    have hb6 : 6 ≤ b := by dsimp only [b]; omega
    by_cases hab : a ≤ b
    · have hIco_split :
          (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime =
            ((Finset.Ico ⌈w⌉₊ a).filter Nat.Prime) ∪ ((Finset.Icc a b).filter Nat.Prime) := by
        have ha_ge : ⌈w⌉₊ ≤ a := le_max_left _ _
        have hb_eq : b + 1 = ⌈z⌉₊ := by dsimp only [b]; omega
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpa : p < a
          · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, by omega⟩, hp⟩
          · exact ⟨⟨by omega, by omega⟩, hp⟩
      have hdisj : Disjoint ((Finset.Ico ⌈w⌉₊ a).filter Nat.Prime) ((Finset.Icc a b).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        omega
      rw [hIco_split, Finset.sum_union hdisj]
      have hmain_ab := hint_mertens a b (le_max_right _ _) hab
      have hsmall : ∑ p ∈ (Finset.Ico ⌈w⌉₊ a).filter Nat.Prime, omegaQuad g p ≤ 10 := by
        have hsub : (Finset.Ico ⌈w⌉₊ a).filter Nat.Prime ⊆ Finset.range 5 := by
          intro p hp
          have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
          dsimp only [a] at h1
          have : p < 5 := by omega
          exact Finset.mem_range.mpr this
        calc ∑ p ∈ (Finset.Ico ⌈w⌉₊ a).filter Nat.Prime, omegaQuad g p
            ≤ ∑ p ∈ (Finset.Ico ⌈w⌉₊ a).filter Nat.Prime, (2 : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
              exact (omegaQuad_le_two_div g p).trans (div_le_self (by norm_num) hp1)
          _ ≤ ∑ _p ∈ Finset.range 5, (2 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
          _ = 10 := by simp; norm_num
      have hsmall_nn : 0 ≤ ∑ p ∈ (Finset.Ico ⌈w⌉₊ a).filter Nat.Prime, omegaQuad g p :=
        Finset.sum_nonneg fun p _ => omegaQuad_nonneg g p
      have hsmall_zero_of_ge5 : 5 ≤ w → ∑ p ∈ (Finset.Ico ⌈w⌉₊ a).filter Nat.Prime, omegaQuad g p = 0 := by
        intro hw5
        have h5le : 5 ≤ ⌈w⌉₊ := by
          have : (5 : ℝ) ≤ (⌈w⌉₊ : ℝ) := hw5.trans (Nat.le_ceil w)
          exact_mod_cast this
        have ha_eq : a = ⌈w⌉₊ := max_eq_left h5le
        rw [ha_eq, Finset.Ico_self, Finset.filter_empty, Finset.sum_empty]
      -- Compare log(log b / log a) with log(log z / log w)
      have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
      have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
      have hb_le_z : (b : ℝ) ≤ z := by
        have hlt : (b : ℝ) < (⌈z⌉₊ : ℝ) := by dsimp only [b]; exact_mod_cast (by omega : ⌈z⌉₊ - 1 < ⌈z⌉₊)
        have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ z)
        have : ((⌈z⌉₊ - 1 : ℕ) : ℝ) = (⌈z⌉₊ : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ ⌈z⌉₊)
        dsimp only [b]; linarith
      have hz_le_b1 : z ≤ (b : ℝ) + 1 := by
        have h1 : (b : ℝ) + 1 = (⌈z⌉₊ : ℝ) := by
          have : b + 1 = ⌈z⌉₊ := by dsimp only [b]; omega
          exact_mod_cast this
        linarith [Nat.le_ceil z]
      have hlogz_sub_logb : 0 ≤ Real.log (Real.log z) - Real.log (Real.log (b : ℝ)) ∧
          Real.log (Real.log z) - Real.log (Real.log (b : ℝ)) ≤ 2 / Real.log w := by
        have hlb_le : Real.log (b : ℝ) ≤ Real.log z := Real.log_le_log (by positivity) hb_le_z
        constructor
        · exact sub_nonneg.mpr (Real.log_le_log hlogb_pos hlb_le)
        · rw [← Real.log_div hlogz_pos.ne' hlogb_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos hlogz_pos hlogb_pos)
          have h2 : Real.log z - Real.log (b : ℝ) ≤ 1 / (b : ℝ) := by
            rw [← Real.log_div (by linarith) (by positivity)]
            have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < z) (by positivity : (0 : ℝ) < (b : ℝ)))
            have hdiv : z / (b : ℝ) - 1 ≤ 1 / (b : ℝ) := by
              rw [div_sub_one (by positivity)]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            linarith
          have hb_ge6 : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb6
          have hlogb_ge1 : (1 : ℝ) ≤ Real.log (b : ℝ) := by
            have h4 : (4 : ℝ) ≤ (b : ℝ) := by linarith
            have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
            have hlog4 : 1 ≤ Real.log 4 := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
              norm_num at hlog2; linarith
            exact hlog4.trans (Real.log_le_log (by norm_num) h4)
          have hlogw_le_b : Real.log w ≤ (b : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < w)
            linarith
          have hstep : Real.log z / Real.log (b : ℝ) - 1 ≤ 1 / ((b : ℝ) * Real.log (b : ℝ)) := by
            rw [div_sub_one hlogb_pos.ne', div_le_div_iff₀ hlogb_pos (by positivity)]
            have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (b : ℝ) * Real.log (b : ℝ))
            have hb_ne : (b : ℝ) ≠ 0 := by positivity
            have hcancel : 1 / (b : ℝ) * ((b : ℝ) * Real.log (b : ℝ)) = Real.log (b : ℝ) := by field_simp
            linarith
          have hfin : 1 / ((b : ℝ) * Real.log (b : ℝ)) ≤ 2 / Real.log w := by
            rw [div_le_div_iff₀ (by positivity) hlogw_pos]
            nlinarith
          linarith
      have hloga_sub_logw : 0 ≤ Real.log (Real.log (a : ℝ)) - Real.log (Real.log w) ∧
          Real.log (Real.log (a : ℝ)) - Real.log (Real.log w) ≤ 10 / Real.log w := by
        have hw_le_a : w ≤ (a : ℝ) := (Nat.le_ceil w).trans (by exact_mod_cast le_max_left ⌈w⌉₊ 5)
        constructor
        · exact sub_nonneg.mpr (Real.log_le_log hlogw_pos (Real.log_le_log (by linarith) hw_le_a))
        · by_cases hw5 : 5 ≤ w
          · have ha_le : (a : ℝ) ≤ w + 1 := by
              have h5le : 5 ≤ ⌈w⌉₊ := by
                have : (5 : ℝ) ≤ (⌈w⌉₊ : ℝ) := hw5.trans (Nat.le_ceil w)
                exact_mod_cast this
              have ha_eq : a = ⌈w⌉₊ := max_eq_left h5le
              rw [ha_eq]; exact (Nat.ceil_lt_add_one (by linarith)).le
            rw [← Real.log_div hloga_pos.ne' hlogw_pos.ne']
            have h1 := Real.log_le_sub_one_of_pos (div_pos hloga_pos hlogw_pos)
            have h2 : Real.log (a : ℝ) - Real.log w ≤ 1 / w := by
              rw [← Real.log_div (by positivity) (by linarith)]
              have := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (a : ℝ)) (by linarith : 0 < w))
              have hdiv : (a : ℝ) / w - 1 ≤ 1 / w := by
                rw [div_sub_one (by linarith)]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
              linarith
            have hstep : Real.log (a : ℝ) / Real.log w - 1 ≤ 1 / (w * Real.log w) := by
              rw [div_sub_one hlogw_pos.ne', div_le_div_iff₀ hlogw_pos (by positivity)]
              have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ w * Real.log w)
              have hw_ne : w ≠ 0 := by linarith
              have hcancel : 1 / w * (w * Real.log w) = Real.log w := by field_simp
              linarith
            have hfin : 1 / (w * Real.log w) ≤ 10 / Real.log w := by
              rw [div_le_div_iff₀ (by positivity) hlogw_pos]; nlinarith
            linarith
          · push Not at hw5
            have ha5 : a = 5 := by
              have hle5 : ⌈w⌉₊ ≤ 5 := Nat.ceil_le.mpr (by exact_mod_cast hw5.le)
              exact max_eq_right hle5
            rw [ha5]
            push_cast
            have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
            have hlog5 : Real.log (5 : ℝ) ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
            have hlogw_ge : (1 / 2 : ℝ) ≤ Real.log w := by
              have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
              norm_num at h; exact h.trans (Real.log_le_log (by norm_num) hw)
            have hlogw_le3 : Real.log w ≤ 3 := by
              have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < w / 2)
              have hlogw : Real.log w = Real.log (w / 2) + Real.log 2 := by
                rw [← Real.log_mul (by linarith) (by norm_num)]; ring_nf
              linarith
            have hlog5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
            rw [← Real.log_div hlog5_pos.ne' hlogw_pos.ne']
            have hrat : Real.log (5 : ℝ) / Real.log w ≤ 8 := by rw [div_le_iff₀ hlogw_pos]; nlinarith
            have hlog_le3 : Real.log (Real.log (5 : ℝ) / Real.log w) ≤ 3 := by
              have h1 : Real.log (Real.log (5 : ℝ) / Real.log w) ≤ Real.log (8 : ℝ) :=
                Real.log_le_log (div_pos hlog5_pos hlogw_pos) hrat
              have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
                rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
              linarith
            have h10 : 3 ≤ 10 / Real.log w := by rw [le_div_iff₀ hlogw_pos]; nlinarith
            linarith
      have hsmall_div : ∑ p ∈ (Finset.Ico ⌈w⌉₊ a).filter Nat.Prime, omegaQuad g p ≤ 40 / Real.log w := by
        by_cases hw5 : 5 ≤ w
        · rw [hsmall_zero_of_ge5 hw5]; positivity
        · push Not at hw5
          have hlogw_le4 : Real.log w ≤ 4 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          have : 10 ≤ 40 / Real.log w := by rw [le_div_iff₀ hlogw_pos]; nlinarith
          linarith
      have hmain_ab_w : (1000 * Cθ + 10) / Real.log (a : ℝ) ≤ (1000 * Cθ + 10) / Real.log w := by
        have hw_le_a : w ≤ (a : ℝ) := (Nat.le_ceil w).trans (by exact_mod_cast le_max_left ⌈w⌉₊ 5)
        exact div_le_div_of_nonneg_left (by positivity) hlogw_pos (Real.log_le_log (by linarith) hw_le_a)
      have hlog_rew : Real.log (Real.log z / Real.log w) - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) =
          (Real.log (Real.log z) - Real.log (Real.log (b : ℝ))) +
          (Real.log (Real.log (a : ℝ)) - Real.log (Real.log w)) := by
        rw [Real.log_div hlogz_pos.ne' hlogw_pos.ne', Real.log_div hlogb_pos.ne' hloga_pos.ne']; ring
      have hab_bds := abs_le.mp (hmain_ab.trans hmain_ab_w)
      rw [abs_le]
      constructor
      · have h1 : -((2000 * Cθ + 100) / Real.log w) ≤
            -((1000 * Cθ + 10) / Real.log w) - 2 / Real.log w - 10 / Real.log w := by
          have hnum : (1000 * Cθ + 22) / Real.log w ≤ (2000 * Cθ + 100) / Real.log w :=
            div_le_div_of_nonneg_right (by linarith) hlogw_pos.le
          have hrew : (1000 * Cθ + 22) / Real.log w =
              (1000 * Cθ + 10) / Real.log w + 2 / Real.log w + 10 / Real.log w := by ring
          linarith
        linarith [hab_bds.1, hsmall_nn, hlog_rew, hlogz_sub_logb.2, hloga_sub_logw.2, h1]
      · have h2 : (1000 * Cθ + 10) / Real.log w + 40 / Real.log w ≤ (2000 * Cθ + 100) / Real.log w := by
          have hrew : (1000 * Cθ + 10) / Real.log w + 40 / Real.log w = (1000 * Cθ + 50) / Real.log w := by ring
          rw [hrew]
          exact div_le_div_of_nonneg_right (by linarith) hlogw_pos.le
        linarith [hab_bds.2, hsmall_div, hlog_rew, hlogz_sub_logb.1, hloga_sub_logw.1, h2]
    · -- a > b means ⌈w⌉₊ > ⌈z⌉₊ - 1, so ⌈w⌉₊ = ⌈z⌉₊ and the prime sum is empty while z ≤ w + 1
      have hcw_eq : ⌈w⌉₊ = ⌈z⌉₊ := by
        have hle : ⌈w⌉₊ ≤ ⌈z⌉₊ := Nat.ceil_mono hwz
        dsimp only [a, b] at hab
        omega
      rw [hcw_eq, Finset.Ico_self, Finset.filter_empty, Finset.sum_empty, zero_sub, abs_neg]
      have hz_le_w1 : z ≤ w + 1 := by
        have h1 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
        have h2 : (⌈w⌉₊ : ℝ) < w + 1 := Nat.ceil_lt_add_one (by linarith)
        rw [← hcw_eq] at h1; linarith
      have hlog_nn : 0 ≤ Real.log (Real.log z / Real.log w) :=
        Real.log_nonneg ((one_le_div hlogw_pos).mpr (Real.log_le_log (by linarith) hwz))
      rw [abs_of_nonneg hlog_nn]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlogz_pos hlogw_pos)
      have h2 : Real.log z - Real.log w ≤ 1 / w := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < z) (by linarith : 0 < w))
        have hdiv : z / w - 1 ≤ 1 / w := by
          rw [div_sub_one (by linarith)]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        linarith
      have h3 : Real.log z / Real.log w - 1 ≤ 1 / Real.log w := by
        rw [div_sub_one hlogw_pos.ne']
        refine div_le_div_of_nonneg_right ?_ hlogw_pos.le
        have : 1 / w ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have h4 : 1 / Real.log w ≤ (2000 * Cθ + 100) / Real.log w :=
        div_le_div_of_nonneg_right (by linarith) hlogw_pos.le
      linarith

/-- One-sided linear-sieve Mertens condition `Ω₂(1, L_g)` for `VQuad g`:
`VQuad g w / VQuad g z ≤ (log z / log w) * (1 + L_g / log w)` for all `2 ≤ w ≤ z`. -/
theorem quad_mertens_V_ratio (g : QuadPoly) :
    ∃ L_g : ℝ, 1 ≤ L_g ∧ ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      VQuad g w / VQuad g z ≤ (Real.log z / Real.log w) * (1 + L_g / Real.log w) := by
  obtain ⟨Cm, hCm, hmert⟩ := quad_mertens_sum_Ico g
  -- For 0 ≤ x ≤ 1/2, -log(1 - x) ≤ x + 2 x^2
  have hlog1m : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
    intro x hx0 hx2
    have h1mx : 0 < 1 - x := by linarith
    have hinv : -Real.log (1 - x) = Real.log (1 / (1 - x)) := by
      rw [Real.log_div one_ne_zero h1mx.ne', Real.log_one, zero_sub]
    rw [hinv]
    have hle := Real.log_le_sub_one_of_pos (div_pos one_pos h1mx)
    have hsub : 1 / (1 - x) - 1 = x + x ^ 2 / (1 - x) := by field_simp; ring
    have hsq : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ h1mx]; nlinarith [sq_nonneg x]
    linarith
  -- Sum of 1/n^2 tail: ∑_{n ≥ k} 1/n^2 ≤ 4 / k for k ≥ 2
  have hsq_tail : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Ico a b, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 4 / (a : ℝ) := by
    intro a b ha hab
    have hstep : ∀ n : ℕ, 2 ≤ n →
        (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
      intro n hn
      have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have heq : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
        have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
          linarith
        field_simp; linarith
      rw [heq]
      have hle : ((n - 1 : ℕ) : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        nlinarith [(by exact_mod_cast Nat.sub_le n 1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ))]
      have h1 := one_div_le_one_div_of_le (by positivity) hle
      have hnn : 0 ≤ 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by positivity
      linarith
    have hteles : ∀ m : ℕ, a ≤ m →
        ∑ n ∈ Finset.Ico a m, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
          if a = m then 0 else 1 / ((a - 1 : ℕ) : ℝ) - 1 / ((m - 1 : ℕ) : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hak ih =>
        have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]
        by_cases hEq : a = k
        · subst hEq
          have hne : a ≠ a + 1 := by omega
          rw [if_pos rfl, if_neg hne, add_zero]
          have : a + 1 - 1 = a := by omega
          rw [this]
        · have hne : a ≠ k + 1 := by omega
          rw [if_neg hEq, if_neg hne]
          have : k + 1 - 1 = k := by omega
          rw [this]; ring
    by_cases hEq : a = b
    · subst hEq; simp; positivity
    · calc ∑ n ∈ Finset.Ico a b, (1 : ℝ) / ((n : ℝ) ^ 2)
          ≤ ∑ n ∈ Finset.Ico a b, 2 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
            Finset.sum_le_sum fun n hn => hstep n (by rw [Finset.mem_Ico] at hn; omega)
        _ = 2 * (1 / ((a - 1 : ℕ) : ℝ) - 1 / ((b - 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum, hteles b hab, if_neg hEq]
        _ ≤ 2 / ((a - 1 : ℕ) : ℝ) := by
            have hb_nn : 0 ≤ 1 / ((b - 1 : ℕ) : ℝ) := by positivity
            have hrew : 2 * (1 / ((a - 1 : ℕ) : ℝ) - 1 / ((b - 1 : ℕ) : ℝ)) =
                2 / ((a - 1 : ℕ) : ℝ) - 2 * (1 / ((b - 1 : ℕ) : ℝ)) := by ring
            linarith
        _ ≤ 4 / (a : ℝ) := by
            have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
            have ha1 : (a : ℝ) ≤ 2 * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ 2 * (a - 1))
            have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
            rw [div_le_div_iff₀ ha1_pos (by positivity)]; linarith
  -- Bound the small prime factor ∏_{p < 5} (1 - ω_g p)⁻¹ ≤ C_small
  let C_small : ℝ := (∏ p ∈ (Finset.range 5).filter Nat.Prime, (1 - omegaQuad g p)⁻¹) + 1
  have hC_small_pos : 1 ≤ C_small := by
    dsimp only [C_small]
    have hprod : 0 ≤ ∏ p ∈ (Finset.range 5).filter Nat.Prime, (1 - omegaQuad g p)⁻¹ :=
      Finset.prod_nonneg fun p _ => inv_nonneg.mpr (sub_nonneg.mpr (omegaQuad_lt_one g p).le)
    linarith
  let K0 : ℝ := Cm + 32 + 3 * Real.log C_small + 1
  have hK0_pos : 1 ≤ K0 := by
    have hlogC : 0 ≤ Real.log C_small := Real.log_nonneg hC_small_pos
    dsimp only [K0]; linarith
  let L_g : ℝ := Real.exp (2 * K0) * K0 + 1
  refine ⟨L_g, ?_, ?_⟩
  · have hnn : 0 ≤ Real.exp (2 * K0) * K0 := by positivity
    dsimp only [L_g]; linarith
  intro w z hw hwz
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  -- Express VQuad g w / VQuad g z as product over p ∈ Ico ⌈w⌉₊ ⌈z⌉₊
  have hV_ratio : VQuad g w / VQuad g z =
      ∏ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p)⁻¹ := by
    unfold VQuad
    have hsub : (Finset.range ⌈w⌉₊).filter Nat.Prime ⊆ (Finset.range ⌈z⌉₊).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨lt_of_lt_of_le hp.1 (Nat.ceil_mono hwz), hp.2⟩
    have hsdiff : ((Finset.range ⌈z⌉₊).filter Nat.Prime) \ ((Finset.range ⌈w⌉₊).filter Nat.Prime) =
        (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hpz, hp⟩, hnot⟩
        refine ⟨⟨?_, hpz⟩, hp⟩
        by_contra hlt
        exact hnot ⟨by omega, hp⟩
      · rintro ⟨⟨hpw, hpz⟩, hp⟩
        exact ⟨⟨hpz, hp⟩, fun h => by omega⟩
    have hprod_split := Finset.prod_sdiff hsub (f := fun p => 1 - omegaQuad g p)
    rw [hsdiff] at hprod_split
    have hpos_w : 0 < ∏ p ∈ (Finset.range ⌈w⌉₊).filter Nat.Prime, (1 - omegaQuad g p) :=
      Finset.prod_pos fun p _ => sub_pos.mpr (omegaQuad_lt_one g p)
    have hpos_ico : 0 < ∏ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p) :=
      Finset.prod_pos fun p _ => sub_pos.mpr (omegaQuad_lt_one g p)
    rw [Finset.prod_inv_distrib, ← hprod_split]
    field_simp
  rw [hV_ratio]
  -- Bound log of product ≤ log(log z / log w) + K0 / log w
  have hprod_pos : 0 < ∏ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p)⁻¹ :=
    Finset.prod_pos fun p _ => inv_pos.mpr (sub_pos.mpr (omegaQuad_lt_one g p))
  have hlog_prod : Real.log (∏ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p)⁻¹) ≤
      Real.log (Real.log z / Real.log w) + K0 / Real.log w := by
    rw [Real.log_prod (fun p _ => (inv_pos.mpr (sub_pos.mpr (omegaQuad_lt_one g p))).ne')]
    have hsplit_set : (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime =
        ((Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ p < 5)) ∪
        ((Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p)) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hmem, hp⟩
        by_cases h5 : p < 5
        · exact Or.inl ⟨hmem, hp, h5⟩
        · exact Or.inr ⟨hmem, hp, by omega⟩
      · rintro (⟨hmem, hp, _⟩ | ⟨hmem, hp, _⟩) <;> exact ⟨hmem, hp⟩
    have hdisj : Disjoint ((Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ p < 5))
        ((Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [hsplit_set, Finset.sum_union hdisj]
    have hge5_le : ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p),
          Real.log ((1 - omegaQuad g p)⁻¹) ≤
        (∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p) + 32 / Real.log w := by
      have hterm : ∀ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p),
          Real.log ((1 - omegaQuad g p)⁻¹) ≤ omegaQuad g p + 8 / ((p : ℝ) ^ 2) := by
        intro p hp
        have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2.2
        have hω0 := omegaQuad_nonneg g p
        have hω2 : omegaQuad g p ≤ 2 / (p : ℝ) := omegaQuad_le_two_div g p
        have hω_half : omegaQuad g p ≤ 1 / 2 := hω2.trans (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          linarith)
        rw [Real.log_inv]
        have h1 := hlog1m (omegaQuad g p) hω0 hω_half
        have hsq : (omegaQuad g p) ^ 2 ≤ (2 / (p : ℝ)) ^ 2 := pow_le_pow_left₀ hω0 hω2 2
        have h2sq : 2 * (2 / (p : ℝ)) ^ 2 = 8 / ((p : ℝ) ^ 2) := by ring
        linarith
      calc ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p),
            Real.log ((1 - omegaQuad g p)⁻¹)
          ≤ ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p),
              (omegaQuad g p + 8 / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm
        _ = (∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p), omegaQuad g p) +
            8 * ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p), (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p) +
            8 * (4 / (⌈w⌉₊ : ℝ)) := by
            refine add_le_add
              (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
                rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩) (fun p _ _ => omegaQuad_nonneg g p))
              (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            have hcw2 : 2 ≤ ⌈w⌉₊ := by
              have : (2 : ℝ) ≤ (⌈w⌉₊ : ℝ) := hw.trans (Nat.le_ceil w)
              exact_mod_cast this
            calc ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p), (1 : ℝ) / ((p : ℝ) ^ 2)
                ≤ ∑ n ∈ Finset.Ico ⌈w⌉₊ ⌈z⌉₊, (1 : ℝ) / ((n : ℝ) ^ 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
              _ ≤ 4 / (⌈w⌉₊ : ℝ) := hsq_tail ⌈w⌉₊ ⌈z⌉₊ hcw2 (Nat.ceil_mono hwz)
        _ ≤ (∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p) + 32 / Real.log w := by
            have hlogw_le_cw : Real.log w ≤ (⌈w⌉₊ : ℝ) :=
              (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith [Nat.le_ceil w])
            have hdiv : 8 * (4 / (⌈w⌉₊ : ℝ)) ≤ 32 / Real.log w := by
              have : 8 * (4 / (⌈w⌉₊ : ℝ)) = 32 / (⌈w⌉₊ : ℝ) := by ring
              rw [this]; exact div_le_div_of_nonneg_left (by norm_num) hlogw_pos hlogw_le_cw
            linarith
    have hlt5_le : ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ p < 5),
          Real.log ((1 - omegaQuad g p)⁻¹) ≤ 3 * Real.log C_small / Real.log w := by
      by_cases hw5 : 5 ≤ w
      · have hemp : (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ p < 5) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
          rintro ⟨⟨h1, _⟩, _, h2⟩
          have h5le : 5 ≤ ⌈w⌉₊ := by
            have : (5 : ℝ) ≤ (⌈w⌉₊ : ℝ) := hw5.trans (Nat.le_ceil w); exact_mod_cast this
          omega
        rw [hemp, Finset.sum_empty]
        exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hC_small_pos)) hlogw_pos.le
      · push Not at hw5
        have hsub : (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ p < 5) ⊆
            (Finset.range 5).filter Nat.Prime := by
          intro p hp
          obtain ⟨_, hp_prime, hp5⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp5, hp_prime⟩
        have hsum_le : ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ p < 5),
              Real.log ((1 - omegaQuad g p)⁻¹) ≤ Real.log C_small := by
          have h1 : ∑ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p => p.Prime ∧ p < 5),
                Real.log ((1 - omegaQuad g p)⁻¹) ≤
              ∑ p ∈ (Finset.range 5).filter Nat.Prime, Real.log ((1 - omegaQuad g p)⁻¹) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ?_
            exact Real.log_nonneg (one_le_inv₀ (sub_pos.mpr (omegaQuad_lt_one g p)) |>.mpr
              (by linarith [omegaQuad_nonneg g p]))
          have hlog_eq : ∑ p ∈ (Finset.range 5).filter Nat.Prime, Real.log ((1 - omegaQuad g p)⁻¹) =
              Real.log (∏ p ∈ (Finset.range 5).filter Nat.Prime, (1 - omegaQuad g p)⁻¹) :=
            (Real.log_prod (fun p _ => (inv_pos.mpr (sub_pos.mpr (omegaQuad_lt_one g p))).ne')).symm
          rw [hlog_eq] at h1
          have hle_C : ∏ p ∈ (Finset.range 5).filter Nat.Prime, (1 - omegaQuad g p)⁻¹ ≤ C_small := by
            show _ ≤ (∏ p ∈ (Finset.range 5).filter Nat.Prime, (1 - omegaQuad g p)⁻¹) + 1
            linarith
          exact h1.trans (Real.log_le_log (Finset.prod_pos fun p _ => inv_pos.mpr (sub_pos.mpr (omegaQuad_lt_one g p)))
            hle_C)
        have hlogw_le3 : Real.log w ≤ 3 := by
          have h5 : w ≤ 5 := hw5.le
          have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < w / 2)
          have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          have hlogw : Real.log w = Real.log (w / 2) + Real.log 2 := by
            rw [← Real.log_mul (by linarith) (by norm_num)]; ring_nf
          linarith
        have hle_div : Real.log C_small ≤ 3 * Real.log C_small / Real.log w := by
          rw [le_div_iff₀ hlogw_pos]
          have hlogC_nn : 0 ≤ Real.log C_small := Real.log_nonneg hC_small_pos
          nlinarith
        exact hsum_le.trans hle_div
    have hm := (abs_le.mp (hmert w z hw hwz)).2
    dsimp only [K0]
    have : Cm / Real.log w + 32 / Real.log w + 3 * Real.log C_small / Real.log w ≤
        (Cm + 32 + 3 * Real.log C_small + 1) / Real.log w := by
      have hrew : Cm / Real.log w + 32 / Real.log w + 3 * Real.log C_small / Real.log w =
          (Cm + 32 + 3 * Real.log C_small) / Real.log w := by ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) hlogw_pos.le
    linarith
  -- Exponentiate: exp(log(log z / log w) + K0 / log w) ≤ (log z / log w) * (1 + L_g / log w)
  have hexp : ∏ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p)⁻¹ ≤
      (Real.log z / Real.log w) * Real.exp (K0 / Real.log w) := by
    calc ∏ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p)⁻¹
        = Real.exp (Real.log (∏ p ∈ (Finset.Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - omegaQuad g p)⁻¹)) :=
          (Real.exp_log hprod_pos).symm
      _ ≤ Real.exp (Real.log (Real.log z / Real.log w) + K0 / Real.log w) := Real.exp_le_exp.mpr hlog_prod
      _ = Real.exp (Real.log (Real.log z / Real.log w)) * Real.exp (K0 / Real.log w) := Real.exp_add _ _
      _ = (Real.log z / Real.log w) * Real.exp (K0 / Real.log w) := by
          rw [Real.exp_log (div_pos hlogz_pos hlogw_pos)]
  -- For 0 ≤ t ≤ 2 * K0: exp t ≤ 1 + exp(2*K0) * t
  have hlogw_ge_half : (1 / 2 : ℝ) ≤ Real.log w := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h; exact h.trans (Real.log_le_log (by norm_num) hw)
  have ht_le : K0 / Real.log w ≤ 2 * K0 := by
    rw [div_le_iff₀ hlogw_pos]; nlinarith
  have hexp_lin : Real.exp (K0 / Real.log w) ≤ 1 + L_g / Real.log w := by
    have ht_pos : 0 < K0 / Real.log w := div_pos (by linarith) hlogw_pos
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp ht_pos
      Real.continuous_exp.continuousOn (fun x _ => Real.hasDerivAt_exp x)
    rw [Real.exp_zero, sub_zero] at hslope
    have heq : Real.exp (K0 / Real.log w) - 1 = Real.exp c * (K0 / Real.log w) := by
      have hne := hlogw_pos.ne'
      field_simp at hslope ⊢
      linarith
    have hc_le : Real.exp c ≤ Real.exp (2 * K0) := Real.exp_le_exp.mpr (hc.2.le.trans ht_le)
    have h1 : Real.exp c * (K0 / Real.log w) ≤ Real.exp (2 * K0) * (K0 / Real.log w) :=
      mul_le_mul_of_nonneg_right hc_le ht_pos.le
    dsimp only [L_g]
    have h2 : Real.exp (2 * K0) * (K0 / Real.log w) ≤ (Real.exp (2 * K0) * K0 + 1) / Real.log w := by
      have : Real.exp (2 * K0) * (K0 / Real.log w) = Real.exp (2 * K0) * K0 / Real.log w := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) hlogw_pos.le
    linarith
  exact hexp.trans (mul_le_mul_of_nonneg_left hexp_lin (div_nonneg hlogz_pos.le hlogw_pos.le))

/-- Lower bound `c_g / log z ≤ VQuad g z` for all `z ≥ 2` (immediate from `quad_mertens_V_ratio`
with `w = 2`). -/
theorem quad_mertens_V_lower (g : QuadPoly) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 2 ≤ z → c / Real.log z ≤ VQuad g z := by
  obtain ⟨L_g, hLg, hrat⟩ := quad_mertens_V_ratio g
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV2 : 0 < VQuad g 2 := VQuad_pos g 2
  let c : ℝ := VQuad g 2 * Real.log 2 / (1 + L_g / Real.log 2)
  refine ⟨c, by positivity, ?_⟩
  intro z hz
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hVz : 0 < VQuad g z := VQuad_pos g z
  have h1 := hrat 2 z le_rfl hz
  rw [div_le_iff₀ hVz] at h1
  dsimp only [c]
  rw [div_le_iff₀ hlogz]
  have hden : 0 < 1 + L_g / Real.log 2 := by positivity
  rw [div_le_iff₀ hden]
  have h1' : VQuad g 2 * Real.log 2 ≤ VQuad g z * (Real.log z * (1 + L_g / Real.log 2)) := by
    have := mul_le_mul_of_nonneg_right h1 hlog2.le
    have hmul : (Real.log z / Real.log 2 * (1 + L_g / Real.log 2) * VQuad g z) * Real.log 2 =
        VQuad g z * (Real.log z * (1 + L_g / Real.log 2)) := by field_simp
    linarith
  linarith

end Iwaniec1978
