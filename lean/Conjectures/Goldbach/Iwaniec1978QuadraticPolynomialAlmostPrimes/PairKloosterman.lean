import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadArith
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadForms
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.LinearFraction

/-!
# Pair Kloosterman Sums, 4-Way CRT Splitting, and Interval-Abel Bounds

This module builds the core exponential-sum engine for the bilinear dispersion
estimate:
1. Smooth / coprime splitting `smoothPart s n * coprimePart s n = s`,
2. Strong quadratic-root phase decomposition valid modulo `s * n` even when
   `gcd(s, n) > 1`, yielding a purely `r`-periodic arithmetic phase `arithPhase`,
3. 4-way CRT factorization of the complete pair Fourier transform modulo
   `q = s * lcm(n₁, n₂) = s_pure * u₁ * u₂ * q_shared` with Weil bounds on
   `s_pure`, `u₁`, `u₂` and a trivial bound on `q_shared`,
4. Splitting `{r ∈ [-R, R] : M_lo < Q₀(r, s) ≤ M_hi}` into at most 2 intervals
   and combining `incomplete_periodic_sum_fourier_bound` with
   `abel_summation_Icc_bound`.
-/

noncomputable section

open Finset Complex Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- The `n`-smooth part of `s`: product of `p ^ v_p(s)` over primes `p ∣ s` that also divide `n`. -/
def smoothPart (s n : ℕ) : ℕ :=
  ∏ p ∈ s.primeFactors.filter (fun p => p ∣ n), p ^ s.factorization p

/-- The part of `s` coprime to `n`: product of `p ^ v_p(s)` over primes `p ∣ s` not dividing `n`. -/
def coprimePart (s n : ℕ) : ℕ :=
  ∏ p ∈ s.primeFactors.filter (fun p => ¬ p ∣ n), p ^ s.factorization p

lemma smoothPart_pos (s n : ℕ) : 0 < smoothPart s n := by
  unfold smoothPart
  refine Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma coprimePart_pos (s n : ℕ) : 0 < coprimePart s n := by
  unfold coprimePart
  refine Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma smoothPart_mul_coprimePart {s : ℕ} (hs : 0 < s) (n : ℕ) :
    smoothPart s n * coprimePart s n = s := by
  unfold smoothPart coprimePart
  rw [← Finset.prod_union]
  · have hunion : s.primeFactors.filter (fun p => p ∣ n) ∪
        s.primeFactors.filter (fun p => ¬ p ∣ n) = s.primeFactors := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hunion]
    exact (Nat.prod_primeFactors_pow_factorization hs.ne').symm
  · rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

lemma smoothPart_dvd {s : ℕ} (hs : 0 < s) (n : ℕ) : smoothPart s n ∣ s :=
  ⟨coprimePart s n, (smoothPart_mul_coprimePart hs n).symm⟩

lemma coprimePart_dvd {s : ℕ} (hs : 0 < s) (n : ℕ) : coprimePart s n ∣ s :=
  ⟨smoothPart s n, by rw [mul_comm]; exact (smoothPart_mul_coprimePart hs n).symm⟩

private lemma prime_dvd_finset_prod {α : Type*} {p : ℕ} (hp : p.Prime) (S : Finset α) (f : α → ℕ)
    (hdiv : p ∣ ∏ x ∈ S, f x) : ∃ x ∈ S, p ∣ f x := by
  induction S using Finset.induction_on with
  | empty => simp at hdiv; exact absurd hdiv hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdiv
    rcases hp.dvd_mul.mp hdiv with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨x, hx, hpx⟩
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

lemma prime_dvd_smoothPart {s n p : ℕ} (hp : p.Prime) (hdiv : p ∣ smoothPart s n) :
    p ∣ s ∧ p ∣ n := by
  unfold smoothPart at hdiv
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp _ _ hdiv
  have hq_mem := Finset.mem_filter.mp hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hpdvdq : p ∣ q := hp.dvd_of_dvd_pow hpq
  have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpdvdq
  subst hp_eq_q
  exact ⟨Nat.dvd_of_mem_primeFactors hq_mem.1, hq_mem.2⟩

lemma prime_dvd_coprimePart {s n p : ℕ} (hp : p.Prime) (hdiv : p ∣ coprimePart s n) :
    p ∣ s ∧ ¬ p ∣ n := by
  unfold coprimePart at hdiv
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp _ _ hdiv
  have hq_mem := Finset.mem_filter.mp hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hpdvdq : p ∣ q := hp.dvd_of_dvd_pow hpq
  have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpdvdq
  subst hp_eq_q
  exact ⟨Nat.dvd_of_mem_primeFactors hq_mem.1, hq_mem.2⟩

lemma coprimePart_coprime (s n : ℕ) : Nat.Coprime (coprimePart s n) n := by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have h1 := prime_dvd_coprimePart hp (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
  exact h1.2 (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))

lemma coprimePart_coprime_smoothPart (s n : ℕ) :
    Nat.Coprime (coprimePart s n) (smoothPart s n) := by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have h1 := prime_dvd_coprimePart hp (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
  have h2 := prime_dvd_smoothPart hp (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
  exact h1.2 h2.2

lemma coprime_of_prime_dvd_imp {a b c : ℕ} (hcop : Nat.Coprime b c)
    (himp : ∀ p, p.Prime → p ∣ a → p ∣ b) : Nat.Coprime a c := by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpc : p ∣ c := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hpb : p ∣ b := himp p hp hpa
  have hpg : p ∣ Nat.gcd b c := Nat.dvd_gcd hpb hpc
  rw [hcop.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

lemma coprime_smoothPart_mul_of_coprime {s n c : ℕ} (hcop : Nat.Coprime n c) :
    Nat.Coprime (smoothPart s n * n) c := by
  refine coprime_of_prime_dvd_imp hcop fun p hp hdiv => ?_
  rcases hp.dvd_mul.mp hdiv with h1 | h2
  · exact (prime_dvd_smoothPart hp h1).2
  · exact h2

lemma squarefree_coprimePart {s : ℕ} (hs : Squarefree s) (n : ℕ) :
    Squarefree (coprimePart s n) := by
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs.ne_zero
  exact hs.squarefree_of_dvd (coprimePart_dvd hs_pos n)

lemma squarefree_smoothPart {s : ℕ} (hs : Squarefree s) (n : ℕ) :
    Squarefree (smoothPart s n) := by
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs.ne_zero
  exact hs.squarefree_of_dvd (smoothPart_dvd hs_pos n)

/-- Purely `r`-periodic arithmetic phase modulo `s * n` arising from `quad_root_phase_decomp_strong`. -/
def arithPhase (Q₀ : BinQuad) (s n : ℕ) (B_n r h : ℤ) : ℂ :=
  let s_a := coprimePart s n
  let s_b := smoothPart s n
  let v₁ := invMod s_a ((s_b * n : ℕ) : ℤ)
  let v₂ := invMod (s_b * n) (s_a : ℤ)
  e (((h * v₁ * invMod s_a r : ℤ) : ℝ) / (s_a : ℝ)) *
    e (((h * (2 * Q₀.a) * v₂ * invMod (s_b * n) (2 * Q₀.a * r + (Q₀.b - B_n) * (s : ℤ)) : ℤ) : ℝ) /
      ((s_b * n : ℕ) : ℝ))

lemma norm_arithPhase (Q₀ : BinQuad) (s n : ℕ) (B_n r h : ℤ) :
    ‖arithPhase Q₀ s n B_n r h‖ = 1 := by
  unfold arithPhase
  rw [norm_mul, norm_e, norm_e, mul_one]

lemma arithPhase_eq_of_modEq {Q₀ : BinQuad} {s n : ℕ} (hs : 0 < s) (hn : 0 < n)
    (B_n h : ℤ) {r₁ r₂ : ℤ} (hmod : r₁ ≡ r₂ [ZMOD ((s * n : ℕ) : ℤ)]) :
    arithPhase Q₀ s n B_n r₁ h = arithPhase Q₀ s n B_n r₂ h := by
  unfold arithPhase
  set s_a := coprimePart s n
  set s_b := smoothPart s n
  have hsa_pos : 0 < s_a := coprimePart_pos s n
  have hsbn_pos : 0 < s_b * n := Nat.mul_pos (smoothPart_pos s n) hn
  have hfac : s_a * (s_b * n) = s * n := by
    calc s_a * (s_b * n) = (s_b * s_a) * n := by ring
      _ = s * n := by rw [smoothPart_mul_coprimePart hs n]
  have hmod_sa : r₁ ≡ r₂ [ZMOD (s_a : ℤ)] := by
    refine hmod.of_dvd ?_
    rw [← hfac]; push_cast; exact dvd_mul_right _ _
  have hmod_sbn : r₁ ≡ r₂ [ZMOD ((s_b * n : ℕ) : ℤ)] := by
    refine hmod.of_dvd ?_
    rw [← hfac]; push_cast; exact dvd_mul_left _ _
  have hinv1 : invMod s_a r₁ = invMod s_a r₂ := invMod_eq_of_modEq hmod_sa
  have hinv2 : invMod (s_b * n) (2 * Q₀.a * r₁ + (Q₀.b - B_n) * (s : ℤ)) =
      invMod (s_b * n) (2 * Q₀.a * r₂ + (Q₀.b - B_n) * (s : ℤ)) :=
    invMod_eq_of_modEq ((hmod_sbn.mul_left (2 * Q₀.a)).add_right _)
  dsimp only
  rw [hinv1, hinv2]

/-- Strong quadratic-root phase identity: extends `quad_root_phase_decomp` to the full modulus
`s * n = coprimePart s n * (smoothPart s n * n)`, expressing `e(h * ν / (m n))` as the product of
the purely `r`-periodic `arithPhase` and the smooth Archimedean phase. -/
theorem quad_root_phase_decomp_strong (g : QuadPoly) (hb : Even g.b)
    {Q₀ : BinQuad} (hQ₀_disc : Q₀.disc = g.disc)
    {m n ν : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop_mn : Nat.Coprime (g.a * m) n) (hcop_n2a : Nat.Coprime n (2 * Q₀.a.natAbs))
    (hν : ν ∈ g.rootSet (m * n))
    {M : SL2Z} (hs_pos : 0 < M.s)
    (hact_a : (Q₀.act M).a = ((g.a * m : ℕ) : ℤ))
    (hact_b : (Q₀.act M).b = (2 * (g.a : ℤ) * (ν : ℤ) + g.b) % (2 * ((g.a * m : ℕ) : ℤ)))
    (h : ℤ) :
    let m' : ℕ := g.a * m
    let s : ℕ := M.s.natAbs
    let B_n : ℤ := g.rootLift n (ν % n)
    e ((h : ℝ) * ((ν : ℝ) / ((m * n : ℕ) : ℝ))) =
      arithPhase Q₀ s n B_n M.r h *
        e (-((h : ℝ) * (((2 * Q₀.a * M.r + (Q₀.b + g.b) * M.s : ℤ) : ℝ) /
          (2 * (s : ℝ) * (m' : ℝ) * (n : ℝ))))) := by
  intro m' s B_n
  have hm'_pos : 0 < m' := Nat.mul_pos g.a_pos (by omega)
  have hs_nat_pos : 0 < s := Int.natAbs_pos.mpr hs_pos.ne'
  have hs_eq : (s : ℤ) = M.s := Int.natAbs_of_nonneg hs_pos.le
  set s_a := coprimePart s n
  set s_b := smoothPart s n
  have hsa_pos : 0 < s_a := coprimePart_pos s n
  have hsb_pos : 0 < s_b := smoothPart_pos s n
  have hsbn_pos : 0 < s_b * n := Nat.mul_pos hsb_pos (by omega)
  have hsn_eq : s_a * (s_b * n) = s * n := by
    calc s_a * (s_b * n) = (s_b * s_a) * n := by ring
      _ = s * n := by rw [smoothPart_mul_coprimePart hs_nat_pos n]
  have hcop_sasbn : Nat.Coprime s_a (s_b * n) :=
    (coprimePart_coprime_smoothPart s n).mul_right (coprimePart_coprime s n)
  let Bfull : ℤ := 2 * (g.a : ℤ) * (ν : ℤ) + g.b
  let qk : ℤ := Bfull / (2 * (m' : ℤ))
  have hBfull_eq : Bfull = (Q₀.act M).b + 2 * (m' : ℤ) * qk := by
    have hdiv := Int.mul_ediv_add_emod Bfull (2 * (m' : ℤ))
    rw [hact_b]; dsimp only [Bfull, qk, m'] at hdiv ⊢; linarith
  let T : ℤ := M.δ + M.s * qk
  have hrel := Q₀.act_b_linear_rel M
  rw [hact_a] at hrel
  have h2mT : 2 * (m' : ℤ) * T = M.s * Bfull + (2 * Q₀.a * M.r + Q₀.b * M.s) := by
    dsimp only [T, m']; rw [hBfull_eq]; dsimp only [m']; linear_combination -hrel
  -- Real fraction identity
  have hfrac : (ν : ℝ) / ((m * n : ℕ) : ℝ) =
      (T : ℝ) / ((s * n : ℕ) : ℝ) -
        ((2 * Q₀.a * M.r + (Q₀.b + g.b) * M.s : ℤ) : ℝ) /
          (2 * (s : ℝ) * (m' : ℝ) * (n : ℝ)) := by
    have hmR : (m : ℝ) ≠ 0 := by positivity
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have haR : (g.a : ℝ) ≠ 0 := by have := g.a_pos; positivity
    have hsR : (s : ℝ) ≠ 0 := by positivity
    have h2mTR : 2 * ((g.a : ℝ) * (m : ℝ)) * (T : ℝ) =
        (s : ℝ) * (2 * (g.a : ℝ) * (ν : ℝ) + (g.b : ℝ)) +
          (2 * (Q₀.a : ℝ) * (M.r : ℝ) + (Q₀.b : ℝ) * (s : ℝ)) := by
      rw [← hs_eq] at h2mT
      dsimp only [m', Bfull] at h2mT
      exact_mod_cast h2mT
    have hm'R : (m' : ℝ) = (g.a : ℝ) * (m : ℝ) := by dsimp only [m']; push_cast; rfl
    have hsR_eq : (M.s : ℝ) = (s : ℝ) := by exact_mod_cast hs_eq.symm
    rw [hm'R]; push_cast; rw [hsR_eq]; field_simp; linear_combination -h2mTR
  -- Congruence 1: r * T ≡ 1 [ZMOD s_a]
  have hT_sa : M.r * T ≡ 1 [ZMOD (s_a : ℤ)] := by
    have hT_s : M.r * T ≡ 1 [ZMOD (s : ℤ)] := by
      rw [hs_eq]
      refine Int.modEq_iff_dvd.mpr ⟨-(M.β + M.r * qk), ?_⟩
      dsimp only [T]; linear_combination -M.det_one
    exact hT_s.of_dvd (by exact_mod_cast coprimePart_dvd hs_nat_pos n)
  have hcop_r_sa : Nat.Coprime M.r.natAbs s_a := by
    have hcop_r_s : IsCoprime M.r (s : ℤ) := ⟨M.δ, -M.β, by rw [hs_eq]; linear_combination M.det_one⟩
    have hcop_rs : Nat.Coprime M.r.natAbs s := by
      have := Int.isCoprime_iff_nat_coprime.mp hcop_r_s
      simpa using this
    exact hcop_rs.coprime_dvd_right (coprimePart_dvd hs_nat_pos n)
  have hT_mod_sa : T ≡ invMod s_a M.r [ZMOD (s_a : ℤ)] := by
    have h1 := hT_sa.mul_left (invMod s_a M.r)
    have h2 := (invMod_mul_right_modEq hsa_pos hcop_r_sa).mul_right T
    rw [mul_assoc] at h2
    simpa using h2.symm.trans h1
  -- Congruence 2: (2 a₀ r + (b₀ - B_n) s) * T ≡ 2 a₀ [ZMOD s_b * n]
  have hcop_sbn_2a : Nat.Coprime (s_b * n) (2 * Q₀.a.natAbs) :=
    coprime_smoothPart_mul_of_coprime hcop_n2a
  have hcop_sbn_m' : Nat.Coprime (s_b * n) m' :=
    coprime_smoothPart_mul_of_coprime hcop_mn.symm
  have hcop_4am' : IsCoprime ((s_b * n : ℕ) : ℤ) (4 * Q₀.a * (m' : ℤ)) := by
    have h2 : Nat.Coprime (s_b * n) 2 := (Nat.coprime_mul_iff_right.mp hcop_sbn_2a).1
    have ha : Nat.Coprime (s_b * n) Q₀.a.natAbs := (Nat.coprime_mul_iff_right.mp hcop_sbn_2a).2
    have h4 : Nat.Coprime (s_b * n) 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num]; exact h2.mul_right h2
    have hall : Nat.Coprime (s_b * n) (4 * Q₀.a.natAbs * m') := (h4.mul_right ha).mul_right hcop_sbn_m'
    have habs : (4 * Q₀.a * (m' : ℤ)).natAbs = 4 * Q₀.a.natAbs * m' := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    exact Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast, habs]; exact hall)
  have hBn_cong : Bfull ≡ B_n [ZMOD (2 * (n : ℤ))] := g.rootLift_modEq_factor
  have h2mT_sbn : 2 * (m' : ℤ) * T ≡ 2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s [ZMOD ((s_b * n : ℕ) : ℤ)] := by
    rw [h2mT]
    rcases Int.modEq_iff_dvd.mp hBn_cong with ⟨w, hw⟩
    have hsbdvd : (s_b : ℤ) ∣ M.s := by rw [← hs_eq]; exact_mod_cast smoothPart_dvd hs_nat_pos n
    rcases hsbdvd with ⟨u, hu⟩
    refine Int.modEq_iff_dvd.mpr ⟨2 * u * w, ?_⟩
    push_cast
    linear_combination M.s * hw + (2 * (n : ℤ) * w) * hu
  have hBn_sq : (n : ℤ) ∣ B_n ^ 2 - g.disc := by
    have hν_n : ν % n ∈ g.rootSet n := by
      have hcomm : ν ∈ g.rootSet (n * m) := by rwa [mul_comm]
      exact g.rootLift_mem_rootSet_mod (by omega) hcomm
    exact dvd_trans (dvd_mul_left (n : ℤ) 4) (g.rootLift_sq_sub_disc_dvd hb hν_n)
  have h4am' : 4 * Q₀.a * (m' : ℤ) = (2 * Q₀.a * M.r + Q₀.b * M.s) ^ 2 - g.disc * M.s ^ 2 := by
    have ha_ev : Q₀.eval M.r M.s = (m' : ℤ) := by rw [← Q₀.act_a M, hact_a]
    rw [← ha_ev, ← hQ₀_disc]; unfold BinQuad.eval BinQuad.disc; ring
  have h4am'_mod : 4 * Q₀.a * (m' : ℤ) ≡
      (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) * (2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s)
      [ZMOD ((s_b * n : ℕ) : ℤ)] := by
    rw [h4am']
    rcases hBn_sq with ⟨w, hw⟩
    rcases (by rw [← hs_eq]; exact_mod_cast smoothPart_dvd hs_nat_pos n : (s_b : ℤ) ∣ M.s) with ⟨u, hu⟩
    refine Int.modEq_iff_dvd.mpr ⟨-w * u * M.s, ?_⟩
    push_cast
    linear_combination -M.s ^ 2 * hw - w * M.s * (n : ℤ) * hu
  have hcop_prod : IsCoprime ((s_b * n : ℕ) : ℤ)
      ((2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) * (2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s)) := by
    rcases Int.modEq_iff_dvd.mp h4am'_mod with ⟨w, hw⟩
    have heq : (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) *
        (2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s) = 4 * Q₀.a * (m' : ℤ) + ((s_b * n : ℕ) : ℤ) * w := by
      linarith
    rw [heq]
    rcases hcop_4am' with ⟨u, v, huv⟩
    exact ⟨u - v * w, v, by linear_combination huv⟩
  have hcop_fac1 : IsCoprime ((s_b * n : ℕ) : ℤ) (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) :=
    hcop_prod.of_mul_right_left
  have hcop_fac2 : Nat.Coprime (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ)).natAbs (s_b * n) := by
    rw [hs_eq]
    have h := (Int.isCoprime_iff_nat_coprime.mp hcop_prod.of_mul_right_right.symm)
    rw [Int.natAbs_natCast] at h
    exact h
  have hT_sbn : (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ)) * T ≡ 2 * Q₀.a [ZMOD ((s_b * n : ℕ) : ℤ)] := by
    rw [hs_eq]
    have hstep1 : 4 * Q₀.a * (m' : ℤ) * T ≡
        2 * Q₀.a * (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) [ZMOD ((s_b * n : ℕ) : ℤ)] := by
      have hmul := h2mT_sbn.mul_left (2 * Q₀.a)
      have hL : 2 * Q₀.a * (2 * (m' : ℤ) * T) = 4 * Q₀.a * (m' : ℤ) * T := by ring
      rwa [hL] at hmul
    have hA := (h4am'_mod.symm.mul_right T).trans hstep1
    have hB := Int.modEq_iff_dvd.mp hA
    have hprod_dvd : ((s_b * n : ℕ) : ℤ) ∣
        (2 * Q₀.a * M.r + (Q₀.b + B_n) * M.s) *
          ((2 * Q₀.a * M.r + (Q₀.b - B_n) * M.s) * T - 2 * Q₀.a) := by
      rcases hB with ⟨w, hw⟩; exact ⟨-w, by linear_combination -hw⟩
    exact (Int.modEq_iff_dvd.mpr (hcop_fac1.dvd_of_dvd_mul_left hprod_dvd)).symm
  have hT_mod_sbn : T ≡ (2 * Q₀.a) * invMod (s_b * n) (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ))
      [ZMOD ((s_b * n : ℕ) : ℤ)] := by
    have h1 := hT_sbn.mul_left (invMod (s_b * n) (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ)))
    have h2 := (invMod_mul_right_modEq hsbn_pos hcop_fac2).mul_right T
    rw [mul_assoc] at h2
    have h3 := h2.symm.trans h1
    simpa [mul_comm] using h3
  -- Combine modulo s * n = s_a * (s_b * n) via CRT
  let v₁ : ℤ := invMod s_a ((s_b * n : ℕ) : ℤ)
  let v₂ : ℤ := invMod (s_b * n) (s_a : ℤ)
  have hv₁ : ((s_b * n : ℕ) : ℤ) * v₁ ≡ 1 [ZMOD (s_a : ℤ)] :=
    invMod_mul_modEq hsa_pos (by rw [Int.natAbs_natCast]; exact hcop_sasbn.symm)
  have hv₂ : (s_a : ℤ) * v₂ ≡ 1 [ZMOD ((s_b * n : ℕ) : ℤ)] :=
    invMod_mul_modEq hsbn_pos (by rw [Int.natAbs_natCast]; exact hcop_sasbn)
  set A₁ : ℤ := h * v₁ * invMod s_a M.r
  set A₂ : ℤ := h * (2 * Q₀.a) * v₂ * invMod (s_b * n) (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ))
  have hCRT_mod : h * T ≡ ((s_b * n : ℕ) : ℤ) * A₁ + (s_a : ℤ) * A₂ [ZMOD ((s * n : ℕ) : ℤ)] := by
    have h1 : h * T ≡ ((s_b * n : ℕ) : ℤ) * A₁ + (s_a : ℤ) * A₂ [ZMOD (s_a : ℤ)] := by
      have hm1 : h * T ≡ h * invMod s_a M.r [ZMOD (s_a : ℤ)] := hT_mod_sa.mul_left h
      have hm2 : ((s_b * n : ℕ) : ℤ) * v₁ * (h * invMod s_a M.r) ≡ 1 * (h * invMod s_a M.r) [ZMOD (s_a : ℤ)] :=
        hv₁.mul_right _
      have hm2' : h * invMod s_a M.r ≡ ((s_b * n : ℕ) : ℤ) * v₁ * (h * invMod s_a M.r) [ZMOD (s_a : ℤ)] := by
        simpa [one_mul] using hm2.symm
      have hm0 : (s_a : ℤ) * A₂ ≡ 0 [ZMOD (s_a : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have hcomb := (hm1.trans hm2').add hm0.symm
      have hL : h * T + 0 = h * T := by ring
      have hR : ((s_b * n : ℕ) : ℤ) * v₁ * (h * invMod s_a M.r) + (s_a : ℤ) * A₂ =
          ((s_b * n : ℕ) : ℤ) * A₁ + (s_a : ℤ) * A₂ := by dsimp only [A₁]; ring
      rwa [hL, hR] at hcomb
    have h2 : h * T ≡ ((s_b * n : ℕ) : ℤ) * A₁ + (s_a : ℤ) * A₂ [ZMOD ((s_b * n : ℕ) : ℤ)] := by
      have hm1 : h * T ≡ h * ((2 * Q₀.a) * invMod (s_b * n) (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ)))
          [ZMOD ((s_b * n : ℕ) : ℤ)] := hT_mod_sbn.mul_left h
      have hm2 : (s_a : ℤ) * v₂ * (h * ((2 * Q₀.a) * invMod (s_b * n) (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ)))) ≡
          1 * (h * ((2 * Q₀.a) * invMod (s_b * n) (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ))))
          [ZMOD ((s_b * n : ℕ) : ℤ)] := hv₂.mul_right _
      have hm2' : h * ((2 * Q₀.a) * invMod (s_b * n) (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ))) ≡
          (s_a : ℤ) * v₂ * (h * ((2 * Q₀.a) * invMod (s_b * n) (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ))))
          [ZMOD ((s_b * n : ℕ) : ℤ)] := by
        simpa [one_mul] using hm2.symm
      have hm0 : ((s_b * n : ℕ) : ℤ) * A₁ ≡ 0 [ZMOD ((s_b * n : ℕ) : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have hcomb := hm0.symm.add (hm1.trans hm2')
      have hL : 0 + h * T = h * T := by ring
      have hR : ((s_b * n : ℕ) : ℤ) * A₁ + (s_a : ℤ) * v₂ *
          (h * ((2 * Q₀.a) * invMod (s_b * n) (2 * Q₀.a * M.r + (Q₀.b - B_n) * (s : ℤ)))) =
          ((s_b * n : ℕ) : ℤ) * A₁ + (s_a : ℤ) * A₂ := by dsimp only [A₂]; ring
      rwa [hL, hR] at hcomb
    have hcopZ : IsCoprime (s_a : ℤ) ((s_b * n : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop_sasbn)
    rw [← hsn_eq]; push_cast
    exact Int.modEq_iff_dvd.mpr (hcopZ.mul_dvd (Int.modEq_iff_dvd.mp h1) (Int.modEq_iff_dvd.mp h2))
  -- Assemble exponential equality
  have he_main : e ((h : ℝ) * ((T : ℝ) / ((s * n : ℕ) : ℝ))) = arithPhase Q₀ s n B_n M.r h := by
    have hL : (h : ℝ) * ((T : ℝ) / ((s * n : ℕ) : ℝ)) = ((h * T : ℤ) : ℝ) / ((s * n : ℕ) : ℝ) := by
      push_cast; ring
    rw [hL, e_div_eq_of_modEq (Nat.mul_pos hs_nat_pos (by omega)) hCRT_mod]
    unfold arithPhase
    dsimp only
    rw [← e_add]
    congr 1
    have hsaR : (s_a : ℝ) ≠ 0 := by positivity
    have hsbnR : ((s_b * n : ℕ) : ℝ) ≠ 0 := by positivity
    have hsnR : ((s * n : ℕ) : ℝ) = (s_a : ℝ) * ((s_b * n : ℕ) : ℝ) := by
      rw [← hsn_eq]; push_cast; ring
    rw [hsnR]
    have h1 : (coprimePart s n : ℝ) ≠ 0 := by exact_mod_cast (coprimePart_pos s n).ne'
    have h2 : (smoothPart s n : ℝ) ≠ 0 := by exact_mod_cast (smoothPart_pos s n).ne'
    have h3 : (n : ℝ) ≠ 0 := by positivity
    dsimp only [A₁, A₂, v₁, v₂, s_a, s_b]
    push_cast
    field_simp [h1, h2, h3]
  rw [hfrac, mul_sub, e_sub, he_main]

/-- A squarefree number `d` divides `M` whenever every prime divisor of `d` divides `M`. -/
lemma dvd_of_squarefree_of_prime_dvd {d M : ℕ} (hd : Squarefree d)
    (himp : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ M) : d ∣ M := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1; exact one_dvd M
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    rcases hpd with ⟨e, rfl⟩
    have he_pos : 0 < e := Nat.pos_of_ne_zero (fun h0 => hd_pos.ne' (by rw [h0, mul_zero]))
    have hpe : Nat.Coprime p e := hp.coprime_iff_not_dvd.mpr fun hdiv =>
      hp.not_isUnit (hd p (mul_dvd_mul_left p hdiv))
    have he_lt : e < p * e := by nlinarith [hp.two_le]
    have he_dvd : e ∣ M := ih e he_lt hd.of_mul_right (fun q hq hqe =>
      himp q hq (dvd_trans hqe (dvd_mul_left e p))) he_pos
    exact hpe.mul_dvd_of_dvd_of_dvd (himp p hp (dvd_mul_right p e)) he_dvd

/-- 4-way coprime factorization of `q = s * lcm(n₁, n₂) = s_pure * u₁ * u₂ * q_shared`
for positive `s` and squarefree `n₁, n₂`. -/
structure PairSplit (s n₁ n₂ : ℕ) where
  s_pure : ℕ := coprimePart s (n₁ * n₂)
  s_bad : ℕ := smoothPart s (n₁ * n₂)
  u₁ : ℕ := coprimePart n₁ (s * n₂)
  d₁ : ℕ := smoothPart n₁ (s * n₂)
  u₂ : ℕ := coprimePart n₂ (s * n₁)
  d₂ : ℕ := smoothPart n₂ (s * n₁)
  q_shared : ℕ := smoothPart s (n₁ * n₂) * Nat.lcm (smoothPart n₁ (s * n₂)) (smoothPart n₂ (s * n₁))

lemma prime_dvd_smoothPart_iff {s n p : ℕ} (hs : 0 < s) (hp : p.Prime) :
    p ∣ smoothPart s n ↔ p ∣ s ∧ p ∣ n := by
  constructor
  · exact prime_dvd_smoothPart hp
  · rintro ⟨hps, hpn⟩
    have hmem : p ∈ s.primeFactors.filter (fun q => q ∣ n) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hps, hs.ne'⟩, hpn⟩
    have hfac_pos : 1 ≤ s.factorization p := by
      have hp_supp : p ∈ s.factorization.support := by
        rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hmem).1
      have hne : s.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp_supp
      omega
    have hpow : p ∣ p ^ s.factorization p := dvd_pow_self p (by omega)
    exact dvd_trans hpow (Finset.dvd_prod_of_mem _ hmem)

lemma pair_split_coprime_and_eq {s n₁ n₂ : ℕ} (hs : 0 < s) (hn₁ : Squarefree n₁) (hn₂ : Squarefree n₂) :
    let s_pure := coprimePart s (n₁ * n₂)
    let s_bad := smoothPart s (n₁ * n₂)
    let u₁ := coprimePart n₁ (s * n₂)
    let d₁ := smoothPart n₁ (s * n₂)
    let u₂ := coprimePart n₂ (s * n₁)
    let d₂ := smoothPart n₂ (s * n₁)
    let q_shared := s_bad * Nat.lcm d₁ d₂
    let q := s * Nat.lcm n₁ n₂
    (q = s_pure * u₁ * u₂ * q_shared) ∧
    Nat.Coprime s_pure u₁ ∧ Nat.Coprime s_pure u₂ ∧ Nat.Coprime s_pure q_shared ∧
    Nat.Coprime u₁ u₂ ∧ Nat.Coprime u₁ q_shared ∧ Nat.Coprime u₂ q_shared ∧
    (q_shared ∣ s_bad ^ 2 * Nat.gcd n₁ n₂) ∧
    (q * q_shared ≤ s_pure * s_bad ^ 3 * (n₁ * n₂)) := by
  intro s_pure s_bad u₁ d₁ u₂ d₂ q_shared q
  have hn₁_pos : 0 < n₁ := Nat.pos_of_ne_zero hn₁.ne_zero
  have hn₂_pos : 0 < n₂ := Nat.pos_of_ne_zero hn₂.ne_zero
  have hsp_cop_n12 : Nat.Coprime s_pure (n₁ * n₂) := coprimePart_coprime s (n₁ * n₂)
  have hsp_cop_n1 : Nat.Coprime s_pure n₁ := (Nat.coprime_mul_iff_right.mp hsp_cop_n12).1
  have hsp_cop_n2 : Nat.Coprime s_pure n₂ := (Nat.coprime_mul_iff_right.mp hsp_cop_n12).2
  have hsp_cop_u1 : Nat.Coprime s_pure u₁ := hsp_cop_n1.coprime_dvd_right (coprimePart_dvd hn₁_pos _)
  have hsp_cop_u2 : Nat.Coprime s_pure u₂ := hsp_cop_n2.coprime_dvd_right (coprimePart_dvd hn₂_pos _)
  have hsp_cop_sb : Nat.Coprime s_pure s_bad := coprimePart_coprime_smoothPart s (n₁ * n₂)
  have hsp_cop_d1 : Nat.Coprime s_pure d₁ := hsp_cop_n1.coprime_dvd_right (smoothPart_dvd hn₁_pos _)
  have hsp_cop_d2 : Nat.Coprime s_pure d₂ := hsp_cop_n2.coprime_dvd_right (smoothPart_dvd hn₂_pos _)
  have hsp_cop_lcm : Nat.Coprime s_pure (Nat.lcm d₁ d₂) := by
    refine coprime_of_prime_dvd_imp (hsp_cop_d1.mul_right hsp_cop_d2).symm (fun p hp hdiv => ?_) |>.symm
    have hdiv_prod : p ∣ d₁ * d₂ := dvd_trans hdiv (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    exact hdiv_prod
  have hsp_cop_qs : Nat.Coprime s_pure q_shared := hsp_cop_sb.mul_right hsp_cop_lcm
  have hu1_cop_sn2 : Nat.Coprime u₁ (s * n₂) := coprimePart_coprime n₁ (s * n₂)
  have hu1_cop_s : Nat.Coprime u₁ s := (Nat.coprime_mul_iff_right.mp hu1_cop_sn2).1
  have hu1_cop_n2 : Nat.Coprime u₁ n₂ := (Nat.coprime_mul_iff_right.mp hu1_cop_sn2).2
  have hu1_cop_u2 : Nat.Coprime u₁ u₂ := hu1_cop_n2.coprime_dvd_right (coprimePart_dvd hn₂_pos _)
  have hu1_cop_d1 : Nat.Coprime u₁ d₁ := coprimePart_coprime_smoothPart n₁ (s * n₂)
  have hu1_cop_d2 : Nat.Coprime u₁ d₂ := hu1_cop_n2.coprime_dvd_right (smoothPart_dvd hn₂_pos _)
  have hu1_cop_sb : Nat.Coprime u₁ s_bad := hu1_cop_s.coprime_dvd_right (smoothPart_dvd hs _)
  have hu1_cop_lcm : Nat.Coprime u₁ (Nat.lcm d₁ d₂) := by
    refine coprime_of_prime_dvd_imp (hu1_cop_d1.mul_right hu1_cop_d2).symm (fun p hp hdiv => ?_) |>.symm
    exact dvd_trans hdiv (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hu1_cop_qs : Nat.Coprime u₁ q_shared := hu1_cop_sb.mul_right hu1_cop_lcm
  have hu2_cop_sn1 : Nat.Coprime u₂ (s * n₁) := coprimePart_coprime n₂ (s * n₁)
  have hu2_cop_s : Nat.Coprime u₂ s := (Nat.coprime_mul_iff_right.mp hu2_cop_sn1).1
  have hu2_cop_n1 : Nat.Coprime u₂ n₁ := (Nat.coprime_mul_iff_right.mp hu2_cop_sn1).2
  have hu2_cop_d1 : Nat.Coprime u₂ d₁ := hu2_cop_n1.coprime_dvd_right (smoothPart_dvd hn₁_pos _)
  have hu2_cop_d2 : Nat.Coprime u₂ d₂ := coprimePart_coprime_smoothPart n₂ (s * n₁)
  have hu2_cop_sb : Nat.Coprime u₂ s_bad := hu2_cop_s.coprime_dvd_right (smoothPart_dvd hs _)
  have hu2_cop_lcm : Nat.Coprime u₂ (Nat.lcm d₁ d₂) := by
    refine coprime_of_prime_dvd_imp (hu2_cop_d1.mul_right hu2_cop_d2).symm (fun p hp hdiv => ?_) |>.symm
    exact dvd_trans hdiv (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hu2_cop_qs : Nat.Coprime u₂ q_shared := hu2_cop_sb.mul_right hu2_cop_lcm
  have hlcm_eq : Nat.lcm n₁ n₂ = u₁ * u₂ * Nat.lcm d₁ d₂ := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.lcm_dvd ?_ ?_
      · rw [← smoothPart_mul_coprimePart hn₁_pos (s * n₂)]
        have h1 : d₁ ∣ Nat.lcm d₁ d₂ := Nat.dvd_lcm_left d₁ d₂
        rcases h1 with ⟨k, hk⟩
        exact ⟨u₂ * k, by dsimp only [d₁, u₁]; rw [hk]; ring⟩
      · rw [← smoothPart_mul_coprimePart hn₂_pos (s * n₁)]
        have h2 : d₂ ∣ Nat.lcm d₁ d₂ := Nat.dvd_lcm_right d₁ d₂
        rcases h2 with ⟨k, hk⟩
        exact ⟨u₁ * k, by dsimp only [d₂, u₂]; rw [hk]; ring⟩
    · have h1 : u₁ ∣ Nat.lcm n₁ n₂ := dvd_trans (coprimePart_dvd hn₁_pos _) (Nat.dvd_lcm_left n₁ n₂)
      have h2 : u₂ ∣ Nat.lcm n₁ n₂ := dvd_trans (coprimePart_dvd hn₂_pos _) (Nat.dvd_lcm_right n₁ n₂)
      have h3 : Nat.lcm d₁ d₂ ∣ Nat.lcm n₁ n₂ :=
        Nat.lcm_dvd (dvd_trans (smoothPart_dvd hn₁_pos _) (Nat.dvd_lcm_left n₁ n₂))
          (dvd_trans (smoothPart_dvd hn₂_pos _) (Nat.dvd_lcm_right n₁ n₂))
      have h12 : u₁ * u₂ ∣ Nat.lcm n₁ n₂ := hu1_cop_u2.mul_dvd_of_dvd_of_dvd h1 h2
      exact (hu1_cop_lcm.mul_left hu2_cop_lcm).mul_dvd_of_dvd_of_dvd h12 h3
  have hq_eq : q = s_pure * u₁ * u₂ * q_shared := by
    dsimp only [q, q_shared]
    rw [hlcm_eq, ← smoothPart_mul_coprimePart hs (n₁ * n₂)]
    dsimp only [s_pure, s_bad]; ring
  have hd1_dvd : d₁ ∣ Nat.gcd n₁ n₂ * s_bad := by
    refine dvd_of_squarefree_of_prime_dvd (squarefree_smoothPart hn₁ _) fun p hp hpd => ?_
    have ⟨hpn1, hpsn2⟩ := prime_dvd_smoothPart hp hpd
    rcases hp.dvd_mul.mp hpsn2 with hps | hpn2
    · exact dvd_trans ((prime_dvd_smoothPart_iff hs hp).mpr ⟨hps, dvd_mul_of_dvd_left hpn1 n₂⟩)
        (dvd_mul_left s_bad _)
    · exact dvd_trans (Nat.dvd_gcd hpn1 hpn2) (dvd_mul_right _ s_bad)
  have hd2_dvd : d₂ ∣ Nat.gcd n₁ n₂ * s_bad := by
    refine dvd_of_squarefree_of_prime_dvd (squarefree_smoothPart hn₂ _) fun p hp hpd => ?_
    have ⟨hpn2, hpsn1⟩ := prime_dvd_smoothPart hp hpd
    rcases hp.dvd_mul.mp hpsn1 with hps | hpn1
    · exact dvd_trans ((prime_dvd_smoothPart_iff hs hp).mpr ⟨hps, dvd_mul_of_dvd_right hpn2 n₁⟩)
        (dvd_mul_left s_bad _)
    · exact dvd_trans (Nat.dvd_gcd hpn1 hpn2) (dvd_mul_right _ s_bad)
  have hlcm_d_dvd : Nat.lcm d₁ d₂ ∣ Nat.gcd n₁ n₂ * s_bad := Nat.lcm_dvd hd1_dvd hd2_dvd
  have hqs_dvd : q_shared ∣ s_bad ^ 2 * Nat.gcd n₁ n₂ := by
    rcases hlcm_d_dvd with ⟨k, hk⟩
    exact ⟨k, by dsimp only [q_shared]; rw [mul_assoc, ← hk]; ring⟩
  have hqs_le : q_shared ≤ s_bad ^ 2 * Nat.gcd n₁ n₂ :=
    Nat.le_of_dvd (Nat.mul_pos (pow_pos (smoothPart_pos _ _) 2) (Nat.gcd_pos_of_pos_left _ hn₁_pos)) hqs_dvd
  have hqqs_le : q * q_shared ≤ s_pure * s_bad ^ 3 * (n₁ * n₂) := by
    have hs_eq : s = s_bad * s_pure := (smoothPart_mul_coprimePart hs (n₁ * n₂)).symm
    have hlg : Nat.lcm n₁ n₂ * Nat.gcd n₁ n₂ = n₁ * n₂ := by
      rw [mul_comm]; exact Nat.gcd_mul_lcm n₁ n₂
    calc q * q_shared ≤ q * (s_bad ^ 2 * Nat.gcd n₁ n₂) := Nat.mul_le_mul_left q hqs_le
      _ = s_pure * s_bad ^ 3 * (Nat.lcm n₁ n₂ * Nat.gcd n₁ n₂) := by
          dsimp only [q]; rw [hs_eq]; ring
      _ = s_pure * s_bad ^ 3 * (n₁ * n₂) := by rw [hlg]
  exact ⟨hq_eq, hsp_cop_u1, hsp_cop_u2, hsp_cop_qs, hu1_cop_u2, hu1_cop_qs, hu2_cop_qs,
    hqs_dvd, hqqs_le⟩

/-- Elementary CRT splitting of an additive character `e(X / (a * b))` for coprime `a, b > 0`. -/
lemma e_div_mul_crt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (X : ℤ) :
    e ((X : ℝ) / ((a * b : ℕ) : ℝ)) =
      e (((X * invMod a (b : ℤ) : ℤ) : ℝ) / (a : ℝ)) *
      e (((X * invMod b (a : ℤ) : ℤ) : ℝ) / (b : ℝ)) := by
  have h1 : (b : ℤ) * invMod a (b : ℤ) ≡ 1 [ZMOD (a : ℤ)] :=
    invMod_mul_modEq ha (by simpa using hcop.symm)
  have h2 : (a : ℤ) * invMod b (a : ℤ) ≡ 1 [ZMOD (b : ℤ)] :=
    invMod_mul_modEq hb (by simpa using hcop)
  have hbez : (b : ℤ) * invMod a (b : ℤ) + (a : ℤ) * invMod b (a : ℤ) ≡ 1 [ZMOD ((a * b : ℕ) : ℤ)] := by
    have ha_mod : (b : ℤ) * invMod a (b : ℤ) + (a : ℤ) * invMod b (a : ℤ) ≡ 1 [ZMOD (a : ℤ)] := by
      have h0 : (a : ℤ) * invMod b (a : ℤ) ≡ 0 [ZMOD (a : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using h1.add h0
    have hb_mod : (b : ℤ) * invMod a (b : ℤ) + (a : ℤ) * invMod b (a : ℤ) ≡ 1 [ZMOD (b : ℤ)] := by
      have h0 : (b : ℤ) * invMod a (b : ℤ) ≡ 0 [ZMOD (b : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using h0.add h2
    have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
    push_cast
    exact Int.modEq_iff_dvd.mpr (hcopZ.mul_dvd (Int.modEq_iff_dvd.mp ha_mod) (Int.modEq_iff_dvd.mp hb_mod))
  have hX : X ≡ (b : ℤ) * (X * invMod a (b : ℤ)) + (a : ℤ) * (X * invMod b (a : ℤ)) [ZMOD ((a * b : ℕ) : ℤ)] := by
    have hmul := (hbez.mul_left X).symm
    have hR : X * ((b : ℤ) * invMod a (b : ℤ) + (a : ℤ) * invMod b (a : ℤ)) =
        (b : ℤ) * (X * invMod a (b : ℤ)) + (a : ℤ) * (X * invMod b (a : ℤ)) := by ring
    simpa [hR] using hmul
  rw [e_div_eq_of_modEq (Nat.mul_pos ha hb) hX, ← e_add]
  congr 1
  have haR : (a : ℝ) ≠ 0 := by positivity
  have hbR : (b : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

lemma invMod_eq_of_dvd_modEq {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (hdq : d ∣ q) {x : ℤ}
    (hcop : Nat.Coprime x.natAbs q) :
    invMod q x ≡ invMod d x [ZMOD (d : ℤ)] := by
  have hcop_d : Nat.Coprime x.natAbs d := hcop.coprime_dvd_right hdq
  have h1 : x * invMod q x ≡ 1 [ZMOD (d : ℤ)] :=
    (invMod_mul_modEq hq hcop).of_dvd (by exact_mod_cast hdq)
  have h2 := h1.mul_left (invMod d x)
  have h3 := (invMod_mul_right_modEq hd hcop_d).mul_right (invMod q x)
  rw [mul_assoc] at h3
  simpa using h3.symm.trans h2

lemma invMod_mul_invMod_modEq {q : ℕ} (hq : 0 < q) {x y : ℤ}
    (hx : Nat.Coprime x.natAbs q) (hy : Nat.Coprime y.natAbs q) :
    invMod q x * invMod q y ≡ invMod q (x * y) [ZMOD (q : ℤ)] := by
  have hxy : Nat.Coprime (x * y).natAbs q := by rw [Int.natAbs_mul]; exact hx.mul_left hy
  have h1 : (x * y) * (invMod q x * invMod q y) ≡ 1 [ZMOD (q : ℤ)] := by
    have hrew : (x * y) * (invMod q x * invMod q y) = (x * invMod q x) * (y * invMod q y) := by ring
    rw [hrew]
    simpa using (invMod_mul_modEq hq hx).mul (invMod_mul_modEq hq hy)
  have h2 := h1.mul_left (invMod q (x * y))
  have h3 := (invMod_mul_right_modEq hq hxy).mul_right (invMod q x * invMod q y)
  rw [mul_assoc] at h3
  simpa using h3.symm.trans h2

set_option maxHeartbeats 800000 in
/-- Factor `arithPhase Q₀ s n₁ B₁ r h₁` into its `s_pure`-component, `u₁`-component, and a
unit-modulus `q_shared`-periodic residual function `G₁(r)`. -/
lemma arithPhase_factor_crt (Q₀ : BinQuad) {s n₁ n₂ : ℕ} (hs : 0 < s)
    (hn₁ : Squarefree n₁) (hn₂ : Squarefree n₂) (B₁ h₁ : ℤ) :
    let s_pure := coprimePart s (n₁ * n₂)
    let s_bad := smoothPart s (n₁ * n₂)
    let u₁ := coprimePart n₁ (s * n₂)
    let d₁ := smoothPart n₁ (s * n₂)
    let d₂ := smoothPart n₂ (s * n₁)
    let q_shared := s_bad * Nat.lcm d₁ d₂
    ∃ G₁ : ℤ → ℂ,
      (∀ r : ℤ, ‖G₁ r‖ = 1) ∧
      (∀ r₁ r₂ : ℤ, r₁ ≡ r₂ [ZMOD (q_shared : ℤ)] → G₁ r₁ = G₁ r₂) ∧
      (∀ r : ℤ, Nat.Coprime r.natAbs s →
        Nat.Coprime (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)).natAbs n₁ →
        arithPhase Q₀ s n₁ B₁ r h₁ =
          e (((h₁ * invMod s_pure ((s_bad * n₁ : ℕ) : ℤ) * invMod s_pure r : ℤ) : ℝ) / (s_pure : ℝ)) *
          e (((h₁ * (2 * Q₀.a) * invMod u₁ ((s * d₁ : ℕ) : ℤ) *
              invMod u₁ (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) : ℤ) : ℝ) / (u₁ : ℝ)) *
          G₁ r) := by
  intro s_pure s_bad u₁ d₁ d₂ q_shared
  have hn₁_pos : 0 < n₁ := Nat.pos_of_ne_zero hn₁.ne_zero
  have hn₂_pos : 0 < n₂ := Nat.pos_of_ne_zero hn₂.ne_zero
  set s_a := coprimePart s n₁
  set s_b := smoothPart s n₁
  have hsa_pos : 0 < s_a := coprimePart_pos s n₁
  have hsb_pos : 0 < s_b := smoothPart_pos s n₁
  have hsp_pos : 0 < s_pure := coprimePart_pos s (n₁ * n₂)
  have hsb_bad_pos : 0 < s_bad := smoothPart_pos s (n₁ * n₂)
  have hu1_pos : 0 < u₁ := coprimePart_pos n₁ (s * n₂)
  have hd1_pos : 0 < d₁ := smoothPart_pos n₁ (s * n₂)
  have hsbn_pos : 0 < s_b * n₁ := Nat.mul_pos hsb_pos hn₁_pos
  -- Split s_a = s_pure * t₁ with t₁ = smoothPart s_a n₂ ∣ s_bad ∣ q_shared
  set t₁ := smoothPart s_a n₂
  have ht1_pos : 0 < t₁ := smoothPart_pos s_a n₂
  have hsp_eq_sa : coprimePart s_a n₂ = s_pure := by
    refine Nat.dvd_antisymm ?_ ?_
    · have hdvd_s : coprimePart s_a n₂ ∣ s := dvd_trans (coprimePart_dvd hsa_pos n₂) (coprimePart_dvd hs n₁)
      have hcop_n1 : Nat.Coprime (coprimePart s_a n₂) n₁ :=
        (coprimePart_coprime s n₁).coprime_dvd_left (coprimePart_dvd hsa_pos n₂)
      have hcop_n2 : Nat.Coprime (coprimePart s_a n₂) n₂ := coprimePart_coprime s_a n₂
      have hcop_sb : Nat.Coprime (coprimePart s_a n₂) s_bad :=
        (coprime_of_prime_dvd_imp (hcop_n1.mul_right hcop_n2).symm fun p hp hpdiv =>
          (prime_dvd_smoothPart hp hpdiv).2).symm
      rw [← smoothPart_mul_coprimePart hs (n₁ * n₂)] at hdvd_s
      exact hcop_sb.dvd_of_dvd_mul_left hdvd_s
    · have hdvd_sa : s_pure ∣ s_a := by
        have hdvd_s : s_pure ∣ s := coprimePart_dvd hs (n₁ * n₂)
        have hcop_sb : Nat.Coprime s_pure s_b :=
          (coprime_of_prime_dvd_imp (Nat.coprime_mul_iff_right.mp (coprimePart_coprime s (n₁ * n₂))).1.symm
            fun p hp hpdiv => (prime_dvd_smoothPart hp hpdiv).2).symm
        rw [← smoothPart_mul_coprimePart hs n₁] at hdvd_s
        exact hcop_sb.dvd_of_dvd_mul_left hdvd_s
      have hcop_t1 : Nat.Coprime s_pure t₁ :=
        (coprime_of_prime_dvd_imp (Nat.coprime_mul_iff_right.mp (coprimePart_coprime s (n₁ * n₂))).2.symm
          fun p hp hpdiv => (prime_dvd_smoothPart hp hpdiv).2).symm
      rw [← smoothPart_mul_coprimePart hsa_pos n₂] at hdvd_sa
      exact hcop_t1.dvd_of_dvd_mul_left hdvd_sa
  have hsa_eq : s_a = s_pure * t₁ := by
    rw [mul_comm, ← hsp_eq_sa]; exact (smoothPart_mul_coprimePart hsa_pos n₂).symm
  have hsp_cop_t1 : Nat.Coprime s_pure t₁ := by rw [← hsp_eq_sa]; exact coprimePart_coprime_smoothPart s_a n₂
  have hsb_mul_t1 : s_b * t₁ = s_bad := by
    have h1 : s_pure * (s_b * t₁) = s_pure * s_bad := by
      calc s_pure * (s_b * t₁) = s_b * (s_pure * t₁) := by ring
        _ = s_b * s_a := by rw [← hsa_eq]
        _ = s := smoothPart_mul_coprimePart hs n₁
        _ = s_bad * s_pure := (smoothPart_mul_coprimePart hs (n₁ * n₂)).symm
        _ = s_pure * s_bad := by ring
    exact Nat.eq_of_mul_eq_mul_left hsp_pos h1
  have ht1_dvd_qs : t₁ ∣ q_shared :=
    dvd_trans ⟨s_b, by rw [mul_comm]; exact hsb_mul_t1.symm⟩ (dvd_mul_right s_bad _)
  -- Split s_b * n₁ = u₁ * w₁ with w₁ = s_b * d₁ ∣ q_shared
  set w₁ := s_b * d₁
  have hw1_pos : 0 < w₁ := Nat.mul_pos hsb_pos hd1_pos
  have hsbn_eq : s_b * n₁ = u₁ * w₁ := by
    dsimp only [w₁]
    calc s_b * n₁ = s_b * (d₁ * u₁) := by rw [smoothPart_mul_coprimePart hn₁_pos (s * n₂)]
      _ = u₁ * (s_b * d₁) := by ring
  have hu1_cop_w1 : Nat.Coprime u₁ w₁ := by
    have h1 : Nat.Coprime u₁ s_b :=
      (Nat.coprime_mul_iff_right.mp (coprimePart_coprime n₁ (s * n₂))).1.coprime_dvd_right (smoothPart_dvd hs n₁)
    have h2 : Nat.Coprime u₁ d₁ := coprimePart_coprime_smoothPart n₁ (s * n₂)
    exact h1.mul_right h2
  have hw1_dvd_qs : w₁ ∣ q_shared := by
    have hsb_dvd : s_b ∣ s_bad := ⟨t₁, hsb_mul_t1.symm⟩
    have hd1_dvd : d₁ ∣ Nat.lcm d₁ d₂ := Nat.dvd_lcm_left d₁ d₂
    exact mul_dvd_mul hsb_dvd hd1_dvd
  -- Define G₁ using invMod t₁ and invMod w₁ directly so it is unconditionally q_shared-periodic
  let v₁ : ℤ := invMod s_a ((s_b * n₁ : ℕ) : ℤ)
  let v₂ : ℤ := invMod (s_b * n₁) (s_a : ℤ)
  refine ⟨fun r =>
    e (((h₁ * v₁ * invMod t₁ r * invMod t₁ (s_pure : ℤ) : ℤ) : ℝ) / (t₁ : ℝ)) *
    e (((h₁ * (2 * Q₀.a) * v₂ * invMod w₁ (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) *
        invMod w₁ (u₁ : ℤ) : ℤ) : ℝ) / (w₁ : ℝ)), ?_, ?_, ?_⟩
  · intro r; rw [norm_mul, norm_e, norm_e, mul_one]
  · intro r₁ r₂ hmod
    have hmod_t1 : r₁ ≡ r₂ [ZMOD (t₁ : ℤ)] := hmod.of_dvd (Nat.cast_dvd_cast ht1_dvd_qs)
    have hmod_w1 : r₁ ≡ r₂ [ZMOD (w₁ : ℤ)] := hmod.of_dvd (Nat.cast_dvd_cast hw1_dvd_qs)
    dsimp only
    rw [invMod_eq_of_modEq hmod_t1, invMod_eq_of_modEq ((hmod_w1.mul_left (2 * Q₀.a)).add_right _)]
  · intro r hcop_r hcop_L1
    unfold arithPhase
    have hcop_r_sa : Nat.Coprime r.natAbs s_a := hcop_r.coprime_dvd_right (coprimePart_dvd hs n₁)
    have hcop_L1_sbn : Nat.Coprime (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)).natAbs (s_b * n₁) :=
      (coprime_smoothPart_mul_of_coprime hcop_L1.symm).symm
    have hpart1 :
        e (((h₁ * v₁ * invMod s_a r : ℤ) : ℝ) / (s_a : ℝ)) =
        e (((h₁ * invMod s_pure ((s_bad * n₁ : ℕ) : ℤ) * invMod s_pure r : ℤ) : ℝ) / (s_pure : ℝ)) *
        e (((h₁ * v₁ * invMod t₁ r * invMod t₁ (s_pure : ℤ) : ℤ) : ℝ) / (t₁ : ℝ)) := by
      have hcrt1 := e_div_mul_crt hsp_pos ht1_pos hsp_cop_t1 (h₁ * v₁ * invMod s_a r)
      have hsa_cast : ((s_pure * t₁ : ℕ) : ℝ) = (s_a : ℝ) := by rw [hsa_eq]
      rw [hsa_cast] at hcrt1
      rw [hcrt1]
      congr 1
      · apply e_div_eq_of_modEq hsp_pos
        have hinv_r : invMod s_a r ≡ invMod s_pure r [ZMOD (s_pure : ℤ)] :=
          invMod_eq_of_dvd_modEq hsp_pos hsa_pos ⟨t₁, hsa_eq⟩ hcop_r_sa
        have hcop_sbn_sa : Nat.Coprime (((s_b * n₁ : ℕ) : ℤ)).natAbs s_a := by
          rw [Int.natAbs_natCast]
          exact ((coprimePart_coprime_smoothPart s n₁).mul_right (coprimePart_coprime s n₁)).symm
        have hinv_v1 : v₁ ≡ invMod s_pure ((s_b * n₁ : ℕ) : ℤ) [ZMOD (s_pure : ℤ)] :=
          invMod_eq_of_dvd_modEq hsp_pos hsa_pos ⟨t₁, hsa_eq⟩ hcop_sbn_sa
        have hcop_sbn_sp : Nat.Coprime (((s_b * n₁ : ℕ) : ℤ)).natAbs s_pure :=
          hcop_sbn_sa.coprime_dvd_right ⟨t₁, hsa_eq⟩
        have hcop_t1_sp : Nat.Coprime (t₁ : ℤ).natAbs s_pure := by rw [Int.natAbs_natCast]; exact hsp_cop_t1.symm
        have hmul_inv : invMod s_pure ((s_b * n₁ : ℕ) : ℤ) * invMod s_pure (t₁ : ℤ) ≡
            invMod s_pure ((s_bad * n₁ : ℕ) : ℤ) [ZMOD (s_pure : ℤ)] := by
          have h1 := invMod_mul_invMod_modEq hsp_pos hcop_sbn_sp hcop_t1_sp
          have heqZ : ((s_b * n₁ : ℕ) : ℤ) * (t₁ : ℤ) = ((s_bad * n₁ : ℕ) : ℤ) := by
            have : s_b * n₁ * t₁ = s_bad * n₁ := by rw [← hsb_mul_t1]; ring
            exact_mod_cast this
          rwa [heqZ] at h1
        have hstep1 : h₁ * v₁ * invMod s_a r * invMod s_pure (t₁ : ℤ) ≡
            h₁ * (invMod s_pure ((s_b * n₁ : ℕ) : ℤ) * invMod s_pure (t₁ : ℤ)) * invMod s_pure r
            [ZMOD (s_pure : ℤ)] := by
          have h1 := ((hinv_v1.mul_left h₁).mul hinv_r).mul_right (invMod s_pure (t₁ : ℤ))
          have hR : h₁ * invMod s_pure ((s_b * n₁ : ℕ) : ℤ) * invMod s_pure r * invMod s_pure (t₁ : ℤ) =
              h₁ * (invMod s_pure ((s_b * n₁ : ℕ) : ℤ) * invMod s_pure (t₁ : ℤ)) * invMod s_pure r := by ring
          rwa [hR] at h1
        exact hstep1.trans ((hmul_inv.mul_left h₁).mul_right (invMod s_pure r))
      · apply e_div_eq_of_modEq ht1_pos
        have hinv_r : invMod s_a r ≡ invMod t₁ r [ZMOD (t₁ : ℤ)] :=
          invMod_eq_of_dvd_modEq ht1_pos hsa_pos ⟨s_pure, by rw [mul_comm]; exact hsa_eq⟩ hcop_r_sa
        exact ((hinv_r.mul_left (h₁ * v₁)).mul_right (invMod t₁ (s_pure : ℤ)))
    have hpart2 :
        e (((h₁ * (2 * Q₀.a) * v₂ * invMod (s_b * n₁) (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) : ℤ) : ℝ) /
          ((s_b * n₁ : ℕ) : ℝ)) =
        e (((h₁ * (2 * Q₀.a) * invMod u₁ ((s * d₁ : ℕ) : ℤ) *
            invMod u₁ (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) : ℤ) : ℝ) / (u₁ : ℝ)) *
        e (((h₁ * (2 * Q₀.a) * v₂ * invMod w₁ (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) *
            invMod w₁ (u₁ : ℤ) : ℤ) : ℝ) / (w₁ : ℝ)) := by
      have hcrt2 := e_div_mul_crt hu1_pos hw1_pos hu1_cop_w1
        (h₁ * (2 * Q₀.a) * v₂ * invMod (s_b * n₁) (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)))
      have hsbn_cast : ((u₁ * w₁ : ℕ) : ℝ) = ((s_b * n₁ : ℕ) : ℝ) := by rw [hsbn_eq]
      rw [hsbn_cast] at hcrt2
      rw [hcrt2]
      congr 1
      · apply e_div_eq_of_modEq hu1_pos
        have hinv_L : invMod (s_b * n₁) (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) ≡
            invMod u₁ (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) [ZMOD (u₁ : ℤ)] :=
          invMod_eq_of_dvd_modEq hu1_pos hsbn_pos ⟨w₁, hsbn_eq⟩ hcop_L1_sbn
        have hcop_sa_sbn : Nat.Coprime (s_a : ℤ).natAbs (s_b * n₁) := by
          rw [Int.natAbs_natCast]
          exact (coprimePart_coprime_smoothPart s n₁).mul_right (coprimePart_coprime s n₁)
        have hinv_v2 : v₂ ≡ invMod u₁ (s_a : ℤ) [ZMOD (u₁ : ℤ)] :=
          invMod_eq_of_dvd_modEq hu1_pos hsbn_pos ⟨w₁, hsbn_eq⟩ hcop_sa_sbn
        have hcop_sa_u1 : Nat.Coprime (s_a : ℤ).natAbs u₁ := hcop_sa_sbn.coprime_dvd_right ⟨w₁, hsbn_eq⟩
        have hcop_w1_u1 : Nat.Coprime (w₁ : ℤ).natAbs u₁ := by rw [Int.natAbs_natCast]; exact hu1_cop_w1.symm
        have hmul_inv : invMod u₁ (s_a : ℤ) * invMod u₁ (w₁ : ℤ) ≡
            invMod u₁ ((s * d₁ : ℕ) : ℤ) [ZMOD (u₁ : ℤ)] := by
          have h1 := invMod_mul_invMod_modEq hu1_pos hcop_sa_u1 hcop_w1_u1
          have heqZ : (s_a : ℤ) * (w₁ : ℤ) = ((s * d₁ : ℕ) : ℤ) := by
            have : s_a * w₁ = s * d₁ := by
              dsimp only [w₁]; rw [← smoothPart_mul_coprimePart hs n₁]; dsimp only [s_a, s_b]; ring
            exact_mod_cast this
          rwa [heqZ] at h1
        have hstep1 : h₁ * (2 * Q₀.a) * v₂ * invMod (s_b * n₁) (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) *
            invMod u₁ (w₁ : ℤ) ≡
            h₁ * (2 * Q₀.a) * (invMod u₁ (s_a : ℤ) * invMod u₁ (w₁ : ℤ)) *
              invMod u₁ (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) [ZMOD (u₁ : ℤ)] := by
          have h1 := ((hinv_v2.mul_left (h₁ * (2 * Q₀.a))).mul hinv_L).mul_right (invMod u₁ (w₁ : ℤ))
          have hR : h₁ * (2 * Q₀.a) * invMod u₁ (s_a : ℤ) *
              invMod u₁ (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) * invMod u₁ (w₁ : ℤ) =
              h₁ * (2 * Q₀.a) * (invMod u₁ (s_a : ℤ) * invMod u₁ (w₁ : ℤ)) *
                invMod u₁ (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) := by ring
          rwa [hR] at h1
        exact hstep1.trans ((hmul_inv.mul_left (h₁ * (2 * Q₀.a))).mul_right _)
      · apply e_div_eq_of_modEq hw1_pos
        have hinv_L : invMod (s_b * n₁) (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) ≡
            invMod w₁ (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) [ZMOD (w₁ : ℤ)] :=
          invMod_eq_of_dvd_modEq hw1_pos hsbn_pos ⟨u₁, by rw [hsbn_eq, mul_comm]⟩ hcop_L1_sbn
        exact ((hinv_L.mul_left (h₁ * (2 * Q₀.a) * v₂)).mul_right (invMod w₁ (u₁ : ℤ)))
    dsimp only [s_a, s_b, v₁, v₂] at hpart1 hpart2 ⊢
    rw [hpart1, hpart2]
    ring

/-- Validity predicate for `r` in the pair sum at fixed `(Q₀, s, n₁, n₂, B₁, B₂)`. -/
def pairValid (Q₀ : BinQuad) (s n₁ n₂ : ℕ) (B₁ B₂ r : ℤ) : Prop :=
  Nat.Coprime r.natAbs s ∧
  Nat.Coprime (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)).natAbs n₁ ∧
  Nat.Coprime (2 * Q₀.a * r + (Q₀.b + B₁) * (s : ℤ)).natAbs n₁ ∧
  Nat.Coprime (2 * Q₀.a * r + (Q₀.b - B₂) * (s : ℤ)).natAbs n₂ ∧
  Nat.Coprime (2 * Q₀.a * r + (Q₀.b + B₂) * (s : ℤ)).natAbs n₂

/-- The `q`-periodic pair arithmetic summand (`q = s * lcm(n₁, n₂)`). -/
def pairF (Q₀ : BinQuad) (s n₁ n₂ : ℕ) (B₁ B₂ h₁ h₂ r : ℤ) : ℂ :=
  if pairValid Q₀ s n₁ n₂ B₁ B₂ r then
    arithPhase Q₀ s n₁ B₁ r h₁ * star (arithPhase Q₀ s n₂ B₂ r h₂)
  else 0

lemma pairValid_iff_of_modEq {Q₀ : BinQuad} {s n₁ n₂ : ℕ} (hs : 0 < s) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B₁ B₂ : ℤ) {r₁ r₂ : ℤ} (hmod : r₁ ≡ r₂ [ZMOD ((s * Nat.lcm n₁ n₂ : ℕ) : ℤ)]) :
    pairValid Q₀ s n₁ n₂ B₁ B₂ r₁ ↔ pairValid Q₀ s n₁ n₂ B₁ B₂ r₂ := by
  have hmod_s : r₁ ≡ r₂ [ZMOD (s : ℤ)] := hmod.of_dvd (by push_cast; exact dvd_mul_right _ _)
  have hmod_n1 : r₁ ≡ r₂ [ZMOD (n₁ : ℤ)] :=
    hmod.of_dvd (by exact_mod_cast dvd_trans (Nat.dvd_lcm_left n₁ n₂) (dvd_mul_left _ s))
  have hmod_n2 : r₁ ≡ r₂ [ZMOD (n₂ : ℤ)] :=
    hmod.of_dvd (by exact_mod_cast dvd_trans (Nat.dvd_lcm_right n₁ n₂) (dvd_mul_left _ s))
  have hcop_iff : ∀ {q : ℕ} (hq : 0 < q) {x y : ℤ}, x ≡ y [ZMOD (q : ℤ)] →
      (Nat.Coprime x.natAbs q ↔ Nat.Coprime y.natAbs q) := by
    intro q hq x y hxy
    have h1 : Int.gcd x (q : ℤ) = Int.gcd y (q : ℤ) := by
      have hx := Int.gcd_emod x (q : ℤ)
      have hy := Int.gcd_emod y (q : ℤ)
      have heq : x % (q : ℤ) = y % (q : ℤ) := hxy
      rw [← hx, ← hy, heq]
    simp only [Nat.coprime_iff_gcd_eq_one]
    have hx' : Nat.gcd x.natAbs q = Int.gcd x (q : ℤ) := by simp [Int.gcd]
    have hy' : Nat.gcd y.natAbs q = Int.gcd y (q : ℤ) := by simp [Int.gcd]
    rw [hx', hy', h1]
  unfold pairValid
  exact and_congr (hcop_iff hs hmod_s)
    (and_congr (hcop_iff hn₁ ((hmod_n1.mul_left _).add_right _))
      (and_congr (hcop_iff hn₁ ((hmod_n1.mul_left _).add_right _))
        (and_congr (hcop_iff hn₂ ((hmod_n2.mul_left _).add_right _))
          (hcop_iff hn₂ ((hmod_n2.mul_left _).add_right _)))))

lemma pairF_periodic (Q₀ : BinQuad) {s n₁ n₂ : ℕ} (hs : 0 < s) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B₁ B₂ h₁ h₂ : ℤ) (r : ℤ) :
    pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ (r + ((s * Nat.lcm n₁ n₂ : ℕ) : ℤ)) =
      pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r := by
  have hmod : r + ((s * Nat.lcm n₁ n₂ : ℕ) : ℤ) ≡ r [ZMOD ((s * Nat.lcm n₁ n₂ : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  have hmod_sn1 : r + ((s * Nat.lcm n₁ n₂ : ℕ) : ℤ) ≡ r [ZMOD ((s * n₁ : ℕ) : ℤ)] :=
    hmod.of_dvd (by exact_mod_cast Nat.mul_dvd_mul_left s (Nat.dvd_lcm_left n₁ n₂))
  have hmod_sn2 : r + ((s * Nat.lcm n₁ n₂ : ℕ) : ℤ) ≡ r [ZMOD ((s * n₂ : ℕ) : ℤ)] :=
    hmod.of_dvd (by exact_mod_cast Nat.mul_dvd_mul_left s (Nat.dvd_lcm_right n₁ n₂))
  unfold pairF
  rw [pairValid_iff_of_modEq hs hn₁ hn₂ B₁ B₂ hmod,
    arithPhase_eq_of_modEq hs hn₁ B₁ h₁ hmod_sn1,
    arithPhase_eq_of_modEq hs hn₂ B₂ h₂ hmod_sn2]

lemma nat_gcd_eq_of_modEq {q : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (q : ℤ)]) :
    Nat.gcd a.natAbs q = Nat.gcd b.natAbs q := by
  have h1 : Int.gcd a (q : ℤ) = Int.gcd b (q : ℤ) := by
    have ha := Int.gcd_emod a (q : ℤ)
    have hb := Int.gcd_emod b (q : ℤ)
    have heq : a % (q : ℤ) = b % (q : ℤ) := h
    rw [← ha, ← hb, heq]
  have ha' : Nat.gcd a.natAbs q = Int.gcd a (q : ℤ) := by simp [Int.gcd]
  have hb' : Nat.gcd b.natAbs q = Int.gcd b (q : ℤ) := by simp [Int.gcd]
  rw [ha', hb', h1]

set_option maxHeartbeats 800000 in
/-- 4-way CRT Weil bound on the complete pair Fourier transform `pairFhat k` modulo
`q = s * lcm(n₁, n₂)`:
- For `k = 0`: Weil saving on `s_pure`, trivial on `u₁, u₂, q_shared`.
- For all `k`: full Weil saving on `s_pure`, `u₁`, `u₂`, trivial on `q_shared`. -/
theorem pair_fhat_bounds (Q₀ : BinQuad) {s n₁ n₂ : ℕ} (hs : 0 < s)
    (hn₁ : Squarefree n₁) (hn₂ : Squarefree n₂)
    (hcop1 : Nat.Coprime n₁ (2 * Q₀.a.natAbs)) (hcop2 : Nat.Coprime n₂ (2 * Q₀.a.natAbs))
    (B₁ B₂ h₁ h₂ : ℤ) (k : ℕ) :
    let q := s * Nat.lcm n₁ n₂
    let s_pure := coprimePart s (n₁ * n₂)
    let s_bad := smoothPart s (n₁ * n₂)
    let u₁ := coprimePart n₁ (s * n₂)
    let d₁ := smoothPart n₁ (s * n₂)
    let u₂ := coprimePart n₂ (s * n₁)
    let d₂ := smoothPart n₂ (s * n₁)
    let q_shared := s_bad * Nat.lcm d₁ d₂
    let Fhat : ℂ := ∑ r ∈ Finset.range q,
      pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ (r : ℤ) * e (-((k : ℝ) * (r : ℝ)) / (q : ℝ))
    (k = 0 →
      ‖Fhat‖ ≤ (s_pure.divisors.card : ℝ) *
        Real.sqrt ((Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs s_pure : ℝ) * (s_pure : ℝ)) *
        ((u₁ * u₂ * q_shared : ℕ) : ℝ)) ∧
    ‖Fhat‖ ≤ (s_pure.divisors.card : ℝ) *
      (3 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
      Real.sqrt ((Nat.gcd (Nat.gcd k (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs) s_pure : ℝ) *
        (Nat.gcd (Nat.gcd k h₁.natAbs) u₁ : ℝ) *
        (Nat.gcd (Nat.gcd k h₂.natAbs) u₂ : ℝ)) *
      Real.sqrt ((s_pure : ℝ) * ((s_bad : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)) := by
  intro q s_pure s_bad u₁ d₁ u₂ d₂ q_shared Fhat
  have hn₁_pos : 0 < n₁ := Nat.pos_of_ne_zero hn₁.ne_zero
  have hn₂_pos : 0 < n₂ := Nat.pos_of_ne_zero hn₂.ne_zero
  have hsp_pos : 0 < s_pure := coprimePart_pos s (n₁ * n₂)
  have hsb_pos : 0 < s_bad := smoothPart_pos s (n₁ * n₂)
  have hu1_pos : 0 < u₁ := coprimePart_pos n₁ (s * n₂)
  have hu2_pos : 0 < u₂ := coprimePart_pos n₂ (s * n₁)
  have hd1_pos : 0 < d₁ := smoothPart_pos n₁ (s * n₂)
  have hd2_pos : 0 < d₂ := smoothPart_pos n₂ (s * n₁)
  have hqs_pos : 0 < q_shared := Nat.mul_pos hsb_pos (Nat.lcm_pos hd1_pos hd2_pos)
  obtain ⟨hq_eq, hsp_u1, hsp_u2, hsp_qs, hu1_u2, hu1_qs, hu2_qs, _, hqqs_le⟩ :=
    pair_split_coprime_and_eq hs hn₁ hn₂
  obtain ⟨G₁, hG1_norm, hG1_per, hG1_eq⟩ := arithPhase_factor_crt Q₀ hs hn₁ hn₂ B₁ h₁
  obtain ⟨G₂', hG2_norm, hG2_per, hG2_eq'⟩ := arithPhase_factor_crt Q₀ hs hn₂ hn₁ B₂ h₂
  -- Note symmetry: coprimePart s (n₂ * n₁) = s_pure, smoothPart s (n₂ * n₁) = s_bad, q_shared symmetric
  have hsp_sym : coprimePart s (n₂ * n₁) = s_pure := by simp only [s_pure, mul_comm n₂ n₁]
  have hsb_sym : smoothPart s (n₂ * n₁) = s_bad := by simp only [s_bad, mul_comm n₂ n₁]
  have hqs_sym : smoothPart s (n₂ * n₁) * Nat.lcm d₂ d₁ = q_shared := by
    dsimp only [q_shared]; rw [hsb_sym, Nat.lcm_comm]
  -- Express Fhat as a 4-way product via complete_sum_crt_mul
  set lam_s : ℤ := h₁ * invMod s_pure ((s_bad * n₁ : ℕ) : ℤ) - h₂ * invMod s_pure ((s_bad * n₂ : ℕ) : ℤ)
  set lam_1 : ℤ := h₁ * (2 * Q₀.a) * invMod u₁ ((s * d₁ : ℕ) : ℤ)
  set lam_2 : ℤ := -(h₂ * (2 * Q₀.a) * invMod u₂ ((s * d₂ : ℕ) : ℤ))
  set M_s : ℕ := u₁ * u₂ * q_shared
  set M_1 : ℕ := u₂ * q_shared
  have hsp_Ms : Nat.Coprime s_pure M_s := (hsp_u1.mul_right hsp_u2).mul_right hsp_qs
  have hu1_M1 : Nat.Coprime u₁ M_1 := hu1_u2.mul_right hu1_qs
  set ks : ℤ := -(k : ℤ) * invMod s_pure (M_s : ℤ)
  set k_rem1 : ℤ := -(k : ℤ) * invMod M_s (s_pure : ℤ)
  set k1 : ℤ := k_rem1 * invMod u₁ (M_1 : ℤ)
  set k_rem2 : ℤ := k_rem1 * invMod M_1 (u₁ : ℤ)
  set k2 : ℤ := k_rem2 * invMod u₂ (q_shared : ℤ)
  set kq : ℤ := k_rem2 * invMod q_shared (u₂ : ℤ)
  set Ps : ℕ → Prop := fun r => Nat.Coprime (1 * (r : ℤ) + 0).natAbs s_pure
  set P1 : ℕ → Prop := fun r =>
    Nat.Coprime (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₁) * (s : ℤ)).natAbs u₁ ∧
    Nat.Coprime (2 * Q₀.a * (r : ℤ) + (Q₀.b + B₁) * (s : ℤ)).natAbs u₁
  set P2 : ℕ → Prop := fun r =>
    Nat.Coprime (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₂) * (s : ℤ)).natAbs u₂ ∧
    Nat.Coprime (2 * Q₀.a * (r : ℤ) + (Q₀.b + B₂) * (s : ℤ)).natAbs u₂
  set Pq : ℕ → Prop := fun r =>
    Nat.Coprime (r : ℤ).natAbs s_bad ∧
    Nat.Coprime (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₁) * (s : ℤ)).natAbs d₁ ∧
    Nat.Coprime (2 * Q₀.a * (r : ℤ) + (Q₀.b + B₁) * (s : ℤ)).natAbs d₁ ∧
    Nat.Coprime (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₂) * (s : ℤ)).natAbs d₂ ∧
    Nat.Coprime (2 * Q₀.a * (r : ℤ) + (Q₀.b + B₂) * (s : ℤ)).natAbs d₂
  set Fs : ℕ → ℂ := fun r => e (((ks * (r : ℤ) + lam_s * invMod s_pure (1 * (r : ℤ) + 0)) : ℝ) / (s_pure : ℝ))
  set F1 : ℕ → ℂ := fun r =>
    e (((k1 * (r : ℤ) + lam_1 * invMod u₁ (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₁) * (s : ℤ))) : ℝ) / (u₁ : ℝ))
  set F2 : ℕ → ℂ := fun r =>
    e (((k2 * (r : ℤ) + lam_2 * invMod u₂ (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₂) * (s : ℤ))) : ℝ) / (u₂ : ℝ))
  set Fq : ℕ → ℂ := fun r =>
    G₁ (r : ℤ) * star (G₂' (r : ℤ)) * e (((kq * (r : ℤ) : ℤ) : ℝ) / (q_shared : ℝ))
  have hMs_pos : 0 < M_s := Nat.mul_pos (Nat.mul_pos hu1_pos hu2_pos) hqs_pos
  have hM1_pos : 0 < M_1 := Nat.mul_pos hu2_pos hqs_pos
  have hcop_iff : ∀ {m : ℕ} {x y : ℤ}, x ≡ y [ZMOD (m : ℤ)] →
      (Nat.Coprime x.natAbs m ↔ Nat.Coprime y.natAbs m) := fun hxy => by
    simp only [Nat.coprime_iff_gcd_eq_one, nat_gcd_eq_of_modEq hxy]
  have hPs_mod : ∀ a b : ℕ, a ≡ b [MOD s_pure] → (Ps a ↔ Ps b) := fun a b hab => by
    have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (s_pure : ℤ)] := Int.natCast_modEq_iff.mpr hab
    exact hcop_iff (by simpa using habZ)
  have hP1_mod : ∀ a b : ℕ, a ≡ b [MOD u₁] → (P1 a ↔ P1 b) := fun a b hab => by
    have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (u₁ : ℤ)] := Int.natCast_modEq_iff.mpr hab
    exact and_congr (hcop_iff ((habZ.mul_left _).add_right _)) (hcop_iff ((habZ.mul_left _).add_right _))
  have hP2_mod : ∀ a b : ℕ, a ≡ b [MOD u₂] → (P2 a ↔ P2 b) := fun a b hab => by
    have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (u₂ : ℤ)] := Int.natCast_modEq_iff.mpr hab
    exact and_congr (hcop_iff ((habZ.mul_left _).add_right _)) (hcop_iff ((habZ.mul_left _).add_right _))
  have hPq_mod : ∀ a b : ℕ, a ≡ b [MOD q_shared] → (Pq a ↔ Pq b) := fun a b hab => by
    have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (q_shared : ℤ)] := Int.natCast_modEq_iff.mpr hab
    have hsb_d : s_bad ∣ q_shared := dvd_mul_right _ _
    have hd1_d : d₁ ∣ q_shared := dvd_trans (Nat.dvd_lcm_left d₁ d₂) (dvd_mul_left _ _)
    have hd2_d : d₂ ∣ q_shared := dvd_trans (Nat.dvd_lcm_right d₁ d₂) (dvd_mul_left _ _)
    have hsbZ := habZ.of_dvd (Nat.cast_dvd_cast hsb_d)
    have hd1Z := habZ.of_dvd (Nat.cast_dvd_cast hd1_d)
    have hd2Z := habZ.of_dvd (Nat.cast_dvd_cast hd2_d)
    exact and_congr (hcop_iff hsbZ)
      (and_congr (hcop_iff ((hd1Z.mul_left _).add_right _))
        (and_congr (hcop_iff ((hd1Z.mul_left _).add_right _))
          (and_congr (hcop_iff ((hd2Z.mul_left _).add_right _))
            (hcop_iff ((hd2Z.mul_left _).add_right _)))))
  have hFs_mod : ∀ a b : ℕ, a ≡ b [MOD s_pure] → Fs a = Fs b := fun a b hab => by
    have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (s_pure : ℤ)] := Int.natCast_modEq_iff.mpr hab
    dsimp only [Fs]
    rw [invMod_eq_of_modEq (by simpa using habZ : 1 * (a : ℤ) + 0 ≡ 1 * (b : ℤ) + 0 [ZMOD (s_pure : ℤ)])]
    have hmod := (habZ.mul_left ks).add_right (lam_s * invMod s_pure (1 * (b : ℤ) + 0))
    simpa [Int.cast_add, Int.cast_mul] using e_div_eq_of_modEq hsp_pos hmod
  have hF1_mod : ∀ a b : ℕ, a ≡ b [MOD u₁] → F1 a = F1 b := fun a b hab => by
    have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (u₁ : ℤ)] := Int.natCast_modEq_iff.mpr hab
    dsimp only [F1]
    rw [invMod_eq_of_modEq ((habZ.mul_left _).add_right _)]
    have hmod := (habZ.mul_left k1).add_right (lam_1 * invMod u₁ (2 * Q₀.a * (b : ℤ) + (Q₀.b - B₁) * (s : ℤ)))
    simpa [Int.cast_add, Int.cast_mul] using e_div_eq_of_modEq hu1_pos hmod
  have hF2_mod : ∀ a b : ℕ, a ≡ b [MOD u₂] → F2 a = F2 b := fun a b hab => by
    have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (u₂ : ℤ)] := Int.natCast_modEq_iff.mpr hab
    dsimp only [F2]
    rw [invMod_eq_of_modEq ((habZ.mul_left _).add_right _)]
    have hmod := (habZ.mul_left k2).add_right (lam_2 * invMod u₂ (2 * Q₀.a * (b : ℤ) + (Q₀.b - B₂) * (s : ℤ)))
    simpa [Int.cast_add, Int.cast_mul] using e_div_eq_of_modEq hu2_pos hmod
  have hFq_mod : ∀ a b : ℕ, a ≡ b [MOD q_shared] → Fq a = Fq b := fun a b hab => by
    have habZ : (a : ℤ) ≡ (b : ℤ) [ZMOD (q_shared : ℤ)] := Int.natCast_modEq_iff.mpr hab
    dsimp only [Fq]
    rw [hG1_per (a : ℤ) (b : ℤ) habZ,
      hG2_per (a : ℤ) (b : ℤ) (by rwa [hqs_sym]),
      e_div_eq_of_modEq hqs_pos (habZ.mul_left kq)]
  have hFhat_prod :
      Fhat = (∑ r ∈ (Finset.range s_pure).filter Ps, Fs r) *
        (∑ r ∈ (Finset.range u₁).filter P1, F1 r) *
        (∑ r ∈ (Finset.range u₂).filter P2, F2 r) *
        (∑ r ∈ (Finset.range q_shared).filter Pq, Fq r) := by
    have hvalid_iff : ∀ r : ℕ, pairValid Q₀ s n₁ n₂ B₁ B₂ (r : ℤ) ↔ (Ps r ∧ (P1 r ∧ (P2 r ∧ Pq r))) := by
      intro r
      unfold pairValid
      have hs_eq : s = s_bad * s_pure := (smoothPart_mul_coprimePart hs (n₁ * n₂)).symm
      have hn1_eq : n₁ = d₁ * u₁ := (smoothPart_mul_coprimePart hn₁_pos (s * n₂)).symm
      have hn2_eq : n₂ = d₂ * u₂ := (smoothPart_mul_coprimePart hn₂_pos (s * n₁)).symm
      dsimp only [Ps, P1, P2, Pq]
      rw [hs_eq, hn1_eq, hn2_eq,
        Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
        Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      simp only [one_mul, add_zero]
      tauto
    have hFhat_filt :
        Fhat = ∑ r ∈ (Finset.range q).filter (fun r => Ps r ∧ (P1 r ∧ (P2 r ∧ Pq r))),
          Fs r * (F1 r * (F2 r * Fq r)) := by
      dsimp only [Fhat]
      have hite :
          ∑ r ∈ Finset.range q, pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ (r : ℤ) * e (-((k : ℝ) * (r : ℝ)) / (q : ℝ)) =
          ∑ r ∈ (Finset.range q).filter (fun (r : ℕ) => pairValid Q₀ s n₁ n₂ B₁ B₂ (r : ℤ)),
            (arithPhase Q₀ s n₁ B₁ (r : ℤ) h₁ * star (arithPhase Q₀ s n₂ B₂ (r : ℤ) h₂)) *
              e (-((k : ℝ) * (r : ℝ)) / (q : ℝ)) := by
        calc ∑ r ∈ Finset.range q, pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ (r : ℤ) * e (-((k : ℝ) * (r : ℝ)) / (q : ℝ))
            = ∑ r ∈ Finset.range q,
                if pairValid Q₀ s n₁ n₂ B₁ B₂ (r : ℤ) then
                  (arithPhase Q₀ s n₁ B₁ (r : ℤ) h₁ * star (arithPhase Q₀ s n₂ B₂ (r : ℤ) h₂)) *
                    e (-((k : ℝ) * (r : ℝ)) / (q : ℝ))
                else 0 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              unfold pairF; split_ifs <;> simp
          _ = ∑ r ∈ (Finset.range q).filter (fun (r : ℕ) => pairValid Q₀ s n₁ n₂ B₁ B₂ (r : ℤ)),
                (arithPhase Q₀ s n₁ B₁ (r : ℤ) h₁ * star (arithPhase Q₀ s n₂ B₂ (r : ℤ) h₂)) *
                  e (-((k : ℝ) * (r : ℝ)) / (q : ℝ)) :=
              (Finset.sum_filter (s := Finset.range q)
                (p := fun (r : ℕ) => pairValid Q₀ s n₁ n₂ B₁ B₂ (r : ℤ))
                (f := fun (r : ℕ) => (arithPhase Q₀ s n₁ B₁ (r : ℤ) h₁ * star (arithPhase Q₀ s n₂ B₂ (r : ℤ) h₂)) *
                  e (-((k : ℝ) * (r : ℝ)) / (q : ℝ)))).symm
      rw [hite]
      refine Finset.sum_congr (by ext r; simp only [Finset.mem_filter, hvalid_iff]) fun r hr => ?_
      have hv : pairValid Q₀ s n₁ n₂ B₁ B₂ (r : ℤ) := (hvalid_iff r).mpr (Finset.mem_filter.mp hr).2
      have h1 := hG1_eq (r : ℤ) hv.1 hv.2.1
      have h2 := hG2_eq' (r : ℤ) hv.1 hv.2.2.2.1
      rw [hsp_sym, hsb_sym] at h2
      have h2star : star (arithPhase Q₀ s n₂ B₂ (r : ℤ) h₂) =
          e (((-(h₂ * invMod s_pure ((s_bad * n₂ : ℕ) : ℤ) * invMod s_pure (r : ℤ)) : ℤ) : ℝ) / (s_pure : ℝ)) *
          e (((lam_2 * invMod u₂ (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₂) * (s : ℤ)) : ℤ) : ℝ) / (u₂ : ℝ)) *
          star (G₂' (r : ℤ)) := by
        rw [h2, star_mul, star_mul, star_e, star_e]
        have he1 : -(((h₂ * invMod s_pure ((s_bad * n₂ : ℕ) : ℤ) * invMod s_pure (r : ℤ) : ℤ) : ℝ) / (s_pure : ℝ)) =
            (((-(h₂ * invMod s_pure ((s_bad * n₂ : ℕ) : ℤ) * invMod s_pure (r : ℤ)) : ℤ) : ℝ) / (s_pure : ℝ)) := by
          push_cast; ring
        have he2 : -(((h₂ * (2 * Q₀.a) * invMod u₂ ((s * d₂ : ℕ) : ℤ) *
            invMod u₂ (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₂) * (s : ℤ)) : ℤ) : ℝ) / (u₂ : ℝ)) =
            (((lam_2 * invMod u₂ (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₂) * (s : ℤ)) : ℤ) : ℝ) / (u₂ : ℝ)) := by
          dsimp only [lam_2]; push_cast; ring
        rw [he1, he2]; ring
      have he_k : e (-((k : ℝ) * (r : ℝ)) / (q : ℝ)) =
          e (((ks * (r : ℤ) : ℤ) : ℝ) / (s_pure : ℝ)) *
          e (((k1 * (r : ℤ) : ℤ) : ℝ) / (u₁ : ℝ)) *
          e (((k2 * (r : ℤ) : ℤ) : ℝ) / (u₂ : ℝ)) *
          e (((kq * (r : ℤ) : ℤ) : ℝ) / (q_shared : ℝ)) := by
        have harg : -((k : ℝ) * (r : ℝ)) / (q : ℝ) = (((-(k : ℤ) * (r : ℤ) : ℤ) : ℝ)) / (q : ℝ) := by
          push_cast; ring
        rw [harg]
        have hq1 : q = s_pure * M_s := by
          dsimp only [q, M_s]; rw [hq_eq]; dsimp only [s_pure, u₁, u₂, q_shared, s_bad, d₁, d₂]; ring
        have hMs1 : M_s = u₁ * M_1 := by dsimp only [M_s, M_1]; ring
        rw [hq1, e_div_mul_crt hsp_pos hMs_pos hsp_Ms, hMs1, e_div_mul_crt hu1_pos hM1_pos hu1_M1,
          show M_1 = u₂ * q_shared from rfl, e_div_mul_crt hu2_pos hqs_pos hu2_qs]
        have ha1 : -(k : ℤ) * (r : ℤ) * invMod s_pure ((u₁ * (u₂ * q_shared) : ℕ) : ℤ) = ks * (r : ℤ) := by
          dsimp only [ks, M_s]; rw [mul_assoc]; ring
        have ha2 : -(k : ℤ) * (r : ℤ) * invMod (u₁ * (u₂ * q_shared)) (s_pure : ℤ) * invMod u₁ ((u₂ * q_shared : ℕ) : ℤ) = k1 * (r : ℤ) := by
          dsimp only [k1, k_rem1, M_s, M_1]; rw [mul_assoc]; ring
        have ha3 : -(k : ℤ) * (r : ℤ) * invMod (u₁ * (u₂ * q_shared)) (s_pure : ℤ) * invMod (u₂ * q_shared) (u₁ : ℤ) *
            invMod u₂ (q_shared : ℤ) = k2 * (r : ℤ) := by
          dsimp only [k2, k_rem2, k_rem1, M_s, M_1]; rw [mul_assoc]; ring
        have ha4 : -(k : ℤ) * (r : ℤ) * invMod (u₁ * (u₂ * q_shared)) (s_pure : ℤ) * invMod (u₂ * q_shared) (u₁ : ℤ) *
            invMod q_shared (u₂ : ℤ) = kq * (r : ℤ) := by
          dsimp only [kq, k_rem2, k_rem1, M_s, M_1]; rw [mul_assoc]; ring
        rw [ha1, ha2, ha3, ha4]; ring
      rw [h1, h2star, he_k]
      dsimp only [Fs, F1, F2, Fq]
      have hFs_eq : e (((ks * (r : ℤ) + lam_s * invMod s_pure (1 * (r : ℤ) + 0)) : ℝ) / (s_pure : ℝ)) =
          e (((ks * (r : ℤ) : ℤ) : ℝ) / (s_pure : ℝ)) *
          e (((h₁ * invMod s_pure ((s_bad * n₁ : ℕ) : ℤ) * invMod s_pure (r : ℤ) : ℤ) : ℝ) / (s_pure : ℝ)) *
          e (((-(h₂ * invMod s_pure ((s_bad * n₂ : ℕ) : ℤ) * invMod s_pure (r : ℤ)) : ℤ) : ℝ) / (s_pure : ℝ)) := by
        rw [← e_add, ← e_add]; congr 1; dsimp only [lam_s]; simp only [one_mul, add_zero]; push_cast; ring
      have hF1_eq : e (((k1 * (r : ℤ) + lam_1 * invMod u₁ (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₁) * (s : ℤ))) : ℝ) / (u₁ : ℝ)) =
          e (((k1 * (r : ℤ) : ℤ) : ℝ) / (u₁ : ℝ)) *
          e (((h₁ * (2 * Q₀.a) * invMod u₁ ((s * d₁ : ℕ) : ℤ) *
            invMod u₁ (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₁) * (s : ℤ)) : ℤ) : ℝ) / (u₁ : ℝ)) := by
        rw [← e_add]; congr 1; dsimp only [lam_1]; push_cast; ring
      have hF2_eq : e (((k2 * (r : ℤ) + lam_2 * invMod u₂ (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₂) * (s : ℤ))) : ℝ) / (u₂ : ℝ)) =
          e (((k2 * (r : ℤ) : ℤ) : ℝ) / (u₂ : ℝ)) *
          e (((lam_2 * invMod u₂ (2 * Q₀.a * (r : ℤ) + (Q₀.b - B₂) * (s : ℤ)) : ℤ) : ℝ) / (u₂ : ℝ)) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [hFs_eq, hF1_eq, hF2_eq]; ring
    rw [hFhat_filt]
    have hq1 : q = s_pure * M_s := by
      dsimp only [q, M_s]; rw [hq_eq]
      dsimp only [s_pure, u₁, u₂, q_shared, s_bad, d₁, d₂]; ring
    have hMs1 : M_s = u₁ * M_1 := by dsimp only [M_s, M_1]; ring
    have hcrt_any : ∀ {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂)
        (Pa Pb : ℕ → Prop) [DecidablePred Pa] [DecidablePred Pb] [DecidablePred (fun r => Pa r ∧ Pb r)]
        (Fa Fb : ℕ → ℂ),
        (∀ a b : ℕ, a ≡ b [MOD q₁] → (Pa a ↔ Pa b)) →
        (∀ a b : ℕ, a ≡ b [MOD q₂] → (Pb a ↔ Pb b)) →
        (∀ a b : ℕ, a ≡ b [MOD q₁] → Fa a = Fa b) →
        (∀ a b : ℕ, a ≡ b [MOD q₂] → Fb a = Fb b) →
        ∑ r ∈ (Finset.range (q₁ * q₂)).filter (fun r => Pa r ∧ Pb r), Fa r * Fb r =
        (∑ r ∈ (Finset.range q₁).filter Pa, Fa r) * (∑ r ∈ (Finset.range q₂).filter Pb, Fb r) := by
      intro q₁ q₂ hq₁ hq₂ hcop Pa Pb _ _ _ Fa Fb hPa hPb hFa hFb
      have h0 := complete_sum_crt_mul hq₁ hq₂ hcop Pa Pb Fa Fb hPa hPb hFa hFb
      convert h0 using 1
      · refine Finset.sum_congr (by ext r; simp) fun _ _ => rfl
      · congr 1 <;> refine Finset.sum_congr (by ext r; simp) fun _ _ => rfl
    have hstep1' := hcrt_any hsp_pos hMs_pos hsp_Ms Ps (fun r => P1 r ∧ (P2 r ∧ Pq r))
      Fs (fun r => F1 r * (F2 r * Fq r)) hPs_mod
      (fun a b hab => and_congr (hP1_mod a b (hab.of_dvd (by dsimp only [M_s]; exact dvd_mul_of_dvd_left (dvd_mul_right u₁ u₂) q_shared)))
        (and_congr (hP2_mod a b (hab.of_dvd (by dsimp only [M_s]; exact dvd_mul_of_dvd_left (dvd_mul_left u₂ u₁) q_shared)))
          (hPq_mod a b (hab.of_dvd (by dsimp only [M_s]; exact dvd_mul_left q_shared _)))))
      hFs_mod
      (fun a b hab => by
        rw [hF1_mod a b (hab.of_dvd (by dsimp only [M_s]; exact dvd_mul_of_dvd_left (dvd_mul_right u₁ u₂) q_shared)),
          hF2_mod a b (hab.of_dvd (by dsimp only [M_s]; exact dvd_mul_of_dvd_left (dvd_mul_left u₂ u₁) q_shared)),
          hFq_mod a b (hab.of_dvd (by dsimp only [M_s]; exact dvd_mul_left q_shared _))])
    have hstep2' := hcrt_any hu1_pos hM1_pos hu1_M1 P1 (fun r => P2 r ∧ Pq r)
      F1 (fun r => F2 r * Fq r) hP1_mod
      (fun a b hab => and_congr (hP2_mod a b (hab.of_dvd (dvd_mul_right u₂ q_shared)))
        (hPq_mod a b (hab.of_dvd (dvd_mul_left q_shared u₂))))
      hF1_mod
      (fun a b hab => by
        rw [hF2_mod a b (hab.of_dvd (dvd_mul_right u₂ q_shared)),
          hFq_mod a b (hab.of_dvd (dvd_mul_left q_shared u₂))])
    have hstep3' := hcrt_any hu2_pos hqs_pos hu2_qs P2 Pq F2 Fq hP2_mod hPq_mod hF2_mod hFq_mod
    have hstep1'' : ∑ r ∈ (Finset.range q).filter (fun r => Ps r ∧ (P1 r ∧ (P2 r ∧ Pq r))),
          Fs r * (F1 r * (F2 r * Fq r)) =
        (∑ r ∈ (Finset.range s_pure).filter Ps, Fs r) *
          (∑ r ∈ (Finset.range M_s).filter (fun r => P1 r ∧ (P2 r ∧ Pq r)), F1 r * (F2 r * Fq r)) := by
      rw [hq1]; exact hstep1'
    have hstep2'' : ∑ r ∈ (Finset.range M_s).filter (fun r => P1 r ∧ (P2 r ∧ Pq r)),
          F1 r * (F2 r * Fq r) =
        (∑ r ∈ (Finset.range u₁).filter P1, F1 r) *
          (∑ r ∈ (Finset.range M_1).filter (fun r => P2 r ∧ Pq r), F2 r * Fq r) := by
      rw [hMs1]; exact hstep2'
    rw [hstep1'', hstep2'', hstep3']; ring
  -- Bound each of the 4 factors
  have hBs : ‖∑ r ∈ (Finset.range s_pure).filter Ps, Fs r‖ ≤
      (s_pure.divisors.card : ℝ) *
        Real.sqrt ((Nat.gcd (Nat.gcd k (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs) s_pure : ℝ) * (s_pure : ℝ)) := by
    have hW := shifted_kloosterman_weil s_pure (by omega) (c := (1 : ℤ)) (by simp) 0 ks lam_s
    have hgcd_k : Nat.gcd ks.natAbs s_pure = Nat.gcd k s_pure := by
      dsimp only [ks]
      rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      exact Nat.Coprime.gcd_mul_right_cancel k (invMod_coprime hsp_pos (by simpa using hsp_Ms.symm))
    have hgcd_lam : Nat.gcd lam_s.natAbs s_pure = Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs s_pure := by
      have hcop_prod : Nat.Coprime ((s_bad * n₁ * n₂ : ℕ) : ℤ).natAbs s_pure := by
        have h1 : Nat.Coprime s_pure (s_bad * (n₁ * n₂)) :=
          (coprimePart_coprime_smoothPart s (n₁ * n₂)).mul_right (coprimePart_coprime s (n₁ * n₂))
        have heq : s_bad * n₁ * n₂ = s_bad * (n₁ * n₂) := by ring
        rw [Int.natAbs_natCast, heq]; exact h1.symm
      have hmul_mod : ((s_bad * n₁ * n₂ : ℕ) : ℤ) * lam_s ≡ h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) [ZMOD (s_pure : ℤ)] := by
        have hm1 : ((s_bad * n₁ : ℕ) : ℤ) * invMod s_pure ((s_bad * n₁ : ℕ) : ℤ) ≡ 1 [ZMOD (s_pure : ℤ)] :=
          invMod_mul_modEq hsp_pos (by
            rw [Int.natAbs_natCast]
            exact ((coprimePart_coprime_smoothPart s (n₁ * n₂)).mul_right
              (Nat.coprime_mul_iff_right.mp (coprimePart_coprime s (n₁ * n₂))).1).symm)
        have hm2 : ((s_bad * n₂ : ℕ) : ℤ) * invMod s_pure ((s_bad * n₂ : ℕ) : ℤ) ≡ 1 [ZMOD (s_pure : ℤ)] :=
          invMod_mul_modEq hsp_pos (by
            rw [Int.natAbs_natCast]
            exact ((coprimePart_coprime_smoothPart s (n₁ * n₂)).mul_right
              (Nat.coprime_mul_iff_right.mp (coprimePart_coprime s (n₁ * n₂))).2).symm)
        have ht1 := (hm1.mul_left (h₁ * (n₂ : ℤ)))
        have ht2 := (hm2.mul_left (h₂ * (n₁ : ℤ)))
        have hsub := ht1.sub ht2
        have hL : h₁ * (n₂ : ℤ) * (((s_bad * n₁ : ℕ) : ℤ) * invMod s_pure ((s_bad * n₁ : ℕ) : ℤ)) -
            h₂ * (n₁ : ℤ) * (((s_bad * n₂ : ℕ) : ℤ) * invMod s_pure ((s_bad * n₂ : ℕ) : ℤ)) =
            ((s_bad * n₁ * n₂ : ℕ) : ℤ) * lam_s := by dsimp only [lam_s]; push_cast; ring
        have hR : h₁ * (n₂ : ℤ) * 1 - h₂ * (n₁ : ℤ) * 1 = h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) := by ring
        rwa [hL, hR] at hsub
      have h1 : Nat.gcd (((s_bad * n₁ * n₂ : ℕ) : ℤ) * lam_s).natAbs s_pure =
          Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs s_pure := nat_gcd_eq_of_modEq hmul_mod
      rw [Int.natAbs_mul, Nat.Coprime.gcd_mul_left_cancel _ hcop_prod] at h1
      exact h1
    have hgcd_all : Nat.gcd (Nat.gcd ks.natAbs lam_s.natAbs) s_pure =
        Nat.gcd (Nat.gcd k (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs) s_pure := by
      have hgg : ∀ a b c : ℕ, Nat.gcd (Nat.gcd a b) c = Nat.gcd (Nat.gcd a c) (Nat.gcd b c) := fun a b c =>
        Nat.dvd_antisymm
          (Nat.dvd_gcd (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
            (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)))
          (Nat.dvd_gcd (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
      rw [hgg, hgcd_k, hgcd_lam, ← hgg]
    simpa only [Ps, Fs, hgcd_all] using hW
  have hB1_triv : ‖∑ r ∈ (Finset.range u₁).filter P1, F1 r‖ ≤ (u₁ : ℝ) := by
    calc ‖∑ r ∈ (Finset.range u₁).filter P1, F1 r‖
        ≤ ∑ r ∈ (Finset.range u₁).filter P1, ‖F1 r‖ := norm_sum_le _ _
      _ = (((Finset.range u₁).filter P1).card : ℝ) := by simp [F1, norm_e]
      _ ≤ (u₁ : ℝ) := by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hB2_triv : ‖∑ r ∈ (Finset.range u₂).filter P2, F2 r‖ ≤ (u₂ : ℝ) := by
    calc ‖∑ r ∈ (Finset.range u₂).filter P2, F2 r‖
        ≤ ∑ r ∈ (Finset.range u₂).filter P2, ‖F2 r‖ := norm_sum_le _ _
      _ = (((Finset.range u₂).filter P2).card : ℝ) := by simp [F2, norm_e]
      _ ≤ (u₂ : ℝ) := by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hBq_triv : ‖∑ r ∈ (Finset.range q_shared).filter Pq, Fq r‖ ≤ (q_shared : ℝ) := by
    calc ‖∑ r ∈ (Finset.range q_shared).filter Pq, Fq r‖
        ≤ ∑ r ∈ (Finset.range q_shared).filter Pq, ‖Fq r‖ := norm_sum_le _ _
      _ = (((Finset.range q_shared).filter Pq).card : ℝ) := by
          have hnorm : ∀ r, ‖Fq r‖ = 1 := fun r => by
            dsimp only [Fq]; rw [norm_mul, norm_mul, hG1_norm, norm_star, hG2_norm, norm_e]; norm_num
          simp [hnorm]
      _ ≤ (q_shared : ℝ) := by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hB1_weil : ‖∑ r ∈ (Finset.range u₁).filter P1, F1 r‖ ≤
      (3 : ℝ) ^ u₁.primeFactors.card *
        Real.sqrt ((Nat.gcd (Nat.gcd k h₁.natAbs) u₁ : ℝ) * (u₁ : ℝ)) := by
    have hcop_2a_u1 : Nat.Coprime (2 * Q₀.a).natAbs u₁ := by
      have h1 : Nat.Coprime u₁ (2 * Q₀.a.natAbs) := hcop1.coprime_dvd_left (coprimePart_dvd hn₁_pos _)
      rw [Int.natAbs_mul]; simpa using h1.symm
    have hW := punctured_squarefree_kloosterman_weil (squarefree_coprimePart hn₁ _) hcop_2a_u1
      ((Q₀.b - B₁) * (s : ℤ)) ((Q₀.b + B₁) * (s : ℤ)) k1 lam_1
    have hgcd_k1 : Nat.gcd k1.natAbs u₁ = Nat.gcd k u₁ := by
      dsimp only [k1, k_rem1]
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      have hinv1 := invMod_coprime hu1_pos (x := (M_1 : ℤ)) (by rw [Int.natAbs_natCast]; exact hu1_M1.symm)
      have hinv2 : Nat.Coprime (invMod M_s (s_pure : ℤ)).natAbs u₁ :=
        (invMod_coprime hMs_pos (x := (s_pure : ℤ)) (by rw [Int.natAbs_natCast]; exact hsp_Ms)).coprime_dvd_right
          (by dsimp only [M_s]; exact dvd_mul_of_dvd_left (dvd_mul_right u₁ u₂) q_shared)
      rw [Nat.Coprime.gcd_mul_right_cancel _ hinv1, Nat.Coprime.gcd_mul_right_cancel _ hinv2]
    have hgcd_l1 : Nat.gcd lam_1.natAbs u₁ = Nat.gcd h₁.natAbs u₁ := by
      dsimp only [lam_1]
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have hsd1_cop : Nat.Coprime ((s * d₁ : ℕ) : ℤ).natAbs u₁ := by
        rw [Int.natAbs_natCast]
        have h1 := (Nat.coprime_mul_iff_right.mp (coprimePart_coprime n₁ (s * n₂))).1
        have h2 := coprimePart_coprime_smoothPart n₁ (s * n₂)
        exact (h1.mul_right h2).symm
      rw [Nat.Coprime.gcd_mul_right_cancel _ (invMod_coprime hu1_pos hsd1_cop),
        Nat.Coprime.gcd_mul_right_cancel _ hcop_2a_u1]
    have hgcd_all : Nat.gcd (Nat.gcd k1.natAbs lam_1.natAbs) u₁ = Nat.gcd (Nat.gcd k h₁.natAbs) u₁ := by
      have hgg : ∀ a b c : ℕ, Nat.gcd (Nat.gcd a b) c = Nat.gcd (Nat.gcd a c) (Nat.gcd b c) := fun a b c =>
        Nat.dvd_antisymm
          (Nat.dvd_gcd (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
            (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)))
          (Nat.dvd_gcd (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
      rw [hgg, hgcd_k1, hgcd_l1, ← hgg]
    dsimp only [P1, F1]
    rw [← hgcd_all]
    exact hW
  have hB2_weil : ‖∑ r ∈ (Finset.range u₂).filter P2, F2 r‖ ≤
      (3 : ℝ) ^ u₂.primeFactors.card *
        Real.sqrt ((Nat.gcd (Nat.gcd k h₂.natAbs) u₂ : ℝ) * (u₂ : ℝ)) := by
    have hcop_2a_u2 : Nat.Coprime (2 * Q₀.a).natAbs u₂ := by
      have h1 : Nat.Coprime u₂ (2 * Q₀.a.natAbs) := hcop2.coprime_dvd_left (coprimePart_dvd hn₂_pos _)
      rw [Int.natAbs_mul]; simpa using h1.symm
    have hW := punctured_squarefree_kloosterman_weil (squarefree_coprimePart hn₂ _) hcop_2a_u2
      ((Q₀.b - B₂) * (s : ℤ)) ((Q₀.b + B₂) * (s : ℤ)) k2 lam_2
    have hgcd_k2 : Nat.gcd k2.natAbs u₂ = Nat.gcd k u₂ := by
      dsimp only [k2, k_rem2, k_rem1]
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      have hinv1 := invMod_coprime hu2_pos (x := (q_shared : ℤ)) (by rw [Int.natAbs_natCast]; exact hu2_qs.symm)
      have hinv2 : Nat.Coprime (invMod M_1 (u₁ : ℤ)).natAbs u₂ :=
        (invMod_coprime hM1_pos (x := (u₁ : ℤ)) (by rw [Int.natAbs_natCast]; exact hu1_M1)).coprime_dvd_right
          (dvd_mul_right u₂ q_shared)
      have hinv3 : Nat.Coprime (invMod M_s (s_pure : ℤ)).natAbs u₂ :=
        (invMod_coprime hMs_pos (x := (s_pure : ℤ)) (by rw [Int.natAbs_natCast]; exact hsp_Ms)).coprime_dvd_right
          (by dsimp only [M_s]; exact dvd_mul_of_dvd_left (dvd_mul_left u₂ u₁) q_shared)
      rw [Nat.Coprime.gcd_mul_right_cancel _ hinv1,
        Nat.Coprime.gcd_mul_right_cancel _ hinv2,
        Nat.Coprime.gcd_mul_right_cancel _ hinv3]
    have hgcd_l2 : Nat.gcd lam_2.natAbs u₂ = Nat.gcd h₂.natAbs u₂ := by
      dsimp only [lam_2]
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul]
      have hsd2_cop : Nat.Coprime ((s * d₂ : ℕ) : ℤ).natAbs u₂ := by
        rw [Int.natAbs_natCast]
        have h1 := (Nat.coprime_mul_iff_right.mp (coprimePart_coprime n₂ (s * n₁))).1
        have h2 := coprimePart_coprime_smoothPart n₂ (s * n₁)
        exact (h1.mul_right h2).symm
      rw [Nat.Coprime.gcd_mul_right_cancel _ (invMod_coprime hu2_pos hsd2_cop),
        Nat.Coprime.gcd_mul_right_cancel _ hcop_2a_u2]
    have hgcd_all : Nat.gcd (Nat.gcd k2.natAbs lam_2.natAbs) u₂ = Nat.gcd (Nat.gcd k h₂.natAbs) u₂ := by
      have hgg : ∀ a b c : ℕ, Nat.gcd (Nat.gcd a b) c = Nat.gcd (Nat.gcd a c) (Nat.gcd b c) := fun a b c =>
        Nat.dvd_antisymm
          (Nat.dvd_gcd (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
            (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)))
          (Nat.dvd_gcd (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
      rw [hgg, hgcd_k2, hgcd_l2, ← hgg]
    dsimp only [P2, F2]
    rw [← hgcd_all]
    exact hW
  rw [hFhat_prod, norm_mul, norm_mul, norm_mul]
  constructor
  · intro hk0
    subst hk0
    simp only [Nat.gcd_zero_left] at hBs
    have h1 := mul_le_mul (mul_le_mul (mul_le_mul hBs hB1_triv (norm_nonneg _) (by positivity))
      hB2_triv (norm_nonneg _) (by positivity)) hBq_triv (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    rw [Nat.cast_mul (u₁ * u₂) q_shared, Nat.cast_mul u₁ u₂]; ring
  · have h1 := mul_le_mul (mul_le_mul (mul_le_mul hBs hB1_weil (norm_nonneg _) (by positivity))
      hB2_weil (norm_nonneg _) (by positivity)) hBq_triv (norm_nonneg _) (by positivity)
    refine h1.trans ?_
    have hsq_geom :
        Real.sqrt (s_pure : ℝ) * Real.sqrt (u₁ : ℝ) * Real.sqrt (u₂ : ℝ) * (q_shared : ℝ) ≤
        Real.sqrt ((s_pure : ℝ) * ((s_bad : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)) := by
      have hL : Real.sqrt (s_pure : ℝ) * Real.sqrt (u₁ : ℝ) * Real.sqrt (u₂ : ℝ) * (q_shared : ℝ) =
          Real.sqrt (((q * q_shared : ℕ) : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        have hqs_sq : (q_shared : ℝ) = Real.sqrt ((q_shared : ℝ) * (q_shared : ℝ)) :=
          (Real.sqrt_mul_self (by positivity)).symm
        rw [hqs_sq, ← Real.sqrt_mul (by positivity)]
        congr 1; dsimp only [q]; rw [hq_eq]
        dsimp only [s_pure, u₁, u₂, q_shared, s_bad, d₁, d₂]
        push_cast; ring
      rw [hL]
      refine Real.sqrt_le_sqrt ?_
      have hcast : ((q * q_shared : ℕ) : ℝ) ≤ ((s_pure * s_bad ^ 3 * (n₁ * n₂) : ℕ) : ℝ) := by
        exact_mod_cast hqqs_le
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    set gs : ℝ := (Nat.gcd (Nat.gcd k (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs) s_pure : ℝ)
    set g1 : ℝ := (Nat.gcd (Nat.gcd k h₁.natAbs) u₁ : ℝ)
    set g2 : ℝ := (Nat.gcd (Nat.gcd k h₂.natAbs) u₂ : ℝ)
    have hrew :
        (s_pure.divisors.card : ℝ) * Real.sqrt (gs * (s_pure : ℝ)) *
          ((3 : ℝ) ^ u₁.primeFactors.card * Real.sqrt (g1 * (u₁ : ℝ))) *
          ((3 : ℝ) ^ u₂.primeFactors.card * Real.sqrt (g2 * (u₂ : ℝ))) * (q_shared : ℝ) =
        (s_pure.divisors.card : ℝ) * (3 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
          Real.sqrt (gs * g1 * g2) *
          (Real.sqrt (s_pure : ℝ) * Real.sqrt (u₁ : ℝ) * Real.sqrt (u₂ : ℝ) * (q_shared : ℝ)) := by
      rw [pow_add, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hsq_geom (by positivity)

/-- Any order-convex finite subset of `ℤ` is a closed integer interval `Finset.Icc a b`. -/
lemma finset_int_convex_eq_Icc (T : Finset ℤ)
    (hconv : ∀ x ∈ T, ∀ y ∈ T, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ T) :
    ∃ a b : ℤ, T = Finset.Icc a b := by
  by_cases hne : T.Nonempty
  · refine ⟨T.min' hne, T.max' hne, ?_⟩
    ext z
    rw [Finset.mem_Icc]
    constructor
    · intro hz; exact ⟨Finset.min'_le T z hz, Finset.le_max' T z hz⟩
    · rintro ⟨h1, h2⟩; exact hconv _ (Finset.min'_mem T hne) _ (Finset.max'_mem T hne) z h1 h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 0, ?_⟩
    rw [hne]; exact (Finset.Icc_eq_empty (by omega)).symm

/-- Splitting `{r ∈ [-R, R] : M_lo < Q₀(r, s) ≤ M_hi}` (for `0 < Q₀.a`) into at most two
disjoint integer intervals `Icc a₁ b₁` and `Icc a₂ b₂`. -/
theorem quad_filter_split_two_Icc (Q₀ : BinQuad) (ha : 0 < Q₀.a) (s : ℤ) (R : ℕ) (M_lo M_hi : ℤ) :
    let S := (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => M_lo < Q₀.eval r s ∧ Q₀.eval r s ≤ M_hi)
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      S = Finset.Icc a₁ b₁ ∪ Finset.Icc a₂ b₂ ∧
      Disjoint (Finset.Icc a₁ b₁) (Finset.Icc a₂ b₂) := by
  intro S
  let Spos := S.filter (fun r => 0 ≤ 2 * Q₀.a * r + Q₀.b * s)
  let Sneg := S.filter (fun r => 2 * Q₀.a * r + Q₀.b * s < 0)
  have hident : ∀ r : ℤ, 4 * Q₀.a * Q₀.eval r s = (2 * Q₀.a * r + Q₀.b * s) ^ 2 - Q₀.disc * s ^ 2 := by
    intro r; unfold BinQuad.eval BinQuad.disc; ring
  have hSpos_conv : ∀ x ∈ Spos, ∀ y ∈ Spos, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ Spos := by
    intro x hx y hy z hxz hzy
    simp only [Spos, S, Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
    have hLx : 0 ≤ 2 * Q₀.a * x + Q₀.b * s := hx.2
    have hLxz : 2 * Q₀.a * x + Q₀.b * s ≤ 2 * Q₀.a * z + Q₀.b * s := by nlinarith
    have hLzy : 2 * Q₀.a * z + Q₀.b * s ≤ 2 * Q₀.a * y + Q₀.b * s := by nlinarith
    have hsq1 : (2 * Q₀.a * x + Q₀.b * s) ^ 2 ≤ (2 * Q₀.a * z + Q₀.b * s) ^ 2 := by nlinarith
    have hsq2 : (2 * Q₀.a * z + Q₀.b * s) ^ 2 ≤ (2 * Q₀.a * y + Q₀.b * s) ^ 2 := by nlinarith
    have hx_ev := hident x; have hy_ev := hident y; have hz_ev := hident z
    refine ⟨⟨⟨by omega, by omega⟩, ?_, ?_⟩, by linarith⟩
    · nlinarith
    · nlinarith
  have hSneg_conv : ∀ x ∈ Sneg, ∀ y ∈ Sneg, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ Sneg := by
    intro x hx y hy z hxz hzy
    simp only [Sneg, S, Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
    have hLy : 2 * Q₀.a * y + Q₀.b * s < 0 := hy.2
    have hLxz : 2 * Q₀.a * x + Q₀.b * s ≤ 2 * Q₀.a * z + Q₀.b * s := by nlinarith
    have hLzy : 2 * Q₀.a * z + Q₀.b * s ≤ 2 * Q₀.a * y + Q₀.b * s := by nlinarith
    have hsq1 : (2 * Q₀.a * y + Q₀.b * s) ^ 2 ≤ (2 * Q₀.a * z + Q₀.b * s) ^ 2 := by nlinarith
    have hsq2 : (2 * Q₀.a * z + Q₀.b * s) ^ 2 ≤ (2 * Q₀.a * x + Q₀.b * s) ^ 2 := by nlinarith
    have hx_ev := hident x; have hy_ev := hident y; have hz_ev := hident z
    refine ⟨⟨⟨by omega, by omega⟩, ?_, ?_⟩, by linarith⟩
    · nlinarith
    · nlinarith
  obtain ⟨a₁, b₁, h1⟩ := finset_int_convex_eq_Icc Spos hSpos_conv
  obtain ⟨a₂, b₂, h2⟩ := finset_int_convex_eq_Icc Sneg hSneg_conv
  refine ⟨a₁, b₁, a₂, b₂, ?_, ?_⟩
  · rw [← h1, ← h2]
    ext r
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hr
      by_cases hsign : 0 ≤ 2 * Q₀.a * r + Q₀.b * s
      · exact Or.inl ⟨hr, hsign⟩
      · exact Or.inr ⟨hr, not_le.mp hsign⟩
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  · rw [← h1, ← h2, Finset.disjoint_left]
    intro r hr1 hr2
    have h1' := (Finset.mem_filter.mp hr1).2
    have h2' := (Finset.mem_filter.mp hr2).2
    linarith

/-- Harmonic bound `∑_{m=1}^N (1 / m) ≤ log N + 1` for `N ≥ 1`. -/
lemma harmonic_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have h2 : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Weighted harmonic-gcd sum over `1 ≤ k < q` for any divisor `A ∣ q`:
`∑_{1 ≤ k < q} (1 / (2 * min k (q - k))) * √(gcd k A) ≤ d(A) * (log q + 1)`. -/
theorem sum_inv_min_sqrt_gcd_le {q A : ℕ} (hq : 1 ≤ q) (hA : 1 ≤ A) (hAq : A ∣ q) :
    ∑ k ∈ Finset.Ico 1 q, (1 / (2 * ((min k (q - k) : ℕ) : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ) ≤
      (A.divisors.card : ℝ) * (Real.log (q : ℝ) + 1) := by
  have hgcd_sym : ∀ k ∈ Finset.Ico 1 q, Nat.gcd (q - k) A = Nat.gcd k A := by
    intro k hk
    have hkq : k ≤ q := (Finset.mem_Ico.mp hk).2.le
    rcases hAq with ⟨t, rfl⟩
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have h1 : Nat.gcd (A * t - k) A ∣ A * t - k := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (A * t - k) A ∣ A * t := dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_right A t)
      have hsub : A * t - (A * t - k) = k := Nat.sub_sub_self hkq
      have hdvd := Nat.dvd_sub h2 h1
      rwa [hsub] at hdvd
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_right A t)) (Nat.gcd_dvd_left _ _)
  have hsplit : ∑ k ∈ Finset.Ico 1 q, (1 / (2 * ((min k (q - k) : ℕ) : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ) ≤
      ∑ k ∈ Finset.Ico 1 q, (1 / (k : ℝ)) * Real.sqrt (Nat.gcd k A : ℝ) := by
    have h1 : ∀ k ∈ Finset.Ico 1 q,
        (1 / (2 * ((min k (q - k) : ℕ) : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ) ≤
          (1 / (2 * (k : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ) +
          (1 / (2 * ((q - k : ℕ) : ℝ))) * Real.sqrt (Nat.gcd (q - k) A : ℝ) := by
      intro k hk
      rw [hgcd_sym k hk]
      by_cases hle : k ≤ q - k
      · rw [min_eq_left hle]
        have : 0 ≤ (1 / (2 * ((q - k : ℕ) : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ) := by positivity
        linarith
      · rw [min_eq_right (by omega)]
        have : 0 ≤ (1 / (2 * (k : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ) := by positivity
        linarith
    calc ∑ k ∈ Finset.Ico 1 q, (1 / (2 * ((min k (q - k) : ℕ) : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ)
        ≤ ∑ k ∈ Finset.Ico 1 q, ((1 / (2 * (k : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ) +
            (1 / (2 * ((q - k : ℕ) : ℝ))) * Real.sqrt (Nat.gcd (q - k) A : ℝ)) :=
          Finset.sum_le_sum h1
      _ = (∑ k ∈ Finset.Ico 1 q, (1 / (2 * (k : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ)) +
          (∑ k ∈ Finset.Ico 1 q, (1 / (2 * ((q - k : ℕ) : ℝ))) * Real.sqrt (Nat.gcd (q - k) A : ℝ)) :=
          Finset.sum_add_distrib
      _ = (∑ k ∈ Finset.Ico 1 q, (1 / (2 * (k : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ)) +
          (∑ k ∈ Finset.Ico 1 q, (1 / (2 * (k : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ)) := by
          congr 1
          refine Finset.sum_bij (fun k _ => q - k) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨q - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      _ = ∑ k ∈ Finset.Ico 1 q, (1 / (k : ℝ)) * Real.sqrt (Nat.gcd k A : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
  refine hsplit.trans ?_
  calc ∑ k ∈ Finset.Ico 1 q, (1 / (k : ℝ)) * Real.sqrt (Nat.gcd k A : ℝ)
      ≤ ∑ k ∈ Finset.Ico 1 q, ∑ d ∈ A.divisors, if d ∣ k then (1 / (k : ℝ)) * Real.sqrt (d : ℝ) else 0 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hd_mem : Nat.gcd k A ∈ A.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k A, by omega⟩
        calc (1 / (k : ℝ)) * Real.sqrt (Nat.gcd k A : ℝ)
            = if Nat.gcd k A ∣ k then (1 / (k : ℝ)) * Real.sqrt (Nat.gcd k A : ℝ) else 0 := by
              rw [if_pos (Nat.gcd_dvd_left k A)]
          _ ≤ ∑ d ∈ A.divisors, if d ∣ k then (1 / (k : ℝ)) * Real.sqrt (d : ℝ) else 0 :=
              Finset.single_le_sum (f := fun d => if d ∣ k then (1 / (k : ℝ)) * Real.sqrt (d : ℝ) else 0)
                (fun d _ => by split_ifs <;> positivity) hd_mem
    _ = ∑ d ∈ A.divisors, ∑ k ∈ (Finset.Ico 1 q).filter (fun k => d ∣ k), (1 / (k : ℝ)) * Real.sqrt (d : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ d ∈ A.divisors, (Real.log (q : ℝ) + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdR_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have hreidx : ∑ k ∈ (Finset.Ico 1 q).filter (fun k => d ∣ k), (1 / (k : ℝ)) * Real.sqrt (d : ℝ) ≤
            ∑ m ∈ Finset.Icc 1 q, (1 / ((d * m : ℕ) : ℝ)) * Real.sqrt (d : ℝ) := by
          have hsub : ((Finset.Ico 1 q).filter (fun k => d ∣ k)).image (fun k => k / d) ⊆ Finset.Icc 1 q := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
            have hk1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
            have hk2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
            have hdvd := (Finset.mem_filter.mp hk).2
            rw [Finset.mem_Icc]
            refine ⟨?_, (Nat.div_le_self k d).trans hk2.le⟩
            rcases hdvd with ⟨t, rfl⟩
            rw [Nat.mul_div_cancel_left t hd_pos]
            by_contra h0; have ht0 : t = 0 := by omega
            subst ht0; simp at hk1
          have hbij : ∑ k ∈ (Finset.Ico 1 q).filter (fun k => d ∣ k), (1 / (k : ℝ)) * Real.sqrt (d : ℝ) =
              ∑ m ∈ ((Finset.Ico 1 q).filter (fun k => d ∣ k)).image (fun k => k / d),
                (1 / ((d * m : ℕ) : ℝ)) * Real.sqrt (d : ℝ) := by
            refine Finset.sum_bij (fun k _ => k / d) (fun k hk => Finset.mem_image_of_mem _ hk) ?_ ?_ ?_
            · intro k₁ hk₁ k₂ hk₂ heq
              have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2
              have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2
              rw [← h1, ← h2, heq]
            · intro m hm
              rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
              exact ⟨k, hk, rfl⟩
            · intro k hk
              rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2]
          rw [hbij]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        refine hreidx.trans ?_
        have hpull : ∑ m ∈ Finset.Icc 1 q, (1 / ((d * m : ℕ) : ℝ)) * Real.sqrt (d : ℝ) =
            (Real.sqrt (d : ℝ) / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by push_cast; ring
        rw [hpull]
        have hsq_le : Real.sqrt (d : ℝ) / (d : ℝ) ≤ 1 := by
          rw [div_le_one hdR_pos]
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          nlinarith [Real.sq_sqrt hdR_pos.le, Real.sqrt_nonneg (d : ℝ)]
        have hharm := harmonic_le_log_add_one hq
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        calc (Real.sqrt (d : ℝ) / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ)
            ≤ 1 * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := mul_le_mul_of_nonneg_right hsq_le hsum_nn
          _ ≤ Real.log (q : ℝ) + 1 := by linarith
    _ = (A.divisors.card : ℝ) * (Real.log (q : ℝ) + 1) := by simp [mul_add]

lemma divisors_card_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

/-- Divisor count of a squarefree number equals `2 ^ u.primeFactors.card`. -/
lemma squarefree_divisors_card_le {u : ℕ} (hu : Squarefree u) :
    u.divisors.card ≤ 2 ^ u.primeFactors.card := by
  have hu_pos : 0 < u := Nat.pos_of_ne_zero hu.ne_zero
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hu1 : u = 1
    · subst hu1; simp
    obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
    rcases hpu with ⟨v, rfl⟩
    have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun h0 => hu_pos.ne' (by rw [h0, mul_zero]))
    have hpv : Nat.Coprime p v := hp.coprime_iff_not_dvd.mpr fun hdiv =>
      hp.not_isUnit (hu p (mul_dvd_mul_left p hdiv))
    have hdiv_card : (p * v).divisors.card = p.divisors.card * v.divisors.card :=
      divisors_card_mul_of_coprime hpv
    have hp_div : p.divisors.card = 2 := by rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
    have hpf : (p * v).primeFactors.card = v.primeFactors.card + 1 := by
      rw [Nat.primeFactors_mul hp.ne_zero hv_pos.ne', Finset.card_union_of_disjoint]
      · rw [hp.primeFactors, Finset.card_singleton]; ring
      · rw [Finset.disjoint_left]; intro q hqp hqv
        have hqp' : q = p := by simpa [hp.primeFactors] using hqp
        subst hqp'
        exact hp.not_dvd_one (hpv.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hqv))
    have hv_lt : v < p * v := by nlinarith [hp.two_le]
    have hih := ih v hv_lt hu.of_mul_right hv_pos
    rw [hdiv_card, hp_div, hpf, pow_succ']
    exact Nat.mul_le_mul_left 2 hih

set_option maxHeartbeats 800000 in
/-- Complete weighted pair `r`-sum bound combining quadratic interval splitting,
Abel summation, discrete Fourier completion, 4-way CRT Weil bounds, and the
harmonic-gcd sum bound. -/
theorem pair_incomplete_weighted_sum_bound (Q₀ : BinQuad) (ha : 0 < Q₀.a)
    {s n₁ n₂ : ℕ} (hs : 0 < s) (hn₁ : Squarefree n₁) (hn₂ : Squarefree n₂)
    (hcop1 : Nat.Coprime n₁ (2 * Q₀.a.natAbs)) (hcop2 : Nat.Coprime n₂ (2 * Q₀.a.natAbs))
    (B₁ B₂ h₁ h₂ : ℤ) (R : ℕ) (M_lo M_hi : ℤ)
    (φ : ℤ → ℂ) {V_φ : ℝ} (hV_φ : 0 ≤ V_φ)
    (hTV : ∀ a b : ℤ, Finset.Icc a b ⊆
      (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => M_lo < Q₀.eval r s ∧ Q₀.eval r s ≤ M_hi) →
      a ≤ b → ‖φ b‖ + ∑ r ∈ Finset.Ico a b, ‖φ (r + 1) - φ r‖ ≤ V_φ) :
    let q := s * Nat.lcm n₁ n₂
    let s_pure := coprimePart s (n₁ * n₂)
    let s_bad := smoothPart s (n₁ * n₂)
    let u₁ := coprimePart n₁ (s * n₂)
    let u₂ := coprimePart n₂ (s * n₁)
    let S := (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => M_lo < Q₀.eval r s ∧ Q₀.eval r s ≤ M_hi)
    ‖∑ r ∈ S, φ r * pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r‖ ≤
      2 * V_φ * (
        (((2 * R + 1 : ℕ) : ℝ) / Real.sqrt (s_pure : ℝ)) * (s_pure.divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs s_pure : ℝ) +
        (s_pure.divisors.card : ℝ) ^ 2 *
          (6 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
          (Real.log (q : ℝ) + 1) *
          Real.sqrt ((s_pure : ℝ) * ((s_bad : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))) := by
  intro q s_pure s_bad u₁ u₂ S
  have hn₁_pos : 0 < n₁ := Nat.pos_of_ne_zero hn₁.ne_zero
  have hn₂_pos : 0 < n₂ := Nat.pos_of_ne_zero hn₂.ne_zero
  have hsp_pos : 0 < s_pure := coprimePart_pos s (n₁ * n₂)
  have hsb_pos : 0 < s_bad := smoothPart_pos s (n₁ * n₂)
  have hu1_pos : 0 < u₁ := coprimePart_pos n₁ (s * n₂)
  have hu2_pos : 0 < u₂ := coprimePart_pos n₂ (s * n₁)
  have hq_pos : 0 < q := Nat.mul_pos hs (Nat.lcm_pos hn₁_pos hn₂_pos)
  obtain ⟨hq_eq, hsp_u1, hsp_u2, hsp_qs, hu1_u2, hu1_qs, hu2_qs, _, _⟩ :=
    pair_split_coprime_and_eq hs hn₁ hn₂
  set A : ℕ := s_pure * u₁ * u₂
  have hA_pos : 0 < A := Nat.mul_pos (Nat.mul_pos hsp_pos hu1_pos) hu2_pos
  have hAq : A ∣ q := ⟨smoothPart s (n₁ * n₂) * Nat.lcm (smoothPart n₁ (s * n₂)) (smoothPart n₂ (s * n₁)), hq_eq⟩
  set B : ℝ :=
    (((2 * R + 1 : ℕ) : ℝ) / Real.sqrt (s_pure : ℝ)) * (s_pure.divisors.card : ℝ) *
      Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs s_pure : ℝ) +
    (s_pure.divisors.card : ℝ) ^ 2 *
      (6 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
      (Real.log (q : ℝ) + 1) *
      Real.sqrt ((s_pure : ℝ) * ((s_bad : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))
  have hB_nn : 0 ≤ B := by
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pos)
    positivity
  -- Uniform bound B on any subinterval Icc a u ⊆ S
  have hsub_bound : ∀ a u : ℤ, Finset.Icc a u ⊆ S →
      ‖∑ r ∈ Finset.Icc a u, pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r‖ ≤ B := by
    intro a u hsub
    have hcard_le : (Finset.Icc a u).card ≤ 2 * R + 1 := by
      have hS_sub : S ⊆ Finset.Icc (-(R : ℤ)) (R : ℤ) := Finset.filter_subset _ _
      calc (Finset.Icc a u).card ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ)).card := Finset.card_le_card (hsub.trans hS_sub)
        _ = 2 * R + 1 := by rw [Int.card_Icc]; omega
    have hFour := incomplete_periodic_sum_fourier_bound (q := q) (by omega)
      (pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂) (pairF_periodic Q₀ hs hn₁_pos hn₂_pos B₁ B₂ h₁ h₂) a u
    refine hFour.trans ?_
    refine add_le_add ?_ ?_
    · have h0 := (pair_fhat_bounds Q₀ hs hn₁ hn₂ hcop1 hcop2 B₁ B₂ h₁ h₂ 0).1 rfl
      set M_rem : ℕ := u₁ * u₂ * (s_bad * Nat.lcm (smoothPart n₁ (s * n₂)) (smoothPart n₂ (s * n₁)))
      have hM_rem_pos : 0 < M_rem := Nat.mul_pos (Nat.mul_pos hu1_pos hu2_pos)
        (Nat.mul_pos hsb_pos (Nat.lcm_pos (smoothPart_pos _ _) (smoothPart_pos _ _)))
      have hq_fac : q = s_pure * M_rem := by
        dsimp only [q, M_rem]; rw [hq_eq]; dsimp only [s_pure, s_bad, u₁, u₂]; ring
      have hqR_eq : (q : ℝ) = (s_pure : ℝ) * (M_rem : ℝ) := by rw [hq_fac, Nat.cast_mul]
      have hcardR : ((Finset.Icc a u).card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have halg : ∀ (L_r d_r g_r x_r y_r : ℝ), 0 < x_r → 0 < y_r → 0 ≤ g_r →
          (L_r / (x_r * y_r)) * (d_r * Real.sqrt (g_r * x_r) * y_r) =
          (L_r / Real.sqrt x_r) * d_r * Real.sqrt g_r := by
        intro L_r d_r g_r x_r y_r hx hy hg
        rw [Real.sqrt_mul hg]
        have hx_ne : Real.sqrt x_r ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        have hy_ne : y_r ≠ 0 := hy.ne'
        field_simp [hx.ne', hy_ne, hx_ne]
        rw [Real.sq_sqrt hx.le]; ring
      have h0' : ‖∑ t ∈ Finset.range q, pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ (t : ℤ) * e (-(((0 : ℕ) : ℝ) * (t : ℝ)) / (q : ℝ))‖ ≤
          (s_pure.divisors.card : ℝ) *
            Real.sqrt ((Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs s_pure : ℝ) * (s_pure : ℝ)) *
            (M_rem : ℝ) := h0
      calc (((Finset.Icc a u).card : ℝ) / (q : ℝ)) *
            ‖∑ t ∈ Finset.range q, pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ (t : ℤ) * e (-(((0 : ℕ) : ℝ) * (t : ℝ)) / (q : ℝ))‖
          ≤ (((2 * R + 1 : ℕ) : ℝ) / (q : ℝ)) *
            ((s_pure.divisors.card : ℝ) *
              Real.sqrt ((Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs s_pure : ℝ) * (s_pure : ℝ)) *
              (M_rem : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hcardR (by positivity)) h0' (norm_nonneg _) (by positivity)
        _ = (((2 * R + 1 : ℕ) : ℝ) / Real.sqrt (s_pure : ℝ)) * (s_pure.divisors.card : ℝ) *
              Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs s_pure : ℝ) := by
            rw [hqR_eq]
            exact halg _ _ _ _ _ (by positivity) (by positivity) (by positivity)
    · set Cgeom : ℝ := (s_pure.divisors.card : ℝ) *
        (3 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
        Real.sqrt ((s_pure : ℝ) * ((s_bad : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))
      have hterm : ∀ k ∈ Finset.Ico 1 q,
          (1 / (2 * ((min k (q - k) : ℕ) : ℝ))) *
            ‖∑ t ∈ Finset.range q, pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ (t : ℤ) * e (-((k : ℝ) * (t : ℝ)) / (q : ℝ))‖ ≤
          Cgeom * ((1 / (2 * ((min k (q - k) : ℕ) : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ)) := by
        intro k _
        have hk_bd := (pair_fhat_bounds Q₀ hs hn₁ hn₂ hcop1 hcop2 B₁ B₂ h₁ h₂ k).2
        have hgcd_le :
            Nat.gcd (Nat.gcd k (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs) s_pure *
            Nat.gcd (Nat.gcd k h₁.natAbs) u₁ *
            Nat.gcd (Nat.gcd k h₂.natAbs) u₂ ≤ Nat.gcd k A := by
          have h1 : Nat.gcd (Nat.gcd k (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs) s_pure ≤ Nat.gcd k s_pure :=
            Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k hsp_pos)
              (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
          have h2 : Nat.gcd (Nat.gcd k h₁.natAbs) u₁ ≤ Nat.gcd k u₁ :=
            Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k hu1_pos)
              (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
          have h3 : Nat.gcd (Nat.gcd k h₂.natAbs) u₂ ≤ Nat.gcd k u₂ :=
            Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k hu2_pos)
              (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
          have hmul : Nat.gcd k A = Nat.gcd k s_pure * Nat.gcd k u₁ * Nat.gcd k u₂ := by
            dsimp only [A]
            rw [Nat.Coprime.gcd_mul k (hsp_u2.mul_left hu1_u2), Nat.Coprime.gcd_mul k hsp_u1]
          rw [hmul]
          exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        have hsq_le : Real.sqrt ((Nat.gcd (Nat.gcd k (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs) s_pure : ℝ) *
            (Nat.gcd (Nat.gcd k h₁.natAbs) u₁ : ℝ) *
            (Nat.gcd (Nat.gcd k h₂.natAbs) u₂ : ℝ)) ≤ Real.sqrt (Nat.gcd k A : ℝ) := by
          refine Real.sqrt_le_sqrt ?_
          exact_mod_cast hgcd_le
        have hbd' : ‖∑ t ∈ Finset.range q, pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ (t : ℤ) * e (-((k : ℝ) * (t : ℝ)) / (q : ℝ))‖ ≤
            Cgeom * Real.sqrt (Nat.gcd k A : ℝ) := by
          refine hk_bd.trans ?_
          have hrew : (s_pure.divisors.card : ℝ) * (3 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
              Real.sqrt ((Nat.gcd (Nat.gcd k (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs) s_pure : ℝ) *
                (Nat.gcd (Nat.gcd k h₁.natAbs) u₁ : ℝ) *
                (Nat.gcd (Nat.gcd k h₂.natAbs) u₂ : ℝ)) *
              Real.sqrt ((s_pure : ℝ) * ((s_bad : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)) =
              Cgeom * Real.sqrt ((Nat.gcd (Nat.gcd k (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs) s_pure : ℝ) *
                (Nat.gcd (Nat.gcd k h₁.natAbs) u₁ : ℝ) *
                (Nat.gcd (Nat.gcd k h₂.natAbs) u₂ : ℝ)) := by dsimp only [Cgeom]; ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hbd' (by positivity : 0 ≤ 1 / (2 * ((min k (q - k) : ℕ) : ℝ)))
        linarith
      calc ∑ k ∈ Finset.Ico 1 q, (1 / (2 * ((min k (q - k) : ℕ) : ℝ))) *
              ‖∑ t ∈ Finset.range q, pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ (t : ℤ) * e (-((k : ℝ) * (t : ℝ)) / (q : ℝ))‖
          ≤ ∑ k ∈ Finset.Ico 1 q, Cgeom * ((1 / (2 * ((min k (q - k) : ℕ) : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = Cgeom * ∑ k ∈ Finset.Ico 1 q, (1 / (2 * ((min k (q - k) : ℕ) : ℝ))) * Real.sqrt (Nat.gcd k A : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ Cgeom * ((A.divisors.card : ℝ) * (Real.log (q : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_min_sqrt_gcd_le hq_pos hA_pos hAq) (by positivity)
        _ ≤ (s_pure.divisors.card : ℝ) ^ 2 *
              (6 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
              (Real.log (q : ℝ) + 1) *
              Real.sqrt ((s_pure : ℝ) * ((s_bad : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)) := by
            have hA_div : (A.divisors.card : ℝ) ≤ (s_pure.divisors.card : ℝ) *
                (2 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) := by
              have h1 : A.divisors.card = s_pure.divisors.card * u₁.divisors.card * u₂.divisors.card := by
                dsimp only [A]
                rw [divisors_card_mul_of_coprime (hsp_u2.mul_left hu1_u2), divisors_card_mul_of_coprime hsp_u1]
              have h2 : u₁.divisors.card ≤ 2 ^ u₁.primeFactors.card :=
                squarefree_divisors_card_le (squarefree_coprimePart hn₁ _)
              have h3 : u₂.divisors.card ≤ 2 ^ u₂.primeFactors.card :=
                squarefree_divisors_card_le (squarefree_coprimePart hn₂ _)
              have hnat : A.divisors.card ≤ s_pure.divisors.card * 2 ^ (u₁.primeFactors.card + u₂.primeFactors.card) := by
                rw [h1, pow_add]
                calc s_pure.divisors.card * u₁.divisors.card * u₂.divisors.card
                    ≤ s_pure.divisors.card * 2 ^ u₁.primeFactors.card * 2 ^ u₂.primeFactors.card :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
                  _ = s_pure.divisors.card * (2 ^ u₁.primeFactors.card * 2 ^ u₂.primeFactors.card) := by ring
              exact_mod_cast hnat
            have hlog_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
              have := Real.log_nonneg (by exact_mod_cast hq_pos : (1 : ℝ) ≤ (q : ℝ)); linarith
            calc Cgeom * ((A.divisors.card : ℝ) * (Real.log (q : ℝ) + 1))
                ≤ Cgeom * (((s_pure.divisors.card : ℝ) * (2 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card)) *
                    (Real.log (q : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_div hlog_nn) (by positivity)
              _ = (s_pure.divisors.card : ℝ) ^ 2 *
                    (6 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
                    (Real.log (q : ℝ) + 1) *
                    Real.sqrt ((s_pure : ℝ) * ((s_bad : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)) := by
                  dsimp only [Cgeom]
                  have h6 : (6 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) =
                      (3 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
                      (2 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) := by
                    rw [← mul_pow]; norm_num
                  rw [h6]; ring
  -- Apply interval splitting + Abel summation on each of the two intervals
  obtain ⟨a₁, b₁, a₂, b₂, hS_eq, hdisj⟩ := quad_filter_split_two_Icc Q₀ ha (s : ℤ) R M_lo M_hi
  have hIcc_bd : ∀ a b : ℤ, Finset.Icc a b ⊆ S →
      ‖∑ r ∈ Finset.Icc a b, φ r * pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r‖ ≤ V_φ * B := by
    intro a b hsub
    by_cases hab : a ≤ b
    · have hAbel := abel_summation_Icc_bound φ (pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂) a b hB_nn
        (fun u hu => hsub_bound a u (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hu).2 |>.trans hsub))
      exact hAbel.trans (mul_le_mul_of_nonneg_right (hTV a b hsub hab) hB_nn)
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
      rw [hemp, Finset.sum_empty, norm_zero]
      exact mul_nonneg hV_φ hB_nn
  have hS_eq' : S = Finset.Icc a₁ b₁ ∪ Finset.Icc a₂ b₂ := hS_eq
  rw [hS_eq', Finset.sum_union hdisj]
  have hsub1 : Finset.Icc a₁ b₁ ⊆ S := by rw [hS_eq']; exact Finset.subset_union_left
  have hsub2 : Finset.Icc a₂ b₂ ⊆ S := by rw [hS_eq']; exact Finset.subset_union_right
  calc ‖(∑ r ∈ Finset.Icc a₁ b₁, φ r * pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r) +
          (∑ r ∈ Finset.Icc a₂ b₂, φ r * pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r)‖
      ≤ ‖∑ r ∈ Finset.Icc a₁ b₁, φ r * pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r‖ +
          ‖∑ r ∈ Finset.Icc a₂ b₂, φ r * pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r‖ := norm_add_le _ _
    _ ≤ V_φ * B + V_φ * B := add_le_add (hIcc_bd a₁ b₁ hsub1) (hIcc_bd a₂ b₂ hsub2)
    _ = 2 * V_φ * B := by ring

end Iwaniec1978
