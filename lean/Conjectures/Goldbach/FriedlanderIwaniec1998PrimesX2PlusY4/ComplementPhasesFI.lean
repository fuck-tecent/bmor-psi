import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionRangesFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamCoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSpin2DPVFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped Classical BigOperators

lemma qClean_dvd_cross (z₁ z₂ : GaussianInt) :
    qClean z₁ z₂ ∣ (gCross z₁ z₂).natAbs := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
  unfold qClean
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma complementary_index_range {N D B d : ℕ} (hN : 0 < N) (hD : N ≤ D)
    (hd : d ∣ N) (hb : B < d) :
    N / d ∈ Finset.Icc 1 (D / (B + 1)) := by
  refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hN hd) hb.bot_lt, ?_⟩
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    ((Nat.mul_le_mul_left (N / d) hb).trans ((Nat.div_mul_cancel hd).le.trans hD))

/-- Swap a restricted set of divisors for their complementary divisors in N.
The restriction is recovered exactly by testing membership after the swap. -/
lemma complementary_sum_reindex {N D B : ℕ} (hN : 0 < N) (hD : N ≤ D)
    (s : Finset ℕ) (hs : ∀ d ∈ s, d ∣ N ∧ B < d) (f : ℕ → ℝ) :
    ∑ d ∈ s, f d =
      ∑ k ∈ Finset.Icc 1 (D / (B + 1)),
        if k ∣ N ∧ N / k ∈ s then f (N / k) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun d _ => N / d) (fun k _ => N / k) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdn, hdb⟩ := hs d hd
    refine Finset.mem_filter.mpr ⟨complementary_index_range hN hD hdn hdb, Nat.div_dvd_of_dvd hdn, ?_⟩
    rwa [Nat.div_div_self hdn hN.ne']
  · intro k hk
    exact (Finset.mem_filter.mp hk).2.2
  · intro d hd
    exact Nat.div_div_self (hs d hd).1 hN.ne'
  · intro k hk
    exact Nat.div_div_self (Finset.mem_filter.mp hk).2.1 hN.ne'
  · intro d hd
    rw [Nat.div_div_self (hs d hd).1 hN.ne']

noncomputable def upperDivisorsFI (x : ℝ) (D₁ : ℕ) (z₁ z₂ : GaussianInt) :=
  (qClean z₁ z₂).divisors.filter
    (fun d => (1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d) ∧ largeDThreshold D₁ < d)

noncomputable def upperJacobiFI (x : ℝ) (z₁ z₂ : GaussianInt) (d : ℕ) : ℝ :=
  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) z₁ z₂ p) *
    jacWeight d * (jacobiSym (z₁.re * z₂.re) d : ℝ)

noncomputable def complementaryJacobiFI (x : ℝ) (D₁ k : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  let N := (gCross z₁ z₂).natAbs
  if k ∣ N ∧ N / k ∈ upperDivisorsFI x D₁ z₁ z₂ then upperJacobiFI x z₁ z₂ (N / k)
  else 0

lemma upperJacobi_sum_eq_complement {x δ : ℝ} {D₀ D₁ : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D₁) :
    ∑ d ∈ upperDivisorsFI x D₁ zz.1 zz.2, upperJacobiFI x zz.1 zz.2 d =
      ∑ k ∈ Finset.Icc 1 (D₁ / (largeDThreshold D₁ + 1)), complementaryJacobiFI x D₁ k zz.1 zz.2 := by
  unfold superGoodOffPos at hz
  obtain ⟨hbox, hcut, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hbox
  have hc : gCross zz.1 zz.2 ≠ 0 :=
    abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hcut)
  apply complementary_sum_reindex (B := largeDThreshold D₁)
    (Int.natAbs_pos.mpr hc) (gCross_natAbs_le hz₁ hz₂)
  intro d hd
  obtain ⟨hdq, _, hB⟩ := Finset.mem_filter.mp hd
  exact ⟨dvd_trans (Nat.mem_divisors.mp hdq).1 (qClean_dvd_cross _ _), hB⟩

lemma complementary_range_le (D₁ : ℕ) :
    ((D₁ / (largeDThreshold D₁ + 1) : ℕ) : ℝ) ≤
      (⌈Real.sqrt (D₁ : ℝ)⌉₊ : ℝ) ^ (99 / 100 : ℝ) := by
  let L : ℝ := ⌈Real.sqrt (D₁ : ℝ)⌉₊
  have hL : 0 ≤ L := by unfold L; positivity
  have hD : (D₁ : ℝ) ≤ L ^ 2 := by
    simpa only [Real.sq_sqrt (Nat.cast_nonneg D₁)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil (Real.sqrt (D₁ : ℝ))) 2
  have hB : L ^ (101 / 100 : ℝ) ≤ ((largeDThreshold D₁ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  refine (Nat.cast_div_le ..).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  calc
    (D₁ : ℝ) ≤ L ^ 2 := hD
    _ = L ^ (99 / 100 : ℝ) * L ^ (101 / 100 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg hL (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hL _)

def ComplementaryDispersionBoundFI : Prop :=
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            |∑ u ∈ Finset.Icc 1 (D₁ / (largeDThreshold D₁ + 1)),
              ∑ zz ∈ superGoodOffPos x δ D₀ D₁,
                α zz.1.norm.toNat * α zz.2.norm.toNat *
                  archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                  complementaryJacobiFI x D₁ u zz.1 zz.2| ≤
            (7 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42))

theorem upperD_of_complementary (h : ComplementaryDispersionBoundFI) :
    UpperDDispersionBoundFI := by
  intro δ hδ hδ'
  obtain ⟨X, h16, hbound⟩ := h δ hδ hδ'
  refine ⟨X, h16, ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  have hsum := hbound x hx D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  rw [Finset.sum_comm] at hsum
  refine le_trans (le_of_eq (congrArg abs ?_)) hsum
  refine Finset.sum_congr rfl (fun zz hz => ?_)
  rw [← Finset.mul_sum]
  exact congrArg (fun y : ℝ => _ * y) (upperJacobi_sum_eq_complement hz)

theorem frozen_main_of_middle_complementary (hm : MiddleDDispersionBoundFI)
    (hu : ComplementaryDispersionBoundFI) : FrozenMainStatementFI :=
  frozen_main_of_middle_upper hm (upperD_of_complementary hu)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped Classical BigOperators

/-- A common factor of the two real parts is also a factor of the determinant.
Strip it before applying reciprocity, then move powers of two to the opposite
imaginary parts to preserve the reduced determinant. -/
structure ReducedSpinPair (z₁ z₂ : GaussianInt) where
  g : ℕ
  e₁ : ℕ
  e₂ : ℕ
  w₁ : GaussianInt
  w₂ : GaussianInt
  hg : g = Nat.gcd z₁.re.natAbs z₂.re.natAbs
  gpos : 0 < g
  re₁ : z₁.re = (g : ℤ) * 2 ^ e₁ * w₁.re
  re₂ : z₂.re = (g : ℤ) * 2 ^ e₂ * w₂.re
  im₁ : w₁.im = 2 ^ e₂ * z₁.im
  im₂ : w₂.im = 2 ^ e₁ * z₂.im
  odd₁ : Odd w₁.re.natAbs
  odd₂ : Odd w₂.re.natAbs
  prim₁ : IsPrimitive w₁
  prim₂ : IsPrimitive w₂
  cop : w₁.re.natAbs.Coprime w₂.re.natAbs

private lemma int_odd_part_spin {a : ℤ} (ha : a ≠ 0) :
    ∃ (e : ℕ) (b : ℤ), a = 2 ^ e * b ∧ Odd b.natAbs := by
  obtain ⟨e, u, hu, he⟩ := nat_pos_eq_two_pow_mul_odd (Int.natAbs_pos.mpr ha)
  refine ⟨e, intSign a * u, ?_, ?_⟩
  · have h := intSign_mul_natAbs a
    rw [he.1] at h
    push_cast at h
    exact h.symm.trans (by ring)
  · unfold intSign
    split <;> simpa using hu

private lemma scaled_spin_primitive {a b : ℤ} {v : ℕ} (ha : Odd a.natAbs)
    (hcp : Nat.Coprime a.natAbs b.natAbs) :
    IsPrimitive (⟨a, 2 ^ v * b⟩ : GaussianInt) := by
  change Nat.Coprime a.natAbs (2 ^ v * b).natAbs
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact ((Nat.coprime_two_right.mpr ha).pow_right v).mul_right hcp

theorem reducedSpinPair_nonempty {z₁ z₂ : GaussianInt}
    (hp₁ : IsPrimitive z₁) (hp₂ : IsPrimitive z₂) (hn₁ : z₁.re ≠ 0) (hn₂ : z₂.re ≠ 0) :
    Nonempty (ReducedSpinPair z₁ z₂) := by
  let g := Nat.gcd z₁.re.natAbs z₂.re.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hn₁)
  have ha : (g : ℤ) ∣ z₁.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hb : (g : ℤ) ∣ z₂.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have h₁ := (Int.mul_ediv_cancel' ha).symm
  have h₂ := (Int.mul_ediv_cancel' hb).symm
  obtain ⟨u, a, ha', hao⟩ := int_odd_part_spin (right_ne_zero_of_mul (h₁ ▸ hn₁ : (g : ℤ) * (z₁.re / g) ≠ 0))
  obtain ⟨v, b, hb', hbo⟩ := int_odd_part_spin (right_ne_zero_of_mul (h₂ ▸ hn₂ : (g : ℤ) * (z₂.re / g) ≠ 0))
  have ha₁ : z₁.re = (g : ℤ) * 2 ^ u * a := h₁.trans (by rw [ha', mul_assoc])
  have hb₂ : z₂.re = (g : ℤ) * 2 ^ v * b := h₂.trans (by rw [hb', mul_assoc])
  refine ⟨⟨g, u, v, ⟨a, 2 ^ v * z₁.im⟩, ⟨b, 2 ^ u * z₂.im⟩, rfl, hg,
    ha₁, hb₂, rfl, rfl, hao, hbo, scaled_spin_primitive hao ?_, scaled_spin_primitive hbo ?_, ?_⟩⟩
  · change Nat.Coprime z₁.re.natAbs z₁.im.natAbs at hp₁
    rw [ha₁, Int.natAbs_mul] at hp₁
    exact hp₁.coprime_mul_left
  · change Nat.Coprime z₂.re.natAbs z₂.im.natAbs at hp₂
    rw [hb₂, Int.natAbs_mul] at hp₂
    exact hp₂.coprime_mul_left
  · have hc : Nat.Coprime (z₁.re / g).natAbs (z₂.re / g).natAbs := by
      rw [Int.natAbs_ediv_of_dvd ha, Int.natAbs_ediv_of_dvd hb, Int.natAbs_natCast]
      exact Nat.coprime_div_gcd_div_gcd hg
    rw [ha', hb', Int.natAbs_mul, Int.natAbs_mul] at hc
    exact hc.coprime_mul_left.symm.coprime_mul_left.symm

namespace ReducedSpinPair

variable {z₁ z₂ : GaussianInt} (s : ReducedSpinPair z₁ z₂)

lemma cross_eq : gCross z₁ z₂ = (s.g : ℤ) * gImDet s.w₁ s.w₂ := by
  rw [gImDet_eq, s.im₁, s.im₂]
  unfold gCross
  rw [s.re₁, s.re₂]
  ring

private lemma coprime_re_det {a b : GaussianInt} (ha : IsPrimitive a)
    (hc : a.re.natAbs.Coprime b.re.natAbs) :
    (gImDet a b).natAbs.Coprime a.re.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have hΔ : (p : ℤ) ∣ gImDet a b := Int.natCast_dvd.mpr (dvd_trans hpd (Nat.gcd_dvd_left _ _))
  have hr : (p : ℤ) ∣ a.re := Int.natCast_dvd.mpr (dvd_trans hpd (Nat.gcd_dvd_right _ _))
  have hi : (p : ℤ) ∣ a.im * b.re := by
    rw [gImDet_eq] at hΔ
    exact (dvd_sub_right (dvd_mul_of_dvd_left hr b.im)).mp hΔ
  have hcop : Nat.Coprime a.re.natAbs (a.im * b.re).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.Coprime.mul_right ha hc
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hr) (Int.natCast_dvd.mp hi))

lemma coprime_det : (gImDet s.w₁ s.w₂).natAbs.Coprime s.w₁.re.natAbs ∧
    (gImDet s.w₁ s.w₂).natAbs.Coprime s.w₂.re.natAbs := by
  refine ⟨coprime_re_det s.prim₁ s.cop, ?_⟩
  rw [gImDet_antisymm, Int.natAbs_neg]
  exact coprime_re_det s.prim₂ s.cop.symm

def qrPhase (a b : ℕ) : ℤ := if a % 4 = 3 ∧ b % 4 = 3 then -1 else 1

def spinPhase (d : ℕ) : ℤ :=
  let A := s.w₁.re.natAbs
  let B := s.w₂.re.natAbs
  let σ := intSign (gImDet s.w₁ s.w₂)
  jacobiSym ((2 : ℤ) ^ (s.e₁ + s.e₂)) d *
  jacobiSym (intSign s.w₁.re) d * jacobiSym (intSign s.w₂.re) d *
  qrPhase A d * qrPhase B d * jacobiSym σ A * jacobiSym σ B *
  jacobiSym (-1) A * jacobiSym (intSign s.w₂.re) A *
  jacobiSym (intSign s.w₁.re) B * (-1) ^ (B / 2 * (A / 2))

private lemma signed_jacobi (a : ℤ) (d : ℕ) :
    jacobiSym a d = jacobiSym (intSign a) d * jacobiSym (a.natAbs : ℤ) d := by
  rw [← jacobiSym.mul_left, intSign_mul_natAbs]

lemma determinant_quotient {d u : ℕ} (hc : Nat.Coprime d s.g)
    (hf : (gCross z₁ z₂).natAbs = d * u) :
    s.g ∣ u ∧ (gImDet s.w₁ s.w₂).natAbs = d * (u / s.g) := by
  rw [s.cross_eq, Int.natAbs_mul, Int.natAbs_natCast] at hf
  have hg : s.g ∣ u := hc.symm.dvd_of_dvd_mul_left (hf ▸ dvd_mul_right _ _)
  refine ⟨hg, mul_left_cancel₀ s.gpos.ne' ?_⟩
  rw [hf, mul_left_comm, Nat.mul_div_cancel' hg]

set_option maxHeartbeats 600000 in
theorem jacobi_complement {d u : ℕ} (hd : Odd d) (hc : Nat.Coprime d s.g)
    (hf : (gCross z₁ z₂).natAbs = d * u) :
    jacobiSym (z₁.re * z₂.re) d =
      s.spinPhase d * gSpin s.w₁ * gSpin s.w₂ *
      jacobiSym ((u / s.g : ℕ) : ℤ) s.w₁.re.natAbs *
      jacobiSym ((u / s.g : ℕ) : ℤ) s.w₂.re.natAbs := by
  have hfac := (s.determinant_quotient hc hf).2
  have hdiv : u / s.g ∣ (gImDet s.w₁ s.w₂).natAbs := hfac ▸ dvd_mul_left _ _
  have h₁ := spin_large_d_reciprocity_z1 s.prim₁ s.odd₁ hd hfac
    (s.coprime_det.1.coprime_dvd_left hdiv)
  have h₂ := spin_large_d_reciprocity_z2 s.prim₂ s.odd₂ hd hfac
    (s.coprime_det.2.coprime_dvd_left hdiv)
  have hgsq : jacobiSym (s.g : ℤ) d ^ 2 = 1 :=
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hc.symm)
  have hgs : jacobiSym ((s.g : ℤ) ^ 2) d = 1 := by
    rw [sq, jacobiSym.mul_left, ← sq, hgsq]
  have hab : jacobiSym (s.w₂.re.natAbs : ℤ) s.w₁.re.natAbs *
      jacobiSym (s.w₁.re.natAbs : ℤ) s.w₂.re.natAbs =
        (-1 : ℤ) ^ (s.w₂.re.natAbs / 2 * (s.w₁.re.natAbs / 2)) := by
    have hsq : jacobiSym (s.w₁.re.natAbs : ℤ) s.w₂.re.natAbs ^ 2 = 1 :=
      jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact s.cop)
    rw [jacobiSym.quadratic_reciprocity s.odd₂ s.odd₁, mul_assoc, ← sq, hsq, mul_one]
  have hre : z₁.re * z₂.re = (s.g : ℤ) ^ 2 *
      (2 ^ (s.e₁ + s.e₂) * (s.w₁.re * s.w₂.re)) := by
    rw [s.re₁, s.re₂, pow_add]
    ring
  rw [hre, jacobiSym.mul_left, hgs, one_mul, jacobiSym.mul_left, jacobiSym.mul_left,
    signed_jacobi s.w₁.re d, signed_jacobi s.w₂.re d, h₁, h₂,
    signed_jacobi s.w₂.re s.w₁.re.natAbs, signed_jacobi s.w₁.re s.w₂.re.natAbs]
  unfold spinPhase qrPhase
  dsimp only
  rw [← hab]
  ring

end ReducedSpinPair

lemma upperDivisorsFI_coprime {x : ℝ} {D d : ℕ} {z₁ z₂ : GaussianInt}
    (hd : d ∈ upperDivisorsFI x D z₁ z₂) :
    Odd d ∧ Nat.Coprime d z₁.re.natAbs := by
  have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  constructor
  · apply Odd.of_dvd_nat _ hdiv
    unfold qClean
    exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
      (fun p hp => (Finset.mem_filter.mp hp).2.1)
  · apply Nat.Coprime.coprime_dvd_left hdiv
    unfold qClean
    refine Nat.Coprime.prod_left (fun p hp => ?_)
    obtain ⟨hpf, _, _, hnd⟩ := Finset.mem_filter.mp hp
    exact (Nat.prime_of_mem_primeFactors hpf).coprime_iff_not_dvd.mpr
      (fun h => hnd (Int.natCast_dvd.mpr h))

lemma upperDivisorsFI_nonzero {x : ℝ} {D d : ℕ} {z₁ z₂ : GaussianInt}
    (hd : d ∈ upperDivisorsFI x D z₁ z₂) (hp₂ : IsPrimitive z₂) :
    z₁.re ≠ 0 ∧ z₂.re ≠ 0 := by
  have hgt := (Finset.mem_filter.mp hd).2.1.1
  have hc := (upperDivisorsFI_coprime hd).2
  have hcross : d ∣ (gCross z₁ z₂).natAbs :=
    dvd_trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) (qClean_dvd_cross _ _)
  constructor
  · intro h
    rw [h, Int.natAbs_zero, Nat.coprime_zero_right] at hc
    omega
  · intro h
    have him : z₂.im.natAbs = 1 := by
      change Nat.gcd z₂.re.natAbs z₂.im.natAbs = 1 at hp₂
      simpa [h] using hp₂
    simp only [gCross, h, mul_zero, sub_zero, Int.natAbs_mul, him, mul_one] at hcross
    exact hgt.ne' (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd (dvd_refl d) hcross))

lemma upperDivisorsFI_spin {x : ℝ} {D d u : ℕ} {z₁ z₂ : GaussianInt}
    (s : ReducedSpinPair z₁ z₂) (hd : d ∈ upperDivisorsFI x D z₁ z₂)
    (hf : (gCross z₁ z₂).natAbs = d * u) :
    s.g ∣ u ∧ jacobiSym (z₁.re * z₂.re) d =
      s.spinPhase d * gSpin s.w₁ * gSpin s.w₂ *
      jacobiSym ((u / s.g : ℕ) : ℤ) s.w₁.re.natAbs *
      jacobiSym ((u / s.g : ℕ) : ℤ) s.w₂.re.natAbs := by
  obtain ⟨ho, hcop⟩ := upperDivisorsFI_coprime hd
  have hc : Nat.Coprime d s.g := s.hg.symm ▸ hcop.coprime_dvd_right (Nat.gcd_dvd_left _ z₂.re.natAbs)
  exact ⟨(s.determinant_quotient hc hf).1, s.jacobi_complement ho hc hf⟩

lemma ReducedSpinPair.g_le {x δ : ℝ} {D₀ D₁ : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D₁) (s : ReducedSpinPair zz.1 zz.2) :
    s.g ≤ P0Clean x := by
  unfold superGoodOffPos at hz
  have hr := (Finset.mem_filter.mp hz).2.2.2.1
  by_contra! h
  apply hr s.g h
  rw [s.hg]
  exact ⟨Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _), Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)⟩

noncomputable def complementSpinSymbol (x : ℝ) (D₁ u : ℕ) (z₁ z₂ : GaussianInt) : ℤ :=
  let d := (gCross z₁ z₂).natAbs / u
  if hs : Nonempty (ReducedSpinPair z₁ z₂) then
    let s := Classical.choice hs
    if s.g ≤ P0Clean x ∧ s.g ∣ u ∧ d ∈ upperDivisorsFI x D₁ z₁ z₂ then
      s.spinPhase d * gSpin s.w₁ * gSpin s.w₂ *
        jacobiSym ((u / s.g : ℕ) : ℤ) s.w₁.re.natAbs *
        jacobiSym ((u / s.g : ℕ) : ℤ) s.w₂.re.natAbs
    else 0
  else 0

lemma complementaryJacobiFI_eq_spin {x δ : ℝ} {D₀ D₁ : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D₁) (u : ℕ) :
    let N := (gCross zz.1 zz.2).natAbs
    let d := N / u
    complementaryJacobiFI x D₁ u zz.1 zz.2 =
      if u ∣ N then
        (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
        jacWeight d * (complementSpinSymbol x D₁ u zz.1 zz.2 : ℝ)
      else 0 := by
  intro N d
  by_cases hu : u ∣ N
  · rw [ite_eq_left hu]
    by_cases hd : d ∈ upperDivisorsFI x D₁ zz.1 zz.2
    · obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      have hp₁ := (mem_gBoxAll_iff.mp h₁).1
      have hp₂ := (mem_gBoxAll_iff.mp h₂).1
      obtain ⟨hn₁, hn₂⟩ := upperDivisorsFI_nonzero hd hp₂
      have hpair := reducedSpinPair_nonempty hp₁ hp₂ hn₁ hn₂
      let s := Classical.choice hpair
      obtain ⟨hg, hflip⟩ := upperDivisorsFI_spin s hd (Nat.div_mul_cancel hu).symm
      have hc : complementSpinSymbol x D₁ u zz.1 zz.2 = jacobiSym (zz.1.re * zz.2.re) d := by
        unfold complementSpinSymbol
        dsimp only
        rw [dite_eq_left hpair, ite_eq_left (show s.g ≤ P0Clean x ∧ s.g ∣ u ∧
          d ∈ upperDivisorsFI x D₁ zz.1 zz.2 from ⟨s.g_le hz, hg, hd⟩)]
        exact hflip.symm
      rw [hc]
      unfold complementaryJacobiFI
      dsimp only
      rw [ite_eq_left (And.intro hu hd)]
      rfl
    · have hzero : complementSpinSymbol x D₁ u zz.1 zz.2 = 0 := by
        simp [complementSpinSymbol, d, N] at hd ⊢
        intro _ _ _ hd'
        exact (hd hd').elim
      rw [hzero, Int.cast_zero, mul_zero]
      exact ite_eq_right (fun h => hd h.2)
  · rw [ite_eq_right hu]
    exact ite_eq_right (fun h => hu h.1)

noncomputable def spinSummandFI (x : ℝ) (D₁ u : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  let N := (gCross z₁ z₂).natAbs
  let d := N / u
  if u ∣ N then
    (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) z₁ z₂ p) *
      jacWeight d * (complementSpinSymbol x D₁ u z₁ z₂ : ℝ)
  else 0

def SpinDispersionBoundFI : Prop :=
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            |∑ u ∈ Finset.Icc 1 (D₁ / (largeDThreshold D₁ + 1)),
              ∑ zz ∈ superGoodOffPos x δ D₀ D₁,
                α zz.1.norm.toNat * α zz.2.norm.toNat *
                  archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                  spinSummandFI x D₁ u zz.1 zz.2| ≤
            (7 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42))

theorem complementary_of_spin (h : SpinDispersionBoundFI) : ComplementaryDispersionBoundFI := by
  intro δ hδ hδ'
  obtain ⟨X, h16, hbound⟩ := h δ hδ hδ'
  refine ⟨X, h16, ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  have hsum := hbound x hx D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  refine le_trans (le_of_eq (congrArg abs ?_)) hsum
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun zz hz => ?_))
  exact congrArg (fun y : ℝ => _ * y) (complementaryJacobiFI_eq_spin hz u)

theorem frozen_main_of_middle_spin (hm : MiddleDDispersionBoundFI)
    (hs : SpinDispersionBoundFI) : FrozenMainStatementFI :=
  frozen_main_of_middle_complementary hm (complementary_of_spin hs)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped Classical BigOperators

/-- The two coordinates of a point are reduced modulo this number.
The power of two covers every reduced exponent up to E. -/
def SpinModulusFI (u E : ℕ) : ℕ := u * 2 ^ E * 8

def SpinCongrFI (Q : ℕ) (z w : GaussianInt) : Prop :=
  intSign z.re = intSign w.re ∧ z.re ≡ w.re [ZMOD (Q : ℤ)] ∧ z.im ≡ w.im [ZMOD (Q : ℤ)]

def SpinSupportFI (x : ℝ) (D u : ℕ) (a b : GaussianInt) : Prop :=
  IsPrimitive a ∧ IsPrimitive b ∧ u ∣ (gCross a b).natAbs ∧
  (gCross a b).natAbs / u ∈ upperDivisorsFI x D a b ∧
  Nat.gcd a.re.natAbs b.re.natAbs ≤ P0Clean x

/-- The even real part is allowed. Multiplicativity in the denominator
recovers the spin at the original point, with a local correction. -/
theorem SpinPullbackFI {z w : GaussianInt} {g e f : ℕ}
    (hp : IsPrimitive z) (hg : 0 < g) (ho : Odd w.re.natAbs)
    (hr : z.re = (g : ℤ) * 2 ^ e * w.re) (hi : w.im = 2 ^ f * z.im) :
    gSpin w = jacobiSym (2 : ℤ) w.re.natAbs ^ f *
      jacobiSym z.im (g * 2 ^ e) * gSpin z := by
  have hn : z.re.natAbs = (g * 2 ^ e) * w.re.natAbs := by
    rw [hr, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rfl
  have hc : Nat.Coprime z.re.natAbs z.im.natAbs := hp
  rw [hn] at hc
  have hs : jacobiSym z.im (g * 2 ^ e) ^ 2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_def, Int.natAbs_natCast]
    exact hc.coprime_mul_right.symm
  unfold gSpin
  rw [hi, hn, jacobiSym.mul_left, jacobiSym.pow_left,
    jacobiSym.mul_right' z.im (by positivity) ho.pos.ne', mul_assoc, ← mul_assoc
      (jacobiSym z.im (g * 2 ^ e)), ← sq, hs, one_mul]

namespace ReducedSpinPair

variable {a b : GaussianInt} (s : ReducedSpinPair a b)

/-- Residual coefficient after extracting the two original spins. -/
def SpinCoefficientFI (d u : ℕ) : ℤ :=
  s.spinPhase d *
    (jacobiSym 2 s.w₁.re.natAbs ^ s.e₂ * jacobiSym a.im (s.g * 2 ^ s.e₁)) *
    (jacobiSym 2 s.w₂.re.natAbs ^ s.e₁ * jacobiSym b.im (s.g * 2 ^ s.e₂)) *
    jacobiSym ((u / s.g : ℕ) : ℤ) s.w₁.re.natAbs *
    jacobiSym ((u / s.g : ℕ) : ℤ) s.w₂.re.natAbs

theorem SpinPullbackPairFI {x : ℝ} {D d u : ℕ}
    (ha : IsPrimitive a) (hb : IsPrimitive b) (hd : d ∈ upperDivisorsFI x D a b)
    (hf : (gCross a b).natAbs = d * u) :
    jacobiSym (a.re * b.re) d = s.SpinCoefficientFI d u * gSpin a * gSpin b := by
  rw [(upperDivisorsFI_spin s hd hf).2, SpinPullbackFI ha s.gpos s.odd₁ s.re₁ s.im₁,
    SpinPullbackFI hb s.gpos s.odd₂ s.re₂ s.im₂]
  unfold SpinCoefficientFI
  ac_rfl

end ReducedSpinPair

theorem SpinSupportFI.Extract {x : ℝ} {D u : ℕ} {a b : GaussianInt}
    (h : SpinSupportFI x D u a b) :
    ∃ s : ReducedSpinPair a b, s.g ∣ u ∧
      complementSpinSymbol x D u a b = jacobiSym (a.re * b.re) ((gCross a b).natAbs / u) ∧
      complementSpinSymbol x D u a b =
        s.SpinCoefficientFI ((gCross a b).natAbs / u) u * gSpin a * gSpin b := by
  obtain ⟨ha, hb, hu, hd, hg⟩ := h
  obtain ⟨hn, hm⟩ := upperDivisorsFI_nonzero hd hb
  have hs := reducedSpinPair_nonempty ha hb hn hm
  let s := Classical.choice hs
  have hf := (Nat.div_mul_cancel hu).symm
  obtain ⟨hgu, heq⟩ := upperDivisorsFI_spin s hd hf
  have hle : s.g ≤ P0Clean x := s.hg.symm ▸ hg
  have hsym : complementSpinSymbol x D u a b =
      jacobiSym (a.re * b.re) ((gCross a b).natAbs / u) := by
    unfold complementSpinSymbol
    dsimp only
    rw [dite_eq_left hs, ite_eq_left (And.intro hle (And.intro hgu hd))]
    exact heq.symm
  exact ⟨s, hgu, hsym, hsym.trans (s.SpinPullbackPairFI ha hb hd hf)⟩

private lemma SpinSignMulFI {g : ℤ} (hg : 0 < g) (a : ℤ) :
    intSign (g * a) = intSign a := by
  simp [intSign, mul_nonneg_iff_of_pos_left hg]

private lemma SpinAbsModFI {Q : ℕ} {a b : ℤ}
    (hs : intSign a = intSign b) (hc : a ≡ b [ZMOD (Q : ℤ)]) :
    a.natAbs ≡ b.natAbs [MOD Q] := by
  apply Int.natCast_modEq_iff.mp
  rw [Int.natCast_natAbs, Int.natCast_natAbs]
  unfold intSign at hs
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := by by_contra hn; norm_num [ha, hn] at hs
    simpa [abs_of_nonneg ha, abs_of_nonneg hb] using hc
  · have hb : ¬ 0 ≤ b := by intro hn; norm_num [ha, hn] at hs
    simpa [abs_of_neg (lt_of_not_ge ha), abs_of_neg (lt_of_not_ge hb)] using hc.neg

private lemma SpinGcdDvdFI {a b c d Q : ℕ}
    (ha : a ≡ c [MOD Q]) (hb : b ≡ d [MOD Q]) (hg : Nat.gcd a b ∣ Q) :
    Nat.gcd a b ∣ Nat.gcd c d :=
  Nat.dvd_gcd ((ha.dvd_iff hg).mp (Nat.gcd_dvd_left _ _))
    ((hb.dvd_iff hg).mp (Nat.gcd_dvd_right _ _))

private lemma SpinScaleDvdFI {u g E e : ℕ} (hg : g ∣ u) (he : e ≤ E) :
    (g * 2 ^ e) * (8 * (u / g)) ∣ SpinModulusFI u E := by
  rw [show g * 2 ^ e * (8 * (u / g)) = g * (u / g) * 2 ^ e * 8 by ring,
    Nat.mul_div_cancel' hg]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left u (pow_dvd_pow 2 he)) 8

private lemma SpinExpLeFI {a g E e : ℕ} (h : ¬ 2 ^ (E + 1) ∣ g * 2 ^ e * a) :
    e ≤ E := by
  by_contra! he
  exact h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 he) g) a)

private lemma SpinExpCompareFI {a b g e f u E : ℕ} (hg : 0 < g) (hgu : g ∣ u)
    (ha : Odd a) (he : e ≤ E)
    (hc : g * 2 ^ e * a ≡ g * 2 ^ f * b [MOD SpinModulusFI u E]) :
    f ≤ e := by
  by_contra! hlt
  have hd : g * 2 ^ (e + 1) ∣ SpinModulusFI u E := by
    refine dvd_trans ?_ (SpinScaleDvdFI hgu he)
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _)
  have hp := (hc.dvd_iff hd).mpr
    (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 hlt)) b)
  rw [pow_succ, ← mul_assoc] at hp
  have ha' : 2 ∣ a := Nat.dvd_of_mul_dvd_mul_left (by positivity) hp
  have h1 := Nat.odd_iff.mp ha
  rw [Nat.mod_eq_zero_of_dvd ha'] at h1
  contradiction

private lemma SpinReducedCongrFI {a b g e f u E : ℕ} (hg : 0 < g) (hgu : g ∣ u)
    (ha : Odd a) (hb : Odd b) (he : e ≤ E) (hf : f ≤ E)
    (hc : g * 2 ^ e * a ≡ g * 2 ^ f * b [MOD SpinModulusFI u E]) :
    e = f ∧ a ≡ b [MOD 8 * (u / g)] := by
  have hef := le_antisymm (SpinExpCompareFI hg hgu hb hf hc.symm)
    (SpinExpCompareFI hg hgu ha he hc)
  subst f
  exact ⟨rfl, Nat.ModEq.mul_left_cancel' (by positivity)
    (hc.of_dvd (SpinScaleDvdFI hgu he))⟩

private lemma SpinJacRightFI {a b : ℕ} {c : ℤ} (ha : Odd a) (hb : Odd b)
    (hc : a ≡ b [MOD 4 * c.natAbs]) : jacobiSym c a = jacobiSym c b := by
  rw [jacobiSym.mod_right c ha, jacobiSym.mod_right c hb, show a % (4 * c.natAbs) =
    b % (4 * c.natAbs) from hc]

private lemma SpinJacSignFI {a b : ℕ} {c : ℤ} (ha : Odd a) (hb : Odd b)
    (hc : a ≡ b [MOD 8]) : jacobiSym (intSign c) a = jacobiSym (intSign c) b := by
  apply SpinJacRightFI ha hb
  apply hc.of_dvd
  unfold intSign
  split <;> decide

private lemma SpinJacTwoFI {a b : ℕ} (ha : Odd a) (hb : Odd b) (hc : a ≡ b [MOD 8]) :
    jacobiSym 2 a = jacobiSym 2 b := SpinJacRightFI ha hb hc

private lemma SpinRecipModFI {a b c d : ℕ} (ha : a ≡ c [MOD 8]) (hb : b ≡ d [MOD 8]) :
    (-1 : ℤ) ^ (b / 2 * (a / 2)) = (-1 : ℤ) ^ (d / 2 * (c / 2)) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (d / 2 * (c / 2))]
  congr 1
  exact Nat.ModEq.mul (show b / 2 ≡ d / 2 [MOD 2] by unfold Nat.ModEq at *; omega)
    (show a / 2 ≡ c / 2 [MOD 2] by unfold Nat.ModEq at *; omega)

private lemma SpinQrModFI {a b c d : ℕ} (ha : a ≡ c [MOD 8]) (hb : b ≡ d [MOD 8]) :
    ReducedSpinPair.qrPhase a b = ReducedSpinPair.qrPhase c d := by
  unfold ReducedSpinPair.qrPhase
  rw [show a % 4 = c % 4 from ha.of_dvd (by decide),
      show b % 4 = d % 4 from hb.of_dvd (by decide)]

def SpinLowFI (E : ℕ) (z : GaussianInt) : Prop := ¬ 2 ^ (E + 1) ∣ z.re.natAbs

private lemma SpinCoordinateFI {a c w v : GaussianInt} {g g' e f u E : ℕ}
    (hg : 0 < g) (hgu : g ∣ u) (hgg : g = g')
    (ha : SpinLowFI E a) (hc : SpinLowFI E c)
    (hwa : a.re = (g : ℤ) * 2 ^ e * w.re) (hvc : c.re = (g' : ℤ) * 2 ^ f * v.re)
    (hw : Odd w.re.natAbs) (hv : Odd v.re.natAbs)
    (hac : SpinCongrFI (SpinModulusFI u E) a c) :
    e = f ∧ intSign w.re = intSign v.re ∧ w.re.natAbs ≡ v.re.natAbs [MOD 8] ∧
    jacobiSym a.im (g * 2 ^ e) = jacobiSym c.im (g' * 2 ^ f) ∧
    jacobiSym ((u / g : ℕ) : ℤ) w.re.natAbs = jacobiSym ((u / g' : ℕ) : ℤ) v.re.natAbs := by
  subst g'
  have hs := hac.1
  rw [hwa, hvc, SpinSignMulFI (by positivity), SpinSignMulFI (by positivity)] at hs
  have hm := SpinAbsModFI hac.1 hac.2.1
  unfold SpinLowFI at ha hc
  simp only [hwa, hvc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at ha hc hm
  have he := SpinExpLeFI ha
  obtain ⟨hef, hq⟩ := SpinReducedCongrFI hg hgu hw hv he (SpinExpLeFI hc) hm
  subst f
  have hd : 8 ∣ 8 * (u / g) := dvd_mul_right _ _
  refine ⟨rfl, hs, hq.of_dvd hd, ?_, ?_⟩
  · have hdiv : g * 2 ^ e ∣ SpinModulusFI u E :=
      dvd_trans (dvd_mul_right _ _) (SpinScaleDvdFI hgu he)
    exact jacobiSym.mod_left' (hac.2.2.of_dvd (Int.natCast_dvd_natCast.mpr hdiv))
  · apply SpinJacRightFI hw hv
    rw [Int.natAbs_natCast]
    exact hq.of_dvd (Nat.mul_dvd_mul_right (by decide : 4 ∣ 8) _)

private lemma SpinDetCongrFI {a b c d : GaussianInt} {u E : ℕ} (hu : 0 < u)
    (hac : SpinCongrFI (SpinModulusFI u E) a c) (hbd : SpinCongrFI (SpinModulusFI u E) b d)
    (hs : intSign (gCross a b) = intSign (gCross c d))
    (hab : u ∣ (gCross a b).natAbs) (hcd : u ∣ (gCross c d).natAbs) :
    (gCross a b).natAbs / u ≡ (gCross c d).natAbs / u [MOD 8] := by
  have hm := SpinAbsModFI hs ((hac.2.1.mul hbd.2.2).sub (hac.2.2.mul hbd.2.1))
  apply Nat.ModEq.mul_left_cancel' hu.ne'
  rw [Nat.mul_div_cancel' hab, Nat.mul_div_cancel' hcd]
  exact hm.of_dvd (Nat.mul_dvd_mul_right (dvd_mul_right u (2 ^ E)) 8)

namespace ReducedSpinPair

private lemma SpinPhaseCongrFI {a b c d : GaussianInt} (s : ReducedSpinPair a b)
    (t : ReducedSpinPair c d) {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hmn : m ≡ n [MOD 8]) (he : s.e₁ = t.e₁) (hf : s.e₂ = t.e₂)
    (ha : intSign s.w₁.re = intSign t.w₁.re) (hb : intSign s.w₂.re = intSign t.w₂.re)
    (hA : s.w₁.re.natAbs ≡ t.w₁.re.natAbs [MOD 8])
    (hB : s.w₂.re.natAbs ≡ t.w₂.re.natAbs [MOD 8])
    (hs : intSign (gCross a b) = intSign (gCross c d)) :
    s.spinPhase m = t.spinPhase n := by
  rw [s.cross_eq, t.cross_eq, SpinSignMulFI (Int.natCast_pos.mpr s.gpos),
    SpinSignMulFI (Int.natCast_pos.mpr t.gpos)] at hs
  unfold spinPhase
  dsimp only
  rw [jacobiSym.pow_left, jacobiSym.pow_left, SpinJacTwoFI hm hn hmn, he, hf, ha, hb, hs,
    SpinJacSignFI (c := t.w₁.re) hm hn hmn, SpinJacSignFI (c := t.w₂.re) hm hn hmn,
    SpinQrModFI hA hmn, SpinQrModFI hB hmn,
    SpinJacSignFI (c := gImDet t.w₁ t.w₂) s.odd₁ t.odd₁ hA,
    SpinJacSignFI (c := gImDet t.w₁ t.w₂) s.odd₂ t.odd₂ hB,
    SpinJacRightFI (c := -1) s.odd₁ t.odd₁ (hA.of_dvd (by decide)),
    SpinJacSignFI (c := t.w₂.re) s.odd₁ t.odd₁ hA,
    SpinJacSignFI (c := t.w₁.re) s.odd₂ t.odd₂ hB, SpinRecipModFI hA hB]

end ReducedSpinPair

theorem ReducedSpinPair.SpinCoefficientCongrFI {a b c d : GaussianInt}
    (s : ReducedSpinPair a b) (t : ReducedSpinPair c d) {x : ℝ} {D u E : ℕ}
    (hu : 0 < u) (hab : SpinSupportFI x D u a b) (hcd : SpinSupportFI x D u c d)
    (ha : SpinLowFI E a) (hb : SpinLowFI E b) (hc : SpinLowFI E c) (hd : SpinLowFI E d)
    (hac : SpinCongrFI (SpinModulusFI u E) a c) (hbd : SpinCongrFI (SpinModulusFI u E) b d)
    (hs : intSign (gCross a b) = intSign (gCross c d)) :
    s.SpinCoefficientFI ((gCross a b).natAbs / u) u =
    t.SpinCoefficientFI ((gCross c d).natAbs / u) u := by
  have hm := hab.2.2.2.1
  have hn := hcd.2.2.2.1
  have hgu := (upperDivisorsFI_spin s hm (Nat.div_mul_cancel hab.2.2.1).symm).1
  have hgu' := (upperDivisorsFI_spin t hn (Nat.div_mul_cancel hcd.2.2.1).symm).1
  have hq : u ∣ SpinModulusFI u E := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hgg : s.g = t.g := by
    rw [s.hg] at hgu ⊢
    rw [t.hg] at hgu' ⊢
    have h₁ := SpinAbsModFI hac.1 hac.2.1
    have h₂ := SpinAbsModFI hbd.1 hbd.2.1
    exact Nat.dvd_antisymm (SpinGcdDvdFI h₁ h₂ (hgu.trans hq))
      (SpinGcdDvdFI h₁.symm h₂.symm (hgu'.trans hq))
  obtain ⟨he, hs₁, hA, hi₁, hu₁⟩ := SpinCoordinateFI s.gpos hgu hgg ha hc
    s.re₁ t.re₁ s.odd₁ t.odd₁ hac
  obtain ⟨hf, hs₂, hB, hi₂, hu₂⟩ := SpinCoordinateFI s.gpos hgu hgg hb hd
    s.re₂ t.re₂ s.odd₂ t.odd₂ hbd
  have hmn := SpinDetCongrFI hu hac hbd hs hab.2.2.1 hcd.2.2.1
  have hp := s.SpinPhaseCongrFI t (upperDivisorsFI_coprime hm).1
    (upperDivisorsFI_coprime hn).1 hmn he hf hs₁ hs₂ hA hB hs
  unfold ReducedSpinPair.SpinCoefficientFI
  rw [hp, hi₁, hi₂, hu₁, hu₂, he, hf,
    SpinJacTwoFI s.odd₁ t.odd₁ hA, SpinJacTwoFI s.odd₂ t.odd₂ hB]

/-- Three signs and four residue classes. Neither the gcd nor the two
exponents need independent indices. -/
abbrev SpinClassFI (Q : ℕ) := Bool × (Bool × ZMod Q × ZMod Q) × (Bool × ZMod Q × ZMod Q)

def SpinPointFI (Q : ℕ) (a : GaussianInt) : Bool × ZMod Q × ZMod Q :=
  (decide (0 ≤ a.re), a.re, a.im)

def SpinIndexFI (Q : ℕ) (a b : GaussianInt) : SpinClassFI Q :=
  (decide (0 ≤ gCross a b), SpinPointFI Q a, SpinPointFI Q b)

theorem SpinClassCardFI (Q : ℕ) [NeZero Q] :
    Fintype.card (SpinClassFI Q) = 8 * Q ^ 4 := by
  simp only [SpinClassFI, Fintype.card_prod, Fintype.card_bool, ZMod.card]
  ring

private lemma SpinBoolFI {a b : ℤ} (h : decide (0 ≤ a) = decide (0 ≤ b)) :
    intSign a = intSign b := by
  unfold intSign
  simp only [decide_eq_decide] at h
  simp only [h]

private lemma SpinPointCongrFI {Q : ℕ} {a c : GaussianInt}
    (h : SpinPointFI Q a = SpinPointFI Q c) : SpinCongrFI Q a c := by
  simp only [SpinPointFI, Prod.mk.injEq] at h
  exact ⟨SpinBoolFI h.1, (ZMod.intCast_eq_intCast_iff _ _ Q).mp h.2.1,
    (ZMod.intCast_eq_intCast_iff _ _ Q).mp h.2.2⟩

def SpinCellFI (x : ℝ) (D u E : ℕ) (j : SpinClassFI (SpinModulusFI u E))
    (a b : GaussianInt) : Prop :=
  SpinSupportFI x D u a b ∧ SpinLowFI E a ∧ SpinLowFI E b ∧
    SpinIndexFI (SpinModulusFI u E) a b = j

private lemma SpinJacAbsFI (a : ℤ) (b : ℕ) : |jacobiSym a b| ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> rw [h] <;> norm_num

/-- A whole congruence class has a single bounded coefficient on its
admissible pairs, including the case of opposite parities. -/
theorem SpinCellConstantFI (x : ℝ) (D u E : ℕ) (hu : 0 < u)
    (j : SpinClassFI (SpinModulusFI u E)) :
    ∃ k : ℤ, |k| ≤ 1 ∧ ∀ a b, SpinCellFI x D u E j a b →
      complementSpinSymbol x D u a b = k * gSpin a * gSpin b := by
  by_cases h : ∃ a b, SpinCellFI x D u E j a b
  · obtain ⟨a, b, hab, ha, hb, hj⟩ := h
    obtain ⟨s, _, hs, he⟩ := hab.Extract
    refine ⟨s.SpinCoefficientFI ((gCross a b).natAbs / u) u, ?_, ?_⟩
    · have heq : s.SpinCoefficientFI ((gCross a b).natAbs / u) u =
          jacobiSym (a.re * b.re) ((gCross a b).natAbs / u) * gSpin a * gSpin b := by
        rw [← hs, he]
        conv_lhs =>
          rw [← mul_one (s.SpinCoefficientFI _ _), ← gSpin_sq_eq_one hab.1,
            ← mul_one (gSpin a ^ 2), ← gSpin_sq_eq_one hab.2.1]
        ring
      rw [heq, abs_mul, abs_mul]
      have hmul : ∀ z w : ℤ, |z| ≤ 1 → |w| ≤ 1 → |z| * |w| ≤ 1 :=
        fun _ _ hz hw => (mul_le_mul hz hw (abs_nonneg _) zero_le_one).trans (by simp)
      exact (mul_le_mul (hmul _ _ (SpinJacAbsFI _ _) (SpinJacAbsFI _ _))
        (SpinJacAbsFI b.im b.re.natAbs) (abs_nonneg _) zero_le_one).trans (by simp)
    · rintro c d ⟨hcd, hc, hd, hj'⟩
      obtain ⟨t, _, _, ht⟩ := hcd.Extract
      have hi := hj.trans hj'.symm
      simp only [SpinIndexFI, Prod.mk.injEq] at hi
      rw [ht, s.SpinCoefficientCongrFI t hu hab hcd ha hb hc hd
        (SpinPointCongrFI hi.2.1) (SpinPointCongrFI hi.2.2) (SpinBoolFI hi.1)]
  · exact ⟨0, by norm_num, fun a b hab => (h ⟨a, b, hab⟩).elim⟩

noncomputable def SpinCellWeightFI (x : ℝ) (D u E : ℕ) (hu : 0 < u)
    (j : SpinClassFI (SpinModulusFI u E)) : ℤ :=
  Classical.choose (SpinCellConstantFI x D u E hu j)

lemma SpinCellWeightBoundFI (x : ℝ) (D u E : ℕ) (hu : 0 < u)
    (j : SpinClassFI (SpinModulusFI u E)) :
    |(SpinCellWeightFI x D u E hu j : ℝ)| ≤ 1 := by
  exact_mod_cast (Classical.choose_spec (SpinCellConstantFI x D u E hu j)).1

theorem SpinCellFI.Separate {x : ℝ} {D u E : ℕ} {j : SpinClassFI (SpinModulusFI u E)}
    {a b : GaussianInt} (h : SpinCellFI x D u E j a b) (hu : 0 < u) :
    complementSpinSymbol x D u a b = SpinCellWeightFI x D u E hu j * gSpin a * gSpin b :=
  (Classical.choose_spec (SpinCellConstantFI x D u E hu j)).2 a b h

/-- The one-point function passed to the congruence-sector spin bound. -/
noncomputable def SpinSingleWeightFI {Q : ℕ} (i : Bool × ZMod Q × ZMod Q)
    (α : ℕ → ℝ) (a : GaussianInt) : ℝ :=
  if SpinPointFI Q a = i then α a.norm.toNat * (gSpin a : ℝ) else 0

def SpinClassesFI (u E : ℕ) (hu : 0 < u) : Finset (SpinClassFI (SpinModulusFI u E)) := by
  haveI : NeZero (SpinModulusFI u E) := ⟨by unfold SpinModulusFI; positivity⟩
  exact Finset.univ

lemma SpinClassesSizeFI (u E : ℕ) (hu : 0 < u) :
    (SpinClassesFI u E hu).card = 8 * (SpinModulusFI u E) ^ 4 := by
  have : NeZero (SpinModulusFI u E) := ⟨by unfold SpinModulusFI; positivity⟩
  exact Finset.card_univ.trans (SpinClassCardFI _)

/-- The remaining local weight, including the divisor tests and determinant sign. -/
noncomputable def SpinOuterFI (x : ℝ) (D u : ℕ) (σ : Bool) (a b : GaussianInt) : ℝ :=
  let d := (gCross a b).natAbs / u
  if decide (0 ≤ gCross a b) = σ ∧ u ∣ (gCross a b).natAbs ∧ d ∈ upperDivisorsFI x D a b then
    (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) a b p) *
      jacWeight d
  else 0

theorem SpinSummandSeparatedFI {x δ : ℝ} {D₀ D u E : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D) (hu : 0 < u)
    (ha : SpinLowFI E zz.1) (hb : SpinLowFI E zz.2) (α : ℕ → ℝ) :
    α zz.1.norm.toNat * α zz.2.norm.toNat * spinSummandFI x D u zz.1 zz.2 =
      ∑ j ∈ SpinClassesFI u E hu, (SpinCellWeightFI x D u E hu j : ℝ) *
        SpinOuterFI x D u j.1 zz.1 zz.2 *
        SpinSingleWeightFI j.2.1 α zz.1 * SpinSingleWeightFI j.2.2 α zz.2 := by
  have : NeZero (SpinModulusFI u E) := ⟨by unfold SpinModulusFI; positivity⟩
  let i := SpinIndexFI (SpinModulusFI u E) zz.1 zz.2
  rw [Finset.sum_eq_single_of_mem i (by unfold SpinClassesFI; exact Finset.mem_univ _)]
  · have hc : spinSummandFI x D u zz.1 zz.2 = complementaryJacobiFI x D u zz.1 zz.2 :=
      (complementaryJacobiFI_eq_spin hz u).symm
    have hi₁ : SpinSingleWeightFI i.2.1 α zz.1 =
        α zz.1.norm.toNat * (gSpin zz.1 : ℝ) := ite_eq_left rfl
    have hi₂ : SpinSingleWeightFI i.2.2 α zz.2 =
        α zz.2.norm.toNat * (gSpin zz.2 : ℝ) := ite_eq_left rfl
    rw [hi₁, hi₂]
    by_cases ht : u ∣ (gCross zz.1 zz.2).natAbs ∧
        (gCross zz.1 zz.2).natAbs / u ∈ upperDivisorsFI x D zz.1 zz.2
    · obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      have hp₁ := (mem_gBoxAll_iff.mp hz₁).1
      have hp₂ := (mem_gBoxAll_iff.mp hz₂).1
      obtain ⟨hn, hm⟩ := upperDivisorsFI_nonzero ht.2 hp₂
      obtain ⟨s⟩ := reducedSpinPair_nonempty hp₁ hp₂ hn hm
      have hg := s.g_le hz
      rw [s.hg] at hg
      have hcell : SpinCellFI x D u E i zz.1 zz.2 :=
        ⟨⟨hp₁, hp₂, ht.1, ht.2, hg⟩, ha, hb, rfl⟩
      unfold spinSummandFI SpinOuterFI
      dsimp only
      rw [ite_eq_left ht.1, ite_eq_left (And.intro (show decide (0 ≤ gCross zz.1 zz.2) = i.1 from rfl) ht),
        hcell.Separate hu, Int.cast_mul, Int.cast_mul]
      ring
    · rw [hc]
      unfold complementaryJacobiFI SpinOuterFI
      dsimp only
      rw [ite_eq_right ht, ite_eq_right (fun h => ht h.2)]
      ring
  · rintro ⟨σ, j, k⟩ _ hne
    unfold SpinSingleWeightFI SpinOuterFI
    dsimp only
    split_ifs with hs h₁ h₂ <;> simp
    exact (hne (Prod.ext hs.1.symm (Prod.ext h₁.symm h₂.symm))).elim

noncomputable def SpinSectorWeightFI {Q : ℕ} (i : Bool × ZMod Q × ZMod Q)
    (α : ℕ → ℝ) (l r : ℝ) (a : GaussianInt) : ℝ :=
  if l ≤ Complex.arg (gToComplex a) ∧ Complex.arg (gToComplex a) ≤ r then
    SpinSingleWeightFI i α a
  else 0

private lemma SpinPointIffFI {Q : ℕ} [NeZero Q] (z : GaussianInt)
    (s : Bool) (a b : ZMod Q) :
    SpinPointFI Q z = (s, a, b) ↔
      decide (0 ≤ z.re) = s ∧ (Q : ℤ) ∣ (z.re - a.val) ∧ (Q : ℤ) ∣ (z.im - b.val) := by
  have h (m : ℤ) (u : ZMod Q) : (m : ZMod Q) = u ↔ (Q : ℤ) ∣ (m - u.val) := by
    rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff, eq_comm]
    simp
  simp only [SpinPointFI, Prod.mk.injEq, h]

private lemma SpinArgFI (a : GaussianInt) :
    0 ≤ a.re ↔ -(Real.pi / 2) ≤ Complex.arg (gToComplex a) ∧
      Complex.arg (gToComplex a) ≤ Real.pi / 2 := by
  rw [← abs_le, Complex.abs_arg_le_pi_div_two_iff]
  change 0 ≤ a.re ↔ (0 : ℝ) ≤ (a.re : ℝ)
  constructor <;> intro h <;> exact_mod_cast h

/-- A sign restriction costs at most two applications of the original sector bound. -/
theorem SpinSectorTransferFI {Q : ℕ} [NeZero Q] {S : Finset GaussianInt}
    {α : ℕ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ (a b : ℤ) (l r : ℝ), |∑ z ∈ S,
      if (Q : ℤ) ∣ (z.re - a) ∧ (Q : ℤ) ∣ (z.im - b) ∧
          l ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ r
      then α z.norm.toNat * (gSpin z : ℝ) else 0| ≤ B)
    (i : Bool × ZMod Q × ZMod Q) (l r : ℝ) :
    |∑ z ∈ S, SpinSectorWeightFI i α l r z| ≤ 2 * B := by
  rcases i with ⟨s, a, b⟩
  let f := fun (u v : ℝ) (z : GaussianInt) =>
    if (Q : ℤ) ∣ (z.re - a.val) ∧ (Q : ℤ) ∣ (z.im - b.val) ∧
        u ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ v
      then α z.norm.toNat * (gSpin z : ℝ) else 0
  let L := max l (-(Real.pi / 2))
  let R := min r (Real.pi / 2)
  have hp (z : GaussianInt) :
      SpinSectorWeightFI (true, a, b) α l r z = f L R z := by
    simp only [SpinSectorWeightFI, SpinSingleWeightFI, SpinPointIffFI, decide_eq_true_eq,
      SpinArgFI, f, L, R, max_le_iff, le_min_iff]
    split_ifs <;> first | rfl | grind
  cases s
  · have hn (z : GaussianInt) :
        SpinSectorWeightFI (false, a, b) α l r z = f l r z - f L R z := by
      rw [← hp z]
      simp only [SpinSectorWeightFI, SpinSingleWeightFI, SpinPointIffFI, f,
        decide_eq_false_iff_not, decide_eq_true_eq]
      split_ifs <;> grind
    simp_rw [hn]
    rw [Finset.sum_sub_distrib, two_mul]
    exact (abs_sub _ _).trans (add_le_add (h a.val b.val l r) (h a.val b.val L R))
  · simp_rw [hp]
    exact (h a.val b.val L R).trans (by linarith)

/-- Uniform log-power saving for each extracted one-point weight. -/
theorem SpinSectorLogFI (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D Q : ℕ) (α : ℕ → ℝ) (i : Bool × ZMod Q × ZMod Q) (l r : ℝ),
        2 ≤ D₀ → D₀ ≤ D → x ^ ((1 : ℝ) / 5) ≤ (D₀ : ℝ) → (D : ℝ) ≤ x →
        1 ≤ Q → (Q : ℝ) ≤ (Real.log x) ^ A →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D α →
        |∑ z ∈ gBoxPrimary D₀ D, SpinSectorWeightFI i α l r z| ≤
          C * (D : ℝ) / (Real.log x) ^ B := by
  obtain ⟨C, hC, h⟩ := primeFactored_gBoxPrimary_spin_congr_sector_log_le A B hA hB
  refine ⟨2 * C, by positivity, ?_⟩
  intro x hx D₀ D Q α i l r hD₀ hD hlo hhi hQ hQ' hα
  have : NeZero Q := ⟨by omega⟩
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [mul_assoc, mul_div_assoc]
  exact SpinSectorTransferFI (by positivity)
    (fun a b u v => h x hx D₀ D Q α a b u v hD₀ hD hlo hhi hQ hQ' hα) i l r

noncomputable def SpinHighPairsFI (x δ : ℝ) (D₀ D E : ℕ) :=
  (superGoodOffPos x δ D₀ D).filter (fun zz => ¬ (SpinLowFI E zz.1 ∧ SpinLowFI E zz.2))

noncomputable def SpinLowPairsFI (x δ : ℝ) (D₀ D E : ℕ) :=
  (superGoodOffPos x δ D₀ D).filter (fun zz => SpinLowFI E zz.1 ∧ SpinLowFI E zz.2)

/-- Exact decomposition of the inner dispersion sum for any given kernel,
in particular for the archimedean main term. -/
theorem SpinSumSeparatedFI (x δ : ℝ) (D₀ D u E : ℕ) (hu : 0 < u) (α : ℕ → ℝ)
    (W : GaussianInt → GaussianInt → ℝ) :
    ∑ zz ∈ superGoodOffPos x δ D₀ D, α zz.1.norm.toNat * α zz.2.norm.toNat *
        W zz.1 zz.2 * spinSummandFI x D u zz.1 zz.2 =
      (∑ j ∈ SpinClassesFI u E hu, (SpinCellWeightFI x D u E hu j : ℝ) *
        ∑ zz ∈ SpinLowPairsFI x δ D₀ D E,
          W zz.1 zz.2 * SpinOuterFI x D u j.1 zz.1 zz.2 *
          SpinSingleWeightFI j.2.1 α zz.1 * SpinSingleWeightFI j.2.2 α zz.2) +
      ∑ zz ∈ SpinHighPairsFI x δ D₀ D E, α zz.1.norm.toNat * α zz.2.norm.toNat *
        W zz.1 zz.2 * spinSummandFI x D u zz.1 zz.2 := by
  rw [← Finset.sum_filter_add_sum_filter_not (superGoodOffPos x δ D₀ D)
    (fun zz => SpinLowFI E zz.1 ∧ SpinLowFI E zz.2)]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := SpinClassesFI u E hu)]
  refine Finset.sum_congr rfl ?_
  intro zz hz
  obtain ⟨hz', ha, hb⟩ := Finset.mem_filter.mp hz
  rw [mul_right_comm _ (W zz.1 zz.2), SpinSummandSeparatedFI hz' hu ha hb α, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private lemma SpinBoxBoundsFI {D₀ D : ℕ} {a : GaussianInt} (ha : a ∈ gBoxAll D₀ D) :
    a.re.natAbs ≤ Nat.sqrt D ∧ a.im.natAbs ≤ Nat.sqrt D := by
  have h := (mem_gBoxAll_iff.mp ha).2.2.2
  rw [gnorm_eq] at h
  have hcoord (v : ℤ) (hv : v ^ 2 ≤ (D : ℤ)) : v.natAbs ≤ Nat.sqrt D := by
    rw [← Int.natAbs_sq] at hv
    apply Nat.le_sqrt.mpr
    rw [← sq]
    exact_mod_cast hv
  exact ⟨hcoord _ (by nlinarith [sq_nonneg a.im]), hcoord _ (by nlinarith [sq_nonneg a.re])⟩

lemma SpinNonzeroFI {x δ : ℝ} {D₀ D u : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D) (h : spinSummandFI x D u zz.1 zz.2 ≠ 0) :
    zz.1.re ≠ 0 ∧ zz.2.re ≠ 0 := by
  have h₂ := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2
  rw [show spinSummandFI x D u zz.1 zz.2 = complementaryJacobiFI x D u zz.1 zz.2 from
    (complementaryJacobiFI_eq_spin hz u).symm] at h
  unfold complementaryJacobiFI at h
  dsimp only at h
  split at h
  · rename_i ht
    exact upperDivisorsFI_nonzero ht.2 (mem_gBoxAll_iff.mp h₂).1
  · contradiction

/-- For a large cutoff the identity is exact without any residual sum.
For saving estimates the version with a free cutoff keeps the modulus small. -/
theorem SpinSumExactFI (x δ : ℝ) (D₀ D u E : ℕ) (hu : 0 < u)
    (hE : Nat.sqrt D < 2 ^ (E + 1)) (α : ℕ → ℝ) (W : GaussianInt → GaussianInt → ℝ) :
    ∑ zz ∈ superGoodOffPos x δ D₀ D, α zz.1.norm.toNat * α zz.2.norm.toNat *
        W zz.1 zz.2 * spinSummandFI x D u zz.1 zz.2 =
      ∑ j ∈ SpinClassesFI u E hu, (SpinCellWeightFI x D u E hu j : ℝ) *
        ∑ zz ∈ SpinLowPairsFI x δ D₀ D E,
          W zz.1 zz.2 * SpinOuterFI x D u j.1 zz.1 zz.2 *
          SpinSingleWeightFI j.2.1 α zz.1 * SpinSingleWeightFI j.2.2 α zz.2 := by
  rw [SpinSumSeparatedFI x δ D₀ D u E hu α W, add_eq_left]
  apply Finset.sum_eq_zero
  intro zz hz
  obtain ⟨hz', hhigh⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).1
  by_cases h : spinSummandFI x D u zz.1 zz.2 = 0
  · rw [h, mul_zero]
  obtain ⟨hn, hm⟩ := SpinNonzeroFI hz' h
  have hlow (z : GaussianInt) (hz : z ∈ gBoxAll D₀ D) (hn : z.re ≠ 0) : SpinLowFI E z :=
    fun hd => (not_le.mpr ((SpinBoxBoundsFI hz).1.trans_lt hE))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)
  exact (hhigh ⟨hlow _ ha hn, hlow _ hb hm⟩).elim

/-- Cost of the separated phase for a rectangular sector expansion on
primary points. The two sector endpoints can vary with the entire class. -/
theorem SpinRectangleLogFI (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D u E : ℕ) (hu : 0 < u) (α : ℕ → ℝ)
        (l₁ r₁ l₂ r₂ : SpinClassFI (SpinModulusFI u E) → ℝ),
        2 ≤ D₀ → D₀ ≤ D → x ^ ((1 : ℝ) / 5) ≤ (D₀ : ℝ) → (D : ℝ) ≤ x →
        (SpinModulusFI u E : ℝ) ≤ (Real.log x) ^ A →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D α →
        |∑ j ∈ SpinClassesFI u E hu, (SpinCellWeightFI x D u E hu j : ℝ) *
          ∑ zz ∈ gBoxPrimary D₀ D ×ˢ gBoxPrimary D₀ D,
            SpinSectorWeightFI j.2.1 α (l₁ j) (r₁ j) zz.1 *
            SpinSectorWeightFI j.2.2 α (l₂ j) (r₂ j) zz.2| ≤
          8 * (SpinModulusFI u E : ℝ) ^ 4 * (C * (D : ℝ) / (Real.log x) ^ B) ^ 2 := by
  obtain ⟨C, hC, h⟩ := SpinSectorLogFI A B hA hB
  refine ⟨C, hC, ?_⟩
  intro x hx D₀ D u E hu α l₁ r₁ l₂ r₂ hD₀ hD hlo hhi hQ hα
  have hpos : 1 ≤ SpinModulusFI u E := by unfold SpinModulusFI; exact Nat.succ_le_of_lt (by positivity)
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hbound (i : Bool × ZMod (SpinModulusFI u E) × ZMod (SpinModulusFI u E)) (l r : ℝ) :=
    h x hx D₀ D _ α i l r hD₀ hD hlo hhi hpos hQ hα
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let T := C * (D : ℝ) / (Real.log x) ^ B
  calc
    _ ≤ ∑ _j ∈ SpinClassesFI u E hu, T ^ 2 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [abs_mul, abs_mul, sq]
      exact (mul_le_mul (SpinCellWeightBoundFI x D u E hu j)
        (mul_le_mul (hbound _ _ _) (hbound _ _ _) (abs_nonneg _) (by positivity))
        (by positivity) zero_le_one).trans (by rw [one_mul])
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, SpinClassesSizeFI]; push_cast; rfl

private noncomputable def SpinHighBoxFI (D₀ D E : ℕ) :=
  (gBoxAll D₀ D).filter (fun z => z.re ≠ 0 ∧ ¬ SpinLowFI E z)

private lemma SpinHighBoxCardFI (D₀ D E : ℕ) :
    (SpinHighBoxFI D₀ D E).card ≤
      2 * (D.sqrt / 2 ^ (E + 1)) * (2 * D.sqrt + 1) := by
  let q : ℕ := 2 ^ (E + 1)
  let J := Finset.Icc (1 : ℕ) (D.sqrt / q)
  let I := Finset.Icc (-(D.sqrt : ℤ)) (D.sqrt : ℤ)
  let S := (({1, -1} : Finset ℤ) ×ˢ J) ×ˢ I
  let f : (ℤ × ℕ) × ℤ → GaussianInt :=
    fun t => ⟨t.1.1 * ((q * t.1.2 : ℕ) : ℤ), t.2⟩
  have hsub : SpinHighBoxFI D₀ D E ⊆ S.image f := by
    intro z hz
    obtain ⟨hbox, hn, he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hr, hi⟩ := SpinBoxBoundsFI hbox
    have hd : q ∣ z.re.natAbs := not_not.mp he
    have hpos := Int.natAbs_pos.mpr hn
    refine Finset.mem_image.mpr ⟨((intSign z.re, z.re.natAbs / q), z.im),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · unfold intSign
      split <;> simp
    · exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hd)
        (by unfold q; positivity), Nat.div_le_div_right hr⟩
    · exact Finset.mem_Icc.mpr (by omega)
    · simp only [f, Nat.mul_div_cancel' hd, intSign_mul_natAbs]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have hc : ({1, -1} : Finset ℤ).card = 2 := by decide
  have hi : I.card = 2 * D.sqrt + 1 := by unfold I; rw [Int.card_Icc]; omega
  have hj : J.card = D.sqrt / q := by simp [J, Nat.card_Icc]
  unfold S
  rw [Finset.card_product, Finset.card_product, hc, hi, hj]

/-- Number of exceptional pairs at which the complementary summand can contribute. -/
theorem SpinHighCardFI (x δ : ℝ) (D₀ D u E : ℕ) (hD : 1 ≤ D) :
    ((SpinHighPairsFI x δ D₀ D E).filter
      (fun zz => spinSummandFI x D u zz.1 zz.2 ≠ 0)).card ≤
      64 * D * (D.sqrt / 2 ^ (E + 1)) * (2 * D.sqrt + 1) := by
  let S := SpinHighBoxFI D₀ D E
  let T := gBoxAll D₀ D
  have hsub : ((SpinHighPairsFI x δ D₀ D E).filter
      (fun zz => spinSummandFI x D u zz.1 zz.2 ≠ 0)) ⊆ (S ×ˢ T) ∪ (T ×ˢ S) := by
    intro zz hz
    obtain ⟨hz', hn⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz'', hh⟩ := Finset.mem_filter.mp hz'
    obtain ⟨ha, hb⟩ := SpinNonzeroFI hz'' hn
    obtain ⟨ht, ht'⟩ := Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hz'').1).1
    apply Finset.mem_union.mpr
    by_cases hc : SpinLowFI E zz.1
    · exact Or.inr (Finset.mem_product.mpr ⟨ht, Finset.mem_filter.mpr
        ⟨ht', hb, fun h => hh ⟨hc, h⟩⟩⟩)
    · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ht, ha, hc⟩, ht'⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product]
  have hs := SpinHighBoxCardFI D₀ D E
  have ht := card_gBoxAll_le (D₀ := D₀) hD
  exact (Nat.add_le_add (Nat.mul_le_mul hs ht) (Nat.mul_le_mul ht hs)).trans (by ring_nf; exact le_rfl)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

/-!
# Spin sums over all primitive odd Gaussian integers

A unit may interchange the odd and even coordinates. We keep the spin on the
primary representative until the signs and the odd part of the even coordinate
are fixed. The exceptional multiples of a large power of two are counted directly.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped Classical BigOperators
open Real (pi)

def spinUnitIFI : GaussianIntˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> decide, by ext <;> decide⟩

def spinUnitsFI : Finset GaussianIntˣ := {1, -1, spinUnitIFI, -spinUnitIFI}

lemma mem_spinUnitsFI (u : GaussianIntˣ) : u ∈ spinUnitsFI := by
  simp only [spinUnitsFI, Finset.mem_insert, Finset.mem_singleton]
  rcases gaussian_unit_cases u with h | h | h | h
  · exact .inl (Units.ext h)
  · exact .inr (.inl (Units.ext h))
  · exact .inr (.inr (.inl (Units.ext h)))
  · exact .inr (.inr (.inr (Units.ext h)))

lemma spinUnit_normFI (u : GaussianIntˣ) (w : GaussianInt) :
    (w * (u : GaussianInt)).norm = w.norm := by
  rw [Zsqrtd.norm_mul]
  rcases gaussian_unit_cases u with h | h | h | h <;> rw [h] <;> norm_num [gnorm_eq]

lemma spinUnit_mem_gBoxAllFI {D₀ D₁ : ℕ} {w : GaussianInt} (u : GaussianIntˣ)
    (hw : w ∈ gBoxAll D₀ D₁) : w * (u : GaussianInt) ∈ gBoxAll D₀ D₁ := by
  obtain ⟨hp, ho, hlo, hhi⟩ := mem_gBoxAll_iff.mp hw
  apply mem_gBoxAll_iff.mpr
  rw [spinUnit_normFI]
  refine ⟨?_, ho, hlo, hhi⟩
  unfold IsPrimitive Int.gcd at hp ⊢
  rcases gaussian_unit_cases u with h | h | h | h <;>
    simp [h, Nat.gcd_comm, hp]

/-- The four primary rotations are disjoint, even on the coordinate axes. -/
theorem sum_gBoxAll_eq_spinUnitsFI {A : Type*} [AddCommMonoid A]
    (D₀ D₁ : ℕ) (F : GaussianInt → A) :
    ∑ z ∈ gBoxAll D₀ D₁, F z =
      ∑ u ∈ spinUnitsFI, ∑ w ∈ gBoxPrimary D₀ D₁, F (w * (u : GaussianInt)) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.2 * (p.1 : GaussianInt)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u,w⟩ h
    exact spinUnit_mem_gBoxAllFI u (mem_gBoxAll_iff.mpr
      (mem_gBoxPrimary_iff.mp (Finset.mem_product.mp h).2).2)
  · rintro ⟨u,w⟩ hw ⟨v,t⟩ ht he
    have hp := mem_gBoxPrimary_iff.mp (Finset.mem_product.mp hw).2
    have hq := mem_gBoxPrimary_iff.mp (Finset.mem_product.mp ht).2
    change w * (u : GaussianInt) = t * (v : GaussianInt) at he
    have hwt : w = t := eq_of_associated_primary hp.1 hq.1
      ⟨u * v⁻¹, by rw [Units.val_mul, ← mul_assoc, he, mul_assoc, Units.mul_inv, mul_one]⟩
    subst t
    exact Prod.ext (Units.ext (mul_left_cancel₀ (ne_zero_of_odd_norm hp.2.2.1) he)) rfl
  · intro z hz
    obtain ⟨w, ⟨⟨v, rfl⟩, hp⟩, _⟩ :=
      exists_unique_primary_associate (mem_gBoxAll_iff.mp hz).2.1
    exact ⟨(v⁻¹, z * (v : GaussianInt)), Finset.mem_product.mpr ⟨mem_spinUnitsFI _,
      mem_gBoxPrimary_iff.mpr ⟨hp, mem_gBoxAll_iff.mp (spinUnit_mem_gBoxAllFI v hz)⟩⟩,
      by simp [mul_assoc]⟩


/-- Periodicity is only needed inside a quadrant. -/
def SpinPeriodicFI (Q : ℕ) (W : GaussianInt → ℝ) : Prop :=
  ∀ v w : GaussianInt, v.re ≡ w.re [ZMOD (Q : ℤ)] → v.im ≡ w.im [ZMOD (Q : ℤ)] →
    (0 ≤ v.re ↔ 0 ≤ w.re) → (0 ≤ v.im ↔ 0 ≤ w.im) → W v = W w

private abbrev SpinBits := Bool × Bool × Bool × Bool × Bool

private noncomputable def spinBits (a t : ℝ) : SpinBits :=
  (decide (t < 0), decide (t < -(pi / 2)), decide (pi / 2 < t),
    decide (pi < t + a), decide (t + a ≤ -pi))

private lemma spinBits_between {a r s t : ℝ} (h : spinBits a r = spinBits a t)
    (hrs : r ≤ s) (hst : s ≤ t) : spinBits a r = spinBits a s := by
  simp only [spinBits, Prod.mk.injEq, decide_eq_decide] at h ⊢
  grind

private noncomputable def spinArg (w : GaussianInt) := Complex.arg (gToComplex w)

private lemma spinBits_signs {a : ℝ} {v w : GaussianInt}
    (h : spinBits a (spinArg v) = spinBits a (spinArg w)) :
    (0 ≤ v.re ↔ 0 ≤ w.re) ∧ (0 ≤ v.im ↔ 0 ≤ w.im) := by
  simp only [spinBits, Prod.mk.injEq, decide_eq_decide] at h
  have hr : |spinArg v| ≤ pi / 2 ↔ |spinArg w| ≤ pi / 2 := by
    rw [abs_le, abs_le]
    grind
  have hi : 0 ≤ spinArg v ↔ 0 ≤ spinArg w := by grind
  unfold spinArg at hr hi
  rw [Complex.abs_arg_le_pi_div_two_iff, Complex.abs_arg_le_pi_div_two_iff] at hr
  rw [Complex.arg_nonneg_iff, Complex.arg_nonneg_iff] at hi
  change ((0 : ℝ) ≤ (v.re : ℝ) ↔ 0 ≤ (w.re : ℝ)) at hr
  change ((0 : ℝ) ≤ (v.im : ℝ) ↔ 0 ≤ (w.im : ℝ)) at hi
  exact_mod_cast And.intro hr hi

private lemma spinBits_mono {u : GaussianIntˣ} {v w : GaussianInt}
    (hv : v ≠ 0) (hw : w ≠ 0)
    (h : spinBits (spinArg u) (spinArg v) = spinBits (spinArg u) (spinArg w))
    (hle : spinArg v ≤ spinArg w) :
    spinArg (v * (u : GaussianInt)) ≤ spinArg (w * (u : GaussianInt)) := by
  simp only [spinBits, Prod.mk.injEq, decide_eq_decide] at h
  unfold spinArg at *
  rw [gToComplex_mul, gToComplex_mul, arg_mul_eq_wrapPi (gToComplex_ne_zero hv)
    (gToComplex_ne_zero u.ne_zero), arg_mul_eq_wrapPi (gToComplex_ne_zero hw)
    (gToComplex_ne_zero u.ne_zero)]
  unfold wrapPi
  simp only [h.2.2.2.1, h.2.2.2.2]
  split_ifs <;> linarith

private noncomputable def spinClass (Q : ℕ) (a : ℝ) (w : GaussianInt) : ℤ × ℤ × SpinBits :=
  (w.re % (Q : ℤ), w.im % (Q : ℤ), spinBits a (spinArg w))

private lemma spinClass_eq_iff {Q : ℕ} {a : ℝ} {v w : GaussianInt} :
    spinClass Q a v = spinClass Q a w ↔
      ((Q : ℤ) ∣ w.re - v.re ∧ (Q : ℤ) ∣ w.im - v.im) ∧
      spinBits a (spinArg v) = spinBits a (spinArg w) := by
  simp only [spinClass, Prod.mk.injEq, ← Int.modEq_iff_dvd, Int.ModEq, and_assoc]

/-- A rotated sector in one angular cell is a single unrotated closed sector
on the finite set of primary representatives. Endpoints are included exactly. -/
private lemma spinClass_sector {D₀ D₁ Q : ℕ} {θ₁ θ₂ : ℝ} (u : GaussianIntˣ)
    (c : ℤ × ℤ × SpinBits)
    (S : Finset GaussianInt)
    (hs : ∀ w, w ∈ S ↔ w ∈ gBoxPrimary D₀ D₁ ∧
      (θ₁ ≤ spinArg (w * (u : GaussianInt)) ∧ spinArg (w * (u : GaussianInt)) ≤ θ₂) ∧
        spinClass Q (spinArg u) w = c)
    (hne : S.Nonempty) :
    ∃ v ∈ S, ∃ t : ℝ, S = (gBoxPrimary D₀ D₁).filter fun w =>
      (Q : ℤ) ∣ w.re - v.re ∧ (Q : ℤ) ∣ w.im - v.im ∧
        spinArg v ≤ spinArg w ∧ spinArg w ≤ t := by
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image spinArg hne
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image spinArg hne
  refine ⟨v, hv, spinArg y, ?_⟩
  obtain ⟨hv', ⟨hlo, _⟩, hvc⟩ := (hs v).mp hv
  obtain ⟨hy', ⟨_, hhi⟩, hyc⟩ := (hs y).mp hy
  have hn : ∀ z ∈ gBoxPrimary D₀ D₁, z ≠ 0 :=
    fun _ hz => ne_zero_of_odd_norm (mem_gBoxPrimary_iff.mp hz).2.2.1
  ext w
  rw [Finset.mem_filter]
  constructor
  · intro hw
    obtain ⟨hw', _, hwc⟩ := (hs w).mp hw
    obtain ⟨⟨hr, hi⟩, _⟩ := spinClass_eq_iff.mp (hvc.trans hwc.symm)
    exact ⟨hw', hr, hi, hmin w hw, hmax w hw⟩
  · rintro ⟨hw, hr, hi, hl, hu⟩
    have hvy := (spinClass_eq_iff.mp (hvc.trans hyc.symm)).2
    have hvw := spinBits_between hvy hl hu
    exact (hs w).mpr ⟨hw, ⟨hlo.trans (spinBits_mono (hn v hv') (hn w hw) hvw hl),
      (spinBits_mono (hn w hw) (hn y hy') (hvw.symm.trans hvy) hu).trans hhi⟩,
      (spinClass_eq_iff.mpr ⟨⟨hr, hi⟩, hvw⟩).symm.trans hvc⟩

/-- Uniform class estimate used before summing the residue weights. -/
def SpinPrimarySectorFI (D₀ D₁ Q : ℕ) (α : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ (a b : ℤ) (r t : ℝ), |∑ w ∈ gBoxPrimary D₀ D₁,
    if (Q : ℤ) ∣ w.re - a ∧ (Q : ℤ) ∣ w.im - b ∧
      r ≤ Complex.arg (gToComplex w) ∧ Complex.arg (gToComplex w) ≤ t
    then α w.norm.toNat * (gSpin w : ℝ) else 0| ≤ E

/-- Pull an arbitrary sector back through a unit. The weight may depend on both
residues and both signs, and its values outside the primary box are irrelevant. -/
theorem spinUnit_weighted_sector_leFI {D₀ D₁ Q : ℕ} {α : ℕ → ℝ} {M E : ℝ}
    (u : GaussianIntˣ) (θ₁ θ₂ : ℝ) (W : GaussianInt → ℝ)
    (hQ : 1 ≤ Q) (hM : 0 ≤ M) (hE : 0 ≤ E) (h : SpinPrimarySectorFI D₀ D₁ Q α E)
    (hb : ∀ v ∈ gBoxPrimary D₀ D₁, |W v| ≤ M)
    (hw : ∀ v ∈ gBoxPrimary D₀ D₁, ∀ w ∈ gBoxPrimary D₀ D₁,
      v.re ≡ w.re [ZMOD (Q : ℤ)] → v.im ≡ w.im [ZMOD (Q : ℤ)] →
      (0 ≤ v.re ↔ 0 ≤ w.re) → (0 ≤ v.im ↔ 0 ≤ w.im) → W v = W w) :
    |∑ w ∈ gBoxPrimary D₀ D₁,
      if θ₁ ≤ Complex.arg (gToComplex (w * (u : GaussianInt))) ∧
          Complex.arg (gToComplex (w * (u : GaussianInt))) ≤ θ₂
      then α w.norm.toNat * (gSpin w : ℝ) * W w else 0| ≤
      32 * (Q : ℝ) ^ 2 * (M * E) := by
  let T := (gBoxPrimary D₀ D₁).filter fun w =>
    θ₁ ≤ spinArg (w * (u : GaussianInt)) ∧ spinArg (w * (u : GaussianInt)) ≤ θ₂
  let R := Finset.Ico (0 : ℤ) (Q : ℤ)
  let L := R ×ˢ R ×ˢ (Finset.univ : Finset SpinBits)
  let f := spinClass Q (spinArg u)
  have hmem : ∀ w ∈ T, f w ∈ L := by
    have hpos : (0 : ℤ) < (Q : ℤ) := by omega
    have hmod : ∀ n : ℤ, n % (Q : ℤ) ∈ R := fun n =>
      Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    exact fun w _ => Finset.mem_product.mpr
      ⟨hmod w.re, Finset.mem_product.mpr ⟨hmod w.im, Finset.mem_univ _⟩⟩
  have hcard : (L.card : ℝ) = 32 * (Q : ℝ) ^ 2 := by
    simp [L, R, Int.card_Ico, SpinBits, Fintype.card_prod]
    ring
  rw [← Finset.sum_filter]
  change |∑ w ∈ T, α w.norm.toNat * (gSpin w : ℝ) * W w| ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmem, ← hcard]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  let S := T.filter fun w => f w = c
  change |∑ w ∈ S, α w.norm.toNat * (gSpin w : ℝ) * W w| ≤ _
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, abs_zero]
    exact mul_nonneg hM hE
  have hs : ∀ w, w ∈ S ↔ w ∈ gBoxPrimary D₀ D₁ ∧
      (θ₁ ≤ spinArg (w * (u : GaussianInt)) ∧ spinArg (w * (u : GaussianInt)) ≤ θ₂) ∧
        spinClass Q (spinArg u) w = c := by
    intro w
    simp only [S, T, f, Finset.mem_filter, and_assoc]
  obtain ⟨v, hv, t, he⟩ := spinClass_sector u c S hs hne
  have hconst : ∀ w ∈ S, W v = W w := by
    intro w hws
    obtain ⟨hv', _, hvc⟩ := (hs v).mp hv
    obtain ⟨hw', _, hwc⟩ := (hs w).mp hws
    obtain ⟨⟨hr, hi⟩, ha⟩ := spinClass_eq_iff.mp (hvc.trans hwc.symm)
    exact hw v hv' w hw' (Int.modEq_iff_dvd.mpr hr) (Int.modEq_iff_dvd.mpr hi)
      (spinBits_signs ha).1 (spinBits_signs ha).2
  have hsum : |∑ w ∈ S, α w.norm.toNat * (gSpin w : ℝ)| ≤ E := by
    rw [he, Finset.sum_filter]
    exact h v.re v.im (spinArg v) t
  have heq : (∑ w ∈ S, α w.norm.toNat * (gSpin w : ℝ) * W w) =
      (∑ w ∈ S, α w.norm.toNat * (gSpin w : ℝ)) * W v := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hws => by rw [hconst w hws]
  rw [heq, abs_mul, mul_comm M]
  exact mul_le_mul hsum (hb v ((hs v).mp hv).1) (abs_nonneg _) hE

private lemma spinPrimary_odd {w : GaussianInt} (hw : IsPrimary w) :
    Odd w.re.natAbs := by
  have h := hw.1
  apply Nat.odd_iff.mpr
  omega

private lemma spin_abs_eq {w : GaussianInt} (hw : IsPrimitive w) :
    |(gSpin w : ℝ)| = 1 := by
  have h : (gSpin w : ℝ) ^ 2 = 1 := by exact_mod_cast gSpin_sq_eq_one hw
  rcases sq_eq_one_iff.mp h with h | h <;> simp [h]

private lemma spin_modAbs {v w : ℤ} {n : ℕ} (h : v ≡ w [ZMOD (n : ℤ)])
    (hs : 0 ≤ v ↔ 0 ≤ w) : v.natAbs ≡ w.natAbs [MOD n] := by
  rw [← Int.natCast_modEq_iff, Int.natCast_natAbs, Int.natCast_natAbs]
  by_cases hv : 0 ≤ v
  · rwa [abs_of_nonneg hv, abs_of_nonneg (hs.mp hv)]
  · rw [abs_of_neg (lt_of_not_ge hv), abs_of_neg (lt_of_not_ge (mt hs.mpr hv))]
    exact h.neg

private lemma spin_jac_sign {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h : a ≡ b [MOD 4]) {v w : ℤ} (hs : 0 ≤ v ↔ 0 ≤ w) :
    jacobiSym (intSign v) a = jacobiSym (intSign w) b := by
  unfold intSign
  simp only [hs]
  split
  · simp
  · rw [jacobiSym.at_neg_one ha, jacobiSym.at_neg_one hb,
      ZMod.χ₄_nat_mod_four a, ZMod.χ₄_nat_mod_four b, show a % 4 = b % 4 from h]

private lemma spin_jac_even {w : GaussianInt} (hp : IsPrimary w) (hw : IsPrimitive w)
    {c : ℤ} (hc : c.natAbs = w.re.natAbs)
    {e n : ℕ} (hn : Odd n) (he : w.im.natAbs = 2 ^ e * n) :
    jacobiSym c w.im.natAbs * gSpin w =
      (jacobiSym c 2 ^ e * jacobiSym (intSign c) n) *
      (if w.re.natAbs % 4 = 3 ∧ n % 4 = 3 then (-1 : ℤ) else 1) *
      jacobiSym (intSign w.im) w.re.natAbs * jacobiSym 2 w.re.natAbs ^ e := by
  have ha := spinPrimary_odd hp
  have hflip := jacobiSym_large_d_flip ha hn (he.trans (mul_comm _ _))
    ((Nat.coprime_two_left.mpr ha).pow_left e)
  have h1 : jacobiSym c n = jacobiSym (intSign c) n * jacobiSym (w.re.natAbs : ℤ) n := by
    rw [← hc, ← jacobiSym.mul_left, intSign_mul_natAbs]
  have h2 : jacobiSym c w.im.natAbs =
      jacobiSym c 2 ^ e * jacobiSym c n := by
    rw [he, jacobiSym.mul_right' _ (by positivity) hn.pos.ne', jacobiSym.pow_right]
  rw [h2, h1, hflip, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.pow_left]
  have hsq := gSpin_sq_eq_one hw
  unfold gSpin at hsq ⊢
  linear_combination
    (jacobiSym c 2 ^ e * jacobiSym (intSign c) n *
      (if w.re.natAbs % 4 = 3 ∧ n % 4 = 3 then (-1 : ℤ) else 1) *
      jacobiSym (intSign w.im) w.re.natAbs * jacobiSym 2 w.re.natAbs ^ e) * hsq

private lemma spin_odd_mod {b d K : ℕ} (hb : ¬ 2 ^ K ∣ b)
    (h : b ≡ d [MOD 8 * 2 ^ K]) :
    ∃ e m n : ℕ, Odd m ∧ Odd n ∧ b = 2 ^ e * m ∧ d = 2 ^ e * n ∧ m ≡ n [MOD 4] := by
  have hp : 0 < b := Nat.pos_of_ne_zero fun hz => hb (by rw [hz]; exact dvd_zero _)
  obtain ⟨e, m, hm, he, _⟩ := nat_pos_eq_two_pow_mul_odd hp
  have hek : e < K := by
    by_contra! hge
    exact hb (he.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 hge) _)
  have hmod : b ≡ d [MOD 2 ^ e * 4] := h.of_dvd
    (by rw [mul_comm 8]; exact mul_dvd_mul (pow_dvd_pow _ hek.le) (by decide))
  obtain ⟨n, hn⟩ := (hmod.dvd_iff (dvd_mul_right _ _)).mp (he.symm ▸ dvd_mul_right _ _)
  rw [he, hn] at hmod
  have hmn : m ≡ n [MOD 4] := Nat.ModEq.mul_left_cancel' (by positivity) hmod
  refine ⟨e, m, n, hm, Nat.odd_iff.mpr ?_, he, hn, hmn⟩
  exact Eq.trans (show n % 2 = m % 2 from (hmn.of_dvd (by decide : 2 ∣ 4)).symm) (Nat.odd_iff.mp hm)

private lemma spinUnit_compare {v w : GaussianInt} {K : ℕ} (u : GaussianIntˣ)
    (pv : IsPrimary v) (pw : IsPrimary w) (hv : IsPrimitive v) (hw : IsPrimitive w)
    (hr : v.re ≡ w.re [ZMOD ((8 * 2 ^ K : ℕ) : ℤ)])
    (hi : v.im ≡ w.im [ZMOD ((8 * 2 ^ K : ℕ) : ℤ)])
    (sr : 0 ≤ v.re ↔ 0 ≤ w.re) (si : 0 ≤ v.im ↔ 0 ≤ w.im)
    (hcut : ¬ 2 ^ K ∣ v.im.natAbs) :
    gSpin (v * (u : GaussianInt)) * gSpin v = gSpin (w * (u : GaussianInt)) * gSpin w := by
  have ov := spinPrimary_odd pv
  have ow := spinPrimary_odd pw
  have h8 : v.re.natAbs ≡ w.re.natAbs [MOD 8] :=
    (spin_modAbs hr sr).of_dvd (dvd_mul_right _ _)
  have h4 : v.re.natAbs ≡ w.re.natAbs [MOD 4] := h8.of_dvd (by decide)
  have hsqv := gSpin_sq_eq_one hv
  have hsqw := gSpin_sq_eq_one hw
  have hswap : ∀ c d : ℤ, c.natAbs = v.re.natAbs → d.natAbs = w.re.natAbs →
      (0 ≤ c ↔ 0 ≤ d) → c ≡ d [ZMOD 2] →
      jacobiSym c v.im.natAbs * gSpin v = jacobiSym d w.im.natAbs * gSpin w := by
    intro c d hc hd hs h2
    obtain ⟨e, m, n, hm, hn, he, hf, hmn⟩ := spin_odd_mod hcut (spin_modAbs hi si)
    have heq : jacobiSym c 2 = jacobiSym d 2 := jacobiSym.mod_left' h2
    have hj : jacobiSym 2 v.re.natAbs = jacobiSym 2 w.re.natAbs := by
      rw [jacobiSym.at_two ov, jacobiSym.at_two ow, ZMod.χ₈_nat_mod_eight v.re.natAbs,
        ZMod.χ₈_nat_mod_eight w.re.natAbs, show v.re.natAbs % 8 = w.re.natAbs % 8 from h8]
    rw [spin_jac_even pv hv hc hm he, spin_jac_even pw hw hd hn hf, heq,
      spin_jac_sign hm hn hmn hs, spin_jac_sign ov ow h4 si, hj,
      show m % 4 = n % 4 from hmn, show v.re.natAbs % 4 = w.re.natAbs % 4 from h4]
  have hr2 : v.re ≡ w.re [ZMOD 2] := hr.of_dvd (by push_cast; exact dvd_mul_of_dvd_left (by decide) _)
  rcases gaussian_unit_cases u with hu | hu | hu | hu
  · rw [hu, mul_one, mul_one, ← sq, ← sq, hsqv, hsqw]
  · rw [hu, mul_neg_one, mul_neg_one]
    have hneg : ∀ z : GaussianInt, IsPrimitive z →
        gSpin (-z) * gSpin z = jacobiSym (-1) z.re.natAbs := by
      intro z hz
      have he : gSpin (-z) = jacobiSym (-1) z.re.natAbs * gSpin z := by
        simp [gSpin, ← jacobiSym.mul_left]
      rw [he, mul_assoc, ← sq, gSpin_sq_eq_one hz, mul_one]
    rw [hneg v hv, hneg w hw, jacobiSym.at_neg_one ov, jacobiSym.at_neg_one ow,
      ZMod.χ₄_nat_mod_four v.re.natAbs, ZMod.χ₄_nat_mod_four w.re.natAbs,
      show v.re.natAbs % 4 = w.re.natAbs % 4 from h4]
  · simpa [hu, gSpin] using hswap v.re w.re rfl rfl sr hr2
  · have hs : 0 ≤ -v.re ↔ 0 ≤ -w.re := by
      have h1 := pv.1
      have h2 := pw.1
      omega
    simpa [hu, gSpin] using hswap (-v.re) (-w.re) (Int.natAbs_neg _) (Int.natAbs_neg _) hs hr2.neg

private lemma spinPrimary_im_ne {D₀ D₁ : ℕ} {w : GaussianInt} (hd : 2 ≤ D₀)
    (hw : w ∈ gBoxPrimary D₀ D₁) : w.im ≠ 0 := by
  obtain ⟨_, hp, _, hlo, _⟩ := mem_gBoxPrimary_iff.mp hw
  intro hz
  have h1 : w.re.natAbs = 1 := by simpa [IsPrimitive, Int.gcd, hz] using hp
  rw [gnorm_eq, hz] at hlo
  rcases (show w.re = 1 ∨ w.re = -1 by omega) with h | h <;>
    rw [h] at hlo <;> norm_num at hlo <;> omega

/-- No axis contribution for a primitive box starting above norm one. -/
lemma card_gBoxPrimary_im_dvd_leFI {D₀ D₁ N : ℕ} (hd : 2 ≤ D₀) (hd' : D₀ ≤ D₁)
    (hn : 1 ≤ N) :
    (((gBoxPrimary D₀ D₁).filter (fun w => N ∣ w.im.natAbs)).card : ℝ) ≤
      6 * (D₁ : ℝ) / N := by
  let s := Nat.sqrt D₁
  let S := (gBoxPrimary D₀ D₁).filter (fun w => N ∣ w.im.natAbs)
  let T := Finset.Icc (-(s : ℤ)) (s : ℤ) ×ˢ (Finset.univ : Finset Bool) ×ˢ
    Finset.Icc 1 (s / N)
  let f := fun w : GaussianInt => (w.re, decide (0 ≤ w.im), w.im.natAbs / N)
  have hc : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      obtain ⟨hw, hdv⟩ := Finset.mem_filter.mp hw
      have hm := mem_gDisk_of_norm_le (mem_gBoxPrimary_iff.mp hw).2.2.2.2
      obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hm
      have hr : w.re ∈ Finset.Icc (-(s : ℤ)) (s : ℤ) := by
        rw [← he]
        exact (Finset.mem_product.mp hab).1
      have hi : w.im.natAbs ≤ s := by
        have hbi := Finset.mem_Icc.mp (Finset.mem_product.mp hab).2
        rw [← he]
        change b.natAbs ≤ Nat.sqrt D₁
        change -(Nat.sqrt D₁ : ℤ) ≤ b ∧ b ≤ (Nat.sqrt D₁ : ℤ) at hbi
        omega
      have hp : 0 < w.im.natAbs := Int.natAbs_pos.mpr (spinPrimary_im_ne hd hw)
      exact Finset.mem_product.mpr ⟨hr, Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdv) hn,
          Nat.div_le_div_right hi⟩⟩⟩
    · intro v hv w hw he
      simp only [f, Prod.mk.injEq, decide_eq_decide] at he
      have heq : v.im.natAbs = w.im.natAbs :=
        (Nat.div_mul_cancel (Finset.mem_filter.mp hv).2).symm.trans
          ((congrArg (· * N) he.2.2).trans (Nat.div_mul_cancel (Finset.mem_filter.mp hw).2))
      exact Zsqrtd.ext he.1 (by omega)
  have ht : T.card = (2 * s + 1) * (2 * (s / N)) := by
    simp [T, Int.card_Icc, Nat.card_Icc]
    omega
  have hs : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hb : S.card * N ≤ 6 * D₁ := by
    rw [ht] at hc
    calc
      _ ≤ ((2 * s + 1) * (2 * (s / N))) * N := Nat.mul_le_mul_right _ hc
      _ = (2 * s + 1) * 2 * (s / N * N) := by ring
      _ ≤ (3 * s) * 2 * s := Nat.mul_le_mul (by omega) (Nat.div_mul_le_self _ _)
      _ = 6 * (s * s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 6 (Nat.sqrt_le _)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < N)]
  exact_mod_cast hb

private lemma spinPeriodic_unit {D₀ D₁ Q : ℕ} (hd : 2 ≤ D₀)
    {W : GaussianInt → ℝ} (hW : SpinPeriodicFI Q W) (u : GaussianIntˣ)
    {v w : GaussianInt} (hv : v ∈ gBoxPrimary D₀ D₁) (hw : w ∈ gBoxPrimary D₀ D₁)
    (hr : v.re ≡ w.re [ZMOD (Q : ℤ)]) (hi : v.im ≡ w.im [ZMOD (Q : ℤ)])
    (sr : 0 ≤ v.re ↔ 0 ≤ w.re) (si : 0 ≤ v.im ↔ 0 ≤ w.im) :
    W (v * (u : GaussianInt)) = W (w * (u : GaussianInt)) := by
  have hvr := (mem_gBoxPrimary_iff.mp hv).1.1
  have hwr := (mem_gBoxPrimary_iff.mp hw).1.1
  have hvi := spinPrimary_im_ne hd hv
  have hwi := spinPrimary_im_ne hd hw
  apply hW
  all_goals rcases gaussian_unit_cases u with h | h | h | h <;>
    simp [h] <;>
    first | assumption | omega

/-- Weighted sum with the original spin, in the original angular coordinates. -/
noncomputable def spinSectorSumFI (D₀ D₁ : ℕ) (α : ℕ → ℝ) (W : GaussianInt → ℝ)
    (θ₁ θ₂ : ℝ) : ℝ :=
  ∑ z ∈ gBoxAll D₀ D₁, if θ₁ ≤ Complex.arg (gToComplex z) ∧
    Complex.arg (gToComplex z) ≤ θ₂ then α z.norm.toNat * (gSpin z : ℝ) * W z else 0

/-- Transfer a uniform primary bound at modulus R = 8 · 2^K · Q.
The final summand counts all points omitted by the two-adic truncation. -/
theorem spinSectorSumFI_le {D₀ D₁ Q K : ℕ} {α : ℕ → ℝ} {W : GaussianInt → ℝ}
    {M E : ℝ} (θ₁ θ₂ : ℝ) (hd : 2 ≤ D₀) (hd' : D₀ ≤ D₁) (hQ : 1 ≤ Q)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (ha : ∀ d, |α d| ≤ 1)
    (hb : ∀ z ∈ gBoxAll D₀ D₁, |W z| ≤ M) (hp : SpinPeriodicFI Q W)
    (h : SpinPrimarySectorFI D₀ D₁ (8 * 2 ^ K * Q) α E) :
    |spinSectorSumFI D₀ D₁ α W θ₁ θ₂| ≤
      4 * (32 * ((8 * 2 ^ K * Q : ℕ) : ℝ) ^ 2 * (M * E) +
        6 * D₁ / ((2 ^ K : ℕ) : ℝ) * M) := by
  let N := 2 ^ K
  let R := 8 * N * Q
  have hn : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  have hR : 1 ≤ R := by change 0 < 8 * N * Q; positivity
  have hcard : (spinUnitsFI.card : ℝ) = 4 := by
    exact_mod_cast (show spinUnitsFI.card = 4 by decide)
  unfold spinSectorSumFI
  rw [sum_gBoxAll_eq_spinUnitsFI]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun u _ => ?_
  let z := fun w : GaussianInt => w * (u : GaussianInt)
  let P := fun w : GaussianInt => θ₁ ≤ Complex.arg (gToComplex (z w)) ∧
    Complex.arg (gToComplex (z w)) ≤ θ₂
  let F := fun w : GaussianInt =>
    if P w then α (z w).norm.toNat * (gSpin (z w) : ℝ) * W (z w) else 0
  let V := fun w : GaussianInt =>
    if N ∣ w.im.natAbs then (0 : ℝ) else ((gSpin (z w) * gSpin w : ℤ) : ℝ) * W (z w)
  have hz : ∀ w ∈ gBoxPrimary D₀ D₁, z w ∈ gBoxAll D₀ D₁ := fun w hw =>
    spinUnit_mem_gBoxAllFI u (mem_gBoxAll_iff.mpr (mem_gBoxPrimary_iff.mp hw).2)
  have hz1 : ∀ w ∈ gBoxPrimary D₀ D₁, |(gSpin (z w) : ℝ)| = 1 :=
    fun w hw => spin_abs_eq (mem_gBoxAll_iff.mp (hz w hw)).1
  have hbV : ∀ w ∈ gBoxPrimary D₀ D₁, |V w| ≤ M := by
    intro w hw
    unfold V
    split
    · rwa [abs_zero]
    · rw [Int.cast_mul, abs_mul, abs_mul, hz1 w hw,
        spin_abs_eq (mem_gBoxPrimary_iff.mp hw).2.1, one_mul, one_mul]
      exact hb _ (hz w hw)
  have hpV : ∀ v ∈ gBoxPrimary D₀ D₁, ∀ w ∈ gBoxPrimary D₀ D₁,
      v.re ≡ w.re [ZMOD (R : ℤ)] → v.im ≡ w.im [ZMOD (R : ℤ)] →
      (0 ≤ v.re ↔ 0 ≤ w.re) → (0 ≤ v.im ↔ 0 ≤ w.im) → V v = V w := by
    intro v hv w hw hr hi sr si
    have hd8 : ((8 * 2 ^ K : ℕ) : ℤ) ∣ (R : ℤ) := by
      exact_mod_cast (dvd_mul_right (8 * 2 ^ K) Q)
    have hdQ : (Q : ℤ) ∣ (R : ℤ) := by exact_mod_cast (dvd_mul_left Q (8 * N))
    have hdN : N ∣ R := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have he := (spin_modAbs hi si).dvd_iff hdN
    unfold V z
    by_cases hcut : N ∣ v.im.natAbs
    · rw [ite_eq_left hcut, ite_eq_left (he.mp hcut)]
    · obtain ⟨pv, hprimv, _⟩ := mem_gBoxPrimary_iff.mp hv
      obtain ⟨pw, hprimw, _⟩ := mem_gBoxPrimary_iff.mp hw
      rw [ite_eq_right hcut, ite_eq_right (mt he.mpr hcut),
        spinUnit_compare u pv pw hprimv hprimw (hr.of_dvd hd8) (hi.of_dvd hd8) sr si hcut,
        spinPeriodic_unit hd hp u hv hw (hr.of_dvd hdQ) (hi.of_dvd hdQ) sr si]
  have hmain := spinUnit_weighted_sector_leFI u θ₁ θ₂ V hR hM hE h hbV hpV
  let S := gBoxPrimary D₀ D₁
  have heq : (∑ w ∈ S.filter (fun w => ¬ N ∣ w.im.natAbs), F w) =
      ∑ w ∈ S, if P w then α w.norm.toNat * (gSpin w : ℝ) * V w else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hs : (gSpin w : ℝ) ^ 2 = 1 := by
      exact_mod_cast gSpin_sq_eq_one (mem_gBoxPrimary_iff.mp hw).2.1
    by_cases hc : N ∣ w.im.natAbs
    · simp [V, hc]
    · simp only [V, hc, F, ite_false, not_false_eq_true, ite_true, Int.cast_mul]
      split
      · unfold z
        rw [spinUnit_normFI]
        linear_combination -α w.norm.toNat * (gSpin (w * (u : GaussianInt)) : ℝ) *
          W (w * (u : GaussianInt)) * hs
      · rfl
  change |∑ w ∈ S, F w| ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w => N ∣ w.im.natAbs), heq]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add hmain ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_gBoxPrimary_im_dvd_leFI hd hd' hn) hM)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun w hw => ?_
  have hw' := (Finset.mem_filter.mp hw).1
  unfold F
  split
  · rw [abs_mul, abs_mul, hz1 w hw', mul_one]
    exact (mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)).trans
      (by rw [one_mul]; exact hb _ (hz w hw'))
  · rwa [abs_zero]


private lemma spinLog_cutoff {L B : ℝ} (hl : 2 ≤ L) (hb : 0 < B) :
    ∃ K : ℕ, L ^ B ≤ ((2 ^ K : ℕ) : ℝ) ∧ ((2 ^ K : ℕ) : ℝ) ≤ 2 * L ^ B := by
  let n := ⌊L ^ B⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using Real.one_le_rpow (by linarith : 1 ≤ L) hb.le)
  refine ⟨(Nat.log 2 n).succ, (Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self
    (by decide : 1 < 2) n)).le, ?_⟩
  rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega : n ≠ 0))).trans
    (Nat.floor_le (by positivity))) (by norm_num)

private lemma spinLog_two_le {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have h : (2 : ℝ) ^ 4 ≤ x := by norm_num; exact hx
  have he := Real.log_le_log (by norm_num) h
  rw [Real.log_pow] at he
  norm_num at he
  linarith [Real.log_two_gt_d9]

/-- Arbitrary logarithmic saving for the actual spin on all four rotations,
uniform over all weights on the residue classes and quadrants. -/
theorem primeFactored_gBoxAll_spin_weighted_sector_log_le
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D₁ Q : ℕ) (α : ℕ → ℝ) (W : GaussianInt → ℝ) (M θ₁ θ₂ : ℝ),
        2 ≤ D₀ → D₀ ≤ D₁ → x ^ ((1 : ℝ) / 5) ≤ (D₀ : ℝ) → (D₁ : ℝ) ≤ x →
        1 ≤ Q → (Q : ℝ) ≤ (Real.log x) ^ A →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
        0 ≤ M → (∀ z ∈ gBoxAll D₀ D₁, |W z| ≤ M) → SpinPeriodicFI Q W →
        |spinSectorSumFI D₀ D₁ α W θ₁ θ₂| ≤ C * M * D₁ / (Real.log x) ^ B := by
  let T := 4 + B + A
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨C, hc, hmain⟩ := primeFactored_gBoxPrimary_spin_congr_sector_log_le
    T (T + T + B) ht (by positivity)
  refine ⟨4 * (32 * C + 6), by positivity, ?_⟩
  intro x hx D₀ D₁ Q α W M θ₁ θ₂ hd hd' hx0 hx1 hq hq' ha hm hw hp
  let L := Real.log x
  have hl : 2 ≤ L := spinLog_two_le hx
  have hlp : 0 < L := by linarith
  obtain ⟨K, hk, hk'⟩ := spinLog_cutoff hl hB
  let R := 8 * 2 ^ K * Q
  have hr : 1 ≤ R := by change 0 < 8 * 2 ^ K * Q; positivity
  have hr' : (R : ℝ) ≤ L ^ T := by
    calc
      (R : ℝ) = 8 * ((2 ^ K : ℕ) : ℝ) * Q := by unfold R; push_cast; rfl
      _ ≤ 8 * (2 * L ^ B) * L ^ A := by gcongr
      _ = 2 ^ 4 * L ^ B * L ^ A := by ring
      _ ≤ L ^ 4 * L ^ B * L ^ A := by gcongr
      _ = L ^ T := by
        unfold T
        rw [Real.rpow_add hlp, Real.rpow_add hlp,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let E := C * D₁ / L ^ (T + T + B)
  have he : 0 ≤ E := by unfold E; positivity
  have hprim : SpinPrimarySectorFI D₀ D₁ R α E := fun a b r t =>
    hmain x hx D₀ D₁ R α a b r t hd hd' hx0 hx1 hr hr' ha
  refine (spinSectorSumFI_le (K := K) θ₁ θ₂ hd hd' hq hm he ha.bound hw hp hprim).trans ?_
  have hpos : 0 < L ^ B := by positivity
  have hlT : 0 < L ^ T := by positivity
  calc
    _ ≤ 4 * (32 * (L ^ T) ^ 2 * (M * E) + 6 * D₁ / L ^ B * M) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hr' 2) (by norm_num)) (mul_nonneg hm he))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hpos hk) hm))
          (by norm_num)
    _ = 4 * (32 * C + 6) * M * D₁ / L ^ B := by
      unfold E
      rw [Real.rpow_add hlp (T + T) B, Real.rpow_add hlp T T]
      field_simp

/-- Single-class form with all four units and no restriction on the parity of
the real coordinate. -/
theorem primeFactored_gBoxAll_spin_congr_sector_log_le
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D₁ Q : ℕ) (α : ℕ → ℝ) (a b : ℤ) (θ₁ θ₂ : ℝ),
        2 ≤ D₀ → D₀ ≤ D₁ → x ^ ((1 : ℝ) / 5) ≤ (D₀ : ℝ) → (D₁ : ℝ) ≤ x →
        1 ≤ Q → (Q : ℝ) ≤ (Real.log x) ^ A →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
        |∑ z ∈ gBoxAll D₀ D₁,
          if (Q : ℤ) ∣ z.re - a ∧ (Q : ℤ) ∣ z.im - b ∧
             θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
          then α z.norm.toNat * (gSpin z : ℝ) else 0| ≤ C * D₁ / (Real.log x) ^ B := by
  obtain ⟨C, hc, h⟩ := primeFactored_gBoxAll_spin_weighted_sector_log_le A B hA hB
  refine ⟨C, hc, ?_⟩
  intro x hx D₀ D₁ Q α a b θ₁ θ₂ hd hd' hx0 hx1 hq hq' ha
  let W := fun z : GaussianInt =>
    if (Q : ℤ) ∣ z.re - a ∧ (Q : ℤ) ∣ z.im - b then (1 : ℝ) else 0
  have hb : ∀ z ∈ gBoxAll D₀ D₁, |W z| ≤ 1 := by
    intro z _
    unfold W
    split <;> norm_num
  have hp : SpinPeriodicFI Q W := by
    intro v w hr hi _ _
    unfold W
    simp only [← Int.modEq_iff_dvd, Int.ModEq, show v.re % (Q : ℤ) = w.re % (Q : ℤ) from hr,
      show v.im % (Q : ℤ) = w.im % (Q : ℤ) from hi]
  have hs := h x hx D₀ D₁ Q α W 1 θ₁ θ₂ hd hd' hx0 hx1 hq hq' ha zero_le_one hb hp
  rw [mul_one] at hs
  refine le_trans (le_of_eq (congrArg abs ?_)) hs
  unfold spinSectorSumFI
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold W
  split_ifs <;> simp_all only [mul_zero, mul_one] <;> tauto

/-- A weighted sector used in a finite expansion of a dispersion row. -/
structure SpinSectorFI where
  Q : ℕ
  W : GaussianInt → ℝ
  M : ℝ
  lo : ℝ
  hi : ℝ

def SpinSectorFI.Valid (s : SpinSectorFI) (x A : ℝ) (D₀ D₁ : ℕ) : Prop :=
  1 ≤ s.Q ∧ (s.Q : ℝ) ≤ (Real.log x) ^ A ∧ 0 ≤ s.M ∧
  (∀ z ∈ gBoxAll D₀ D₁, |s.W z| ≤ s.M) ∧ SpinPeriodicFI s.Q s.W

noncomputable def SpinSectorFI.eval (s : SpinSectorFI) (w : GaussianInt) : ℝ :=
  if s.lo ≤ Complex.arg (gToComplex w) ∧ Complex.arg (gToComplex w) ≤ s.hi
  then s.W w else 0

/-- The kernel is extended by zero to the entire product. The complementary
divisors are summed first, so cancellation in that sum is retained. -/
noncomputable def spinDispersionKernelFI (x δ : ℝ) (D₀ D₁ M₀ M₁ k : ℕ)
    (v w : GaussianInt) : ℝ :=
  if (v, w) ∈ superGoodOffPos x δ D₀ D₁ then
    archMain k (1 / (Real.log x) ^ 44) M₀ M₁ v w *
      ∑ u ∈ Finset.Icc 1 (D₁ / (largeDThreshold D₁ + 1)), spinSummandFI x D₁ u v w
  else 0

theorem spinDispersion_eq_rowsFI (x δ : ℝ) (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ) :
    (∑ u ∈ Finset.Icc 1 (D₁ / (largeDThreshold D₁ + 1)),
      ∑ zz ∈ superGoodOffPos x δ D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
          spinSummandFI x D₁ u zz.1 zz.2) =
      ∑ v ∈ gBoxAll D₀ D₁, ∑ w ∈ gBoxAll D₀ D₁,
        α v.norm.toNat * α w.norm.toNat * spinDispersionKernelFI x δ D₀ D₁ M₀ M₁ k v w := by
  rw [Finset.sum_comm]
  conv_rhs => rw [← Finset.sum_product']
  have hs : superGoodOffPos x δ D₀ D₁ ⊆ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁ :=
    fun _ hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
  refine (Finset.sum_congr (s₂ := superGoodOffPos x δ D₀ D₁)
    (g := fun zz : GaussianInt × GaussianInt => α zz.1.norm.toNat * α zz.2.norm.toNat *
      spinDispersionKernelFI x δ D₀ D₁ M₀ M₁ k zz.1 zz.2) rfl ?_).trans
        (Finset.sum_subset hs ?_)
  · rintro ⟨v,w⟩ hz
    simp only [spinDispersionKernelFI, hz, ↓reduceIte, Finset.mul_sum, mul_assoc]
  · rintro ⟨v,w⟩ _ hz
    simp [spinDispersionKernelFI, hz]

/-- The modulus, sector and weight may all change with the outer point.
The loss is the sum of the weight bounds, with no extra factor for the
number of residue classes in each term. -/
theorem primeFactored_spin_rows_log_le
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D₁ : ℕ) (α : ℕ → ℝ) (I : GaussianInt → Finset ℕ)
        (s : GaussianInt → ℕ → SpinSectorFI),
      2 ≤ D₀ → D₀ ≤ D₁ → x ^ ((1 : ℝ) / 5) ≤ (D₀ : ℝ) → (D₁ : ℝ) ≤ x →
      PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
      (∀ v ∈ gBoxAll D₀ D₁, ∀ i ∈ I v, (s v i).Valid x A D₀ D₁) →
      |∑ v ∈ gBoxAll D₀ D₁, ∑ w ∈ gBoxAll D₀ D₁,
        α v.norm.toNat * α w.norm.toNat *
          ((gSpin w : ℝ) * ∑ i ∈ I v, (s v i).eval w)| ≤
        C * D₁ / (Real.log x) ^ B *
          ∑ v ∈ gBoxAll D₀ D₁, |α v.norm.toNat| * ∑ i ∈ I v, (s v i).M := by
  obtain ⟨C, hc, h⟩ := primeFactored_gBoxAll_spin_weighted_sector_log_le A B hA hB
  refine ⟨C, hc, ?_⟩
  intro x hx D₀ D₁ α I s hd hd' hx0 hx1 ha hs
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => ?_)
  have he : (∑ w ∈ gBoxAll D₀ D₁, α v.norm.toNat * α w.norm.toNat *
      ((gSpin w : ℝ) * ∑ i ∈ I v, (s v i).eval w)) =
      α v.norm.toNat * ∑ i ∈ I v,
        spinSectorSumFI D₀ D₁ α (s v i).W (s v i).lo (s v i).hi := by
    unfold spinSectorSumFI
    rw [Finset.sum_comm (s := I v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold SpinSectorFI.eval
    split <;> ring
  rw [he, abs_mul, mul_left_comm _ |α v.norm.toNat|, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  obtain ⟨hq, hq', hm, hw, hp⟩ := hs v hv i hi
  exact (h x hx D₀ D₁ _ α _ _ _ _ hd hd' hx0 hx1 hq hq' ha hm hw hp).trans_eq (by ring)

/-- A bound for the exact left side of the dispersion problem. The error is
kept as a signed sum, so subsequent estimates can still exploit cancellation.
If the kernel is represented exactly, the second term vanishes. -/
theorem primeFactored_spinDispersion_sector_log_le
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (δ : ℝ) (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ) (I : GaussianInt → Finset ℕ)
        (s : GaussianInt → ℕ → SpinSectorFI),
      2 ≤ D₀ → D₀ ≤ D₁ → x ^ ((1 : ℝ) / 5) ≤ (D₀ : ℝ) → (D₁ : ℝ) ≤ x →
      PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
      (∀ v ∈ gBoxAll D₀ D₁, ∀ i ∈ I v, (s v i).Valid x A D₀ D₁) →
      |∑ u ∈ Finset.Icc 1 (D₁ / (largeDThreshold D₁ + 1)),
        ∑ zz ∈ superGoodOffPos x δ D₀ D₁,
          α zz.1.norm.toNat * α zz.2.norm.toNat *
            archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
            spinSummandFI x D₁ u zz.1 zz.2| ≤
        C * D₁ / (Real.log x) ^ B *
          (∑ v ∈ gBoxAll D₀ D₁, |α v.norm.toNat| * ∑ i ∈ I v, (s v i).M) +
        |∑ v ∈ gBoxAll D₀ D₁, ∑ w ∈ gBoxAll D₀ D₁,
          α v.norm.toNat * α w.norm.toNat *
            (spinDispersionKernelFI x δ D₀ D₁ M₀ M₁ k v w -
              (gSpin w : ℝ) * ∑ i ∈ I v, (s v i).eval w)| := by
  obtain ⟨C, hc, h⟩ := primeFactored_spin_rows_log_le A B hA hB
  refine ⟨C, hc, ?_⟩
  intro x hx δ D₀ D₁ M₀ M₁ k α I s hd hd' hx0 hx1 ha hs
  have hb := h x hx D₀ D₁ α I s hd hd' hx0 hx1 ha hs
  rw [spinDispersion_eq_rowsFI]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have ht : ∀ a b c : ℝ, |b| ≤ c → |a| ≤ c + |a - b| := by
    intro a b c hbc
    calc
      |a| = |b + (a - b)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hbc le_rfl)
  exact ht _ _ _ hb

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped Classical

private lemma spinFactorsCountFI {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (padicValNat p n + 1) ≤ n.divisors.card := by
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hn
  rw [hcard]
  have hcongr : ∏ p ∈ P, (padicValNat p n + 1) = ∏ p ∈ P, (n.factorization p + 1) :=
    Finset.prod_congr rfl fun p hp => by
      rw [Nat.factorization_def n (hP p hp), ← Nat.padicValNat_def]
  rw [hcongr]
  have hsplit : ∏ p ∈ P, (n.factorization p + 1) = ∏ p ∈ P ∩ n.primeFactors, (n.factorization p + 1) := by
    symm
    refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
    have hnot_pf : p ∉ n.primeFactors := fun h => hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
    have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      hnot_pf (Nat.mem_primeFactors.mpr ⟨hP p hp, hd, hn⟩))
    rw [h0, zero_add]
  rw [hsplit]
  exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right (fun _ _ _ => Nat.succ_pos _)

lemma spinSummandBoundFI {x δ : ℝ} {D₀ D : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D) (u : ℕ) :
    |spinSummandFI x D u zz.1 zz.2| ≤ ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) := by
  have hmem := (Finset.mem_filter.mp hz).1
  obtain ⟨hbox, hcut, _⟩ := Finset.mem_filter.mp hmem
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hbox
  have hn : (gCross zz.1 zz.2).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hcut))
  have he : complementaryJacobiFI x D u zz.1 zz.2 = spinSummandFI x D u zz.1 zz.2 :=
    complementaryJacobiFI_eq_spin hz u
  rw [← he]
  unfold complementaryJacobiFI
  dsimp only
  split
  · let d := (gCross zz.1 zz.2).natAbs / u
    let S := oddPrimesLe (P0Clean x) \ d.primeFactors
    have hp (p : ℕ) (h : p ∈ S) := mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp h).1
    have hprod : |∏ p ∈ S, localF2NonJac (P0Clean x) zz.1 zz.2 p| ≤
        ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) := by
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) (fun p h =>
        abs_localF2NonJac_le_padicVal_add_one (hp p h).1 (hp p h).2.1 (hp p h).2.2
          (mem_gBoxAll_iff.mp h₁).1 (mem_gBoxAll_iff.mp h₂).1)).trans ?_
      exact_mod_cast spinFactorsCountFI hn (P := S) (fun p h => (hp p h).1)
    have hw : |jacWeight d| ≤ 1 := by
      unfold jacWeight
      rw [Finset.abs_prod]
      apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro p h
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
      rw [abs_le]
      constructor <;> linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp',
        (by positivity : (0 : ℝ) ≤ 1 / p)]
    have hj : |(jacobiSym (zz.1.re * zz.2.re) d : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy (zz.1.re * zz.2.re) d with h | h | h <;> rw [h] <;> norm_num
    unfold upperJacobiFI
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hprod hw (abs_nonneg _) (by positivity)) hj
      (abs_nonneg _) (by positivity)).trans (by simp)
  · simp

lemma spinSumPerPairFI {x δ : ℝ} {D₀ D : ℕ} {zz : GaussianInt × GaussianInt}
    (hz : zz ∈ superGoodOffPos x δ D₀ D) (U : Finset ℕ) :
    ∑ u ∈ U, |spinSummandFI x D u zz.1 zz.2| ≤ (Real.log x) ^ 80 := by
  let n := (gCross zz.1 zz.2).natAbs
  have hcut := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
  have hn : n ≠ 0 :=
    Int.natAbs_ne_zero.mpr (abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hcut))
  have hc : (n.divisors.card : ℝ) ≤ (Real.log x) ^ 40 :=
    (Nat.cast_le.mpr (Finset.mem_filter.mp hz).2.1).trans (Nat.floor_le (by positivity))
  calc
    _ = ∑ u ∈ U.filter (fun u => u ∣ n), |spinSummandFI x D u zz.1 zz.2| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro u hu h
      have hu' : ¬ u ∣ n := fun hh => h (Finset.mem_filter.mpr ⟨hu, hh⟩)
      unfold spinSummandFI
      dsimp only
      rw [ite_eq_right hu', abs_zero]
    _ ≤ ∑ _u ∈ n.divisors, (n.divisors.card : ℝ) := by
      refine (Finset.sum_le_sum (fun u _ => spinSummandBoundFI hz u)).trans ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hu).2, hn⟩
      · intros; positivity
    _ = (n.divisors.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, sq]
    _ ≤ ((Real.log x) ^ 40) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
    _ = _ := by rw [← pow_mul]

theorem spinNonzeroHighCardFI (x δ : ℝ) (D₀ D E : ℕ) (hD : 1 ≤ D) :
    ((SpinHighPairsFI x δ D₀ D E).filter
      (fun zz => ∃ u, spinSummandFI x D u zz.1 zz.2 ≠ 0)).card ≤
      64 * D * (D.sqrt / 2 ^ (E + 1)) * (2 * D.sqrt + 1) := by
  let S := SpinHighBoxFI D₀ D E
  let T := gBoxAll D₀ D
  have hsub : ((SpinHighPairsFI x δ D₀ D E).filter
      (fun zz => ∃ u, spinSummandFI x D u zz.1 zz.2 ≠ 0)) ⊆ (S ×ˢ T) ∪ (T ×ˢ S) := by
    intro zz hz
    obtain ⟨hz', u, hn⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz'', hh⟩ := Finset.mem_filter.mp hz'
    obtain ⟨ha, hb⟩ := SpinNonzeroFI hz'' hn
    obtain ⟨ht, ht'⟩ := Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hz'').1).1
    apply Finset.mem_union.mpr
    by_cases hc : SpinLowFI E zz.1
    · exact Or.inr (Finset.mem_product.mpr ⟨ht, Finset.mem_filter.mpr
        ⟨ht', hb, fun h => hh ⟨hc, h⟩⟩⟩)
    · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ht, ha, hc⟩, ht'⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product]
  have hs := SpinHighBoxCardFI D₀ D E
  have ht := card_gBoxAll_le (D₀ := D₀) hD
  exact (Nat.add_le_add (Nat.mul_le_mul hs ht) (Nat.mul_le_mul ht hs)).trans (by ring_nf; exact le_rfl)
theorem spinHighUniformBoundFI {x δ A : ℝ} {D₀ D : ℕ} (hD : 1 ≤ D) (E : ℕ)
    (W : GaussianInt × GaussianInt → ℝ) (hA : 0 ≤ A)
    (hw : ∀ z ∈ superGoodOffPos x δ D₀ D, |W z| ≤ A) (U : Finset ℕ) :
    |∑ u ∈ U, ∑ z ∈ SpinHighPairsFI x δ D₀ D E, W z * spinSummandFI x D u z.1 z.2| ≤
    ((64 * D * (D.sqrt / 2 ^ (E + 1)) * (2 * D.sqrt + 1) : ℕ) : ℝ) *
      (A * (Real.log x) ^ 80) := by
  let S := SpinHighPairsFI x δ D₀ D E
  let T := S.filter (fun z => ∃ u, spinSummandFI x D u z.1 z.2 ≠ 0)
  let F := fun z : GaussianInt × GaussianInt => W z * ∑ u ∈ U, spinSummandFI x D u z.1 z.2
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hsum : ∑ z ∈ T, F z = ∑ z ∈ S, F z := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have he (u : ℕ) : spinSummandFI x D u z.1 z.2 = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hz, u, h⟩)
    simp [F, he]
  change |∑ z ∈ S, F z| ≤ _
  rw [← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ T, A * Real.log x ^ 80 := by
      refine Finset.sum_le_sum (fun z hz => ?_)
      have hgood := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      unfold F
      rw [abs_mul]
      exact mul_le_mul (hw z hgood) ((Finset.abs_sum_le_sum_abs _ _).trans
        (spinSumPerPairFI hgood U)) (abs_nonneg _) hA
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (spinNonzeroHighCardFI x δ D₀ D E hD))
        (by positivity)

private lemma spinHighCountScaleFI {D E : ℕ} (hD : 1 ≤ D) :
    ((64 * D * (D.sqrt / 2 ^ (E + 1)) * (2 * D.sqrt + 1) : ℕ) : ℝ) ≤
    192 * (D : ℝ) ^ 2 / 2 ^ (E + 1) := by
  have ht : (1 : ℝ) ≤ (D.sqrt : ℝ) := by
    exact_mod_cast Nat.le_sqrt.mpr (show 1 * 1 ≤ D by simpa using hD)
  have hs : (D.sqrt : ℝ) ^ 2 ≤ (D : ℝ) := by
    rw [sq]; exact_mod_cast Nat.sqrt_le D
  have hq : ((D.sqrt / 2 ^ (E + 1) : ℕ) : ℝ) ≤ D.sqrt / (2 : ℝ) ^ (E + 1) := by
    have h : ((D.sqrt / 2 ^ (E + 1) : ℕ) : ℝ) ≤ (D.sqrt : ℝ) / ((2 ^ (E + 1) : ℕ) : ℝ) := Nat.cast_div_le
    simpa using h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (64 : ℝ) * D * (D.sqrt / (2 : ℝ) ^ (E + 1)) * (3 * D.sqrt) := by
      push_cast
      gcongr
      linarith
    _ = 192 * D * (D.sqrt : ℝ) ^ 2 / 2 ^ (E + 1) := by ring
    _ ≤ _ := by rw [sq (D : ℝ), ← mul_assoc]; gcongr

private lemma spinHighWeightFI {x : ℝ} {D M : ℕ} (hD : 1 ≤ D)
    (hm : D * M ≤ ⌊x⌋₊) (hx : 0 < x) (hl : 10 ≤ Real.log x) :
    2 * Real.sqrt (2 * (M : ℝ)) * Real.log (2 / (1 / (Real.log x) ^ 44)) /
      Real.sqrt (D : ℝ) ≤ 400 * Real.sqrt x * Real.log x / (D : ℝ) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hp : 0 < Real.log x := by linarith
  have hlog : Real.log (2 / (1 / (Real.log x) ^ 44)) ≤ 100 * Real.log x := by
    rw [show 2 / (1 / Real.log x ^ 44) = 2 * Real.log x ^ 44 by rw [one_div, div_eq_mul_inv, inv_inv], Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hp, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hDM : (D : ℝ) * M ≤ x :=
    by rw [← Nat.cast_mul]; exact (Nat.cast_le.mpr hm).trans (Nat.floor_le hx.le)
  have hs : Real.sqrt (2 * (M : ℝ)) * Real.sqrt D ≤ 2 * Real.sqrt x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd.le, Real.sq_sqrt hx.le]
    nlinarith
  calc
    _ ≤ 2 * Real.sqrt (2 * (M : ℝ)) * (100 * Real.log x) / Real.sqrt D := by gcongr
    _ = 200 * (Real.sqrt (2 * (M : ℝ)) * Real.sqrt D) * Real.log x / D := by
      field_simp
      rw [Real.sq_sqrt hd.le]
      ring
    _ ≤ 200 * (2 * Real.sqrt x) * Real.log x / D := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem spinHighBudgetFI {x δ : ℝ} {D₀ D M₀ M₁ k E : ℕ} (hx : 0 < x)
    (hl : 100000 ≤ Real.log x) (hd : 1 ≤ D₀) (hdn : D₀ ≤ D) (hn : D ≤ 2 * D₀)
    (hm : D * M₁ ≤ ⌊x⌋₊) (hE : Real.log x ^ 125 ≤ (2 : ℝ) ^ (E + 1))
    {α : ℕ → ℝ} (ha : ∀ d, |α d| ≤ 1) (U : Finset ℕ) :
    |∑ u ∈ U, ∑ zz ∈ SpinHighPairsFI x δ D₀ D E, α zz.1.norm.toNat * α zz.2.norm.toNat *
      archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 * spinSummandFI x D u zz.1 zz.2| ≤
    1 / 32 * ((D : ℝ) * Real.sqrt x / (576 * Real.log x ^ 42)) := by
  let L := Real.log x
  have hp : 0 < L := by unfold L; linarith
  have hl1 : 1 ≤ L := by unfold L; linarith
  have hD := hd.trans hdn
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hδ : 1 / L ^ 44 ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) ((by unfold L; linarith : (2:ℝ) ≤ L).trans
      (le_self_pow₀ hl1 (by decide)))
  let W := fun zz : GaussianInt × GaussianInt => α zz.1.norm.toNat * α zz.2.norm.toNat *
    archMain k (1 / L ^ 44) M₀ M₁ zz.1 zz.2
  let A := 400 * Real.sqrt x * L / (D : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hw : ∀ z ∈ superGoodOffPos x δ D₀ D, |W z| ≤ A := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    have ht := (abs_archMain_le_of_mem_gBoxAll (M₀ := M₀) (k := k) (by positivity) hδ hd hn hz₁ hz₂).trans
      (spinHighWeightFI hD hm hx (by linarith))
    unfold W
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (ha _) (ha _) (abs_nonneg _) zero_le_one) ht
      (abs_nonneg _) (by norm_num)).trans (by simp [A,L])
  have he : (192 : ℝ) * 400 * 32 * 576 * L ^ 123 ≤ (2 : ℝ) ^ (E + 1) := by
    refine le_trans ?_ hE
    change _ ≤ L ^ 125
    rw [show L ^ 125 = L ^ 2 * L ^ 123 by rw [← pow_add]]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (by norm_num : (192 : ℝ) * 400 * 32 * 576 ≤ 100000 ^ 2)
      (pow_le_pow_left₀ (by norm_num) hl 2)
  refine (spinHighUniformBoundFI hD E W hA hw U).trans ?_
  refine (mul_le_mul_of_nonneg_right (spinHighCountScaleFI (E := E) hD) (by positivity)).trans ?_
  change 192 * (D : ℝ) ^ 2 / (2 : ℝ) ^ (E + 1) * (400 * Real.sqrt x * L / (D : ℝ) * L ^ 80)
    ≤ 1 / 32 * ((D : ℝ) * Real.sqrt x / (576 * L ^ 42))
  have hs := Real.sqrt_pos.mpr hx
  field_simp
  linarith only [he]

noncomputable def spinCutoffFI (x : ℝ) : ℕ := Nat.log 2 ⌈Real.log x ^ 125⌉₊

def LowSpinDispersionBoundFI : Prop :=
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            |∑ u ∈ Finset.Icc 1 (D₁ / (largeDThreshold D₁ + 1)),
              ∑ zz ∈ SpinLowPairsFI x δ D₀ D₁ (spinCutoffFI x),
                α zz.1.norm.toNat * α zz.2.norm.toNat *
                  archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                  spinSummandFI x D₁ u zz.1 zz.2| ≤
            (3 / 16 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42))

theorem spin_dispersion_of_low (h : LowSpinDispersionBoundFI) : SpinDispersionBoundFI := by
  intro δ hd hd'
  obtain ⟨X, hX, hh⟩ := h δ hd hd'
  refine ⟨max X (Real.exp 100000), hX.trans (le_max_left _ _), ?_⟩
  intro x hx D₀ D M₀ M₁ k α hD hDn hN hN' hM hM' hM₂ hm hlo hk ha
  obtain ⟨hxx, hex⟩ := max_le_iff.mp hx
  have hx16 := hX.trans hxx
  have hx0 : 0 < x := by linarith
  have hl : 100000 ≤ Real.log x := by
    have hh' := Real.log_le_log (Real.exp_pos _) hex
    rwa [Real.log_exp] at hh'
  have hD₀ : 1 ≤ D₀ := le_trans (Nat.le_floor
    (by rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by positivity))) hD
  have hE : Real.log x ^ 125 ≤ (2 : ℝ) ^ (spinCutoffFI x + 1) := by
    have hg : ⌈Real.log x ^ 125⌉₊ ≤ 2 ^ (spinCutoffFI x + 1) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈Real.log x ^ 125⌉₊).le
    have hg' := (Nat.le_ceil (Real.log x ^ 125)).trans (Nat.cast_le.mpr hg)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hg'
    exact hg'
  have hlow := hh x hxx D₀ D M₀ M₁ k α hD hDn hN hN' hM hM' hM₂ hm hlo hk ha
  have hhigh := spinHighBudgetFI (δ := δ) (M₀ := M₀) (k := k) hx0 hl hD₀ hDn hN hm hE ha.bound
    (Finset.Icc 1 (D / (largeDThreshold D + 1)))
  refine le_trans (le_of_eq (congrArg abs ?_))
    ((abs_add_le _ _).trans ((add_le_add hlow hhigh).trans (le_of_eq (by ring))))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  unfold SpinLowPairsFI SpinHighPairsFI
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
