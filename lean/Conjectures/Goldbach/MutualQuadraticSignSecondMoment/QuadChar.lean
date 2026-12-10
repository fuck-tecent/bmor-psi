import Conjectures.Goldbach.SummandConductorCubicDiagonal.PartA

/-!
Shared definitions for the mutual quadratic sign second moment, the
Legendre-symbol Dirichlet character, and the reduction of the frozen
pair sum to a half sum over the larger prime of each pair.
-/

namespace QuadSign

open Finset ArithmeticFunction CubicDiagonal

noncomputable section

/-- Row over conductors `q ∈ P` that are the larger summand of `N`. -/
def halfRow (P : Finset ℕ) (N : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ q ∈ P.filter (fun q => q < N ∧ N < 2 * q),
    (f (N - q) : ℂ) * χ q ((N - q : ℕ) : ZMod q)

def quadEnergy (X : ℕ) (g : ℕ → ℂ) : ℝ :=
  ∑ N ∈ Finset.Ioc X (2 * X), ‖g N‖ ^ 2

def quadCutoff (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))

def quadBilinearTail (U V : ℕ) : ArithmeticFunction ℝ :=
  (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
      afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
    (vonMangoldt - afCut V vonMangoldt)

/-- Common shape of the Type I and Type II energy bounds. -/
def EnergyBound (F : ℕ → ArithmeticFunction ℝ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
    ∀ X R : ℕ, X₀ ≤ X → X ≤ 4 * R → R ≤ 2 * X →
      ∀ P : Finset ℕ, P ⊆ Finset.Ioc R (2 * R) →
        (∀ p ∈ P, p.Prime) →
        ∀ χ : (p : ℕ) → DirichletCharacter ℂ p,
          (∀ p ∈ P, χ p ≠ 1) →
          (∀ p ∈ P, ∀ x : ZMod p, ‖χ p x‖ ≤ 1) →
          quadEnergy X (fun N => halfRow P N χ (F X)) ≤ C * (X : ℝ) ^ (3 - δ)

theorem halfRow_add (P : Finset ℕ) (N : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f g : ArithmeticFunction ℝ) :
    halfRow P N χ (f + g) = halfRow P N χ f + halfRow P N χ g := by
  unfold halfRow
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [show (f + g) (N - q) = f (N - q) + g (N - q) from rfl]
  push_cast
  ring

theorem halfRow_sub (P : Finset ℕ) (N : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f g : ArithmeticFunction ℝ) :
    halfRow P N χ (f - g) = halfRow P N χ f - halfRow P N χ g := by
  unfold halfRow
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [show (f - g) (N - q) = f (N - q) - g (N - q) from rfl]
  push_cast
  ring

/-! ### The Legendre-symbol character -/

/-- Quadratic character modulo an odd prime, trivial character otherwise. -/
def quadChar (p : ℕ) : DirichletCharacter ℂ p :=
  if h : p.Prime ∧ p ≠ 2 then
    haveI : Fact p.Prime := ⟨h.1⟩
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  else 1

theorem quadChar_apply {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (x : ZMod p) :
    quadChar p x = ((quadraticChar (ZMod p) x : ℤ) : ℂ) := by
  unfold quadChar
  split_ifs with h
  · rfl
  · exact absurd ⟨hp.out, h2⟩ h

theorem quadChar_ne_one {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : quadChar p ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact h2
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hF
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, quadraticChar_zero] at ha
    norm_num at ha
  have hval : quadChar p a = -1 := by
    rw [quadChar_apply h2, ha]
    simp
  intro h
  rw [h, MulChar.one_apply (Ne.isUnit ha0)] at hval
  norm_num at hval

theorem quadChar_norm_le_one (p : ℕ) (x : ZMod p) : ‖quadChar p x‖ ≤ 1 :=
  DirichletCharacter.norm_le_one _ _

theorem quadChar_natCast {q : ℕ} [Fact q.Prime] (h2 : q ≠ 2) (p : ℕ) :
    quadChar q (p : ZMod q) = ((legendreSym q (p : ℤ) : ℤ) : ℂ) := by
  rw [quadChar_apply h2]
  simp [legendreSym]

theorem isSquare_natCast_iff {q : ℕ} [Fact q.Prime] (p : ℕ) :
    IsSquare ((p : ℤ) : ZMod q) ↔ ∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q := by
  rw [Int.cast_natCast]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.val, ZMod.val_lt r, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val, hr, pow_two]
  · rintro ⟨a, _, ha⟩
    refine ⟨(a : ZMod q), ?_⟩
    have h := (ZMod.natCast_eq_natCast_iff' (a ^ 2) p q).mpr ha
    push_cast at h
    rw [← h, pow_two]

/-- Any function with the three defining values of the frozen sign agrees
with the Legendre symbol at every prime modulus. -/
theorem frozen_eq_legendre (χf : ℕ → ℕ → ℝ)
    (hχ0 : ∀ p q : ℕ, q ∣ p → χf p q = 0)
    (hχ1 : ∀ p q : ℕ, ¬ q ∣ p → (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) → χf p q = 1)
    (hχ2 : ∀ p q : ℕ, ¬ q ∣ p → ¬ (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) →
      χf p q = -1)
    {q : ℕ} [Fact q.Prime] (p : ℕ) :
    χf p q = (legendreSym q (p : ℤ) : ℝ) := by
  by_cases h : q ∣ p
  · have hl : legendreSym q (p : ℤ) = 0 := (legendreSym.eq_zero_iff q _).mpr (by
      rw [Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff p q).mpr h)
    rw [hχ0 p q h, hl]
    simp
  have h0 : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast]
    exact fun h' => h ((ZMod.natCast_eq_zero_iff p q).mp h')
  by_cases hs : ∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q
  · rw [hχ1 p q h hs, (legendreSym.eq_one_iff q h0).mpr ((isSquare_natCast_iff p).mpr hs)]
    simp
  · rw [hχ2 p q h hs, (legendreSym.eq_neg_one_iff q).mpr
      (fun hh => hs ((isSquare_natCast_iff p).mp hh))]
    simp

theorem odd_prime_mod_four {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h := hp.eq_one_or_self_of_dvd 2
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · exact absurd (h (even_iff_two_dvd.mp he)) (by omega)
    · exact Nat.odd_iff.mp ho
  omega

/-- Quadratic reciprocity in the frozen form: when `4 ∣ p + q`, one of the
two odd primes is `1 mod 4`, so the two signs agree. -/
theorem frozen_symm (χf : ℕ → ℕ → ℝ)
    (hχ0 : ∀ p q : ℕ, q ∣ p → χf p q = 0)
    (hχ1 : ∀ p q : ℕ, ¬ q ∣ p → (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) → χf p q = 1)
    (hχ2 : ∀ p q : ℕ, ¬ q ∣ p → ¬ (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) →
      χf p q = -1)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (h4 : 4 ∣ p + q) : χf p q = χf q p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [frozen_eq_legendre χf hχ0 hχ1 hχ2 (q := q) p,
    frozen_eq_legendre χf hχ0 hχ1 hχ2 (q := p) q]
  rcases odd_prime_mod_four hp hp2 with h1 | h3
  · rw [legendreSym.quadratic_reciprocity_one_mod_four h1 hq2]
  · have h1 : q % 4 = 1 := by
      rcases odd_prime_mod_four hq hq2 with h | h <;> omega
    rw [legendreSym.quadratic_reciprocity_one_mod_four h1 hp2]

/-! ### Reduction of the frozen pair sum -/

theorem not_prime_of_even {n : ℕ} (h2 : 2 ∣ n) (h4 : 4 ≤ n) : ¬ n.Prime := by
  intro hp
  have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2)
  omega

/-- The frozen pair sum is twice the half sum over the larger prime. -/
theorem pairSum_eq_two_half (w : ℕ → ℝ)
    (hw0 : ∀ n : ℕ, ¬ n.Prime → w n = 0)
    (χf : ℕ → ℕ → ℝ)
    (hχ0 : ∀ p q : ℕ, q ∣ p → χf p q = 0)
    (hχ1 : ∀ p q : ℕ, ¬ q ∣ p → (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) → χf p q = 1)
    (hχ2 : ∀ p q : ℕ, ¬ q ∣ p → ¬ (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) →
      χf p q = -1)
    (N : ℕ) (h4 : 4 ∣ N) (h8 : 8 ≤ N) :
    (∑ p ∈ Finset.range (N + 1), w p * w (N - p) * χf p (N - p)) =
      2 * ∑ q ∈ (Finset.range (N + 1)).filter (fun q => N < 2 * q),
        w q * w (N - q) * χf (N - q) q := by
  classical
  set F : ℕ → ℝ := fun p => w p * w (N - p) * χf p (N - p) with hF
  set G : ℕ → ℝ := fun q => w q * w (N - q) * χf (N - q) q with hG
  -- both summands prime forces both odd and distinct from N / 2
  have hpair : ∀ p, p ≤ N → p.Prime → (N - p).Prime → p ≠ 2 ∧ N - p ≠ 2 := by
    intro p hpN hp hq
    constructor
    · rintro rfl
      exact not_prime_of_even (by omega) (by omega) hq
    · intro h
      exact not_prime_of_even (n := p) (by omega) (by omega) hp
  have hFG : ∀ p, p ≤ N → F p = G p := by
    intro p hpN
    simp only [hF, hG]
    by_cases hp : p.Prime
    · by_cases hq : (N - p).Prime
      · obtain ⟨hp2, hq2⟩ := hpair p hpN hp hq
        rw [frozen_symm χf hχ0 hχ1 hχ2 hp hq hp2 hq2 (by rwa [Nat.add_sub_of_le hpN])]
      · simp [hw0 _ hq]
    · simp [hw0 _ hp]
  have hrefl : ∀ p, p ≤ N → F (N - p) = G p := by
    intro p hpN
    simp only [hF, hG, Nat.sub_sub_self hpN]
    ring
  have hmid : ∀ p, 2 * p = N → F p = 0 := by
    intro p hp
    have : ¬ p.Prime := not_prime_of_even (by omega) (by omega)
    simp [hF, hw0 _ this]
  rw [← sum_filter_add_sum_filter_not (range (N + 1)) (fun p => N < 2 * p)]
  rw [← sum_filter_add_sum_filter_not ((range (N + 1)).filter (fun p => ¬ N < 2 * p))
    (fun p => 2 * p < N)]
  have h1 : ∑ p ∈ (range (N + 1)).filter (fun p => N < 2 * p), F p =
      ∑ q ∈ (range (N + 1)).filter (fun q => N < 2 * q), G q :=
    sum_congr rfl fun p hp => hFG p (by
      have := mem_range.mp (mem_filter.mp hp).1; omega)
  have h2 : ∑ p ∈ ((range (N + 1)).filter (fun p => ¬ N < 2 * p)).filter
      (fun p => 2 * p < N), F p =
      ∑ q ∈ (range (N + 1)).filter (fun q => N < 2 * q), G q := by
    refine sum_nbij' (fun p => N - p) (fun q => N - q) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_range] at hp ⊢
      omega
    · intro q hq
      simp only [mem_filter, mem_range] at hq ⊢
      omega
    · intro p hp
      simp only [mem_filter, mem_range] at hp
      omega
    · intro q hq
      simp only [mem_filter, mem_range] at hq
      omega
    · intro p hp
      simp only [mem_filter, mem_range] at hp
      have hpN : p ≤ N := by omega
      rw [← hrefl (N - p) (Nat.sub_le N p), Nat.sub_sub_self hpN]
  have h3 : ∑ p ∈ ((range (N + 1)).filter (fun p => ¬ N < 2 * p)).filter
      (fun p => ¬ 2 * p < N), F p = 0 := by
    refine sum_eq_zero fun p hp => hmid p ?_
    simp only [mem_filter, mem_range] at hp
    omega
  rw [h1, h2, h3]
  ring

end

end QuadSign
