import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRing
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRootCount
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicLFunction

/-!
# Module 4A: Binary Cubic Lattice Geometry and Type I Distribution Bounds

Establishes the local congruence structure and 2D lattice-point counting estimates
for the binary cubic form a^3 + 2*b^3 = 0 (mod d):

1. Congruence root count rhoCubic(d) = #{r in ZMod d : r^3 + 2 = 0}:
   - Exact equality rhoCubic d = cubicRootCount d via r |-> -r.
   - CRT multiplicativity: rhoCubic (m * n) = rhoCubic m * rhoCubic n for coprime m, n.
   - Prime bound rhoCubic p <= 3 and squarefree factorization.
2. Homogeneous partition for coprime pairs (a, b):
   - Nat.Coprime a b and d | a^3 + 2*b^3 forces Nat.Coprime b d.
   - Unique root r in cubicCongRoots d with a = r * b (mod d).
3. Small-d Type I asymptotic per lattice L(d, r) = {(a, b) : d | a - r*b}:
   - |#(L(d, r) cap [1, N]^2) - N^2 / d| <= N.
4. 2D Minkowski shortest-vector geometry and large-d lattice upper bound:
   - Pigeonhole existence of nonzero (u, v) in L(d, r) with max(|u|, |v|) <= sqrt(d).
   - Fiber-separation count: #(L(d, r) cap [1, N]^2) <= 4*N^2/d + 5*N/lambda_1 + 1.
5. Cubic norm lower bound on lambda_1(d, r):
   - From u^3 + 2*v^3 != 0 for (u, v) != (0, 0) and d | u^3 + 2*v^3, we obtain
     d <= 3 * lambda_1(d, r)^3, giving the pointwise bound
     #(L(d, r) cap [1, N]^2) <= 4*N^2/d + 8*N/d^(1/3) + 1.
-/

namespace HeathBrown2001

open Finset

/-! ## Section 1: Congruence Roots r^3 + 2 = 0 (mod d) and CRT Multiplicativity -/

/-- The finite set of solutions to r^3 + 2 = 0 in ZMod d. -/
def cubicCongRoots (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  (Finset.univ : Finset (ZMod d)).filter (fun r => r ^ 3 + 2 = 0)

/-- Number of solutions to r^3 + 2 = 0 in ZMod d (0 if d = 0). -/
def rhoCubic (d : ℕ) : ℕ :=
  if h : d = 0 then 0
  else
    haveI : NeZero d := ⟨h⟩
    (cubicCongRoots d).card

lemma rhoCubic_zero : rhoCubic 0 = 0 := by
  unfold rhoCubic; simp

lemma rhoCubic_eq_card {d : ℕ} [NeZero d] :
    rhoCubic d = (cubicCongRoots d).card := by
  unfold rhoCubic
  simp [NeZero.ne d]

/-- Negation r |-> -r bijects {r^3 + 2 = 0} with {x^3 = 2} in ZMod d. -/
lemma rhoCubic_eq_cubicRootCount (d : ℕ) : rhoCubic d = cubicRootCount d := by
  by_cases hd : d = 0
  · subst hd; unfold rhoCubic cubicRootCount; simp
  · have : NeZero d := ⟨hd⟩
    rw [rhoCubic_eq_card, cubicRootCount_eq_card]
    unfold cubicCongRoots
    refine Finset.card_bij (fun r _ => -r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hneg : (-r) ^ 3 = -(r ^ 3) := by ring
      rw [hneg]
      linear_combination -hr
    · intro r₁ _ r₂ _ h
      exact neg_inj.mp h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨-x, ?_, neg_neg x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hneg : (-x) ^ 3 = -(x ^ 3) := by ring
      rw [hneg, hx]
      ring

lemma rhoCubic_one : rhoCubic 1 = 1 := by
  unfold rhoCubic
  decide

lemma rhoCubic_two : rhoCubic 2 = 1 := by
  rw [rhoCubic_eq_cubicRootCount, cubicRootCount_two]

lemma rhoCubic_three : rhoCubic 3 = 1 := by
  rw [rhoCubic_eq_cubicRootCount, cubicRootCount_three]

lemma rhoCubic_le_three_of_prime {p : ℕ} (hp : p.Prime) : rhoCubic p ≤ 3 := by
  rw [rhoCubic_eq_cubicRootCount]
  by_cases hp5 : 5 ≤ p
  · exact cubicRootCount_le_three hp hp5
  · have hp2 := hp.two_le
    have hp_cases : p = 2 ∨ p = 3 := by
      have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exact absurd hp (by decide)
    rcases hp_cases with rfl | rfl
    · rw [cubicRootCount_two]; omega
    · rw [cubicRootCount_three]; omega

/-- CRT multiplicativity of rhoCubic for coprime moduli m, n. -/
lemma rhoCubic_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    rhoCubic (m * n) = rhoCubic m * rhoCubic n := by
  by_cases hm : m = 0
  · subst hm; simp [rhoCubic_zero]
  by_cases hn : n = 0
  · subst hn; simp [rhoCubic_zero]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨hmn⟩
  rw [rhoCubic_eq_card, rhoCubic_eq_card, rhoCubic_eq_card, ← Finset.card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    simp only [cubicCongRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Finset.mem_product]
    simp only [cubicCongRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    have he : e (r ^ 3 + 2) = 0 := by rw [hr, map_zero]
    rw [map_add, map_pow, map_ofNat] at he
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro r₁ _ r₂ _ h
    exact e.injective h
  · intro p hp
    rw [Finset.mem_product] at hp
    simp only [cubicCongRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [cubicCongRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_add, map_pow, map_ofNat, map_zero, e.apply_symm_apply]
    exact Prod.ext hp.1 hp.2

/-- Product formula for rhoCubic on squarefree integers. -/
lemma rhoCubic_eq_prod_primeFactors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    rhoCubic d = ∏ p ∈ d.primeFactors, rhoCubic p := by
  have hd0 : d ≠ 0 := hd.ne_zero
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1; simp [rhoCubic_one]
    · have hgt1 : 1 < d := by omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      obtain ⟨k, rfl⟩ := hpd
      have hk0 : k ≠ 0 := fun h => hd0 (by simp [h])
      have hpndvd : ¬ p ∣ k := by
        intro hpk
        have hsq : p * p ∣ p * k := mul_dvd_mul_left p hpk
        have hu : IsUnit p := hd p hsq
        exact hp.ne_one (Nat.isUnit_iff.mp hu)
      have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpndvd
      have hk_sqf : Squarefree k := hd.of_mul_right
      have hk_lt : k < p * k := by
        have hp2 := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hk0]
      rw [rhoCubic_mul_of_coprime hcop, ih k hk_lt hk_sqf hk0]
      have hpf : (p * k).primeFactors = insert p k.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hk0, hp.primeFactors]
        ext q
        simp
      have hp_not_mem : p ∉ k.primeFactors := by
        simp [Nat.mem_primeFactors, hpndvd]
      rw [hpf, Finset.prod_insert hp_not_mem]

lemma rhoCubic_le_three_pow_of_squarefree {d : ℕ} (hd : Squarefree d) :
    rhoCubic d ≤ 3 ^ d.primeFactors.card := by
  rw [rhoCubic_eq_prod_primeFactors_of_squarefree hd]
  calc ∏ p ∈ d.primeFactors, rhoCubic p
      ≤ ∏ _p ∈ d.primeFactors, 3 :=
        Finset.prod_le_prod
          (fun p hp => rhoCubic_le_three_of_prime (Nat.prime_of_mem_primeFactors hp))
    _ = 3 ^ d.primeFactors.card := by simp

/-! ## Section 2: Homogeneous Congruence Partition for Coprime Pairs -/

/-- If gcd(a, b) = 1 and d | a^3 + 2*b^3, then gcd(b, d) = 1. -/
lemma coprime_snd_of_dvd_cubic {d a b : ℕ} (hcop : Nat.Coprime a b)
    (hdvd : d ∣ a ^ 3 + 2 * b ^ 3) : Nat.Coprime b d := by
  refine Nat.coprime_of_dvd (fun p hp hpb hpd => ?_)
  have hpcub : p ∣ a ^ 3 + 2 * b ^ 3 := dvd_trans hpd hdvd
  have hpb3 : p ∣ 2 * b ^ 3 := dvd_mul_of_dvd_right (dvd_pow hpb (by omega)) 2
  have hpa3 : p ∣ a ^ 3 := (Nat.dvd_add_left hpb3).mp hpcub
  have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa3
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)

/-- Every coprime pair (a, b) with d | a^3 + 2*b^3 determines a unique root r in cubicCongRoots d
    satisfying a = r * b in ZMod d. -/
lemma exists_unique_root_of_coprime_dvd {d a b : ℕ} [NeZero d]
    (hcop : Nat.Coprime a b) (hdvd : d ∣ a ^ 3 + 2 * b ^ 3) :
    ∃! r : ZMod d, r ∈ cubicCongRoots d ∧ (a : ZMod d) = r * (b : ZMod d) := by
  have hbd : Nat.Coprime b d := coprime_snd_of_dvd_cubic hcop hdvd
  have hub : IsUnit (b : ZMod d) := (ZMod.isUnit_iff_coprime b d).mpr hbd
  obtain ⟨u, hu⟩ := hub
  refine ⟨(a : ZMod d) * (u⁻¹ : (ZMod d)ˣ), ⟨?_, ?_⟩, ?_⟩
  · simp only [cubicCongRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    have hzero : ((a ^ 3 + 2 * b ^ 3 : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ d).mpr hdvd
    push_cast at hzero
    have hmul : (((a : ZMod d) * (u⁻¹ : (ZMod d)ˣ)) ^ 3 + 2) * (b : ZMod d) ^ 3 = 0 := by
      have hbu : (u⁻¹ : (ZMod d)ˣ) * (b : ZMod d) = 1 := by
        rw [← hu]; exact Units.inv_mul u
      calc (((a : ZMod d) * (u⁻¹ : (ZMod d)ˣ)) ^ 3 + 2) * (b : ZMod d) ^ 3
          = (a : ZMod d) ^ 3 * ((u⁻¹ : (ZMod d)ˣ) * (b : ZMod d)) ^ 3 + 2 * (b : ZMod d) ^ 3 := by
            ring
        _ = (a : ZMod d) ^ 3 + 2 * (b : ZMod d) ^ 3 := by rw [hbu]; ring
        _ = 0 := hzero
    have hub3 : IsUnit ((b : ZMod d) ^ 3) := by
      rw [← hu]; exact (u ^ 3).isUnit
    exact hub3.mul_left_eq_zero.mp hmul
  · rw [mul_assoc, ← hu, Units.inv_mul, mul_one]
  · intro r ⟨_, hr⟩
    have hcancel : r * (b : ZMod d) * (u⁻¹ : (ZMod d)ˣ) = (a : ZMod d) * (u⁻¹ : (ZMod d)ˣ) := by
      rw [← hr]
    rw [mul_assoc, ← hu, Units.mul_inv, mul_one] at hcancel
    exact hcancel

/-- Converse: if d | r^3 + 2 and d | a - r*b, then d | a^3 + 2*b^3. -/
lemma dvd_cubic_of_cong {d : ℕ} {r a b : ℤ}
    (hr : (d : ℤ) ∣ r ^ 3 + 2) (h : (d : ℤ) ∣ a - r * b) :
    (d : ℤ) ∣ a ^ 3 + 2 * b ^ 3 := by
  have hident : a ^ 3 + 2 * b ^ 3 =
      (a - r * b) * (a ^ 2 + a * (r * b) + (r * b) ^ 2) + (r ^ 3 + 2) * b ^ 3 := by
    ring
  rw [hident]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hr _)

/-- The 2D lattice predicate L(d, r) = {(a, b) in Z^2 : d | a - r*b}. -/
def inCubicLattice (d : ℕ) (r : ℤ) (a b : ℤ) : Prop :=
  (d : ℤ) ∣ (a - r * b)

/-! ## Section 3: Exact Small-d Box Count (Type I Asymptotic per Root) -/

/-- Exact count of integers a in [1, N] satisfying a = c (mod d): within 1 of N / d. -/
lemma abs_card_Icc_cong_sub_le (N d : ℕ) (hd : 0 < d) (c : ℤ) :
    |(((Finset.Icc 1 N).filter (fun a : ℕ => (d : ℤ) ∣ (a : ℤ) - c)).card : ℝ) -
        (N : ℝ) / (d : ℝ)| ≤ 1 := by
  let r : ℕ := (c % (d : ℤ)).toNat
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hr_mod : (r : ℤ) = c % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg c hdZ.ne')
  have hr_lt : r < d := by
    have hlt : c % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos c hdZ
    omega
  have hfilt : (Finset.Icc 1 N).filter (fun a : ℕ => (d : ℤ) ∣ (a : ℤ) - c) =
      (Finset.Icc 1 N).filter (fun a : ℕ => a % d = r) := by
    ext a
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro hdvd
      have hmod : (a : ℤ) % (d : ℤ) = c % (d : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd hdvd)
      rw [← hr_mod] at hmod
      have : ((a % d : ℕ) : ℤ) = (r : ℤ) := by
        simpa [Int.natCast_emod] using hmod
      exact_mod_cast this
    · intro hmod
      apply Int.dvd_of_emod_eq_zero
      rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← hr_mod, ← hmod]
      simp [Int.natCast_emod]
  rw [hfilt]
  -- Count a in [1, N] with a % d = r: bijection with k such that 1 <= k*d + r <= N.
  let S := (Finset.Icc 1 N).filter (fun a : ℕ => a % d = r)
  have hlower : (N / d : ℕ) ≤ S.card + 1 := by
    -- Inject k in Finset.Ico 1 (N / d) (Wait: k in range (N/d) via (k+1)*d or k*d + r)
    by_cases hr0 : r = 0
    · -- a = (k + 1) * d for k in range (N / d)
      have hsub : (Finset.range (N / d)).image (fun k => (k + 1) * d) ⊆ S := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · nlinarith
        · have h1 : (k + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d hk
          exact le_trans h1 (Nat.div_mul_le_self N d)
        · simp [hr0]
      have hinj : Function.Injective (fun k : ℕ => (k + 1) * d) := by
        intro k₁ k₂ h
        have := Nat.eq_of_mul_eq_mul_right hd h
        omega
      have hcard : (N / d) ≤ S.card := by
        calc N / d = (Finset.range (N / d)).card := by simp
          _ = ((Finset.range (N / d)).image (fun k => (k + 1) * d)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ S.card := Finset.card_le_card hsub
      omega
    · -- r >= 1: a = k * d + r for k in range (N / d) has 1 <= k*d + r <= (N/d - 1)*d + (d - 1) <= N
      have hsub : (Finset.range (N / d)).image (fun k => k * d + r) ⊆ S := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have h1 : (k + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d hk
          have h2 : (N / d) * d ≤ N := Nat.div_mul_le_self N d
          nlinarith
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      have hinj : Function.Injective (fun k : ℕ => k * d + r) := by
        intro k₁ k₂ h
        dsimp only at h
        have h' : k₁ * d = k₂ * d := by omega
        exact Nat.eq_of_mul_eq_mul_right hd h'
      have hcard : (N / d) ≤ S.card := by
        calc N / d = (Finset.range (N / d)).card := by simp
          _ = ((Finset.range (N / d)).image (fun k => k * d + r)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ S.card := Finset.card_le_card hsub
      omega
  have hupper : S.card ≤ N / d + 1 := by
    have hsub : S.image (fun a => a / d) ⊆ Finset.range (N / d + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.2)
    have hinj : Set.InjOn (fun a => a / d) (S : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ hq
      dsimp only at hq
      simp only [Finset.mem_coe, S, Finset.mem_filter] at ha₁ ha₂
      have h1 := Nat.div_add_mod a₁ d
      have h2 := Nat.div_add_mod a₂ d
      rw [← h1, ← h2, hq, ha₁.2, ha₂.2]
    calc S.card = (S.image (fun a => a / d)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N / d + 1)).card := Finset.card_le_card hsub
      _ = N / d + 1 := by simp
  have hlow_exact : N / d ≤ S.card := by
    by_cases hr0 : r = 0
    · have hsub : (Finset.range (N / d)).image (fun k => (k + 1) * d) ⊆ S := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith, le_trans (Nat.mul_le_mul_right d hk) (Nat.div_mul_le_self N d)⟩, ?_⟩
        simp [hr0]
      have hinj : Function.Injective (fun k : ℕ => (k + 1) * d) := by
        intro k₁ k₂ h; dsimp only at h; have := Nat.eq_of_mul_eq_mul_right hd h; omega
      calc N / d = (Finset.range (N / d)).card := by simp
        _ = ((Finset.range (N / d)).image (fun k => (k + 1) * d)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ S.card := Finset.card_le_card hsub
    · have hsub : (Finset.range (N / d)).image (fun k => k * d + r) ⊆ S := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have h1 := Nat.mul_le_mul_right d hk
          have h2 := Nat.div_mul_le_self N d
          nlinarith
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      have hinj : Function.Injective (fun k : ℕ => k * d + r) := by
        intro k₁ k₂ h; dsimp only at h; exact Nat.eq_of_mul_eq_mul_right hd (by omega)
      calc N / d = (Finset.range (N / d)).card := by simp
        _ = ((Finset.range (N / d)).image (fun k => k * d + r)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ S.card := Finset.card_le_card hsub
  have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
    exact_mod_cast Nat.div_mul_le_self N d
  have hdiv_ge : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
    have hlt : N < (N / d + 1) * d := by
      have := Nat.div_add_mod N d
      have := Nat.mod_lt N hd
      nlinarith
    have hltR : (N : ℝ) < ((N / d : ℕ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [sub_le_iff_le_add]
    exact (div_le_iff₀ hdR).mpr hltR.le
  have hS_ge : ((N / d : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlow_exact
  have hS_le : (S.card : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by exact_mod_cast hupper
  rw [abs_le]
  constructor <;> linarith

/-- The set of box pairs (a, b) in [1, N]^2 lying in the lattice L(d, r). -/
def latticeBoxSet (N d : ℕ) (r : ℤ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => (d : ℤ) ∣ (p.1 : ℤ) - r * (p.2 : ℤ))

/-- Type I box-count asymptotic for a single congruence lattice L(d, r):
    |#(L(d, r) cap [1, N]^2) - N^2 / d| <= N. -/
theorem abs_latticeBoxSet_card_sub_le (N d : ℕ) (hd : 0 < d) (r : ℤ) :
    |((latticeBoxSet N d r).card : ℝ) - (N : ℝ) ^ 2 / (d : ℝ)| ≤ (N : ℝ) := by
  have hcard_eq : (latticeBoxSet N d r).card =
      ∑ b ∈ Finset.Icc 1 N,
        ((Finset.Icc 1 N).filter (fun a : ℕ => (d : ℤ) ∣ (a : ℤ) - r * (b : ℤ))).card := by
    unfold latticeBoxSet
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hcast : ((latticeBoxSet N d r).card : ℝ) =
      ∑ b ∈ Finset.Icc 1 N,
        (((Finset.Icc 1 N).filter (fun a : ℕ => (d : ℤ) ∣ (a : ℤ) - r * (b : ℤ))).card : ℝ) := by
    rw [hcard_eq]; push_cast; rfl
  have hmain : (N : ℝ) ^ 2 / (d : ℝ) = ∑ _b ∈ Finset.Icc 1 N, (N : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  rw [hcast, hmain, ← Finset.sum_sub_distrib]
  calc |∑ b ∈ Finset.Icc 1 N,
          ((((Finset.Icc 1 N).filter (fun a : ℕ => (d : ℤ) ∣ (a : ℤ) - r * (b : ℤ))).card : ℝ) -
            (N : ℝ) / (d : ℝ))|
      ≤ ∑ b ∈ Finset.Icc 1 N,
          |(((Finset.Icc 1 N).filter (fun a : ℕ => (d : ℤ) ∣ (a : ℤ) - r * (b : ℤ))).card : ℝ) -
            (N : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ Finset.Icc 1 N, (1 : ℝ) :=
        Finset.sum_le_sum (fun b _ => abs_card_Icc_cong_sub_le N d hd (r * (b : ℤ)))
    _ = (N : ℝ) := by simp

/-! ## Section 4: 2D Minkowski Shortest Vector and Large-d Lattice Point Bound -/

/-- Minkowski's first theorem in 2D via Pigeonhole: every lattice L(d, r) contains a nonzero
    vector (u, v) with |u| <= sqrt(d) and |v| <= sqrt(d). -/
lemma exists_minkowski_vector (d : ℕ) (hd : 0 < d) (r : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ (d : ℤ) ∣ (u - r * v) ∧
      |u| ≤ (Nat.sqrt d : ℤ) ∧ |v| ≤ (Nat.sqrt d : ℤ) := by
  let s : ℕ := Nat.sqrt d
  let B : Finset (ℕ × ℕ) := Finset.range (s + 1) ×ˢ Finset.range (s + 1)
  have hBcard : d < B.card := by
    simp only [B, Finset.card_product, Finset.card_range]
    have := Nat.lt_succ_sqrt d
    nlinarith
  have : NeZero d := ⟨hd.ne'⟩
  let f : ℕ × ℕ → ZMod d := fun p => ((p.1 : ℤ) - r * (p.2 : ℤ) : ℤ)
  have hcard_lt : (Finset.univ : Finset (ZMod d)).card < B.card := by
    simpa [ZMod.card] using hBcard
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun _ _ => Finset.mem_univ _)
  refine ⟨(p₁.1 : ℤ) - (p₂.1 : ℤ), (p₁.2 : ℤ) - (p₂.2 : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hne
    exact Prod.ext (by omega) (by omega)
  · have hzero : (((p₁.1 : ℤ) - (p₂.1 : ℤ) - r * ((p₁.2 : ℤ) - (p₂.2 : ℤ)) : ℤ) : ZMod d) = 0 := by
      have h1 : (((p₁.1 : ℤ) - r * (p₁.2 : ℤ) : ℤ) : ZMod d) -
          (((p₂.1 : ℤ) - r * (p₂.2 : ℤ) : ℤ) : ZMod d) = 0 := sub_eq_zero.mpr hfeq
      push_cast at h1 ⊢
      linear_combination h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hzero
  · simp only [B, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    rw [abs_le]; constructor <;> omega
  · simp only [B, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    rw [abs_le]; constructor <;> omega

lemma exists_lattice_vec_of_pos (d : ℕ) (hd : 0 < d) (r : ℤ) :
    ∃ L : ℕ, 0 < L ∧ ∃ u v : ℤ, max u.natAbs v.natAbs = L ∧ (d : ℤ) ∣ (u - r * v) := by
  obtain ⟨u, v, hne, hdvd, _, _⟩ := exists_minkowski_vector d hd r
  refine ⟨max u.natAbs v.natAbs, ?_, u, v, rfl, hdvd⟩
  rcases hne with hu | hv
  · exact lt_of_lt_of_le (Int.natAbs_pos.mpr hu) (le_max_left _ _)
  · exact lt_of_lt_of_le (Int.natAbs_pos.mpr hv) (le_max_right _ _)

/-- The first successive minimum lambda_1(d, r) of L(d, r) in the l_infinity norm. -/
noncomputable def shortestVecNorm (d : ℕ) (r : ℤ) : ℕ :=
  open Classical in
  if hd : 0 < d then
    Nat.find (exists_lattice_vec_of_pos d hd r)
  else
    1

lemma shortestVecNorm_pos (d : ℕ) (r : ℤ) : 0 < shortestVecNorm d r := by
  classical
  unfold shortestVecNorm
  split_ifs with hd
  · exact (Nat.find_spec (exists_lattice_vec_of_pos d hd r)).1
  · omega

lemma exists_shortestVec {d : ℕ} (hd : 0 < d) (r : ℤ) :
    ∃ u v : ℤ, max u.natAbs v.natAbs = shortestVecNorm d r ∧ (d : ℤ) ∣ (u - r * v) := by
  classical
  unfold shortestVecNorm
  simp only [hd, ↓reduceDIte]
  exact (Nat.find_spec (exists_lattice_vec_of_pos d hd r)).2

lemma shortestVecNorm_le_of_vec {d : ℕ} (hd : 0 < d) {r u v : ℤ}
    (hne : u ≠ 0 ∨ v ≠ 0) (hdvd : (d : ℤ) ∣ (u - r * v)) :
    shortestVecNorm d r ≤ max u.natAbs v.natAbs := by
  classical
  unfold shortestVecNorm
  simp only [hd, ↓reduceDIte]
  apply Nat.find_min'
  refine ⟨?_, u, v, rfl, hdvd⟩
  rcases hne with hu | hv
  · exact lt_of_lt_of_le (Int.natAbs_pos.mpr hu) (le_max_left _ _)
  · exact lt_of_lt_of_le (Int.natAbs_pos.mpr hv) (le_max_right _ _)

lemma shortestVecNorm_le_sqrt {d : ℕ} (hd : 0 < d) (r : ℤ) :
    shortestVecNorm d r ≤ Nat.sqrt d := by
  obtain ⟨u, v, hne, hdvd, hu, hv⟩ := exists_minkowski_vector d hd r
  have hle := shortestVecNorm_le_of_vec hd hne hdvd
  have hu' : u.natAbs ≤ Nat.sqrt d := by
    have : (u.natAbs : ℤ) ≤ (Nat.sqrt d : ℤ) := by simpa [Int.natCast_natAbs] using hu
    exact_mod_cast this
  have hv' : v.natAbs ≤ Nat.sqrt d := by
    have : (v.natAbs : ℤ) ≤ (Nat.sqrt d : ℤ) := by simpa [Int.natCast_natAbs] using hv
    exact_mod_cast this
  exact le_trans hle (max_le hu' hv')

/-- Any L-separated subset of [1, N] has cardinality at most N / L + 1. -/
lemma card_separated_Icc_le {S : Finset ℕ} {N L : ℕ} (hL : 0 < L)
    (hsub : S ⊆ Finset.Icc 1 N)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → L ≤ Int.natAbs ((x : ℤ) - (y : ℤ))) :
    (S.card : ℝ) ≤ (N : ℝ) / (L : ℝ) + 1 := by
  -- Map x in S to x / L in Finset.range (N / L + 1); this map is injective!
  have hinj : Set.InjOn (fun x => x / L) (S : Set ℕ) := by
    intro x hx y hy hq
    dsimp only at hq
    by_contra hne
    have hge := hsep x hx y hy hne
    have h1 := Nat.div_add_mod x L
    have h2 := Nat.div_add_mod y L
    have hm1 := Nat.mod_lt x hL
    have hm2 := Nat.mod_lt y hL
    have hdiff : (x : ℤ) - (y : ℤ) = ((x % L : ℕ) : ℤ) - ((y % L : ℕ) : ℤ) := by
      have hx1 : (x : ℤ) = (L : ℤ) * ((x / L : ℕ) : ℤ) + ((x % L : ℕ) : ℤ) := by
        exact_mod_cast h1.symm
      have hy1 : (y : ℤ) = (L : ℤ) * ((y / L : ℕ) : ℤ) + ((y % L : ℕ) : ℤ) := by
        exact_mod_cast h2.symm
      rw [hx1, hy1, hq]
      ring
    rw [hdiff] at hge
    omega
  have himg_sub : S.image (fun x => x / L) ⊆ Finset.range (N / L + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    have hxN := (Finset.mem_Icc.mp (hsub hx)).2
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hxN)
  have hcard : S.card ≤ N / L + 1 := by
    calc S.card = (S.image (fun x => x / L)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N / L + 1)).card := Finset.card_le_card himg_sub
      _ = N / L + 1 := by simp
  have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hL : (0 : ℝ) < L)]
    exact_mod_cast Nat.div_mul_le_self N L
  have hcardR : (S.card : ℝ) ≤ ((N / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- Large-d lattice-point upper bound in terms of the shortest vector norm lambda_1(d, r):
    #(L(d, r) cap [1, N]^2) <= 4*N^2 / d + 5*N / lambda_1(d, r) + 1. -/
theorem latticeBoxSet_card_le_minkowski (N d : ℕ) (hd : 0 < d) (r : ℤ) :
    ((latticeBoxSet N d r).card : ℝ) ≤
      4 * (N : ℝ) ^ 2 / (d : ℝ) + 5 * (N : ℝ) / (shortestVecNorm d r : ℝ) + 1 := by
  let L : ℕ := shortestVecNorm d r
  have hL_pos : 0 < L := shortestVecNorm_pos d r
  obtain ⟨u, v, huv_norm, huv_dvd⟩ := exists_shortestVec hd r
  change max u.natAbs v.natAbs = L at huv_norm
  have hL_le_sqrt : L ≤ Nat.sqrt d := shortestVecNorm_le_sqrt hd r
  have hu_le : |u| ≤ (L : ℤ) := by
    have : u.natAbs ≤ L := huv_norm ▸ le_max_left _ _
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  have hv_le : |v| ≤ (L : ℤ) := by
    have : v.natAbs ≤ L := huv_norm ▸ le_max_right _ _
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  -- Every (a, b) in latticeBoxSet satisfies d | (a * v - b * u).
  have hdet_dvd : ∀ p ∈ latticeBoxSet N d r,
      (d : ℤ) ∣ ((p.1 : ℤ) * v - (p.2 : ℤ) * u) := by
    intro p hp
    simp only [latticeBoxSet, Finset.mem_filter] at hp
    have hident : (p.1 : ℤ) * v - (p.2 : ℤ) * u =
        ((p.1 : ℤ) - r * (p.2 : ℤ)) * v - (p.2 : ℤ) * (u - r * v) := by ring
    rw [hident]
    exact dvd_sub (dvd_mul_of_dvd_left hp.2 v) (dvd_mul_of_dvd_right huv_dvd _)
  -- Define k(p) = (p.1 * v - p.2 * u) / d; bound |k(p)| <= (2 * N * L) / d.
  let K : ℕ := (2 * N * L) / d
  let kMap : ℕ × ℕ → ℤ := fun p => ((p.1 : ℤ) * v - (p.2 : ℤ) * u) / (d : ℤ)
  have hk_bound : ∀ p ∈ latticeBoxSet N d r, kMap p ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    intro p hp
    have hbox : p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N := by
      simp only [latticeBoxSet, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1
    have hp1 : (p.1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hbox.1).2
    have hp2 : (p.2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hbox.2).2
    have habs : |(p.1 : ℤ) * v - (p.2 : ℤ) * u| ≤ 2 * (N : ℤ) * (L : ℤ) := by
      have h1 : |(p.1 : ℤ) * v| ≤ (N : ℤ) * (L : ℤ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul hp1 hv_le (abs_nonneg _) (by positivity)
      have h2 : |(p.2 : ℤ) * u| ≤ (N : ℤ) * (L : ℤ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul hp2 hu_le (abs_nonneg _) (by positivity)
      have h3 := abs_sub ((p.1 : ℤ) * v) ((p.2 : ℤ) * u)
      linarith
    obtain ⟨m, hm⟩ := hdet_dvd p hp
    have hkm : kMap p = m := by
      dsimp [kMap]
      rw [hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
    rw [hkm, Finset.mem_Icc]
    have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
    have hdm : |m| * (d : ℤ) ≤ 2 * (N : ℤ) * (L : ℤ) := by
      rw [hm, abs_mul, abs_of_pos hdZ] at habs
      linarith
    have hm_le : m.natAbs ≤ K := by
      dsimp [K]
      rw [Nat.le_div_iff_mul_le hd]
      have : (m.natAbs : ℤ) * (d : ℤ) ≤ (2 * N * L : ℕ) := by
        simpa [Int.natCast_natAbs] using hdm
      exact_mod_cast this
    constructor <;> omega
  -- Bound each fiber {p in latticeBoxSet : kMap p = k} by N / L + 1.
  have hfiber : ∀ k : ℤ,
      (((latticeBoxSet N d r).filter (fun p => kMap p = k)).card : ℝ) ≤
        (N : ℝ) / (L : ℝ) + 1 := by
    intro k
    let F := (latticeBoxSet N d r).filter (fun p => kMap p = k)
    have hcollin : ∀ p ∈ F, ∀ q ∈ F,
        ((p.1 : ℤ) - (q.1 : ℤ)) * v = ((p.2 : ℤ) - (q.2 : ℤ)) * u := by
      intro p hp q hq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      obtain ⟨mp, hmp⟩ := hdet_dvd p hp'.1
      obtain ⟨mq, hmq⟩ := hdet_dvd q hq'.1
      have hkp : kMap p = mp := by
        dsimp [kMap]; rw [hmp, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
      have hkq : kMap q = mq := by
        dsimp [kMap]; rw [hmq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
      have hmeq : mp = mq := by rw [← hkp, ← hkq, hp'.2, hq'.2]
      have hdiff : (p.1 : ℤ) * v - (p.2 : ℤ) * u = (q.1 : ℤ) * v - (q.2 : ℤ) * u := by
        rw [hmp, hmq, hmeq]
      linarith
    have hdiff_lat : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
        L ≤ max ((p.1 : ℤ) - (q.1 : ℤ)).natAbs ((p.2 : ℤ) - (q.2 : ℤ)).natAbs := by
      intro p hp q hq hne
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hdvd_diff : (d : ℤ) ∣ (((p.1 : ℤ) - (q.1 : ℤ)) - r * ((p.2 : ℤ) - (q.2 : ℤ))) := by
        have hident : ((p.1 : ℤ) - (q.1 : ℤ)) - r * ((p.2 : ℤ) - (q.2 : ℤ)) =
            ((p.1 : ℤ) - r * (p.2 : ℤ)) - ((q.1 : ℤ) - r * (q.2 : ℤ)) := by ring
        rw [hident]
        exact dvd_sub hp' hq'
      have hneZ : (p.1 : ℤ) - (q.1 : ℤ) ≠ 0 ∨ (p.2 : ℤ) - (q.2 : ℤ) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (Prod.ext (by omega) (by omega))
      exact shortestVecNorm_le_of_vec hd hneZ hdvd_diff
    -- Split on which coordinate of (u, v) achieves max u.natAbs v.natAbs = L.
    rcases le_total v.natAbs u.natAbs with hvu | huv
    · -- u.natAbs = L >= v.natAbs: project F to first coordinate p.1!
      have huL : u.natAbs = L := by rw [← huv_norm, max_eq_left hvu]
      have hproj_inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
        intro p hp q hq hf
        have hcol := hcollin p hp q hq
        have h0 : ((p.2 : ℤ) - (q.2 : ℤ)) * u = 0 := by
          rw [← hcol, hf, sub_self, zero_mul]
        have hu0 : u ≠ 0 := by omega
        have hs : (p.2 : ℤ) - (q.2 : ℤ) = 0 := (mul_eq_zero.mp h0).resolve_right hu0
        exact Prod.ext hf (by omega)
      have hS_sub : F.image Prod.fst ⊆ Finset.Icc 1 N := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        exact (Finset.mem_product.mp h1).1
      have hS_sep : ∀ x ∈ F.image Prod.fst, ∀ y ∈ F.image Prod.fst, x ≠ y →
          L ≤ Int.natAbs ((x : ℤ) - (y : ℤ)) := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
        have hpq : p ≠ q := fun h => hxy (congrArg Prod.fst h)
        have hmax := hdiff_lat p hp q hq hpq
        have hcol := hcollin p hp q hq
        have habs_eq : ((p.1 : ℤ) - (q.1 : ℤ)).natAbs * v.natAbs =
            ((p.2 : ℤ) - (q.2 : ℤ)).natAbs * u.natAbs := by
          have := congrArg Int.natAbs hcol
          simpa [Int.natAbs_mul] using this
        have hle_dom : ((p.2 : ℤ) - (q.2 : ℤ)).natAbs ≤ ((p.1 : ℤ) - (q.1 : ℤ)).natAbs := by
          by_contra hlt; push Not at hlt
          have h1 : ((p.1 : ℤ) - (q.1 : ℤ)).natAbs * u.natAbs <
              ((p.2 : ℤ) - (q.2 : ℤ)).natAbs * u.natAbs :=
            Nat.mul_lt_mul_of_pos_right hlt (by omega)
          have h2 : ((p.1 : ℤ) - (q.1 : ℤ)).natAbs * v.natAbs ≤
              ((p.1 : ℤ) - (q.1 : ℤ)).natAbs * u.natAbs :=
            Nat.mul_le_mul_left _ hvu
          omega
        rw [max_eq_left hle_dom] at hmax
        exact hmax
      rw [← Finset.card_image_of_injOn hproj_inj]
      exact card_separated_Icc_le hL_pos hS_sub hS_sep
    · -- v.natAbs = L >= u.natAbs: project F to second coordinate p.2!
      have hvL : v.natAbs = L := by rw [← huv_norm, max_eq_right huv]
      have hproj_inj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
        intro p hp q hq hs
        have hcol := hcollin p hp q hq
        have h0 : ((p.1 : ℤ) - (q.1 : ℤ)) * v = 0 := by
          rw [hcol, hs, sub_self, zero_mul]
        have hv0 : v ≠ 0 := by omega
        have hf : (p.1 : ℤ) - (q.1 : ℤ) = 0 := (mul_eq_zero.mp h0).resolve_right hv0
        exact Prod.ext (by omega) hs
      have hS_sub : F.image Prod.snd ⊆ Finset.Icc 1 N := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        exact (Finset.mem_product.mp h1).2
      have hS_sep : ∀ x ∈ F.image Prod.snd, ∀ y ∈ F.image Prod.snd, x ≠ y →
          L ≤ Int.natAbs ((x : ℤ) - (y : ℤ)) := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
        have hpq : p ≠ q := fun h => hxy (congrArg Prod.snd h)
        have hmax := hdiff_lat p hp q hq hpq
        have hcol := hcollin p hp q hq
        have habs_eq : ((p.1 : ℤ) - (q.1 : ℤ)).natAbs * v.natAbs =
            ((p.2 : ℤ) - (q.2 : ℤ)).natAbs * u.natAbs := by
          have := congrArg Int.natAbs hcol
          simpa [Int.natAbs_mul] using this
        have hle_dom : ((p.1 : ℤ) - (q.1 : ℤ)).natAbs ≤ ((p.2 : ℤ) - (q.2 : ℤ)).natAbs := by
          by_contra hlt; push Not at hlt
          have h1 : ((p.2 : ℤ) - (q.2 : ℤ)).natAbs * v.natAbs <
              ((p.1 : ℤ) - (q.1 : ℤ)).natAbs * v.natAbs :=
            Nat.mul_lt_mul_of_pos_right hlt (by omega)
          have h2 : ((p.2 : ℤ) - (q.2 : ℤ)).natAbs * u.natAbs ≤
              ((p.2 : ℤ) - (q.2 : ℤ)).natAbs * v.natAbs :=
            Nat.mul_le_mul_left _ huv
          omega
        rw [max_eq_right hle_dom] at hmax
        exact hmax
      rw [← Finset.card_image_of_injOn hproj_inj]
      exact card_separated_Icc_le hL_pos hS_sub hS_sep
  -- Sum fiber bounds over k in [-K, K].
  have hpart : (latticeBoxSet N d r).card =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ((latticeBoxSet N d r).filter (fun p => kMap p = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hp; exact ⟨kMap p, hk_bound p hp, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  have hcard_le : ((latticeBoxSet N d r).card : ℝ) ≤
      ((2 * K + 1 : ℕ) : ℝ) * ((N : ℝ) / (L : ℝ) + 1) := by
    rw [hpart, Nat.cast_sum]
    calc ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            (((latticeBoxSet N d r).filter (fun p => kMap p = k)).card : ℝ)
        ≤ ∑ _k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((N : ℝ) / (L : ℝ) + 1) :=
          Finset.sum_le_sum (fun k _ => hfiber k)
      _ = ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) * ((N : ℝ) / (L : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 * K + 1 : ℕ) : ℝ) * ((N : ℝ) / (L : ℝ) + 1) := by
          congr 1
          have hIcc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
            rw [Int.card_Icc]; omega
          exact_mod_cast hIcc
  have hK_le : (K : ℝ) ≤ 2 * (N : ℝ) * (L : ℝ) / (d : ℝ) := by
    dsimp [K]
    rw [le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
    have := Nat.div_mul_le_self (2 * N * L) d
    exact_mod_cast this
  have hLsq_le : (L : ℝ) ^ 2 ≤ (d : ℝ) := by
    have h1 : L * L ≤ Nat.sqrt d * Nat.sqrt d := Nat.mul_le_mul hL_le_sqrt hL_le_sqrt
    have h2 : Nat.sqrt d * Nat.sqrt d ≤ d := Nat.sqrt_le d
    have h3 : L * L ≤ d := le_trans h1 h2
    have h3R : (L : ℝ) * (L : ℝ) ≤ (d : ℝ) := by exact_mod_cast h3
    linarith [sq (L : ℝ)]
  have hL_div_d : (L : ℝ) / (d : ℝ) ≤ 1 / (L : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    rw [div_le_div_iff₀ hdR hLR]
    linarith [sq (L : ℝ)]
  have h1 : ((2 * K + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) * (L : ℝ) / (d : ℝ) + 1 := by
    push_cast
    linarith [show 2 * (2 * (N : ℝ) * (L : ℝ) / (d : ℝ)) = 4 * (N : ℝ) * (L : ℝ) / (d : ℝ) by ring]
  have hfac_nn : 0 ≤ (N : ℝ) / (L : ℝ) + 1 := by positivity
  have hprod : ((2 * K + 1 : ℕ) : ℝ) * ((N : ℝ) / (L : ℝ) + 1) ≤
      (4 * (N : ℝ) * (L : ℝ) / (d : ℝ) + 1) * ((N : ℝ) / (L : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right h1 hfac_nn
  have hLR_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
  have hdR_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hexpand : (4 * (N : ℝ) * (L : ℝ) / (d : ℝ) + 1) * ((N : ℝ) / (L : ℝ) + 1) =
      4 * (N : ℝ) ^ 2 / (d : ℝ) + 4 * (N : ℝ) * ((L : ℝ) / (d : ℝ)) + (N : ℝ) / (L : ℝ) + 1 := by
    field_simp [hLR_ne, hdR_ne]
    ring
  have hmid : 4 * (N : ℝ) * ((L : ℝ) / (d : ℝ)) ≤ 4 * (N : ℝ) / (L : ℝ) := by
    have := mul_le_mul_of_nonneg_left hL_div_d (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ))
    linarith [show 4 * (N : ℝ) * (1 / (L : ℝ)) = 4 * (N : ℝ) / (L : ℝ) by ring]
  change ((latticeBoxSet N d r).card : ℝ) ≤
      4 * (N : ℝ) ^ 2 / (d : ℝ) + 5 * (N : ℝ) / (L : ℝ) + 1
  linarith [show 4 * (N : ℝ) / (L : ℝ) + (N : ℝ) / (L : ℝ) = 5 * (N : ℝ) / (L : ℝ) by ring]

/-! ## Section 5: Cubic Norm Lower Bound on lambda_1(d, r) -/

/-- For any nonzero integer pair (u, v), u^3 + 2*v^3 != 0 (since cbrt(2) is irrational). -/
lemma cubic_form_ne_zero {u v : ℤ} (hne : u ≠ 0 ∨ v ≠ 0) : u ^ 3 + 2 * v ^ 3 ≠ 0 := by
  intro hzero
  have hnorm : CubicInt.norm ⟨u, v, 0⟩ = 0 := by
    rw [CubicInt.norm_binary]; exact hzero
  have hz : (⟨u, v, 0⟩ : CubicInt) = 0 := (CubicInt.norm_eq_zero_iff _).mp hnorm
  have hu : u = 0 := congrArg CubicInt.a hz
  have hv : v = 0 := congrArg CubicInt.b hz
  rcases hne with h | h <;> contradiction

/-- If d | r^3 + 2, then every nonzero lattice vector (u, v) in L(d, r) has d | u^3 + 2*v^3,
    hence d <= 3 * lambda_1(d, r)^3. -/
theorem dvd_le_three_mul_shortestVecNorm_cube {d : ℕ} (hd : 0 < d) {r : ℤ}
    (hr : (d : ℤ) ∣ r ^ 3 + 2) :
    d ≤ 3 * (shortestVecNorm d r) ^ 3 := by
  let L := shortestVecNorm d r
  have hL_pos : 0 < L := shortestVecNorm_pos d r
  obtain ⟨u, v, huv_norm, huv_dvd⟩ := exists_shortestVec hd r
  change max u.natAbs v.natAbs = L at huv_norm
  have hne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hall; push Not at hall
    have : L = 0 := by rw [← huv_norm, hall.1, hall.2]; simp
    omega
  have hc_ne : u ^ 3 + 2 * v ^ 3 ≠ 0 := cubic_form_ne_zero hne
  have hc_dvd : (d : ℤ) ∣ u ^ 3 + 2 * v ^ 3 := dvd_cubic_of_cong hr huv_dvd
  have hc_abs_dvd : (d : ℤ) ∣ |u ^ 3 + 2 * v ^ 3| := by
    rcases abs_cases (u ^ 3 + 2 * v ^ 3) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact hc_dvd
    · rw [h1]; exact dvd_neg.mpr hc_dvd
  have hd_le_abs : (d : ℤ) ≤ |u ^ 3 + 2 * v ^ 3| :=
    Int.le_of_dvd (abs_pos.mpr hc_ne) hc_abs_dvd
  have hu_le : |u| ≤ (L : ℤ) := by
    have : u.natAbs ≤ L := huv_norm ▸ le_max_left _ _
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  have hv_le : |v| ≤ (L : ℤ) := by
    have : v.natAbs ≤ L := huv_norm ▸ le_max_right _ _
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  have hc_bound : |u ^ 3 + 2 * v ^ 3| ≤ 3 * (L : ℤ) ^ 3 := by
    have hu3 : |u| ^ 3 ≤ (L : ℤ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu_le 3
    have hv3 : |v| ^ 3 ≤ (L : ℤ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hv_le 3
    have htri : |u ^ 3 + 2 * v ^ 3| ≤ |u ^ 3| + |2 * v ^ 3| := abs_add_le _ _
    rw [abs_pow, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
    linarith
  have hZ : (d : ℤ) ≤ 3 * (L : ℤ) ^ 3 := le_trans hd_le_abs hc_bound
  exact_mod_cast hZ

/-- Pointwise large-d lattice bound for roots of r^3 + 2 = 0 (mod d):
    #(L(d, r) cap [1, N]^2) <= 4*N^2 / d + 8*N / d^(1/3) + 1. -/
theorem latticeBoxSet_card_le_rpow {N d : ℕ} (hd : 0 < d) {r : ℤ}
    (hr : (d : ℤ) ∣ r ^ 3 + 2) :
    ((latticeBoxSet N d r).card : ℝ) ≤
      4 * (N : ℝ) ^ 2 / (d : ℝ) + 8 * (N : ℝ) / ((d : ℝ) ^ ((1 : ℝ) / 3)) + 1 := by
  have hmink := latticeBoxSet_card_le_minkowski N d hd r
  let L := shortestVecNorm d r
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast shortestVecNorm_pos d r
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcube : (d : ℝ) ≤ 3 * (L : ℝ) ^ 3 := by
    exact_mod_cast dvd_le_three_mul_shortestVecNorm_cube hd hr
  -- Show 5 / L <= 8 / d^(1/3), i.e., 5 * d^(1/3) <= 8 * L, via cubing: 125 * d <= 512 * L^3.
  have h5_le_8 : 5 * ((d : ℝ) ^ ((1 : ℝ) / 3)) ≤ 8 * (L : ℝ) := by
    have hpow3 : (5 * (d : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (8 * (L : ℝ)) ^ 3 := by
      have hd13 : ((d : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (d : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
        norm_num
      calc (5 * (d : ℝ) ^ ((1 : ℝ) / 3)) ^ 3
          = 125 * ((d : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by ring
        _ = 125 * (d : ℝ) := by rw [hd13]
        _ ≤ 125 * (3 * (L : ℝ) ^ 3) := by linarith
        _ ≤ 512 * (L : ℝ) ^ 3 := by nlinarith [pow_nonneg hL_pos.le 3]
        _ = (8 * (L : ℝ)) ^ 3 := by ring
    by_contra hlt
    push Not at hlt
    have hstrict : (8 * (L : ℝ)) ^ 3 < (5 * (d : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  have hfrac : 5 / (L : ℝ) ≤ 8 / ((d : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [div_le_div_iff₀ hL_pos (Real.rpow_pos_of_pos hd_pos _)]
    linarith
  have hNfrac : 5 * (N : ℝ) / (L : ℝ) ≤ 8 * (N : ℝ) / ((d : ℝ) ^ ((1 : ℝ) / 3)) := by
    have := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg N)
    linarith [show (N : ℝ) * (5 / (L : ℝ)) = 5 * (N : ℝ) / (L : ℝ) by ring,
              show (N : ℝ) * (8 / (d : ℝ) ^ ((1 : ℝ) / 3)) =
                8 * (N : ℝ) / (d : ℝ) ^ ((1 : ℝ) / 3) by ring]
  linarith

end HeathBrown2001
