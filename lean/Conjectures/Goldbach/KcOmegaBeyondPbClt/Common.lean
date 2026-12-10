import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Euler
import Conjectures.Goldbach.KcOmegaBeyondPbClt.PoissonClt

/-!
# Shared definitions, Euler identities, and interface contracts for `KcOmegaBeyondPbClt`

All definitions align verbatim with the frozen statement of `L-goldbach-kc-omega-beyond-pb-clt`.
The lifted shift `b' = b * P_b` raises the convergence radius strictly past `P_b + 1`,
allowing direct reuse of `KcOmegaSatheShift.Euler`, `KcOmegaSatheShift.Prop118`,
and `KcOmegaSelbergDelangeCoeff`.
-/

namespace KcBeyondPbClt

open Real Filter Finset Topology
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Core objects aligned with the frozen statement -/

/-- Odd-prime factor `g_P = (P_b - 1) / (P_b - 2)`. -/
def gP (b : ℤ) : ℝ :=
  ((KcSatheShift.Pb b : ℝ) - 1) / ((KcSatheShift.Pb b : ℝ) - 2)

/-- Lifted shift `b' = b * P_b` whose least non-dividing prime strictly exceeds `P_b + 1`. -/
def bShift (b : ℤ) : ℤ :=
  b * (KcSatheShift.Pb b : ℤ)

/-- Frozen local Euler factor `Phi b ξ p`. -/
def PhiFrozen (b : ℤ) (ξ : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b)
  then 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ))
  else 1

/-- Frozen finite Euler product omitting `p = P_b`. -/
def GpartFrozen (b : ℤ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ KcSatheShift.Pb b),
    Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (p : ℝ))) *
      PhiFrozen b (KcSatheShift.Pb b : ℝ) p

/-- Limit `G` of the frozen Euler product `GpartFrozen b y`, expressed via `bShift b`. -/
def Gfrozen (b : ℤ) : ℝ :=
  KcSatheShift.Glim false (bShift b) (KcSatheShift.Pb b : ℝ) /
    Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ)))

/-- Slice weight `w b h = 1` for `h = 0` and `gP b` for `h ≥ 1`. -/
def wSlice (b : ℤ) (h : ℕ) : ℝ :=
  if h = 0 then 1 else gP b

/-- Exact slice count `N_{h, i}(x; b)`: primes `p ≤ x` with `v_{P_b}(|p - b|) = h`
and `Ω(|p - b|) = h + i + 1` (so `Ω(|p - b| / P_b^h) = i + 1`). -/
def sliceCount (b : ℤ) (h i x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧
      (KcSatheShift.shiftNat b p).factorization (KcSatheShift.Pb b) = h ∧
      ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = h + i + 1)).card

/-- Leading constant in the frozen asymptotic `main`. -/
def mainCoeff (b : ℤ) : ℝ :=
  gP b * (KcSatheShift.Sb b / Real.Gamma (1 + (KcSatheShift.Pb b : ℝ)) *
    Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) *
    Gfrozen b)

/-- Slice main term for `1 ≤ h ≤ r`, `i = r - h`. -/
def sliceMain (b : ℤ) (h i x : ℕ) : ℝ :=
  mainCoeff b * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ i /
    ((KcSatheShift.Pb b : ℝ) ^ h * (Nat.factorial i : ℝ) * (Real.log (x : ℝ)) ^ 2)

/-- Frozen main term `main` of `L-goldbach-kc-omega-beyond-pb-clt`. -/
def mainTerm (b : ℤ) (x r : ℕ) : ℝ :=
  mainCoeff b * (x : ℝ) * (Real.log (x : ℝ)) ^ (KcSatheShift.Pb b - 2) /
    ((KcSatheShift.Pb b : ℝ) ^ r) *
    PoissonClt.normalCdf (((r : ℝ) - (KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) /
      Real.sqrt ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))))

/-! ### 2. Basic arithmetic properties of `P_b` and `b' = b * P_b` -/

lemma Pb_mem {b : ℤ} (hb : b ≠ 0) :
    Nat.Prime (KcSatheShift.Pb b) ∧ ¬ ((KcSatheShift.Pb b : ℤ) ∣ b) := by
  have hne : {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}.Nonempty := by
    obtain ⟨p, hp_ge, hp_pr⟩ := Nat.exists_infinite_primes (Int.natAbs b + 1)
    refine ⟨p, hp_pr, fun hdvd => ?_⟩
    have hnat : p ∣ Int.natAbs b := Int.ofNat_dvd_left.mp hdvd
    have hle : p ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hnat
    omega
  exact Nat.sInf_mem hne

lemma Pb_prime {b : ℤ} (hb : b ≠ 0) : Nat.Prime (KcSatheShift.Pb b) :=
  (Pb_mem hb).1

lemma Pb_not_dvd {b : ℤ} (hb : b ≠ 0) : ¬ ((KcSatheShift.Pb b : ℤ) ∣ b) :=
  (Pb_mem hb).2

lemma dvd_of_lt_Pb {b : ℤ} {p : ℕ} (hp : Nat.Prime p) (hlt : p < KcSatheShift.Pb b) :
    (p : ℤ) ∣ b := by
  by_contra hndvd
  have hle : KcSatheShift.Pb b ≤ p := Nat.sInf_le ⟨hp, hndvd⟩
  omega

lemma Pb_gt_two {b : ℤ} (hb : b ≠ 0) (heven : Even b) : 2 < KcSatheShift.Pb b := by
  have hpr := Pb_prime hb
  have h2dvd : (2 : ℤ) ∣ b := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have hne2 : KcSatheShift.Pb b ≠ 2 := fun h => Pb_not_dvd hb (h ▸ h2dvd)
  have hge2 := hpr.two_le
  omega

lemma Pb_odd {b : ℤ} (hb : b ≠ 0) (heven : Even b) : Odd (KcSatheShift.Pb b) := by
  have hpr := Pb_prime hb
  have hgt := Pb_gt_two hb heven
  exact hpr.odd_of_ne_two (by omega)

lemma gP_pos {b : ℤ} (hb : b ≠ 0) (heven : Even b) : 0 < gP b := by
  unfold gP
  have hgt : (2 : ℝ) < (KcSatheShift.Pb b : ℝ) := by exact_mod_cast Pb_gt_two hb heven
  exact div_pos (by linarith) (by linarith)

lemma gP_gt_one {b : ℤ} (hb : b ≠ 0) (heven : Even b) : 1 < gP b := by
  unfold gP
  have hgt : (2 : ℝ) < (KcSatheShift.Pb b : ℝ) := by exact_mod_cast Pb_gt_two hb heven
  rw [one_lt_div (by linarith)]; linarith

lemma bShift_ne_zero {b : ℤ} (hb : b ≠ 0) : bShift b ≠ 0 := by
  unfold bShift
  exact mul_ne_zero hb (by exact_mod_cast (Pb_prime hb).ne_zero)

lemma bShift_even {b : ℤ} (heven : Even b) : Even (bShift b) := by
  rcases heven with ⟨k, rfl⟩
  exact ⟨k * (KcSatheShift.Pb (k + k) : ℤ), by unfold bShift; ring⟩

lemma coprime_natAbs_Pb {b : ℤ} (hb : b ≠ 0) : Nat.Coprime (Int.natAbs b) (KcSatheShift.Pb b) := by
  rw [Nat.coprime_comm, (Pb_prime hb).coprime_iff_not_dvd]
  intro hdvd
  exact Pb_not_dvd hb (Int.ofNat_dvd_left.mpr hdvd)

lemma prime_dvd_bShift_iff {b : ℤ} (hb : b ≠ 0) {p : ℕ} (hp : Nat.Prime p) :
    (p : ℤ) ∣ bShift b ↔ (p : ℤ) ∣ b ∨ p = KcSatheShift.Pb b := by
  unfold bShift
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro h
    rcases hpZ.dvd_or_dvd h with h1 | h2
    · exact Or.inl h1
    · right
      have hnat : p ∣ KcSatheShift.Pb b := Int.ofNat_dvd.mp h2
      rcases (Pb_prime hb).eq_one_or_self_of_dvd p hnat with h1' | h2'
      · exact absurd h1' hp.ne_one
      · exact h2'
  · rintro (h1 | rfl)
    · exact dvd_mul_of_dvd_left h1 _
    · exact dvd_mul_left (KcSatheShift.Pb b : ℤ) b

/-- Key radius lift: `P_b + 1 < P_{b'}` for every even `b ≠ 0` (since both are odd primes). -/
lemma Pb_add_one_lt_Pb_bShift {b : ℤ} (hb : b ≠ 0) (heven : Even b) :
    KcSatheShift.Pb b + 1 < KcSatheShift.Pb (bShift b) := by
  have hb' : bShift b ≠ 0 := bShift_ne_zero hb
  have heven' : Even (bShift b) := bShift_even heven
  have hpr := Pb_prime hb
  have hpr' := Pb_prime hb'
  have hndvd' := Pb_not_dvd hb'
  have hge : KcSatheShift.Pb b ≤ KcSatheShift.Pb (bShift b) := by
    by_contra hlt
    have hlt' : KcSatheShift.Pb (bShift b) < KcSatheShift.Pb b := lt_of_not_ge hlt
    have hdvd : (KcSatheShift.Pb (bShift b) : ℤ) ∣ b := dvd_of_lt_Pb hpr' hlt'
    exact hndvd' ((prime_dvd_bShift_iff hb hpr').mpr (Or.inl hdvd))
  have hne : KcSatheShift.Pb (bShift b) ≠ KcSatheShift.Pb b := fun heq =>
    hndvd' ((prime_dvd_bShift_iff hb hpr').mpr (Or.inr heq))
  have hodd1 := Pb_odd hb heven
  have hodd2 := Pb_odd hb' heven'
  rcases hodd1 with ⟨k1, hk1⟩
  rcases hodd2 with ⟨k2, hk2⟩
  omega

lemma Pb_lt_Pb_bShift_real {b : ℤ} (hb : b ≠ 0) (heven : Even b) :
    (KcSatheShift.Pb b : ℝ) < (KcSatheShift.Pb (bShift b) : ℝ) := by
  have h := Pb_add_one_lt_Pb_bShift hb heven
  exact_mod_cast (show KcSatheShift.Pb b < KcSatheShift.Pb (bShift b) by omega)

lemma Pb_add_one_lt_Pb_bShift_real {b : ℤ} (hb : b ≠ 0) (heven : Even b) :
    (KcSatheShift.Pb b : ℝ) + 1 < (KcSatheShift.Pb (bShift b) : ℝ) := by
  exact_mod_cast Pb_add_one_lt_Pb_bShift hb heven

/-! ### 3. Singular series and Euler product identities via `b' = b * P_b` -/

lemma Sb_bShift_eq {b : ℤ} (hb : b ≠ 0) (heven : Even b) :
    KcSatheShift.Sb (bShift b) = gP b * KcSatheShift.Sb b := by
  unfold KcSatheShift.Sb gP bShift
  have hnat : Int.natAbs (b * (KcSatheShift.Pb b : ℤ)) = Int.natAbs b * KcSatheShift.Pb b := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [hnat]
  have hb0 : Int.natAbs b ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hP_pr := Pb_prime hb
  have hP_gt2 := Pb_gt_two hb heven
  have hpf : (Int.natAbs b * KcSatheShift.Pb b).primeFactors.filter (fun p => 2 < p) =
      insert (KcSatheShift.Pb b) ((Int.natAbs b).primeFactors.filter (fun p => 2 < p)) := by
    rw [Nat.primeFactors_mul hb0 hP_pr.ne_zero, hP_pr.primeFactors]
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | rfl, hgt⟩
      · exact Or.inr ⟨h1, hgt⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨h1, hgt⟩)
      · exact ⟨Or.inr rfl, hP_gt2⟩
      · exact ⟨Or.inl h1, hgt⟩
  have hnotmem : KcSatheShift.Pb b ∉ (Int.natAbs b).primeFactors.filter (fun p => 2 < p) := by
    intro hmem
    have hdvd : KcSatheShift.Pb b ∣ Int.natAbs b :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hmem).1
    exact Pb_not_dvd hb (Int.ofNat_dvd_left.mpr hdvd)
  rw [hpf, Finset.prod_insert hnotmem]
  ring

lemma Gpart_bShift_eq_of_gt {b : ℤ} (hb : b ≠ 0) (heven : Even b) {y : ℕ}
    (hy : KcSatheShift.Pb b < y) :
    KcSatheShift.Gpart (bShift b) (KcSatheShift.Pb b : ℝ) y =
      Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) *
        GpartFrozen b y := by
  unfold KcSatheShift.Gpart GpartFrozen
  have hP_mem : KcSatheShift.Pb b ∈ (Finset.range y).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, Pb_prime hb⟩
  have hsplit : (Finset.range y).filter Nat.Prime =
      insert (KcSatheShift.Pb b) ((Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ KcSatheShift.Pb b)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hpr⟩
      by_cases hpeq : p = KcSatheShift.Pb b
      · exact Or.inl hpeq
      · exact Or.inr ⟨hlt, hpr, hpeq⟩
    · rintro (rfl | ⟨hlt, hpr, _⟩)
      · exact ⟨hy, Pb_prime hb⟩
      · exact ⟨hlt, hpr⟩
  have hnotmem : KcSatheShift.Pb b ∉ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ KcSatheShift.Pb b) := by
    simp
  rw [hsplit, Finset.prod_insert hnotmem]
  have hPhi_at_P : KcSatheShift.Phi (bShift b) (KcSatheShift.Pb b : ℝ) (KcSatheShift.Pb b) = 1 := by
    unfold KcSatheShift.Phi
    have hdvd : (KcSatheShift.Pb b : ℤ) ∣ bShift b := dvd_mul_left (KcSatheShift.Pb b : ℤ) b
    have hgt2 : KcSatheShift.Pb b ≠ 2 := by have := Pb_gt_two hb heven; omega
    simp [hdvd, hgt2]
  rw [hPhi_at_P, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := Finset.mem_filter.mp hp
  have hpr : Nat.Prime p := hp'.2.1
  have hne : p ≠ KcSatheShift.Pb b := hp'.2.2
  congr 1
  unfold KcSatheShift.Phi PhiFrozen
  have hdvd_iff : (p : ℤ) ∣ bShift b ↔ (p : ℤ) ∣ b := by
    rw [prime_dvd_bShift_iff hb hpr]; exact ⟨fun h => h.resolve_right hne, Or.inl⟩
  by_cases hgt2 : 2 < p
  · have hpne2 : p ≠ 2 := by omega
    simp [hpr, hgt2, hdvd_iff, hpne2]
  · have heven' := bShift_even heven
    by_cases hp2 : p = 2
    · simp [hp2, heven']
    · simp [hgt2, hp2]

lemma euler_frozen_props {b : ℤ} (hb : b ≠ 0) (heven : Even b) :
    Filter.Tendsto (GpartFrozen b) Filter.atTop (nhds (Gfrozen b)) ∧
    0 < Gfrozen b ∧
    Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) * Gfrozen b =
      KcSatheShift.Glim false (bShift b) (KcSatheShift.Pb b : ℝ) := by
  have hb' : bShift b ≠ 0 := bShift_ne_zero hb
  have hP_pos : (0 : ℝ) < (KcSatheShift.Pb b : ℝ) := by exact_mod_cast (Pb_prime hb).pos
  have hRC : KcSatheShift.RCond false (bShift b) (KcSatheShift.Pb b : ℝ) :=
    Or.inr (Pb_lt_Pb_bShift_real hb heven)
  obtain ⟨K1, hK1_ge, hblk⟩ := KcSatheShift.blkEuler_proof (KcSatheShift.Pb b : ℝ) hP_pos
  have hRq_ge : (KcSatheShift.Pb b : ℝ) ≤ KcSatheShift.Rq false (KcSatheShift.Pb b : ℝ) := by
    unfold KcSatheShift.Rq
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpR_gt : (KcSatheShift.Pb b : ℝ) < (KcSatheShift.pR (KcSatheShift.Pb b : ℝ) : ℝ) := by
      unfold KcSatheShift.pR
      have hne : {p : ℕ | Nat.Prime p ∧ (KcSatheShift.Pb b : ℝ) < (p : ℝ)}.Nonempty := by
        obtain ⟨q, hq_ge, hq_pr⟩ := Nat.exists_infinite_primes (KcSatheShift.Pb b + 1)
        exact ⟨q, hq_pr, by exact_mod_cast (show KcSatheShift.Pb b < q by omega)⟩
      exact (Nat.sInf_mem hne).2
    linarith
  obtain ⟨htend_b', hA_lo, _⟩ := (hblk false (bShift b) hb' hRC).1 (KcSatheShift.Pb b : ℝ) hP_pos.le hRq_ge
  have hexp_pos : 0 < Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) :=
    Real.exp_pos _
  have hGlim_pos : 0 < KcSatheShift.Glim false (bShift b) (KcSatheShift.Pb b : ℝ) := by
    have hA_pos : 0 < KcSatheShift.Afun false (bShift b) (KcSatheShift.Pb b : ℝ) :=
      lt_of_lt_of_le (by positivity) hA_lo
    unfold KcSatheShift.Afun at hA_pos
    have hGam : 0 < Real.Gamma (1 + (KcSatheShift.Pb b : ℝ)) := Real.Gamma_pos_of_pos (by linarith)
    have hE : 0 < Real.exp (KcSatheShift.sb (bShift b) * (KcSatheShift.Pb b : ℝ)) := Real.exp_pos _
    by_contra hle
    have hle' : KcSatheShift.Glim false (bShift b) (KcSatheShift.Pb b : ℝ) ≤ 0 := le_of_not_gt hle
    have hnonpos : Real.exp (KcSatheShift.sb (bShift b) * (KcSatheShift.Pb b : ℝ)) *
        KcSatheShift.Glim false (bShift b) (KcSatheShift.Pb b : ℝ) /
        Real.Gamma (1 + (KcSatheShift.Pb b : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hE.le hle') hGam.le
    linarith
  have hG_pos : 0 < Gfrozen b := div_pos hGlim_pos hexp_pos
  have hmul : Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) * Gfrozen b =
      KcSatheShift.Glim false (bShift b) (KcSatheShift.Pb b : ℝ) := by
    unfold Gfrozen; exact mul_div_cancel₀ _ hexp_pos.ne'
  have htend_fr : Filter.Tendsto (GpartFrozen b) Filter.atTop (nhds (Gfrozen b)) := by
    have h1 := htend_b'.div_const (Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (KcSatheShift.Pb b)] with y hy
    change KcSatheShift.Gpart (bShift b) (KcSatheShift.Pb b : ℝ) y / _ = GpartFrozen b y
    rw [Gpart_bShift_eq_of_gt hb heven hy, mul_div_cancel_left₀ _ hexp_pos.ne']
  exact ⟨htend_fr, hG_pos, hmul⟩

lemma GpartFrozen_tendsto {b : ℤ} (hb : b ≠ 0) (heven : Even b) :
    Filter.Tendsto (GpartFrozen b) Filter.atTop (nhds (Gfrozen b)) :=
  (euler_frozen_props hb heven).1

lemma Gfrozen_pos {b : ℤ} (hb : b ≠ 0) (heven : Even b) : 0 < Gfrozen b :=
  (euler_frozen_props hb heven).2.1

lemma mainCoeff_pos {b : ℤ} (hb : b ≠ 0) (heven : Even b) : 0 < mainCoeff b := by
  unfold mainCoeff
  have hg := gP_pos hb heven
  have hG := Gfrozen_pos hb heven
  have hGam : 0 < Real.Gamma (1 + (KcSatheShift.Pb b : ℝ)) := by
    have hP_pos : (0 : ℝ) < (KcSatheShift.Pb b : ℝ) := by exact_mod_cast (Pb_prime hb).pos
    exact Real.Gamma_pos_of_pos (by linarith)
  have hC2 : 0 < KcSatheShift.C2 := by
    have hprod_pos : ∀ p : ℕ, 0 < if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := fun p => by
      split_ifs with h
      · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
        have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hlt : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      · norm_num
    -- Direct elementary positivity via `tprod_pos`? Use `C2` positivity from `Sb` / `HasProd`!
    -- Even simpler: prove `0 < ∏' p, if Prime p ∧ 2 < p then 1 - 1/(p-1)^2 else 1` via log summability.
    unfold KcSatheShift.C2
    have hsumm_log : Summable (fun p : ℕ =>
        Real.log (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) := by
      have hdom : Summable (fun p : ℕ => (4 : ℝ) / ((p : ℝ) ^ 2)) :=
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4 |>.congr fun p => by ring
      refine Summable.of_norm_bounded_eventually_nat (g := fun p : ℕ => (4 : ℝ) / ((p : ℝ) ^ 2)) hdom ?_
      filter_upwards [Filter.eventually_ge_atTop 4] with p hp
      rw [Real.norm_eq_abs]
      by_cases hc : Nat.Prime p ∧ 2 < p
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        set t : ℝ := 1 / ((p : ℝ) - 1) ^ 2
        have ht_pos : 0 < t := div_pos zero_lt_one (by nlinarith)
        have ht_le12 : t ≤ 1 / 2 := by
          dsimp only [t]; rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
        have hlog_neg : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        have hlog_lb : -2 * t ≤ Real.log (1 - t) := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - t by linarith))
          rw [Real.log_inv] at h1
          have h2 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [show 1 - t ≠ 0 by linarith]; ring
          rw [h2] at h1
          have h3 : t / (1 - t) ≤ 2 * t := by rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
        rw [abs_of_nonpos hlog_neg]
        have ht_bd : 2 * t ≤ 4 / (p : ℝ) ^ 2 := by
          dsimp only [t]
          rw [show 2 * (1 / ((p : ℝ) - 1) ^ 2) = 2 / ((p : ℝ) - 1) ^ 2 by ring,
            div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
        linarith
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), Real.log_one, abs_zero]; positivity
    have hprod := hsumm_log.hasSum.rexp
    have hcongr : (Real.exp ∘ fun p : ℕ => Real.log (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) =
        (fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
      ext p; exact Real.exp_log (hprod_pos p)
    rw [hcongr] at hprod
    rw [hprod.tprod_eq]
    exact Real.exp_pos _
  have hSb : 0 < KcSatheShift.Sb b := by
    unfold KcSatheShift.Sb
    refine mul_pos (mul_pos zero_lt_two hC2) (Finset.prod_pos fun p hp => ?_)
    have h2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_pos (by linarith) (by linarith)
  have hexp : 0 < Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) :=
    Real.exp_pos _
  positivity

/-! ### 4. Exact slice decomposition of `pib b (r + 1) x` and `sliceMain` summation -/

lemma pib_sub_sum_sliceCount_bounds {b : ℤ} (hb : b ≠ 0) (r x : ℕ) :
    0 ≤ (KcSatheShift.pib b (r + 1) x : ℝ) -
        ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ) ∧
    (KcSatheShift.pib b (r + 1) x : ℝ) -
        ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ) ≤ 2 := by
  let P := KcSatheShift.Pb b
  have hP_pr : Nat.Prime P := Pb_prime hb
  let S_all : Finset ℕ := (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = r + 1)
  let S_le : Finset ℕ := S_all.filter (fun p => (KcSatheShift.shiftNat b p).factorization P ≤ r)
  let S_top : Finset ℕ := S_all.filter (fun p => r < (KcSatheShift.shiftNat b p).factorization P)
  have hcard_split : S_all.card = S_le.card + S_top.card := by
    have hunion : S_all = S_le ∪ S_top := by
      ext p; simp only [S_le, S_top, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp; by_cases hle : (KcSatheShift.shiftNat b p).factorization P ≤ r
        · exact Or.inl ⟨hp, hle⟩
        · exact Or.inr ⟨hp, lt_of_not_ge hle⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint S_le S_top := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hle_eq : S_le.card = ∑ h ∈ Finset.range (r + 1), sliceCount b h (r - h) x := by
    have hbi := Finset.card_eq_sum_card_fiberwise (s := S_le) (t := Finset.range (r + 1))
      (f := fun p => (KcSatheShift.shiftNat b p).factorization P)
      (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2))
    rw [hbi]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hle : h ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    unfold sliceCount
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, S_le, S_all]
    constructor
    · rintro ⟨⟨⟨hrng, hpr, hcf⟩, _⟩, hval⟩
      exact ⟨hrng, hpr, hval, by omega⟩
    · rintro ⟨hrng, hpr, hval, hcf⟩
      exact ⟨⟨⟨hrng, hpr, by omega⟩, by rw [hval]; exact hle⟩, hval⟩
  have htop_le2 : S_top.card ≤ 2 := by
    let Q : ℕ := P ^ (r + 1)
    let T2 : Finset ℕ := {Int.toNat (b + (Q : ℤ)), Int.toNat (b - (Q : ℤ))}
    have hsub : S_top ⊆ T2 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hall := Finset.mem_filter.mp hp'.1
      have hcf : ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = r + 1 := hall.2.2
      have hval_gt : r + 1 ≤ (KcSatheShift.shiftNat b p).factorization P := hp'.2
      have hm_ne : KcSatheShift.shiftNat b p ≠ 0 := by
        intro h0; rw [h0, ArithmeticFunction.cardFactors_zero] at hcf; omega
      have hdvd : Q ∣ KcSatheShift.shiftNat b p :=
        dvd_trans (pow_dvd_pow P hval_gt) (Nat.ordProj_dvd _ P)
      rcases hdvd with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; exact hm_ne hk
      have hQ_ne : Q ≠ 0 := pow_ne_zero (r + 1) hP_pr.ne_zero
      have hcf_mul : ArithmeticFunction.cardFactors (Q * k) =
          ArithmeticFunction.cardFactors Q + ArithmeticFunction.cardFactors k :=
        ArithmeticFunction.cardFactors_mul hQ_ne hk_ne
      have hcf_Q : ArithmeticFunction.cardFactors Q = r + 1 := by
        dsimp only [Q]
        rw [ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hP_pr, mul_one]
      have hcf_k : ArithmeticFunction.cardFactors k = 0 := by
        rw [hk, hcf_mul, hcf_Q] at hcf; omega
      have hk1 : k = 1 := by
        by_contra hne1
        have hpr_k : Nat.Prime k.minFac := Nat.minFac_prime hne1
        have h1 : 1 ≤ ArithmeticFunction.cardFactors k := by
          have hd : k.minFac ∣ k := Nat.minFac_dvd k
          rcases hd with ⟨m, hm⟩
          have hm_ne' : m ≠ 0 := by intro hm0; rw [hm0, mul_zero] at hm; exact hk_ne hm
          rw [hm, ArithmeticFunction.cardFactors_mul hpr_k.ne_zero hm_ne',
            ArithmeticFunction.cardFactors_apply_prime hpr_k]
          omega
        omega
      have habs_eq : Int.natAbs ((p : ℤ) - b) = Q := by
        change KcSatheShift.shiftNat b p = Q; rw [hk, hk1, mul_one]
      have hcases : (p : ℤ) - b = (Q : ℤ) ∨ (p : ℤ) - b = -(Q : ℤ) := by
        have h := Int.natAbs_eq ((p : ℤ) - b)
        rw [habs_eq] at h; exact h
      simp only [T2, Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with h1 | h2
      · left
        have hpZ : (p : ℤ) = b + (Q : ℤ) := by linarith
        rw [← hpZ, Int.toNat_natCast]
      · right
        have hpZ : (p : ℤ) = b - (Q : ℤ) := by linarith
        rw [← hpZ, Int.toNat_natCast]
    calc S_top.card ≤ T2.card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hpib_eq : KcSatheShift.pib b (r + 1) x = S_all.card := rfl
  rw [hpib_eq, hcard_split, hle_eq]
  push_cast
  have htop_nn : (0 : ℝ) ≤ (S_top.card : ℝ) := Nat.cast_nonneg _
  have htop_le2R : (S_top.card : ℝ) ≤ 2 := by exact_mod_cast htop_le2
  constructor <;> linarith

lemma sum_sliceMain_eq_poissonCdf {b : ℤ} (hb : b ≠ 0) (heven : Even b) {x : ℕ}
    (hx : 16 ≤ x) (r : ℕ) :
    (∑ h ∈ Finset.Icc 1 r, sliceMain b h (r - h) x) =
      mainCoeff b * (x : ℝ) * (Real.log (x : ℝ)) ^ (KcSatheShift.Pb b - 2) /
        ((KcSatheShift.Pb b : ℝ) ^ r) *
        PoissonClt.poissonCdf ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) r := by
  let P := KcSatheShift.Pb b
  have hP_gt2 : 2 < P := Pb_gt_two hb heven
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Pb_prime hb).pos
  have hL_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  set L : ℝ := Real.log (x : ℝ)
  set L2 : ℝ := Real.log L
  have hexp_PL2 : Real.exp ((P : ℝ) * L2) = L ^ P := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos, Real.rpow_natCast]
  have hL_pow : L ^ P / L ^ 2 = L ^ (P - 2) := by
    have hsplit : L ^ P = L ^ (P - 2) * L ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit, mul_div_cancel_right₀ _ (pow_ne_zero 2 hL_pos.ne')]
  unfold PoissonClt.poissonCdf
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun h _ => r - h) ?_ ?_ ?_ ?_
  · intro h hh; have hh' := Finset.mem_Icc.mp hh; exact Finset.mem_range.mpr (by omega)
  · intro h1 hh1 h2 hh2 heq
    have h1' := Finset.mem_Icc.mp hh1; have h2' := Finset.mem_Icc.mp hh2; omega
  · intro i hi
    have hilt : i < r := Finset.mem_range.mp hi
    exact ⟨r - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro h hh
    have hh' := Finset.mem_Icc.mp hh
    unfold sliceMain PoissonClt.poissonProb
    have hPr : (P : ℝ) ^ r = (P : ℝ) ^ h * (P : ℝ) ^ (r - h) := by
      rw [← pow_add, Nat.add_sub_of_le hh'.2]
    have hexp_neg : Real.exp (-((P : ℝ) * L2)) = (L ^ P)⁻¹ := by
      rw [Real.exp_neg, hexp_PL2]
    rw [hexp_neg, mul_pow, hPr]
    have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
    have hLP_ne : L ^ P ≠ 0 := pow_ne_zero P hL_pos.ne'
    have hPh_ne : (P : ℝ) ^ h ≠ 0 := pow_ne_zero h hP_pos.ne'
    have hPrh_ne : (P : ℝ) ^ (r - h) ≠ 0 := pow_ne_zero (r - h) hP_pos.ne'
    have hfac_ne : (Nat.factorial (r - h) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - h)
    calc mainCoeff b * (x : ℝ) * L2 ^ (r - h) / ((P : ℝ) ^ h * (Nat.factorial (r - h) : ℝ) * L ^ 2)
        = mainCoeff b * (x : ℝ) * (L ^ P / L ^ 2) / ((P : ℝ) ^ h * (P : ℝ) ^ (r - h)) *
            ((L ^ P)⁻¹ * ((P : ℝ) ^ (r - h) * L2 ^ (r - h)) / (Nat.factorial (r - h) : ℝ)) := by
          field_simp [hL2_ne, hLP_ne, hPh_ne, hPrh_ne, hfac_ne]
      _ = mainCoeff b * (x : ℝ) * L ^ (P - 2) / ((P : ℝ) ^ h * (P : ℝ) ^ (r - h)) *
            ((L ^ P)⁻¹ * ((P : ℝ) ^ (r - h) * L2 ^ (r - h)) / (Nat.factorial (r - h) : ℝ)) := by
          rw [hL_pow]

/-! ### 5. Exact three-way interface contracts for `SliceSieveTail` and `SliceMainPeak` -/

/-- Contract for `@prover-type1` (`SliceSieveTail.lean`): uniform sieve upper bound
for every slice with `h, i ≤ (P_b + 1) * log log x`. -/
def SliceTailStmt : Prop :=
  ∀ b : ℤ, b ≠ 0 → Even b →
    ∃ K0 : ℝ, 0 < K0 ∧ ∃ x0 : ℕ, 16 ≤ x0 ∧
      ∀ x : ℕ, x0 ≤ x →
      ∀ h i : ℕ,
        (h : ℝ) ≤ ((KcSatheShift.Pb b : ℝ) + 1) * Real.log (Real.log (x : ℝ)) →
        (i : ℝ) ≤ ((KcSatheShift.Pb b : ℝ) + 1) * Real.log (Real.log (x : ℝ)) →
        (sliceCount b h i x : ℝ) ≤
          K0 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ i /
            ((KcSatheShift.Pb b : ℝ) ^ h * (Nat.factorial i : ℝ) * (Real.log (x : ℝ)) ^ 2)

/-- Contract for `@prover-tails` (`SliceMainPeak.lean`): uniform relative asymptotic
on every main-peak slice `1 ≤ h ≤ r`, `|(r - h) - P_b L2| ≤ M0 √(P_b L2)`. -/
def SliceMainPeakStmt : Prop :=
  ∀ b : ℤ, b ≠ 0 → Even b →
  ∀ M : ℝ, 0 < M → ∀ M0 : ℝ, 0 < M0 → ∀ δ : ℝ, 0 < δ →
    ∃ x0 : ℕ, 16 ≤ x0 ∧
      ∀ x : ℕ, x0 ≤ x →
      ∀ r : ℕ, |(r : ℝ) - (KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))| ≤
          M * Real.sqrt ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) →
      ∀ h : ℕ, 1 ≤ h → h ≤ r →
        |((r - h : ℕ) : ℝ) - (KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))| ≤
          M0 * Real.sqrt ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) →
        |(sliceCount b h (r - h) x : ℝ) - sliceMain b h (r - h) x| ≤
          δ * sliceMain b h (r - h) x

end

end KcBeyondPbClt
