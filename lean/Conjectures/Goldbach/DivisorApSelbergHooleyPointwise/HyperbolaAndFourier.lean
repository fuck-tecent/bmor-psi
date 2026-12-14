import Mathlib
import Conjectures.Goldbach.Voronoi1904DirichletDivisorOneThirdBound
import Conjectures.SieveParity.KloostermanGeneralWeilBound

/-!
Dirichlet hyperbola decomposition and finite Fourier / Kloosterman reduction for the
divisor function in arithmetic progressions.
-/

namespace DivisorApSelbergHooley
noncomputable section

open Finset
open scoped BigOperators Classical

def resInv (q : ℕ) [NeZero q] (a : ℤ) (u : ℕ) : ℕ :=
  ((a : ZMod q) * (u : ZMod q)⁻¹).val

def D_ap (X q : ℕ) (a : ℤ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
    (n.divisors.card : ℝ)

def D_cop (X q : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
    (n.divisors.card : ℝ)

def S1 (X q : ℕ) [NeZero q] (a : ℤ) : ℝ :=
  ∑ u ∈ (Finset.Icc 1 X.sqrt).filter (fun u => Nat.Coprime u q),
    VoronoiDivisorProof.saw ((X : ℝ) / ((q : ℝ) * (u : ℝ)) - (resInv q a u : ℝ) / (q : ℝ))

def S2_tail (X q : ℕ) [NeZero q] (a : ℤ) : ℝ :=
  ∑ u ∈ (Finset.Ioc (q * (X.sqrt / q)) X.sqrt).filter (fun u => Nat.Coprime u q),
    VoronoiDivisorProof.saw ((X.sqrt : ℝ) / (q : ℝ) - (resInv q a u : ℝ) / (q : ℝ))

def S3_tail (X q : ℕ) [NeZero q] (a : ℤ) : ℝ :=
  ∑ u ∈ (Finset.Ioc (q * (X.sqrt / q)) X.sqrt).filter (fun u => Nat.Coprime u q),
    VoronoiDivisorProof.saw (-(resInv q a u : ℝ) / (q : ℝ))

def symFreqs (q : ℕ) : Finset ℤ :=
  Finset.Icc (-(((q - 1) / 2 : ℕ) : ℤ)) ((q / 2 : ℕ) : ℤ)

def KSum (q : ℕ) [NeZero q] (k : ℤ) (b : ℤ) : ℂ :=
  ∑ x : (ZMod q)ˣ,
    VoronoiDivisorProof.phase
      (((k * ((x : ZMod q).val : ℤ) + b * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) : ℤ) / (q : ℝ))

theorem symFreqs_abs_le {q : ℕ} (hq : 1 ≤ q) {k : ℤ} (hk : k ∈ symFreqs q) :
    2 * |k| ≤ (q : ℤ) := by
  simp only [symFreqs, Finset.mem_Icc] at hk
  have h1 : 2 * ((q - 1) / 2) ≤ q := by omega
  have h2 : 2 * (q / 2) ≤ q := by omega
  rcases le_total 0 k with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

theorem D_ap_sub_avg_q_one (X : ℕ) (a : ℤ) :
    D_ap X 1 a - (1 / (Nat.totient 1 : ℝ)) * D_cop X 1 = 0 := by
  unfold D_ap D_cop
  simp

/-! Elementary ZMod and arithmetic helpers -/

private lemma isUnit_intCast_zmod_iff {q : ℕ} (a : ℤ) :
    IsUnit (a : ZMod q) ↔ Nat.Coprime a.natAbs q := by
  have hneg : ∀ x : ZMod q, IsUnit (-x) ↔ IsUnit x :=
    fun x => ⟨fun h => by simpa using h.neg, fun h => h.neg⟩
  rcases Int.natAbs_eq a with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, hneg, ZMod.isUnit_iff_coprime]

private lemma zmod_unit_inv_eq {q : ℕ} (x : (ZMod q)ˣ) :
    ((x : ZMod q)⁻¹) = ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by
  have h1 : (x : ZMod q) * (x : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit (x : ZMod q) x.isUnit
  have h2 : (x : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := Units.mul_inv x
  calc (x : ZMod q)⁻¹
      = ((x⁻¹ : (ZMod q)ˣ) : ZMod q) * ((x : ZMod q) * (x : ZMod q)⁻¹) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((x⁻¹ : (ZMod q)ˣ) : ZMod q) * 1 := by rw [h1]
    _ = ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := mul_one _

private lemma dvd_sub_iff_zmod_eq {q : ℕ} (n : ℕ) (a : ℤ) :
    ((q : ℤ) ∣ ((n : ℤ) - a)) ↔ (n : ZMod q) = (a : ZMod q) := by
  rw [← sub_eq_zero]
  have hcast : ((n : ZMod q) - (a : ZMod q)) = (((n : ℤ) - a : ℤ) : ZMod q) := by push_cast; rfl
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma unit_val_pos {q : ℕ} [NeZero q] (hq : 2 ≤ q) (x : (ZMod q)ˣ) :
    1 ≤ (x : ZMod q).val := by
  have : Fact (1 < q) := ⟨by omega⟩
  by_contra h0
  have hv : (x : ZMod q).val = 0 := by omega
  have hx0 : (x : ZMod q) = 0 := by
    rw [← ZMod.natCast_zmod_val (x : ZMod q), hv, Nat.cast_zero]
  have h1 : (0 : ZMod q) = 1 := by
    have := Units.mul_inv x
    rw [hx0, zero_mul] at this
    exact this
  exact zero_ne_one h1

private lemma resInv_bounds {q : ℕ} [NeZero q] (hq : 2 ≤ q) {a : ℤ}
    (ha : Nat.Coprime a.natAbs q) {u : ℕ} (hu : Nat.Coprime u q) :
    1 ≤ resInv q a u ∧ resInv q a u < q := by
  have hua : IsUnit (a : ZMod q) := (isUnit_intCast_zmod_iff a).mpr ha
  have huu : IsUnit (u : ZMod q) := (ZMod.isUnit_iff_coprime u q).mpr hu
  let x : (ZMod q)ˣ := hua.unit * huu.unit⁻¹
  have hx : (x : ZMod q) = (a : ZMod q) * (u : ZMod q)⁻¹ := by
    change ((hua.unit * huu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = _
    rw [Units.val_mul, IsUnit.unit_spec, ← zmod_unit_inv_eq huu.unit, IsUnit.unit_spec]
  unfold resInv
  rw [← hx]
  exact ⟨unit_val_pos hq x, ZMod.val_lt _⟩

private lemma dvd_mul_sub_iff_mod_resInv {q : ℕ} [NeZero q] {a : ℤ} {u v : ℕ}
    (hu : Nat.Coprime u q) :
    ((q : ℤ) ∣ (((u * v : ℕ) : ℤ) - a)) ↔ v % q = resInv q a u := by
  rw [dvd_sub_iff_zmod_eq]
  have huu : IsUnit (u : ZMod q) := (ZMod.isUnit_iff_coprime u q).mpr hu
  have hinv1 : (u : ZMod q) * (u : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ huu
  have hinv2 : (u : ZMod q)⁻¹ * (u : ZMod q) = 1 := by rw [mul_comm, hinv1]
  have hmul : ((u * v : ℕ) : ZMod q) = (a : ZMod q) ↔
      (v : ZMod q) = (a : ZMod q) * (u : ZMod q)⁻¹ := by
    rw [Nat.cast_mul]
    constructor
    · intro h
      calc (v : ZMod q) = ((u : ZMod q)⁻¹ * (u : ZMod q)) * (v : ZMod q) := by
            rw [hinv2, one_mul]
        _ = (u : ZMod q)⁻¹ * ((u : ZMod q) * (v : ZMod q)) := by ring
        _ = (u : ZMod q)⁻¹ * (a : ZMod q) := by rw [h]
        _ = (a : ZMod q) * (u : ZMod q)⁻¹ := by ring
    · intro h
      calc (u : ZMod q) * (v : ZMod q)
          = (u : ZMod q) * ((a : ZMod q) * (u : ZMod q)⁻¹) := by rw [h]
        _ = (a : ZMod q) * ((u : ZMod q) * (u : ZMod q)⁻¹) := by ring
        _ = (a : ZMod q) := by rw [hinv1, mul_one]
  rw [hmul]
  unfold resInv
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast] at this
  · intro h
    rw [← ZMod.natCast_zmod_val ((a : ZMod q) * (u : ZMod q)⁻¹), ← h,
      ZMod.natCast_mod]

/-! Residue count and sawtooth identities -/

private lemma card_filter_mod_eq {q r : ℕ} (hr1 : 1 ≤ r) (hrq : r < q) (L : ℕ) :
    (((Finset.Icc 1 L).filter (fun v => v % q = r)).card : ℤ) =
      ⌊((L : ℝ) - (r : ℝ)) / (q : ℝ)⌋ + 1 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_cases hLr : L < r
  · have hemp : (Finset.Icc 1 L).filter (fun v => v % q = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v hv
      have hvL : v ≤ L := (Finset.mem_Icc.mp hv).2
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hfl : ⌊((L : ℝ) - (r : ℝ)) / (q : ℝ)⌋ = -1 := by
      rw [Int.floor_eq_iff]
      have h1 : (-(q : ℝ)) ≤ (L : ℝ) - (r : ℝ) := by
        have : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq.le
        have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        linarith
      have h2 : (L : ℝ) - (r : ℝ) < 0 := by
        have : (L : ℝ) < (r : ℝ) := by exact_mod_cast hLr
        linarith
      constructor
      · rw [Int.cast_neg, Int.cast_one, le_div_iff₀ hq0]; linarith
      · rw [Int.cast_neg, Int.cast_one, neg_add_cancel, div_lt_iff₀ hq0]; linarith
    rw [hfl]; norm_num
  · have hrL : r ≤ L := by omega
    let K : ℕ := (L - r) / q
    have hcard : ((Finset.Icc 1 L).filter (fun v => v % q = r)).card = K + 1 := by
      rw [← Finset.card_range (K + 1)]
      refine Finset.card_nbij' (fun v => v / q) (fun k => k * q + r) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hv ⊢
        have hvmod : v = q * (v / q) + r := by
          have := (Nat.div_add_mod v q).symm
          rwa [hv.2] at this
        have hmul : (v / q) * q ≤ L - r := by
          rw [mul_comm]
          omega
        have hle : v / q ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr hmul
        exact Nat.lt_succ_of_le hle
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have hkK : k ≤ K := Nat.lt_succ_iff.mp hk
        have hmul : k * q ≤ L - r := by
          calc k * q ≤ K * q := Nat.mul_le_mul_right q hkK
            _ ≤ L - r := Nat.div_mul_le_self (L - r) q
        have hmod : (k * q + r) % q = r := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrq]
        exact ⟨⟨by omega, by omega⟩, hmod⟩
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter] at hv
        dsimp only
        have := Nat.div_add_mod v q
        rw [hv.2, mul_comm] at this
        exact this
      · intro k _
        dsimp only
        rw [mul_comm k q, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt hrq, Nat.add_zero]
    rw [hcard]
    have hfl : ⌊((L : ℝ) - (r : ℝ)) / (q : ℝ)⌋ = (K : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      have hsub : (L : ℝ) - (r : ℝ) = ((L - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub hrL]
      rw [hsub]
      have hdiv := Nat.div_add_mod (L - r) q
      have hmod := Nat.mod_lt (L - r) (by omega : 0 < q)
      have hcast : (q : ℝ) * (K : ℝ) + (((L - r) % q : ℕ) : ℝ) = ((L - r : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      have hmod_nn : (0 : ℝ) ≤ (((L - r) % q : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmod_lt : (((L - r) % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hmod
      constructor
      · rw [le_div_iff₀ hq0]; linarith
      · rw [div_lt_iff₀ hq0]; linarith
    rw [hfl]
    push_cast
    rfl

private lemma saw_neg_div {q r : ℕ} (hr1 : 1 ≤ r) (hrq : r < q) :
    VoronoiDivisorProof.saw (-(r : ℝ) / (q : ℝ)) = 1 / 2 - (r : ℝ) / (q : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hrq' : (r : ℝ) < (q : ℝ) := by exact_mod_cast hrq
  have hfl : ⌊-(r : ℝ) / (q : ℝ)⌋ = -1 := by
    rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_one, neg_add_cancel]
    constructor
    · rw [le_div_iff₀ hq0]; linarith
    · rw [div_lt_iff₀ hq0]; linarith
  unfold VoronoiDivisorProof.saw
  rw [Int.fract, hfl, Int.cast_neg, Int.cast_one]
  ring

private lemma card_filter_mod_saw {q r : ℕ} (hr1 : 1 ≤ r) (hrq : r < q) (L : ℕ) :
    (((Finset.Icc 1 L).filter (fun v => v % q = r)).card : ℝ) =
      (L : ℝ) / (q : ℝ) -
        VoronoiDivisorProof.saw ((L : ℝ) / (q : ℝ) - (r : ℝ) / (q : ℝ)) +
        VoronoiDivisorProof.saw (-(r : ℝ) / (q : ℝ)) := by
  have h1 : (((Finset.Icc 1 L).filter (fun v => v % q = r)).card : ℝ) =
      (⌊((L : ℝ) - (r : ℝ)) / (q : ℝ)⌋ : ℝ) + 1 := by
    exact_mod_cast card_filter_mod_eq hr1 hrq L
  rw [h1, saw_neg_div hr1 hrq]
  unfold VoronoiDivisorProof.saw
  rw [Int.fract, sub_div]
  ring

private lemma floor_div_sub_eq {X u q r : ℕ} (hu : 1 ≤ u) (hq : 1 ≤ q) :
    ⌊(((X / u : ℕ) : ℝ) - (r : ℝ)) / (q : ℝ)⌋ =
      ⌊(X : ℝ) / ((q : ℝ) * (u : ℝ)) - (r : ℝ) / (q : ℝ)⌋ := by
  have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hiff : ∀ m : ℤ,
      (m : ℝ) ≤ (((X / u : ℕ) : ℝ) - (r : ℝ)) / (q : ℝ) ↔
        (m : ℝ) ≤ (X : ℝ) / ((q : ℝ) * (u : ℝ)) - (r : ℝ) / (q : ℝ) := by
    intro m
    have hL : (m : ℝ) ≤ (((X / u : ℕ) : ℝ) - (r : ℝ)) / (q : ℝ) ↔
        m * (q : ℤ) + (r : ℤ) ≤ ((X / u : ℕ) : ℤ) := by
      rw [le_div_iff₀ hq0]
      constructor
      · intro h
        have h' : ((m * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) ≤ (((X / u : ℕ) : ℤ) : ℝ) := by
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
          linarith
        exact_mod_cast h'
      · intro h
        have h' : ((m * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) ≤ (((X / u : ℕ) : ℤ) : ℝ) := by
          exact_mod_cast h
        rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h'
        linarith
    have hR : (m : ℝ) ≤ (X : ℝ) / ((q : ℝ) * (u : ℝ)) - (r : ℝ) / (q : ℝ) ↔
        (m * (q : ℤ) + (r : ℤ)) * (u : ℤ) ≤ (X : ℤ) := by
      have heq : (X : ℝ) / ((q : ℝ) * (u : ℝ)) - (r : ℝ) / (q : ℝ) =
          ((X : ℝ) - (r : ℝ) * (u : ℝ)) / ((q : ℝ) * (u : ℝ)) := by
        field_simp
      rw [heq, le_div_iff₀ (mul_pos hq0 hu0)]
      constructor
      · intro h
        have h' : (((m * (q : ℤ) + (r : ℤ)) * (u : ℤ) : ℤ) : ℝ) ≤ ((X : ℤ) : ℝ) := by
          rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
            Int.cast_natCast, Int.cast_natCast]
          linarith
        exact_mod_cast h'
      · intro h
        have h' : (((m * (q : ℤ) + (r : ℤ)) * (u : ℤ) : ℤ) : ℝ) ≤ ((X : ℤ) : ℝ) := by
          exact_mod_cast h
        rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          Int.cast_natCast, Int.cast_natCast] at h'
        linarith
    rw [hL, hR]
    generalize m * (q : ℤ) + (r : ℤ) = k
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      have h1 : ((k : ℤ) ≤ ((X / u : ℕ) : ℤ)) ↔ k ≤ X / u := by exact_mod_cast Iff.rfl
      have h2 : ((k : ℤ) * (u : ℤ) ≤ (X : ℤ)) ↔ k * u ≤ X := by exact_mod_cast Iff.rfl
      rw [h1, h2, Nat.le_div_iff_mul_le hu]
    · have hk' : k ≤ 0 := by omega
      have h1 : k ≤ ((X / u : ℕ) : ℤ) := hk'.trans (Int.natCast_nonneg _)
      have h2 : k * (u : ℤ) ≤ (X : ℤ) :=
        (mul_nonpos_of_nonpos_of_nonneg hk' (Int.natCast_nonneg u)).trans (Int.natCast_nonneg X)
      exact iff_of_true h1 h2
  apply le_antisymm
  · exact Int.le_floor.mpr ((hiff _).mp (Int.floor_le _))
  · exact Int.le_floor.mpr ((hiff _).mpr (Int.floor_le _))

private lemma card_filter_mod_div_saw {X u q r : ℕ} (hu : 1 ≤ u) (hr1 : 1 ≤ r) (hrq : r < q) :
    (((Finset.Icc 1 (X / u)).filter (fun v => v % q = r)).card : ℝ) =
      (X : ℝ) / ((q : ℝ) * (u : ℝ)) -
        VoronoiDivisorProof.saw ((X : ℝ) / ((q : ℝ) * (u : ℝ)) - (r : ℝ) / (q : ℝ)) +
        VoronoiDivisorProof.saw (-(r : ℝ) / (q : ℝ)) := by
  have h1 : (((Finset.Icc 1 (X / u)).filter (fun v => v % q = r)).card : ℝ) =
      (⌊(((X / u : ℕ) : ℝ) - (r : ℝ)) / (q : ℝ)⌋ : ℝ) + 1 := by
    exact_mod_cast card_filter_mod_eq hr1 hrq (X / u)
  rw [h1, floor_div_sub_eq hu (by omega : 1 ≤ q), saw_neg_div hr1 hrq]
  unfold VoronoiDivisorProof.saw
  rw [Int.fract]
  ring

/-! Dirichlet hyperbola decomposition and full-block cancellation -/

private lemma D_ap_hyperbola (X q : ℕ) [NeZero q] {a : ℤ} (ha : Nat.Coprime a.natAbs q) :
    D_ap X q a =
      2 * (∑ u ∈ (Finset.Icc 1 X.sqrt).filter (fun u => Nat.Coprime u q),
            (((Finset.Icc 1 (X / u)).filter (fun v => v % q = resInv q a u)).card : ℝ)) -
      (∑ u ∈ (Finset.Icc 1 X.sqrt).filter (fun u => Nat.Coprime u q),
            (((Finset.Icc 1 X.sqrt).filter (fun v => v % q = resInv q a u)).card : ℝ)) := by
  let M := X.sqrt
  let Q := ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter
    (fun p : ℕ × ℕ => p.1 * p.2 ≤ X ∧ ((q : ℤ) ∣ (((p.1 * p.2 : ℕ) : ℤ) - a)))
  let Q1 := Q.filter (fun p => p.1 ≤ M)
  let Q2 := Q.filter (fun p => p.2 ≤ M)
  let Q12 := Q.filter (fun p => p.1 ≤ M ∧ p.2 ≤ M)
  have hD_card : D_ap X q a = (Q.card : ℝ) := by
    unfold D_ap
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_nbij' (fun s => (s.2, s.1 / s.2)) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n, u⟩ hs
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Nat.mem_divisors, Finset.mem_product, Q] at hs ⊢
      obtain ⟨⟨⟨hn1, hnX⟩, hdvd⟩, hun, hn0⟩ := hs
      have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hun (by omega)
      have huX : u ≤ X := (Nat.le_of_dvd (by omega) hun).trans hnX
      have hmul : u * (n / u) = n := Nat.mul_div_cancel' hun
      have hv1 : 1 ≤ n / u := Nat.div_pos (Nat.le_of_dvd (by omega) hun) hu1
      have hvX : n / u ≤ X := (Nat.div_le_self n u).trans hnX
      exact ⟨⟨⟨hu1, huX⟩, ⟨hv1, hvX⟩⟩, by omega, by rwa [hmul]⟩
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_sigma, Nat.mem_divisors, Q] at hp ⊢
      obtain ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, huv, hdvd⟩ := hp
      have huv_pos : 1 ≤ u * v := Nat.mul_pos hu1 hv1
      exact ⟨⟨⟨huv_pos, huv⟩, hdvd⟩, dvd_mul_right u v, by omega⟩
    · rintro ⟨n, u⟩ hs
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hs
      exact Sigma.ext (Nat.mul_div_cancel' hs.2.1) (heq_of_eq rfl)
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Q] at hp
      exact Prod.ext rfl (Nat.mul_div_cancel_left v hp.1.1.1)
  have hunion : Q1 ∪ Q2 = Q := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_filter, Q1, Q2, Q]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hu : u ≤ M
      · exact Or.inl ⟨h, hu⟩
      · refine Or.inr ⟨h, ?_⟩
        by_contra hv
        have hlt : X < (M + 1) * (M + 1) := Nat.lt_succ_sqrt X
        have hle : (M + 1) * (M + 1) ≤ u * v := Nat.mul_le_mul (by omega) (by omega)
        have huv : u * v ≤ X := h.2.1
        omega
  have hinter : Q1 ∩ Q2 = Q12 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_inter, Finset.mem_filter, Q1, Q2, Q12]
    tauto
  have hQ12_eq : Q1.card = Q2.card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.swap,
        Q1, Q2, Q] at hp ⊢
      rw [mul_comm]
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2⟩, hp.2⟩
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.swap,
        Q1, Q2, Q] at hp ⊢
      rw [mul_comm]
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2⟩, hp.2⟩
    · rintro ⟨u, v⟩ _; rfl
    · rintro ⟨u, v⟩ _; rfl
  have hinc : Q.card + Q12.card = 2 * Q1.card := by
    have h := Finset.card_union_add_card_inter Q1 Q2
    rw [hunion, hinter, ← hQ12_eq] at h
    omega
  have hcop_of_dvd : ∀ u v : ℕ, ((q : ℤ) ∣ (((u * v : ℕ) : ℤ) - a)) → Nat.Coprime u q := by
    intro u v hdvd
    rw [dvd_sub_iff_zmod_eq, Nat.cast_mul] at hdvd
    have hua : IsUnit (a : ZMod q) := (isUnit_intCast_zmod_iff a).mpr ha
    rw [← hdvd] at hua
    exact (ZMod.isUnit_iff_coprime u q).mp (isUnit_of_mul_isUnit_left hua)
  have hQ1_card : Q1.card =
      ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Nat.Coprime u q),
        ((Finset.Icc 1 (X / u)).filter (fun v => v % q = resInv q a u)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_nbij' (fun p => ⟨p.1, p.2⟩) (fun s => (s.1, s.2)) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_sigma, Q1, Q] at hp ⊢
      obtain ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, huv, hdvd⟩, huM⟩ := hp
      have hcop : Nat.Coprime u q := hcop_of_dvd u v hdvd
      have hvXu : v ≤ X / u := (Nat.le_div_iff_mul_le hu1).mpr (by rwa [mul_comm])
      exact ⟨⟨⟨hu1, huM⟩, hcop⟩, ⟨hv1, hvXu⟩, (dvd_mul_sub_iff_mod_resInv hcop).mp hdvd⟩
    · rintro ⟨u, v⟩ hs
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_product, Q1, Q] at hs ⊢
      obtain ⟨⟨⟨hu1, huM⟩, hcop⟩, ⟨hv1, hvXu⟩, hmod⟩ := hs
      have hMX : M ≤ X := Nat.sqrt_le_self X
      have huv : u * v ≤ X := by
        have := (Nat.le_div_iff_mul_le hu1).mp hvXu
        rwa [mul_comm] at this
      have hvX : v ≤ X := (Nat.div_le_self X u).trans' hvXu
      exact ⟨⟨⟨⟨hu1, huM.trans hMX⟩, ⟨hv1, hvX⟩⟩, huv,
        (dvd_mul_sub_iff_mod_resInv hcop).mpr hmod⟩, huM⟩
    · rintro ⟨u, v⟩ _; rfl
    · rintro ⟨u, v⟩ _; rfl
  have hQ12_card : Q12.card =
      ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Nat.Coprime u q),
        ((Finset.Icc 1 M).filter (fun v => v % q = resInv q a u)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_nbij' (fun p => ⟨p.1, p.2⟩) (fun s => (s.1, s.2)) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_sigma, Q12, Q] at hp ⊢
      obtain ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, _, hdvd⟩, huM, hvM⟩ := hp
      have hcop : Nat.Coprime u q := hcop_of_dvd u v hdvd
      exact ⟨⟨⟨hu1, huM⟩, hcop⟩, ⟨hv1, hvM⟩, (dvd_mul_sub_iff_mod_resInv hcop).mp hdvd⟩
    · rintro ⟨u, v⟩ hs
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_product, Q12, Q] at hs ⊢
      obtain ⟨⟨⟨hu1, huM⟩, hcop⟩, ⟨hv1, hvM⟩, hmod⟩ := hs
      have hMX : M ≤ X := Nat.sqrt_le_self X
      have huv : u * v ≤ X := (Nat.mul_le_mul huM hvM).trans (Nat.sqrt_le X)
      exact ⟨⟨⟨⟨hu1, huM.trans hMX⟩, ⟨hv1, hvM.trans hMX⟩⟩, huv,
        (dvd_mul_sub_iff_mod_resInv hcop).mpr hmod⟩, huM, hvM⟩
    · rintro ⟨u, v⟩ _; rfl
    · rintro ⟨u, v⟩ _; rfl
  rw [hD_card]
  have hinc_r : (Q.card : ℝ) + (Q12.card : ℝ) = 2 * (Q1.card : ℝ) := by exact_mod_cast hinc
  have hQ1_r : (Q1.card : ℝ) =
      ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Nat.Coprime u q),
        (((Finset.Icc 1 (X / u)).filter (fun v => v % q = resInv q a u)).card : ℝ) := by
    rw [hQ1_card, Nat.cast_sum]
  have hQ12_r : (Q12.card : ℝ) =
      ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Nat.Coprime u q),
        (((Finset.Icc 1 M).filter (fun v => v % q = resInv q a u)).card : ℝ) := by
    rw [hQ12_card, Nat.cast_sum]
  linarith

private lemma sum_full_blocks_indep (q K : ℕ) [NeZero q] (hq : 2 ≤ q) {a : ℤ}
    (ha : Nat.Coprime a.natAbs q) (f : ℕ → ℝ) :
    ∑ u ∈ (Finset.Icc 1 (q * K)).filter (fun u => Nat.Coprime u q), f (resInv q a u) =
      (K : ℝ) * ∑ y : (ZMod q)ˣ, f ((y : ZMod q).val) := by
  have hua : IsUnit (a : ZMod q) := (isUnit_intCast_zmod_iff a).mpr ha
  let aU : (ZMod q)ˣ := hua.unit
  have haU : (aU : ZMod q) = (a : ZMod q) := IsUnit.unit_spec hua
  have hbij :
      ∑ u ∈ (Finset.Icc 1 (q * K)).filter (fun u => Nat.Coprime u q), f (resInv q a u) =
        ∑ p ∈ (Finset.range K) ×ˢ (Finset.univ : Finset (ZMod q)ˣ),
          f (((aU * p.2⁻¹ : (ZMod q)ˣ) : ZMod q).val) := by
    symm
    refine Finset.sum_nbij'
      (fun p : ℕ × (ZMod q)ˣ => p.1 * q + (p.2 : ZMod q).val)
      (fun u => (u / q,
        if h : Nat.Coprime u q then ((ZMod.isUnit_iff_coprime u q).mpr h).unit else 1))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, x⟩ hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true,
        Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hx1 : 1 ≤ (x : ZMod q).val := unit_val_pos hq x
      have hxq : (x : ZMod q).val < q := ZMod.val_lt _
      have hle : j * q + (x : ZMod q).val ≤ q * K := by
        have h1 : (j + 1) * q ≤ K * q := Nat.mul_le_mul_right q (by omega)
        nlinarith
      have hcop : Nat.Coprime (j * q + (x : ZMod q).val) q := by
        rw [← ZMod.isUnit_iff_coprime]
        have hcast : ((j * q + (x : ZMod q).val : ℕ) : ZMod q) = (x : ZMod q) := by
          push_cast
          rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
        rw [hcast]
        exact x.isUnit
      exact ⟨⟨by omega, hle⟩, hcop⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_product, Finset.mem_range,
        Finset.mem_univ, and_true] at hu ⊢
      have hndvd : ¬ q ∣ u := by
        intro hd
        have h1 : q ∣ 1 := by
          have := Nat.dvd_gcd hd (dvd_refl q)
          rwa [hu.2.gcd_eq_one] at this
        have h2 : q ≤ 1 := Nat.le_of_dvd (by omega) h1
        omega
      have hne : u ≠ q * K := by
        intro heq; exact hndvd ⟨K, heq⟩
      have hlt : u < q * K := Nat.lt_of_le_of_ne hu.1.2 hne
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by rwa [mul_comm])
    · rintro ⟨j, x⟩ _
      have hxq : (x : ZMod q).val < q := ZMod.val_lt _
      have hcast : ((j * q + (x : ZMod q).val : ℕ) : ZMod q) = (x : ZMod q) := by
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
      have hcop : Nat.Coprime (j * q + (x : ZMod q).val) q := by
        rw [← ZMod.isUnit_iff_coprime, hcast]; exact x.isUnit
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [mul_comm j q, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt hxq, Nat.add_zero]
      · dsimp only
        rw [dite_eq_left hcop]
        apply Units.ext
        rw [IsUnit.unit_spec, hcast]
    · intro u hu
      simp only [Finset.mem_filter] at hu
      dsimp only
      rw [dite_eq_left hu.2, IsUnit.unit_spec, ZMod.val_natCast, mul_comm]
      exact Nat.div_add_mod u q
    · rintro ⟨j, x⟩ _
      unfold resInv
      have hcast : ((j * q + (x : ZMod q).val : ℕ) : ZMod q) = (x : ZMod q) := by
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
      rw [hcast, zmod_unit_inv_eq x, ← haU, ← Units.val_mul]
  rw [hbij, Finset.sum_product]
  have hinner : ∑ x : (ZMod q)ˣ, f (((aU * x⁻¹ : (ZMod q)ˣ) : ZMod q).val) =
      ∑ y : (ZMod q)ˣ, f ((y : ZMod q).val) := by
    refine Finset.sum_nbij' (fun x => aU * x⁻¹) (fun y => aU * y⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro x _
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    · intro y _
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    · intro _ _; rfl
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma D_ap_decomp (X q : ℕ) [NeZero q] (hq : 2 ≤ q) {a : ℤ}
    (ha : Nat.Coprime a.natAbs q) :
    D_ap X q a =
      (2 * ∑ u ∈ (Finset.Icc 1 X.sqrt).filter (fun u => Nat.Coprime u q),
            (X : ℝ) / ((q : ℝ) * (u : ℝ)) -
        ∑ _u ∈ (Finset.Icc 1 X.sqrt).filter (fun u => Nat.Coprime u q),
            (X.sqrt : ℝ) / (q : ℝ) +
        ((X.sqrt / q : ℕ) : ℝ) *
          ∑ y : (ZMod q)ˣ,
            VoronoiDivisorProof.saw ((X.sqrt : ℝ) / (q : ℝ) - ((y : ZMod q).val : ℝ) / (q : ℝ)) +
        ((X.sqrt / q : ℕ) : ℝ) *
          ∑ y : (ZMod q)ˣ,
            VoronoiDivisorProof.saw (-(((y : ZMod q).val : ℝ) / (q : ℝ)))) -
      2 * S1 X q a + S2_tail X q a + S3_tail X q a := by
  rw [D_ap_hyperbola X q ha]
  let M := X.sqrt
  let U := (Finset.Icc 1 M).filter (fun u => Nat.Coprime u q)
  have hQ1 :
      ∑ u ∈ U, (((Finset.Icc 1 (X / u)).filter (fun v => v % q = resInv q a u)).card : ℝ) =
        (∑ u ∈ U, (X : ℝ) / ((q : ℝ) * (u : ℝ))) - S1 X q a +
          ∑ u ∈ U, VoronoiDivisorProof.saw (-(resInv q a u : ℝ) / (q : ℝ)) := by
    unfold S1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have hcop : Nat.Coprime u q := (Finset.mem_filter.mp hu).2
    obtain ⟨hr1, hrq⟩ := resInv_bounds hq ha hcop
    exact card_filter_mod_div_saw hu1 hr1 hrq
  have hQ12 :
      ∑ u ∈ U, (((Finset.Icc 1 M).filter (fun v => v % q = resInv q a u)).card : ℝ) =
        (∑ u ∈ U, (M : ℝ) / (q : ℝ)) -
          (∑ u ∈ U, VoronoiDivisorProof.saw ((M : ℝ) / (q : ℝ) - (resInv q a u : ℝ) / (q : ℝ))) +
          (∑ u ∈ U, VoronoiDivisorProof.saw (-(resInv q a u : ℝ) / (q : ℝ))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hcop : Nat.Coprime u q := (Finset.mem_filter.mp hu).2
    obtain ⟨hr1, hrq⟩ := resInv_bounds hq ha hcop
    exact card_filter_mod_saw hr1 hrq M
  have hsplit_U : ∀ g : ℕ → ℝ,
      ∑ u ∈ U, g u =
        (∑ u ∈ (Finset.Icc 1 (q * (M / q))).filter (fun u => Nat.Coprime u q), g u) +
        (∑ u ∈ (Finset.Ioc (q * (M / q)) M).filter (fun u => Nat.Coprime u q), g u) := by
    intro g
    have hle : q * (M / q) ≤ M := Nat.mul_div_le M q
    have hdisj : Disjoint
        ((Finset.Icc 1 (q * (M / q))).filter (fun u => Nat.Coprime u q))
        ((Finset.Ioc (q * (M / q)) M).filter (fun u => Nat.Coprime u q)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hunion :
        (Finset.Icc 1 (q * (M / q))).filter (fun u => Nat.Coprime u q) ∪
          (Finset.Ioc (q * (M / q)) M).filter (fun u => Nat.Coprime u q) = U := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, U]
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have hS2 :
      ∑ u ∈ U, VoronoiDivisorProof.saw ((M : ℝ) / (q : ℝ) - (resInv q a u : ℝ) / (q : ℝ)) =
        ((M / q : ℕ) : ℝ) *
          ∑ y : (ZMod q)ˣ,
            VoronoiDivisorProof.saw ((M : ℝ) / (q : ℝ) - ((y : ZMod q).val : ℝ) / (q : ℝ)) +
          S2_tail X q a := by
    rw [hsplit_U]
    rw [sum_full_blocks_indep q (M / q) hq ha
      (fun r => VoronoiDivisorProof.saw ((M : ℝ) / (q : ℝ) - (r : ℝ) / (q : ℝ)))]
    rfl
  have hS3 :
      ∑ u ∈ U, VoronoiDivisorProof.saw (-(resInv q a u : ℝ) / (q : ℝ)) =
        ((M / q : ℕ) : ℝ) *
          ∑ y : (ZMod q)ˣ, VoronoiDivisorProof.saw (-(((y : ZMod q).val : ℝ) / (q : ℝ))) +
          S3_tail X q a := by
    rw [hsplit_U]
    have hfull := sum_full_blocks_indep q (M / q) hq ha
      (fun r => VoronoiDivisorProof.saw (-(r : ℝ) / (q : ℝ)))
    rw [hfull]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [neg_div]
  change 2 * (∑ u ∈ U,
        (((Finset.Icc 1 (X / u)).filter (fun v => v % q = resInv q a u)).card : ℝ)) -
      (∑ u ∈ U,
        (((Finset.Icc 1 M).filter (fun v => v % q = resInv q a u)).card : ℝ)) = _
  rw [hQ1, hQ12, hS2, hS3]
  ring

private lemma D_cop_eq_sum_units (X q : ℕ) [NeZero q] :
    D_cop X q = ∑ a' : (ZMod q)ˣ, D_ap X q ((a' : ZMod q).val : ℤ) := by
  unfold D_cop D_ap
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hcop : Nat.Coprime n q
  · rw [ite_eq_left hcop]
    have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
    let u0 : (ZMod q)ˣ := hu.unit
    have hpred : ∀ a' : (ZMod q)ˣ,
        ((q : ℤ) ∣ ((n : ℤ) - ((a' : ZMod q).val : ℤ))) ↔ a' = u0 := by
      intro a'
      rw [dvd_sub_iff_zmod_eq, Int.cast_natCast, ZMod.natCast_zmod_val]
      constructor
      · intro h
        apply Units.ext
        rw [IsUnit.unit_spec, h]
      · intro h
        rw [h, IsUnit.unit_spec]
    simp_rw [hpred]
    simp
  · rw [ite_eq_right hcop]
    symm
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [ite_eq_right]
    intro hdvd
    rw [dvd_sub_iff_zmod_eq, Int.cast_natCast, ZMod.natCast_zmod_val] at hdvd
    apply hcop
    rw [← ZMod.isUnit_iff_coprime, hdvd]
    exact a'.isUnit

theorem D_ap_sub_avg_abs_le {X q : ℕ} [NeZero q] {a : ℤ}
    (hX : 2 ≤ X) (hq : 2 ≤ q) (ha : Nat.Coprime a.natAbs q)
    {B1 B2 B3 : ℝ}
    (hB1 : ∀ a' : ℤ, Nat.Coprime a'.natAbs q → |S1 X q a'| ≤ B1)
    (hB2 : ∀ a' : ℤ, Nat.Coprime a'.natAbs q → |S2_tail X q a'| ≤ B2)
    (hB3 : ∀ a' : ℤ, Nat.Coprime a'.natAbs q → |S3_tail X q a'| ≤ B3) :
    |D_ap X q a - (1 / (Nat.totient q : ℝ)) * D_cop X q| ≤ 4 * B1 + 2 * B2 + 2 * B3 := by
  have _ := hX
  let MainTerm : ℝ :=
    2 * ∑ u ∈ (Finset.Icc 1 X.sqrt).filter (fun u => Nat.Coprime u q),
          (X : ℝ) / ((q : ℝ) * (u : ℝ)) -
      ∑ u ∈ (Finset.Icc 1 X.sqrt).filter (fun u => Nat.Coprime u q),
          (X.sqrt : ℝ) / (q : ℝ) +
      ((X.sqrt / q : ℕ) : ℝ) *
        ∑ y : (ZMod q)ˣ,
          VoronoiDivisorProof.saw ((X.sqrt : ℝ) / (q : ℝ) - ((y : ZMod q).val : ℝ) / (q : ℝ)) +
      ((X.sqrt / q : ℕ) : ℝ) *
        ∑ y : (ZMod q)ˣ,
          VoronoiDivisorProof.saw (-(((y : ZMod q).val : ℝ) / (q : ℝ)))
  let E : ℤ → ℝ := fun a' => -2 * S1 X q a' + S2_tail X q a' + S3_tail X q a'
  have hE_eq : ∀ a' : ℤ, Nat.Coprime a'.natAbs q → D_ap X q a' = MainTerm + E a' := by
    intro a' ha'
    have h := D_ap_decomp X q hq ha'
    dsimp only [MainTerm, E]
    linarith
  have hE_bd : ∀ a' : ℤ, Nat.Coprime a'.natAbs q → |E a'| ≤ 2 * B1 + B2 + B3 := by
    intro a' ha'
    dsimp only [E]
    have h1 := hB1 a' ha'
    have h2 := hB2 a' ha'
    have h3 := hB3 a' ha'
    have ht1 := abs_add_le (-2 * S1 X q a' + S2_tail X q a') (S3_tail X q a')
    have ht2 := abs_add_le (-2 * S1 X q a') (S2_tail X q a')
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht2
    linarith
  have hφ_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hcard : ((Finset.univ : Finset (ZMod q)ˣ).card : ℝ) = (Nat.totient q : ℝ) := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient]
  have hunit_cop : ∀ a' : (ZMod q)ˣ, Nat.Coprime (((a' : ZMod q).val : ℤ)).natAbs q := by
    intro a'
    rw [Int.natAbs_natCast, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact a'.isUnit
  have hD_cop : D_cop X q =
      (Nat.totient q : ℝ) * MainTerm + ∑ a' : (ZMod q)ˣ, E ((a' : ZMod q).val : ℤ) := by
    rw [D_cop_eq_sum_units X q]
    calc ∑ a' : (ZMod q)ˣ, D_ap X q ((a' : ZMod q).val : ℤ)
        = ∑ a' : (ZMod q)ˣ, (MainTerm + E ((a' : ZMod q).val : ℤ)) :=
          Finset.sum_congr rfl fun a' _ => hE_eq _ (hunit_cop a')
      _ = (∑ _a' : (ZMod q)ˣ, MainTerm) + ∑ a' : (ZMod q)ˣ, E ((a' : ZMod q).val : ℤ) :=
          Finset.sum_add_distrib
      _ = (Nat.totient q : ℝ) * MainTerm + ∑ a' : (ZMod q)ˣ, E ((a' : ZMod q).val : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hdiff : D_ap X q a - (1 / (Nat.totient q : ℝ)) * D_cop X q =
      E a - (1 / (Nat.totient q : ℝ)) * ∑ a' : (ZMod q)ˣ, E ((a' : ZMod q).val : ℤ) := by
    rw [hE_eq a ha, hD_cop]
    field_simp [hφ_pos.ne']
    ring
  rw [hdiff]
  have havg_bd :
      |(1 / (Nat.totient q : ℝ)) * ∑ a' : (ZMod q)ˣ, E ((a' : ZMod q).val : ℤ)| ≤
        2 * B1 + B2 + B3 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (Nat.totient q : ℝ)) * |∑ a' : (ZMod q)ˣ, E ((a' : ZMod q).val : ℤ)|
        ≤ (1 / (Nat.totient q : ℝ)) * ∑ a' : (ZMod q)ˣ, |E ((a' : ZMod q).val : ℤ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (Nat.totient q : ℝ)) * ∑ _a' : (ZMod q)ˣ, (2 * B1 + B2 + B3) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a' _ => hE_bd _ (hunit_cop a')) (by positivity)
      _ = (1 / (Nat.totient q : ℝ)) * ((Nat.totient q : ℝ) * (2 * B1 + B2 + B3)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = 2 * B1 + B2 + B3 := by field_simp [hφ_pos.ne']
  have htri := abs_sub (E a)
    ((1 / (Nat.totient q : ℝ)) * ∑ a' : (ZMod q)ˣ, E ((a' : ZMod q).val : ℤ))
  linarith [htri, hE_bd a ha, havg_bd]

/-! Large-modulus bound -/

private def parityTwo (n : ℕ) : ℕ := if Even n then 2 else 1

private lemma parityTwo_coprime {u v : ℕ} (huv : u.Coprime v) :
    parityTwo (u * v) = parityTwo u * parityTwo v := by
  have hnot : ¬ (Even u ∧ Even v) := by
    rintro ⟨hu, hv⟩
    have h2 := Nat.dvd_gcd (even_iff_two_dvd.mp hu) (even_iff_two_dvd.mp hv)
    rw [huv.gcd_eq_one] at h2
    omega
  by_cases hu : Even u
  · have hv : ¬ Even v := fun hv => hnot ⟨hu, hv⟩
    simp [parityTwo, hu, hv]
  · by_cases hv : Even v <;> simp [parityTwo, Nat.even_mul, hu, hv]

private lemma sqrt_div_sqrt_two_le_totient (n : ℕ) (hn : 0 < n) :
    Real.sqrt (n : ℝ) / Real.sqrt 2 ≤ (n.totient : ℝ) := by
  have hnat : n ≤ 2 * (n.totient) ^ 2 := by
    have hmain : n ≤ parityTwo n * (n.totient) ^ 2 := by
      induction n using Nat.recOnPosPrimePosCoprime with
      | zero => omega
      | one => simp [parityTwo]
      | prime_pow p k hp hk =>
        rw [Nat.totient_prime_pow hp hk]
        by_cases hp2 : p = 2
        · subst hp2
          have hev : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 hk.ne')
          rw [parityTwo, ite_eq_left hev]
          norm_num
          rw [← pow_mul, ← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have hodd : ¬ Even (p ^ k) := by
            rw [Nat.even_pow]
            rintro ⟨he, _⟩
            have := (Nat.Prime.even_iff hp).mp he
            omega
          rw [parityTwo, ite_eq_right hodd, one_mul, mul_pow, ← pow_mul]
          have hsq : p ≤ (p - 1) ^ 2 := by zify [hp.one_le]; nlinarith
          have hpow : p ^ (k - 1) ≤ p ^ ((k - 1) * 2) :=
            Nat.pow_le_pow_right hp.pos (by omega)
          calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
            _ ≤ p ^ ((k - 1) * 2) * (p - 1) ^ 2 := Nat.mul_le_mul hpow hsq
      | coprime u v hu hv huv iu iv =>
        rw [parityTwo_coprime huv, Nat.totient_mul huv, mul_pow]
        calc u * v ≤ (parityTwo u * u.totient ^ 2) * (parityTwo v * v.totient ^ 2) :=
              Nat.mul_le_mul (iu (by omega)) (iv (by omega))
          _ = parityTwo u * parityTwo v * (u.totient ^ 2 * v.totient ^ 2) := by ring
    refine hmain.trans (Nat.mul_le_mul_right _ ?_)
    unfold parityTwo
    split_ifs <;> norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ ((n.totient : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hr : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (by positivity)] at h1

private lemma sum_divisors_card_le (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) := by
  have heq : ∑ n ∈ Finset.Icc 1 X, n.divisors.card = ∑ d ∈ Finset.Icc 1 X, (X / d) := by
    rw [← Finset.card_sigma]
    have h2 : ∑ d ∈ Finset.Icc 1 X, (X / d) =
        ((Finset.Icc 1 X).sigma (fun d => Finset.Icc 1 (X / d))).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [h2]
    refine Finset.card_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun q => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hn1, hnX⟩, hdn, _⟩ := hp
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hdn_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      exact ⟨⟨hd1, hdn_le.trans hnX⟩, Nat.div_pos hdn_le hd1, Nat.div_le_div_right hnX⟩
    · rintro ⟨d, m⟩ hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
      obtain ⟨⟨hd1, _⟩, ⟨hm1, hmX⟩⟩ := hq
      have hdm : d * m ≤ X := by
        have := (Nat.le_div_iff_mul_le hd1).mp hmX
        rwa [mul_comm] at this
      exact ⟨⟨Nat.mul_pos hd1 hm1, hdm⟩, dvd_mul_right d m, (Nat.mul_pos hd1 hm1).ne'⟩
    · rintro ⟨n, d⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp
      exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (heq_of_eq rfl)
    · rintro ⟨d, m⟩ hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hq.1.1))
  have heq_r : ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) =
      ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ) := by
    exact_mod_cast heq
  rw [heq_r]
  calc ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 X, (X : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum fun d _ => Nat.cast_div_le
    _ = (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ = (X : ℝ) * (harmonic X : ℝ) := by
        congr 1
        rw [harmonic_eq_sum_Icc]
        push_cast
        refine Finset.sum_congr rfl fun d _ => by simp [one_div]
    _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) (Nat.cast_nonneg X)

theorem D_ap_sub_avg_large_q {X q : ℕ} {a : ℤ} (hX : 2 ≤ X) (hq : X < q)
    (ha : Nat.Coprime a.natAbs q) :
    ∃ D0 : ℝ, (D0 = 0 ∨ ∃ n ∈ Finset.Icc 1 X, D0 = (n.divisors.card : ℝ)) ∧
      |D_ap X q a - (1 / (Nat.totient q : ℝ)) * D_cop X q| ≤
        D0 + Real.sqrt 2 * (1 + Real.log (X : ℝ)) * Real.sqrt (q : ℝ) := by
  have _ := ha
  let S := (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))
  have hS_le : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro n1 h1 n2 h2
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    have hdvd : (q : ℤ) ∣ (n1 : ℤ) - (n2 : ℤ) := by
      have := dvd_sub h1.2 h2.2
      rwa [sub_sub_sub_cancel_right] at this
    by_contra hne
    have hne_z : (n1 : ℤ) - (n2 : ℤ) ≠ 0 := by omega
    have hdvd_abs : (q : ℤ) ∣ |(n1 : ℤ) - (n2 : ℤ)| := by
      rcases abs_choice ((n1 : ℤ) - (n2 : ℤ)) with h | h <;> rw [h]
      · exact hdvd
      · exact dvd_neg.mpr hdvd
    have hle : (q : ℤ) ≤ |(n1 : ℤ) - (n2 : ℤ)| :=
      Int.le_of_dvd (abs_pos.mpr hne_z) hdvd_abs
    have hlt : |(n1 : ℤ) - (n2 : ℤ)| < (q : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    omega
  have hD0 : ∃ D0 : ℝ, (D0 = 0 ∨ ∃ n ∈ Finset.Icc 1 X, D0 = (n.divisors.card : ℝ)) ∧
      D_ap X q a = D0 ∧ 0 ≤ D0 := by
    by_cases hne : S.Nonempty
    · obtain ⟨n, hn⟩ := hne
      have hSeq : S = {n} := by
        ext m
        simp only [Finset.mem_singleton]
        constructor
        · intro hm
          exact Finset.card_le_one.mp hS_le m hm n hn
        · rintro rfl; exact hn
      refine ⟨(n.divisors.card : ℝ), Or.inr ⟨n, (Finset.mem_filter.mp hn).1, rfl⟩, ?_,
        Nat.cast_nonneg _⟩
      unfold D_ap
      change ∑ m ∈ S, (m.divisors.card : ℝ) = _
      rw [hSeq, Finset.sum_singleton]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, Or.inl rfl, ?_, le_rfl⟩
      unfold D_ap
      change ∑ m ∈ S, (m.divisors.card : ℝ) = 0
      rw [hne, Finset.sum_empty]
  obtain ⟨D0, hD0_spec, hD0_eq, hD0_nn⟩ := hD0
  refine ⟨D0, hD0_spec, ?_⟩
  have hDcop_nn : 0 ≤ D_cop X q :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hDcop_le : D_cop X q ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (sum_divisors_card_le X)
  have hqpos : 0 < q := by omega
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hsq_q : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq0
  have hsq_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hφ_ge : Real.sqrt (q : ℝ) / Real.sqrt 2 ≤ (Nat.totient q : ℝ) :=
    sqrt_div_sqrt_two_le_totient q hqpos
  have hinv_le : 1 / (Nat.totient q : ℝ) ≤ Real.sqrt 2 / Real.sqrt (q : ℝ) := by
    have h1 := one_div_le_one_div_of_le (div_pos hsq_q hsq_2) hφ_ge
    rwa [one_div_div] at h1
  have hlog_nn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    linarith [Real.log_nonneg this]
  have havg : (1 / (Nat.totient q : ℝ)) * D_cop X q ≤
      Real.sqrt 2 * (1 + Real.log (X : ℝ)) * Real.sqrt (q : ℝ) := by
    calc (1 / (Nat.totient q : ℝ)) * D_cop X q
        ≤ (Real.sqrt 2 / Real.sqrt (q : ℝ)) * ((X : ℝ) * (1 + Real.log (X : ℝ))) :=
          mul_le_mul hinv_le hDcop_le hDcop_nn (by positivity)
      _ = Real.sqrt 2 * (1 + Real.log (X : ℝ)) * ((X : ℝ) / Real.sqrt (q : ℝ)) := by ring
      _ ≤ Real.sqrt 2 * (1 + Real.log (X : ℝ)) * Real.sqrt (q : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hsq_q, Real.mul_self_sqrt hq0.le]
          exact_mod_cast hq.le
  rw [hD0_eq]
  have htri := abs_sub D0 ((1 / (Nat.totient q : ℝ)) * D_cop X q)
  rw [abs_of_nonneg hD0_nn, abs_of_nonneg (mul_nonneg (by positivity) hDcop_nn)] at htri
  linarith

/-! Finite Fourier identity and Weil bound for Kloosterman sums -/

private lemma phase_div_eq_stdAddChar {q : ℕ} [NeZero q] (z : ℤ) :
    VoronoiDivisorProof.phase ((z : ℝ) / (q : ℝ)) = ZMod.stdAddChar (z : ZMod q) := by
  rw [ZMod.stdAddChar_coe]
  unfold VoronoiDivisorProof.phase
  congr 1
  push_cast
  ring

private lemma sum_symFreqs_eq_zmod {q : ℕ} [NeZero q] (hq : 1 ≤ q) (f : ZMod q → ℂ) :
    ∑ k ∈ symFreqs q, f (k : ZMod q) = ∑ y : ZMod q, f y := by
  have hcard : (symFreqs q).card = q := by
    unfold symFreqs
    rw [Int.card_Icc]
    have hlen : ((q / 2 : ℕ) : ℤ) + 1 - -(((q - 1) / 2 : ℕ) : ℤ) = (q : ℤ) := by omega
    rw [hlen]
    exact Int.toNat_natCast q
  have hinj : Set.InjOn (fun k : ℤ => (k : ZMod q)) (symFreqs q) := by
    intro k1 hk1 k2 hk2 heq
    have h1 := Finset.mem_Icc.mp hk1
    have h2 := Finset.mem_Icc.mp hk2
    have hdvd : (q : ℤ) ∣ k1 - k2 := by
      dsimp only at heq
      have h0 : ((k1 - k2 : ℤ) : ZMod q) = 0 := by rw [Int.cast_sub, heq, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k1 - k2) q).mp h0
    have hlt : |k1 - k2| < (q : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    by_contra hne
    have hne' : k1 - k2 ≠ 0 := sub_ne_zero.mpr hne
    have hdvd_abs : (q : ℤ) ∣ |k1 - k2| := by
      rcases abs_choice (k1 - k2) with h | h <;> rw [h]
      · exact hdvd
      · exact dvd_neg.mpr hdvd
    have hle := Int.le_of_dvd (abs_pos.mpr hne') hdvd_abs
    omega
  have himg : (symFreqs q).image (fun k : ℤ => (k : ZMod q)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hcard, ZMod.card]
  rw [← himg, Finset.sum_image hinj]

private lemma sum_stdAddChar_orthog {q : ℕ} [NeZero q] (z : ZMod q) :
    ∑ y : ZMod q, ZMod.stdAddChar (y * z) = if z = 0 then (q : ℂ) else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [mul_zero, AddChar.map_zero_eq_one, ite_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hz]
    have hcomm : ∑ y : ZMod q, ZMod.stdAddChar (y * z) =
        ∑ y : ZMod q, ZMod.stdAddChar (z * y) :=
      Finset.sum_congr rfl fun y _ => by rw [mul_comm]
    rw [hcomm]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)

theorem fourier_inv_exp_identity {q : ℕ} [NeZero q] (hq : 1 ≤ q) (h : ℕ) {a : ℤ}
    (ha : Nat.Coprime a.natAbs q) (s : Finset ℕ) (w : ℕ → ℂ) :
    ∑ u ∈ s.filter (fun u => Nat.Coprime u q),
      w u * VoronoiDivisorProof.phase (-(h : ℝ) * (resInv q a u : ℝ) / (q : ℝ)) =
    (1 / (q : ℂ)) * ∑ k ∈ symFreqs q,
      KSum q k (-(h : ℤ) * a) *
        (∑ u ∈ s, w u * VoronoiDivisorProof.phase (-(k : ℝ) * (u : ℝ) / (q : ℝ))) := by
  have _ := ha
  have hKSum : ∀ k : ℤ,
      KSum q k (-(h : ℤ) * a) =
        ∑ x : (ZMod q)ˣ,
          ZMod.stdAddChar ((k : ZMod q) * (x : ZMod q)) *
            ZMod.stdAddChar (((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
    intro k
    unfold KSum
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [phase_div_eq_stdAddChar]
    have hcast :
        (((k * ((x : ZMod q).val : ℤ) +
            -(h : ℤ) * a * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℤ)) : ZMod q) =
          (k : ZMod q) * (x : ZMod q) +
            ((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, AddChar.map_add_eq_mul]
  have hphase_ku : ∀ (k : ℤ) (u : ℕ),
      VoronoiDivisorProof.phase (-(k : ℝ) * (u : ℝ) / (q : ℝ)) =
        ZMod.stdAddChar (-((k : ZMod q) * (u : ZMod q))) := by
    intro k u
    have harg : (-(k : ℝ) * (u : ℝ) / (q : ℝ)) = (((-(k * (u : ℤ)) : ℤ) : ℝ) / (q : ℝ)) := by
      push_cast; ring
    rw [harg, phase_div_eq_stdAddChar]
    congr 1
    push_cast; ring
  have hRHS :
      ∑ k ∈ symFreqs q,
        KSum q k (-(h : ℤ) * a) *
          (∑ u ∈ s, w u * VoronoiDivisorProof.phase (-(k : ℝ) * (u : ℝ) / (q : ℝ))) =
        ∑ u ∈ s, w u *
          ∑ x : (ZMod q)ˣ,
            ZMod.stdAddChar (((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) *
              (∑ k ∈ symFreqs q,
                ZMod.stdAddChar ((k : ZMod q) * ((x : ZMod q) - (u : ZMod q)))) := by
    simp_rw [hKSum, hphase_ku]
    calc ∑ k ∈ symFreqs q,
          (∑ x : (ZMod q)ˣ,
            ZMod.stdAddChar ((k : ZMod q) * (x : ZMod q)) *
              ZMod.stdAddChar (((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) *
            (∑ u ∈ s, w u * ZMod.stdAddChar (-((k : ZMod q) * (u : ZMod q))))
        = ∑ k ∈ symFreqs q, ∑ u ∈ s, ∑ x : (ZMod q)ˣ,
            w u * ZMod.stdAddChar (((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) *
              ZMod.stdAddChar ((k : ZMod q) * ((x : ZMod q) - (u : ZMod q))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
          have hmul :
              ZMod.stdAddChar ((k : ZMod q) * (x : ZMod q)) *
                ZMod.stdAddChar (-((k : ZMod q) * (u : ZMod q))) =
              ZMod.stdAddChar ((k : ZMod q) * ((x : ZMod q) - (u : ZMod q))) := by
            rw [← AddChar.map_add_eq_mul]
            congr 1; ring
          calc (ZMod.stdAddChar ((k : ZMod q) * (x : ZMod q)) *
                  ZMod.stdAddChar (((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) *
                (w u * ZMod.stdAddChar (-((k : ZMod q) * (u : ZMod q))))
              = w u * ZMod.stdAddChar (((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) *
                  (ZMod.stdAddChar ((k : ZMod q) * (x : ZMod q)) *
                    ZMod.stdAddChar (-((k : ZMod q) * (u : ZMod q)))) := by ring
            _ = _ := by rw [hmul]
      _ = ∑ u ∈ s, ∑ k ∈ symFreqs q, ∑ x : (ZMod q)ˣ,
            w u * ZMod.stdAddChar (((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) *
              ZMod.stdAddChar ((k : ZMod q) * ((x : ZMod q) - (u : ZMod q))) :=
          Finset.sum_comm
      _ = ∑ u ∈ s, w u *
            ∑ x : (ZMod q)ˣ,
              ZMod.stdAddChar (((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) *
                (∑ k ∈ symFreqs q,
                  ZMod.stdAddChar ((k : ZMod q) * ((x : ZMod q) - (u : ZMod q)))) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  rw [hRHS]
  have hinner : ∀ u : ℕ,
      ∑ x : (ZMod q)ˣ,
        ZMod.stdAddChar (((-(h : ℤ) * a : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) *
          (∑ k ∈ symFreqs q, ZMod.stdAddChar ((k : ZMod q) * ((x : ZMod q) - (u : ZMod q)))) =
        if Nat.Coprime u q then
          (q : ℂ) * VoronoiDivisorProof.phase (-(h : ℝ) * (resInv q a u : ℝ) / (q : ℝ))
        else 0 := by
    intro u
    have horth : ∀ x : (ZMod q)ˣ,
        ∑ k ∈ symFreqs q, ZMod.stdAddChar ((k : ZMod q) * ((x : ZMod q) - (u : ZMod q))) =
          if (x : ZMod q) = (u : ZMod q) then (q : ℂ) else 0 := by
      intro x
      rw [sum_symFreqs_eq_zmod hq (fun y => ZMod.stdAddChar (y * ((x : ZMod q) - (u : ZMod q)))),
        sum_stdAddChar_orthog]
      simp only [sub_eq_zero]
    simp_rw [horth]
    by_cases hcop : Nat.Coprime u q
    · rw [ite_eq_left hcop]
      have hu : IsUnit (u : ZMod q) := (ZMod.isUnit_iff_coprime u q).mpr hcop
      let x0 : (ZMod q)ˣ := hu.unit
      have hpred : ∀ x : (ZMod q)ˣ, ((x : ZMod q) = (u : ZMod q)) ↔ x = x0 := by
        intro x
        constructor
        · intro hx; apply Units.ext; rw [IsUnit.unit_spec, hx]
        · intro hx; rw [hx, IsUnit.unit_spec]
      simp_rw [hpred]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have harg : (-(h : ℝ) * (resInv q a u : ℝ) / (q : ℝ)) =
          (((-(h : ℤ) * (resInv q a u : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
        push_cast; ring
      rw [harg, phase_div_eq_stdAddChar, mul_comm]
      congr 2
      unfold resInv
      have hinv : ((x0⁻¹ : (ZMod q)ˣ) : ZMod q) = (u : ZMod q)⁻¹ := by
        rw [← zmod_unit_inv_eq x0, IsUnit.unit_spec]
      rw [hinv]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · rw [ite_eq_right hcop]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right, mul_zero]
      intro hx
      apply hcop
      rw [← ZMod.isUnit_iff_coprime, ← hx]
      exact x.isUnit
  simp_rw [hinner]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · field_simp [hq0]
  · ring

theorem norm_KSum_le_weil {q : ℕ} [NeZero q] (hq : 1 ≤ q) (k : ℤ) (h : ℕ) {a : ℤ}
    (ha : Nat.Coprime a.natAbs q) :
    ‖KSum q k (-(h : ℤ) * a)‖ ≤
      ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd h q : ℝ) * (q : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  have hqz : (q : ℤ) ≠ 0 := by omega
  let m : ℕ := (k % (q : ℤ)).toNat
  let n : ℕ := ((-(h : ℤ) * a) % (q : ℤ)).toNat
  have hm_cast : (m : ℤ) = k % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hqz)
  have hn_cast : (n : ℤ) = (-(h : ℤ) * a) % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (-(h : ℤ) * a) hqz)
  have hm_zmod : (m : ZMod q) = (k : ZMod q) := by
    have h1 : ((m : ℤ) : ZMod q) = (k : ZMod q) := by
      rw [hm_cast]
      exact ZMod.intCast_mod k q
    simpa only [Int.cast_natCast] using h1
  have hn_zmod : (n : ZMod q) = ((-(h : ℤ) * a : ℤ) : ZMod q) := by
    have h1 : ((n : ℤ) : ZMod q) = ((-(h : ℤ) * a : ℤ) : ZMod q) := by
      rw [hn_cast]
      exact ZMod.intCast_mod (-(h : ℤ) * a) q
    simpa only [Int.cast_natCast] using h1
  have hweil := Conjectures.SieveParity.KloostermanGeneralWeilBound q m n hq
  dsimp only at hweil
  rw [dite_eq_right hq0] at hweil
  have hKSum_eq :
      KSum q k (-(h : ℤ) * a) =
        ∑ x : (ZMod q)ˣ,
          Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
            (((m * (x : ZMod q).val + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) /
              (q : ℂ))) := by
    unfold KSum
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [phase_div_eq_stdAddChar]
    have hrhs :
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
          (((m * (x : ZMod q).val + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ))) =
        ZMod.stdAddChar
          (((m * (x : ZMod q).val + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) : ZMod q) := by
      rw [ZMod.stdAddChar_coe]
      push_cast
      rw [mul_div_assoc]
    rw [hrhs]
    congr 1
    push_cast
    rw [hm_zmod, hn_zmod]
    push_cast
    rfl
  rw [← hKSum_eq] at hweil
  have hgcd_le : Nat.gcd (Nat.gcd m n) q ≤ Nat.gcd h q := by
    set d := Nat.gcd (Nat.gcd m n) q
    have hdq : d ∣ q := Nat.gcd_dvd_right _ _
    have hdn : d ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hq_dvd_sub : (q : ℤ) ∣ (-(h : ℤ) * a) - (n : ℤ) := by
      rw [hn_cast]
      have hdiv := Int.mul_ediv_add_emod (-(h : ℤ) * a) (q : ℤ)
      exact ⟨(-(h : ℤ) * a) / (q : ℤ), by linarith⟩
    have hd_dvd_q : (d : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hdq
    have hd_dvd_n : (d : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hdn
    have hd_dvd_ha : (d : ℤ) ∣ -(h : ℤ) * a := by
      have h1 := hd_dvd_q.trans hq_dvd_sub
      have h2 := dvd_add h1 hd_dvd_n
      rwa [sub_add_cancel] at h2
    have hd_dvd_nat : d ∣ h * a.natAbs := by
      have h1 : (d : ℤ) ∣ (h : ℤ) * a := by
        have hneg : (d : ℤ) ∣ -((h : ℤ) * a) := by simpa only [neg_mul] using hd_dvd_ha
        exact dvd_neg.mp hneg
      have h2 := Int.natCast_dvd.mp h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
    have hd_cop : Nat.Coprime d a.natAbs := ha.symm.coprime_dvd_left hdq
    have hdh : d ∣ h := hd_cop.dvd_of_dvd_mul_right hd_dvd_nat
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right h (by omega)) (Nat.dvd_gcd hdh hdq)
  refine hweil.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgcd_le) (Nat.cast_nonneg q)

end
end DivisorApSelbergHooley
