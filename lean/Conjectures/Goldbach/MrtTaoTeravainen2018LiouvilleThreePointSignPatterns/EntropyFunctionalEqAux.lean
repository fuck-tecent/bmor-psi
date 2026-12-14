import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEqEntropy

/-!
# Analytic Auxiliary Lemmas for Tao-Teravainen (2018)

Self-contained elementary analytic tools (pure Mathlib plus EntropyFunctionalEqEntropy, no Main):
- Coprime interval counting on (u, v] and (M, 2M],
- Elementary Turan-Kubilius L1 variance bound on coprime dyadic blocks,
- Discrete Abel summation on (M₁, M₂] for non-increasing weights.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section
/-! ### Section 4: Coprime interval counting, elementary Turan-Kubilius, and Abel summation -/

private lemma card_Ioc_period_coprime (W u : ℕ) (hW : 1 ≤ W) :
    ((Finset.Ioc u (u + W)).filter (fun k => Nat.Coprime k W)).card = Nat.totient W := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun k _ => k % W) ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hcop⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k (by omega)), ?_⟩
    unfold Nat.Coprime at hcop ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  · intro a ha b hb heq
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1 with ⟨ha1, ha2⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1 with ⟨hb1, hb2⟩
    have hdvd : W ∣ Int.natAbs ((a : ℤ) - (b : ℤ)) := by
      have hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (W : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast heq
      exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hmod.symm)
    have hlt : Int.natAbs ((a : ℤ) - (b : ℤ)) < W := by omega
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrW, hcop⟩
    have hrlt : r < W := Finset.mem_range.mp hrW
    let t : ℕ := (r + W - (u + 1) % W) % W
    have ht_lt : t < W := Nat.mod_lt _ (by omega)
    let k : ℕ := u + 1 + t
    have hk_mod : k % W = r := by
      have hu : (u + 1) % W < W := Nat.mod_lt (u + 1) (by omega)
      dsimp [k, t]
      rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
      have h3 : (u + 1) % W + (r + W - (u + 1) % W) = r + W := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by dsimp [k]; omega, by dsimp [k]; omega⟩, ?_⟩, hk_mod⟩
    unfold Nat.Coprime at hcop ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec, hk_mod, Nat.gcd_comm]
    exact hcop

/-- Number of integers in `(u, v]` coprime to `W` is `(φ(W)/W) * (v - u) ± W`. -/
lemma card_Ioc_coprime_approx (W : ℕ) (hW : 1 ≤ W) (u v : ℕ) (huv : u ≤ v) :
    |(((Finset.Ioc u v).filter (fun k => Nat.Coprime k W)).card : ℝ) -
      ((Nat.totient W : ℝ) / (W : ℝ)) * ((v - u : ℕ) : ℝ)| ≤ (W : ℝ) := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hφle : (Nat.totient W : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  set q : ℕ := (v - u) / W
  set r : ℕ := (v - u) % W
  have hr_lt : r < W := Nat.mod_lt (v - u) (by omega)
  have hv_eq : v = u + q * W + r := by
    have hdm : W * q + r = v - u := Nat.div_add_mod (v - u) W
    have : q * W + r = v - u := by linarith [Nat.mul_comm W q]
    omega
  have hfull : ∀ m : ℕ, ((Finset.Ioc u (u + m * W)).filter (fun k => Nat.Coprime k W)).card =
      m * Nat.totient W := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hu : Finset.Ioc u (u + (j + 1) * W) =
          Finset.Ioc u (u + j * W) ∪ Finset.Ioc (u + j * W) (u + j * W + W) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]
        have hstep : u + (j + 1) * W = u + j * W + W := by ring
        omega
      have hd : Disjoint (Finset.Ioc u (u + j * W)) (Finset.Ioc (u + j * W) (u + j * W + W)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hu, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hd), ih, card_Ioc_period_coprime W (u + j * W) hW]
      ring
  have hsplit : Finset.Ioc u v = Finset.Ioc u (u + q * W) ∪ Finset.Ioc (u + q * W) v := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc u (u + q * W)) (Finset.Ioc (u + q * W) v) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj), hfull q]
  set tail : ℕ := ((Finset.Ioc (u + q * W) v).filter (fun k => Nat.Coprime k W)).card
  have htail_le : (tail : ℝ) ≤ (r : ℝ) := by
    have h1 : tail ≤ (Finset.Ioc (u + q * W) v).card := Finset.card_filter_le _ _
    have h2 : (Finset.Ioc (u + q * W) v).card = r := by rw [Nat.card_Ioc]; omega
    exact_mod_cast (h2 ▸ h1)
  have hdiff_eq :
      (((q * Nat.totient W + tail : ℕ) : ℝ) - ((Nat.totient W : ℝ) / (W : ℝ)) * ((v - u : ℕ) : ℝ)) =
        (tail : ℝ) - ((Nat.totient W : ℝ) / (W : ℝ)) * (r : ℝ) := by
    have hvu : ((v - u : ℕ) : ℝ) = (q : ℝ) * (W : ℝ) + (r : ℝ) := by
      exact_mod_cast (by omega : v - u = q * W + r)
    rw [hvu]; push_cast; field_simp [hWpos.ne']; ring
  rw [hdiff_eq]
  have hr_leW : (r : ℝ) ≤ (W : ℝ) := by exact_mod_cast hr_lt.le
  have hterm_nn : 0 ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * (r : ℝ) := by positivity
  have hterm_le : ((Nat.totient W : ℝ) / (W : ℝ)) * (r : ℝ) ≤ (r : ℝ) := by
    have h1 : (Nat.totient W : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hWpos).mpr hφle
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) tail], by linarith⟩

/-- Count of integers in `(M, 2M]` coprime to `W` and divisible by `d` (with `gcd(d, W) = 1`). -/
lemma card_Ioc_coprime_dvd_approx (W d M : ℕ) (hW : 1 ≤ W) (hd : 1 ≤ d) (hcop : Nat.Coprime d W) :
    |(((Finset.Ioc M (2 * M)).filter (fun a => Nat.Coprime a W ∧ d ∣ a)).card : ℝ) -
      ((Nat.totient W : ℝ) / (W : ℝ)) * ((M : ℝ) / (d : ℝ))| ≤ (W : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hbij :
      ((Finset.Ioc M (2 * M)).filter (fun a => Nat.Coprime a W ∧ d ∣ a)).card =
        ((Finset.Ioc (M / d) ((2 * M) / d)).filter (fun k => Nat.Coprime k W)).card := by
    symm
    refine Finset.card_bij (fun k _ => d * k) ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hI, hkcop⟩
      rcases Finset.mem_Ioc.mp hI with ⟨hlo, hhi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ⟨hcop.mul_left hkcop, ⟨k, rfl⟩⟩⟩
      · have h1 := Nat.lt_div_mul_add (a := M) (by omega : 0 < d)
        have h2 : M / d + 1 ≤ k := by omega
        nlinarith [Nat.mul_le_mul_left d h2]
      · exact (Nat.mul_le_mul_left d hhi).trans (Nat.mul_div_le (2 * M) d)
    · intro k1 _ k2 _ heq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) heq
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hI, hacop, ⟨k, rfl⟩⟩
      rcases Finset.mem_Ioc.mp hI with ⟨hlo, hhi⟩
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
      · by_contra hle; push Not at hle
        have := (Nat.mul_le_mul_left d hle).trans (Nat.mul_div_le M d); omega
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith)
      · exact (Nat.coprime_mul_iff_left.mp hacop).2
  rw [hbij]
  have hdiv_le : M / d ≤ (2 * M) / d := Nat.div_le_div_right (by omega)
  have happrox := card_Ioc_coprime_approx W hW (M / d) ((2 * M) / d) hdiv_le
  have hlen : |((((2 * M) / d - M / d : ℕ) : ℝ)) - (M : ℝ) / (d : ℝ)| ≤ 1 := by
    have h1 : (M / d : ℕ) * d ≤ M := Nat.div_mul_le_self M d
    have h2 : M < (M / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := M) (by omega : 0 < d); linarith
    have h3 : ((2 * M) / d : ℕ) * d ≤ 2 * M := Nat.div_mul_le_self (2 * M) d
    have h4 : 2 * M < ((2 * M) / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := 2 * M) (by omega : 0 < d); linarith
    have hcast : (((2 * M) / d - M / d : ℕ) : ℝ) = (((2 * M) / d : ℕ) : ℝ) - ((M / d : ℕ) : ℝ) :=
      Nat.cast_sub hdiv_le
    rw [hcast, abs_le]
    have h1R : ((M / d : ℕ) : ℝ) * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
    have h2R : (M : ℝ) < (((M / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h2
    have h3R : (((2 * M) / d : ℕ) : ℝ) * (d : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h3
    have h4R : 2 * (M : ℝ) < ((((2 * M) / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h4
    constructor
    · have hlo : (M : ℝ) / (d : ℝ) ≤ (((2 * M) / d : ℕ) : ℝ) - ((M / d : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hd_pos]; nlinarith
      linarith
    · have hhi : (((2 * M) / d : ℕ) : ℝ) - ((M / d : ℕ) : ℝ) - 1 ≤ (M : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]; nlinarith
      linarith
  have hφ_le1 : (Nat.totient W : ℝ) / (W : ℝ) ≤ 1 :=
    (div_le_one hW_pos).mpr (by exact_mod_cast Nat.totient_le W)
  have h2 :
      |((Nat.totient W : ℝ) / (W : ℝ)) * (((2 * M) / d - M / d : ℕ) : ℝ) -
        ((Nat.totient W : ℝ) / (W : ℝ)) * ((M : ℝ) / (d : ℝ))| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Nat.totient W : ℝ) / (W : ℝ))]
    nlinarith [abs_nonneg ((((2 * M) / d - M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ))]
  have htri := abs_sub_le
    (((Finset.Ioc (M / d) ((2 * M) / d)).filter (fun k => Nat.Coprime k W)).card : ℝ)
    (((Nat.totient W : ℝ) / (W : ℝ)) * (((2 * M) / d - M / d : ℕ) : ℝ))
    (((Nat.totient W : ℝ) / (W : ℝ)) * ((M : ℝ) / (d : ℝ)))
  linarith

/-- Elementary Turan-Kubilius L1 bound on `(M, 2M]` restricted to integers coprime to `W`. -/
lemma turan_kubilius_dyadic_L1 (W M : ℕ) (hW : 1 ≤ W) (hM : 1 ≤ M)
    (Q : Finset ℕ) (hQp : ∀ p ∈ Q, p.Prime) (hQcop : ∀ p ∈ Q, Nat.Coprime p W) :
    let S := ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
    let ω : ℕ → ℝ := fun a => ∑ p ∈ Q, if p ∣ a then (1 : ℝ) else 0
    let I := (Finset.Ioc M (2 * M)).filter (fun a => Nat.Coprime a W)
    ((W : ℝ) / ((Nat.totient W : ℝ) * (M : ℝ))) * ∑ a ∈ I, |ω a - S| ≤
      Real.sqrt ((1 + ((W : ℝ) * ((W : ℝ) + 1)) / ((Nat.totient W : ℝ) * (M : ℝ))) *
        (S + (5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + S) ^ 2) /
          ((Nat.totient W : ℝ) * (M : ℝ)))) := by
  intro S ω I
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hφ_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  let dens : ℝ := (Nat.totient W : ℝ) / (W : ℝ)
  have hdens_pos : 0 < dens := by positivity
  let C : ℕ → ℝ := fun d => ((I.filter (fun a => d ∣ a)).card : ℝ)
  have hC_eq : ∀ d : ℕ, C d =
      (((Finset.Ioc M (2 * M)).filter (fun a => Nat.Coprime a W ∧ d ∣ a)).card : ℝ) := fun d => by
    dsimp [C, I]; congr 2; ext a; simp [Finset.mem_filter, and_assoc]
  have hC1_eq : C 1 = (I.card : ℝ) := by
    dsimp [C]; congr 2; ext a; simp
  have hC_approx : ∀ d : ℕ, 1 ≤ d → Nat.Coprime d W →
      |C d - dens * ((M : ℝ) / (d : ℝ))| ≤ (W : ℝ) + 1 := fun d hd hc => by
    rw [hC_eq d]; exact card_Ioc_coprime_dvd_approx W d M hW hd hc
  have hsum1 : ∑ a ∈ I, ω a = ∑ p ∈ Q, C p := by
    dsimp [ω, C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum2 : ∑ a ∈ I, (ω a) ^ 2 =
      (∑ p ∈ Q, C p) + ∑ p ∈ Q, ∑ q ∈ Q.erase p, C (p * q) := by
    have hpt : ∀ a ∈ I, (ω a) ^ 2 =
        (∑ p ∈ Q, if p ∣ a then (1 : ℝ) else 0) +
        ∑ p ∈ Q, ∑ q ∈ Q.erase p, if p * q ∣ a then (1 : ℝ) else 0 := by
      intro a _
      dsimp [ω]
      rw [sq, Finset.sum_mul]
      have h1 : ∀ p ∈ Q,
          (if p ∣ a then (1 : ℝ) else 0) * (∑ q ∈ Q, if q ∣ a then (1 : ℝ) else 0) =
          (if p ∣ a then (1 : ℝ) else 0) +
          ∑ q ∈ Q.erase p, if p * q ∣ a then (1 : ℝ) else 0 := by
        intro p hp
        rw [Finset.mul_sum, ← Finset.add_sum_erase Q _ hp]
        congr 1
        · split_ifs <;> ring
        · refine Finset.sum_congr rfl fun q hq => ?_
          have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
          have hcop_pq : Nat.Coprime p q :=
            (Nat.coprime_primes (hQp p hp) (hQp q (Finset.mem_of_mem_erase hq))).mpr hne
          have hiff : p * q ∣ a ↔ p ∣ a ∧ q ∣ a :=
            ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
              fun ⟨h1, h2⟩ => hcop_pq.mul_dvd_of_dvd_of_dvd h1 h2⟩
          by_cases hp1 : p ∣ a <;> by_cases hq1 : q ∣ a
          · rw [ite_eq_left hp1, ite_eq_left hq1, ite_eq_left (hiff.mpr ⟨hp1, hq1⟩), mul_one]
          · rw [ite_eq_left hp1, ite_eq_right hq1, ite_eq_right (fun h => hq1 (hiff.mp h).2), mul_zero]
          · rw [ite_eq_right hp1, ite_eq_left hq1, ite_eq_right (fun h => hp1 (hiff.mp h).1), zero_mul]
          · rw [ite_eq_right hp1, ite_eq_right hq1, ite_eq_right (fun h => hp1 (hiff.mp h).1), zero_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [C]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [C]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hvar_eq : ∑ a ∈ I, (ω a - S) ^ 2 =
      (∑ p ∈ Q, C p) + (∑ p ∈ Q, ∑ q ∈ Q.erase p, C (p * q)) -
      2 * S * (∑ p ∈ Q, C p) + S ^ 2 * C 1 := by
    have h1 : ∑ a ∈ I, (ω a - S) ^ 2 =
        (∑ a ∈ I, (ω a) ^ 2) - 2 * S * (∑ a ∈ I, ω a) + S ^ 2 * (I.card : ℝ) := by
      have hexp : ∀ a ∈ I, (ω a - S) ^ 2 = (ω a) ^ 2 - 2 * S * ω a + S ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (I.card : ℝ)]
    rw [h1, hsum2, hsum1, hC1_eq]
  have hCp_up : ∑ p ∈ Q, C p ≤ dens * (M : ℝ) * S + (Q.card : ℝ) * ((W : ℝ) + 1) := by
    calc
      ∑ p ∈ Q, C p ≤ ∑ p ∈ Q, (dens * ((M : ℝ) / (p : ℝ)) + ((W : ℝ) + 1)) :=
        Finset.sum_le_sum fun p hp => by
          have := (abs_le.mp (hC_approx p (hQp p hp).pos (hQcop p hp))).2; linarith
      _ = dens * (M : ℝ) * S + (Q.card : ℝ) * ((W : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1; dsimp [S]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
  have hCp_lo : dens * (M : ℝ) * S - (Q.card : ℝ) * ((W : ℝ) + 1) ≤ ∑ p ∈ Q, C p := by
    calc
      dens * (M : ℝ) * S - (Q.card : ℝ) * ((W : ℝ) + 1)
        = ∑ p ∈ Q, (dens * ((M : ℝ) / (p : ℝ)) - ((W : ℝ) + 1)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1; dsimp [S]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ Q, C p := Finset.sum_le_sum fun p hp => by
          have := (abs_le.mp (hC_approx p (hQp p hp).pos (hQcop p hp))).1; linarith
  have hCpq_up : ∑ p ∈ Q, ∑ q ∈ Q.erase p, C (p * q) ≤
      dens * (M : ℝ) * S ^ 2 + (Q.card : ℝ) ^ 2 * ((W : ℝ) + 1) := by
    have hinner : ∀ p ∈ Q, ∑ q ∈ Q.erase p, C (p * q) ≤
        dens * (M : ℝ) * ((1 : ℝ) / (p : ℝ) * S) + (Q.card : ℝ) * ((W : ℝ) + 1) := by
      intro p hp
      calc
        ∑ q ∈ Q.erase p, C (p * q)
          ≤ ∑ q ∈ Q.erase p, (dens * ((M : ℝ) / ((p * q : ℕ) : ℝ)) + ((W : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqQ : q ∈ Q := Finset.mem_of_mem_erase hq
            have h1 := (abs_le.mp (hC_approx (p * q) (Nat.mul_pos (hQp p hp).pos (hQp q hqQ).pos)
              ((hQcop p hp).mul_left (hQcop q hqQ)))).2
            linarith
        _ ≤ ∑ q ∈ Q, (dens * ((M : ℝ) / ((p * q : ℕ) : ℝ)) + ((W : ℝ) + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Q) (fun _ _ _ => by positivity)
        _ = dens * (M : ℝ) * ((1 : ℝ) / (p : ℝ) * S) + (Q.card : ℝ) * ((W : ℝ) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            congr 1; dsimp [S]; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by push_cast; ring
    calc
      ∑ p ∈ Q, ∑ q ∈ Q.erase p, C (p * q)
        ≤ ∑ p ∈ Q, (dens * (M : ℝ) * ((1 : ℝ) / (p : ℝ) * S) + (Q.card : ℝ) * ((W : ℝ) + 1)) :=
          Finset.sum_le_sum hinner
      _ = dens * (M : ℝ) * S ^ 2 + (Q.card : ℝ) ^ 2 * ((W : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          refine congrArg₂ (· + ·) ?_ (by ring)
          rw [sq, ← Finset.mul_sum]; dsimp [S]; rw [Finset.sum_mul]
  have hC1_up : C 1 ≤ dens * (M : ℝ) + ((W : ℝ) + 1) := by
    have := (abs_le.mp (hC_approx 1 le_rfl (Nat.coprime_one_left W))).2
    simp only [Nat.cast_one, div_one] at this; linarith
  have hvar_up :
      ∑ a ∈ I, (ω a - S) ^ 2 ≤
        dens * (M : ℝ) * S + 5 * ((W : ℝ) + 1) * ((Q.card : ℝ) + S) ^ 2 := by
    rw [hvar_eq]
    have hmul_S : 2 * S * (dens * (M : ℝ) * S - (Q.card : ℝ) * ((W : ℝ) + 1)) ≤
        2 * S * ∑ p ∈ Q, C p :=
      mul_le_mul_of_nonneg_left hCp_lo (by positivity)
    have hmul_S2 : S ^ 2 * C 1 ≤ S ^ 2 * (dens * (M : ℝ) + ((W : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hC1_up (sq_nonneg S)
    have hpoly :
        (Q.card : ℝ) * ((W : ℝ) + 1) + (Q.card : ℝ) ^ 2 * ((W : ℝ) + 1) +
        2 * S * ((Q.card : ℝ) * ((W : ℝ) + 1)) + S ^ 2 * ((W : ℝ) + 1) ≤
        5 * ((W : ℝ) + 1) * ((Q.card : ℝ) + S) ^ 2 := by
      have hQle : (Q.card : ℝ) ≤ (Q.card : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos Q.card with h0 | hpos
        · simp [h0]
        · have h1 : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hpos
          nlinarith
      nlinarith [hQle, hS_nn, Nat.cast_nonneg (α := ℝ) Q.card, hW_pos]
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun a => |ω a - S|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hscale : ((W : ℝ) / ((Nat.totient W : ℝ) * (M : ℝ))) = (dens * (M : ℝ))⁻¹ := by
    dsimp [dens]; field_simp [hW_pos.ne', hφ_pos.ne', hM_pos.ne']
  rw [hscale]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow]
  have hdm_pos : 0 < dens * (M : ℝ) := by positivity
  have hcard_le : (I.card : ℝ) / (dens * (M : ℝ)) ≤
      1 + ((W : ℝ) * ((W : ℝ) + 1)) / ((Nat.totient W : ℝ) * (M : ℝ)) := by
    rw [← hC1_eq]
    have h1 : C 1 / (dens * (M : ℝ)) ≤ (dens * (M : ℝ) + ((W : ℝ) + 1)) / (dens * (M : ℝ)) :=
      div_le_div_of_nonneg_right hC1_up hdm_pos.le
    have h2 : (dens * (M : ℝ) + ((W : ℝ) + 1)) / (dens * (M : ℝ)) =
        1 + ((W : ℝ) * ((W : ℝ) + 1)) / ((Nat.totient W : ℝ) * (M : ℝ)) := by
      dsimp [dens]; field_simp [hW_pos.ne', hφ_pos.ne', hM_pos.ne']
    linarith
  have hvar_div : (∑ a ∈ I, (ω a - S) ^ 2) / (dens * (M : ℝ)) ≤
      S + (5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + S) ^ 2) /
        ((Nat.totient W : ℝ) * (M : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hvar_up hdm_pos.le
    have h2 : (dens * (M : ℝ) * S + 5 * ((W : ℝ) + 1) * ((Q.card : ℝ) + S) ^ 2) / (dens * (M : ℝ)) =
        S + (5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + S) ^ 2) /
          ((Nat.totient W : ℝ) * (M : ℝ)) := by
      dsimp [dens]; field_simp [hW_pos.ne', hφ_pos.ne', hM_pos.ne']
    linarith
  calc
    ((dens * (M : ℝ))⁻¹) ^ 2 * (∑ a ∈ I, |ω a - S|) ^ 2
      ≤ ((dens * (M : ℝ))⁻¹) ^ 2 * ((I.card : ℝ) * ∑ a ∈ I, (ω a - S) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((I.card : ℝ) / (dens * (M : ℝ))) * ((∑ a ∈ I, (ω a - S) ^ 2) / (dens * (M : ℝ))) := by
        field_simp [hdm_pos.ne']
    _ ≤ (1 + ((W : ℝ) * ((W : ℝ) + 1)) / ((Nat.totient W : ℝ) * (M : ℝ))) *
        (S + (5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + S) ^ 2) /
          ((Nat.totient W : ℝ) * (M : ℝ))) :=
        mul_le_mul hcard_le hvar_div
          (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hdm_pos.le) (by positivity)

/-- Discrete Abel summation bound on `(M₁, M₂]` for non-increasing positive weights `u`. -/
lemma abel_summation_Ioc {M₁ M₂ : ℕ} (hM : M₁ < M₂) (g h u : ℕ → ℝ)
    (hu_nn : ∀ k ∈ Finset.Ioc M₁ M₂, 0 ≤ u k)
    (hu_anti : ∀ k, M₁ < k → k < M₂ → u (k + 1) ≤ u k)
    {η : ℝ} (hη : 0 ≤ η)
    (hpart : ∀ k ∈ Finset.Icc M₁ M₂, |∑ a ∈ Finset.Icc 1 k, (g a - h a)| ≤ η * (k : ℝ)) :
    |∑ a ∈ Finset.Ioc M₁ M₂, (g a - h a) * u a| ≤
      η * (u M₂ + (2 * (M₁ : ℝ) + 1) * u (M₁ + 1) + ∑ k ∈ Finset.Ioc M₁ M₂, u k) := by
  let S : ℕ → ℝ := fun k => ∑ a ∈ Finset.Icc 1 k, (g a - h a)
  have hS_step : ∀ k : ℕ, 1 ≤ k → g k - h k = S k - S (k - 1) := by
    intro k hk
    dsimp [S]
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hsbp :
      ∑ a ∈ Finset.Ioc M₁ M₂, (g a - h a) * u a =
        S M₂ * u M₂ - S M₁ * u (M₁ + 1) +
        ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), S k * (u k - u (k + 1)) := by
    have hrew : ∑ a ∈ Finset.Ioc M₁ M₂, (g a - h a) * u a =
        (∑ a ∈ Finset.Ioc M₁ M₂, S a * u a) - ∑ a ∈ Finset.Ioc M₁ M₂, S (a - 1) * u a := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hS_step a (by have := (Finset.mem_Ioc.mp ha).1; omega), sub_mul]
    have h1 : ∑ a ∈ Finset.Ioc M₁ M₂, S a * u a =
        (∑ k ∈ Finset.Ioc M₁ (M₂ - 1), S k * u k) + S M₂ * u M₂ := by
      have hu : Finset.Ioc M₁ M₂ = insert M₂ (Finset.Ioc M₁ (M₂ - 1)) := by
        ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), add_comm]
    have h2 : ∑ a ∈ Finset.Ioc M₁ M₂, S (a - 1) * u a =
        S M₁ * u (M₁ + 1) + ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), S k * u (k + 1) := by
      have hu : Finset.Ioc M₁ M₂ = insert (M₁ + 1) (Finset.Ioc (M₁ + 1) M₂) := by
        ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), Nat.add_sub_cancel]
      congr 1
      symm
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rcases Finset.mem_Ioc.mp hk with ⟨a, b⟩; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨a, b⟩
        exact ⟨m - 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k _; simp
    rw [hrew, h1, h2]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have htel :
      (M₂ : ℝ) * u M₂ + (M₁ : ℝ) * u (M₁ + 1) +
        ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * (u k - u (k + 1)) ≤
      u M₂ + (2 * (M₁ : ℝ) + 1) * u (M₁ + 1) + ∑ k ∈ Finset.Ioc (M₁ + 1) (M₂ - 1), u k := by
    have hsub : ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * (u k - u (k + 1)) =
        (∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * u k) -
        ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * u (k + 1) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    rcases eq_or_lt_of_le (show M₁ + 1 ≤ M₂ by omega) with heq | hlt
    · have hemp1 : Finset.Ioc M₁ (M₂ - 1) = ∅ := by
        ext a; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      have hemp2 : Finset.Ioc (M₁ + 1) (M₂ - 1) = ∅ := by
        ext a; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      have huM2 : 0 ≤ u M₂ := hu_nn M₂ (Finset.mem_Ioc.mpr ⟨hM, le_rfl⟩)
      rw [hemp1, hemp2]
      rw [← heq] at huM2 ⊢
      simp only [Finset.sum_empty, sub_self, add_zero]
      push_cast; linarith
    · have hA : ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * u k =
          ((M₁ + 1 : ℕ) : ℝ) * u (M₁ + 1) + ∑ k ∈ Finset.Ioc (M₁ + 1) (M₂ - 1), (k : ℝ) * u k := by
        have hu : Finset.Ioc M₁ (M₂ - 1) = insert (M₁ + 1) (Finset.Ioc (M₁ + 1) (M₂ - 1)) := by
          ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hu, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
      have hB : ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * u (k + 1) =
          (∑ k ∈ Finset.Ioc (M₁ + 1) (M₂ - 1), ((k : ℝ) - 1) * u k) +
          ((M₂ : ℝ) - 1) * u M₂ := by
        have hshift : ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * u (k + 1) =
            ∑ j ∈ Finset.Ioc (M₁ + 1) M₂, ((j : ℝ) - 1) * u j := by
          refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; rcases Finset.mem_Ioc.mp hk with ⟨a, b⟩; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          · intro a _ b _ hab; dsimp only at hab; omega
          · intro j hj; rcases Finset.mem_Ioc.mp hj with ⟨a, b⟩
            exact ⟨j - 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          · intro k _; push_cast; ring
        rw [hshift]
        have hu : Finset.Ioc (M₁ + 1) M₂ = insert M₂ (Finset.Ioc (M₁ + 1) (M₂ - 1)) := by
          ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hu, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), add_comm]
      rw [hA, hB]
      have hdiff :
          (∑ k ∈ Finset.Ioc (M₁ + 1) (M₂ - 1), (k : ℝ) * u k) -
          (∑ k ∈ Finset.Ioc (M₁ + 1) (M₂ - 1), ((k : ℝ) - 1) * u k) =
          ∑ k ∈ Finset.Ioc (M₁ + 1) (M₂ - 1), u k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      push_cast; linarith
  have hsub_u : ∑ k ∈ Finset.Ioc (M₁ + 1) (M₂ - 1), u k ≤ ∑ k ∈ Finset.Ioc M₁ M₂, u k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => by rcases Finset.mem_Ioc.mp hk with ⟨a, b⟩; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      (fun k hk _ => hu_nn k hk)
  rw [hsbp]
  have h1 : |S M₂ * u M₂| ≤ η * ((M₂ : ℝ) * u M₂) := by
    rw [abs_mul, abs_of_nonneg (hu_nn M₂ (Finset.mem_Ioc.mpr ⟨hM, le_rfl⟩))]
    have := hpart M₂ (Finset.mem_Icc.mpr ⟨hM.le, le_rfl⟩)
    nlinarith [hu_nn M₂ (Finset.mem_Ioc.mpr ⟨hM, le_rfl⟩)]
  have h2 : |S M₁ * u (M₁ + 1)| ≤ η * ((M₁ : ℝ) * u (M₁ + 1)) := by
    rw [abs_mul, abs_of_nonneg (hu_nn (M₁ + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))]
    have := hpart M₁ (Finset.mem_Icc.mpr ⟨le_rfl, hM.le⟩)
    nlinarith [hu_nn (M₁ + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)]
  have h3 : |∑ k ∈ Finset.Ioc M₁ (M₂ - 1), S k * (u k - u (k + 1))| ≤
      η * ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * (u k - u (k + 1)) := by
    calc
      |∑ k ∈ Finset.Ioc M₁ (M₂ - 1), S k * (u k - u (k + 1))|
        ≤ ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), |S k * (u k - u (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), η * ((k : ℝ) * (u k - u (k + 1))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk2⟩
          have hdu : 0 ≤ u k - u (k + 1) := sub_nonneg.mpr (hu_anti k hk1 (by omega))
          rw [abs_mul, abs_of_nonneg hdu]
          have hSk := hpart k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          nlinarith [hdu]
      _ = η * ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * (u k - u (k + 1)) := by rw [← Finset.mul_sum]
  have htri1 := abs_add_le (S M₂ * u M₂ - S M₁ * u (M₁ + 1))
    (∑ k ∈ Finset.Ioc M₁ (M₂ - 1), S k * (u k - u (k + 1)))
  have htri2 := abs_sub (S M₂ * u M₂) (S M₁ * u (M₁ + 1))
  have hcomb :
      η * ((M₂ : ℝ) * u M₂) + η * ((M₁ : ℝ) * u (M₁ + 1)) +
        η * ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * (u k - u (k + 1)) ≤
      η * (u M₂ + (2 * (M₁ : ℝ) + 1) * u (M₁ + 1) + ∑ k ∈ Finset.Ioc M₁ M₂, u k) := by
    have hfac :
        η * ((M₂ : ℝ) * u M₂) + η * ((M₁ : ℝ) * u (M₁ + 1)) +
          η * ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * (u k - u (k + 1)) =
        η * ((M₂ : ℝ) * u M₂ + (M₁ : ℝ) * u (M₁ + 1) +
          ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), (k : ℝ) * (u k - u (k + 1))) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (by linarith) hη
  linarith

end

end MrtTt2018
