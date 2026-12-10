import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P074
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P089
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P079
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P090
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P083
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P041

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Final.
Source SHA256 9a7e5dbe44ab06abb0d328a457b9ecea18bb3ae7788196be3bb561d70faf90da; Git blob abc9b9d9d6b4a12e76d1ef858b222052648678fd.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Proposition 7.1 from the three remaining blocks (KSH)

Everything except Prop33h (major arcs), Prop34h (minor arcs) and the Type I part is proved;
this theorem composes the chain
Square(ς) + Prop33h + Prop34h ⇒ Thm 2.3(ς) ⇒ (Perron) Cor 6.2(ς) ⇒ blockII(ς) ⇒ Type II part,
and the Vaughan identity, the left side, the trivial case and the Type I part.
-/

namespace KcShiftP71

theorem prop71_final (h33 : KcShiftTII.Prop33hStmt) (h34 : KcShiftTII.Prop34hStmt)
    (hI : TypeIPartStmt) : (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
      let F := E + 4 * C - 2 * ζ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3);
      ∀ A : ℝ, 0 < A →
      ∀ N : ℤ, N ≠ 0 → Even N →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) :=
  prop71_of_blocks vaughanRough lhs
    (typeIIPart_of_blockII
      (KcShiftTII.cor62Sigma_to_blockIISigma
        (KcShiftTII.F.perronSigma
          (KcShiftTII.HA.thm23hSigma_assemble KcShiftTII.HA.squareSigma h33 h34))))
    hI trivialCase

end KcShiftP71

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem32.
Source SHA256 3e54c0ab24b4c301b450f4c1f72456621ecdc85546b2c185cdfd03964fef0bd5; Git blob e71f437c44edf796dc5c1efe12ada3d9abcc68e1.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-! Block H-A: Lemma 3.2 (common marks) of the fixed-shift paper (owner KSA). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

lemma sum_inv_sq_Ioc_le (K : ℕ) (hK : 1 ≤ K) (M : ℕ) :
    ∑ n ∈ Finset.Ioc K M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have key : ∀ M, K ≤ M →
      ∑ n ∈ Finset.Ioc K M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp [Finset.Ioc_self]
    | succ M hKM ih =>
      rw [Finset.sum_Ioc_succ_top hKM]
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have h : (1 : ℝ) / (((M + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hM0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  by_cases hKM : K ≤ M
  · have := key M hKM
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- The number of pairs in `S` with a common prime factor, all prime factors exceeding `Q`. -/
lemma noncop_pairs_le (S : Finset ℕ) (Y : ℕ) (Q : ℝ) (hQ : 1 ≤ Q)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ a ≤ 4 * Y)
    (hprime : ∀ a ∈ S, ∀ p, p.Prime → p ∣ a → Q < p) :
    (∑ a ∈ S, ((S.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ)) ≤ 32 * (Y : ℝ) ^ 2 / Q := by
  classical
  set P := (Finset.Icc 1 (4 * Y)).filter (fun p : ℕ => p.Prime ∧ Q < (p : ℝ)) with hP
  have h1 : ∀ a ∈ S, ((S.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ) ≤
      ∑ b ∈ S, ∑ p ∈ P, (if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0) := by
    intro a ha
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun b hb => ?_
    split_ifs with hnc
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · have hg1 : Nat.gcd a b ≠ 1 := hnc
      have hp : (Nat.gcd a b).minFac.Prime := Nat.minFac_prime hg1
      have hpg : (Nat.gcd a b).minFac ∣ Nat.gcd a b := Nat.minFac_dvd _
      have hpa : (Nat.gcd a b).minFac ∣ a := hpg.trans (Nat.gcd_dvd_left a b)
      have hpb : (Nat.gcd a b).minFac ∣ b := hpg.trans (Nat.gcd_dvd_right a b)
      have hpP : (Nat.gcd a b).minFac ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, ?_⟩, hp,
          hprime a ha _ hp hpa⟩
        exact le_trans (Nat.le_of_dvd (by have := (hS a ha).1; omega) hpa) (hS a ha).2
      have := Finset.single_le_sum (f := fun p => if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) hpP
      simp only [if_pos (And.intro hpa hpb)] at this
      simpa using this
  have h2 : ∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ P, (if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0) =
      ∑ p ∈ P, (∑ a ∈ S, (if p ∣ a then (1 : ℝ) else 0)) ^ 2 := by
    have e : ∀ a b p : ℕ, (if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0) =
        (if p ∣ a then (1 : ℝ) else 0) * (if p ∣ b then (1 : ℝ) else 0) := by
      intro a b p; by_cases h1 : p ∣ a <;> by_cases h2 : p ∣ b <;> simp [h1, h2]
    simp only [e]
    have c1 : ∀ a, ∑ b ∈ S, ∑ p ∈ P, (if p ∣ a then (1 : ℝ) else 0) *
        (if p ∣ b then (1 : ℝ) else 0) = ∑ p ∈ P, ∑ b ∈ S, (if p ∣ a then (1 : ℝ) else 0) *
        (if p ∣ b then (1 : ℝ) else 0) := fun a => Finset.sum_comm
    simp only [c1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sq, Finset.sum_mul_sum]
  have h3 : ∀ p ∈ P, (∑ a ∈ S, (if p ∣ a then (1 : ℝ) else 0)) ≤ 4 * (Y : ℝ) / (p : ℝ) := by
    intro p hp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : S.filter (fun a => p ∣ a) ⊆ (Finset.Ioc 0 (4 * Y)).filter (fun a => p ∣ a) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(hS a ha'.1).1, (hS a ha'.1).2⟩, ha'.2⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
    have : (((4 * Y) / p : ℕ) : ℝ) ≤ ((4 * Y : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
    push_cast at this
    exact le_trans (by exact_mod_cast hc) this
  have hQ0 : 0 < Q := by linarith
  have hK1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hQ)
  have hPsub : P ⊆ Finset.Ioc ⌊Q⌋₊ (4 * Y) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hQ0.le).mpr hp'.2.2, (Finset.mem_Icc.mp hp'.1).2⟩
  have h4 : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / Q := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)) ?_
    refine le_trans (sum_inv_sq_Ioc_le _ hK1 _) ?_
    have hfl : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
    have hK1R : (1 : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hK1
    rw [div_le_div_iff₀ (by linarith) hQ0]
    linarith
  calc (∑ a ∈ S, ((S.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ))
      ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ P, (if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0) :=
        Finset.sum_le_sum h1
    _ = ∑ p ∈ P, (∑ a ∈ S, (if p ∣ a then (1 : ℝ) else 0)) ^ 2 := h2
    _ ≤ ∑ p ∈ P, (4 * (Y : ℝ) / (p : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => pow_le_pow_left₀ ?_ (h3 p hp) 2
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = 16 * (Y : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_; ring
    _ ≤ 16 * (Y : ℝ) ^ 2 * (2 / Q) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 32 * (Y : ℝ) ^ 2 / Q := by ring

theorem lem32 : Lem32Stmt := by
  intro θ₂ ζ δ C E ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hE hB₀ hB₀E hk N hN
  obtain ⟨C₃₁, hC31, h31⟩ := tau_sq_prog
  refine ⟨1024 * C₃₁ * (8 : ℝ) ^ k * (576 : ℝ) ^ k, by positivity, ?_⟩
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) N hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hxpos, hL20, hLN, _, hLk⟩ := hx₀ x hx
  intro lam M₁ M₂ a b c₂ d₂ α β hD Y hY hne
  obtain ⟨hL1, hT3, hmn, hlogT, hAT, hmark, hα, hβ, hXx, _, _⟩ :=
    data_setup hB₀ hδ hxpos hL20 hLN hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set T := 4 * M₁ * M₂ with hT
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  -- the bound for one pair
  set Mp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hMp
  have hpair : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
      QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b' ≤ Mp := by
    intro a' ha' b' hb'
    unfold QpairAbs
    have h4 := sum4_le (fun u l => 0 < (u : ℤ) - N ∧ (a' : ℤ) ∣ (u : ℤ) - N ∧
        (b' : ℤ) ∣ (l : ℤ) - N ∧ ((u : ℤ) - N) / (a' : ℤ) = ((l : ℤ) - N) / (b' : ℤ))
      (Finset.Ioc a b) (Finset.Ioc c₂ d₂) T hmn (fun m => ‖α m‖) (fun n => ‖β n‖) (L ^ C)
      (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
    refine le_trans h4 ?_
    obtain ⟨⟨haY, _⟩, hasq, hacard, _⟩ := AY_facts hF hB0 hL1 ha'
    obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _⟩ := AY_facts hF hB0 hL1 hb'
    have hp := pair_tau_bound32 hC31 h31 T hT3 a' b' k hasq hacard hbsq hbcard
      (hAT Y a' ha') (hAT Y b' hb') N
    rw [pow_C_four hLpos]
    have hLC : 0 ≤ L ^ (4 * C) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
    have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
    have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
    have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
      have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) haYR
      have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) hbYR
      linarith
    have hlogT0 : 0 ≤ Real.log (T : ℝ) := by
      apply Real.log_nonneg; exact_mod_cast (show 1 ≤ T by omega)
    have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
    have hTR : (T : ℝ) = 4 * X := by rw [hT, hX]; push_cast; ring
    have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
      rw [Real.rpow_add hLpos]; norm_num
    rw [hMp, hL43]
    calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 *
          ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
        ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (1 / (Y : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hLC
          apply mul_le_mul _ hinv (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = 32 * C₃₁ * 8 ^ k * X / (Y : ℝ) * (L ^ (4 * C) * L ^ 3) := by
          rw [hTR]; ring
  -- the number of pairs
  have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0.le
  have hcount := noncop_pairs_le (AY x N k lam Y) Y (L ^ B₀) hQ1
    (fun a' ha' => by
      have := (AY_facts hF hB0 hL1 ha').1
      exact ⟨le_trans hY this.1, this.2⟩)
    (fun a' ha' p hp hpa => (hmark Y a' p ha' hp hpa).1)
  have hMp0 : 0 ≤ Mp := by rw [hMp]; positivity
  have htot : (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter
      (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b') ≤
      Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := by
    calc (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b')
        ≤ ∑ a' ∈ AY x N k lam Y, ∑ _b' ∈ (AY x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), Mp := by
          refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
          exact hpair a' ha' b' (Finset.mem_filter.mp hb').1
      _ = Mp * ∑ a' ∈ AY x N k lam Y,
          (((AY x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := mul_le_mul_of_nonneg_left hcount hMp0
  refine le_trans htot ?_
  -- the size of V
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL20
  have h40 : 40 ≤ lam 1 := by nlinarith [hF.1]
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hLθ : 0 ≤ L ^ θ₂ := by positivity
    have h2 : 2 * lam k ≤ L := by nlinarith [hF.2.1]
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hV := Vmass_lower (N := N) hF hB0 hL1 h40 hk5
  have hV2 : 1 ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 := by
    have h1 : (((1 : ℝ) / 24) ^ k) ^ 2 ≤ Vmass x N k lam ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    have h2 : (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    nlinarith [pow_pos (show (0 : ℝ) < 576 by norm_num) k]
  -- the powers of L
  have hLexp : L ^ (4 * C + 3) / L ^ B₀ ≤ L ^ (-E) := by
    rw [← Real.rpow_sub hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hLE0 : 0 ≤ L ^ (-E) := by positivity
  have hYpos : (0 : ℝ) < Y := by linarith
  calc Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀)
      = 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * (L ^ (4 * C + 3) / L ^ B₀) := by
        rw [hMp]; field_simp; ring
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLexp (by positivity)
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) *
          ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
        le_mul_of_one_le_right (by positivity) hV2
    _ = 1024 * C₃₁ * (8 : ℝ) ^ k * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * X * (Y : ℝ) *
          L ^ (-E) := by ring

theorem lem32_uniform_geometric : (∀ (θ₂ ζ δ C E ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → 2 ≤ B₀ → E + 4 * C + 3 ≤ B₀ → 1 ≤ k →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    (N.natAbs : ℝ) < Real.exp (lam 1) →
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b'),
        QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b') ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)) := by
  intro θ₂ ζ δ C E ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hE hB₀ hB₀E hk
  obtain ⟨C₃₁, hC31, h31⟩ := tau_sq_prog
  refine ⟨1024 * C₃₁ * (8 : ℝ) ^ k * (576 : ℝ) ^ k, by positivity, ?_⟩
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) (0 : ℤ) hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hxpos, hL20, _hLNzero, _, hLk⟩ := hx₀ x hx
  intro N hN lam M₁ M₂ a b c₂ d₂ α β hNlam hD Y hY hne
  obtain ⟨hL1, hT3, hmn, hlogT, hAT, hmark, hα, hβ, hXx, _, _⟩ :=
    data_setup_geometric hB₀ hδ hxpos hL20 hNlam hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set T := 4 * M₁ * M₂ with hT
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  -- the bound for one pair
  set Mp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hMp
  have hpair : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
      QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b' ≤ Mp := by
    intro a' ha' b' hb'
    unfold QpairAbs
    have h4 := sum4_le (fun u l => 0 < (u : ℤ) - N ∧ (a' : ℤ) ∣ (u : ℤ) - N ∧
        (b' : ℤ) ∣ (l : ℤ) - N ∧ ((u : ℤ) - N) / (a' : ℤ) = ((l : ℤ) - N) / (b' : ℤ))
      (Finset.Ioc a b) (Finset.Ioc c₂ d₂) T hmn (fun m => ‖α m‖) (fun n => ‖β n‖) (L ^ C)
      (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
    refine le_trans h4 ?_
    obtain ⟨⟨haY, _⟩, hasq, hacard, _⟩ := AY_facts hF hB0 hL1 ha'
    obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _⟩ := AY_facts hF hB0 hL1 hb'
    have hp := pair_tau_bound32 hC31 h31 T hT3 a' b' k hasq hacard hbsq hbcard
      (hAT Y a' ha') (hAT Y b' hb') N
    rw [pow_C_four hLpos]
    have hLC : 0 ≤ L ^ (4 * C) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
    have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
    have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
    have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
      have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) haYR
      have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) hbYR
      linarith
    have hlogT0 : 0 ≤ Real.log (T : ℝ) := by
      apply Real.log_nonneg; exact_mod_cast (show 1 ≤ T by omega)
    have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
    have hTR : (T : ℝ) = 4 * X := by rw [hT, hX]; push_cast; ring
    have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
      rw [Real.rpow_add hLpos]; norm_num
    rw [hMp, hL43]
    calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 *
          ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
        ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (1 / (Y : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hLC
          apply mul_le_mul _ hinv (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = 32 * C₃₁ * 8 ^ k * X / (Y : ℝ) * (L ^ (4 * C) * L ^ 3) := by
          rw [hTR]; ring
  -- the number of pairs
  have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0.le
  have hcount := noncop_pairs_le (AY x N k lam Y) Y (L ^ B₀) hQ1
    (fun a' ha' => by
      have := (AY_facts hF hB0 hL1 ha').1
      exact ⟨le_trans hY this.1, this.2⟩)
    (fun a' ha' p hp hpa => (hmark Y a' p ha' hp hpa).1)
  have hMp0 : 0 ≤ Mp := by rw [hMp]; positivity
  have htot : (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter
      (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b') ≤
      Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := by
    calc (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b')
        ≤ ∑ a' ∈ AY x N k lam Y, ∑ _b' ∈ (AY x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), Mp := by
          refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
          exact hpair a' ha' b' (Finset.mem_filter.mp hb').1
      _ = Mp * ∑ a' ∈ AY x N k lam Y,
          (((AY x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := mul_le_mul_of_nonneg_left hcount hMp0
  refine le_trans htot ?_
  -- the size of V
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL20
  have h40 : 40 ≤ lam 1 := by nlinarith [hF.1]
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hLθ : 0 ≤ L ^ θ₂ := by positivity
    have h2 : 2 * lam k ≤ L := by nlinarith [hF.2.1]
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hV := Vmass_lower (N := N) hF hB0 hL1 h40 hk5
  have hV2 : 1 ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 := by
    have h1 : (((1 : ℝ) / 24) ^ k) ^ 2 ≤ Vmass x N k lam ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    have h2 : (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    nlinarith [pow_pos (show (0 : ℝ) < 576 by norm_num) k]
  -- the powers of L
  have hLexp : L ^ (4 * C + 3) / L ^ B₀ ≤ L ^ (-E) := by
    rw [← Real.rpow_sub hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hLE0 : 0 ≤ L ^ (-E) := by positivity
  have hYpos : (0 : ℝ) < Y := by linarith
  calc Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀)
      = 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * (L ^ (4 * C + 3) / L ^ B₀) := by
        rw [hMp]; field_simp; ring
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLexp (by positivity)
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) *
          ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
        le_mul_of_one_le_right (by positivity) hV2
    _ = 1024 * C₃₁ * (8 : ℝ) ^ k * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * X * (Y : ℝ) *
          L ^ (-E) := by ring

end KcShiftTII.HA

end
end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem36.
Source SHA256 c7305b017544df4e04cd64f68a4676b593ab644b86adeffcd0beee85ac43619f; Git blob ab9bf0cae8fde5b136b8bdbf0fc5d9195f06d725.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-! Block H-A: Lemma 3.6 (exceptional endpoints) of the fixed-shift paper (owner KSA). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

lemma sum4_comm {ι : Type*} (I₁ I₂ : Finset ℕ) (Z : Finset ι)
    (F : ℕ → ℕ → ℕ → ℕ → ι → ℝ) :
    ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, ∑ z ∈ Z, F m r n s z =
      ∑ z ∈ Z, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, F m r n s z := by
  have h1 : ∀ m r n, ∑ s ∈ I₂, ∑ z ∈ Z, F m r n s z = ∑ z ∈ Z, ∑ s ∈ I₂, F m r n s z :=
    fun _ _ _ => Finset.sum_comm
  simp only [h1]
  have h2 : ∀ m r, ∑ n ∈ I₂, ∑ z ∈ Z, ∑ s ∈ I₂, F m r n s z =
      ∑ z ∈ Z, ∑ n ∈ I₂, ∑ s ∈ I₂, F m r n s z := fun _ _ => Finset.sum_comm
  simp only [h2]
  have h3 : ∀ m, ∑ r ∈ I₁, ∑ z ∈ Z, ∑ n ∈ I₂, ∑ s ∈ I₂, F m r n s z =
      ∑ z ∈ Z, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, F m r n s z := fun _ => Finset.sum_comm
  simp only [h3]
  exact Finset.sum_comm

/-- The multiples of `p` in `(-5Y, 5Y)`. -/
lemma card_mult_Ioo (Y p : ℕ) (hp : 1 ≤ p) (hpY : p ≤ 4 * Y) :
    (((Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ)).filter
      (fun t : ℤ => (p : ℤ) ∣ t)).card : ℝ) ≤ 14 * (Y : ℝ) / (p : ℝ) := by
  classical
  set K : ℕ := (5 * Y) / p with hK
  have hsub : (Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ)).filter
      (fun t : ℤ => (p : ℤ) ∣ t) ⊆
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun j : ℤ => (p : ℤ) * j) := by
    intro t ht
    obtain ⟨htI, j, rfl⟩ := Finset.mem_filter.mp ht
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp htI
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · have hlt := Nat.lt_mul_div_succ (5 * Y) (show 0 < p by omega)
      have hltZ : ((5 * Y : ℕ) : ℤ) < (p : ℤ) * ((K : ℤ) + 1) := by
        rw [hK]; exact_mod_cast hlt
      by_contra hj
      push_neg at hj
      have : (p : ℤ) * j ≤ (p : ℤ) * (-(K : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith
    · have hlt := Nat.lt_mul_div_succ (5 * Y) (show 0 < p by omega)
      have hltZ : ((5 * Y : ℕ) : ℤ) < (p : ℤ) * ((K : ℤ) + 1) := by
        rw [hK]; exact_mod_cast hlt
      by_contra hj
      push_neg at hj
      have : (p : ℤ) * ((K : ℤ) + 1) ≤ (p : ℤ) * j :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith
  have hc := le_trans (Finset.card_le_card hsub) Finset.card_image_le
  rw [Int.card_Icc] at hc
  have hc' : (((Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ)).filter
      (fun t : ℤ => (p : ℤ) ∣ t)).card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
    have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
    rw [this] at hc
    exact_mod_cast hc
  have hKR : (K : ℝ) ≤ (5 * (Y : ℝ)) / (p : ℝ) := by
    have : ((K : ℕ) : ℝ) ≤ ((5 * Y : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
    push_cast at this; exact this
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : (1 : ℝ) ≤ 4 * (Y : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hpR, one_mul]; exact_mod_cast hpY
  calc _ ≤ 2 * (K : ℝ) + 1 := hc'
    _ ≤ 2 * ((5 * (Y : ℝ)) / (p : ℝ)) + 4 * (Y : ℝ) / (p : ℝ) := by linarith
    _ = 14 * (Y : ℝ) / (p : ℝ) := by ring

/-- Lemma 3.6(ii) for one coprime pair. -/
lemma pair36 (H₀ Kp Q : ℝ) (hH₀ : 0 ≤ H₀) (hKp : 0 ≤ Kp) (hQ : 0 < Q) (Y : ℕ) (N : ℤ)
    (a' b' k : ℕ) (ha0 : a' ≠ 0) (hb0 : b' ≠ 0) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (Hm : ℤ → ℝ) (ηa ηb : ℝ)
    (hηa : 0 ≤ ηa ∧ ηa ≤ 1) (hηb : 0 ≤ ηb ∧ ηb ≤ 1)
    (hHm0 : ∀ t', 0 ≤ Hm t') (hHm : ∀ t', Hm t' ≤ if N ∣ t' ∧ |((t' / N : ℤ) : ℝ)| < 5 * (Y : ℝ) then H₀ else 0)
    (hacard : a'.primeFactors.card = k) (hbcard : b'.primeFactors.card = k)
    (hpbig : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') → Q < p ∧ ¬ (p : ℤ) ∣ N ∧ p ≤ 4 * Y)
    (hcore : ∀ t : ℤ, (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
        then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤ Kp) :
    (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
          ηa * ηb * ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            Hm ((b' : ℤ) * m * n - (a' : ℤ) * r * s)
        else 0) ≤ H₀ * Kp * (2 * (k : ℝ)) * (14 * (Y : ℝ) / Q) := by
  classical
  set Pab := a'.primeFactors ∪ b'.primeFactors with hPab
  set Z := Pab ×ˢ Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ) with hZ
  set w : ℕ → ℕ → ℕ → ℕ → ℝ := fun m r n s => ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ with hw
  have hw0 : ∀ m r n s, 0 ≤ w m r n s := fun _ _ _ _ => by positivity
  have hpt : ∀ m r n s,
      (if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
          ηa * ηb * ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            Hm ((b' : ℤ) * m * n - (a' : ℤ) * r * s)
        else 0) ≤
      H₀ * ∑ z ∈ Z, (if (z.1 : ℤ) ∣ z.2 ∧
        (b' : ℤ) * m * n - (a' : ℤ) * r * s = z.2 * N then w m r n s else 0) := by
    intro m r n s
    have hR0 : 0 ≤ H₀ * ∑ z ∈ Z, (if (z.1 : ℤ) ∣ z.2 ∧
        (b' : ℤ) * m * n - (a' : ℤ) * r * s = z.2 * N then w m r n s else 0) :=
      mul_nonneg hH₀ (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw0])
    split_ifs with hsel
    swap
    · exact hR0
    set t' : ℤ := (b' : ℤ) * m * n - (a' : ℤ) * r * s with ht'
    have hηη : ηa * ηb ≤ 1 := by nlinarith [hηa.1, hηa.2, hηb.1, hηb.2]
    have hL1 : ηa * ηb * ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ * Hm t' ≤ w m r n s * Hm t' := by
      have hH : 0 ≤ Hm t' := hHm0 t'
      have : ηa * ηb * ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ = (ηa * ηb) * w m r n s := by
        rw [hw]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [hw0 m r n s, mul_nonneg hηa.1 hηb.1]) hH
    refine le_trans hL1 ?_
    have hHt := hHm t'
    split_ifs at hHt with hcond
    swap
    · have : w m r n s * Hm t' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw0 m r n s) hHt
      exact le_trans this hR0
    obtain ⟨hNt, hsmall⟩ := hcond
    set t := t' / N with htdef
    have htN : t' = t * N := (Int.ediv_mul_cancel hNt).symm
    have htI : t ∈ Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ) := by
      rw [abs_lt] at hsmall
      obtain ⟨h1, h2⟩ := hsmall
      refine Finset.mem_Ioo.mpr ⟨?_, ?_⟩
      · have : (-((5 * Y : ℕ) : ℤ) : ℝ) < ((t : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : ((t : ℤ) : ℝ) < (((5 * Y : ℕ) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    -- a prime dividing t
    have hex : ∃ p, p.Prime ∧ p ∈ Pab ∧ (p : ℤ) ∣ t' := by
      rcases hsel.2 with hgb | hga
      · have hp : (Nat.gcd b' s).minFac.Prime := Nat.minFac_prime (by omega)
        have hpg := Nat.minFac_dvd (Nat.gcd b' s)
        have hpb : (Nat.gcd b' s).minFac ∣ b' := hpg.trans (Nat.gcd_dvd_left _ _)
        have hps : (Nat.gcd b' s).minFac ∣ s := hpg.trans (Nat.gcd_dvd_right _ _)
        refine ⟨_, hp, Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩), ?_⟩
        rw [ht']
        refine dvd_sub ?_ ?_
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpb) _) _
        · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hps) _
      · have hp : (Nat.gcd a' n).minFac.Prime := Nat.minFac_prime (by omega)
        have hpg := Nat.minFac_dvd (Nat.gcd a' n)
        have hpa : (Nat.gcd a' n).minFac ∣ a' := hpg.trans (Nat.gcd_dvd_left _ _)
        have hpn : (Nat.gcd a' n).minFac ∣ n := hpg.trans (Nat.gcd_dvd_right _ _)
        refine ⟨_, hp, Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩), ?_⟩
        rw [ht']
        refine dvd_sub ?_ ?_
        · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpn) _
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpa) _) _
    obtain ⟨p, hp, hpP, hpt'⟩ := hex
    have hpdiv : p ∣ a' ∨ p ∣ b' := by
      rcases Finset.mem_union.mp hpP with h | h
      · exact Or.inl (Nat.dvd_of_mem_primeFactors h)
      · exact Or.inr (Nat.dvd_of_mem_primeFactors h)
    have hpN := (hpbig p hp hpdiv).2.1
    have hpt : (p : ℤ) ∣ t := by
      rw [htN] at hpt'
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpt' with h | h
      · exact h
      · exact absurd h hpN
    have hzZ : (p, t) ∈ Z := Finset.mem_product.mpr ⟨hpP, htI⟩
    have hsingle := Finset.single_le_sum
      (f := fun z : ℕ × ℤ => if (z.1 : ℤ) ∣ z.2 ∧
        (b' : ℤ) * m * n - (a' : ℤ) * r * s = z.2 * N then w m r n s else 0)
      (fun z _ => by split_ifs <;> simp [hw0]) hzZ
    simp only at hsingle
    rw [if_pos ⟨hpt, htN⟩] at hsingle
    calc w m r n s * Hm t' ≤ w m r n s * H₀ := mul_le_mul_of_nonneg_left hHt (hw0 m r n s)
      _ = H₀ * w m r n s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle hH₀
  refine le_trans (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
    Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hpt m r n s) ?_
  simp only [← Finset.mul_sum]
  rw [show H₀ * Kp * (2 * (k : ℝ)) * (14 * (Y : ℝ) / Q) =
    H₀ * (Kp * (2 * (k : ℝ)) * (14 * (Y : ℝ) / Q)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hH₀
  rw [sum4_comm I₁ I₂ Z (fun m r n s z => if (z.1 : ℤ) ∣ z.2 ∧
    (b' : ℤ) * m * n - (a' : ℤ) * r * s = z.2 * N then w m r n s else 0)]
  have hz : ∀ z ∈ Z, (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      (if (z.1 : ℤ) ∣ z.2 ∧ (b' : ℤ) * m * n - (a' : ℤ) * r * s = z.2 * N
        then w m r n s else 0)) ≤ if (z.1 : ℤ) ∣ z.2 then Kp else 0 := by
    intro z _
    split_ifs with hd
    · refine le_trans (le_of_eq ?_) (hcore z.2)
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases he : (b' : ℤ) * m * n - (a' : ℤ) * r * s = z.2 * N
      · rw [if_pos ⟨hd, he⟩, if_pos he]
      · rw [if_neg (fun h => he h.2), if_neg he]
    · exact le_of_eq (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => if_neg (fun h => hd h.1))
  refine le_trans (Finset.sum_le_sum hz) ?_
  rw [hZ, Finset.sum_product]
  have hpsum : ∀ p ∈ Pab, (∑ t ∈ Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ),
      (if ((p, t).1 : ℤ) ∣ (p, t).2 then Kp else 0)) ≤ Kp * (14 * (Y : ℝ) / Q) := by
    intro p hpP
    have hp : p.Prime := by
      rcases Finset.mem_union.mp hpP with h | h
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
    have hpdiv : p ∣ a' ∨ p ∣ b' := by
      rcases Finset.mem_union.mp hpP with h | h
      · exact Or.inl (Nat.dvd_of_mem_primeFactors h)
      · exact Or.inr (Nat.dvd_of_mem_primeFactors h)
    obtain ⟨hQp, _, hp4⟩ := hpbig p hp hpdiv
    simp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hc := card_mult_Ioo Y p hp.one_lt.le hp4
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h14 : 14 * (Y : ℝ) / (p : ℝ) ≤ 14 * (Y : ℝ) / Q :=
      div_le_div_of_nonneg_left (by positivity) hQ hQp.le
    exact mul_le_mul_of_nonneg_left (le_trans hc h14) hKp
  refine le_trans (Finset.sum_le_sum hpsum) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardP : (Pab.card : ℝ) ≤ 2 * (k : ℝ) := by
    have := Finset.card_union_le a'.primeFactors b'.primeFactors
    rw [hacard, hbcard] at this
    have : (Pab.card : ℝ) ≤ ((k + k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have h0 : 0 ≤ Kp * (14 * (Y : ℝ) / Q) := by positivity
  calc (Pab.card : ℝ) * (Kp * (14 * (Y : ℝ) / Q)) ≤ 2 * (k : ℝ) * (Kp * (14 * (Y : ℝ) / Q)) :=
        mul_le_mul_of_nonneg_right hcardP h0
    _ = Kp * (2 * (k : ℝ)) * (14 * (Y : ℝ) / Q) := by ring

/-- Lemma 3.6 (i) and (iii) for one coprime pair. -/
lemma lem36_parts {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {θ₂ B₀ ζ : ℝ} {Y a' b' m r n s : ℕ}
    (hN : N ≠ 0) (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL1 : 1 < Real.log x)
    (hθζ' : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    (hmarkN : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') → (N.natAbs : ℝ) < p)
    (ha' : a' ∈ AY x N k lam Y) (hb' : b' ∈ AY x N k lam Y) (hcop : Nat.Coprime a' b')
    (hm : m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
    (hr : r = 1 ∨ Real.exp (Real.log x ^ ζ) < (r.minFac : ℝ)) :
    ((b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N →
      Nat.gcd b' s = 1 ∧ Nat.gcd a' n = 1) ∧
    (b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n) := by
  constructor
  · intro he
    have key : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') →
        (p : ℤ) ∣ (b' : ℤ) * m * n - (a' : ℤ) * r * s → False := by
      intro p hp hpab hpd
      rw [he] at hpd
      have hboth : p ∣ a' ∧ p ∣ b' := by
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpd with h | h
        · rcases hpab with ha | hb
          · refine ⟨ha, ?_⟩
            have : (p : ℤ) ∣ (b' : ℤ) := by
              have := dvd_add h (Int.natCast_dvd_natCast.mpr ha); simpa using this
            exact Int.natCast_dvd_natCast.mp this
          · refine ⟨?_, hb⟩
            have : (p : ℤ) ∣ (a' : ℤ) := by
              have := dvd_sub (Int.natCast_dvd_natCast.mpr hb) h; simpa using this
            exact Int.natCast_dvd_natCast.mp this
        · exfalso
          have h1 : p ∣ N.natAbs := Int.natCast_dvd.mp h
          have h2 : p ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h1
          have h3 := hmarkN p hp hpab
          have : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h2
          linarith
      have h1 := Nat.dvd_gcd hboth.1 hboth.2
      rw [hcop.gcd_eq_one] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    refine ⟨Nat.coprime_of_dvd fun p hp hpb hps => key p hp (Or.inr hpb) ?_,
      Nat.coprime_of_dvd fun p hp hpa hpn => key p hp (Or.inl hpa) ?_⟩
    · refine dvd_sub ?_ ?_
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpb) _) _
      · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hps) _
    · refine dvd_sub ?_ ?_
      · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpn) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpa) _) _
  · intro he
    have hsmall : ∀ c ∈ ({a', b'} : Finset ℕ), ∀ p, p.Prime → p ∣ c →
        (p : ℝ) < Real.exp (Real.log x ^ ζ) := by
      intro c hc p hp hpc
      have hcY : c ∈ AY x N k lam Y := by
        rcases Finset.mem_insert.mp hc with h | h
        · rw [h]; exact ha'
        · rw [Finset.mem_singleton.mp h]; exact hb'
      have := (AY_prime_mark hF hB hL1 hcY hp hpc).2
      exact lt_of_le_of_lt this (Real.exp_lt_exp.mpr hθζ')
    have hrough : ∀ c ∈ ({a', b'} : Finset ℕ), ∀ q, (q = 1 ∨ Real.exp (Real.log x ^ ζ) <
        (q.minFac : ℝ)) → Nat.Coprime c q := by
      intro c hc q hq
      apply Nat.coprime_of_dvd
      intro p hp hpc hpq
      rcases hq with h1 | h1
      · rw [h1] at hpq; exact hp.one_lt.ne' (Nat.dvd_one.mp hpq)
      · have hle : q.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpq
        have : (q.minFac : ℝ) ≤ p := by exact_mod_cast hle
        have := hsmall c hc p hp hpc
        linarith
    have hb'r : Nat.Coprime b' r := hrough b' (by simp) r hr
    have ha'm : Nat.Coprime a' m := hrough a' (by simp) m hm
    constructor
    · have h1 : b' ∣ a' * (r * s) := ⟨m * n, by rw [← mul_assoc, ← he]; ring⟩
      have h2 : b' ∣ r * s := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h1
      exact Nat.Coprime.dvd_of_dvd_mul_left hb'r h2
    · have h1 : a' ∣ b' * (m * n) := ⟨r * s, by rw [← mul_assoc, he]; ring⟩
      have h2 : a' ∣ m * n := Nat.Coprime.dvd_of_dvd_mul_left hcop h1
      exact Nat.Coprime.dvd_of_dvd_mul_left ha'm h2

theorem lem36 : Lem36Stmt := by
  intro θ₂ ζ δ C ζβ B₀ A₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hA₀ hB₀A hk η ψ hη hψ N hN
  have hB₀ : 2 ≤ B₀ := by linarith
  obtain ⟨C₃₁, hC31, h31⟩ := tau_sq_prog
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k, by positivity, ?_⟩
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) N hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hxpos, hL20, hLN, hLζ, hLk⟩ := hx₀ x hx
  intro lam M₁ M₂ a b c₂ d₂ α β hD Y hY
  obtain ⟨hL1, _, _, _, _, hmark, _, _, _, _, _⟩ := data_setup hB₀ hδ hxpos hL20 hLN hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hθζ' : 2 * L ^ θ₂ < L ^ ζ := by
    have : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith
  have hαs := hD.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr _ _
    have hrough : ∀ q, α q ≠ 0 → (q = 1 ∨ Real.exp (L ^ ζ) < (q.minFac : ℝ)) := by
      intro q hq
      by_contra hcon
      exact hq (hαs q (fun h => hcon h.2.2))
    exact lem36_parts hN hF hB0 hL1 hθζ'
      (fun p hp hpab => by
        rcases hpab with h | h
        · exact (hmark Y a' p ha' hp h).2
        · exact (hmark Y b' p hb' hp h).2) ha' hb' hcop (hrough m hαm) (hrough r hαr)
  · set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
    have hX0 : 0 ≤ X := by positivity
    have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hYpos : (0 : ℝ) < Y := by linarith
    set Q : ℝ := L ^ B₀ with hQ
    have hQpos : 0 < Q := Real.rpow_pos_of_pos hLpos _
    set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ) with hH₀
    have hH₀0 : 0 ≤ H₀ := by positivity
    set Kp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hKp
    have hKp0 : 0 ≤ Kp := by positivity
    set D : ℝ := H₀ * Kp * (2 * (k : ℝ)) * (14 * (Y : ℝ) / Q) with hDdef
    have hD0 : 0 ≤ D := by positivity
    have hpp : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
        (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
          ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0) ≤ D := by
      intro a' ha' b' hb'
      by_cases hcop : Nat.Coprime a' b'
      · obtain ⟨⟨haY, ha4⟩, hasq, hacard, _⟩ := AY_facts hF hB0 hL1 ha'
        obtain ⟨⟨hbY, hb4⟩, hbsq, hbcard, _⟩ := AY_facts hF hB0 hL1 hb'
        have hcore : ∀ t : ℤ, (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
            ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
            then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤ Kp := by
          intro t
          have := fixed_pair_core hC31 h31 hB₀ hδ hxpos hL20 hLN hLk hD hY ha' hb' t
          rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one, mul_one] at this
          exact this
        have hpbig : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') → Q < p ∧ ¬ (p : ℤ) ∣ N ∧ p ≤ 4 * Y := by
          intro p hp hpab
          have hm' : Q < p ∧ (N.natAbs : ℝ) < p := by
            rcases hpab with h | h
            · exact hmark Y a' p ha' hp h
            · exact hmark Y b' p hb' hp h
          refine ⟨hm'.1, fun hpN => ?_, ?_⟩
          · have h1 : p ∣ N.natAbs := Int.natCast_dvd.mp hpN
            have h2 : p ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h1
            have : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h2
            linarith [hm'.2]
          · rcases hpab with h | h
            · exact le_trans (Nat.le_of_dvd (by omega) h) ha4
            · exact le_trans (Nat.le_of_dvd (by omega) h) hb4
        exact pair36 H₀ Kp Q hH₀0 hKp0 hQpos Y N a' b' k (by omega) (by omega)
          (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β
          (fun t' => ‖Hmaj x N ψ A₀ Y t' a' b'‖) (η ((a' : ℝ) / (Y : ℝ))) (η ((b' : ℝ) / (Y : ℝ)))
          (hη.2.2 _) (hη.2.2 _) (fun t' => norm_nonneg _) (fun t' => norm_Hmaj_le hψ hN hY hL1.le hA₀ t' a' b')
          hacard hbcard hpbig hcore
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ =>
            if_neg (fun h => hcop h.1))) hD0
    have hcardAY : ((AY x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) := by
      have h1 : (AY x N k lam Y).card ≤ (Finset.Icc Y (4 * Y)).card := by
        classical
        unfold AY
        exact Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      have : (AY x N k lam Y).card ≤ 4 * Y := by omega
      exact_mod_cast this
    have hconv : QmajAbsSel x N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y
        (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) =
        ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y, ∑ m ∈ Finset.Ioc a b,
          ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0 := by
      unfold QmajAbsSel
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      beta_reduce
      by_cases hc : Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
    rw [hconv]
    calc (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y, ∑ m ∈ Finset.Ioc a b,
          ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0)
        ≤ ∑ _a' ∈ AY x N k lam Y, ∑ _b' ∈ AY x N k lam Y, D :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpp a' ha' b' hb'
      _ = ((AY x N k lam Y).card : ℝ) ^ 2 * D := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
      _ ≤ (4 * (Y : ℝ)) ^ 2 * D :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2) hD0
      _ = 229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) *
            L ^ (4 * C + 3 + 3 * A₀ - B₀) := by
          rw [Real.rpow_sub hLpos, Real.rpow_add hLpos, hDdef, hH₀, hKp, hQ]
          field_simp
          ring

theorem lem36_uniform_geometric : (∀ (θ₂ ζ δ C ζβ B₀ A₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < A₀ → 3 * A₀ + 2 ≤ B₀ → 1 ≤ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    (N.natAbs : ℝ) < Real.exp (lam 1) →
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y →
    (∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y, Nat.Coprime a' b' →
      ∀ m ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, ∀ s ∈ Finset.Ioc c₂ d₂,
        α m ≠ 0 → α r ≠ 0 → β n ≠ 0 → β s ≠ 0 →
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N →
          Nat.gcd b' s = 1 ∧ Nat.gcd a' n = 1) ∧
        (b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n)) ∧
    QmajAbsSel x N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y
        (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (4 * C + 3 + 3 * A₀ - B₀)) := by
  intro θ₂ ζ δ C ζβ B₀ A₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hA₀ hB₀A hk η ψ hη hψ
  have hB₀ : 2 ≤ B₀ := by linarith
  obtain ⟨C₃₁, hC31, h31⟩ := tau_sq_prog
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k, by positivity, ?_⟩
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) (0 : ℤ) hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hxpos, hL20, _hLNzero, hLζ, hLk⟩ := hx₀ x hx
  intro N hN lam M₁ M₂ a b c₂ d₂ α β hNlam hD Y hY
  obtain ⟨hL1, _, _, _, _, hmark, _, _, _, _, _⟩ := data_setup_geometric hB₀ hδ hxpos hL20 hNlam hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hθζ' : 2 * L ^ θ₂ < L ^ ζ := by
    have : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith
  have hαs := hD.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr _ _
    have hrough : ∀ q, α q ≠ 0 → (q = 1 ∨ Real.exp (L ^ ζ) < (q.minFac : ℝ)) := by
      intro q hq
      by_contra hcon
      exact hq (hαs q (fun h => hcon h.2.2))
    exact lem36_parts hN hF hB0 hL1 hθζ'
      (fun p hp hpab => by
        rcases hpab with h | h
        · exact (hmark Y a' p ha' hp h).2
        · exact (hmark Y b' p hb' hp h).2) ha' hb' hcop (hrough m hαm) (hrough r hαr)
  · set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
    have hX0 : 0 ≤ X := by positivity
    have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hYpos : (0 : ℝ) < Y := by linarith
    set Q : ℝ := L ^ B₀ with hQ
    have hQpos : 0 < Q := Real.rpow_pos_of_pos hLpos _
    set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ) with hH₀
    have hH₀0 : 0 ≤ H₀ := by positivity
    set Kp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hKp
    have hKp0 : 0 ≤ Kp := by positivity
    set D : ℝ := H₀ * Kp * (2 * (k : ℝ)) * (14 * (Y : ℝ) / Q) with hDdef
    have hD0 : 0 ≤ D := by positivity
    have hpp : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
        (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
          ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0) ≤ D := by
      intro a' ha' b' hb'
      by_cases hcop : Nat.Coprime a' b'
      · obtain ⟨⟨haY, ha4⟩, hasq, hacard, _⟩ := AY_facts hF hB0 hL1 ha'
        obtain ⟨⟨hbY, hb4⟩, hbsq, hbcard, _⟩ := AY_facts hF hB0 hL1 hb'
        have hcore : ∀ t : ℤ, (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b,
            ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
            then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤ Kp := by
          intro t
          have := fixed_pair_core_geometric hC31 h31 hB₀ hδ hxpos hL20 hNlam hLk hD hY ha' hb' t
          rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one, mul_one] at this
          exact this
        have hpbig : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') → Q < p ∧ ¬ (p : ℤ) ∣ N ∧ p ≤ 4 * Y := by
          intro p hp hpab
          have hm' : Q < p ∧ (N.natAbs : ℝ) < p := by
            rcases hpab with h | h
            · exact hmark Y a' p ha' hp h
            · exact hmark Y b' p hb' hp h
          refine ⟨hm'.1, fun hpN => ?_, ?_⟩
          · have h1 : p ∣ N.natAbs := Int.natCast_dvd.mp hpN
            have h2 : p ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h1
            have : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h2
            linarith [hm'.2]
          · rcases hpab with h | h
            · exact le_trans (Nat.le_of_dvd (by omega) h) ha4
            · exact le_trans (Nat.le_of_dvd (by omega) h) hb4
        exact pair36 H₀ Kp Q hH₀0 hKp0 hQpos Y N a' b' k (by omega) (by omega)
          (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β
          (fun t' => ‖Hmaj x N ψ A₀ Y t' a' b'‖) (η ((a' : ℝ) / (Y : ℝ))) (η ((b' : ℝ) / (Y : ℝ)))
          (hη.2.2 _) (hη.2.2 _) (fun t' => norm_nonneg _) (fun t' => norm_Hmaj_le hψ hN hY hL1.le hA₀ t' a' b')
          hacard hbcard hpbig hcore
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ =>
            if_neg (fun h => hcop h.1))) hD0
    have hcardAY : ((AY x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) := by
      have h1 : (AY x N k lam Y).card ≤ (Finset.Icc Y (4 * Y)).card := by
        classical
        unfold AY
        exact Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      have : (AY x N k lam Y).card ≤ 4 * Y := by omega
      exact_mod_cast this
    have hconv : QmajAbsSel x N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y
        (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) =
        ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y, ∑ m ∈ Finset.Ioc a b,
          ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0 := by
      unfold QmajAbsSel
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      beta_reduce
      by_cases hc : Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
    rw [hconv]
    calc (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y, ∑ m ∈ Finset.Ioc a b,
          ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
          if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
            η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
          else 0)
        ≤ ∑ _a' ∈ AY x N k lam Y, ∑ _b' ∈ AY x N k lam Y, D :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpp a' ha' b' hb'
      _ = ((AY x N k lam Y).card : ℝ) ^ 2 * D := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
      _ ≤ (4 * (Y : ℝ)) ^ 2 * D :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2) hD0
      _ = 229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) *
            L ^ (4 * C + 3 + 3 * A₀ - B₀) := by
          rw [Real.rpow_sub hLpos, Real.rpow_add hLpos, hDdef, hH₀, hKp, hQ]
          field_simp
          ring

end KcShiftTII.HA

end
end SourcePart003

