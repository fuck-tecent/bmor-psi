import Mathlib
import Conjectures.Goldbach.KcOmegaShiftOddBetahat.SieveOdd

/-!
# Bad-occupancy and non-3-separated two-linear-sieve upper bound for fixed even shift `b`

Adapts `KcOmegaBH.piJ_upper_bad` to fixed even nonzero shift `b`, using `Naux b x = 2 ^ clog 2 (x + |b| + 1)`.
-/

namespace KcOmegaShiftOdd

open Real Filter Topology KcOmegaShiftEven
open scoped Classical

noncomputable section

private theorem continuous_finset_sum_sb {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper for `pib_upper_bad`: bound the contribution of non-3-separated `r`-tuples `Dnon3`. -/
private theorem pib_bad_Dnon3_le {b : ℤ} {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ} {ζ B δs ε : ℝ} {x : ℕ}
    (hx0 : (0 : ℝ) < (x : ℝ)) (hxb : b.natAbs ≤ x) (hL0 : 0 < Real.log (x : ℝ))
    (hll0 : 0 < Real.log (Real.log (x : ℝ))) (hllN0 : 0 < Real.log (Real.log (Naux b x : ℝ)))
    (hε : 0 < ε) (hrat_le2 : (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r ≤ 2)
    {X0_e : ℝ} (hXe : X0_e ≤ (Naux b x : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))))
    (hSieve_e : ∀ (Y : ℝ) (d : ℕ), 1 ≤ d → Nat.Coprime d b.natAbs → 0 ≤ Y →
      X0_e ≤ (Y + (b.natAbs : ℝ)) / (d : ℝ) →
      (((Finset.range (Nat.floor Y + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
        (4 + 1) * (Sb b / 2) * rho d * ((Y + (b.natAbs : ℝ)) / (d : ℝ)) /
          (Real.log ((Y + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2)
    (h3s : dist ((∑ S ∈ ((U_primes ζ B (Naux b x)).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r (Naux b x) S),
        ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (Naux b x : ℝ))) ^ r) 0 <
      (ε / 64) / ((20 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r) * (Nat.factorial r : ℝ))) :
    let N := Naux b x
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧ Squarefree d ∧
        (d : ℝ) ≤ (N : ℝ) ^ δs ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
        d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S)),
      (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
    (ε / 64) * HbOdd b (r + 2) x := by
  set N := Naux b x
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by have := Naux_ge b x; omega
  have hLN_ge : Real.log (x : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hx0 (by exact_mod_cast le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x))
  let K_e : ℝ := 10 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r
  let Dnon3 := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧ Squarefree d ∧
    (d : ℝ) ≤ (N : ℝ) ^ δs ∧
    (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
    d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S))
  change ∑ d ∈ Dnon3, _ ≤ _
  have hper : ∀ d ∈ Dnon3,
      (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
      K_e * ((Sb b / 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    obtain ⟨hdI, hcf, hcop, _, _, hNd, _⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hNd' : (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ) := by
      simpa [Nat.cast_add] using hNd
    have hbd := hSieve_e (x : ℝ) d hd1 hcop (Nat.cast_nonneg x) (hXe.trans hNd')
    rw [Nat.floor_natCast] at hbd
    have hlog_lo : (1 / (2 * ((r : ℝ) + 1))) * Real.log (x : ℝ) ≤ Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hNd'
      rw [Real.log_rpow hN0] at h1
      exact (mul_le_mul_of_nonneg_left hLN_ge (by positivity)).trans h1
    have hlog_inv : 1 / (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2 ≤
        (2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (x : ℝ)) ^ 2 := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 / (2 * ((r : ℝ) + 1))) * Real.log (x : ℝ)) ^ 2)
        (pow_le_pow_left₀ (by positivity) hlog_lo 2)
      refine h1.trans_eq ?_; field_simp [show 2 * ((r : ℝ) + 1) ≠ 0 by positivity, hL0.ne']
    have hrho : rho d ≤ (2 : ℝ) ^ r := hcf ▸ rho_le_two_pow_cardFactors d
    have hS0 := Sb_pos b
    have hxbR : (x : ℝ) + (b.natAbs : ℝ) ≤ 2 * (x : ℝ) := by
      have : (b.natAbs : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxb
      linarith
    have hfrac : ((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ) ≤ (2 * (x : ℝ)) / (d : ℝ) :=
      div_le_div_of_nonneg_right hxbR hd_pos.le
    calc _ ≤ (5 * (Sb b / 2) * rho d * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) *
              (1 / (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2) := by
          linarith [show (4 + 1) * (Sb b / 2) * rho d * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ)) /
            (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2 =
            (5 * (Sb b / 2) * rho d * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) *
            (1 / (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2) by ring]
      _ ≤ (5 * (Sb b / 2) * (2 : ℝ) ^ r * ((2 * (x : ℝ)) / (d : ℝ))) *
            ((2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (x : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrho (by positivity)) hfrac (by positivity) (by positivity))
            hlog_inv (by positivity) (by positivity)
      _ = K_e * ((Sb b / 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by dsimp only [K_e]; ring
  have hinv : ∑ d ∈ Dnon3, (1 : ℝ) / (d : ℝ) ≤
      ∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    have hinj : Set.InjOn Nat.primeFactors (↑Dnon3 : Set ℕ) := fun a ha b' hb' heq => by
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2.2.2.1,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb').2.2.2.1, heq]
    have hsub : Dnon3.image Nat.primeFactors ⊆ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S) := by
      intro S hS; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hS; exact (Finset.mem_filter.mp hd).2.2.2.2.2.2
    have heq : ∑ d ∈ Dnon3, (1 : ℝ) / (d : ℝ) = ∑ S ∈ Dnon3.image Nat.primeFactors, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2.2.2.1]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
  rw [Real.dist_eq, sub_zero] at h3s
  have h3s' : ∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      ((ε / 64) / ((2 * K_e) * (Nat.factorial r : ℝ))) * (Real.log (Real.log (N : ℝ))) ^ r := by
    have h1 := (le_abs_self _).trans h3s.le
    have h2 : (20 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r) * (Nat.factorial r : ℝ) = (2 * K_e) * (Nat.factorial r : ℝ) := by
      dsimp only [K_e]; ring
    rw [h2] at h1
    exact (div_le_iff₀ (pow_pos hllN0 r)).mp h1
  have hS0 := Sb_pos b
  have hHb0 : 0 ≤ HbOdd b (r + 2) x := by unfold HbOdd; simp only [Nat.add_sub_cancel]; positivity
  calc _ ≤ K_e * ((Sb b / 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * (∑ d ∈ Dnon3, (1 : ℝ) / (d : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hper
    _ ≤ K_e * ((Sb b / 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
          (((ε / 64) / ((2 * K_e) * (Nat.factorial r : ℝ))) * (Real.log (Real.log (N : ℝ))) ^ r) :=
        mul_le_mul_of_nonneg_left (hinv.trans h3s') (by positivity)
    _ = ((ε / 64) / 2) * (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r * HbOdd b (r + 2) x := by
        unfold HbOdd; simp only [Nat.add_sub_cancel]; rw [div_pow]
        have hKe0 : K_e ≠ 0 := by positivity
        have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
        have hllx_ne : (Real.log (Real.log (x : ℝ))) ^ r ≠ 0 := (pow_pos hll0 r).ne'
        field_simp [hKe0, hf, hllx_ne]
    _ ≤ ((ε / 64) / 2) * 2 * HbOdd b (r + 2) x := by
        have h1 := mul_le_mul_of_nonneg_left hrat_le2 (by positivity : 0 ≤ (ε / 64) / 2)
        exact mul_le_mul_of_nonneg_right h1 hHb0
    _ = (ε / 64) * HbOdd b (r + 2) x := by ring

/-- Helper for `pib_upper_bad`: bound the contribution of bad-occupancy `r`-tuples `Dbad`. -/
private theorem pib_bad_Dbad_le {b : ℤ} {r : ℕ} {θ : ℕ → ℝ} {ζ B δs τ_s MbadZ M1 ε : ℝ} {x : ℕ}
    (hx0 : (0 : ℝ) < (x : ℝ)) (hL4 : 4 ≤ Real.log (x : ℝ)) (hLN4 : 4 ≤ Real.log (Naux b x : ℝ))
    (hll0 : 0 < Real.log (Real.log (x : ℝ))) (hllN0 : 0 < Real.log (Real.log (Naux b x : ℝ)))
    (hB : 12 ≤ B) (hδs_200 : δs ≤ 1 / 200) (hτs : 0 < τ_s) (hε : 0 < ε)
    (hMbad_nn : 0 ≤ MbadZ) (hM1_eq : M1 = MbadZ + 1) (hMbad_close : MbadZ ≤ multinomBad r θ + ε / 512)
    (hδs_sieve : (4 + τ_s) / (1 - 2 * δs) ^ 2 ≤ 4 + ε / (128 * M1))
    {X0_m : ℝ} (hXm : X0_m ≤ (x : ℝ) / (Naux b x : ℝ) ^ δs)
    (hlogδ : (1 - 2 * δs) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / (Naux b x : ℝ) ^ δs))
    (hSieve_m : ∀ (Y : ℝ) (d : ℕ), 1 ≤ d → Nat.Coprime d b.natAbs → 0 ≤ Y →
      X0_m ≤ (Y + (b.natAbs : ℝ)) / (d : ℝ) →
      (((Finset.range (Nat.floor Y + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
        (4 + τ_s) * (Sb b / 2) * rho d * ((Y + (b.natAbs : ℝ)) / (d : ℝ)) /
          (Real.log ((Y + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2)
    (hocc : dist ((Nat.factorial r : ℝ) * (∑ S ∈ ((U_primes ζ B (Naux b x)).powersetCard r).filter
        (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B (Naux b x) (i : ℕ)).card)),
        ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (Naux b x : ℝ))) ^ r) MbadZ < min (1 / 2) (ε / 512))
    (hfacT : dist ((1 + 2 / ((Real.log (Naux b x : ℝ)) ^ B - 2)) ^ r *
        (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
        (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) 1 < ε / (512 * (4 + ε / (128 * M1)) * M1)) :
    let N := Naux b x
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧ Squarefree d ∧
        (d : ℝ) ≤ (N : ℝ) ^ δs ∧
        d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter
          (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card))),
      (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
    (4 * multinomBad r θ + ε / 16) * HbOdd b (r + 2) x := by
  set N := Naux b x
  let Dbad := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧ Squarefree d ∧
    (d : ℝ) ≤ (N : ℝ) ^ δs ∧
    d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter
      (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)))
  change ∑ d ∈ Dbad, _ ≤ _
  have hL0 : 0 < Real.log (x : ℝ) := by linarith
  have hLN0 : 0 < Real.log (N : ℝ) := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by have := Naux_ge b x; omega
  have h1m2δ : 0 < 1 - 2 * δs := by linarith
  have hM1 : 1 ≤ M1 := by linarith
  have hM1_pos : 0 < M1 := by linarith
  have hexp_lam : Real.exp (lam0 B N) = (Real.log (N : ℝ)) ^ B := by
    unfold lam0; rw [Real.rpow_def_of_pos hLN0, mul_comm]
  have hLB_gt2 : 2 < (Real.log (N : ℝ)) ^ B := by
    have : (4 : ℝ) ^ (12 : ℝ) ≤ (Real.log (N : ℝ)) ^ B :=
      (Real.rpow_le_rpow (by norm_num) hLN4 (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hB)
    linarith [show (4 : ℝ) ^ (12 : ℝ) = 16777216 by norm_num]
  have hLB_sub : 0 < (Real.log (N : ℝ)) ^ B - 2 := by linarith
  have hper : ∀ d ∈ Dbad,
      (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
      (4 + ε / (128 * M1)) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
        ((Sb b / 2) * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    obtain ⟨hdI, _, hcop, _, hdδs, hpfB⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hXd_ge : (x : ℝ) / (N : ℝ) ^ δs ≤ ((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ) := by
      calc (x : ℝ) / (N : ℝ) ^ δs ≤ (x : ℝ) / (d : ℝ) := div_le_div_of_nonneg_left hx0.le hd_pos hdδs
        _ ≤ ((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) b.natAbs]) hd_pos.le
    have hbd := hSieve_m (x : ℝ) d hd1 hcop (Nat.cast_nonneg x) (hXm.trans hXd_ge)
    rw [Nat.floor_natCast] at hbd
    have hlog_lo : (1 - 2 * δs) * Real.log (x : ℝ) ≤ Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ)) :=
      hlogδ.trans (Real.log_le_log (by positivity) hXd_ge)
    have hlog_inv : 1 / (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2 ≤
        (1 / (1 - 2 * δs) ^ 2) / (Real.log (x : ℝ)) ^ 2 := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 - 2 * δs) * Real.log (x : ℝ)) ^ 2)
        (pow_le_pow_left₀ (by positivity) hlog_lo 2)
      refine h1.trans_eq ?_; field_simp [h1m2δ.ne', hL0.ne']
    have hrho_le : rho d ≤ (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r := by
      unfold rho
      have hsubU := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpfB).1).1
      calc ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
          ≤ ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) := by
            refine Finset.prod_le_prod₀ (fun p hp => by
              have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
              exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
            have hlo := (Finset.mem_filter.mp (hsubU (Finset.mem_filter.mp hp).1)).2.2.1
            rw [hexp_lam] at hlo
            have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
              have : (p : ℝ) - 2 ≠ 0 := by linarith
              field_simp; ring
            rw [h1]
            have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / ((Real.log (N : ℝ)) ^ B - 2) := by
              rw [div_le_div_iff₀ (by linarith) hLB_sub]; linarith
            linarith
        _ = (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ (d.primeFactors.filter (fun p => 2 < p)).card := by rw [Finset.prod_const]
        _ ≤ (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r := by
            have hge1 : 1 ≤ 1 + 2 / ((Real.log (N : ℝ)) ^ B - 2) := by
              have : 0 ≤ 2 / ((Real.log (N : ℝ)) ^ B - 2) := by positivity
              linarith
            exact pow_le_pow_right₀ hge1 ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpfB).1).2)
    have hS0 := Sb_pos b
    have hrho_nn : 0 ≤ rho d := le_trans zero_le_one (rho_ge_one d)
    calc _ ≤ ((4 + τ_s) * (Sb b / 2) * rho d * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) *
              (1 / (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2) := by
          linarith [show (4 + τ_s) * (Sb b / 2) * rho d * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ)) /
            (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2 =
            ((4 + τ_s) * (Sb b / 2) * rho d * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) *
            (1 / (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2) by ring]
      _ ≤ ((4 + τ_s) * (Sb b / 2) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) *
            ((1 / (1 - 2 * δs) ^ 2) / (Real.log (x : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho_le (by positivity)) (by positivity))
            hlog_inv (by positivity) (by positivity)
      _ = ((4 + τ_s) / (1 - 2 * δs) ^ 2) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
            ((Sb b / 2) * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by ring
      _ ≤ (4 + ε / (128 * M1)) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
            ((Sb b / 2) * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by gcongr
  have hinv : ∑ d ∈ Dbad, (1 : ℝ) / (d : ℝ) ≤
      (MbadZ + min (1 / 2) (ε / 512)) * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
    have hinj : Set.InjOn Nat.primeFactors (↑Dbad : Set ℕ) := fun a ha b' hb' heq => by
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2.2.2.1,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb').2.2.2.1, heq]
    have hsub : Dbad.image Nat.primeFactors ⊆ ((U_primes ζ B N).powersetCard r).filter
        (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)) := by
      intro S hS; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hS; exact (Finset.mem_filter.mp hd).2.2.2.2.2
    have heq : ∑ d ∈ Dbad, (1 : ℝ) / (d : ℝ) = ∑ S ∈ Dbad.image Nat.primeFactors, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2.2.2.1]
    have h1 : ∑ d ∈ Dbad, (1 : ℝ) / (d : ℝ) ≤
        ∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    rw [Real.dist_eq] at hocc
    have h2 : (Nat.factorial r : ℝ) * (∑ S ∈ ((U_primes ζ B N).powersetCard r).filter
          (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r ≤ MbadZ + min (1 / 2) (ε / 512) := by
      linarith [(abs_lt.mp hocc).2]
    have h3 := (div_le_iff₀ (pow_pos hllN0 r)).mp h2
    have h4 : ∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (MbadZ + min (1 / 2) (ε / 512)) * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial r : ℝ))]
      linarith
    exact h1.trans h4
  rw [Real.dist_eq] at hfacT
  have hfac_up : (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
      (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
      (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ)) ≤ 1 + ε / (512 * (4 + ε / (128 * M1)) * M1) := by
    linarith [(abs_lt.mp hfacT).2]
  have hconst_le : (4 + ε / (128 * M1)) * ((1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
      (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
      (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) * (MbadZ + min (1 / 2) (ε / 512)) ≤
      4 * multinomBad r θ + ε / 16 := by
    have hA : (4 + ε / (128 * M1)) * ((1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
        (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
        (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) ≤ 4 + ε / (64 * M1) := by
      have h1 := mul_le_mul_of_nonneg_left hfac_up (by positivity : 0 ≤ 4 + ε / (128 * M1))
      have h2 : (4 + ε / (128 * M1)) * (1 + ε / (512 * (4 + ε / (128 * M1)) * M1)) =
          4 + ε / (128 * M1) + ε / (512 * M1) := by
        field_simp [show 4 + ε / (128 * M1) ≠ 0 by positivity, hM1_pos.ne']
      have h3 : ε / (128 * M1) + ε / (512 * M1) ≤ ε / (64 * M1) := by
        have : 0 < ε / (512 * M1) := by positivity
        linarith [show ε / (128 * M1) = 4 * (ε / (512 * M1)) by ring, show ε / (64 * M1) = 8 * (ε / (512 * M1)) by ring]
      linarith
    have hB' : MbadZ + min (1 / 2) (ε / 512) ≤ M1 := by linarith [min_le_left (1 / 2 : ℝ) (ε / 512)]
    have hC' : MbadZ + min (1 / 2) (ε / 512) ≤ multinomBad r θ + ε / 256 := by
      linarith [min_le_right (1 / 2 : ℝ) (ε / 512)]
    have hD' : (4 + ε / (64 * M1)) * (MbadZ + min (1 / 2) (ε / 512)) ≤ 4 * (multinomBad r θ + ε / 256) + ε / 64 := by
      have h1 : (ε / (64 * M1)) * (MbadZ + min (1 / 2) (ε / 512)) ≤ (ε / (64 * M1)) * M1 :=
        mul_le_mul_of_nonneg_left hB' (by positivity)
      have h2 : (ε / (64 * M1)) * M1 = ε / 64 := by field_simp [hM1_pos.ne']
      linarith
    have hnn_M : 0 ≤ MbadZ + min (1 / 2) (ε / 512) := by
      have : 0 ≤ min (1 / 2 : ℝ) (ε / 512) := le_min (by norm_num) (by positivity)
      linarith
    have hE' := mul_le_mul_of_nonneg_right hA hnn_M
    linarith
  have hS0 := Sb_pos b
  calc _ ≤ (4 + ε / (128 * M1)) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
        ((Sb b / 2) * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) * (∑ d ∈ Dbad, (1 : ℝ) / (d : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hper
    _ ≤ (4 + ε / (128 * M1)) * ((1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
          (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
          (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) * (MbadZ + min (1 / 2) (ε / 512)) *
          HbOdd b (r + 2) x := by
        refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
        unfold HbOdd; simp only [Nat.add_sub_cancel]; rw [div_pow]
        have hllx_ne : (Real.log (Real.log (x : ℝ))) ^ r ≠ 0 := (pow_pos hll0 r).ne'
        field_simp [hx0.ne', hL0.ne', hllx_ne]
    _ ≤ (4 * multinomBad r θ + ε / 16) * HbOdd b (r + 2) x :=
        mul_le_mul_of_nonneg_right hconst_le (by unfold HbOdd; simp only [Nat.add_sub_cancel]; positivity)

/-- Single-`x` assembly step for `pib_upper_bad`, isolated from `Mbad` definition and `Tendsto` filters. -/
private theorem pib_bad_step {b : ℤ} (hb : b ≠ 0) (hbo : Odd b) {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {ζ B δd δs τ_s MbadZ M1 ε X0_m X0_e : ℝ} {x : ℕ}
    (hB : 12 ≤ B) (hδ0 : 0 < δd) (hδs_le_δd : δs ≤ δd) (hδs_200 : δs ≤ 1 / 200)
    (hτs : 0 < τ_s) (hε : 0 < ε) (hx100 : 100 ≤ x) (hxb : b.natAbs ≤ x)
    (hL4 : 4 ≤ Real.log (x : ℝ)) (hLN4 : 4 ≤ Real.log (Naux b x : ℝ))
    (hll2 : 2 ≤ Real.log (Real.log (x : ℝ))) (hllN2 : 2 ≤ Real.log (Real.log (Naux b x : ℝ)))
    (hrat_le2 : (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r ≤ 2)
    (hMbad_nn : 0 ≤ MbadZ) (hM1_eq : M1 = MbadZ + 1) (hMbad_close : MbadZ ≤ multinomBad r θ + ε / 512)
    (hδs_sieve : (4 + τ_s) / (1 - 2 * δs) ^ 2 ≤ 4 + ε / (128 * M1))
    (hXm : X0_m ≤ (x : ℝ) / (Naux b x : ℝ) ^ δs)
    (hlogδ : (1 - 2 * δs) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / (Naux b x : ℝ) ^ δs))
    (hXe : X0_e ≤ (Naux b x : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))))
    (hSieve_m : ∀ (Y : ℝ) (d : ℕ), 1 ≤ d → Nat.Coprime d b.natAbs → 0 ≤ Y →
      X0_m ≤ (Y + (b.natAbs : ℝ)) / (d : ℝ) →
      (((Finset.range (Nat.floor Y + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
        (4 + τ_s) * (Sb b / 2) * rho d * ((Y + (b.natAbs : ℝ)) / (d : ℝ)) /
          (Real.log ((Y + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2)
    (hSieve_e : ∀ (Y : ℝ) (d : ℕ), 1 ≤ d → Nat.Coprime d b.natAbs → 0 ≤ Y →
      X0_e ≤ (Y + (b.natAbs : ℝ)) / (d : ℝ) →
      (((Finset.range (Nat.floor Y + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
        (4 + 1) * (Sb b / 2) * rho d * ((Y + (b.natAbs : ℝ)) / (d : ℝ)) /
          (Real.log ((Y + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2)
    (hlow : 2 * (Naux b x : ℝ) ^ ((1 : ℝ) / 2 + δd) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3 ∧
      (b.natAbs : ℝ) + 4 + ((x : ℝ) / (Real.log (x : ℝ)) ^ 3 + 1) ≤
        (ε / 64) * C2 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r /
          ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2))
    (hCov : ∀ d0 : ℕ, 1 ≤ d0 → (d0 : ℝ) ≤ (Naux b x : ℝ) ^ δd → Nat.Coprime d0 (Naux b x) → Squarefree d0 →
      d0.primeFactors.card = r →
      (∀ p ∈ d0.primeFactors, Real.exp (lam0 B (Naux b x)) < (p : ℝ) ∧ (p : ℝ) ≤ zz ζ (Naux b x)) →
      typfamBlk θ B r (Naux b x) (HnBlk θ B r (Naux b x) d0) →
      (∀ i ∈ Finset.Icc 1 (Bk θ B (Naux b x) r), omegaBlk B (Naux b x) i d0 ≤ 1) →
      d0 ∈ Munion θ B ζ δd r (Naux b x))
    (hDerr_le : ∑ d ∈ (Finset.Icc 1 (Naux b x)).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧
        (Naux b x : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
        (¬ Squarefree d ∨ (Naux b x : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (Naux b x : ℝ)) ^ B)),
      (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
      (ε / 64) * HbOdd b (r + 2) x)
    (hDhi_le : ∑ d ∈ (Finset.Icc 1 (Naux b x)).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧
        (Naux b x : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
        ∃ p ∈ d.primeFactors, zz ζ (Naux b x) < (p : ℝ)),
      (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
      (ε / 64) * HbOdd b (r + 2) x)
    (hocc : dist ((Nat.factorial r : ℝ) * (∑ S ∈ ((U_primes ζ B (Naux b x)).powersetCard r).filter
        (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B (Naux b x) (i : ℕ)).card)),
        ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (Naux b x : ℝ))) ^ r) MbadZ < min (1 / 2) (ε / 512))
    (h3s : dist ((∑ S ∈ ((U_primes ζ B (Naux b x)).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r (Naux b x) S),
        ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (Naux b x : ℝ))) ^ r) 0 <
      (ε / 64) / ((20 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r) * (Nat.factorial r : ℝ)))
    (hfacT : dist ((1 + 2 / ((Real.log (Naux b x : ℝ)) ^ B - 2)) ^ r *
        (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
        (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) 1 < ε / (512 * (4 + ε / (128 * M1)) * M1)) :
    (((Finset.range (x + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 2 ∧
        ∀ a' ∈ Munion θ B ζ δd r (Naux b x), ¬ ((2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime ∧
          (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < ((Int.natAbs ((p : ℤ) - b) / (2 * a') : ℕ) : ℝ)))).card : ℝ) ≤
      (4 * multinomBad r θ + ε / 8) * HbOdd b (r + 2) x := by
  set N := Naux b x
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
  have hNge : x + b.natAbs + 1 ≤ N := Naux_ge b x
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 1 ≤ N by omega
  have hL0 : 0 < Real.log (x : ℝ) := by linarith
  have hLN0 : 0 < Real.log (N : ℝ) := by linarith
  have hll0 : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  have hllN0 : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hexp_lam : Real.exp (lam0 B N) = (Real.log (N : ℝ)) ^ B := by
    unfold lam0; rw [Real.rpow_def_of_pos hLN0, mul_comm]
  have hLB_gt2 : (2 : ℝ) < (Real.log (N : ℝ)) ^ B := by
    have : (4 : ℝ) ^ (12 : ℝ) ≤ (Real.log (N : ℝ)) ^ B :=
      (Real.rpow_le_rpow (by norm_num) hLN4 (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hB)
    linarith [show (4 : ℝ) ^ (12 : ℝ) = 16777216 by norm_num]
  let Derr := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧
    (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
    (¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (N : ℝ)) ^ B))
  let Dhi := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧
    (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
    ∃ p ∈ d.primeFactors, zz ζ N < (p : ℝ))
  let Dnon3 := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧ Squarefree d ∧
    (d : ℝ) ≤ (N : ℝ) ^ δs ∧
    (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
    d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S))
  let Dbad := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧ Squarefree d ∧
    (d : ℝ) ≤ (N : ℝ) ^ δs ∧
    d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter
      (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)))
  let P_p : ℕ → Prop := fun p =>
    ∀ a' ∈ Munion θ B ζ δd r N, ¬ ((2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
      (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime ∧
      (N : ℝ) ^ ((1 : ℝ) / 2) < ((Int.natAbs ((p : ℤ) - b) / (2 * a') : ℕ) : ℝ))
  have hsplit := split_shift_maxPrime_odd hbo (by omega : 10 ≤ x) (by omega : 1 ≤ r) P_p ((Dbad ∪ Dnon3) ∪ (Derr ∪ Dhi))
    fun p hpx hpr hpb hp2 hgt hcf hPp => by
      obtain ⟨h2m, hm'_pos, hcf'⟩ := cardFactors_div_two_of_odd hbo hpr hp2 hpb hcf
      set m := Int.natAbs ((p : ℤ) - b)
      set m' := m / 2
      have hm'R : (2 : ℝ) * (m' : ℝ) = (m : ℝ) := by
        have : 2 * m' = m := Nat.mul_div_cancel' h2m
        exact_mod_cast this
      have hNhalf_le : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + δd) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hm'2 : 2 ≤ m' := by
        have h1 : (2 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 9 ≤ N by omega
          calc (2 : ℝ) < (9 : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) h9 (by norm_num)
        exact_mod_cast (by linarith [hlow.1, hgt, hm'R, hNhalf_le] : (2 : ℝ) ≤ (m' : ℝ))
      obtain ⟨q, hqp, hqdvd, hle_pow, hd1, hdcf⟩ := exists_maxPrime_factor hm'2 hcf'
      set d := m' / q
      have hm_posZ : (0 : ℤ) < (p : ℤ) - b := by
        have : (b.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hpb
        linarith [Int.le_natAbs (a := b)]
      have hm_le_xab : m ≤ x + b.natAbs := by
        have hZ : (m : ℤ) = (p : ℤ) - b := Int.natAbs_of_nonneg hm_posZ.le
        have h1 : (m : ℤ) ≤ (x : ℤ) + (b.natAbs : ℤ) := by
          have : -b ≤ (b.natAbs : ℤ) := by omega
          have : (p : ℤ) ≤ (x : ℤ) := by exact_mod_cast hpx
          linarith
        exact_mod_cast h1
      have hm'_le_xab : m' ≤ x + b.natAbs := (Nat.div_le_self m 2).trans hm_le_xab
      have hd_leN : d ≤ N := (Nat.div_le_self _ _).trans (hm'_le_xab.trans (by omega))
      have hd_cop : Nat.Coprime d b.natAbs := by
        refine Nat.coprime_iff_gcd_eq_one.mpr ?_
        by_contra hne
        obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd hne
        have hlb : l ∣ b.natAbs := hlg.trans (Nat.gcd_dvd_right d b.natAbs)
        have hlbZ : (l : ℤ) ∣ b := Int.natCast_dvd.mpr hlb
        have hlm' : l ∣ m' := (hlg.trans (Nat.gcd_dvd_left d b.natAbs)).trans (Nat.div_dvd_of_dvd hqdvd)
        have hlm : l ∣ m := hlm'.trans (Nat.div_dvd_of_dvd h2m)
        have hlmZ : (l : ℤ) ∣ (p : ℤ) - b := by rw [← Int.natAbs_of_nonneg hm_posZ.le]; exact Int.natCast_dvd_natCast.mpr hlm
        have hlpZ : (l : ℤ) ∣ (p : ℤ) := by have := dvd_add hlmZ hlbZ; simpa using this
        have hlp : l ∣ p := Int.natCast_dvd_natCast.mp hlpZ
        have hpeq : l = p := (Nat.prime_dvd_prime_iff_eq hl hpr).mp hlp
        have hple : p ≤ b.natAbs := hpeq ▸ Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hlb
        omega
      have hNd_ge : (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) := by
        have hq_ge : (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (q : ℝ) := by
          have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((q : ℝ)) ^ (r + 1) := by
            have hm_le : (m' : ℝ) ≤ ((q : ℝ)) ^ (r + 1) := by exact_mod_cast hle_pow
            linarith [hlow.1, hgt, hm'R, hNhalf_le]
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) h1 (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1))
          rw [← Real.rpow_mul hN0.le, ← Real.rpow_natCast (q : ℝ) (r + 1), ← Real.rpow_mul (Nat.cast_nonneg q)] at h2
          have hrew1 : ((1 : ℝ) / 2) * (1 / ((r : ℝ) + 1)) = 1 / (2 * ((r : ℝ) + 1)) := by rw [one_div_mul_one_div]
          have hrew2 : ((r + 1 : ℕ) : ℝ) * (1 / ((r : ℝ) + 1)) = 1 := by
            push_cast; field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]
          rwa [hrew1, hrew2, Real.rpow_one] at h2
        have hq_le : (q : ℝ) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
          have hmul : q * d ≤ x + b.natAbs := by dsimp only [d]; rw [Nat.mul_div_cancel' hqdvd]; exact hm'_le_xab
          exact_mod_cast hmul
        exact hq_ge.trans hq_le
      refine ⟨q, hqp, hqdvd, ?_, hle_pow⟩
      by_cases herr_c : ¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ l ∈ d.primeFactors, (l : ℝ) ≤ (Real.log (N : ℝ)) ^ B
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hNd_ge, herr_c⟩))
      · push Not at herr_c
        obtain ⟨hsq, hdδs, hlo_pf⟩ := herr_c
        by_cases hhi_c : ∃ l ∈ d.primeFactors, zz ζ N < (l : ℝ)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hNd_ge, hhi_c⟩))
        · push Not at hhi_c
          have hd_odd : ¬ 2 ∣ d := by
            intro h2d
            have h2pf : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, by omega⟩
            have h2gt := hlo_pf 2 h2pf
            norm_num at h2gt; linarith
          have hd_copN : Nat.Coprime d N := Naux_coprime_of_odd b x d hd_odd
          have hpf_card : d.primeFactors.card = r := by
            have hnd' := (Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hsq
            rw [Nat.primeFactors, List.toFinset_card_of_nodup hnd', ← cardFactors_eq_length, hdcf]
          have hpf_U : d.primeFactors ∈ (U_primes ζ B N).powersetCard r := by
            refine Finset.mem_powersetCard.mpr ⟨fun l hl => ?_, hpf_card⟩
            have hlpr := Nat.prime_of_mem_primeFactors hl
            have hlnd : ¬ l ∣ N := fun hdiv => hlpr.ne_one (Nat.eq_one_of_dvd_coprimes hd_copN (Nat.dvd_of_mem_primeFactors hl) hdiv)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlpr.one_lt.le, Nat.le_floor (hhi_c l hl)⟩,
              hlpr, hexp_lam.symm ▸ hlo_pf l hl, hlnd⟩
          by_cases h3 : is3SepBlk θ B r N d.primeFactors
          · refine Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hsq, hdδs,
                Finset.mem_filter.mpr ⟨hpf_U, ?_⟩⟩))
            by_contra hgood
            obtain ⟨htyp, hom⟩ := good_3sep_typ_and_omega hr hθ_mono (by linarith) (by linarith) hpf_U h3 hgood
            rw [Nat.prod_primeFactors_of_squarefree hsq] at htyp hom
            have hd_leδd : (d : ℝ) ≤ (N : ℝ) ^ δd := hdδs.trans (Real.rpow_le_rpow_of_exponent_le hN1 hδs_le_δd)
            have hdM : d ∈ Munion θ B ζ δd r N := hCov d hd1 hd_leδd hd_copN hsq hpf_card
              (fun l hl => ⟨hexp_lam.symm ▸ hlo_pf l hl, hhi_c l hl⟩) htyp hom
            have hmul_2dq : (2 * d) * q = m := by
              calc (2 * d) * q = 2 * (q * d) := by ring
                _ = 2 * m' := by rw [Nat.mul_div_cancel' hqdvd]
                _ = m := Nat.mul_div_cancel' h2m
            have hback : m / (2 * d) = q := Nat.div_eq_of_eq_mul_right (by omega) hmul_2dq.symm
            have hq_gt : (N : ℝ) ^ ((1 : ℝ) / 2) < ((m / (2 * d) : ℕ) : ℝ) := by
              rw [hback]
              have hdq : ((d : ℝ) * (q : ℝ)) = (m' : ℝ) := by
                rw [← Nat.cast_mul, mul_comm, Nat.mul_div_cancel' hqdvd]
              have h1 : (N : ℝ) ^ ((1 : ℝ) / 2 + δd) < (d : ℝ) * (q : ℝ) := by linarith only [hlow.1, hgt, hm'R, hdq]
              have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + δd) := by
                rw [Real.rpow_add hN0]; exact mul_le_mul_of_nonneg_left hd_leδd (Real.rpow_nonneg hN0.le _)
              have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
              have h3 : (N : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) < (q : ℝ) * (d : ℝ) := by linarith only [h1, h2, mul_comm (d : ℝ) (q : ℝ)]
              exact lt_of_mul_lt_mul_right h3 hdpos.le
            have hback_pr : (m / (2 * d)).Prime := by rwa [hback]
            exact hPp d hdM ⟨⟨q, hmul_2dq.symm⟩, hback_pr, hq_gt⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hsq, hdδs, hNd_ge,
                Finset.mem_filter.mpr ⟨hpf_U, h3⟩⟩))
  have hDnon3_le := pib_bad_Dnon3_le (b := b) (δs := δs) hr hx0 hxb hL0 hll0 hllN0 hε hrat_le2 hXe hSieve_e h3s
  have hDbad_le := pib_bad_Dbad_le (b := b) hx0 hL4 hLN4 hll0 hllN0 hB hδs_200 hτs hε
    hMbad_nn hM1_eq hMbad_close hδs_sieve hXm hlogδ hSieve_m hocc hfacT
  have hLow_H : (b.natAbs : ℝ) + 4 + ((x : ℝ) / (Real.log (x : ℝ)) ^ 3 + 1) ≤ (ε / 64) * HbOdd b (r + 2) x := by
    refine hlow.2.trans ?_
    unfold HbOdd; simp only [Nat.add_sub_cancel]
    have hSge := Sb_div_two_ge_C2 b
    have h1 : (ε / 64) * C2 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r /
        ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) =
        (ε / 64) * (C2 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r /
          ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2)) := by ring
    rw [h1]; gcongr
  have hunion_le : ∀ A B' : Finset ℕ,
      ∑ d ∈ A ∪ B', (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) ≤
      ∑ d ∈ A, (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) +
      ∑ d ∈ B', (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) := fun A B' => by
    have := Finset.sum_union_inter (s₁ := A) (s₂ := B')
      (f := fun d => (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ))
    have hnn : 0 ≤ ∑ d ∈ A ∩ B', (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ (2 * d) ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * d)).Prime)).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hU1 := hunion_le (Dbad ∪ Dnon3) (Derr ∪ Dhi)
  have hU2 := hunion_le Dbad Dnon3
  have hU3 := hunion_le Derr Dhi
  have hHnn : 0 ≤ HbOdd b (r + 2) x := by unfold HbOdd; simp only [Nat.add_sub_cancel]; have := Sb_pos b; positivity
  linarith

private theorem pib_bad_low_ev (b : ℤ) (r : ℕ) {δd ε : ℝ} (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      2 * (Naux b x : ℝ) ^ ((1 : ℝ) / 2 + δd) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3 ∧
      (b.natAbs : ℝ) + 4 + ((x : ℝ) / (Real.log (x : ℝ)) ^ 3 + 1) ≤
        (ε / 64) * C2 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r /
          ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlo := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < 1 / 2 - δd by linarith)).bound
    (by norm_num : (0 : ℝ) < 1 / 8)
  have hL_big : ∀ᶠ x : ℕ in atTop, 128 * (Nat.factorial r : ℝ) / (ε * C2) + 2 ≤ Real.log (x : ℝ) :=
    hlog.eventually (eventually_ge_atTop _)
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop).eventually hlo,
    hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (max (b.natAbs + 10) 10), hL_big,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((b.natAbs : ℝ) + 5))] with x hbx hL4 hll1 hx hLb hx12
  have hxb : b.natAbs + 10 ≤ x := (le_max_left _ _).trans hx
  have hx10 : 10 ≤ x := (le_max_right _ _).trans hx
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
  have hL0 : 0 < Real.log (x : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
    show Real.log (x : ℝ) ^ (3 : ℝ) = Real.log (x : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ 3] at hbx
  have hNle4x : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
    have := Naux_le b x; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
  have hNpow : (Naux b x : ℝ) ^ ((1 : ℝ) / 2 + δd) ≤ 4 * (x : ℝ) ^ ((1 : ℝ) / 2 + δd) := by
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2 + δd) ≤ 4 := by
      conv_rhs => rw [← Real.rpow_one (4 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc _ ≤ (4 * (x : ℝ)) ^ ((1 : ℝ) / 2 + δd) := Real.rpow_le_rpow (Nat.cast_nonneg _) hNle4x (by positivity)
      _ = (4 : ℝ) ^ ((1 : ℝ) / 2 + δd) * (x : ℝ) ^ ((1 : ℝ) / 2 + δd) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 4 * (x : ℝ) ^ ((1 : ℝ) / 2 + δd) := mul_le_mul_of_nonneg_right h4 (by positivity)
  have hpow : 2 * (Naux b x : ℝ) ^ ((1 : ℝ) / 2 + δd) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hL0 3)]
    calc (2 * (Naux b x : ℝ) ^ ((1 : ℝ) / 2 + δd)) * Real.log (x : ℝ) ^ 3
        ≤ (2 * (4 * (x : ℝ) ^ ((1 : ℝ) / 2 + δd))) * ((1 / 8 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 2 - δd)) :=
          mul_le_mul (by linarith) hbx (pow_nonneg hL0.le 3) (by positivity)
      _ = (x : ℝ) ^ ((1 : ℝ) / 2 + δd) * (x : ℝ) ^ ((1 : ℝ) / 2 - δd) := by ring
      _ = (x : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  refine ⟨hpow, ?_⟩
  have hC2 := C2_pos
  have hll_r : (1 : ℝ) ≤ (Real.log (Real.log (x : ℝ))) ^ r := one_le_pow₀ hll1
  have hba_le : (b.natAbs : ℝ) + 5 ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3 := by
    have h1 : (x : ℝ) ^ ((1 : ℝ) / 2) ≤ (Naux b x : ℝ) ^ ((1 : ℝ) / 2 + δd) := by
      have h1a : (x : ℝ) ^ ((1 : ℝ) / 2) ≤ (Naux b x : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hx0.le (by exact_mod_cast le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x)) (by norm_num)
      have h1b : (Naux b x : ℝ) ^ ((1 : ℝ) / 2) ≤ (Naux b x : ℝ) ^ ((1 : ℝ) / 2 + δd) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ Naux b x by have := Naux_ge b x; omega) (by linarith)
      exact h1a.trans h1b
    change (b.natAbs : ℝ) + 5 ≤ (x : ℝ) ^ ((1 : ℝ) / 2) at hx12
    linarith only [hx12, h1, hpow]
  have h2div : 2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 3) ≤
      (ε / 64) * C2 * (x : ℝ) * 1 / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity : 0 < (Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2)]
    have h128 : 128 * (Nat.factorial r : ℝ) ≤ ε * C2 * Real.log (x : ℝ) := by
      have := mul_le_mul_of_nonneg_left hLb (show 0 ≤ ε * C2 by positivity)
      have hrew : ε * C2 * (128 * (Nat.factorial r : ℝ) / (ε * C2) + 2) = 128 * (Nat.factorial r : ℝ) + 2 * ε * C2 := by
        field_simp [hε.ne', hC2.ne']
      linarith [show 0 ≤ 2 * ε * C2 by positivity]
    have hrew : 2 * ((x : ℝ) / Real.log (x : ℝ) ^ 3) * ((Nat.factorial r : ℝ) * Real.log (x : ℝ) ^ 2) =
        (2 * (Nat.factorial r : ℝ)) * (x : ℝ) / Real.log (x : ℝ) := by field_simp [hL0.ne']
    rw [hrew, div_le_iff₀ hL0]
    nlinarith [hx0]
  have hmono : (ε / 64) * C2 * (x : ℝ) * 1 / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) ≤
      (ε / 64) * C2 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
    gcongr
  linarith

private theorem pib_bad_sieve_const {ε M1 δs : ℝ} (hε : 0 < ε) (hM1 : 0 < M1)
    (_hδs0 : 0 < δs) (hδs_200 : δs ≤ 1 / 200)
    (hδs_hi : δs ≤ ε / (2048 * (4 + ε / (256 * M1)) * M1)) :
    (4 + ε / (256 * M1)) / (1 - 2 * δs) ^ 2 ≤ 4 + ε / (128 * M1) := by
  let τ_s : ℝ := ε / (256 * M1)
  have h2 : 1 - 4 * δs ≤ (1 - 2 * δs) ^ 2 := by nlinarith [sq_nonneg δs]
  have hpos : 0 < (1 - 2 * δs) ^ 2 := pow_pos (by linarith) 2
  rw [div_le_iff₀ hpos]
  have h3 : (4 + ε / (128 * M1)) * (1 - 4 * δs) ≤ (4 + ε / (128 * M1)) * (1 - 2 * δs) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 4 * δs * (4 + ε / (128 * M1)) ≤ ε / (256 * M1) := by
    have hA : 4 + ε / (128 * M1) ≤ 2 * (4 + τ_s) := by
      dsimp [τ_s]; linarith [show ε / (128 * M1) = 2 * (ε / (256 * M1)) by ring]
    have hB' : 4 * δs * (2 * (4 + τ_s)) ≤ 8 * (ε / (2048 * (4 + τ_s) * M1)) * (4 + τ_s) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδs_hi (by norm_num : (0 : ℝ) ≤ 4))
        (show 0 ≤ 2 * (4 + τ_s) by positivity)
      linarith
    have hC' : 8 * (ε / (2048 * (4 + τ_s) * M1)) * (4 + τ_s) = ε / (256 * M1) := by
      field_simp [show (4 + τ_s) ≠ 0 by positivity, hM1.ne']; ring
    have hD' : 4 * δs * (4 + ε / (128 * M1)) ≤ 4 * δs * (2 * (4 + τ_s)) := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have h5 : (4 + ε / (128 * M1)) - (4 + τ_s) = ε / (256 * M1) := by dsimp [τ_s]; ring
  nlinarith

private def MbadFnSb (r : ℕ) (θ : ℕ → ℝ) (ζ : ℝ) : ℝ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
    if (∑ i : Fin r, v i) ≤ r ∧ isBadOcc r v then
      multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (ζ - θ r) v
    else 0

set_option maxHeartbeats 800000 in
/-- Two-linear-sieve upper bound on primes `p ≤ x` with `Ω(|p - b|) = r + 2` NOT represented by `Munion` at `Naux b x`. -/
theorem pib_upper_bad_odd {b : ℤ} (hb : b ≠ 0) (hbo : Odd b)
    {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ0 : ∀ k < 7, θ k = 0) (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k)
    (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ₀ : ℝ, (1 : ℝ) / 2 ≤ ζ₀ ∧ ζ₀ < 1 ∧ ∀ ζ : ℝ, ζ₀ ≤ ζ → ζ < 1 →
      ∀ B δd : ℝ, 12 ≤ B → 0 < δd → δd ≤ 1 / 200 →
        ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
          (((Finset.range (x + 1)).filter (fun p : ℕ =>
              Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 2 ∧
              ∀ a' ∈ Munion θ B ζ δd r (Naux b x), ¬ ((2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
                (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime ∧
                (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < ((Int.natAbs ((p : ℤ) - b) / (2 * a') : ℕ) : ℝ)))).card : ℝ) ≤
            (4 * multinomBad r θ + ε / 8) * HbOdd b (r + 2) x := by
  have hMbad_eq1 : MbadFnSb r θ 1 = multinomBad r θ := by
    unfold MbadFnSb multinomBad
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : isBadOcc r v
    · rw [ite_eq_left ⟨h.1, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun hx => h hx.2), ite_eq_right h]
  have hcont : Continuous (MbadFnSb r θ) := by
    unfold MbadFnSb multinomTerm
    refine continuous_finset_sum_sb _ _ fun v _ => ?_
    by_cases h : (∑ i : Fin r, v i) ≤ r ∧ isBadOcc r v
    · simp only [ite_eq_left h]; fun_prop
    · simp only [ite_eq_right h]; exact continuous_const
  obtain ⟨δζ, hδζ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 1)) (ε / 512) (by positivity)
  let K_hi : ℝ := (10 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r) * (Nat.factorial r : ℝ) * (2 * (2 : ℝ) ^ (r - 1))
  have hKhi0 : 0 < K_hi := by positivity
  let gap_ζ : ℝ := min (min (δζ / 2) (1 / 4)) ((ε / 128) / K_hi)
  have hgap0 : 0 < gap_ζ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  let ζ₀ := max ((1 : ℝ) / 2) (1 - gap_ζ)
  refine ⟨ζ₀, le_max_left _ _, max_lt (by norm_num) (by linarith), fun ζ hζ₀ hζ1 B δd hB hδ0 hδhi => ?_⟩
  have hζlo : (1 : ℝ) / 2 ≤ ζ := (le_max_left _ _).trans hζ₀
  have h1mζ : 1 - ζ ≤ gap_ζ := by linarith [(le_max_right ((1 : ℝ) / 2) (1 - gap_ζ)).trans hζ₀]
  have hMbad_close : MbadFnSb r θ ζ ≤ multinomBad r θ + ε / 512 := by
    have hdist : dist ζ 1 < δζ := by
      rw [Real.dist_eq, abs_of_neg (by linarith : ζ - 1 < 0)]
      have : gap_ζ ≤ δζ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hb' := hball hdist; rw [Real.dist_eq, hMbad_eq1] at hb'
    linarith [(abs_lt.mp hb').2]
  have hMbad_nn : 0 ≤ MbadFnSb r θ ζ := by
    unfold MbadFnSb multinomTerm
    refine Finset.sum_nonneg fun v _ => ?_
    split_ifs with hv
    · have hθ_le : ∀ i : Fin r, 0 ≤ θ ((i : ℕ) + 1) - θ (i : ℕ) := fun i => by
        by_cases h6 : (i : ℕ) < 6
        · rw [hθ0 ((i : ℕ) + 1) (by omega), hθ0 (i : ℕ) (by omega)]; norm_num
        · by_cases heq : (i : ℕ) = 6
          · rw [heq, hθ0 6 (by norm_num), sub_zero]; exact (hθ_pos 7 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)).le
          · linarith [hθ_mono (i : ℕ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      have hζθ : 0 ≤ ζ - θ r := by linarith [hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩), gamma_lt_half r]
      exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => pow_nonneg (hθ_le i) _)) (pow_nonneg hζθ _)
    · exact le_rfl
  have hhi_small : K_hi * (1 - ζ) ≤ (ε / 64) / 2 := by
    have h1 : 1 - ζ ≤ (ε / 128) / K_hi := h1mζ.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hKhi0.le
    rw [mul_div_cancel₀ _ hKhi0.ne'] at h2; linarith
  let M1 : ℝ := MbadFnSb r θ ζ + 1
  have hM1 : 1 ≤ M1 := by dsimp [M1]; linarith
  have hM1_pos : 0 < M1 := by linarith
  let τ_s : ℝ := ε / (256 * M1)
  let δs : ℝ := min δd (min (1 / 200) (ε / (2048 * (4 + τ_s) * M1)))
  have hδs0 : 0 < δs := lt_min hδ0 (lt_min (by norm_num) (by positivity))
  have hδs_le_δd : δs ≤ δd := min_le_left _ _
  have hδs_200 : δs ≤ 1 / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_sieve : (4 + τ_s) / (1 - 2 * δs) ^ 2 ≤ 4 + ε / (128 * M1) :=
    pib_bad_sieve_const hε hM1_pos hδs0 hδs_200 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨X0_m, _, hSieve_m⟩ := two_linear_sieve_shift_odd hb hbo τ_s (by positivity)
  obtain ⟨X0_e, _, hSieve_e⟩ := two_linear_sieve_shift_odd hb hbo 1 one_pos
  obtain ⟨x_err, hErr⟩ := sieve_shift_universal_err_o_odd hb hbo (show 1 ≤ r by omega)
    (by linarith : 1 ≤ B) hδs0 (by linarith) (τ := ε / 64) (by positivity)
  obtain ⟨x_hi, hHi⟩ := sieve_shift_high_prime_le_odd hb hbo (show 1 ≤ r by omega) hζlo hζ1
    (τ := ε / 64) (by positivity) hhi_small
  obtain ⟨N_mu, hMu⟩ := Munion_properties hr hθ_pos hθ_lt hθ_mono hB hζlo hζ1 hδ0 hδhi (η := 1 / 4) (by norm_num) le_rfl
  have hocc_tend : Tendsto (fun x : ℕ => (Nat.factorial r : ℝ) * (∑ S ∈ ((U_primes ζ B (Naux b x)).powersetCard r).filter
      (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B (Naux b x) (i : ℕ)).card)),
      ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (Naux b x : ℝ))) ^ r) atTop (nhds (MbadFnSb r θ ζ)) :=
    (tendsto_powersetCard_occ_sum hr hθ0 hθ_pos hθ_lt hθ_mono (by linarith : 2 ≤ B) hζlo (isBadOcc r)).comp (Naux_tendsto b)
  have h3sep_tend := (tendsto_non3Sep_zero hr hθ_pos hθ_lt (by linarith : 2 ≤ B) hζlo hζ1).comp (Naux_tendsto b)
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlogN : Tendsto (fun x : ℕ => Real.log (Naux b x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))
  have hllN : Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  have hfac_tend : Tendsto (fun x : ℕ =>
      (1 + 2 / ((Real.log (Naux b x : ℝ)) ^ B - 2)) ^ r *
      (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
      (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) atTop (nhds 1) := by
    have hLB : Tendsto (fun x : ℕ => (Real.log (Naux b x : ℝ)) ^ B - 2) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < B)).comp hlogN).atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun x : ℕ => (1 + 2 / ((Real.log (Naux b x : ℝ)) ^ B - 2)) ^ r) atTop (nhds 1) := by
      convert ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hLB)).pow r using 1
      norm_num
    have h2 : Tendsto (fun x : ℕ => (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r) atTop (nhds 1) := by
      convert (ll_Naux_ratio_tendsto b).pow r using 1; simp
    have h3 : Tendsto (fun x : ℕ => (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) atTop (nhds 1) := by
      have ha : Tendsto (fun x : ℕ => 1 + (b.natAbs : ℝ) / (x : ℝ)) atTop (nhds 1) := by
        convert (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) using 1
        norm_num
      refine ha.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      field_simp [hx0.ne']
    convert (h1.mul h2).mul h3 using 1; simp
  have hrat_tend : Tendsto (fun x : ℕ => (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r)
      atTop (nhds 1) := by convert (ll_Naux_ratio_tendsto b).pow r using 1; simp
  have hlog_δs : ∀ᶠ x : ℕ in atTop,
      X0_m ≤ (x : ℝ) / (Naux b x : ℝ) ^ δs ∧ (1 - 2 * δs) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / (Naux b x : ℝ) ^ δs) := by
    have h1 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - δs by linarith)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 * X0_m))
    have h2 := hlog.eventually (eventually_ge_atTop (Real.log 4 / δs + 1))
    filter_upwards [h1, h2, eventually_ge_atTop (max (b.natAbs + 10) 10)] with x h1x h2x hx
    have hxb : b.natAbs + 10 ≤ x := (le_max_left _ _).trans hx
    have hx10 : 10 ≤ x := (le_max_right _ _).trans hx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hNle4x : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
      have := Naux_le b x; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
    have hNδ : (Naux b x : ℝ) ^ δs ≤ 4 * (x : ℝ) ^ δs := by
      have h4δ : (4 : ℝ) ^ δs ≤ 4 := by
        conv_rhs => rw [← Real.rpow_one (4 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (Naux b x : ℝ) ^ δs ≤ (4 * (x : ℝ)) ^ δs := Real.rpow_le_rpow (Nat.cast_nonneg _) hNle4x hδs0.le
        _ = (4 : ℝ) ^ δs * (x : ℝ) ^ δs := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 4 * (x : ℝ) ^ δs := mul_le_mul_of_nonneg_right h4δ (Real.rpow_nonneg hx0.le _)
    have hfrac : (x : ℝ) ^ (1 - δs) / 4 ≤ (x : ℝ) / (Naux b x : ℝ) ^ δs := by
      rw [div_le_div_iff₀ (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast show 0 < Naux b x by have := Naux_ge b x; omega) _)]
      calc (x : ℝ) ^ (1 - δs) * (Naux b x : ℝ) ^ δs ≤ (x : ℝ) ^ (1 - δs) * (4 * (x : ℝ) ^ δs) :=
            mul_le_mul_of_nonneg_left hNδ (Real.rpow_nonneg hx0.le _)
        _ = 4 * ((x : ℝ) ^ (1 - δs) * (x : ℝ) ^ δs) := by ring
        _ = (x : ℝ) * 4 := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]; ring
    refine ⟨by change 4 * X0_m ≤ (x : ℝ) ^ (1 - δs) at h1x; linarith only [h1x, hfrac], ?_⟩
    have hlg : Real.log ((x : ℝ) ^ (1 - δs) / 4) ≤ Real.log ((x : ℝ) / (Naux b x : ℝ) ^ δs) :=
      Real.log_le_log (by positivity) hfrac
    rw [Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' (by norm_num), Real.log_rpow hx0] at hlg
    have hmul := mul_le_mul_of_nonneg_left h2x hδs0.le
    have hrew : δs * (Real.log 4 / δs + 1) = Real.log 4 + δs := by field_simp [hδs0.ne']
    linarith
  have hlow_ev := pib_bad_low_ev b r hδ0 hδhi hε
  let K_e : ℝ := 20 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r
  have hpos_fac : 0 < ε / (512 * (4 + ε / (128 * M1)) * M1) := by
    have h4 : 0 < 4 + ε / (128 * M1) := by linarith [div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 128) hM1_pos)]
    exact div_pos hε (mul_pos (mul_pos (by norm_num) h4) hM1_pos)
  have hcomb : ∀ᶠ x : ℕ in atTop,
      (((Finset.range (x + 1)).filter (fun p : ℕ =>
          Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 2 ∧
          ∀ a' ∈ Munion θ B ζ δd r (Naux b x), ¬ ((2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime ∧
            (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < ((Int.natAbs ((p : ℤ) - b) / (2 * a') : ℕ) : ℝ)))).card : ℝ) ≤
        (4 * multinomBad r θ + ε / 8) * HbOdd b (r + 2) x := by
    filter_upwards [eventually_ge_atTop (max (max x_err x_hi) (max (b.natAbs + 100) 100)),
      (Naux_tendsto b).eventually (eventually_ge_atTop N_mu),
      hlog.eventually (eventually_ge_atTop (4 : ℝ)), hlogN.eventually (eventually_ge_atTop (4 : ℝ)),
      hll.eventually (eventually_ge_atTop (2 : ℝ)), hllN.eventually (eventually_ge_atTop (2 : ℝ)),
      hlog_δs,
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * ((r : ℝ) + 1)))).comp
        (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))).eventually (eventually_ge_atTop X0_e),
      hlow_ev,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hocc_tend (min (1 / 2) (ε / 512)) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp h3sep_tend ((ε / 64) / (K_e * (Nat.factorial r : ℝ))) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hfac_tend (ε / (512 * (4 + ε / (128 * M1)) * M1)) hpos_fac),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hrat_tend (1 : ℝ) one_pos)]
      with x hx hNmu hL4 hLN4 hll2 hllN2 hlogδ hXe hlow hocc h3s hfac hrat
    have hxerr : x_err ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
    have hxhi : x_hi ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
    have hx100 : 100 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hxb : b.natAbs ≤ x := by have := (le_max_left _ _).trans ((le_max_right _ _).trans hx); omega
    have hrat_le2 : (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r ≤ 2 := by
      rw [Real.dist_eq] at hrat; linarith [(abs_lt.mp hrat).2]
    exact pib_bad_step hb hbo hr hθ_mono hB hδ0 hδs_le_δd hδs_200 (by positivity : 0 < τ_s) hε
      hx100 hxb hL4 hLN4 hll2 hllN2 hrat_le2 hMbad_nn rfl hMbad_close hδs_sieve
      hlogδ.1 hlogδ.2 hXe hSieve_m hSieve_e hlow
      (hMu (Naux b x) hNmu).2.2.2.2.2 (hErr x hxerr) (hHi x hxhi) hocc h3s hfac
  exact eventually_atTop.mp hcomb

end

end KcOmegaShiftOdd
