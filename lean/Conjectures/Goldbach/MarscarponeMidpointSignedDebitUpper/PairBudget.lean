import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.AllErrors
import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.SquareLoss

namespace SignedDebit
open Finset Filter MidpointRows MidpointWindow MidpointSeed
open scoped Classical
noncomputable section

def large (N d : ℕ) :=
  d.primeFactors.filter fun p : ℕ => (N:ℝ)^cutoff ≤ (p:ℝ)

theorem large_card {N d : ℕ} (hN : 2 ≤ N) (hd : d ≤ N) : (large N d).card ≤ 20 := by
  by_cases h : d = 0
  · simp [large,h]
  have hx : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hsub : large N d ⊆ d.primeFactors := filter_subset _ _
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero h)
    ((prod_dvd_prod_of_subset (large N d) d.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd d))
  have hl : ((N:ℝ)^cutoff)^((large N d).card) ≤ (N:ℝ) := by
    calc
      _ = ∏ _p ∈ large N d, (N:ℝ)^cutoff := by rw [prod_const]
      _ ≤ ∏ p ∈ large N d, (p:ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ h => (mem_filter.mp h).2)
      _ ≤ N := by
        have hcast := Nat.cast_le (α := ℝ) |>.mpr (hprod.trans hd)
        simpa only [Nat.cast_prod,id_eq] using hcast
  by_contra! hc
  have hu := pow_lt_pow_right₀ (Real.one_lt_rpow hx (by norm_num [cutoff] : 0 < cutoff)) hc
  have hi : ((N:ℝ)^cutoff)^20 = N := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num [cutoff]
  exact (not_lt_of_ge hl) (hi.symm.trans_lt hu)

def taggedSum (N : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (r t : ℕ) :=
  ∑ d ∈ s, if r ∈ large N d ∧ t ∈ large N d then f d else 0

theorem tagged_nonneg {N r t : ℕ} {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d) :
    0 ≤ taggedSum N s f r t :=
  sum_nonneg fun d _ => ite_nonneg (hf d) le_rfl

theorem pair_multiplicity {N : ℕ} (hN : 2 ≤ N) (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ≤ N) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d)
    (R : Finset ℕ) (T : ℕ → Finset ℕ) :
    (∑ r ∈ R, ∑ t ∈ T r, taggedSum N s f r t) ≤ 400 * ∑ d ∈ s, f d := by
  unfold taggedSum
  simp_rw [show ∀ r, (∑ t ∈ T r, ∑ d ∈ s,
      if r ∈ large N d ∧ t ∈ large N d then f d else 0) =
      ∑ d ∈ s, ∑ t ∈ T r, if r ∈ large N d ∧ t ∈ large N d then f d else 0
      from fun _ => sum_comm]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d hd
  have hc : ((large N d).card:ℝ) ≤ 20 := by exact_mod_cast large_card hN (hs d hd)
  have hc' (S : Finset ℕ) : ((S.filter fun p => p ∈ large N d).card:ℝ) ≤ 20 :=
    le_trans (by exact_mod_cast card_le_card (show S.filter (fun p => p ∈ large N d) ⊆
      large N d from fun _ hp => (mem_filter.mp hp).2)) hc
  calc
    _ ≤ ∑ r ∈ R, if r ∈ large N d then 20*f d else 0 := by
      apply sum_le_sum
      intro r _
      by_cases h : r ∈ large N d
      · simp only [h,true_and,ite_true,← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hc' _) (hf d)
      · simp [h]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right (hc' R) (hf d)]

def err (B : ℝ) (N q : ℕ) [Fact q.Prime] (r t : ℕ) :=
  taggedSum N (range (seedLevel B N)) (fun d => |sliceCount N q d - modelCount N q d|) r t

def bad (N q : ℕ) [Fact q.Prime] := (wideSample N q).filter fun n => ¬Squarefree n

def loss (N q : ℕ) [Fact q.Prime] (r t : ℕ) :=
  taggedSum N (bad N q) (fun _ => 1) r t

theorem joint_budget {B ε : ℝ} (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ (R : Finset ℕ) (T : ℕ → Finset ℕ),
        (∑ r ∈ R, ∑ t ∈ T r, (err B N q r t + loss N q r t)) ≤ ε*U N := by
  have h : 0 < ε/800 := by positivity
  filter_upwards [total_error_small hB h, wide_loss_small h, modulus_budget B hB,
    eventually_ge_atTop (2:ℕ)] with N herr hs hb hN
  intro hev q inst hq R T
  have hD : seedLevel B N ≤ N :=
    (Nat.le_mul_of_pos_left _ (Fact.out : q.Prime).pos).trans (hb q hq).2.2
  have he₁ := pair_multiplicity hN (range (seedLevel B N))
    (fun _ hd => (mem_range.mp hd).le.trans hD)
    (fun d => |sliceCount N q d - modelCount N q d|) (fun _ => abs_nonneg _) R T
  have he₂ := pair_multiplicity hN (bad N q)
    (fun _ hd => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hd).1).1))
    (fun _ => 1) (fun _ => zero_le_one) R T
  have hcard : ((wideSeed N q).card:ℝ) + (bad N q).card = (wideSample N q).card := by
    rw [wideSeed_eq]
    exact_mod_cast card_filter_add_card_filter_not (s := wideSample N q) Squarefree
  have hh := herr hev q hq
  unfold totalError at hh
  unfold err loss
  simp only [sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul,mul_one] at he₂
  linarith only [hh,hs q,hcard,he₁,he₂]

end
end SignedDebit
