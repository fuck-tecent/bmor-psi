import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.PairBudget

namespace SignedDebit
open Finset MidpointRows MidpointWindow MidpointSeed
open scoped Classical
noncomputable section

def sift (_N r t n : ℕ) (X : ℝ) : Prop :=
  r ∈ n.primeFactors ∧ t ∈ n.primeFactors ∧ rough n.primeFactors X

def sifted (N q r t : ℕ) [Fact q.Prime] (X : ℝ) :=
  (sample N q).filter fun n => sift N r t n X

def eval (D n : ℕ) (w : ℕ → ℝ) := ∑ d ∈ range D, if d ∣ n then w d else 0

def mainTerm (N q D : ℕ) [Fact q.Prime] (w : ℕ → ℝ) :=
  ∑ d ∈ range D, w d * modelCount N q d

def Supported (N D r t : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ d < D, |w d| ≤ if r ∈ large N d ∧ t ∈ large N d then 1 else 0

def Majorant (N D r t : ℕ) (X : ℝ) (w : ℕ → ℝ) : Prop :=
  Supported N D r t w ∧
    ∀ n : ℕ, 0 < n → n ≤ N → (if sift N r t n X then (1:ℝ) else 0) ≤ eval D n w

def Minorant (N D r t : ℕ) (X : ℝ) (w : ℕ → ℝ) : Prop :=
  Supported N D r t w ∧
    ∀ n : ℕ, 0 < n → n ≤ N → eval D n w ≤ (if sift N r t n X then (1:ℝ) else 0)

theorem eval_error {N q r t : ℕ} [Fact q.Prime] {B : ℝ} {w : ℕ → ℝ}
    (hw : Supported N (seedLevel B N) r t w) :
    |(∑ n ∈ sample N q, eval (seedLevel B N) n w) - mainTerm N q (seedLevel B N) w| ≤
      err B N q r t := by
  have hsum (d : ℕ) : (∑ n ∈ sample N q, if d ∣ n then w d else 0) =
      w d * sliceCount N q d := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  unfold eval mainTerm
  rw [sum_comm]
  simp_rw [hsum]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  unfold err taggedSum
  apply sum_le_sum
  intro d hd
  rw [← mul_sub,abs_mul]
  have h := mul_le_mul_of_nonneg_right (hw d (mem_range.mp hd))
    (abs_nonneg (sliceCount N q d - modelCount N q d))
  simpa only [ite_mul,one_mul,zero_mul] using h

theorem sample_bounds {N q n : ℕ} [Fact q.Prime] (hN : 2 ≤ N) (hn : n ∈ sample N q) :
    0 < n ∧ n ≤ N := by
  refine ⟨?_,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)⟩
  by_contra! he
  have hc := sample_coprime hN hn
  rw [show n = 0 by omega, Nat.coprime_zero_left] at hc
  have := Nat.le_mul_of_pos_right N (Fact.out : q.Prime).pos
  omega

theorem upper_sift {N q r t : ℕ} [Fact q.Prime] {B X : ℝ} {w : ℕ → ℝ}
    (hN : 2 ≤ N) (hw : Majorant N (seedLevel B N) r t X w) :
    ((sifted N q r t X).card:ℝ) ≤ mainTerm N q (seedLevel B N) w + err B N q r t := by
  have h := sum_le_sum (s := sample N q) fun n hn =>
    hw.2 n (sample_bounds hN hn).1 (sample_bounds hN hn).2
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (by linarith only [(abs_le.mp (eval_error (q := q) hw.1)).2])

theorem lower_sift {N q r t : ℕ} [Fact q.Prime] {B X : ℝ} {w : ℕ → ℝ}
    (hN : 2 ≤ N) (hw : Minorant N (seedLevel B N) r t X w) :
    mainTerm N q (seedLevel B N) w - err B N q r t ≤ ((sifted N q r t X).card:ℝ) := by
  have h := sum_le_sum (s := sample N q) fun n hn =>
    hw.2 n (sample_bounds hN hn).1 (sample_bounds hN hn).2
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact le_trans (by linarith only [(abs_le.mp (eval_error (q := q) hw.1)).1]) h

theorem tagged_loss {N q r t : ℕ} [Fact q.Prime] {X : ℝ} (hx : (N:ℝ)^cutoff ≤ X) :
    ((sifted N q r t X).card:ℝ) - loss N q r t ≤
      (((sifted N q r t X).filter Squarefree).card:ℝ) := by
  let S := sifted N q r t X
  have hsub : S.filter (fun n => ¬ Squarefree n) ⊆
      (bad N q).filter (fun n => r ∈ large N n ∧ t ∈ large N n) := by
    intro n hn
    obtain ⟨hS,hns⟩ := mem_filter.mp hn
    obtain ⟨hs,hr,ht,hh⟩ := mem_filter.mp hS
    have hu : rough n.primeFactors ((N:ℝ)^cutoff) := fun p hp => hx.trans (hh p hp)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hns⟩,mem_filter.mpr ⟨hr,hu _ hr⟩,
      mem_filter.mpr ⟨ht,hu _ ht⟩⟩
    obtain ⟨hl,hp,hw,ha⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hl,hp,hw,ha,hu⟩
  unfold loss taggedSum
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply sub_le_iff_le_add.mpr
  norm_cast
  rw [← card_filter_add_card_filter_not (s := S) Squarefree]
  exact Nat.add_le_add_left (card_le_card hsub) _

end
end SignedDebit
