import Conjectures.TriangleLogSaving.Am112.AmPeriod
namespace PairBudget
open Finset
noncomputable section

def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

def localW (p h n : ℕ) : ℝ := wt p - hit p n - hit p (n+h)

def kernel (D : Finset ℕ) (h n : ℕ) : ℝ := ∏ p ∈ D, localW p h n

def sieve (P : Finset ℕ) (z h n : ℕ) : ℝ := ∑ D ∈ family P z, kernel D h n

def diag (D : Finset ℕ) (h : ℕ) : ℝ := ∏ p ∈ D, wt p * (1 + hit p h)

theorem hit_nonneg (p n : ℕ) : 0 ≤ hit p n := by unfold hit; split <;> norm_num

theorem hit_le (p n : ℕ) : hit p n ≤ 1 := by unfold hit; split <;> norm_num

theorem wt_pos {p : ℕ} (hp : p.Prime) : 0 < wt p := by
  have := hp.pos
  unfold wt
  positivity

theorem diag_nonneg (D : Finset ℕ) (h : ℕ) : 0 ≤ diag D h := by
  apply prod_nonneg
  intro p _
  have := hit_nonneg p h
  unfold wt
  positivity

theorem hit_sum {p : ℕ} (hp : 0 < p) (h : ℕ) : ∑ n ∈ range p, hit p (n+h) = 1 := by
  let a := (p-h % p) % p
  have ha : a < p := Nat.mod_lt _ hp
  have he : a+h ≡ 0 [MOD p] := by
    have ht : a+h ≡ (p-h % p) + h % p [MOD p] :=
      (Nat.mod_modEq (p-h % p) p).add (Nat.mod_modEq h p).symm
    rw [Nat.sub_add_cancel (Nat.mod_lt h hp).le] at ht
    exact ht.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
  · exact ite_eq_left (Nat.modEq_zero_iff_dvd.mp he)
  · intro b hb hn
    refine ite_eq_right (fun hbd => hn ?_)
    exact (Nat.ModEq.add_right_cancel' h
      ((Nat.modEq_zero_iff_dvd.mpr hbd).trans he.symm)).eq_of_lt_of_lt (mem_range.mp hb) ha

theorem hit_sum_zero {p : ℕ} (hp : 0 < p) : ∑ n ∈ range p, hit p n = 1 := by
  simpa using hit_sum hp 0

theorem hit_period (p : ℕ) : Period p (hit p) := by
  intro a b hab
  simp only [hit,hab.dvd_iff dvd_rfl]

theorem local_period (p h : ℕ) : Period p (localW p h) := by
  intro a b hab
  rw [localW,localW,hit_period p hab,hit_period p (hab.add_right h)]

theorem local_zero {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ∑ n ∈ range p, localW p h n = 0 := by
  have hx : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [localW,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,hit_sum_zero hp.pos,
    hit_sum hp.pos,wt]
  field_simp
  ring

theorem local_sq (p h n : ℕ) :
    localW p h n * localW p h n = (wt p)^2 +
      (1 - 2*wt p)*(hit p n+hit p (n+h)) + (2*hit p h)*hit p n := by
  by_cases hd : p ∣ n
  · simp only [localW,hit,(Nat.dvd_add_iff_right hd).symm,ite_eq_left hd]
    split <;> ring
  · rw [localW,hit,hit,ite_eq_right hd]
    split <;> ring

theorem local_second {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ∑ n ∈ range p, localW p h n * localW p h n ≤ (p:ℝ) * (wt p * (1 + hit p h)) := by
  have hx : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [local_sq,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,
    hit_sum_zero hp.pos,hit_sum hp.pos,wt]
  field_simp
  linarith

theorem local_abs {p : ℕ} (hp : p.Prime) (h n : ℕ) : |localW p h n| ≤ (p:ℝ) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hj : wt p ≤ 1 := by
    unfold wt
    rw [div_le_iff₀ (by linarith : 0 < (p:ℝ))]
    linarith
  rw [localW,abs_le]
  constructor
  · linarith [wt_pos hp,hit_le p n,hit_le p (n+h)]
  · linarith [hit_nonneg p n,hit_nonneg p (n+h)]

theorem kernel_abs {D : Finset ℕ} (hD : AllPrime D) (h n : ℕ) :
    |kernel D h n| ≤ (size D:ℝ) := by
  rw [kernel,abs_prod,size,Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p hp => local_abs (hD p hp) h n)

theorem sieve_value {P : Finset ℕ} {n h : ℕ} (z : ℕ)
    (hu : ∀ p ∈ P, ¬ p ∣ n ∧ ¬ p ∣ n+h) :
    sieve P z h n = retained P z := by
  refine sum_congr rfl ?_
  intro D hD
  refine prod_congr rfl ?_
  intro p hp
  obtain ⟨h₁,h₂⟩ := hu p (mem_powerset.mp (mem_filter.mp hD).1 hp)
  simp [localW,hit,h₁,h₂]

end
end PairBudget
