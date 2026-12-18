import Conjectures.BenGreen.ParityPredecessor.Unify53
import Conjectures.BenGreen.ParityPredecessor.Rough53

open Filter Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace BG53

/-- Lambda restricted to a prescribed collection of hits. Its argument here
is already the shifted integer. -/
def masked (P : ℕ → Finset ℕ) (J : Finset ℕ) (v : ℕ) : ℝ :=
  if ∀ i ∈ J, ∃ q ∈ P i, q ∣ v then (liouville v : ℝ) else 0

theorem masked_bound (P : ℕ → Finset ℕ) (J : Finset ℕ) (v : ℕ) :
    |masked P J v| ≤ 1 := by
  by_cases hv : v = 0
  · simp [masked, hv]
  unfold masked
  split
  · rw [liouville_apply hv]
    rcases Nat.even_or_odd (cardFactors v) with h | h
    · rw [h.neg_one_pow]; norm_num
    · rw [h.neg_one_pow]; norm_num
  · simp

theorem masked_zero (P : ℕ → Finset ℕ) (J : Finset ℕ) : masked P J 0 = 0 := by
  simp [masked]

theorem as_real_rough (H m : ℕ) (hm : m ≠ 0) :
    rough H m ↔ ∀ p ∈ m.primeFactors, zz H < p := by
  constructor
  · intro h p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hn
    exact h p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.pos,hn⟩,hp'⟩) hd
  · intro h p hp hd
    obtain ⟨hr,hp'⟩ := mem_filter.mp hp
    exact (h p (Nat.mem_primeFactors.mpr ⟨hp',hd,hm⟩)).not_ge (mem_Icc.mp hr).2

def aWeight (H m : ℕ) : ℂ :=
  (if m.Coprime 1 then (1:ℂ) else 0) * ((moebius m : ℤ) : ℂ) *
    (if ∀ p ∈ m.primeFactors, zz H < p then (1:ℂ) else 0)

theorem aWeight_eq (H m : ℕ) : aWeight H m = (alpha (rough H) m : ℂ) := by
  by_cases hm : m = 0
  · simp [aWeight,alpha,hm]
  unfold aWeight alpha
  rw [ite_eq_left (Nat.coprime_one_right m), one_mul]
  simp only [as_real_rough H m hm]
  split_ifs <;> simp

theorem aWeight_bound (H m : ℕ) : ‖aWeight H m‖ ≤ 1 := by
  rw [aWeight_eq, Complex.norm_real, Real.norm_eq_abs]
  exact alpha_bound _ _

theorem aWeight_support (H m : ℕ) (hn : aWeight H m ≠ 0) :
    m.Coprime 1 ∧ ∀ p ∈ m.primeFactors, zz H < p := by
  refine ⟨Nat.coprime_one_right _,?_⟩
  by_contra hh
  exact hn (by rw [aWeight, ite_eq_right hh, mul_zero])

theorem lift_box (H M N : ℕ) (P : ℕ → Finset ℕ) (J : Finset ℕ) (b : ℕ → ℝ) :
    |∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
      alpha (rough H) m * b n * masked P J (m*n-1)| =
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
      aWeight H m * (b n : ℂ) * (masked P J (m*n-1) : ℂ)‖ := by
  simp only [aWeight_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs]

theorem full_range (H : ℕ) :
    (H:ℝ) * Real.exp (-((Real.log (H:ℝ)) ^ (3/5:ℝ))) ≤ (H:ℝ) := by
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  apply neg_nonpos.mpr
  exact Real.rpow_nonneg (Real.log_natCast_nonneg _) _

theorem mask_vanish (P : ℕ → ℕ → Finset ℕ) (J : Finset ℕ)
    (hs : ∀ᶠ H : ℕ in atTop, Strip H (rough H) (fun n => masked (P H) J (n-1)))
    (hb : ∀ᶠ H : ℕ in atTop, Boxes H (rough H) (fun n => masked (P H) J (n-1)))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, |weighted H (rough H) (fun n => masked (P H) J (n-1))| ≤ ε*H := by
  filter_upwards [unify53 ε he, ww_bounds, hs, hb] with H hu hw hsi hbi
  exact hu (ww H) hw.1 hw.2.1 hw.2.2 (rough H) (rough_mul H)
    (fun n => masked (P H) J (n-1)) (fun n => masked_bound _ _ _) hsi hbi

end BG53
