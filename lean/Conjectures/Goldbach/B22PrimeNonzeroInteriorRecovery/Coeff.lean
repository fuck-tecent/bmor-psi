import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Marks
namespace GBNZ
noncomputable section
open Finset Filter
open scoped Classical Topology

def fiber (n x : ℕ) := (A n).filter fun a => a.1 = x
def coeff (n x y : ℕ) := ∑ a ∈ fiber n x, ∑ b ∈ fiber n y, indepPair n a b

lemma agree {n x y : ℕ} (h : ¬adjacent n x y) :
    physicalCoefficient n x y = coeff n x y := by
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  obtain ⟨ha',rfl⟩ := mem_filter.mp ha
  obtain ⟨hb',rfl⟩ := mem_filter.mp hb
  exact pair_eq ha' hb' h

lemma sum_rows {n : ℕ} (f : Atom → ℂ) :
    ∑ a ∈ A n, f a = ∑ x ∈ Icc 1 n, ∑ a ∈ fiber n x, f a :=
  (sum_fiberwise_of_maps_to (fun a ha => (atom_info ha).1) f).symm

lemma independent_eq (n : ℕ) : independent n =
    ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
      choose (logInteriorCut n x y ∧ x+y ≠ n) (coeff n x y * I n ((x:ℤ)+y-n)) 0 := by
  unfold independent independentAt
  rw [sum_rows]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [sum_rows (n := n)]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : logInteriorCut n x y ∧ x+y ≠ n
  · rw [choose,ite_eq_left h,coeff,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨_,he⟩ := mem_filter.mp ha
    obtain ⟨_,hf⟩ := mem_filter.mp hb
    have hh : (x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x+y ≠ n)) ↔ x.gcd y ≤ Y n ^ 2 := and_iff_left h
    simp only [indepPair, he, hf, hh, ite_mul,zero_mul]
  · rw [choose,ite_eq_right h]
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
    rw [(mem_filter.mp ha).2,(mem_filter.mp hb).2]
    simp [h]

lemma fiber_card (n x : ℕ) : ((fiber n x).card : ℝ) ≤ T x ^ 2 := by
  unfold T
  rw [sq, ← Nat.cast_mul, ← card_product, Nat.cast_le]
  apply card_le_card_of_injOn (fun a : Atom => (a.2.1,a.2.2))
  · intro a ha
    obtain ⟨ha',rfl⟩ := mem_filter.mp ha
    have hd := (atom_info ha').2.1
    exact mem_product.mpr ⟨hd,Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hd).2
      (Nat.dvd_of_mem_divisors hd) (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha').2).2).1⟩
  · rintro ⟨x,⟨u,v⟩⟩ hx ⟨y,⟨s,t⟩⟩ hy h
    have hh : x = y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    change (u,v) = (s,t) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [hh]

lemma trunc_le (d j : ℕ) : |(M - trunc M d) j| ≤ 1 := by
  change |M j - (if j ≤ d then M j else 0)| ≤ 1
  split
  · simp
  rw [sub_zero,M, ArithmeticFunction.intCoe_apply]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

lemma M_le {d j x : ℕ} (hx : x ≠ 0) (hj : j ∣ x) :
    |((M - trunc M d) * zeta) j| ≤ T x := by
  rw [zeta,ArithmeticFunction.coe_mul_zeta_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => trunc_le d i).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hx hj))

lemma gm_le {n : ℕ} {a : Atom} (ha : a ∈ A n) (r : ℕ) :
    ‖weight (goodMark n r) a‖ ≤ mangoldt r * T a.1 := by
  have hm : 0 ≤ mangoldt r := ArithmeticFunction.vonMangoldt_nonneg
  have ht := tn a.1
  have hmu : |μ a.2.2| ≤ 1 := by unfold μ; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [weight, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
  refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
  unfold goodMark choose mark
  split_ifs with hg hd
  · rw [abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) hm
    · change |mangoldt r - (if r ≤ D n a.2.1 then mangoldt r else 0)| ≤ mangoldt r
      split <;> simp [abs_of_nonneg hm,hm]
    · have he := Nat.mem_divisors.mp (atom_info ha).2.1
      exact M_le he.2 ((Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)).trans
        (Nat.div_dvd_of_dvd he.1))
  all_goals rw [abs_zero]; positivity

def cost (n : ℕ) (a : Atom) := ∑ r ∈ marks n, ‖weight (goodMark n r) a‖

lemma cost_le {n : ℕ} {a : Atom} (ha : a ∈ A n) :
    cost n a ≤ logBudget n * T a.1 := by
  obtain ⟨hx,hn⟩ := mem_Icc.mp (atom_info ha).1
  have hh : Real.log a.1 ≤ logBudget n := by
    have hl := Real.log_le_log (by positivity : (0:ℝ) < a.1) (Nat.cast_le.mpr hn)
    unfold logBudget
    have hn' : 0 < n := lt_of_lt_of_le (show 0 < a.1 from hx) hn
    linarith [Real.log_le_log (by positivity : (0:ℝ) < n)
      (show (n:ℝ) ≤ (n:ℝ)+2 by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (tn _))
  rw [← ArithmeticFunction.vonMangoldt_sum, sum_mul,cost]
  rw [← sum_filter_of_ne (p := fun r => r ∈ a.1.divisors)
    (fun r _ hr => gm_support ha (fun h => hr (by rw [h,norm_zero])))]
  refine (sum_le_sum (fun r _ => gm_le ha r)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (fun _ hr => (mem_filter.mp hr).2)
    (fun r _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (tn _))

lemma off_le {n : ℕ} {a : Atom} (ha : a ∈ A n) (r s : ℕ) :
    ‖weight (offMark n r s) a‖ ≤ ‖weight (goodMark n r) a‖ := by
  rw [off_bound ha]
  split <;> simp

lemma pair_le {n : ℕ} {a b : Atom} (ha : a ∈ A n) (hb : b ∈ A n) :
    ‖pairWeight n a b‖ ≤ cost n a * cost n b := by
  unfold pairWeight cost
  split
  · rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    unfold choose
    split
    · rw [norm_zero]; positivity
    rw [norm_mul]
    exact mul_le_mul (off_le ha r s) (off_le hb s r) (norm_nonneg _) (norm_nonneg _)
  rw [norm_zero]
  positivity

lemma indep_le {n : ℕ} {a b : Atom} (ha : a ∈ A n) (hb : b ∈ A n) :
    ‖indepPair n a b‖ ≤ cost n a * cost n b := by
  unfold indepPair cost
  split
  · rw [norm_mul,rest_sum ha,rest_sum hb]
    exact mul_le_mul (norm_sum_le _ _) (norm_sum_le _ _) (norm_nonneg _) (by positivity)
  rw [norm_zero]
  positivity

def envelope (n x y : ℕ) : ℝ := logBudget n ^ 2 * (T x ^ 6 + T y ^ 6)

lemma env_nn (n x y : ℕ) : 0 ≤ envelope n x y := by unfold envelope; positivity

lemma coeff_le (n x y : ℕ) (f : ℕ → Atom → Atom → ℂ)
    (hf : ∀ {a b : Atom}, a ∈ A n → b ∈ A n → ‖f n a b‖ ≤ cost n a * cost n b) :
    ‖∑ a ∈ fiber n x, ∑ b ∈ fiber n y, f n a b‖ ≤ envelope n x y := by
  have hc (z : ℕ) : ∑ a ∈ fiber n z, cost n a ≤ logBudget n * T z ^ 3 := by
    have ht := tn z
    have hl := lp n
    calc
      _ ≤ ∑ _a ∈ fiber n z, logBudget n * T z := sum_le_sum fun a ha => by
        obtain ⟨ha',rfl⟩ := mem_filter.mp ha
        exact cost_le ha'
      _ ≤ T z ^ 2 * (logBudget n * T z) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (fiber_card n z) (by positivity)
      _ = _ := by ring
  have ht := tn x
  have hl := lp n
  calc
    _ ≤ (∑ a ∈ fiber n x, cost n a) * ∑ b ∈ fiber n y, cost n b := by
      rw [sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      rw [mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum fun b hb =>
        hf (mem_filter.mp ha).1 (mem_filter.mp hb).1)
    _ ≤ (logBudget n * T x ^ 3) * (logBudget n * T y ^ 3) :=
      mul_le_mul (hc x) (hc y) (by unfold cost; positivity) (by positivity)
    _ ≤ _ := by
      unfold envelope
      nlinarith only [sq_nonneg (logBudget n * (T x ^ 3 - T y ^ 3)),
        sq_nonneg (logBudget n * T x ^ 3),sq_nonneg (logBudget n * T y ^ 3)]
end
end GBNZ
