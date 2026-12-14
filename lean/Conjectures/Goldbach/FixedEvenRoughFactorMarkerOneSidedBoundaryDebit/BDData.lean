import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BDGraph
open Finset Filter
open scoped Classical Topology
namespace Debit
noncomputable section

def ν : ℝ := 1663/10000
def ρ : ℝ := (1-ν)/2
def β : ℝ := 49999/100000

def t (x n : ℕ) := Real.log n / Real.log x

def small (x n : ℕ) := n.primeFactors.filter (fun p => t x p ≤ β)

def pairs (x n : ℕ) := (n.primeFactors.powersetCard 2).filter
  (fun A : Finset ℕ => ρ < (∑ p ∈ A, t x p) ∧ (∑ p ∈ A, t x p) ≤ β)

def singles (x n : ℕ) := (n.primeFactors.powersetCard 1).filter
  (fun A : Finset ℕ => (∑ p ∈ A, t x p) ≤ β)

def triples (x n : ℕ) := (n.primeFactors.powersetCard 3).filter
  (fun A : Finset ℕ => (∑ p ∈ A, t x p) ≤ β)

def W (x n : ℕ) : ℝ :=
  1 - (singles x n).card + (pairs x n).card - (triples x n).card

def rough (x : ℕ) := (Ioc (x/2) x).filter (fun n => ∀ p ∈ n.primeFactors, ν ≤ t x p)

structure Context (x n : ℕ) : Prop where
  hx : 2 ≤ x
  hn : 1 < n
  hl : 2*β < t x n
  hu : t x n ≤ 1
  floor : ∀ p ∈ n.primeFactors, ν ≤ t x p

variable {x n p q d : ℕ}

lemma eventually_context : ∀ᶠ x : ℕ in atTop, ∀ n ∈ rough x, Context x n := by
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop (50000 * Real.log 2)),eventually_ge_atTop 4]
    with x hy hx n hn
  change 50000 * Real.log 2 < Real.log (x:ℝ) at hy
  obtain ⟨hI,hh⟩ := mem_filter.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hI
  have h₃ : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have h₄ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₅ : (x:ℝ) < 2*n := by exact_mod_cast (show x < 2*n by omega)
  have he := Real.log_lt_log (by positivity) h₅
  rw [Real.log_mul (by norm_num) (by positivity)] at he
  refine ⟨by omega,by omega, (lt_div_iff₀ (Real.log_pos h₃)).mpr ?_,
    (div_le_one (Real.log_pos h₃)).mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr h₂)),hh⟩
  unfold β
  linarith

lemma t_mul (x : ℕ) (hp : 0 < p) (hq : 0 < q) :
    t x (p*q) = t x p + t x q := by
  unfold t
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

lemma t_mono (hx : 2 ≤ x) (hp : 0 < p) (h : p ≤ q) : t x p ≤ t x q :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (Nat.cast_le.mpr h))
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x)))

lemma factor_pos {B : Finset ℕ} (hb : B ⊆ n.primeFactors) : 0 < ∏ p ∈ B, p :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (hb h)).pos

lemma t_prod (x : ℕ) {B : Finset ℕ} (hb : B ⊆ n.primeFactors) :
    t x (∏ p ∈ B, p) = ∑ p ∈ B, t x p := by
  unfold t
  rw [Nat.cast_prod,Real.log_prod (fun _ h => Nat.cast_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors (hb h)).ne_zero),sum_div]

lemma gap (h : Context x n) (hd : d ∣ n) (hl : 1-ν < t x d) (hu : t x d ≤ 2*β) :
    False := by
  have hnp := Nat.zero_lt_of_lt h.hn
  have hp := Nat.pos_of_dvd_of_pos hd hnp
  obtain ⟨e,he⟩ := hd
  have he' : 0 < e := Nat.pos_of_dvd_of_pos (show e ∣ n by rw [he]; exact dvd_mul_left _ _) hnp
  by_cases hz : e = 1
  · rw [hz,mul_one] at he
    exact (not_lt_of_ge hu) (he ▸ h.hl)
  obtain ⟨p,h₁,h₂⟩ := Nat.exists_prime_and_dvd hz
  have hm := h.floor p (Nat.mem_primeFactors.mpr ⟨h₁,he.symm ▸ dvd_mul_of_dvd_right h₂ d,hnp.ne'⟩)
  have hi := t_mono h.hx h₁.pos (Nat.le_of_dvd he' h₂)
  have hu' := h.hu
  rw [he,t_mul x hp he'] at hu'
  linarith

lemma one_card (x n : ℕ) : (singles x n).card = (small x n).card := by
  have he : singles x n = (small x n).powersetCard 1 := by
    ext A
    simp only [singles,mem_filter,mem_powersetCard]
    by_cases ha : A.card = 1
    · obtain ⟨p,rfl⟩ := card_eq_one.mp ha
      simp [small]
    · simp [ha]
  rw [he,powersetCard_one,card_map]

lemma pair_subset (h : Context x n) : pairs x n ⊆ (small x n).powersetCard 2 := by
  intro A ha
  obtain ⟨hh,_,hu⟩ := mem_filter.mp ha
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
  refine mem_powersetCard.mpr ⟨?_,hc⟩
  intro p hp
  exact mem_filter.mpr ⟨hs hp,(single_le_sum
    (fun i hi => (show 0 ≤ ν by norm_num [ν]).trans (h.floor i (hs hi))) hp).trans hu⟩

lemma pair_prod (h : Context x n) {A B : Finset ℕ} (ha : A ∈ pairs x n) (hb : B ∈ pairs x n) :
    ¬ ((∏ p ∈ A, p) * (∏ p ∈ B, p)) ∣ n := by
  obtain ⟨ha',ha₁,ha₂⟩ := mem_filter.mp ha
  obtain ⟨hb',hb₁,hb₂⟩ := mem_filter.mp hb
  have a := (mem_powersetCard.mp ha').1
  have b := (mem_powersetCard.mp hb').1
  intro hd
  have he := t_mul x (factor_pos a) (factor_pos b)
  rw [t_prod x a,t_prod x b] at he
  apply gap h hd
  · unfold ρ at *
    linarith
  · linarith

lemma intersect (h : Context x n) (A : Finset ℕ) (ha : A ∈ pairs x n)
    (B : Finset ℕ) (hb : B ∈ pairs x n) : ¬Disjoint A B := by
  intro hd
  apply pair_prod h ha hb
  rw [← prod_union hd]
  exact (prod_dvd_prod_of_subset _ _ (fun p => p)
    (union_subset (mem_powersetCard.mp (mem_filter.mp ha).1).1
      (mem_powersetCard.mp (mem_filter.mp hb).1).1)).trans (Nat.prod_primeFactors_dvd n)

end
end Debit
