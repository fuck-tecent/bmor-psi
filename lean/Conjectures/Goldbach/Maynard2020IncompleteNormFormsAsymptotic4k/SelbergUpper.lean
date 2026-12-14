import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.LocalDensity
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.FrozenLocal
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.DynShiftSieve
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SquarefreeBox
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoundaryBoxes

namespace MaynardSingular

open Filter Finset

noncomputable def primeRatio (a b : ℕ → ℝ) (keep : ℕ → Prop) (p : ℕ) : ℝ := by
  classical
  exact if p.Prime ∧ keep p then (1-a p)/(1-b p) else 1

private theorem ratio_sub_one_bound {u v : ℝ} (hv : v ≤ 1/2) :
    |(1-u)/(1-v)-1| ≤ 2*|u-v| := by
  have hpos : 0 < 1-v := by linarith
  have hid : (1-u)/(1-v)-1 = (v-u)/(1-v) := by field_simp; ring
  rw [hid, abs_div, abs_of_pos hpos, abs_sub_comm v u]
  apply (div_le_iff₀ hpos).mpr
  nlinarith [mul_nonneg (abs_nonneg (u-v)) (show 0 ≤ (1-v) - 1/2 by linarith)]

theorem prime_ratio_converges (a b : ℕ → ℝ) (keep : ℕ → Prop) {K : ℝ} (hK : 0 ≤ K) {P₀ : ℕ}
    (hbounds : ∀ p, p.Prime → keep p → 0 ≤ a p ∧ a p < 1 ∧ 0 ≤ b p ∧ b p < 1)
    (htail : ∀ p ≥ P₀, p.Prime → keep p → b p ≤ 1/2 ∧ |a p-b p| ≤ K/(p:ℝ)^2) :
    Summable (fun p => |Real.log (primeRatio a b keep p)|) ∧
      Multipliable (primeRatio a b keep) ∧ 0 < ∏' p, primeRatio a b keep p := by
  classical
  let F := primeRatio a b keep
  have hpos (p : ℕ) : 0 < F p := by
    dsimp [F, primeRatio]
    split_ifs with h
    · obtain ⟨_,ha,_,hb⟩ := hbounds p h.1 h.2
      exact div_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
    · exact zero_lt_one
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have hsub : Summable (fun p => F p - 1) := by
    apply (hs.mul_left (2*K)).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop P₀] with p hp
    by_cases h : p.Prime ∧ keep p
    · obtain ⟨hb,hdif⟩ := htail p hp h.1 h.2
      have hf : F p = (1-a p)/(1-b p) := by simp [F, primeRatio, h]
      rw [Real.norm_eq_abs, hf]
      calc
        _ ≤ 2*|a p - b p| := ratio_sub_one_bound hb
        _ ≤ 2*(K/(p:ℝ)^2) := by linarith
        _ = _ := by ring
    · have hf : F p = 1 := by simp [F, primeRatio, h]
      simp only [hf, sub_self, norm_zero]
      positivity
  have hlog : Summable (fun p => Real.log (F p)) := by
    apply (Real.summable_log_one_add_of_summable hsub).congr
    intro p
    congr 1
    ring
  have hprod := Real.hasProd_of_hasSum_log hpos hlog.hasSum
  exact ⟨hlog.abs, hprod.multipliable, hprod.tprod_eq.symm ▸ Real.exp_pos _⟩

noncomputable def countDensity (ν : ℕ → ℕ) (m p : ℕ) : ℝ := (ν p : ℝ)/(p:ℝ)^m

theorem count_ratio_away (ν μ : ℕ → ℕ) (m n Q : ℕ) {K : ℝ} (hK : 0 ≤ K) {P₀ : ℕ}
    (hcounts : ∀ p, p.Prime → ¬p ∣ Q → ν p < p^m ∧ μ p < p^n)
    (htail : ∀ p ≥ P₀, p.Prime → ¬p ∣ Q → countDensity μ n p ≤ 1/2 ∧
      |countDensity ν m p - countDensity μ n p| ≤ K/(p:ℝ)^2) :
    let F := primeRatio (countDensity ν m) (countDensity μ n) (fun p => ¬p ∣ Q)
    Summable (fun p => |Real.log (F p)|) ∧ Multipliable F ∧ 0 < ∏' p, F p := by
  apply prime_ratio_converges _ _ _ hK _ htail
  intro p hp hn
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  obtain ⟨hν,hμ⟩ := hcounts p hp hn
  unfold countDensity
  refine ⟨by positivity, (div_lt_one (pow_pos hpR _)).mpr ?_, by positivity, (div_lt_one (pow_pos hpR _)).mpr ?_⟩
  · exact_mod_cast hν
  · exact_mod_cast hμ

theorem delete_finite_factors (a b : ℕ → ℝ) (keep : ℕ → Prop) (S : Finset ℕ)
    {K : ℝ} (hK : 0 ≤ K) {P₀ : ℕ}
    (hbounds : ∀ p, p.Prime → keep p → 0 ≤ a p ∧ a p < 1 ∧ 0 ≤ b p ∧ b p < 1)
    (htail : ∀ p ≥ P₀, p.Prime → keep p → b p ≤ 1/2 ∧ |a p-b p| ≤ K/(p:ℝ)^2) :
    ∏' p, primeRatio a b keep p =
      (∏ p ∈ S, primeRatio a b keep p) * ∏' p, primeRatio a b (fun p => keep p ∧ p ∉ S) p := by
  classical
  let f := primeRatio a b keep
  let g := fun p => if p ∈ S then f p else 1
  let tail := primeRatio a b (fun p => keep p ∧ p ∉ S)
  have hg : HasProd g (∏ p ∈ S, f p) := by
    have hp : HasProd g (∏ p ∈ S, g p) := hasProd_prod_of_ne_finset_one (fun p h => by simp [g,h])
    simpa only [g, Finset.prod_ite_mem, Finset.inter_self] using hp
  have ht : Multipliable tail :=
    (prime_ratio_converges a b _ hK (fun p hp hk => hbounds p hp hk.1)
      (fun p hl hp hk => htail p hl hp hk.1)).2.1
  have hmul (p : ℕ) : g p * tail p = f p := by
    by_cases hS : p ∈ S
    · simp [g, tail, primeRatio, hS]
    · simp [g, tail, f, primeRatio, hS]
  have hp := hg.mul ht.hasProd
  rw [show (fun p => g p * tail p) = f from funext hmul] at hp
  exact hp.tprod_eq

end MaynardSingular

namespace MaynardSingular

open Polynomial Finset MaynardLocalDensity MaynardLocalFactors

noncomputable def pureBadCount (n θ m p : ℕ) : ℕ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    (badVectors m ((X : (ZMod p)[X])^n-C (θ:ZMod p))).card
  else 0

theorem pureBadCount_at_prime (n θ m p : ℕ) [hp : Fact p.Prime] :
    pureBadCount n θ m p = (badVectors m ((X : (ZMod p)[X])^n-C (θ:ZMod p))).card := by
  simp [pureBadCount, hp.out]

theorem pureBadCount_lt {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (n θ : ℕ) :
    pureBadCount n θ m p < p^m := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let j : Fin m := ⟨0,hm⟩
  let v : Fin m → ZMod p := fun i => if i=j then 1 else 0
  have hv : coeffPoly v = 1 := by
    rw [coeffPoly_eq_sum, Finset.sum_eq_single j]
    · simp [v,j]
    · intro i _ hij
      simp [v,hij]
    · simp
  let f := (X : (ZMod p)[X])^n-C (θ:ZMod p)
  have hvnot : v ∉ badVectors m f := by
    intro hvbad
    obtain ⟨g, hg, _, hd⟩ := (Finset.mem_filter.mp hvbad).2
    rw [hv] at hd
    exact hg.not_isUnit (isUnit_of_dvd_one hd)
  rw [pureBadCount_at_prime]
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ (badVectors m f))).mpr
    ⟨v,mem_univ _,hvnot⟩)
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] using hlt

theorem normalized_density_error (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hm : 2 ≤ m)
    (f : (ZMod p)[X]) (hf : f.Monic) :
    |((badVectors m f).card : ℝ)/(p:ℝ)^m - ((distinctRoots f).card:ℝ)/(p:ℝ)| ≤
        ((f.natDegree:ℝ)+(f.natDegree:ℝ)^2)/(p:ℝ)^2 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have h1 : (p:ℝ)^(m-1)*p = (p:ℝ)^m := by
    simpa only [pow_one] using (show (p:ℝ)^(m-1)*(p:ℝ)^1 = (p:ℝ)^m by rw [←pow_add, Nat.sub_add_cancel (by omega)])
  have h2 : (p:ℝ)^(m-2)*(p:ℝ)^2 = (p:ℝ)^m := by rw [←pow_add, Nat.sub_add_cancel hm]
  have hrd : ((distinctRoots f).card:ℝ)/(p:ℝ) =
      (((distinctRoots f).card:ℝ)*(p:ℝ)^(m-1))/(p:ℝ)^m := by
    apply (div_eq_div_iff hp'.ne' (pow_ne_zero _ hp'.ne')).mpr
    rw [←h1]; ring
  rw [hrd, ←sub_div, abs_div, abs_of_pos (pow_pos hp' _)]
  calc
    _ ≤ (((f.natDegree:ℝ)+(f.natDegree:ℝ)^2)*(p:ℝ)^(m-2))/(p:ℝ)^m :=
      div_le_div_of_nonneg_right (local_density_error p m f hf) (pow_nonneg hp'.le _)
    _ = _ := by
      apply (div_eq_div_iff (pow_ne_zero _ hp'.ne') (pow_ne_zero _ hp'.ne')).mpr
      rw [←h2]; ring

theorem actual_local_ratio (n θ m l Q : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (hl : 2 ≤ l) :
    let F := primeRatio (countDensity (pureBadCount n θ m) m) (countDensity (pureBadCount n θ l) l)
      (fun p => ¬ p ∣ Q)
    Summable (fun p => |Real.log (F p)|) ∧ Multipliable F ∧ 0 < ∏' p, F p := by
  let A := (n:ℝ)+(n:ℝ)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply count_ratio_away (pureBadCount n θ m) (pureBadCount n θ l) m l Q (K := 2*A)
    (by positivity) (P₀ := 2*(n+(n+n^2)))
  · intro p hp _
    exact ⟨pureBadCount_lt (by omega) hp n θ, pureBadCount_lt (by omega) hp n θ⟩
  intro p hp0 hp _
  let : Fact p.Prime := ⟨hp⟩
  let f := (X : (ZMod p)[X])^n-C (θ:ZMod p)
  let r := (distinctRoots f).card
  have hf : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have hdeg : f.natDegree = n := natDegree_X_pow_sub_C _
  have HR : (r:ℝ) ≤ n := by
    have hcard : r ≤ n := (@Multiset.toFinset_card_le (ZMod p) (Classical.decEq _) f.roots).trans ((Polynomial.card_roots' f).trans_eq hdeg)
    exact_mod_cast hcard
  have he (k : ℕ) (hk : 2 ≤ k) :
      |countDensity (pureBadCount n θ k) k p - (r:ℝ)/(p:ℝ)| ≤ A/(p:ℝ)^2 := by
    simpa only [countDensity, pureBadCount_at_prime, hdeg, A] using normalized_density_error p hk f hf
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpR : 2*((n:ℝ)+A) ≤ (p:ℝ) := by dsimp [A]; exact_mod_cast hp0
  have hsh : A/(p:ℝ)^2 ≤ A/(p:ℝ) := div_le_div_of_nonneg_left hA hp' (by nlinarith)
  have hhalf : (r:ℝ)/p + A/(p:ℝ) ≤ 1/2 := by rw [←add_div, div_le_iff₀ hp']; linarith
  have hmet := he m hm
  have hlet := he l hl
  constructor
  · linarith only [(abs_le.mp hlet).2, hhalf, hsh]
  · calc
      _ ≤ |countDensity (pureBadCount n θ m) m p-(r:ℝ)/p| + |(r:ℝ)/p-countDensity (pureBadCount n θ l) l p| :=
        abs_sub_le _ _ _
      _ ≤ A/(p:ℝ)^2 + A/(p:ℝ)^2 := add_le_add hmet ((abs_sub_comm _ _).trans_le hlet)
      _ = _ := by ring

end MaynardSingular

namespace MaynardFrozenLocal

open Finset Polynomial MaynardSingular MaynardLocalDensity
open scoped Classical

theorem grid_density_error (p : ℕ) [Fact p.Prime] {n m θ : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    |((badGrid n m θ p).card : ℝ) -
      ((distinctRoots (MaynardPureNorm.purePolynomial n (θ : ZMod p))).card : ℝ) * (p : ℝ)^(m-1)| ≤
        ((n : ℝ) + (n : ℝ)^2) * (p:ℝ)^(m-2) := by
  rw [grid_bad_count p hn hm]
  exact (local_density_error p m _ (monic_X_pow_sub_C (θ : ZMod p) hn.ne')).trans_eq (by
    simp only [natDegree_X_pow_sub_C])

theorem pure_count_eq_grid (n θ m p : ℕ) (hn : 0 < n) (hm : m ≤ n) (hp : p.Prime) :
    pureBadCount n θ m p = (badGrid n m θ p).card := by
  let : Fact p.Prime := ⟨hp⟩
  exact (pureBadCount_at_prime n θ m p).trans (grid_bad_count p hn hm).symm

theorem grid_bad_lt {n m p : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hp : p.Prime) (θ : ℕ) :
    (badGrid n m θ p).card < p^m := by
  rw [← pure_count_eq_grid n θ m p hn hmn hp]
  exact pureBadCount_lt hm hp n θ

noncomputable def gridDensity (n θ m p : ℕ) : ℝ := ((badGrid n m θ p).card : ℝ) / (p:ℝ)^m

private theorem gridDensity_at_prime {n m θ p : ℕ} (hn : 0 < n) (hm : m ≤ n) (hp : p.Prime) :
    gridDensity n θ m p = countDensity (pureBadCount n θ m) m p := by
  simp only [gridDensity, countDensity, pure_count_eq_grid n θ m p hn hm hp]

theorem actual_grid_ratio (n θ m l Q : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (hml : m ≤ n)
    (hl : 2 ≤ l) (hln : l ≤ n) :
    let F := primeRatio (gridDensity n θ m) (gridDensity n θ l) (fun p => ¬p ∣ Q)
    Summable (fun p => |Real.log (F p)|) ∧ Multipliable F ∧ 0 < ∏' p, F p := by
  let F := primeRatio (gridDensity n θ m) (gridDensity n θ l) (fun p => ¬p ∣ Q)
  have he : F = primeRatio (countDensity (pureBadCount n θ m) m)
      (countDensity (pureBadCount n θ l) l) (fun p => ¬p ∣ Q) := by
    funext p
    unfold F primeRatio
    by_cases h : p.Prime ∧ ¬p ∣ Q
    · simp only [h, gridDensity_at_prime hn hml h.1, gridDensity_at_prime hn hln h.1]
    · simp only [h, ite_false]
  change Summable (fun p => |Real.log (F p)|) ∧ Multipliable F ∧ 0 < ∏' p, F p
  rw [he]
  exact actual_local_ratio n θ m l Q hn hm hl

theorem goodFactor_pos {n m p : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hp : p.Prime) (θ : ℕ) :
    0 < 1 - gridDensity n θ m p := by
  apply sub_pos.mpr
  apply (div_lt_one (pow_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) _)).mpr
  exact_mod_cast grid_bad_lt hn hm hmn hp θ

theorem grid_product_comparison_dims {n m l : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hl : 2 ≤ l) (hmn : m ≤ n) (hln : l ≤ n) (θ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∏ p ∈ S, (1 - gridDensity n θ m p) ≤ C * ∏ p ∈ S, (1 - gridDensity n θ l p) := by
  classical
  let F := primeRatio (gridDensity n θ m) (gridDensity n θ l) (fun p => ¬p ∣ 1)
  have hlog : Summable (fun p => |Real.log (F p)|) :=
    (actual_grid_ratio n θ m l 1 hn hm hmn hl hln).1
  refine ⟨Real.exp (∑' p, |Real.log (F p)|), Real.exp_pos _, ?_⟩
  intro S hS
  have hfactor {p : ℕ} (hp : p ∈ S) :
      F p = (1 - gridDensity n θ m p)/(1 - gridDensity n θ l p) := by
    exact ite_eq_left ⟨hS p hp, (hS p hp).not_dvd_one⟩
  have hpos {p : ℕ} (hp : p ∈ S) : 0 < F p := by
    rw [hfactor hp]
    exact div_pos (goodFactor_pos (by omega) (by omega) hmn (hS p hp) θ)
      (goodFactor_pos hn (by omega) hln (hS p hp) θ)
  have hsum : ∑ p ∈ S, Real.log (F p) ≤ ∑' p, |Real.log (F p)| :=
    (sum_le_sum fun p _ => le_abs_self (Real.log (F p))).trans
      (hlog.sum_le_tsum S (fun p _ => abs_nonneg _))
  have hprod : (∏ p ∈ S, F p) ≤ Real.exp (∑' p, |Real.log (F p)|) := by
    rw [← Real.log_prod (fun p hp => (hpos hp).ne')] at hsum
    simpa only [Real.exp_log (Finset.prod_pos (fun p hp => hpos hp))] using Real.exp_le_exp.mpr hsum
  have hden (p : ℕ) (hp : p ∈ S) : 0 < 1 - gridDensity n θ l p :=
    goodFactor_pos hn (by omega) hln (hS p hp) θ
  have hid : (∏ p ∈ S, F p) * (∏ p ∈ S, (1-gridDensity n θ l p)) =
      ∏ p ∈ S, (1-gridDensity n θ m p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [hfactor hp, div_mul_cancel₀ _ (hden p hp).ne']
  exact hid ▸ mul_le_mul_of_nonneg_right hprod (Finset.prod_nonneg fun p hp => (hden p hp).le)


theorem grid_product_comparison {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n) (θ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∏ p ∈ S, (1 - gridDensity n θ m p) ≤ C * ∏ p ∈ S, (1 - gridDensity n θ n p) :=
  grid_product_comparison_dims (by omega) hm hn hmn le_rfl θ

end MaynardFrozenLocal

namespace MaynardSelbergDenominator

open Finset Filter

noncomputable section

def primes (z : ℕ) : Finset ℕ := (Icc 2 z).filter Nat.Prime

def primorial (z : ℕ) : ℕ := ∏ p ∈ primes z, p

def odds (g : ℕ → ℝ) (p : ℕ) := g p / (1 - g p)

def mass (g : ℕ → ℝ) (A : Finset ℕ) : ℝ := ∏ p ∈ A, odds g p

def denominator (g : ℕ → ℝ) (z : ℕ) :=
  ∑ d ∈ (primorial z).divisors, if d ≤ z then mass g d.primeFactors else 0

private def number (A : Finset ℕ) : ℕ := ∏ p ∈ A, p

private def cost (A : Finset ℕ) : ℝ := ∑ p ∈ A, Real.log (p:ℝ)

private def full (g : ℕ → ℝ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1+odds g p)

private theorem mass_expansion (g : ℕ → ℝ) (P : Finset ℕ) :
    ∑ A ∈ P.powerset, mass g A = full g P := (Finset.prod_one_add P).symm

private theorem first_moment (g : ℕ → ℝ) (P : Finset ℕ) (hb : ∀ p ∈ P, g p < 1) :
    ∑ A ∈ P.powerset, mass g A * cost A = full g P * ∑ p ∈ P, g p * Real.log (p:ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp [cost, mass, full]
  | @insert q P hq ih =>
    have hqb : g q < 1 := hb _ (mem_insert_self ..)
    have hP : ∀ p ∈ P, g p < 1 := fun p hp => hb _ (mem_insert_of_mem hp)
    have hrec : ∑ A ∈ P.powerset, mass g (insert q A) * cost (insert q A) =
        (odds g q * Real.log (q:ℝ)) * (∑ A ∈ P.powerset, mass g A) +
        odds g q * (∑ A ∈ P.powerset, mass g A * cost A) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro A hA
      have hn : q ∉ A := fun h => hq ((mem_powerset.mp hA) h)
      simp only [mass, cost, prod_insert hn, sum_insert hn]
      ring
    have hrel : odds g q = (1+odds g q) * g q := by
      unfold odds
      field_simp [ne_of_gt (sub_pos.mpr hqb)]
      ring
    rw [sum_powerset_insert hq, hrec, mass_expansion, ih hP, sum_insert hq]
    change _ = (∏ p ∈ insert q P, (1+odds g p)) * _
    rw [prod_insert hq]
    change _ = ((1+odds g q)*full g P) * _
    linear_combination (Real.log (q:ℝ) * full g P) * hrel

private theorem mass_nonneg (g : ℕ → ℝ) (h : ∀ p, p.Prime → 0 ≤ g p ∧ g p < 1)
    {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) : 0 ≤ mass g A := by
  exact prod_nonneg fun p hp => div_nonneg (h p (hA p hp)).1 (sub_nonneg.mpr (h p (hA p hp)).2.le)

private theorem log_number {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    Real.log (number A : ℝ) = cost A := by
  unfold number cost
  push_cast
  exact Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (hA p hp).ne_zero

private theorem primes_mono {y z : ℕ} (h : y ≤ z) : primes y ⊆ primes z := by
  apply filter_subset_filter
  exact Icc_subset_Icc_right h

private theorem truncated_mass_le_denominator (g : ℕ → ℝ)
    (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p < 1) {y z : ℕ} (hyz : y ≤ z) :
    ∑ A ∈ (primes y).powerset.filter (fun A => number A ≤ z), mass g A ≤ denominator g z := by
  classical
  let small := (primes y).powerset.filter (fun A => number A ≤ z)
  have hp {p w : ℕ} (h : p ∈ primes w) : p.Prime := (mem_filter.mp h).2
  have hass (A : Finset ℕ) (hA : A ∈ small) : ∀ p ∈ A, p.Prime :=
    fun p hpA => hp ((mem_powerset.mp (mem_filter.mp hA).1) hpA)
  have hroot (A : Finset ℕ) (hA : A ∈ small) : (number A).primeFactors = A :=
    Nat.primeFactors_prod (hass A hA)
  apply Finset.sum_le_sum_of_injOn (s := small) number
  · intro A ha B hb heq
    rw [← hroot A ha, ← hroot B hb, heq]
  · intro d hd
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hd
    have hsub := (mem_powerset.mp (mem_filter.mp hA).1).trans (primes_mono hyz)
    have hpos : 0 < primorial z := Finset.prod_pos fun p hpz => (hp hpz).pos
    exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ _ hsub, hpos.ne'⟩
  · intro A ha
    rw [ite_eq_left (mem_filter.mp ha).2, hroot A ha]
  · intro d hd _
    split_ifs
    · exact mass_nonneg g hg (fun p hp => Nat.prime_of_mem_primeFactors hp)
    · exact le_rfl

private theorem half_mass_below (g : ℕ → ℝ)
    (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p < 1) {y z : ℕ}
    (hyz : y ≤ z) (hz : 2 ≤ z)
    (hs : ∑ p ∈ primes y, g p * Real.log (p:ℝ) ≤ Real.log (z:ℝ)/2) :
    full g (primes y) / 2 ≤ denominator g z := by
  classical
  let P := primes y
  let big := P.powerset.filter fun A => ¬number A ≤ z
  let small := P.powerset.filter fun A => number A ≤ z
  have hpos : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hpr {A : Finset ℕ} (h : A ∈ P.powerset) : ∀ p ∈ A, p.Prime :=
    fun p hp => (mem_filter.mp ((mem_powerset.mp h) hp)).2
  have hfull : 0 ≤ full g P := by
    rw [←mass_expansion]
    exact sum_nonneg fun A hA => mass_nonneg g hg (hpr hA)
  have hmark : Real.log (z:ℝ) * (∑ A ∈ big, mass g A) ≤ full g P * (Real.log (z:ℝ)/2) := by
    calc
      _ = ∑ A ∈ big, mass g A * Real.log (z:ℝ) := by rw [Finset.mul_sum]; simp only [mul_comm]
      _ ≤ ∑ A ∈ big, mass g A * cost A := by
        apply Finset.sum_le_sum
        intro A hA
        obtain ⟨hm,ht⟩ := mem_filter.mp hA
        apply mul_le_mul_of_nonneg_left _ (mass_nonneg g hg (hpr hm))
        rw [←log_number (hpr hm)]
        exact Real.log_le_log (by exact_mod_cast (by omega : 0<z)) (by exact_mod_cast (show z ≤ number A by omega))
      _ ≤ ∑ A ∈ P.powerset, mass g A * cost A := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        intro A hA _
        apply mul_nonneg (mass_nonneg g hg (hpr hA))
        exact sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (hpr hA p hp).one_le)
      _ = full g P * ∑ p ∈ P, g p*Real.log (p:ℝ) := first_moment g P (fun p hp => (hg p (mem_filter.mp hp).2).2)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hfull
  have htail : ∑ A ∈ big, mass g A ≤ full g P / 2 := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    exact hmark.trans_eq (by ring)
  have hboth : (∑ A ∈ small, mass g A) + (∑ A ∈ big, mass g A) = full g P :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).trans (mass_expansion g _)
  have hsmall : full g P / 2 ≤ ∑ A ∈ small, mass g A := by linarith
  exact hsmall.trans (truncated_mass_le_denominator g hg hyz)


private theorem log_mass_bound (g : ℕ → ℝ)
    (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p < 1) {K : ℝ} {Y₀ : ℕ}
    (hK : ∀ p ≥ Y₀, p.Prime → g p ≤ K/(p:ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y : ℕ in atTop,
      ∑ p ∈ primes y, g p*Real.log (p:ℝ) ≤ B*Real.log (y:ℝ) := by
  let L := max 1 (max K (Y₀:ℝ))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  have hgp (p : ℕ) (hp : p.Prime) : g p ≤ L/(p:ℝ) := by
    have hpr : (0:ℝ) < p := by exact_mod_cast hp.pos
    by_cases hy : Y₀ ≤ p
    · exact (hK p hy hp).trans (div_le_div_of_nonneg_right
        ((le_max_left ..).trans (le_max_right 1 _)) hpr.le)
    · apply (le_div_iff₀ hpr).mpr
      calc
        _ ≤ 1*(p:ℝ) := mul_le_mul_of_nonneg_right (hg p hp).2.le hpr.le
        _ ≤ (Y₀:ℝ) := by simp only [one_mul]; exact_mod_cast (by omega : p ≤ Y₀)
        _ ≤ L := (le_max_right K _).trans (le_max_right 1 _)
  obtain ⟨_,_,M,_,_,hM⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main Nat.decidablePrime
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop M
  refine ⟨2*L,by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ), hlog] with y hy hlogy
  change M ≤ Real.log (y:ℝ) at hlogy
  have hprime : ∑ p ∈ primes y, Real.log (p:ℝ)/(p:ℝ) ≤ 2*Real.log (y:ℝ) := by
    have h := (abs_le.mp (hM y hy).1).2
    unfold primes
    linarith
  calc
    _ ≤ ∑ p ∈ primes y, L*(Real.log (p:ℝ)/(p:ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      calc
        _ ≤ (L/(p:ℝ)) * Real.log (p:ℝ) := mul_le_mul_of_nonneg_right (hgp p hpr)
          (Real.log_nonneg (by exact_mod_cast hpr.one_le))
        _ = _ := by ring
    _ = L * ∑ p ∈ primes y, Real.log (p:ℝ)/(p:ℝ) := (Finset.mul_sum ..).symm
    _ ≤ L*(2*Real.log (y:ℝ)) := mul_le_mul_of_nonneg_left hprime hL.le
    _ = _ := by ring

private theorem select_power_window {L : ℕ} (hL : 0 < L) (T : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∃ y : ℕ, T ≤ y ∧ 2 ≤ y ∧ y ≤ z ∧
      (L:ℝ)*Real.log (y:ℝ) ≤ Real.log (z:ℝ) ∧ Real.log (z:ℝ) ≤ 2*(L:ℝ)*Real.log (y:ℝ) := by
  filter_upwards [eventually_ge_atTop (2^(L * max T 2) : ℕ)] with z hz
  let b := Nat.log 2 z
  let j := b/L
  let y := 2^j
  have hzpos : 0 < z := (Nat.pow_pos (by decide : 0 < 2)).trans_le hz
  have hb : L * max T 2 ≤ b := Nat.le_log_of_pow_le (by decide) hz
  have hj : max T 2 ≤ j := (Nat.le_div_iff_mul_le hL).mpr (by simpa only [Nat.mul_comm] using hb)
  have hjy : j ≤ y := Nat.lt_two_pow_self.le
  have hy₂ : 2 ≤ y := (le_max_right T 2).trans (hj.trans hjy)
  have hlo : y^L ≤ z := by
    calc
      _ = 2^(j*L) := (pow_mul ..).symm
      _ ≤ 2^b := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self b L)
      _ ≤ z := Nat.pow_le_of_le_log hzpos.ne' le_rfl
  have hhi : z ≤ (2*y)^L := by
    calc
      z ≤ 2^(b+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) z).le
      _ ≤ 2^((j+1)*L) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.mul_comm (j+1) L]
        have h : b < L*(j+1) := Nat.lt_mul_div_succ b hL
        omega
      _ = _ := by rw [pow_mul, pow_succ, Nat.mul_comm (2^j) 2]
  have hyR : (0:ℝ) < y := by exact_mod_cast (by omega : 0<y)
  have hzR : (0:ℝ) < z := by exact_mod_cast hzpos
  have hloR := Real.log_le_log (pow_pos hyR L) (show (y:ℝ)^L ≤ (z:ℝ) by exact_mod_cast hlo)
  have hhiR := Real.log_le_log hzR (show (z:ℝ) ≤ (2*(y:ℝ))^L by exact_mod_cast hhi)
  rw [Real.log_pow] at hloR hhiR
  rw [Real.log_mul (by norm_num) hyR.ne'] at hhiR
  have hlog₂ : Real.log 2 ≤ Real.log (y:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hy₂)
  refine ⟨y,(le_max_left _ _).trans (hj.trans hjy),hy₂,(Nat.le_self_pow hL.ne' y).trans hlo,hloR,?_⟩
  exact hhiR.trans (by nlinarith only [mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg L : 0≤(L:ℝ))])

private theorem euler_mass_lower {g : ℕ → ℝ} (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p < 1)
    {C : ℝ} (hC : 0 < C) {y : ℕ} (hy : 2 ≤ y)
    (hprod : ∏ p ∈ primes y, (1-g p) ≤ C / Real.log (y:ℝ)) :
    Real.log (y:ℝ)/C ≤ full g (primes y) := by
  have hlog : 0 < Real.log (y:ℝ) := Real.log_pos (by exact_mod_cast hy)
  have hpos : 0 < ∏ p ∈ primes y, (1-g p) := prod_pos fun p hp => sub_pos.mpr (hg p (mem_filter.mp hp).2).2
  have hid : full g (primes y) = (∏ p ∈ primes y, (1-g p))⁻¹ := by
    rw [←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    change 1 + g p/(1-g p) = (1-g p)⁻¹
    field_simp [ne_of_gt (sub_pos.mpr (hg p (mem_filter.mp hp).2).2)]
    ring
  rw [hid, ←one_div]
  apply (div_le_div_iff₀ hC hpos).mpr
  simpa only [one_mul, mul_comm (Real.log (y:ℝ))] using (le_div_iff₀ hlog).mp hprod

theorem denominator_lower (g : ℕ → ℝ)
    (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p < 1) {K C : ℝ} {Y₀ : ℕ} (hC : 0 < C)
    (hK : ∀ p ≥ Y₀, p.Prime → g p ≤ K/(p:ℝ))
    (heuler : ∀ᶠ y : ℕ in atTop, ∏ p ∈ primes y, (1-g p) ≤ C/Real.log (y:ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℕ in atTop, c*Real.log (z:ℝ) ≤ denominator g z := by
  obtain ⟨B,hB,hmean⟩ := log_mass_bound g hg hK
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (hmean.and heuler)
  let L := ⌈2*B⌉₊ + 1
  have hL : 0 < L := Nat.succ_pos _
  have hLR : (0:ℝ)<L := by exact_mod_cast hL
  have hBL : 2*B ≤ (L:ℝ) := (Nat.le_ceil _).trans (by dsimp [L]; push_cast; linarith)
  refine ⟨1/(4*C*L), by positivity, ?_⟩
  filter_upwards [select_power_window hL T] with z hz
  obtain ⟨y,hyT,hy₂,hyz,hloglo,hloghi⟩ := hz
  have hylog : 0 < Real.log (y:ℝ) := Real.log_pos (by exact_mod_cast hy₂)
  have hbelow := half_mass_below g hg hyz (hy₂.trans hyz) (show ∑ p ∈ primes y, g p*Real.log (p:ℝ) ≤ Real.log (z:ℝ)/2 from
    (hT y hyT).1.trans (by linarith only [hloglo,mul_le_mul_of_nonneg_right hBL hylog.le]))
  have hmass := euler_mass_lower hg hC hy₂ (hT y hyT).2
  calc
    _ ≤ (1/(4*C*L)) * (2*(L:ℝ)*Real.log (y:ℝ)) := mul_le_mul_of_nonneg_left hloghi (by positivity)
    _ = (Real.log (y:ℝ)/C)/2 := by field_simp; ring
    _ ≤ _ := (div_le_div_of_nonneg_right hmass (by norm_num : (0:ℝ)≤2)).trans hbelow

end
end MaynardSelbergDenominator

namespace MaynardSelbergUpper

open Finset ArithmeticFunction MaynardFrozenLocal
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open scoped Classical

noncomputable def primeDensity (n m θ p : ℕ) : ℝ := ((badGrid n m θ p).card : ℝ)/(p : ℝ)^m

noncomputable def normalizingSum (ρ : ℕ → ℝ) (P z : ℕ) : ℝ :=
  ∑ d ∈ P.divisors, if d ≤ z then ∏ p ∈ d.primeFactors, ρ p / (1 - ρ p) else 0

private theorem weight_le_one (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z) (hd : d ∣ s.prodPrimes) :
    |SelbergOptimal.optimalWeight s z d| ≤ 1 := by
  rw [SelbergOptimal.optimalWeight_formula s z d hd]
  convert SelbergOptimal.abs_normalized_complement_le_one s hz hd using 1
  unfold SelbergOptimal.complementNormalizer
  congr 1
  ring

theorem finite_sieve_bound (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) {E : ℝ} (hE : 0 ≤ E)
    (hrem : ∀ d : ℕ, d ∣ s.prodPrimes → d ≤ z^2 → |s.rem d| ≤ E) :
    s.siftedSum ≤ s.totalMass / SelbergOptimal.normalizer s z + (z : ℝ)^2 * E := by
  classical
  let P := s.prodPrimes
  let w := SelbergOptimal.optimalWeight s z
  let v := fun d : ℕ => if d ≤ z then (1 : ℝ) else 0
  have h0 (d : ℕ) : 0 ≤ v d := by dsimp [v]; split <;> norm_num
  have hc : (P.divisors.filter (fun d => d ≤ z)).card ≤ z := by
    have hsub : P.divisors.filter (fun d => d ≤ z) ⊆ Icc 1 z := by
      intro d hd
      obtain ⟨hdP,hdz⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP,hdz⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have hsum : (∑ d ∈ P.divisors, v d) ≤ (z : ℝ) := by
    change (∑ d ∈ P.divisors, if d≤z then (1 : ℝ) else 0) ≤ _
    rw [← sum_filter]; simpa using (show (((P.divisors.filter (fun d => d≤z)).card : ℕ) : ℝ) ≤ z by exact_mod_cast hc)
  have hpair (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
      |w a| * |w b| * |s.rem (Nat.lcm a b)| ≤ (v a * v b) * E := by
    by_cases haz : a ≤ z
    · by_cases hbz : b ≤ z
      · have hl : a.lcm b ≤ z^2 := (Nat.lcm_le_mul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)).trans
          (by simpa [sq] using Nat.mul_le_mul haz hbz)
        have hr := hrem _ (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)) hl
        have hwa := weight_le_one s hz (Nat.dvd_of_mem_divisors ha)
        have hwb := weight_le_one s hz (Nat.dvd_of_mem_divisors hb)
        simp only [v,haz,hbz,ite_true]
        exact mul_le_mul (mul_le_mul hwa hwb (abs_nonneg _) zero_le_one) hr (abs_nonneg _) (by positivity)
      · simp [v,w,hbz,SelbergOptimal.optimalWeight_eq_zero_of_lt s (lt_of_not_ge hbz)]
    · simp [v,w,haz,SelbergOptimal.optimalWeight_eq_zero_of_lt s (lt_of_not_ge haz)]
  apply (SelbergOptimal.siftedSum_le s hz).trans
  apply add_le_add le_rfl
  calc
    _ ≤ _ := SelbergError.errSum_lambdaSquared_le s w
    _ ≤ ∑ a ∈ P.divisors, ∑ b ∈ P.divisors, (v a * v b) * E := sum_le_sum fun a ha => sum_le_sum (hpair a ha)
    _ = (∑ a ∈ P.divisors, v a)^2 * E := by
      rw [sq, Finset.sum_mul_sum]; simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun d _ => h0 d) hsum _) hE

noncomputable def formSieve {ι : Type*} (A : Finset ι) (V : ι → ℕ) (P : ℕ)
    (hP : Squarefree P) (ρ : ℕ → ℝ) (hp : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ρ p ∧ ρ p < 1) : BoundingSieve where
  support := A.image V
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun n => (A.filter (fun x => V x = n)).card
  weights_nonneg _ := Nat.cast_nonneg _
  totalMass := A.card
  nu := ArithmeticFunction.prodPrimeFactors ρ
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors ρ
  nu_pos_of_prime p hp' hd := by simpa [ArithmeticFunction.prodPrimeFactors_apply hp'.ne_zero,hp'.primeFactors]
    using (hp p hp' hd).1
  nu_lt_one_of_prime p hp' hd := by simpa [ArithmeticFunction.prodPrimeFactors_apply hp'.ne_zero,hp'.primeFactors]
    using (hp p hp' hd).2

private theorem sum_fibers {ι : Type*} (A : Finset ι) (V : ι → ℕ) (T : ℕ → Prop) [DecidablePred T] :
    (∑ n ∈ A.image V, if T n then ((A.filter (fun x => V x = n)).card : ℝ) else 0) =
      ((A.filter (fun x => T (V x))).card : ℝ) := by
  classical
  rw [← Finset.sum_filter, ← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx,_,hp⟩; exact ⟨hx,hp⟩
  · rintro ⟨hx,hp⟩; exact ⟨hx,mem_image_of_mem _ hx,hp⟩

private theorem normalizer_eq {ι : Type*} {A : Finset ι} {V : ι → ℕ} {P : ℕ}
    {hP : Squarefree P} {ρ : ℕ → ℝ} {hp : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ρ p ∧ ρ p < 1} (z : ℕ) :
    SelbergOptimal.normalizer (formSieve A V P hP ρ hp) z = normalizingSum ρ P z := by
  let s := formSieve A V P hP ρ hp
  apply sum_congr rfl
  intro d hd
  change (if d≤z then s.selbergTerms d else 0) = _
  split_ifs with hdz
  · rw [BoundingSieve.selbergTerms_apply]
    have hnu (p : ℕ) (hprim : p.Prime) : s.nu p = ρ p := by
      change ArithmeticFunction.prodPrimeFactors ρ p = _
      rw [ArithmeticFunction.prodPrimeFactors_apply hprim.ne_zero,hprim.primeFactors,prod_singleton]
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    change (ArithmeticFunction.prodPrimeFactors ρ d) * _ = _
    rw [ArithmeticFunction.prodPrimeFactors_apply hd0, ← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro p hp'
    rw [hnu p (Nat.prime_of_mem_primeFactors hp'), div_eq_mul_inv]
  · rfl

theorem finite_form_bound {ι : Type*} (A : Finset ι) (V : ι → ℕ) {z : ℕ} (hz : 1 ≤ z)
    (ρ : ℕ → ℝ) (hp : ∀ p : ℕ, p.Prime → p ∣ primorial z → 0 < ρ p ∧ ρ p < 1)
    {E : ℝ} (hE : 0 ≤ E)
    (hrem : ∀ d : ℕ, d ∣ primorial z → d ≤ z^2 →
      |((A.filter (fun a => d ∣ V a)).card : ℝ) -
        (ArithmeticFunction.prodPrimeFactors ρ d) * (A.card : ℝ)| ≤ E) :
    ((A.filter (fun a => (primorial z).Coprime (V a))).card : ℝ) ≤
      (A.card : ℝ) / normalizingSum ρ (primorial z) z + (z : ℝ)^2 * E := by
  let s := formSieve A V (primorial z) (squarefree_primorial z) ρ hp
  have hmult (d : ℕ) : s.multSum d = ((A.filter (fun a => d ∣ V a)).card : ℝ) :=
    sum_fibers A V (fun n => d ∣ n)
  have hrem' (d : ℕ) (hd : d ∣ s.prodPrimes) (hdz : d ≤ z^2) : |s.rem d| ≤ E := by
    rw [BoundingSieve.rem,hmult]; exact hrem d hd hdz
  have h := finite_sieve_bound s hz hE hrem'
  have hS : s.siftedSum = ((A.filter (fun a => (primorial z).Coprime (V a))).card : ℝ) :=
    sum_fibers A V (primorial z).Coprime
  rw [hS,normalizer_eq] at h
  exact h

theorem primeDensity_bounds {n m θ p : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hp : p.Prime) :
    0 < primeDensity n m θ p ∧ primeDensity n m θ p < 1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hden : 0 < (p : ℝ)^m := pow_pos (by exact_mod_cast hp.pos) _
  have hlt : (badGrid n m θ p).card < p^m := by
    rw [grid_bad_count p hn hmn]
    simpa [MaynardSingular.pureBadCount_at_prime,MaynardPureNorm.purePolynomial]
      using MaynardSingular.pureBadCount_lt hm hp n θ
  have hpos : 0 < (badGrid n m θ p).card := by
    rw [← MaynardSquarefree.zeroResidues_card]
    apply card_pos.mpr
    refine ⟨fun _ => 0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have hem : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have hi : (Matrix.of fun r s : Fin n => if s.val ≤ r.val then
        pad (fun _ : Fin m => (0 : ZMod p)) (r.val-s.val) else
        (θ : ZMod p) * pad (fun _ : Fin m => (0 : ZMod p)) (n+r.val-s.val)) = 0 := by
      ext i j; simp [pad]
    change (Matrix.of _).det = _
    rw [hi, Matrix.det_zero]
  unfold primeDensity
  exact ⟨div_pos (by exact_mod_cast hpos) hden, (div_lt_one hden).mpr (by exact_mod_cast hlt)⟩

noncomputable def level (N : ℕ) : ℕ := ⌊(N : ℝ)^(1/8 : ℝ)⌋₊

theorem level_bounds {N : ℕ} (hN : 1 ≤ N) : 1 ≤ level N ∧ level N ^ 2 ≤ N ∧
    ((level N : ℕ) : ℝ)^4 ≤ (N : ℝ)^(1/2 : ℝ) := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hz : (level N : ℝ) ≤ (N : ℝ)^(1/8 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0 _)
  refine ⟨Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/8)),?_,?_⟩
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hz 2
    rw [← Real.rpow_mul_natCast hx0] at hh
    have hb : (N : ℝ)^((1/8 : ℝ)*(2 : ℕ)) ≤ N := by
      nth_rw 2 [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    exact_mod_cast hh.trans hb
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hz 4
    rw [← Real.rpow_mul_natCast hx0] at hh
    norm_num at hh
    exact hh

noncomputable def siftedBox (n m θ N z : ℕ) : Finset (Fin m → Fin N) :=
  univ.filter (fun a => (primorial z).Coprime (gridForm n m θ N a).natAbs)

noncomputable def positivePrimeBox (n m θ N : ℕ) : Finset (Fin m → Fin N) :=
  univ.filter (fun a => 2 ≤ gridForm n m θ N a ∧ (gridForm n m θ N a).natAbs.Prime)

theorem frozen_sifted_of_remainders {n m θ N : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (hN : 1 ≤ N) {K : ℝ} (hK : 0 ≤ K)
    (hrem : ∀ d : ℕ, Squarefree d → d ≤ N →
      |(((univ : Finset (Fin m → Fin N)).filter (fun a => (d : ℤ) ∣ gridForm n m θ N a)).card : ℝ) -
        (primeDensity n m θ d) * (N : ℝ)^m| ≤ K * d * (N : ℝ)^(m-1)) :
    ((siftedBox n m θ N (level N)).card : ℝ) ≤
      (N : ℝ)^m / normalizingSum (primeDensity n m θ) (primorial (level N)) (level N) +
        K * (N : ℝ)^((m : ℝ)-1/2) := by
  classical
  let z := level N
  obtain ⟨hz,hzN,hz4⟩ := level_bounds hN
  have hx : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmass : ((univ : Finset (Fin m → Fin N)).card : ℝ) = (N : ℝ)^m := by simp
  let V := fun a => (gridForm n m θ N a).natAbs
  let E := K * (z : ℝ)^2 * (N : ℝ)^(m-1)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hf (d : ℕ) (hd : d ∣ primorial z) (hdz : d ≤ z^2) :
      |(((univ : Finset (Fin m → Fin N)).filter (fun a => d ∣ V a)).card : ℝ) -
       (ArithmeticFunction.prodPrimeFactors (primeDensity n m θ) d) *
       ((univ : Finset (Fin m → Fin N)).card : ℝ)| ≤ E := by
    have hsf := (squarefree_primorial z).squarefree_of_dvd hd
    have hnu : ArithmeticFunction.prodPrimeFactors (primeDensity n m θ) d = primeDensity n m θ d :=
      (MaynardSquarefree.density_prodPrimeFactors n m θ hsf).symm
    have heq : ((univ : Finset (Fin m → Fin N)).filter (fun a => d ∣ V a)) =
        univ.filter (fun a => (d : ℤ) ∣ gridForm n m θ N a) := by
      ext a; simp [V, Int.natCast_dvd]
    rw [heq,hnu,hmass]
    apply (hrem d hsf (hdz.trans hzN)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hdz) hK) (by positivity)
  have h := finite_form_bound (univ : Finset (Fin m → Fin N)) V hz (primeDensity n m θ)
    (fun p hp _ => primeDensity_bounds hn hm hmn hp) hE hf
  rw [hmass] at h
  apply h.trans
  apply add_le_add le_rfl
  calc
    _ = K * ((z : ℝ)^4 * (N : ℝ)^(m-1)) := by dsimp [E]; ring
    _ ≤ K * ((N : ℝ)^(1/2 : ℝ) * (N : ℝ)^(m-1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz4 (by positivity)) hK
    _ = _ := by
      congr 1
      rw [←Real.rpow_natCast (N : ℝ) (m-1), ←Real.rpow_add hx, Nat.cast_sub (show 1 ≤ m by omega)]
      simp only [Nat.cast_one]
      congr 1
      ring

theorem positive_prime_le_sifted_small (n k θ N z : ℕ) (hm : 0 < n-k) :
    (positivePrimeBox n (n-k) θ N).card ≤
      (siftedBox n (n-k) θ N z).card + N^((n-k)-1) * n * (2*z+1) := by
  classical
  let V := fun a => (gridForm n (n-k) θ N a).natAbs
  let small := (univ : Finset (Fin (n-k) → Fin N)).filter (fun a => V a ≤ z^n)
  have hs : positivePrimeBox n (n-k) θ N ⊆ siftedBox n (n-k) θ N z ∪ small := by
    intro a ha
    have hp : (V a).Prime := (mem_filter.mp ha).2.2
    by_cases hb : V a ≤ z
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hb.trans (Nat.le_self_pow (by omega : n ≠ 0) z)⟩)
    · apply mem_union_left; apply mem_filter.mpr
      refine ⟨mem_univ _, Nat.Coprime.symm ((hp.coprime_iff_not_dvd).mpr ?_)⟩
      exact fun h => hb (hp.dvd_primorial_iff.mp h)
  apply (card_le_card hs).trans ((card_union_le ..).trans ?_)
  exact Nat.add_le_add_left (MaynardSmallNorm.frozen_small_norm_card n k θ N z hm) _

theorem frozen_sifted_bound {n m θ N : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hN : 1 ≤ N) :
    ((siftedBox n m θ N (level N)).card : ℝ) ≤
      (N : ℝ)^m / normalizingSum (primeDensity n m θ) (primorial (level N)) (level N) +
        ((m : ℝ)*2^(m-1)) * (N : ℝ)^((m : ℝ)-1/2) := by
  apply frozen_sifted_of_remainders hn hm hmn hN (by positivity)
  intro d hsf hdN
  have h := MaynardSquarefree.squarefree_box_sieve_error n m θ N d hsf hdN
  rw [← MaynardSquarefree.density_prodPrimeFactors n m θ hsf] at h
  exact h

theorem frozen_prime_bound {n k θ N : ℕ} (hm : 0 < n-k) (hN : 1 ≤ N) :
    ((positivePrimeBox n (n-k) θ N).card : ℝ) ≤
      (N : ℝ)^(n-k) / normalizingSum (primeDensity n (n-k) θ) (primorial (level N)) (level N) +
      (((n-k : ℕ) : ℝ)*2^((n-k)-1) + 3*n) * (N : ℝ)^(((n-k : ℕ) : ℝ)-1/2) := by
  let m := n-k
  have hm' : 1 ≤ m := hm
  have hx : 0 < (N : ℝ) := by exact_mod_cast hN
  have hx1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : ((level N : ℕ) : ℝ) ≤ (N : ℝ)^(1/2 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hx.le (1/8 : ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have h1 : 1 ≤ (N : ℝ)^(1/2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hpow : (N : ℝ)^(m-1) * (N : ℝ)^(1/2 : ℝ) = (N : ℝ)^((m : ℝ)-1/2) := by
    rw [←Real.rpow_natCast (N : ℝ) (m-1),←Real.rpow_add hx,Nat.cast_sub hm',Nat.cast_one]
    congr 1; ring
  have hs : (N : ℝ)^(m-1) * n * (2*(level N : ℝ)+1) ≤ (3*n) * (N : ℝ)^((m : ℝ)-1/2) := by
    calc
      _ ≤ (N : ℝ)^(m-1) * n * (3 * (N : ℝ)^(1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (3*n) * ((N : ℝ)^(m-1) * (N : ℝ)^(1/2 : ℝ)) := by ring
      _ = _ := by rw [hpow]
  have hf := frozen_sifted_bound (θ := θ) (by omega : 0 < n) hm (Nat.sub_le ..) hN
  have had : ((positivePrimeBox n m θ N).card : ℝ) ≤ (siftedBox n m θ N (level N)).card +
      (N : ℝ)^(m-1) * n * (2*(level N : ℝ)+1) := by
    exact_mod_cast positive_prime_le_sifted_small n k θ N (level N) hm
  change _ ≤ _ + (((m : ℝ)*2^(m-1)) + 3*n) * (N : ℝ)^((m : ℝ)-1/2)
  rw [add_mul]
  exact had.trans ((add_le_add hf hs).trans_eq (add_assoc ..))

theorem level_log_lower : ∀ᶠ N : ℕ in Filter.atTop,
    Real.log (N : ℝ) / 16 ≤ Real.log (level N : ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/16)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 2,Filter.eventually_ge_atTop (1 : ℕ)] with N h hN
  have hx : 0 < (N : ℝ) := by exact_mod_cast hN
  change 2 ≤ (N : ℝ)^(1/16 : ℝ) at h
  have h8 : (N : ℝ)^(1/8 : ℝ) = ((N : ℝ)^(1/16 : ℝ))^2 :=
    by convert Real.rpow_mul_natCast hx.le (1/16 : ℝ) 2 using 2; norm_num
  have hfl : (N : ℝ)^(1/8 : ℝ) < (level N : ℝ)+1 := Nat.lt_floor_add_one _
  rw [h8] at hfl
  have hz : (N : ℝ)^(1/16 : ℝ) ≤ (level N : ℝ) := by nlinarith
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hx _) hz
  rw [Real.log_rpow hx] at hl
  linarith

theorem frozen_prime_upper_of_denominator {n k θ : ℕ} (hm : 0 < n-k)
    (hG : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℕ in Filter.atTop,
      c * Real.log (z : ℝ) ≤ normalizingSum (primeDensity n (n-k) θ) (primorial z) z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ((positivePrimeBox n (n-k) θ N).card : ℝ) ≤ C * (N : ℝ)^(n-k)/Real.log (N : ℝ) := by
  obtain ⟨c,hc,hcG⟩ := hG
  obtain ⟨z₀,hz₀⟩ := Filter.eventually_atTop.mp hcG
  let m := n-k
  let K := (m : ℝ)*2^(m-1) + 3*(n : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨16/c+2*K,by positivity,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (z₀ : ℝ),level_log_lower, Filter.eventually_ge_atTop (2 : ℕ)] with N hbase hlog hN
  have hx : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let G := normalizingSum (primeDensity n m θ) (primorial (level N)) (level N)
  have hden : c * (Real.log (N : ℝ)/16) ≤ G :=
    (mul_le_mul_of_nonneg_left hlog hc.le).trans (hz₀ _ (Nat.le_floor hbase))
  have hgp : 0 < G := lt_of_lt_of_le (by positivity) hden
  have hmain : (N : ℝ)^m / G ≤ (16/c) * (N : ℝ)^m / Real.log (N : ℝ) := by
    apply (div_le_div_iff₀ hgp hL).mpr
    have he : Real.log (N : ℝ) ≤ (16/c)*G := by
      apply (le_div_iff₀ hc).mpr _ |>.trans_eq (by ring : G*16/c = (16/c)*G)
      linarith only [hden]
    calc
      _ ≤ (N : ℝ)^m * ((16/c)*G) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hlg := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ)<1/2)
  have hpow : (N : ℝ)^((m : ℝ)-1/2) * (N : ℝ)^(1/2 : ℝ) = (N : ℝ)^m := by
    rw [←Real.rpow_add hx,sub_add_cancel,Real.rpow_natCast]
  have herr : (N : ℝ)^((m : ℝ)-1/2) ≤ 2*(N : ℝ)^m/Real.log (N : ℝ) := by
    apply (le_div_iff₀ hL).mpr
    calc
      _ ≤ (N : ℝ)^((m : ℝ)-1/2) * (2*(N : ℝ)^(1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlg]) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [←hpow]; ring
  apply (frozen_prime_bound (θ := θ) hm (by omega : 1 ≤ N)).trans
  change (N : ℝ)^m/G + K * (N : ℝ)^((m : ℝ)-1/2) ≤ _
  apply (add_le_add hmain (mul_le_mul_of_nonneg_left herr hK)).trans_eq
  ring

theorem primeDensity_le_inv {n m θ p : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hmn : m ≤ n) (hp : p.Prime) :
    primeDensity n m θ p ≤ (2*(n : ℝ)+(n : ℝ)^2)/(p : ℝ) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let f := MaynardPureNorm.purePolynomial n (θ : ZMod p)
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ hn.ne'
  have hdeg : f.natDegree = n := Polynomial.natDegree_X_pow_sub_C _
  let r := (MaynardLocalDensity.distinctRoots f).card
  have hcard : r ≤ n := (@Multiset.toFinset_card_le (ZMod p) (Classical.decEq _) f.roots).trans
    ((Polynomial.card_roots' f).trans_eq hdeg)
  have he0 := MaynardSingular.normalized_density_error p hm f hf
  rw [hdeg, ← grid_bad_count p hn hmn] at he0
  change |primeDensity n m θ p - (r : ℝ)/(p : ℝ)| ≤ ((n : ℝ)+(n : ℝ)^2)/(p:ℝ)^2 at he0
  have hpp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hr : (r : ℝ)/(p : ℝ) ≤ (n : ℝ)/p := div_le_div_of_nonneg_right (by exact_mod_cast hcard) hpp.le
  have hsq : ((n : ℝ)+(n : ℝ)^2)/(p:ℝ)^2 ≤ ((n : ℝ)+(n : ℝ)^2)/(p:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hpp (by nlinarith)
  rw [show 2*(n : ℝ)+(n : ℝ)^2 = (n : ℝ)+((n : ℝ)+(n : ℝ)^2) by ring, add_div]
  linarith only [(abs_le.mp he0).2, hsq, hr]

theorem denominator_eq (g : ℕ → ℝ) (z : ℕ) :
    normalizingSum g (primorial z) z = MaynardSelbergDenominator.denominator g z := by
  have hsets : MaynardSelbergDenominator.primes z = Nat.primesLE z := by
    ext p
    change p ∈ (Finset.Icc 2 z).filter Nat.Prime ↔ _
    rw [Finset.mem_filter,Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩
  unfold normalizingSum MaynardSelbergDenominator.denominator MaynardSelbergDenominator.primorial
  rw [primorial_eq_prod_primesLE,hsets]
  rfl

theorem frozen_prime_upper_of_euler {n k θ : ℕ} (hm : 2 ≤ n-k)
    (heuler : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in Filter.atTop,
      (∏ p ∈ (Icc 2 z).filter Nat.Prime, (1 - primeDensity n (n-k) θ p)) ≤ C / Real.log (z : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ((positivePrimeBox n (n-k) θ N).card : ℝ) ≤ C * (N : ℝ)^(n-k)/Real.log (N : ℝ) := by
  obtain ⟨C,hC,hCE⟩ := heuler
  have hn : 0 < n := by omega
  have hm' : 0 < n-k := by omega
  have hg (p : ℕ) (hp : p.Prime) := primeDensity_bounds (θ := θ) hn hm' (Nat.sub_le ..) hp
  have hk' (p : ℕ) (_ : 0 ≤ p) (hp : p.Prime) := primeDensity_le_inv (θ := θ) hn hm (Nat.sub_le ..) hp
  obtain ⟨c,hc,hd⟩ := MaynardSelbergDenominator.denominator_lower (primeDensity n (n-k) θ)
    (fun p hp => ⟨(hg p hp).1.le,(hg p hp).2⟩) hC hk' hCE
  apply frozen_prime_upper_of_denominator hm'
  exact ⟨c,hc,by simpa only [denominator_eq] using hd⟩

end MaynardSelbergUpper
