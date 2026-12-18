import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseSwitch

namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

def win (T : ℕ) := Ioc T (5*T/4)
def pool (N T : ℕ) := ((win T).filter Nat.Prime).image (fun p => N-p)
def mass (T : ℕ) := ∫ t in (T : ℝ)..(5 * (T : ℝ) / 4), 1 / Real.log t
def err (T m a : ℕ) :=
  (((win T).filter (fun p => p.Prime ∧ p % m = a % m)).card : ℝ) -
    ∫ t in (T : ℝ)..(5 * (T : ℝ) / 4), (1 / (Nat.totient m : ℝ)) / Real.log t

def R (N T : ℕ) := ((win T).filter (fun p => p.Prime ∧ 1 < N - p ∧
    ArithmeticFunction.cardFactors (N - p) ≤ 2)).card

def U (N T : ℕ) := 2 * singularFactor N 1 * (((5 * T / 4 - T : ℕ)) : ℝ) /
  (Real.log (T : ℝ) * Real.log (N : ℝ))

lemma series (N : ℕ) :
    (2 * (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      2 * singularFactor N 1 := by
  unfold singularFactor
  rw [mul_one, mul_assoc]
  congr 2
  unfold twinConst
  let f : Nat.Primes → ℝ := fun p => if 2 < p.val then 1 - 1 / ((p.val : ℝ)-1)^2 else 1
  let j : {p : ℕ // p.Prime ∧ 2 < p} → Nat.Primes := fun p => ⟨p.val,p.property.1⟩
  have hin : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun r : Nat.Primes => r.val) h)
  have hs : Function.mulSupport f ⊆ Set.range j := by
    intro p hp
    have h : 2 < p.val := by
      by_contra h
      exact hp (ite_eq_right h)
    exact ⟨⟨p.val,p.property,h⟩,rfl⟩
  refine Eq.trans ?_ (hin.tprod_eq hs)
  apply tprod_congr
  intro p
  exact (ite_eq_left p.property.2).symm

lemma window_info {N T : ℕ} (hN : 8 ≤ N) (ht : 2*T ≤ N) :
    ∀ n ∈ pool N T, 1 < n ∧ n < N := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  have := mem_Ioc.mp (mem_filter.mp hp).1
  omega

lemma transfer (N T : ℕ) (ht : 2*T ≤ N) (P : ℕ → Prop) :
    count (pool N T) P = (((win T).filter (fun p => p.Prime ∧ P (N-p))).card : ℝ) := by
  unfold count pool
  rw [filter_image, card_image_of_injOn, filter_filter]
  intro p hp q hq heq
  have hp' := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hq' := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1
  change N-p = N-q at heq
  omega

lemma err_eq (N T m : ℕ) (ht : 2*T ≤ N) :
    discrepancy (pool N T) (mass T) m = err T m N := by
  unfold discrepancy
  have hcard : (((pool N T).filter (fun n => m ∣ n)).card : ℝ) = count (pool N T) (fun n => m ∣ n) := by unfold count; congr!
  rw [hcard]
  rw [transfer N T ht]
  unfold err mass
  congr 1
  · congr 2
    ext p
    simp only [mem_filter]
    refine and_congr_right fun hp => and_congr_right fun _ => ?_
    have := mem_Ioc.mp hp
    exact (Nat.modEq_iff_dvd' (n := m) (by omega : p ≤ N)).symm
  · rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    ring

def coef (N T m : ℕ) : ℝ :=
  if m ∈ moduli N then if 0 ≤ err T m N then -1 else 1 else 0

lemma signs (N T : ℕ) (ht : 2*T ≤ N) :
    ∑ m ∈ Icc 1 ⌊(N : ℝ) ^ θg⌋₊, coef N T m * err T m N =
      -total (pool N T) (mass T) N := by
  unfold total
  rw [← sum_neg_distrib, moduli, sum_filter]
  refine sum_congr rfl fun m hm => ?_
  rw [err_eq N T m ht]
  simp only [coef, moduli, mem_filter, hm, true_and]
  split_ifs with h he
  · rw [abs_of_nonneg he]; ring
  · rw [abs_of_neg (lt_of_not_ge he)]; ring
  · ring

lemma coef_spec (N T : ℕ) :
    (∀ m, |coef N T m| ≤ 1) ∧
    (∀ m, ⌊(N : ℝ) ^ θg⌋₊ < m → coef N T m = 0) ∧
    (∀ m, ¬ Nat.Coprime N m → coef N T m = 0) := by
  refine ⟨fun m => ?_,fun m hm => ?_,fun m hm => ?_⟩
  · unfold coef
    split_ifs <;> norm_num
  · exact ite_eq_right fun h => hm.not_ge (mem_Icc.mp (mem_filter.mp h).1).2
  · exact ite_eq_right fun h => hm (mem_filter.mp h).2

lemma mass_nn {T : ℕ} (ht : 2 ≤ T) : 0 ≤ mass T := by
  have ht' : (2 : ℝ) ≤ T := by exact_mod_cast ht
  apply intervalIntegral.integral_nonneg (by linarith : (T : ℝ) ≤ 5*T/4)
  intro t h
  exact one_div_nonneg.mpr (Real.log_nonneg (by linarith [h.1]))

theorem window_lower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ T : ℕ, 2 ≤ T → 2*T ≤ N →
      margin δ * scale N (mass T) - losses (pool N T) N +
        (∑ m ∈ Icc 1 ⌊(N : ℝ) ^ θg⌋₊, coef N T m * err T m N) ≤ (R N T : ℝ) := by
  filter_upwards [direct hδ, eventually_ge_atTop 8] with N hd hN
  intro he T ht hn
  rw [signs N T hn]
  have hs := switching N he (pool N T) (window_info hN hn)
  have hgood : count (pool N T) good = (R N T : ℝ) := by
    rw [transfer N T hn]
    unfold good R
    congr!
  linarith only [hd he (pool N T) (mass T) (mass_nn ht), hs, hgood]
end
end OriginSieve
