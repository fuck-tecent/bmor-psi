import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.TriangleLogSaving.F05cV2

open Finset Real

noncomputable section

/-- Real product monotonicity (avoiding MulLeftMono on ℝ). -/
lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hps (hfa.trans hfga)

lemma real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using real_prod_le_prod s (fun _ => (1 : ℝ)) f (fun _ _ => zero_le_one) hf

lemma real_prod_le_prod_of_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) (f : ι → ℝ) (hf1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    real_one_le_prod _ f (fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1)
  have hs0 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => zero_le_one.trans (hf1 i (hst hi)))
  calc ∏ i ∈ s, f i = 1 * ∏ i ∈ s, f i := (one_mul _).symm
    _ ≤ (∏ i ∈ t \ s, f i) * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right h1 hs0

lemma real_prod_le_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  rw [Real.exp_sum]
  exact real_prod_le_prod s (fun i => 1 + f i) (fun i => Real.exp (f i))
    (fun i hi => by linarith [hf i hi])
    (fun i _ => by linarith [Real.add_one_le_exp (f i)])

lemma finset_sum_union_le {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s ∪ t, 0 ≤ f i) :
    (∑ i ∈ s ∪ t, f i) ≤ (∑ i ∈ s, f i) + (∑ i ∈ t, f i) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ i ∈ s ∩ t, f i :=
    Finset.sum_nonneg (fun i hi => hf i (Finset.mem_union_left t (Finset.mem_inter.mp hi).1))
  linarith

lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le (t a) (s.biUnion t) f (fun b _ => hf b)).trans
      (add_le_add le_rfl ih)

lemma finset_sum_insert_le {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι) (f : ι → ℝ)
    (hf : 0 ≤ f a) :
    (∑ i ∈ insert a s, f i) ≤ f a + ∑ i ∈ s, f i := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; linarith
  · rw [Finset.sum_insert ha]

/-- Twin prime constant local factor. -/
def twinB (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def coeffA (q : ℕ) : ℝ :=
  if 2 ≤ q ∧ Squarefree q then 1 / (Nat.totient q : ℝ) ^ 2 else 0

def singS (n : ℕ) : ℝ :=
  if 2 ∣ n then
    2 * (∏' p, twinB p) *
      (∏ p ∈ n.primeFactors, if 2 < p then 1 + 1 / ((p : ℝ) - 2) else 1)
  else 0

lemma twinB_pos (p : ℕ) : 0 < twinB p := by
  unfold twinB
  split_ifs with h
  · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

lemma twinB_ge_three_quarters (p : ℕ) : (3 / 4 : ℝ) ≤ twinB p := by
  unfold twinB
  split_ifs with h
  · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

lemma twinB_le_one (p : ℕ) : twinB p ≤ 1 := by
  unfold twinB
  split_ifs with h
  · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

lemma summable_inv_sub_one_sq :
    Summable (fun p : ℕ => if 2 ≤ p then (1 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) := by
  rw [← summable_nat_add_iff 2]
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs1 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr hs
  refine hs1.congr (fun n => ?_)
  have h2 : 2 ≤ n + 2 := by omega
  simp only [h2, ↓reduceIte]
  push_cast
  ring

lemma twinB_multipliable_and_pos : Multipliable twinB ∧ 0 < ∏' p, twinB p := by
  have hlog_summable : Summable (fun p : ℕ => -Real.log (twinB p)) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
      (summable_inv_sub_one_sq.mul_left 2)
    · exact neg_nonneg.mpr (Real.log_nonpos (twinB_pos p).le (twinB_le_one p))
    · have h1 := Real.one_sub_inv_le_log_of_pos (twinB_pos p)
      have h2 : -Real.log (twinB p) ≤ (twinB p)⁻¹ - 1 := by linarith
      have h3 : (twinB p)⁻¹ - 1 = (1 - twinB p) / twinB p := by
        have hpos : twinB p ≠ 0 := (twinB_pos p).ne'
        field_simp
      have h4 : (1 - twinB p) / twinB p ≤ 2 * (1 - twinB p) := by
        have hge : (1 / 2 : ℝ) ≤ twinB p := by linarith [twinB_ge_three_quarters p]
        have hnn : 0 ≤ 1 - twinB p := by linarith [twinB_le_one p]
        rw [div_le_iff₀ (twinB_pos p)]
        nlinarith
      have h5 : 1 - twinB p ≤ if 2 ≤ p then (1 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0 := by
        unfold twinB
        split_ifs with h h2p
        · linarith
        · exfalso; exact h2p h.1.two_le
        · rw [sub_self]; positivity
        · norm_num
      linarith
  have hlog : Summable (fun p : ℕ => Real.log (twinB p)) := by
    simpa using hlog_summable.neg
  obtain ⟨L, hL⟩ := hlog
  have hprod : HasProd twinB (Real.exp L) := by
    rw [HasProd]
    have ht := (Real.continuous_exp.tendsto L).comp hL
    refine ht.congr (fun s => ?_)
    simp only [Function.comp_def, Real.exp_sum]
    exact Finset.prod_congr rfl (fun p _ => Real.exp_log (twinB_pos p))
  exact ⟨hprod.multipliable, by rw [hprod.tprod_eq]; exact Real.exp_pos L⟩

/-- Euler product ratio `(q : ℝ) / φ(q) = ∏_{p ∈ q.primeFactors} p / (p - 1)`. -/
lemma nat_div_totient_eq_prod {q : ℕ} (hq : 0 < q) :
    (q : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hQ : (Nat.totient q : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors q
  have hR : (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hQ
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using this
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hprod_eq : (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [div_eq_iff htot_pos.ne', hR]
  calc (q : ℝ) = (q : ℝ) * 1 := (mul_one _).symm
    _ = (q : ℝ) * ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
        (∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1))) := by rw [hprod_eq]
    _ = (∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
        ((q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring

/-- Helper: product of a finset of distinct primes is squarefree with primeFactors = s. -/
lemma prod_primes_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) ∧ (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : Nat.Prime a := hs a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    obtain ⟨hsq, hpf⟩ := ih hsP
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hpP : Nat.Prime p := hsP p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP hpP).mpr hne
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => (hsP p hp).ne_zero)
    rw [Finset.prod_insert ha]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, hsq⟩, ?_⟩
    rw [Nat.primeFactors_mul haP.ne_zero hprod_ne, haP.primeFactors, hpf]
    ext x
    simp

/-- Telescoping bound `∑_{k=2}^X 1/(k*(k-1)) ≤ 1`. -/
lemma sum_inv_mul_sub_one_le_one (X : ℕ) :
    (∑ k ∈ Finset.Icc 2 X, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 1 := by
  have hterm : ∀ k : ℕ, 2 ≤ k →
      (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    field_simp
    ring
  have htel : ∀ m : ℕ, 1 ≤ m →
      (∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) = 1 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ihm =>
      by_cases hm' : m' = 0
      · subst hm'; simp
      · have hm'1 : 1 ≤ m' := by omega
        have hIcc : Finset.Icc 2 (m' + 1) = insert (m' + 1) (Finset.Icc 2 m') := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m' + 1 ∉ Finset.Icc 2 m' := by simp
        rw [hIcc, Finset.sum_insert hnot, ihm hm'1, hterm (m' + 1) (by omega)]
        push_cast
        ring
  by_cases hX : X = 0
  · subst hX; simp
  · rw [htel X (by omega)]
    have : (0 : ℝ) ≤ 1 / (X : ℝ) := by positivity
    linarith

/-- Average bound: `∑_{q=1}^X (q / φ(q))^2 ≤ exp(3) * X`. -/
lemma sum_sq_ratio_le (X : ℕ) :
    (∑ q ∈ Finset.Icc 1 X, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2) ≤ Real.exp 3 * (X : ℝ) := by
  classical
  let u : ℕ → ℝ := fun p => ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1
  let g : ℕ → ℝ := fun d => if Squarefree d then ∏ p ∈ d.primeFactors, u p else 0
  have hu_nonneg : ∀ p : ℕ, Nat.Prime p → 0 ≤ u p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hge1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    unfold u
    nlinarith
  have hg_nonneg : ∀ d : ℕ, 0 ≤ g d := by
    intro d
    unfold g
    split_ifs
    · exact Finset.prod_nonneg (fun p hp => hu_nonneg p (Nat.prime_of_mem_primeFactors hp))
    · exact le_rfl
  have hq_le : ∀ q ∈ Finset.Icc 1 X,
      ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 ≤ ∑ d ∈ q.divisors, g d := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    rw [nat_div_totient_eq_prod hq0, ← Finset.prod_pow]
    have hrew : (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) =
        ∏ p ∈ q.primeFactors, (1 + u p) :=
      Finset.prod_congr rfl (fun p _ => by unfold u; ring)
    rw [hrew, Finset.prod_one_add]
    let img := q.primeFactors.powerset.image (fun s : Finset ℕ => ∏ p ∈ s, p)
    have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ↑q.primeFactors.powerset := by
      intro s1 hs1 s2 hs2 heq
      dsimp only at heq
      have h1P : ∀ p ∈ s1, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs1 hp)
      have h2P : ∀ p ∈ s2, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs2 hp)
      have hpf1 := (prod_primes_squarefree h1P).2
      have hpf2 := (prod_primes_squarefree h2P).2
      rw [← hpf1, ← hpf2, heq]
    have hsub : img ⊆ q.divisors := by
      intro d hd
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
      have hs_sub : s ⊆ q.primeFactors := Finset.mem_powerset.mp hs
      rw [Nat.mem_divisors]
      refine ⟨?_, hq0.ne'⟩
      have hdvd1 : (∏ p ∈ s, p) ∣ (∏ p ∈ q.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset _ _ id hs_sub
      exact hdvd1.trans (Nat.prod_primeFactors_dvd q)
    have hsum_eq : (∑ s ∈ q.primeFactors.powerset, ∏ p ∈ s, u p) = ∑ d ∈ img, g d := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
      obtain ⟨hsq, hpf⟩ := prod_primes_squarefree hsP
      simp only [g, hsq, ↓reduceIte, hpf]
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hg_nonneg d)
  have hstep1 : (∑ q ∈ Finset.Icc 1 X, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2) ≤
      ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ q.divisors, g d :=
    Finset.sum_le_sum hq_le
  have hstep2 : (∑ q ∈ Finset.Icc 1 X, ∑ d ∈ q.divisors, g d) =
      ∑ d ∈ Finset.Icc 1 X, g d * (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ) := by
    have h1 : ∀ q ∈ Finset.Icc 1 X,
        (∑ d ∈ q.divisors, g d) = ∑ d ∈ Finset.Icc 1 X, if d ∣ q then g d else 0 := by
      intro q hq
      have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
      have hqX : q ≤ X := (Finset.mem_Icc.mp hq).2
      have hset : q.divisors = (Finset.Icc 1 X).filter (fun d => d ∣ q) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdq, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hq0, (Nat.le_of_dvd hq0 hdq).trans hqX⟩, hdq⟩
        · rintro ⟨_, hdq⟩
          exact ⟨hdq, hq0.ne'⟩
      rw [hset, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : ∀ d ∈ Finset.Icc 1 X,
      (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    have hsub : (Finset.Icc 1 X).filter (fun q => d ∣ q) ⊆
        (Finset.Icc 1 (X / d)).image (fun k => d * k) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨k, rfl⟩ := hq.2
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact hq.1.2)
    have hle_nat : ((Finset.Icc 1 X).filter (fun q => d ∣ q)).card ≤ X / d := by
      calc ((Finset.Icc 1 X).filter (fun q => d ∣ q)).card
          ≤ ((Finset.Icc 1 (X / d)).image (fun k => d * k)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / d)).card := Finset.card_image_le
        _ = X / d := by simp
    calc (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ)
        ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast hle_nat
      _ ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hstep3 : (∑ d ∈ Finset.Icc 1 X, g d * (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ)) ≤
      (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, g d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have := mul_le_mul_of_nonneg_left (hcard d hd) (hg_nonneg d)
    linarith [show (X : ℝ) * (g d / (d : ℝ)) = g d * ((X : ℝ) / (d : ℝ)) by ring]
  let P := (Finset.Icc 2 X).filter Nat.Prime
  have hstep4 : (∑ d ∈ Finset.Icc 1 X, g d / (d : ℝ)) ≤ ∏ p ∈ P, (1 + u p / (p : ℝ)) := by
    rw [Finset.prod_one_add]
    let S := (Finset.Icc 1 X).filter Squarefree
    have hS : (∑ d ∈ Finset.Icc 1 X, g d / (d : ℝ)) = ∑ d ∈ S, g d / (d : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Squarefree]
      have hz : (∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ Squarefree d), g d / (d : ℝ)) = 0 := by
        refine Finset.sum_eq_zero (fun d hd => ?_)
        have hns : ¬ Squarefree d := (Finset.mem_filter.mp hd).2
        simp [g, hns]
      rw [hz, add_zero]
    rw [hS]
    have hmap_mem : ∀ d ∈ S, d.primeFactors ∈ P.powerset := by
      intro d hd
      rw [Finset.mem_powerset]
      intro p hp
      have hdX : d ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hd0 : d ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd).trans hdX⟩, hpP⟩
    have hinj : Set.InjOn Nat.primeFactors ↑S := by
      intro d1 hd1 d2 hd2 heq
      have hsq1 : Squarefree d1 := (Finset.mem_filter.mp hd1).2
      have hsq2 : Squarefree d2 := (Finset.mem_filter.mp hd2).2
      rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
    have hval : ∀ d ∈ S, g d / (d : ℝ) = ∏ p ∈ d.primeFactors, (u p / (p : ℝ)) := by
      intro d hd
      have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
      have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      rw [Finset.prod_div_distrib, ← hd_eq]
      simp [g, hsq]
    have hsum_img : (∑ d ∈ S, g d / (d : ℝ)) =
        ∑ s ∈ S.image Nat.primeFactors, ∏ p ∈ s, (u p / (p : ℝ)) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl hval
    rw [hsum_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap_mem) (fun s hs _ => ?_)
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hpP : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2
    exact div_nonneg (hu_nonneg p hpP) (by positivity)
  have hstep5 : (∏ p ∈ P, (1 + u p / (p : ℝ))) ≤ Real.exp 3 := by
    have h1 := real_prod_le_exp_sum P (fun p => u p / (p : ℝ)) (fun p hp =>
      div_nonneg (hu_nonneg p (Finset.mem_filter.mp hp).2) (by positivity))
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hle_sum : (∑ p ∈ P, u p / (p : ℝ)) ≤
        3 * ∑ k ∈ Finset.Icc 2 X, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun p hp => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k hk _ => by
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
          positivity))
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      unfold u
      have heq : (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1) / (p : ℝ) =
          (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
        field_simp; ring
      rw [heq]
      have hnum : 2 * (p : ℝ) - 1 ≤ 3 * ((p : ℝ) - 1) := by linarith
      calc (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)
          ≤ (3 * ((p : ℝ) - 1)) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 3 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by field_simp
    linarith [sum_inv_mul_sub_one_le_one X]
  calc (∑ q ∈ Finset.Icc 1 X, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ q.divisors, g d := hstep1
    _ = ∑ d ∈ Finset.Icc 1 X, g d * (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ) := hstep2
    _ ≤ (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, g d / (d : ℝ) := hstep3
    _ ≤ (X : ℝ) * Real.exp 3 := mul_le_mul_of_nonneg_left (hstep4.trans hstep5) (by positivity)
    _ = Real.exp 3 * (X : ℝ) := mul_comm _ _

lemma coeffA_nonneg (q : ℕ) : 0 ≤ coeffA q := by
  unfold coeffA; split_ifs <;> positivity

lemma sum_coeffA_dyadic {R : ℕ} (hR : 1 ≤ R) :
    (∑ q ∈ Finset.Icc (R + 1) (2 * R), coeffA q) ≤ 2 * Real.exp 3 / (R : ℝ) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hterm' : ∀ q ∈ Finset.Icc (R + 1) (2 * R),
      coeffA q ≤ ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 / (R : ℝ) ^ 2 := by
    intro q hq
    have hqR : (R : ℝ) ≤ q := by exact_mod_cast (show R ≤ q by have := (Finset.mem_Icc.mp hq).1; omega)
    unfold coeffA
    split_ifs with h
    · have htot : (0 : ℝ) < (Nat.totient q : ℝ) ^ 2 := by
        have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
        positivity
      have hle : (R : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
      rw [div_pow, div_div, le_div_iff₀ (by positivity), one_div_mul_eq_div, div_le_iff₀ htot]
      nlinarith
    · positivity
  have hsub : Finset.Icc (R + 1) (2 * R) ⊆ Finset.Icc 1 (2 * R) := by
    intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega
  calc (∑ q ∈ Finset.Icc (R + 1) (2 * R), coeffA q)
      ≤ ∑ q ∈ Finset.Icc (R + 1) (2 * R), ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 / (R : ℝ) ^ 2 :=
        Finset.sum_le_sum hterm'
    _ = (∑ q ∈ Finset.Icc (R + 1) (2 * R), ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2) / (R : ℝ) ^ 2 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
    _ ≤ (∑ q ∈ Finset.Icc 1 (2 * R), ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2) / (R : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)
    _ ≤ (Real.exp 3 * ((2 * R : ℕ) : ℝ)) / (R : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (sum_sq_ratio_le (2 * R)) (sq_nonneg _)
    _ = 2 * Real.exp 3 / (R : ℝ) := by
        push_cast; field_simp

lemma sum_coeffA_range_tail (Q M : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ (Finset.range M).filter (fun q => Q < q), coeffA q) ≤ 4 * Real.exp 3 / (Q : ℝ) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  let K := M + 1
  have hcov : (Finset.range M).filter (fun q => Q < q) ⊆
      (Finset.range K).biUnion (fun k => Finset.Icc (2 ^ k * Q + 1) (2 * (2 ^ k * Q))) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    have hdiv_pos : 1 ≤ (q - 1) / Q := (Nat.le_div_iff_mul_le hQ).mpr (by omega)
    let k := Nat.log 2 ((q - 1) / Q)
    have hk_le : 2 ^ k ≤ (q - 1) / Q := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : (q - 1) / Q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hk_bound : k < K := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ q - 1 := hk_le.trans (Nat.div_le_self _ _)
      omega
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_bound, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have := (Nat.le_div_iff_mul_le hQ).mp hk_le
      omega
    · have hmul : q - 1 < 2 ^ (k + 1) * Q := (Nat.div_lt_iff_lt_mul hQ).mp hk_lt
      have hpow : 2 ^ (k + 1) * Q = 2 * (2 ^ k * Q) := by ring
      omega
  have h1 : (∑ q ∈ (Finset.range M).filter (fun q => Q < q), coeffA q) ≤
      ∑ k ∈ Finset.range K, ∑ q ∈ Finset.Icc (2 ^ k * Q + 1) (2 * (2 ^ k * Q)), coeffA q := by
    calc (∑ q ∈ (Finset.range M).filter (fun q => Q < q), coeffA q)
        ≤ ∑ q ∈ (Finset.range K).biUnion (fun k => Finset.Icc (2 ^ k * Q + 1) (2 * (2 ^ k * Q))),
            coeffA q :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => coeffA_nonneg _)
      _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ Finset.Icc (2 ^ k * Q + 1) (2 * (2 ^ k * Q)), coeffA q :=
          finset_sum_biUnion_le _ _ coeffA coeffA_nonneg
  have h2 : (∑ k ∈ Finset.range K, ∑ q ∈ Finset.Icc (2 ^ k * Q + 1) (2 * (2 ^ k * Q)), coeffA q) ≤
      ∑ k ∈ Finset.range K, (2 * Real.exp 3 / (Q : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hR1 : 1 ≤ 2 ^ k * Q := Nat.mul_pos (Nat.two_pow_pos k) hQ
    have hd := sum_coeffA_dyadic hR1
    refine hd.trans_eq ?_
    push_cast
    rw [one_div_pow]
    field_simp
  have hgeom : (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    have heq : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
    linarith
  calc (∑ q ∈ (Finset.range M).filter (fun q => Q < q), coeffA q)
      ≤ ∑ k ∈ Finset.range K, (2 * Real.exp 3 / (Q : ℝ)) * ((1 / 2 : ℝ) ^ k) := h1.trans h2
    _ = (2 * Real.exp 3 / (Q : ℝ)) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.exp 3 / (Q : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 4 * Real.exp 3 / (Q : ℝ) := by ring

lemma summable_coeffA_and_tail (Q : ℕ) (hQ : 1 ≤ Q) :
    Summable coeffA ∧ (∑' q : ℕ, if Q < q then coeffA q else 0) ≤ 4 * Real.exp 3 / (Q : ℝ) := by
  have hfull : Summable coeffA := by
    refine summable_of_sum_range_le (c := 4 * Real.exp 3 / (1 : ℝ)) coeffA_nonneg (fun n => ?_)
    have hsub : Finset.range n ⊆ insert 0 (insert 1 ((Finset.range n).filter (fun q => 1 < q))) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hq ⊢
      omega
    have h0 : coeffA 0 = 0 := by simp [coeffA]
    have h1' : coeffA 1 = 0 := by simp [coeffA]
    calc ∑ q ∈ Finset.range n, coeffA q
        ≤ ∑ q ∈ insert 0 (insert 1 ((Finset.range n).filter (fun q => 1 < q))), coeffA q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => coeffA_nonneg _)
      _ ≤ coeffA 0 + (coeffA 1 + ∑ q ∈ (Finset.range n).filter (fun q => 1 < q), coeffA q) :=
          (finset_sum_insert_le _ _ _ (coeffA_nonneg 0)).trans
            (add_le_add le_rfl (finset_sum_insert_le _ _ _ (coeffA_nonneg 1)))
      _ ≤ 4 * Real.exp 3 / (1 : ℝ) := by
          rw [h0, h1', zero_add, zero_add]
          exact sum_coeffA_range_tail 1 n le_rfl
  refine ⟨hfull, ?_⟩
  refine Real.tsum_le_of_sum_range_le (fun q => by
    split_ifs
    · exact coeffA_nonneg q
    · exact le_rfl) (fun n => ?_)
  rw [← Finset.sum_filter]
  exact sum_coeffA_range_tail Q n hQ

/-- Prime power `p^(m/p)` divides `m!`. -/

def ramaNeg (q n : ℕ) : ℂ :=
  ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
    Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * (-(r : ℝ) / (q : ℝ)) : ℝ) : ℂ))

lemma ramaNeg_prime {p n : ℕ} (hp : Nat.Prime p) :
    ramaNeg p n = (((if p ∣ n then (p : ℝ) - 1 else -1) : ℝ) : ℂ) := by
  have hp0 : 0 < p := hp.pos
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hfilt : (Finset.range p).filter (fun r => Nat.Coprime r p) = (Finset.range p).erase 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hcop⟩
      refine ⟨?_, hr⟩
      intro hr0; subst hr0; simp [hp.ne_one] at hcop
    · rintro ⟨hr0, hr⟩
      refine ⟨hr, ?_⟩
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) hr)).symm
  let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * (-(1 : ℝ) / (p : ℝ)) : ℝ) : ℂ))
  have hterm : ∀ r : ℕ,
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * (-(r : ℝ) / (p : ℝ)) : ℝ) : ℂ)) = ω ^ r := by
    intro r
    unfold ω
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : ramaNeg p n = (∑ r ∈ Finset.range p, ω ^ r) - 1 := by
    unfold ramaNeg
    rw [hfilt]
    have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp0
    have hadd := Finset.add_sum_erase (Finset.range p) (fun r => ω ^ r) h0
    have hcongr : (∑ r ∈ (Finset.range p).erase 0,
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * (-(r : ℝ) / (p : ℝ)) : ℝ) : ℂ))) =
        ∑ r ∈ (Finset.range p).erase 0, ω ^ r :=
      Finset.sum_congr rfl (fun r _ => hterm r)
    rw [hcongr]
    simp only [pow_zero] at hadd
    linear_combination hadd
  rw [hsum]
  by_cases hdvd : p ∣ n
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      unfold ω
      have heq : Complex.I * ((2 * Real.pi * ((p * k : ℕ) : ℝ) * (-(1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
          (-(k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hpC]
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I (-(k : ℤ))
    rw [hω1]
    simp
  · simp only [hdvd, ↓reduceIte]
    have hωp : ω ^ p = 1 := by
      unfold ω
      rw [← Complex.exp_nat_mul]
      have heq : (p : ℂ) * (Complex.I * ((2 * Real.pi * (n : ℝ) * (-(1 : ℝ) / (p : ℝ)) : ℝ) : ℂ)) =
          (-(n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hpC]
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ))
    have hω_ne : ω ≠ 1 := by
      intro h1
      unfold ω at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hmul : ((n : ℝ) * (-(1 : ℝ) / (p : ℝ)) : ℂ) = (m : ℂ) := by
        have h1' : (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℝ) * (-(1 : ℝ) / (p : ℝ)) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          push_cast at hm ⊢
          linear_combination hm
        exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) h1'
      have hreal : (n : ℝ) * (-(1 : ℝ) / (p : ℝ)) = (m : ℝ) := by
        have := congrArg Complex.re hmul
        simpa using this
      have hmulR : -(n : ℝ) = (m : ℝ) * (p : ℝ) := by
        field_simp [hpR] at hreal
        linarith
      have hmulZ : -(n : ℤ) = m * (p : ℤ) := by exact_mod_cast hmulR
      have hdZ : (p : ℤ) ∣ (n : ℤ) := ⟨-m, by linarith⟩
      exact hdvd (Int.natCast_dvd_natCast.mp hdZ)
    have hgeom : (∑ r ∈ Finset.range p, ω ^ r) = 0 := by
      have hg := geom_sum_mul ω p
      rw [hωp, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hω_ne)
    rw [hgeom]
    norm_num

private lemma nat_coprime_mod_left_iff (a b : ℕ) : Nat.Coprime (a % b) b ↔ Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm a b, Nat.gcd_rec b a]

/-- Multiplicativity of `ramaNeg` for coprime `q1, q2`. -/
lemma ramaNeg_mul_coprime {q1 q2 : ℕ} (hq1 : 0 < q1) (hq2 : 0 < q2) (hcop : Nat.Coprime q1 q2)
    (n : ℕ) : ramaNeg (q1 * q2) n = ramaNeg q1 n * ramaNeg q2 n := by
  let S1 := (Finset.range q1).filter (fun r => Nat.Coprime r q1)
  let S2 := (Finset.range q2).filter (fun r => Nat.Coprime r q2)
  let S12 := (Finset.range (q1 * q2)).filter (fun r => Nat.Coprime r (q1 * q2))
  let f : ℕ × ℕ → ℕ := fun p => (p.1 * q2 + p.2 * q1) % (q1 * q2)
  have hmaps : ∀ p ∈ S1 ×ˢ S2, f p ∈ S12 := by
    intro ⟨r1, r2⟩ hr
    simp only [S1, S2, S12, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq1 hq2), ?_⟩
    rw [Nat.coprime_mul_iff_right]
    have hmod1 : (r1 * q2 + r2 * q1) % (q1 * q2) % q1 = (r1 * q2) % q1 := by
      rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
    have hmod2 : (r1 * q2 + r2 * q1) % (q1 * q2) % q2 = (r2 * q1) % q2 := by
      rw [Nat.mod_mul_left_mod, add_comm, Nat.add_mul_mod_self_right]
    constructor
    · dsimp only [f]
      rw [← nat_coprime_mod_left_iff, hmod1, nat_coprime_mod_left_iff]
      exact hr.1.2.mul_left hcop.symm
    · dsimp only [f]
      rw [← nat_coprime_mod_left_iff, hmod2, nat_coprime_mod_left_iff]
      exact hr.2.2.mul_left hcop
  have hinj : ∀ a ∈ S1 ×ˢ S2, ∀ b ∈ S1 ×ˢ S2, f a = f b → a = b := by
    intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
    simp only [S1, S2, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at ha hb
    simp only [f] at heq
    have hm1 : (a1 * q2) % q1 = (b1 * q2) % q1 := by
      have := congrArg (fun x => x % q1) heq
      simpa [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right] using this
    have hm2 : (a2 * q1) % q2 = (b2 * q1) % q2 := by
      have := congrArg (fun x => x % q2) heq
      simpa [Nat.mod_mul_left_mod, add_comm, Nat.add_mul_mod_self_right] using this
    have h1 : a1 = b1 := by
      have hmodeq : a1 * q2 ≡ b1 * q2 [MOD q1] := hm1
      have hcancel := Nat.ModEq.cancel_right_of_coprime hcop hmodeq
      exact Nat.ModEq.eq_of_lt_of_lt hcancel ha.1.1 hb.1.1
    have h2 : a2 = b2 := by
      have hmodeq : a2 * q1 ≡ b2 * q1 [MOD q2] := hm2
      have hcancel := Nat.ModEq.cancel_right_of_coprime hcop.symm hmodeq
      exact Nat.ModEq.eq_of_lt_of_lt hcancel ha.2.1 hb.2.1
    exact Prod.ext h1 h2
  have hsurj : ∀ r ∈ S12, ∃ p ∈ S1 ×ˢ S2, f p = r := by
    intro r hr
    simp only [S12, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨c1, hc1⟩ := Nat.coprime_mul_iff_right.mp hr.2
    let u : ℤ := Nat.gcdA q2 q1
    let v : ℤ := Nat.gcdB q2 q1
    have huv : (Nat.gcd q2 q1 : ℤ) = (q2 : ℤ) * u + (q1 : ℤ) * v := Nat.gcd_eq_gcd_ab q2 q1
    have hgcd : (Nat.gcd q2 q1 : ℤ) = 1 := by exact_mod_cast hcop.symm.gcd_eq_one
    let r1 : ℕ := Int.toNat ((r * u) % (q1 : ℤ))
    let r2 : ℕ := Int.toNat ((r * v) % (q2 : ℤ))
    have hr1_lt : r1 < q1 := by
      have hnn : 0 ≤ (r * u) % (q1 : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq1.ne')
      have hlt : (r * u) % (q1 : ℤ) < (q1 : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq1)
      omega
    have hr2_lt : r2 < q2 := by
      have hnn : 0 ≤ (r * v) % (q2 : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq2.ne')
      have hlt : (r * v) % (q2 : ℤ) < (q2 : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq2)
      omega
    have hr1_Z : (r1 : ℤ) = (r * u) % (q1 : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq1.ne'))
    have hr2_Z : (r2 : ℤ) = (r * v) % (q2 : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq2.ne'))
    have hcong1 : (r1 * q2 + r2 * q1 : ℤ) % (q1 : ℤ) = (r : ℤ) % (q1 : ℤ) := by
      have : (r1 * q2 + r2 * q1 : ℤ) % (q1 : ℤ) = ((r1 : ℤ) * (q2 : ℤ)) % (q1 : ℤ) := by
        rw [Int.add_mul_emod_self_right]
      rw [this, hr1_Z, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
        show (r : ℤ) * u * (q2 : ℤ) = (r : ℤ) * (1 - (q1 : ℤ) * v) by
          linear_combination -(r : ℤ) * (hgcd.symm.trans huv)]
      rw [mul_sub, mul_one, show (r : ℤ) * ((q1 : ℤ) * v) = ((r : ℤ) * v) * (q1 : ℤ) by ring,
        Int.sub_mul_emod_self_right]
    have hcong2 : (r1 * q2 + r2 * q1 : ℤ) % (q2 : ℤ) = (r : ℤ) % (q2 : ℤ) := by
      have : (r1 * q2 + r2 * q1 : ℤ) % (q2 : ℤ) = ((r2 : ℤ) * (q1 : ℤ)) % (q2 : ℤ) := by
        rw [add_comm, Int.add_mul_emod_self_right]
      rw [this, hr2_Z, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
        show (r : ℤ) * v * (q1 : ℤ) = (r : ℤ) * (1 - (q2 : ℤ) * u) by
          linear_combination -(r : ℤ) * (hgcd.symm.trans huv)]
      rw [mul_sub, mul_one, show (r : ℤ) * ((q2 : ℤ) * u) = ((r : ℤ) * u) * (q2 : ℤ) by ring,
        Int.sub_mul_emod_self_right]
    have hmod1 : (r1 * q2 + r2 * q1) % q1 = r % q1 := by exact_mod_cast hcong1
    have hmod2 : (r1 * q2 + r2 * q1) % q2 = r % q2 := by exact_mod_cast hcong2
    have hmodeq12 : r1 * q2 + r2 * q1 ≡ r [MOD q1 * q2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
    have hfeq : f (r1, r2) = r := by
      unfold f
      rw [hmodeq12, Nat.mod_eq_of_lt hr.1]
    have hr1_cop : Nat.Coprime r1 q1 := by
      have h1 : Nat.Coprime (r1 * q2) q1 := by
        have : (r1 * q2) % q1 = r % q1 := by
          rw [← Nat.add_mul_mod_self_right (r1 * q2) r2 q1]; exact hmod1
        rw [← nat_coprime_mod_left_iff, this, nat_coprime_mod_left_iff]
        exact c1
      exact (Nat.coprime_mul_iff_left.mp h1).1
    have hr2_cop : Nat.Coprime r2 q2 := by
      have h2 : Nat.Coprime (r2 * q1) q2 := by
        have : (r2 * q1) % q2 = r % q2 := by
          rw [← Nat.add_mul_mod_self_right (r2 * q1) r1 q2, add_comm]; exact hmod2
        rw [← nat_coprime_mod_left_iff, this, nat_coprime_mod_left_iff]
        exact hc1
      exact (Nat.coprime_mul_iff_left.mp h2).1
    exact ⟨(r1, r2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, hr1_cop⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2_lt, hr2_cop⟩⟩, hfeq⟩
  unfold ramaNeg
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => f p) hmaps hinj
    (fun r hr => let ⟨p, hp, hfp⟩ := hsurj r hr; ⟨p, hp, hfp⟩) (fun ⟨r1, r2⟩ _ => ?_)
  dsimp only
  have hq1C : (q1 : ℂ) ≠ 0 := by exact_mod_cast hq1.ne'
  have hq2C : (q2 : ℂ) ≠ 0 := by exact_mod_cast hq2.ne'
  let k : ℕ := (r1 * q2 + r2 * q1) / (q1 * q2)
  have hdiv : f (r1, r2) + (q1 * q2) * k = r1 * q2 + r2 * q1 := by
    unfold f k; exact Nat.mod_add_div _ _
  have hdivC : (f (r1, r2) : ℂ) = (r1 : ℂ) * (q2 : ℂ) + (r2 : ℂ) * (q1 : ℂ) -
      (q1 : ℂ) * (q2 : ℂ) * (k : ℂ) := by
    have : ((f (r1, r2) + (q1 * q2) * k : ℕ) : ℂ) = ((r1 * q2 + r2 * q1 : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    push_cast at this
    linear_combination this
  have hexp_diff :
      Complex.I * ((2 * Real.pi * (n : ℝ) * (-(f (r1, r2) : ℝ) / ((q1 * q2 : ℕ) : ℝ)) : ℝ) : ℂ) =
      (Complex.I * ((2 * Real.pi * (n : ℝ) * (-(r1 : ℝ) / (q1 : ℝ)) : ℝ) : ℂ) +
       Complex.I * ((2 * Real.pi * (n : ℝ) * (-(r2 : ℝ) / (q2 : ℝ)) : ℝ) : ℂ)) +
      (((n * k : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    rw [hdivC]
    field_simp [hq1C, hq2C]
    ring
  rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

lemma ramaNeg_squarefree {q : ℕ} (hsq : Squarefree q) (n : ℕ) :
    ramaNeg q n = ((∏ p ∈ q.primeFactors, (if p ∣ n then (p : ℝ) - 1 else -1) : ℝ) : ℂ) := by
  classical
  have hprod : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      ramaNeg (∏ p ∈ s, p) n = ((∏ p ∈ s, (if p ∣ n then (p : ℝ) - 1 else -1) : ℝ) : ℂ) by
    simpa [hprod] using this q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp [ramaNeg]
  | @insert a s ha ih =>
    have haP : Nat.Prime a := hs a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right (fun p hp => (Nat.coprime_primes haP (hsP p hp)).mpr (fun h => ha (h ▸ hp)))
    have hs_pos : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hsP p hp).pos)
    rw [Finset.prod_insert ha, ramaNeg_mul_coprime haP.pos hs_pos hcop n,
      ramaNeg_prime haP, ih hsP, Finset.prod_insert ha]
    push_cast
    rfl

lemma ramaNeg_norm_le {q : ℕ} (hsq : Squarefree q) {n : ℕ} (hn : 1 ≤ n) :
    ‖ramaNeg q n‖ ≤ (n : ℝ) := by
  rw [ramaNeg_squarefree hsq n, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  let S1 := q.primeFactors.filter (fun p => p ∣ n)
  let S2 := q.primeFactors.filter (fun p => ¬ p ∣ n)
  rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ∣ n)]
  have h2 : (∏ p ∈ S2, |if p ∣ n then (p : ℝ) - 1 else -1|) = 1 :=
    Finset.prod_eq_one (fun p hp => by
      have hnd : ¬ p ∣ n := (Finset.mem_filter.mp hp).2
      simp [hnd])
  rw [h2, mul_one]
  have h1 : (∏ p ∈ S1, |if p ∣ n then (p : ℝ) - 1 else -1|) ≤ ∏ p ∈ S1, (p : ℝ) := by
    refine real_prod_le_prod S1 _ _ (fun _ _ => abs_nonneg _) (fun p hp => ?_)
    have hd : p ∣ n := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    simp only [hd, ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hsub : S1 ⊆ n.primeFactors := by
    intro p hp
    simp only [S1, Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2, by omega⟩
  have hle : (∏ p ∈ S1, p) ≤ n := by
    have hdvd : (∏ p ∈ S1, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
    exact Nat.le_of_dvd (by omega) hdvd
  calc (∏ p ∈ S1, |if p ∣ n then (p : ℝ) - 1 else -1|)
      ≤ ∏ p ∈ S1, (p : ℝ) := h1
    _ = ((∏ p ∈ S1, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (n : ℝ) := by exact_mod_cast hle

private def singLocalG (n p : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -1 / ((p : ℝ) - 1) ^ 2

private def singTerm (n q : ℕ) : ℝ :=
  if 1 ≤ q ∧ Squarefree q then ∏ p ∈ q.primeFactors, singLocalG n p else 0

private lemma singTerm_eq_coeffA {n q : ℕ} (hq : 1 ≤ q) (hsq : Squarefree q) :
    ((1 / (Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ) * ramaNeg q n = (singTerm n q : ℂ) := by
  rw [ramaNeg_squarefree hsq n]
  simp only [singTerm, hq, hsq, and_self, ↓reduceIte]
  have htot : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have h1 := nat_div_totient_eq_prod (by omega : 0 < q)
    have hqeq : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hprod_ne : (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith)
    rw [hqeq, Finset.prod_div_distrib] at h1
    have hqne : (∏ p ∈ q.primeFactors, (p : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    rw [div_eq_div_iff htot_pos.ne' hprod_ne] at h1
    exact mul_left_cancel₀ hqne h1.symm
  have hreal : (1 / (Nat.totient q : ℝ) ^ 2) *
      (∏ p ∈ q.primeFactors, (if p ∣ n then (p : ℝ) - 1 else -1)) =
      ∏ p ∈ q.primeFactors, singLocalG n p := by
    rw [htot, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    unfold singLocalG
    split_ifs <;> field_simp
  exact_mod_cast hreal

private lemma singTerm_summable_abs {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun q : ℕ => |singTerm n q|) := by
  have ha_sum : Summable coeffA := (summable_coeffA_and_tail 1 le_rfl).1
  have h1_sum : Summable (fun k : ℕ => if k = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) (fun k hk => by
      simp only [Finset.mem_singleton] at hk; simp [hk])
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun q => ?_)
    ((ha_sum.mul_right (n : ℝ)).add h1_sum)
  by_cases hq1 : q = 1
  · subst hq1
    simp only [singTerm, le_rfl, squarefree_one, and_self, ↓reduceIte, Nat.primeFactors_one,
      Finset.prod_empty, abs_one]
    have : 0 ≤ coeffA 1 * (n : ℝ) := mul_nonneg (coeffA_nonneg 1) (by positivity)
    linarith
  · by_cases hq : 2 ≤ q ∧ Squarefree q
    · have h1 : 1 ≤ q := by omega
      have hce := singTerm_eq_coeffA (n := n) h1 hq.2
      have hnorm := congrArg (fun z : ℂ => ‖z‖) hce
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul] at hnorm
      have haq : coeffA q = 1 / (Nat.totient q : ℝ) ^ 2 := by simp [coeffA, hq]
      rw [← hnorm, abs_of_nonneg (by positivity), ← haq]
      simp only [hq1, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (ramaNeg_norm_le hq.2 hn) (coeffA_nonneg q)
    · have hzero : singTerm n q = 0 := by
        unfold singTerm
        split_ifs with h'
        · exfalso; exact hq ⟨by omega, h'.2⟩
        · rfl
      rw [hzero, abs_zero]
      have hnn1 : 0 ≤ coeffA q * (n : ℝ) := mul_nonneg (coeffA_nonneg q) (by positivity)
      simp only [hq1, ↓reduceIte, add_zero]
      exact hnn1

private def eulerPset (N : ℕ) : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime

private def eulerQset (N : ℕ) : Finset ℕ :=
  (eulerPset N).powerset.image (fun s => ∏ p ∈ s, p)

private lemma tsum_sub_finset_sum_abs_le {f : ℕ → ℝ} (hf : Summable (fun q => |f q|))
    (s : Finset ℕ) (M : ℕ) (hs : ∀ q : ℕ, q ≤ M → f q ≠ 0 → q ∈ s) :
    |(∑ q ∈ s, f q) - ∑' q : ℕ, f q| ≤
      (∑' q : ℕ, |f q|) - ∑ q ∈ Finset.range (M + 1), |f q| := by
  have ht1 : Filter.Tendsto (fun K : ℕ => |(∑ q ∈ s, f q) - ∑ q ∈ Finset.range K, f q|)
      Filter.atTop (nhds |(∑ q ∈ s, f q) - ∑' q : ℕ, f q|) :=
    (tendsto_const_nhds.sub hf.of_abs.hasSum.tendsto_sum_nat).abs
  have ht2 : Filter.Tendsto (fun K : ℕ => (∑ q ∈ Finset.range K, |f q|) -
        ∑ q ∈ Finset.range (M + 1), |f q|)
      Filter.atTop (nhds ((∑' q : ℕ, |f q|) - ∑ q ∈ Finset.range (M + 1), |f q|)) :=
    hf.hasSum.tendsto_sum_nat.sub tendsto_const_nhds
  refine le_of_tendsto_of_tendsto ht1 ht2 (Filter.eventually_atTop.mpr ⟨max (M + 1) (s.sup id + 1), fun K hK => ?_⟩)
  have hsub_s : s ⊆ Finset.range K := by
    intro q hq
    have h1 : q ≤ s.sup id := Finset.le_sup (f := id) hq
    have h2 : s.sup id + 1 ≤ K := le_trans (le_max_right _ _) hK
    exact Finset.mem_range.mpr (by omega)
  have hsub_M : Finset.range (M + 1) ⊆ Finset.range K :=
    Finset.range_mono (le_trans (le_max_left _ _) hK)
  have hdiff1 : (∑ q ∈ Finset.range K, f q) - (∑ q ∈ s, f q) = ∑ q ∈ Finset.range K \ s, f q := by
    have h := Finset.sum_sdiff hsub_s (f := f)
    linarith
  have hdiff2 : (∑ q ∈ Finset.range K, |f q|) - (∑ q ∈ Finset.range (M + 1), |f q|) =
      ∑ q ∈ Finset.range K \ Finset.range (M + 1), |f q| := by
    have h := Finset.sum_sdiff hsub_M (f := fun q => |f q|)
    linarith
  dsimp only
  rw [abs_sub_comm, hdiff1, hdiff2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let A := (Finset.range K \ s).filter (fun q => f q ≠ 0)
  have hA_eq : (∑ q ∈ Finset.range K \ s, |f q|) = ∑ q ∈ A, |f q| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun q _ hnot => ?_)
    have : f q = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
    simp [this]
  rw [hA_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun _ _ _ => abs_nonneg _)
  simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range] at hq ⊢
  refine ⟨hq.1.1, ?_⟩
  intro hlt
  exact hq.1.2 (hs q (by omega) hq.2)

private lemma singTerm_euler_tendsto_sum {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun N : ℕ => ∑ q ∈ eulerQset N, singTerm n q) Filter.atTop
      (nhds (∑' q : ℕ, singTerm n q)) := by
  have hterm_sum : Summable (fun q : ℕ => |singTerm n q|) := singTerm_summable_abs hn
  have hhas := hterm_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Filter.Tendsto (fun M : ℕ => (∑' q : ℕ, |singTerm n q|) -
      ∑ q ∈ Finset.range (M + 1), |singTerm n q|) Filter.atTop (nhds 0) := by
    have h1 := hhas.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun M : ℕ => (∑' q : ℕ, |singTerm n q|) -
        ∑ q ∈ Finset.range (M + 1), |singTerm n q|) Filter.atTop
        (nhds ((∑' q : ℕ, |singTerm n q|) - (∑' q : ℕ, |singTerm n q|))) :=
      tendsto_const_nhds.sub h1
    simpa [sub_self] using h2
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M, hM⟩ := hlim (ε / 2) (by linarith)
  refine ⟨M, fun N hN => ?_⟩
  have hQ_has : ∀ q : ℕ, q ≤ M → singTerm n q ≠ 0 → q ∈ eulerQset N := by
    intro q hqM hne
    have hq : 1 ≤ q ∧ Squarefree q := by
      by_contra hc; exact hne (by simp [singTerm, hc])
    refine Finset.mem_image.mpr ⟨q.primeFactors, Finset.mem_powerset.mpr (fun p hp => ?_),
      Nat.prod_primeFactors_of_squarefree hq.2⟩
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le,
      ((Nat.le_of_dvd (by omega) hpd).trans hqM).trans hN⟩, hpP⟩
  have hbd := tsum_sub_finset_sum_abs_le hterm_sum (eulerQset N) M hQ_has
  have hM' := hM M le_rfl
  rw [Real.dist_eq, sub_zero] at hM'
  have hM_lt := (le_abs_self _).trans_lt hM'
  rw [Real.dist_eq]
  linarith

private lemma singTerm_euler_tendsto_S {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun N : ℕ => ∏ p ∈ eulerPset N, (1 + singLocalG n p)) Filter.atTop
      (nhds (singS n)) := by
  have hmultB : Multipliable twinB := twinB_multipliable_and_pos.1
  have htendB : Filter.Tendsto (fun N : ℕ => ∏ p ∈ Finset.range (N + 1), twinB p) Filter.atTop
      (nhds (∏' p, twinB p)) := by
    have hcomp : Filter.Tendsto (fun N : ℕ => Finset.range (N + 1)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup id, fun N hN x hx => Finset.mem_range.mpr ?_⟩
      have : x ≤ s.sup id := Finset.le_sup (f := id) hx
      omega
    exact hmultB.hasProd.comp hcomp
  have hev : ∀ᶠ N in Filter.atTop,
      (∏ p ∈ eulerPset N, (1 + singLocalG n p)) =
        (if 2 ∣ n then 2 * (∏ p ∈ Finset.range (N + 1), twinB p) *
          (∏ p ∈ n.primeFactors, if 2 < p then 1 + 1 / ((p : ℝ) - 2) else 1) else 0) := by
    rw [Filter.eventually_atTop]
    refine ⟨max n 2, fun N hN => ?_⟩
    have h2mem : 2 ∈ eulerPset N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_trans (le_max_right _ _) hN⟩, Nat.prime_two⟩
    rw [← Finset.mul_prod_erase _ _ h2mem]
    by_cases h2n : 2 ∣ n
    · simp only [h2n, ↓reduceIte]
      have hg2 : 1 + singLocalG n 2 = 2 := by
        unfold singLocalG; simp only [h2n, ↓reduceIte]; norm_num
      rw [hg2]
      have hB_eq : (∏ p ∈ Finset.range (N + 1), twinB p) =
          ∏ p ∈ (eulerPset N).erase 2, twinB p := by
        symm
        refine Finset.prod_subset (fun p hp => ?_) (fun p hpr hpnot => ?_)
        · simp only [Finset.mem_erase, eulerPset, Finset.mem_filter, Finset.mem_Icc] at hp
          exact Finset.mem_range.mpr (by omega)
        · unfold twinB
          split_ifs with h
          · exfalso
            apply hpnot
            have hlt : p < N + 1 := Finset.mem_range.mp hpr
            exact Finset.mem_erase.mpr ⟨by omega,
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1.two_le, by omega⟩, h.1⟩⟩
          · rfl
      have hsub_pf : n.primeFactors.erase 2 ⊆ (eulerPset N).erase 2 := by
        intro p hp
        simp only [Finset.mem_erase, eulerPset, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        have hpP := Nat.prime_of_mem_primeFactors hp.2
        have hpd := Nat.dvd_of_mem_primeFactors hp.2
        exact ⟨hp.1, ⟨hpP.two_le, ((Nat.le_of_dvd (by omega) hpd).trans (le_max_left _ _)).trans hN⟩, hpP⟩
      have hpf_eq : (∏ p ∈ n.primeFactors, if 2 < p then 1 + 1 / ((p : ℝ) - 2) else 1) =
          ∏ p ∈ (eulerPset N).erase 2, if p ∣ n then 1 + 1 / ((p : ℝ) - 2) else 1 := by
        have h1 : (∏ p ∈ n.primeFactors, if 2 < p then 1 + 1 / ((p : ℝ) - 2) else 1) =
            ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p : ℝ) - 2)) := by
          rw [← Finset.prod_erase_mul _ _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, by omega⟩)]
          simp only [lt_self_iff_false, ↓reduceIte, mul_one]
          refine Finset.prod_congr rfl (fun p hp => ?_)
          have hp2 := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).two_le
          have hne := (Finset.mem_erase.mp hp).1
          have hlt2 : 2 < p := by omega
          simp only [hlt2, ↓reduceIte]
        rw [h1]
        symm
        rw [← Finset.prod_subset hsub_pf (fun p hp hpnot => by
          have hnd : ¬ p ∣ n := by
            intro hd
            apply hpnot
            simp only [Finset.mem_erase, eulerPset, Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, Nat.mem_primeFactors.mpr ⟨hp.2.2, hd, by omega⟩⟩
          simp [hnd])]
        refine Finset.prod_congr rfl (fun p hp => ?_)
        have hd := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2
        simp only [hd, ↓reduceIte]
      rw [hB_eq, hpf_eq, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl (fun p hp => ?_)
      simp only [Finset.mem_erase, eulerPset, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpP := hp.2.2
      have hp3 : 2 < p := by have := hpP.two_le; omega
      have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have h1ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2ne : (p : ℝ) - 2 ≠ 0 := by linarith
      unfold singLocalG twinB
      simp only [hpP, hp3, and_self, ↓reduceIte]
      split_ifs
      · field_simp; ring
      · ring
    · simp only [h2n, ↓reduceIte]
      have hg2 : 1 + singLocalG n 2 = 0 := by simp [singLocalG, h2n]; norm_num
      rw [hg2, zero_mul]
  refine Filter.Tendsto.congr' (hev.mono (fun _ h => h.symm)) ?_
  by_cases h2n : 2 ∣ n
  · simp only [h2n, ↓reduceIte, singS]
    exact (htendB.const_mul 2).mul_const _
  · simp only [h2n, ↓reduceIte, singS]
    exact tendsto_const_nhds

/-- Singular series expansion: `S(n) - 1 = ∑'_{q} a(q) * ramaNeg(q, n)` with absolute convergence. -/
lemma singular_series_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖(coeffA q : ℂ) * ramaNeg q n‖) ∧
    ((singS n - 1 : ℝ) : ℂ) = ∑' q : ℕ, (coeffA q : ℂ) * ramaNeg q n := by
  classical
  have ha_sum : Summable coeffA := (summable_coeffA_and_tail 1 le_rfl).1
  have hnorm_sum : Summable (fun q : ℕ => ‖(coeffA q : ℂ) * ramaNeg q n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) (ha_sum.mul_right (n : ℝ))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coeffA_nonneg q)]
    unfold coeffA
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (ramaNeg_norm_le h.2 hn) (by positivity)
    · simp
  refine ⟨hnorm_sum, ?_⟩
  have htsum_rel : ((∑' q : ℕ, singTerm n q : ℝ) : ℂ) =
      1 + ∑' q : ℕ, (coeffA q : ℂ) * ramaNeg q n := by
    have hsum_rhs : Summable (fun q : ℕ => (coeffA q : ℂ) * ramaNeg q n) := hnorm_sum.of_norm
    have hdiff : ∀ q : ℕ, (singTerm n q : ℂ) =
        (if q = 1 then (1 : ℂ) else 0) + (coeffA q : ℂ) * ramaNeg q n := by
      intro q
      by_cases hq1 : q = 1
      · subst hq1; simp [singTerm, coeffA]
      · simp only [hq1, ↓reduceIte, zero_add]
        by_cases hq : 2 ≤ q ∧ Squarefree q
        · have h1 : 1 ≤ q := by omega
          have := (singTerm_eq_coeffA (n := n) h1 hq.2).symm
          simpa [coeffA, hq] using this
        · have h1 : coeffA q = 0 := by simp [coeffA, hq]
          have h2 : singTerm n q = 0 := by
            unfold singTerm
            split_ifs with h'
            · exfalso; exact hq ⟨by omega, h'.2⟩
            · rfl
          simp [h1, h2]
    have h1_sum : HasSum (fun q : ℕ => if q = 1 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 1 (1 : ℂ)
    rw [Complex.ofReal_tsum]
    simp_rw [hdiff]
    rw [Summable.tsum_add h1_sum.summable hsum_rhs, h1_sum.tsum_eq]
  have htsum_eq_S : (∑' q : ℕ, singTerm n q) = singS n := by
    have hprod_eq_sum : ∀ N : ℕ, (∏ p ∈ eulerPset N, (1 + singLocalG n p)) =
        ∑ q ∈ eulerQset N, singTerm n q := by
      intro N
      rw [Finset.prod_one_add]
      have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ↑(eulerPset N).powerset := by
        intro s1 hs1 s2 hs2 heq
        dsimp only at heq
        have h1P : ∀ p ∈ s1, Nat.Prime p := fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hs1 hp)).2
        have h2P : ∀ p ∈ s2, Nat.Prime p := fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hs2 hp)).2
        rw [← (prod_primes_squarefree h1P).2, ← (prod_primes_squarefree h2P).2, heq]
      rw [eulerQset, Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2
      obtain ⟨hsq, hpf⟩ := prod_primes_squarefree hsP
      have hpos : 1 ≤ ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hsP p hp).pos)
      simp only [singTerm, hpos, hsq, and_self, ↓reduceIte, hpf]
    have ht1 := singTerm_euler_tendsto_sum hn
    have ht2 := singTerm_euler_tendsto_S hn
    have hfn : (fun N : ℕ => ∏ p ∈ eulerPset N, (1 + singLocalG n p)) =
        fun N : ℕ => ∑ q ∈ eulerQset N, singTerm n q := funext hprod_eq_sum
    rw [hfn] at ht2
    exact tendsto_nhds_unique ht1 ht2
  rw [htsum_eq_S] at htsum_rel
  push_cast at htsum_rel ⊢
  linear_combination htsum_rel

/-- Average 4th-power bound: `∑_{q=1}^X (q / φ(q))^4 ≤ exp(15) * X`. -/
lemma sum_pow4_ratio_le (X : ℕ) :
    (∑ q ∈ Finset.Icc 1 X, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4) ≤ Real.exp 15 * (X : ℝ) := by
  classical
  let u : ℕ → ℝ := fun p => ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 - 1
  let g : ℕ → ℝ := fun d => if Squarefree d then ∏ p ∈ d.primeFactors, u p else 0
  have hu_nonneg : ∀ p : ℕ, Nat.Prime p → 0 ≤ u p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hge1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have hsq : 1 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by nlinarith
    have h4 : 1 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 := by nlinarith [sq_nonneg (((p : ℝ) / ((p : ℝ) - 1)) ^ 2)]
    unfold u; linarith
  have hg_nonneg : ∀ d : ℕ, 0 ≤ g d := by
    intro d
    unfold g
    split_ifs
    · exact Finset.prod_nonneg (fun p hp => hu_nonneg p (Nat.prime_of_mem_primeFactors hp))
    · exact le_rfl
  have hq_le : ∀ q ∈ Finset.Icc 1 X,
      ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 ≤ ∑ d ∈ q.divisors, g d := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    rw [nat_div_totient_eq_prod hq0, ← Finset.prod_pow]
    have hrew : (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 4) =
        ∏ p ∈ q.primeFactors, (1 + u p) :=
      Finset.prod_congr rfl (fun p _ => by unfold u; ring)
    rw [hrew, Finset.prod_one_add]
    let img := q.primeFactors.powerset.image (fun s : Finset ℕ => ∏ p ∈ s, p)
    have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ↑q.primeFactors.powerset := by
      intro s1 hs1 s2 hs2 heq
      dsimp only at heq
      have h1P : ∀ p ∈ s1, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs1 hp)
      have h2P : ∀ p ∈ s2, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs2 hp)
      rw [← (prod_primes_squarefree h1P).2, ← (prod_primes_squarefree h2P).2, heq]
    have hsub : img ⊆ q.divisors := by
      intro d hd
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
      have hs_sub : s ⊆ q.primeFactors := Finset.mem_powerset.mp hs
      rw [Nat.mem_divisors]
      refine ⟨?_, hq0.ne'⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ id hs_sub).trans (Nat.prod_primeFactors_dvd q)
    have hsum_eq : (∑ s ∈ q.primeFactors.powerset, ∏ p ∈ s, u p) = ∑ d ∈ img, g d := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
      obtain ⟨hsq, hpf⟩ := prod_primes_squarefree hsP
      simp only [g, hsq, ↓reduceIte, hpf]
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hg_nonneg d)
  have hstep1 : (∑ q ∈ Finset.Icc 1 X, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4) ≤
      ∑ q ∈ Finset.Icc 1 X, ∑ d ∈ q.divisors, g d :=
    Finset.sum_le_sum hq_le
  have hstep2 : (∑ q ∈ Finset.Icc 1 X, ∑ d ∈ q.divisors, g d) =
      ∑ d ∈ Finset.Icc 1 X, g d * (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ) := by
    have h1 : ∀ q ∈ Finset.Icc 1 X,
        (∑ d ∈ q.divisors, g d) = ∑ d ∈ Finset.Icc 1 X, if d ∣ q then g d else 0 := by
      intro q hq
      have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
      have hqX : q ≤ X := (Finset.mem_Icc.mp hq).2
      have hset : q.divisors = (Finset.Icc 1 X).filter (fun d => d ∣ q) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdq, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hq0, (Nat.le_of_dvd hq0 hdq).trans hqX⟩, hdq⟩
        · rintro ⟨_, hdq⟩
          exact ⟨hdq, hq0.ne'⟩
      rw [hset, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : ∀ d ∈ Finset.Icc 1 X,
      (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    have hsub : (Finset.Icc 1 X).filter (fun q => d ∣ q) ⊆
        (Finset.Icc 1 (X / d)).image (fun k => d * k) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨k, rfl⟩ := hq.2
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact hq.1.2)
    have hle_nat : ((Finset.Icc 1 X).filter (fun q => d ∣ q)).card ≤ X / d := by
      calc ((Finset.Icc 1 X).filter (fun q => d ∣ q)).card
          ≤ ((Finset.Icc 1 (X / d)).image (fun k => d * k)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / d)).card := Finset.card_image_le
        _ = X / d := by simp
    calc (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ)
        ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast hle_nat
      _ ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hstep3 : (∑ d ∈ Finset.Icc 1 X, g d * (((Finset.Icc 1 X).filter (fun q => d ∣ q)).card : ℝ)) ≤
      (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, g d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have := mul_le_mul_of_nonneg_left (hcard d hd) (hg_nonneg d)
    linarith [show (X : ℝ) * (g d / (d : ℝ)) = g d * ((X : ℝ) / (d : ℝ)) by ring]
  let P := (Finset.Icc 2 X).filter Nat.Prime
  have hstep4 : (∑ d ∈ Finset.Icc 1 X, g d / (d : ℝ)) ≤ ∏ p ∈ P, (1 + u p / (p : ℝ)) := by
    rw [Finset.prod_one_add]
    let S := (Finset.Icc 1 X).filter Squarefree
    have hS : (∑ d ∈ Finset.Icc 1 X, g d / (d : ℝ)) = ∑ d ∈ S, g d / (d : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Squarefree]
      have hz : (∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ Squarefree d), g d / (d : ℝ)) = 0 := by
        refine Finset.sum_eq_zero (fun d hd => ?_)
        simp [g, (Finset.mem_filter.mp hd).2]
      rw [hz, add_zero]
    rw [hS]
    have hmap_mem : ∀ d ∈ S, d.primeFactors ∈ P.powerset := by
      intro d hd
      rw [Finset.mem_powerset]
      intro p hp
      have hdX : d ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd).trans hdX⟩, hpP⟩
    have hinj : Set.InjOn Nat.primeFactors ↑S := by
      intro d1 hd1 d2 hd2 heq
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd1).2,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd2).2, heq]
    have hval : ∀ d ∈ S, g d / (d : ℝ) = ∏ p ∈ d.primeFactors, (u p / (p : ℝ)) := by
      intro d hd
      have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
      have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      rw [Finset.prod_div_distrib, ← hd_eq]
      simp [g, hsq]
    rw [show (∑ d ∈ S, g d / (d : ℝ)) = ∑ s ∈ S.image Nat.primeFactors, ∏ p ∈ s, (u p / (p : ℝ)) by
      rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl hval]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap_mem) (fun s hs _ => ?_)
    refine Finset.prod_nonneg (fun p hp => ?_)
    exact div_nonneg (hu_nonneg p (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2) (by positivity)
  have hstep5 : (∏ p ∈ P, (1 + u p / (p : ℝ))) ≤ Real.exp 15 := by
    have h1 := real_prod_le_exp_sum P (fun p => u p / (p : ℝ)) (fun p hp =>
      div_nonneg (hu_nonneg p (Finset.mem_filter.mp hp).2) (by positivity))
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hle_sum : (∑ p ∈ P, u p / (p : ℝ)) ≤
        15 * ∑ k ∈ Finset.Icc 2 X, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun p hp => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k hk _ => by
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
          positivity))
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hp1 : 0 < (p : ℝ) - 1 := by linarith
      have hp0 : 0 < (p : ℝ) := by linarith
      have hu_le : u p ≤ 15 / ((p : ℝ) - 1) := by
        unfold u
        rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (pow_pos hp1 4)]
        have hpoly : 0 ≤ ((p : ℝ) - 2) * (11 * ((p : ℝ) - 2) ^ 2 + 27 * ((p : ℝ) - 2) + 17) := by
          have : 0 ≤ (p : ℝ) - 2 := by linarith
          positivity
        have hfact : (15 / ((p : ℝ) - 1) + 1) * ((p : ℝ) - 1) ^ 4 - (p : ℝ) ^ 4 =
            ((p : ℝ) - 2) * (11 * ((p : ℝ) - 2) ^ 2 + 27 * ((p : ℝ) - 2) + 17) := by
          field_simp [hp1.ne']; ring
        linarith
      calc u p / (p : ℝ)
          ≤ (15 / ((p : ℝ) - 1)) / (p : ℝ) := div_le_div_of_nonneg_right hu_le hp0.le
        _ = 15 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by field_simp [hp0.ne', hp1.ne']
    linarith [sum_inv_mul_sub_one_le_one X]
  calc (∑ q ∈ Finset.Icc 1 X, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4)
      ≤ (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, g d / (d : ℝ) := by linarith [hstep1, hstep2, hstep3]
    _ ≤ (X : ℝ) * Real.exp 15 := mul_le_mul_of_nonneg_left (hstep4.trans hstep5) (by positivity)
    _ = Real.exp 15 * (X : ℝ) := by ring

/-- Dyadic bound: `∑_{q ∈ (R, 2R]} q * coeffA(q)^2 ≤ 2 * exp(15) / R^2`. -/
lemma sum_q_coeffA_sq_dyadic {R : ℕ} (hR : 1 ≤ R) :
    (∑ q ∈ Finset.Icc (R + 1) (2 * R), (q : ℝ) * coeffA q ^ 2) ≤ 2 * Real.exp 15 / (R : ℝ) ^ 2 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hterm : ∀ q ∈ Finset.Icc (R + 1) (2 * R),
      (q : ℝ) * coeffA q ^ 2 ≤ ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 / (R : ℝ) ^ 3 := by
    intro q hq
    have hqR : (R : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show R ≤ q by have := (Finset.mem_Icc.mp hq).1; omega)
    have hq0 : (0 : ℝ) < q := by linarith
    unfold coeffA
    split_ifs with h
    · have hphi0 : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hq3 : (R : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ hR0.le hqR 3
      calc (q : ℝ) * (1 / (Nat.totient q : ℝ) ^ 2) ^ 2
          = ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 / (q : ℝ) ^ 3 := by
            field_simp [hq0.ne', hphi0.ne']
        _ ≤ ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 / (R : ℝ) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hq3
    · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero]; positivity
  have hsub : Finset.Icc (R + 1) (2 * R) ⊆ Finset.Icc 1 (2 * R) := by
    intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega
  calc (∑ q ∈ Finset.Icc (R + 1) (2 * R), (q : ℝ) * coeffA q ^ 2)
      ≤ ∑ q ∈ Finset.Icc (R + 1) (2 * R), ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 / (R : ℝ) ^ 3 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ q ∈ Finset.Icc 1 (2 * R), ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 / (R : ℝ) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ q ∈ Finset.Icc 1 (2 * R), ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4) / (R : ℝ) ^ 3 := by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    _ ≤ (Real.exp 15 * ((2 * R : ℕ) : ℝ)) / (R : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (sum_pow4_ratio_le (2 * R)) (by positivity)
    _ = 2 * Real.exp 15 / (R : ℝ) ^ 2 := by
        push_cast; field_simp [hR0.ne']

/-- Summability and tail bound for `∑_{q > Q} q * coeffA(q)^2 ≤ 4 * exp(15) / Q^2`. -/
lemma summable_q_coeffA_sq_and_tail (Q : ℕ) (hQ : 1 ≤ Q) :
    Summable (fun q : ℕ => (q : ℝ) * coeffA q ^ 2) ∧
    (∑' q : ℕ, if Q < q then (q : ℝ) * coeffA q ^ 2 else 0) ≤ 4 * Real.exp 15 / (Q : ℝ) ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have htail_partial : ∀ M : ℕ,
      (∑ q ∈ Finset.range M, if Q < q then (q : ℝ) * coeffA q ^ 2 else 0) ≤
        4 * Real.exp 15 / (Q : ℝ) ^ 2 := by
    intro M
    have hK : ∃ K : ℕ, M ≤ Q * 2 ^ K := ⟨M, by
      have h1 : M < 2 ^ M := Nat.lt_two_pow_self
      have h2 : 2 ^ M ≤ Q * 2 ^ M := Nat.le_mul_of_pos_left _ hQ
      omega⟩
    obtain ⟨K, hMK⟩ := hK
    have hcov : (Finset.range M).filter (fun q => Q < q) ⊆
        (Finset.range K).biUnion (fun j => Finset.Icc (Q * 2 ^ j + 1) (2 * (Q * 2 ^ j))) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq
      have hq_le : q ≤ Q * 2 ^ K := by omega
      have hex : ∀ K' : ℕ, q ≤ Q * 2 ^ K' → ∃ j < K', Q * 2 ^ j < q ∧ q ≤ 2 * (Q * 2 ^ j) := by
        intro K'
        induction K' with
        | zero => intro hle; simp at hle; omega
        | succ k ih =>
          intro hle'
          by_cases hle : q ≤ Q * 2 ^ k
          · obtain ⟨j, hj, h1, h2⟩ := ih hle
            exact ⟨j, by omega, h1, h2⟩
          · refine ⟨k, by omega, by omega, ?_⟩
            have : Q * 2 ^ (k + 1) = 2 * (Q * 2 ^ k) := by ring
            omega
      obtain ⟨j, hj, h1, h2⟩ := hex K hq_le
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩
    have hrew : (∑ q ∈ Finset.range M, if Q < q then (q : ℝ) * coeffA q ^ 2 else 0) =
        ∑ q ∈ (Finset.range M).filter (fun q => Q < q), (q : ℝ) * coeffA q ^ 2 := by
      rw [Finset.sum_filter]
    rw [hrew]
    calc (∑ q ∈ (Finset.range M).filter (fun q => Q < q), (q : ℝ) * coeffA q ^ 2)
        ≤ ∑ q ∈ (Finset.range K).biUnion (fun j => Finset.Icc (Q * 2 ^ j + 1) (2 * (Q * 2 ^ j))),
            (q : ℝ) * coeffA q ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ ∑ j ∈ Finset.range K, ∑ q ∈ Finset.Icc (Q * 2 ^ j + 1) (2 * (Q * 2 ^ j)),
            (q : ℝ) * coeffA q ^ 2 :=
          finset_sum_biUnion_le _ _ _ (fun _ => by positivity)
      _ ≤ ∑ j ∈ Finset.range K, 2 * Real.exp 15 / ((Q * 2 ^ j : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun j _ => sum_q_coeffA_sq_dyadic (Nat.mul_pos hQ (Nat.two_pow_pos j)))
      _ = (2 * Real.exp 15 / (Q : ℝ) ^ 2) * ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          push_cast
          rw [mul_pow, one_div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 j]
          field_simp [hQ0.ne']
      _ ≤ (2 * Real.exp 15 / (Q : ℝ) ^ 2) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
          linarith [show ((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1) = 4 / 3 - (4 / 3) * (1 / 4 : ℝ) ^ K by ring]
      _ = 4 * Real.exp 15 / (Q : ℝ) ^ 2 := by ring
  have hsum_tail : Summable (fun q : ℕ => if Q < q then (q : ℝ) * coeffA q ^ 2 else 0) :=
    summable_of_sum_range_le (fun _ => by split_ifs <;> positivity) htail_partial
  have hsum_all : Summable (fun q : ℕ => (q : ℝ) * coeffA q ^ 2) := by
    have hfin : Summable (fun q : ℕ => if q ≤ Q then (q : ℝ) * coeffA q ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (Q + 1)) (fun q hq => by
        simp only [Finset.mem_range] at hq; simp [show ¬ q ≤ Q by omega])
    refine (hfin.add hsum_tail).congr (fun q => ?_)
    by_cases h : q ≤ Q
    · simp [h, show ¬ Q < q by omega]
    · simp [h, show Q < q by omega]
  exact ⟨hsum_all, Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) htail_partial⟩

/-- Diagonal summand `d θ q` matching `F05cV2`. -/
def diagTerm (W : ℝ → ℝ) (θ : ℝ) (q : ℕ) : ℝ :=
  coeffA q ^ 2 *
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), W (((r : ℝ) / (q : ℝ)) / θ)

lemma diagTerm_nonneg {W : ℝ → ℝ} (hW0 : ∀ x : ℝ, 0 ≤ W x) (θ : ℝ) (q : ℕ) :
    0 ≤ diagTerm W θ q := by
  unfold diagTerm
  refine mul_nonneg (sq_nonneg _) ?_
  exact Finset.sum_nonneg (fun _ _ => hW0 _)

lemma diagTerm_le {W : ℝ → ℝ} (hW1 : ∀ x : ℝ, W x ≤ 1) (θ : ℝ) (q : ℕ) :
    diagTerm W θ q ≤ (q : ℝ) * coeffA q ^ 2 := by
  unfold diagTerm
  have hsum : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      W (((r : ℝ) / (q : ℝ)) / θ)) ≤ (q : ℝ) := by
    calc (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            W (((r : ℝ) / (q : ℝ)) / θ))
        ≤ ∑ _r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), (1 : ℝ) :=
          Finset.sum_le_sum (fun _ _ => hW1 _)
      _ = (((Finset.range q).filter (fun r => Nat.Coprime r q)).card : ℝ) := by simp
      _ ≤ ((Finset.range q).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (q : ℝ) := by simp
  calc coeffA q ^ 2 * ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          W (((r : ℝ) / (q : ℝ)) / θ)
      ≤ coeffA q ^ 2 * (q : ℝ) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (q : ℝ) * coeffA q ^ 2 := by ring

lemma diagTerm_summable {W : ℝ → ℝ} (hW0 : ∀ x : ℝ, 0 ≤ W x) (hW1 : ∀ x : ℝ, W x ≤ 1)
    (θ : ℝ) : Summable (diagTerm W θ) := by
  refine Summable.of_nonneg_of_le (diagTerm_nonneg hW0 θ) (diagTerm_le hW1 θ) ?_
  exact (summable_q_coeffA_sq_and_tail 1 le_rfl).1

lemma exists_pos_interval_of_continuous {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0) (hWpos : ∃ x, 0 < W x) :
    ∃ α β w₀ : ℝ, 1 < α ∧ α < β ∧ β < 2 ∧ 0 < w₀ ∧
      ∀ x ∈ Set.Icc α β, w₀ ≤ W x := by
  obtain ⟨x₀, hx₀⟩ := hWpos
  have hx₀mem : x₀ ∈ Set.Ioo (1 : ℝ) 2 := by
    by_contra hnot
    have h0 := hWsupp x₀ hnot
    linarith
  have hcont : ContinuousAt W x₀ := hWc.continuousAt
  have hball : ∀ᶠ x in nhds x₀, W x₀ / 2 < W x :=
    hcont.eventually (Ioi_mem_nhds (by linarith : W x₀ / 2 < W x₀))
  rw [Metric.eventually_nhds_iff] at hball
  obtain ⟨δ, hδpos, hδ⟩ := hball
  let η : ℝ := min (δ / 2) (min ((x₀ - 1) / 2) ((2 - x₀) / 2))
  have hηpos : 0 < η := by
    unfold η
    exact lt_min (by linarith) (lt_min (by linarith [hx₀mem.1]) (by linarith [hx₀mem.2]))
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ (x₀ - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ (2 - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x₀ - η, x₀ + η, W x₀ / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro x hx
  have hdist : dist x x₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  exact (hδ hdist).le

lemma diagTerm_tsum_pos {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hW1 : ∀ x : ℝ, W x ≤ 1)
    (hWpos : ∃ x, 0 < W x) {θ : ℝ} (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8) :
    0 < ∑' q : ℕ, diagTerm W θ q := by
  obtain ⟨α, β, w₀, hα1, hαβ, hβ2, hw₀, hWlb⟩ :=
    exists_pos_interval_of_continuous hWc hWsupp hWpos
  let N0 : ℕ := max 5 (⌈2 / ((β - α) * θ)⌉₊ + 1)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes N0
  have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hpge
  have hp2 : 2 ≤ p := by omega
  have hpR : (2 : ℝ) / ((β - α) * θ) < (p : ℝ) := by
    have h1 : ⌈2 / ((β - α) * θ)⌉₊ + 1 ≤ p := le_trans (le_max_right _ _) hpge
    have h2 : 2 / ((β - α) * θ) ≤ (⌈2 / ((β - α) * θ)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈2 / ((β - α) * θ)⌉₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
    linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hgap : (2 : ℝ) < (β - α) * θ * (p : ℝ) := by
    have hpos : 0 < (β - α) * θ := mul_pos (by linarith) hθ
    have hmul := (div_lt_iff₀ hpos).mp hpR
    linarith
  let r : ℕ := ⌈α * θ * (p : ℝ)⌉₊
  have hr_ge : α * θ * (p : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < α * θ * (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr_le : (r : ℝ) ≤ β * θ * (p : ℝ) := by linarith
  have hr_pos : 1 ≤ r := by
    have hpos : (0 : ℝ) < α * θ * (p : ℝ) := by positivity
    have hrc : 0 < r := Nat.ceil_pos.mpr hpos
    omega
  have hr_lt_p : r < p := by
    have hβθ : β * θ ≤ 1 / 4 := by nlinarith
    have hlt : (r : ℝ) < (p : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hcop : Nat.Coprime r p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hr_lt_p)
  have hmem : r ∈ (Finset.range p).filter (fun k => Nat.Coprime k p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt_p, hcop⟩
  have harg : ((r : ℝ) / (p : ℝ)) / θ ∈ Set.Icc α β := by
    constructor
    · rw [le_div_iff₀ hθ, le_div_iff₀ hp0]
      linarith
    · rw [div_le_iff₀ hθ, div_le_iff₀ hp0]
      linarith
  have hWval : w₀ ≤ W (((r : ℝ) / (p : ℝ)) / θ) := hWlb _ harg
  have hsum_ge : w₀ ≤ ∑ k ∈ (Finset.range p).filter (fun k => Nat.Coprime k p),
      W (((k : ℝ) / (p : ℝ)) / θ) := by
    calc w₀ ≤ W (((r : ℝ) / (p : ℝ)) / θ) := hWval
      _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ => W (((k : ℝ) / (p : ℝ)) / θ)) (fun _ _ => hW0 _) hmem
  have ha_pos : 0 < coeffA p := by
    unfold coeffA
    rw [ite_eq_left ⟨hp2, hp.squarefree⟩]
    have htot : 0 < (Nat.totient p : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    positivity
  have hdp : 0 < diagTerm W θ p := by
    unfold diagTerm
    exact mul_pos (pow_pos ha_pos 2) (lt_of_lt_of_le hw₀ hsum_ge)
  have hle : diagTerm W θ p ≤ ∑' q : ℕ, diagTerm W θ q :=
    (diagTerm_summable hW0 hW1 θ).le_tsum p (fun k _ => diagTerm_nonneg hW0 θ k)
  linarith

lemma card_multiples_Icc_le (A B m : ℕ) (hAB : A ≤ B) (hm : 1 ≤ m) :
    (((Finset.Icc A B).filter (fun q => m ∣ q)).card : ℝ) ≤
      ((B : ℝ) - (A : ℝ)) / (m : ℝ) + 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have himg : ((Finset.Icc A B).filter (fun q => m ∣ q)).card ≤
      (Finset.Icc (A / m) (B / m)).card := by
    refine Finset.card_le_card_of_injOn (fun q => q / m) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨Nat.div_le_div_right hq.1.1, Nat.div_le_div_right hq.1.2⟩
    · intro q1 hq1 q2 hq2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
      have h1 : q1 / m * m = q1 := Nat.div_mul_cancel hq1.2
      have h2 : q2 / m * m = q2 := Nat.div_mul_cancel hq2.2
      dsimp only at heq
      rw [← h1, ← h2, heq]
  have hcard : (Finset.Icc (A / m) (B / m)).card = B / m + 1 - A / m := Nat.card_Icc _ _
  have hdiv_le : A / m ≤ B / m := Nat.div_le_div_right hAB
  have hcardR : (((Finset.Icc (A / m) (B / m)).card : ℕ) : ℝ) =
      ((B / m : ℕ) : ℝ) - ((A / m : ℕ) : ℝ) + 1 := by
    rw [hcard]
    have : B / m + 1 - A / m + A / m = B / m + 1 := Nat.sub_add_cancel (by omega)
    have hR : ((B / m + 1 - A / m : ℕ) : ℝ) + ((A / m : ℕ) : ℝ) = ((B / m : ℕ) : ℝ) + 1 := by
      exact_mod_cast this
    linarith
  have hBdiv : ((B / m : ℕ) : ℝ) ≤ (B : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm0]
    exact_mod_cast Nat.div_mul_le_self B m
  have hAdiv : (A : ℝ) / (m : ℝ) - 1 ≤ ((A / m : ℕ) : ℝ) := by
    have hlt : A < (A / m + 1) * m := by
      have := Nat.lt_div_mul_add (a := A) (show 0 < m by omega)
      linarith
    have hltR : (A : ℝ) < ((A / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by
      have : (A : ℝ) < (((A / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this
      linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hm0]
    linarith
  have h1 : (((Finset.Icc A B).filter (fun q => m ∣ q)).card : ℝ) ≤
      (((Finset.Icc (A / m) (B / m)).card : ℕ) : ℝ) := by exact_mod_cast himg
  rw [hcardR] at h1
  have hsub : (B : ℝ) / (m : ℝ) - (A : ℝ) / (m : ℝ) = ((B : ℝ) - (A : ℝ)) / (m : ℝ) := by ring
  linarith

lemma sum_inv_prime_sq_le (M : ℕ) :
    (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 11 / 18 := by
  let P := (Finset.Icc 2 M).filter Nat.Prime
  have hsub : P ⊆ insert 2 (insert 3 (Finset.Icc 5 M)) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hp ⊢
    by_cases h2 : p = 2
    · exact Or.inl h2
    · by_cases h3 : p = 3
      · exact Or.inr (Or.inl h3)
      · have hne4 : p ≠ 4 := by
          intro h4; subst h4; exact absurd hp.2 (by decide)
        exact Or.inr (Or.inr ⟨by omega, hp.1.2⟩)
  have htail : (∑ k ∈ Finset.Icc 5 M, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 / 4 := by
    have hstep : ∀ k ∈ Finset.Icc 5 M,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      rw [div_sub_div _ _ (by linarith) (by linarith)]
      rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]
      nlinarith
    have htele : ∀ n : ℕ,
        (∑ k ∈ Finset.Icc 5 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) ≤ 1 / 4 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        by_cases hm : m < 4
        · have hempty : Finset.Icc 5 (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          norm_num
        · have hge : 5 ≤ m + 1 := by omega
          rw [Finset.sum_Icc_succ_top hge]
          by_cases hm4 : m = 4
          · subst hm4
            have hempty : Finset.Icc 5 4 = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hempty, Finset.sum_empty, zero_add]
            norm_num
          · have h5m : 5 ≤ m := by omega
            have hraw : ∀ t : ℕ, 5 ≤ t →
                (∑ k ∈ Finset.Icc 5 t, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) = 1 / 4 - 1 / (t : ℝ) := by
              intro t ht
              induction t with
              | zero => omega
              | succ r ihr =>
                rw [Finset.sum_Icc_succ_top ht]
                by_cases hr : r = 4
                · subst hr
                  have he : Finset.Icc 5 4 = ∅ := Finset.Icc_eq_empty (by omega)
                  rw [he, Finset.sum_empty, zero_add]
                  norm_num
                · rw [ihr (by omega)]
                  push_cast
                  ring
            rw [hraw m h5m]
            have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            push_cast
            have hsub : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
            rw [hsub]
            have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≥ 0 := by positivity
            linarith
    exact (Finset.sum_le_sum hstep).trans (htele M)
  calc (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2)
      ≤ ∑ k ∈ insert 2 (insert 3 (Finset.Icc 5 M)), (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (1 : ℝ) / (2 : ℝ) ^ 2 + ((1 : ℝ) / (3 : ℝ) ^ 2 + ∑ k ∈ Finset.Icc 5 M, (1 : ℝ) / (k : ℝ) ^ 2) := by
        have h1 := finset_sum_insert_le 2 (insert 3 (Finset.Icc 5 M)) (fun k => (1 : ℝ) / (k : ℝ) ^ 2)
          (by positivity)
        have h2 := finset_sum_insert_le 3 (Finset.Icc 5 M) (fun k => (1 : ℝ) / (k : ℝ) ^ 2)
          (by positivity)
        push_cast at h1 h2
        linarith
    _ ≤ (1 : ℝ) / 4 + (1 / 9 + 1 / 4) := by linarith
    _ = 11 / 18 := by norm_num

lemma card_squarefree_Icc_lower (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    (7 / 18 : ℝ) * ((B : ℝ) - (A : ℝ)) - 2 * Real.sqrt (B : ℝ) ≤
      (((Finset.Icc A B).filter Squarefree).card : ℝ) := by
  classical
  let S := Finset.Icc A B
  let P := (Finset.Icc 2 (Nat.sqrt B)).filter Nat.Prime
  have hcov : S.filter (fun q => ¬ Squarefree q) ⊆
      P.biUnion (fun p => S.filter (fun q => p ^ 2 ∣ q)) := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hq
    have hqne : q ≠ 0 := by omega
    have hnot : ∃ d : ℕ, d * d ∣ q ∧ ¬ IsUnit d := by
      by_contra hall
      push Not at hall
      exact hq.2 (fun d hd => hall d hd)
    obtain ⟨d, hdvd, hnu⟩ := hnot
    have hdne0 : d ≠ 0 := by
      intro h0; subst h0; simp at hdvd; exact hqne hdvd
    have hdne1 : d ≠ 1 := fun h1 => hnu (by rw [h1]; exact isUnit_one)
    let p := d.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hdne1
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hp2dvd : p ^ 2 ∣ q := by
      rw [sq]
      exact (mul_dvd_mul hpd hpd).trans hdvd
    have hp2le : p * p ≤ B := by
      have : p ^ 2 ≤ q := Nat.le_of_dvd (by omega) hp2dvd
      rw [sq] at this
      omega
    have hpsqrt : p ≤ Nat.sqrt B := Nat.le_sqrt.mpr hp2le
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpsqrt⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hq.1, hp2dvd⟩⟩
  have hbad : ((S.filter (fun q => ¬ Squarefree q)).card : ℝ) ≤
      (11 / 18 : ℝ) * ((B : ℝ) - (A : ℝ)) + 2 * Real.sqrt (B : ℝ) := by
    have hcard_le : ((S.filter (fun q => ¬ Squarefree q)).card : ℝ) ≤
        ∑ p ∈ P, ((S.filter (fun q => p ^ 2 ∣ q)).card : ℝ) := by
      have h1 : (S.filter (fun q => ¬ Squarefree q)).card ≤
          (P.biUnion (fun p => S.filter (fun q => p ^ 2 ∣ q))).card := Finset.card_le_card hcov
      have h2 := Finset.card_biUnion_le (s := P) (t := fun p => S.filter (fun q => p ^ 2 ∣ q))
      exact_mod_cast h1.trans h2
    have hsum_le : (∑ p ∈ P, ((S.filter (fun q => p ^ 2 ∣ q)).card : ℝ)) ≤
        ∑ p ∈ P, (((B : ℝ) - (A : ℝ)) / (p : ℝ) ^ 2 + 2) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have h1 := card_multiples_Icc_le A B (p ^ 2) hAB (by nlinarith)
      push_cast at h1
      exact h1
    have hPcard : (P.card : ℝ) ≤ Real.sqrt (B : ℝ) := by
      have h1 : P.card ≤ (Finset.Icc 2 (Nat.sqrt B)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.Icc 2 (Nat.sqrt B)).card ≤ Nat.sqrt B := by
        rw [Nat.card_Icc]; omega
      have h3 : (P.card : ℝ) ≤ (Nat.sqrt B : ℝ) := by exact_mod_cast h1.trans h2
      have h4 : (Nat.sqrt B : ℝ) ≤ Real.sqrt (B : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le B
      exact h3.trans h4
    have hBA : 0 ≤ (B : ℝ) - (A : ℝ) := by
      have : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
      linarith
    calc ((S.filter (fun q => ¬ Squarefree q)).card : ℝ)
        ≤ ∑ p ∈ P, (((B : ℝ) - (A : ℝ)) / (p : ℝ) ^ 2 + 2) := hcard_le.trans hsum_le
      _ = ((B : ℝ) - (A : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) + 2 * (P.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          simp [div_eq_mul_inv, mul_comm]
      _ ≤ ((B : ℝ) - (A : ℝ)) * (11 / 18 : ℝ) + 2 * Real.sqrt (B : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left (sum_inv_prime_sq_le (Nat.sqrt B)) hBA
          linarith
      _ = (11 / 18 : ℝ) * ((B : ℝ) - (A : ℝ)) + 2 * Real.sqrt (B : ℝ) := by ring
  have hsplit : (S.filter Squarefree).card + (S.filter (fun q => ¬ Squarefree q)).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hScard : (S.card : ℝ) = (B : ℝ) - (A : ℝ) + 1 := by
    have h1 : S.card = B + 1 - A := Nat.card_Icc A B
    have h2 : B + 1 - A + A = B + 1 := Nat.sub_add_cancel (by omega)
    have h3 : ((B + 1 - A : ℕ) : ℝ) + (A : ℝ) = (B : ℝ) + 1 := by exact_mod_cast h2
    rw [h1]; linarith
  have hsplitR : ((S.filter Squarefree).card : ℝ) +
      ((S.filter (fun q => ¬ Squarefree q)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

lemma diagTerm_tsum_lower_bound {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hW1 : ∀ x : ℝ, W x ≤ 1)
    (hWpos : ∃ x, 0 < W x) :
    ∃ cD θ₀ : ℝ, 0 < cD ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → cD * θ ^ 3 ≤ ∑' q : ℕ, diagTerm W θ q := by
  obtain ⟨α, β, w₀, hα1, hαβ, hβ2, hw₀, hWlb⟩ :=
    exists_pos_interval_of_continuous hWc hWsupp hWpos
  let δ : ℝ := 1 / α - 1 / β
  have hδpos : 0 < δ := by
    unfold δ
    rw [sub_pos, one_div_lt_one_div (by linarith) (by linarith)]
    exact hαβ
  let θ₀ : ℝ := min (1 / 8) (min (δ / 20) (δ ^ 2 / 4000))
  have hθ₀pos : 0 < θ₀ := by
    unfold θ₀
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨(δ / 10) * w₀ * α ^ 4, θ₀, by positivity, hθ₀pos, ?_⟩
  intro θ hθ hθle
  have hθ_1 : θ ≤ 1 / 8 := hθle.trans (min_le_left _ _)
  have hθ_2 : θ ≤ δ / 20 := hθle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_3 : θ ≤ δ ^ 2 / 4000 := hθle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  let A : ℕ := ⌈1 / (β * θ)⌉₊
  let B : ℕ := ⌊1 / (α * θ)⌋₊
  have hA_ge : 1 / (β * θ) ≤ (A : ℝ) := Nat.le_ceil _
  have hA_lt : (A : ℝ) < 1 / (β * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB_le : (B : ℝ) ≤ 1 / (α * θ) := Nat.floor_le (by positivity)
  have hB_gt : 1 / (α * θ) - 1 < (B : ℝ) := by
    have := Nat.lt_floor_add_one (1 / (α * θ))
    linarith
  have hBA_diff : δ / θ - 2 ≤ (B : ℝ) - (A : ℝ) := by
    have heq : 1 / (α * θ) - 1 / (β * θ) = δ / θ := by
      unfold δ; field_simp [hθ.ne', (show α ≠ 0 by linarith), (show β ≠ 0 by linarith)]
    linarith
  have h20 : (20 : ℝ) ≤ δ / θ := by rw [le_div_iff₀ hθ]; linarith
  have hAB : A ≤ B := by
    have : (A : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  have hA2 : 2 ≤ A := by
    have h1 : (2 : ℝ) ≤ 1 / (β * θ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : (2 : ℝ) ≤ (A : ℝ) := h1.trans hA_ge
    exact_mod_cast h2
  have hsqrtB : Real.sqrt (B : ℝ) ≤ δ / (20 * θ) := by
    have hB1 : (B : ℝ) ≤ 1 / θ := by
      refine hB_le.trans ?_
      rw [div_le_div_iff₀ (by positivity) hθ]
      nlinarith
    have hsq : 1 / θ ≤ (δ / (20 * θ)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hθ (by positivity)]
      have : 400 * θ ^ 2 ≤ δ ^ 2 * θ := by nlinarith
      nlinarith
    exact (Real.sqrt_le_sqrt (hB1.trans hsq)).trans (by rw [Real.sqrt_sq (by positivity)])
  have hsqf := card_squarefree_Icc_lower A B (by omega) hAB
  have hcard_ge : δ / (10 * θ) ≤ (((Finset.Icc A B).filter Squarefree).card : ℝ) := by
    have h1 : (7 / 18 : ℝ) * (δ / θ - 2) - 2 * (δ / (20 * θ)) ≥ δ / (10 * θ) := by
      have hdiv : δ / (20 * θ) = (1 / 20) * (δ / θ) := by ring
      have hdiv2 : δ / (10 * θ) = (1 / 10) * (δ / θ) := by ring
      rw [hdiv, hdiv2]
      linarith
    linarith
  let Qset := (Finset.Icc A B).filter Squarefree
  have hterm : ∀ q ∈ Qset, w₀ * (α * θ) ^ 4 ≤ diagTerm W θ q := by
    intro q hq
    have hqIcc := (Finset.mem_filter.mp hq).1
    have hqsqf := (Finset.mem_filter.mp hq).2
    have hqA : A ≤ q := (Finset.mem_Icc.mp hqIcc).1
    have hqB : q ≤ B := (Finset.mem_Icc.mp hqIcc).2
    have hq2 : 2 ≤ q := le_trans hA2 hqA
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hqAR : (A : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqA
    have hqBR : (q : ℝ) ≤ (B : ℝ) := by exact_mod_cast hqB
    have harg : ((1 : ℝ) / (q : ℝ)) / θ ∈ Set.Icc α β := by
      constructor
      · rw [le_div_iff₀ hθ, le_div_iff₀ hq0]
        have : (q : ℝ) * (α * θ) ≤ 1 := by
          have := (le_div_iff₀ (show 0 < α * θ by positivity)).mp (hqBR.trans hB_le)
          linarith
        linarith
      · rw [div_le_iff₀ hθ, div_le_iff₀ hq0]
        have : 1 ≤ (q : ℝ) * (β * θ) := by
          have := (div_le_iff₀ (show 0 < β * θ by positivity)).mp (hA_ge.trans hqAR)
          linarith
        linarith
    have hmem1 : 1 ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left q⟩
    have hW1ge : w₀ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        W (((r : ℝ) / (q : ℝ)) / θ) := by
      calc w₀ ≤ W (((1 : ℝ) / (q : ℝ)) / θ) := hWlb _ harg
        _ = W ((((1 : ℕ) : ℝ) / (q : ℝ)) / θ) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun r : ℕ => W (((r : ℝ) / (q : ℝ)) / θ)) (fun _ _ => hW0 _) hmem1
    have htot_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hqle : (q : ℝ) ≤ 1 / (α * θ) := hqBR.trans hB_le
    have ha_ge : (α * θ) ^ 2 ≤ coeffA q := by
      unfold coeffA
      rw [ite_eq_left ⟨hq2, hqsqf⟩]
      have h1 : α * θ ≤ 1 / (Nat.totient q : ℝ) := by
        rw [le_div_iff₀ htot_pos]
        have h2 : (q : ℝ) * (α * θ) ≤ 1 := by
          have := (le_div_iff₀ (show 0 < α * θ by positivity)).mp hqle
          linarith
        nlinarith
      calc (α * θ) ^ 2 ≤ (1 / (Nat.totient q : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = 1 / (Nat.totient q : ℝ) ^ 2 := by rw [one_div_pow]
    have ha2_ge : (α * θ) ^ 4 ≤ coeffA q ^ 2 := by
      calc (α * θ) ^ 4 = ((α * θ) ^ 2) ^ 2 := by ring
        _ ≤ coeffA q ^ 2 := pow_le_pow_left₀ (by positivity) ha_ge 2
    unfold diagTerm
    calc w₀ * (α * θ) ^ 4 = (α * θ) ^ 4 * w₀ := by ring
      _ ≤ coeffA q ^ 2 * ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            W (((r : ℝ) / (q : ℝ)) / θ) :=
        mul_le_mul ha2_ge hW1ge hw₀.le (sq_nonneg _)
  have hsum_le_tsum : ∑ q ∈ Qset, diagTerm W θ q ≤ ∑' q : ℕ, diagTerm W θ q :=
    (diagTerm_summable hW0 hW1 θ).sum_le_tsum Qset (fun k _ => diagTerm_nonneg hW0 θ k)
  calc (δ / 10) * w₀ * α ^ 4 * θ ^ 3
      = (δ / (10 * θ)) * (w₀ * (α * θ) ^ 4) := by field_simp [hθ.ne']
    _ ≤ (Qset.card : ℝ) * (w₀ * (α * θ) ^ 4) :=
        mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    _ = ∑ _q ∈ Qset, (w₀ * (α * θ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Qset, diagTerm W θ q := Finset.sum_le_sum hterm
    _ ≤ ∑' q : ℕ, diagTerm W θ q := hsum_le_tsum

end
end Conjectures.TriangleLogSaving.F05cV2
