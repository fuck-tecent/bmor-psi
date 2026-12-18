import Mathlib

namespace TriangleF061

open ArithmeticFunction Finset
noncomputable section

def twist (A : ℕ → ℝ) (n : ℕ) : ℝ := (liouville n : ℝ) * A n

theorem twist_norm (A : ℕ → ℝ) {n : ℕ} (hn : 0 < n) : |twist A n| = |A n| := by
  simp [twist,liouville_apply hn.ne',abs_mul,abs_pow]

theorem squarefree_inversion (M : ℕ) (A B : ℕ → ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ M →
      (∑ d ∈ n.divisors, (if Squarefree (n/d) then (1:ℝ) else 0) * A d) = B n) :
    ∀ n : ℕ, 1 ≤ n → n ≤ M → (∑ i ∈ n.divisors, twist B i) = twist A n := by
  let s := Set.Icc 1 M
  have hs : ∀ d n : ℕ, d ∣ n → n ∈ s → d ∈ s := by
    intro d n hd hn
    exact ⟨Nat.pos_of_dvd_of_pos hd hn.1, (Nat.le_of_dvd hn.1 hd).trans hn.2⟩
  have hu : ∀ n : ℕ, 0 < n → n ∈ s →
      (∑ i ∈ n.divisors, twist B i) = twist A n := by
    apply (sum_eq_iff_sum_mul_moebius_eq_on s hs).mpr
    intro n hn hnm
    unfold twist
    rw [← h n hn hnm.2, Finset.mul_sum, ← Nat.map_swap_divisorsAntidiagonal]
    rw [Finset.sum_map]
    change (∑ x ∈ n.divisorsAntidiagonal, (moebius x.2:ℝ) * ((liouville x.1:ℝ) * A x.1)) = _
    rw [Nat.sum_divisorsAntidiagonal (fun d k => (moebius k:ℝ) * ((liouville d:ℝ) * A d))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hn' : (liouville n:ℝ) = (liouville (n/d):ℝ) * (liouville d:ℝ) := by
      rw [← Int.cast_mul, ← liouville_apply_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
    by_cases he : Squarefree (n/d)
    · have he' : moebius (n/d) = liouville (n/d) := by
        rw [moebius_apply_of_squarefree he, liouville_apply he.ne_zero]
      rw [he',hn',ite_eq_left he,one_mul,mul_assoc]
    · simp [moebius_eq_zero_of_not_squarefree he,he]
  intro n hn hn'
  exact hu n hn ⟨hn,hn'⟩

end
end TriangleF061

namespace TriangleF061

open ArithmeticFunction Finset
noncomputable section

def g (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => if Squarefree q ∧ Nat.Coprime q a then
    ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0, by simp⟩

def h (a : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.liouville : ArithmeticFunction ℝ).pmul (g a) * (zeta : ArithmeticFunction ℝ)

def w (a : ℕ) (σ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |h a n| * (n : ℝ)^(-σ), by simp⟩

theorem h_apply (a n : ℕ) : h a n =
    ∑ i ∈ n.divisors, twist (g a) i := by
  rw [h, coe_mul_zeta_apply]
  simp only [pmul_apply, intCoe_apply, twist]

theorem w_nn (a : ℕ) (σ : ℝ) (n : ℕ) : 0 ≤ w a σ n := by
  change 0 ≤ |h a n| * (n : ℝ)^(-σ)
  positivity

theorem g_mul (a : ℕ) : (g a).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [g], ?_⟩
  intro m n hm hn hmn
  simp only [g, ArithmeticFunction.coe_mk,
    Nat.squarefree_mul hmn, Nat.coprime_mul_iff_left, Nat.totient_mul hmn, Nat.cast_mul,
    mul_div_mul_comm, mul_pow]
  split_ifs <;> first | ring1 | grind

theorem h_mul (a : ℕ) : (h a).IsMultiplicative :=
  (isMultiplicative_liouville.intCast.pmul (g_mul a)).mul isMultiplicative_zeta.natCast

theorem w_mul (a : ℕ) (σ : ℝ) : (w a σ).IsMultiplicative := by
  constructor
  · change |h a 1| * ((1:ℕ):ℝ)^(-σ) = 1
    simp [(h_mul a).map_one]
  intro m n hmn
  change |h a (m*n)| * ((m*n:ℕ):ℝ)^(-σ) =
    (|h a m| * (m : ℝ)^(-σ)) * (|h a n| * (n : ℝ)^(-σ))
  rw [(h_mul a).map_mul_of_coprime hmn, abs_mul, Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity), mul_mul_mul_comm]

theorem h_pow (a : ℕ) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    h a (p^(k+1)) = 1 - g a p := by
  induction k with
  | zero =>
    rw [h_apply,Nat.sum_divisors_prime_pow hp,sum_range_succ,sum_range_one,
      pow_zero,pow_one,twist,twist,liouville_apply_one,liouville_apply hp.ne_zero,
      cardFactors_apply_prime hp,(g_mul a).map_one]
    push_cast
    ring
  | succ k ih =>
    have hs : ¬ Squarefree (p^(k+2)) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      omega
    have he : twist (g a) (p^(k+2)) = 0 := by simp [twist,g,hs]
    rw [h_apply,Nat.sum_divisors_prime_pow hp] at ih ⊢
    rw [sum_range_succ,ih,he,add_zero]

theorem p_weight {p : ℕ} (hp : Nat.Prime p) (a : ℕ) (σ : ℝ) (j : ℕ) :
    w a σ (p^(j+1)) = |1-g a p| * (p:ℝ)^(-σ) * ((p:ℝ)^(-σ))^j := by
  change |h a (p^(j+1))| * ((p^(j+1):ℕ):ℝ)^(-σ) = _
  rw [h_pow a hp, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm ((↑(j+1):ℝ)),
    Real.rpow_mul_natCast (by positivity), pow_succ']
  ring

theorem g_bound {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    |1 - g a p| ≤ if p ∣ a then 1 else 6/(p:ℝ) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hg : g a p = (if p ∣ a then 0 else ((p:ℝ) / (p-1))^2) := by
    simp only [g,ArithmeticFunction.coe_mk,hp.squarefree,
      Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,
      hp.coprime_iff_not_dvd,true_and,ite_not]
  rw [hg]
  split
  · norm_num
  have pp : 0 < (p:ℝ) := by linarith
  have pp' : 0 < (p:ℝ)-1 := by linarith
  have h1 := (one_le_div pp').mpr (by linarith : (p:ℝ)-1 ≤ p)
  rw [abs_of_nonpos (sub_nonpos.mpr (one_le_pow₀ h1)),le_div_iff₀ pp]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith) (show 0 ≤ 4*(p:ℝ)-3 by linarith)]

end
end TriangleF061

namespace TriangleF061
open ArithmeticFunction Finset Filter

theorem local_sum (a : ℕ) (σ : ℝ) (hs : 0 < σ) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    (∑ j ∈ range (k+1), w a σ (p^j)) ≤
       |1-g a p| * (p:ℝ)^(-σ) * (1-(2:ℝ)^(-σ))⁻¹ + 1 := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hr : (2:ℝ)^(-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have hr' : 0 ≤ (2:ℝ)^(-σ) := by positivity
  have hle : (p:ℝ)^(-σ) ≤ (2:ℝ)^(-σ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
  rw [sum_range_succ',pow_zero,(w_mul a σ).map_one]
  simp_rw [p_weight hp a σ, ← Finset.mul_sum]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j ∈ range k, ((2:ℝ)^(-σ)) ^ j :=
      sum_le_sum (fun _ _ => pow_le_pow_left₀ (by positivity) hle _)
    _ ≤ ∑' j : ℕ, ((2:ℝ)^(-σ)) ^ j :=
      (summable_geometric_of_lt_one hr' hr).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := tsum_geometric_of_lt_one hr' hr

theorem bad_product {a : ℕ} (ha : 0 < a) {ξ : ℝ} (hx : 0 < ξ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, if p ∣ a then (p:ℝ)^ξ else 1) ≤ (a:ℝ)^ξ := by
  have hu : s.filter (fun p => p ∣ a) ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨hps,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hs p hps,hd,ha.ne'⟩
  have hd := dvd_trans (prod_dvd_prod_of_subset _ _ (fun i => i) hu) (Nat.prod_primeFactors_dvd a)
  rw [← prod_filter (fun p => p ∣ a) (fun p => (p:ℝ)^ξ),
    Real.finsetProd_rpow _ (fun p : ℕ => (p:ℝ)) (fun _ _ => by positivity), ← Nat.cast_prod]
  exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd ha hd)) hx.le

theorem prime_uniform {σ ξ : ℝ} (hs : 0 < σ) (hx : 0 < ξ) :
    ∃ f : ℕ → ℝ, Summable f ∧ (∀ p, 0 ≤ f p) ∧
      ∀ (a p k : ℕ), Nat.Prime p →
        (∑ j ∈ range (k+1), w a σ (p^j)) ≤
          Real.exp (f p) * (if p ∣ a then (p:ℝ)^ξ else 1) := by
  let D := (1-(2:ℝ)^(-σ))⁻¹
  have hr : (2:ℝ)^(-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have hd : 0 < D := inv_pos.mpr (sub_pos.mpr hr)
  obtain ⟨B,hB⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (D+1)))
  let b := fun p : ℕ => if p < B then D else 0
  let f := fun p : ℕ => 6*D / (p:ℝ)^(1+σ) + b p
  have hb : Summable b := summable_of_ne_finset_zero (s := range B) (by
    intro p hp
    exact ite_eq_right (fun h => hp (mem_range.mpr h)))
  have hbp (p : ℕ) : 0 ≤ b p := by dsimp only [b]; split <;> positivity
  have hf (p : ℕ) : 0 ≤ f p := add_nonneg (by positivity) (hbp p)
  refine ⟨f,?_,hf,?_⟩
  · have hv := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1+σ)
    simpa only [f,div_eq_mul_inv] using (hv.mul_left (6*D)).add hb
  intro a p k hp
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have pp : 0 < (p:ℝ) := by linarith
  have h1 : 1 ≤ (p:ℝ)^ξ := Real.one_le_rpow (by linarith) hx.le
  have hle := g_bound hp a
  refine (local_sum a σ hs hp k).trans ?_
  change |1-g a p| * (p:ℝ)^(-σ) * D + 1 ≤ _
  split
  · rename_i ha
    rw [ite_eq_left ha] at hle
    have hw : (p:ℝ)^(-σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hl : |1-g a p| * (p:ℝ)^(-σ) ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hle hw (by positivity) zero_le_one
    have hm : |1-g a p| * (p:ℝ)^(-σ) * D + 1 ≤ D+1 := by nlinarith
    apply hm.trans
    by_cases h : p < B
    · have hD : D ≤ f p := by
        dsimp only [f,b]
        rw [ite_eq_left h]
        exact le_add_of_nonneg_left (by positivity)
      exact ((add_le_add_left hD _).trans (Real.add_one_le_exp _)).trans
        (le_mul_of_one_le_right (Real.exp_pos _).le h1)
    · exact (show D+1 ≤ (p:ℝ)^ξ from hB p (le_of_not_gt h)).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (hf _)))
  · rename_i ha
    rw [ite_eq_right ha] at hle
    rw [mul_one]
    refine le_trans ?_ (Real.add_one_le_exp _)
    apply add_le_add_left
    calc
      _ ≤ 6/(p:ℝ) * (p:ℝ)^(-σ) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hd.le
      _ = 6*D / (p:ℝ)^(1+σ) := by
        rw [Real.rpow_add pp, Real.rpow_one, Real.rpow_neg pp.le]
        ring
      _ ≤ f p := le_add_of_nonneg_right (hbp p)

end TriangleF061

namespace TriangleF061
open ArithmeticFunction Finset

theorem factor (m a : ℕ) (σ : ℝ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, w a σ d) =
      ∏ p ∈ m.primeFactors, ∑ j ∈ range (m.factorization p + 1), w a σ (p^j) := by
  have hmul := (w_mul a σ).mul isMultiplicative_zeta.natCast
  rw [← coe_mul_zeta_apply, hmul.multiplicative_factorization _ hm,
    Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

end TriangleF061

open TriangleF061 Finset in
theorem Conjectures.TriangleLogSaving.F061 : (∀ (σ ξ : ℝ), 0 < σ → 0 < ξ →
  ∃ C : ℝ, 0 < C ∧
    ∀ (a M : ℕ) (ca : ℕ → ℝ),
      1 ≤ a → 1 ≤ M →
      (∀ q : ℕ, 1 ≤ q → q ≤ M →
        (∑ d ∈ q.divisors, (if Squarefree (q / d) then (1 : ℝ) else 0) * ca d)
          = if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0) →
      (∑ d ∈ Finset.Icc 1 M, |ca d| * Real.rpow (d : ℝ) (-σ))
        ≤ C * Real.rpow (a : ℝ) ξ) := by
  intro σ ξ hs hx
  obtain ⟨f,hf,hfn,hg⟩ := prime_uniform hs hx
  refine ⟨Real.exp (∑' p, f p), Real.exp_pos _, ?_⟩
  intro a M ca ha _ hca
  have he := squarefree_inversion M ca (g a) hca
  have hsub : Icc 1 M ⊆ M.factorial.divisors := by
    intro d hd
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hl hu, Nat.factorial_ne_zero _⟩
  let s := M.factorial.primeFactors
  have hpr : ∀ p ∈ s, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  calc
    _ = ∑ d ∈ Icc 1 M, w a σ d := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hd
      change |ca d| * (d:ℝ)^(-σ) = |h a d| * (d:ℝ)^(-σ)
      rw [h_apply, he d hl hu, twist_norm ca hl]
    _ ≤ ∑ d ∈ M.factorial.divisors, w a σ d :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => w_nn a σ i)
    _ ≤ ∏ p ∈ s, Real.exp (f p) * (if p ∣ a then (p:ℝ)^ξ else 1) := by
      rw [factor _ _ _ (Nat.factorial_ne_zero _)]
      apply prod_le_prod₀
      · exact fun p _ => sum_nonneg (fun j _ => w_nn a σ _)
      · exact fun p hp => hg a p _ (hpr p hp)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Real.exp_sum]
      exact mul_le_mul (Real.exp_le_exp.mpr (hf.sum_le_tsum s (fun p _ => hfn p)))
        (bad_product ha hx s hpr) (prod_nonneg (fun i _ => by split <;> positivity))
        (Real.exp_pos _).le
