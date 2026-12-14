import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- A diagonal estimate implies the eventual binary representation theorem.
   The bump has centre 1/2. Removing the proper prime powers costs at most
   2 sqrt(n) log(n)^3 / log(2), by counting base-exponent pairs on each side.
   This argument does not assert the diagonal estimate itself. -/

private lemma twin_pos : 0 < ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1 := by
  let a (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1/((p:ℝ)-1)^2 else 0
  have ha : Summable a := by
    have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left 4
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
    · unfold a
      split <;> positivity
    · unfold a
      split
      · rename_i h
        have hp : (2:ℝ) < i := by exact_mod_cast h.2
        have hb : 0 < (i:ℝ)-1 := by linarith
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_nonneg (show 0 ≤ (i:ℝ)-2 by linarith) (show 0 ≤ 3*(i:ℝ)-2 by linarith)]
      · positivity
  have hh : ∀ p, 0 < 1 + -a p := by
    intro p
    unfold a
    split
    · rename_i h
      have hp : (2:ℝ) < p := by exact_mod_cast h.2
      have h1 : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith
      have h2 : 1 / ((p:ℝ)-1)^2 < 1 := (div_lt_iff₀ (by linarith)).mpr (by simpa using h1)
      linarith
    · norm_num
  have hprod := Real.hasProd_of_hasSum_log hh (Real.summable_log_one_add_of_summable ha.neg).hasSum
  have he : (fun p : ℕ => if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) =
      (fun p => 1 + -a p) := by
    funext p
    unfold a
    split <;> simp [sub_eq_add_neg]
  rw [he, hprod.tprod_eq]
  exact Real.exp_pos _

private lemma even_factor (n : ℕ) :
    1 ≤ ∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 := by
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro p _
  split
  · rename_i h
    have hp : (2:ℝ) < p := by exact_mod_cast h
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · exact le_rfl

private lemma weight :
    ∃ W : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioo 0 1 ∧
       (∀ x, ‖W x‖ ≤ 1) ∧ 0 < ‖∫ u in (0:ℝ)..1, W u * star (W (1-u))‖ := by
  let f : ContDiffBump ((1:ℝ)/2) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let W : ℝ → ℂ := fun x => f x
  have hs : tsupport W ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    simp [Function.mem_support, W] at hx ⊢
    exact hx
  refine ⟨W, Complex.ofRealCLM.contDiff.comp f.contDiff, ?_, ?_, ?_, ?_⟩
  · exact f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport W) hs
  · rw [f.tsupport_eq] at hs
    intro x hx
    have hh := Metric.mem_closedBall.mp (hs hx)
    rw [Real.dist_eq, abs_le] at hh
    change -((1:ℝ)/4) ≤ x-1/2 ∧ x-1/2 ≤ 1/4 at hh
    constructor <;> linarith
  · intro x
    simp only [W, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg f.nonneg]
    exact f.le_one
  · have hp : 0 < ∫ u in (0:ℝ)..1, f u * f (1-u) := by
      apply intervalIntegral.integral_pos (by norm_num)
      · exact (f.continuous.mul (f.continuous.comp (continuous_const.sub continuous_id))).continuousOn
      · exact fun _ _ => mul_nonneg f.nonneg f.nonneg
      · refine ⟨1/2, by norm_num, ?_⟩
        have hc : f (1/2) = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
        rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, hc]
        norm_num
    have he : (fun u : ℝ => W u * star (W (1-u))) = fun u => ((f u * f (1-u) : ℝ) : ℂ) := by
      funext u
      simp [W]
    rw [he, intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact hp

private lemma count_powers (n : ℕ) :
    (((Finset.Icc 1 n).filter fun m => ¬ m.Prime ∧ ArithmeticFunction.vonMangoldt m ≠ 0).card:ℝ) ≤
      Real.sqrt n * (Real.log n / Real.log 2) := by
  classical
  let B := Finset.Icc 1 n.sqrt ×ˢ Finset.Icc 1 (Nat.log 2 n)
  have h : ((Finset.Icc 1 n).filter fun m => ¬ m.Prime ∧ ArithmeticFunction.vonMangoldt m ≠ 0).card ≤ B.card := by
    apply Finset.card_le_card_of_surjOn (fun x : ℕ × ℕ => x.1 ^ x.2)
    intro m hm
    obtain ⟨hm,hp,hv⟩ := Finset.mem_filter.mp hm
    obtain ⟨p,k,hp',hk,he⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv
    have hp2 := Nat.prime_iff.mpr hp'
    have hk2 : 2 ≤ k := by
      by_contra! h1
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at he
      exact hp (he ▸ hp2)
    have hpow : p ^ k ≤ n := he ▸ (Finset.mem_Icc.mp hm).2
    refine ⟨(p,k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2.pos, Nat.le_sqrt.mpr ?_⟩,
      Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le (by decide) ?_⟩⟩, he⟩
    · rw [← sq]
      exact (Nat.pow_le_pow_right hp2.pos hk2).trans hpow
    · exact (Nat.pow_le_pow_left hp2.two_le k).trans hpow
  simp [B, Finset.card_product, Nat.card_Icc] at h
  refine (show _ ≤ (n.sqrt:ℝ) * (Nat.log 2 n:ℝ) by exact_mod_cast h).trans ?_
  apply mul_le_mul Real.nat_sqrt_le_real_sqrt _ (by positivity) (by positivity)
  simpa [Real.logb] using Real.natLog_le_logb n 2

private lemma tail (W : ℝ → ℂ) (hw : ∀ x, ‖W x‖ ≤ 1) (n : ℕ) (hn : 2 ≤ n)
    (fail : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) :
    let V := fun m : ℕ => ArithmeticFunction.vonMangoldt m
    ‖∑ m ∈ Finset.Icc 1 (n-1), (V m:ℂ)*V (n-m)*W (m/(n:ℝ))*star (W ((n-m:ℕ)/(n:ℝ)))‖ ≤
      2 * Real.sqrt n * Real.log n ^ 3 / Real.log 2 := by
  classical
  intro V
  let s := Finset.Icc 1 (n-1)
  let t := (Finset.Icc 1 n).filter fun m => ¬ m.Prime ∧ V m ≠ 0
  let u := t ∪ t.image (fun m => n-m)
  let f := fun m : ℕ => (V m:ℂ)*V (n-m)*W (m/(n:ℝ))*star (W ((n-m:ℕ)/(n:ℝ)))
  have hsum : ∑ m ∈ s, f m = ∑ m ∈ s ∩ u, f m := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro m hm hno
    by_cases ha : V m = 0
    · simp [f, ha]
    by_cases hb : V (n-m) = 0
    · simp [f, hb]
    have hmn := Finset.mem_Icc.mp hm
    exfalso
    apply hno
    refine Finset.mem_inter.mpr ⟨hm, Finset.mem_union.mpr ?_⟩
    by_cases hp : m.Prime
    · right
      refine Finset.mem_image.mpr ⟨n-m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),
         fun h => fail ⟨m,n-m,hp,h,by omega⟩, hb⟩, by omega⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hp, ha⟩)
  have hu : ((s ∩ u).card:ℝ) ≤ 2 * (Real.sqrt n * (Real.log n / Real.log 2)) := by
    have hu' : (s ∩ u).card ≤ t.card + t.card := by
      apply (Finset.card_le_card Finset.inter_subset_right).trans
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have hu'' : ((s ∩ u).card:ℝ) ≤ (t.card:ℝ) + t.card := by exact_mod_cast hu'
    rw [two_mul]
    exact hu''.trans (add_le_add (count_powers n) (count_powers n))
  have hV : ∀ m : ℕ, 1 ≤ m → m ≤ n → ‖(V m:ℂ)‖ ≤ Real.log n := by
    intro m hm hmn
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ V m from ArithmeticFunction.vonMangoldt_nonneg)]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hmn))
  change ‖∑ m ∈ s, f m‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ _m ∈ s ∩ u, (Real.log n)^2 := by
      apply norm_sum_le_of_le
      intro m hm
      have h := Finset.mem_Icc.mp (Finset.mem_inter.mp hm).1
      simp only [f, norm_mul, norm_star]
      calc
        _ ≤ ‖(V m:ℂ)‖ * ‖(V (n-m):ℂ)‖ * 1 * 1 := by
          gcongr <;> apply hw
        _ ≤ _ := by
          rw [mul_one, mul_one, sq]
          exact mul_le_mul (hV m (by omega) (by omega)) (hV (n-m) (by omega) (by omega))
            (norm_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    _ = ((s ∩ u).card:ℝ) * (Real.log n)^2 := by simp
    _ ≤ 2 * (Real.sqrt n * (Real.log n / Real.log 2)) * (Real.log n)^2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ = _ := by ring

private lemma dominates (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, C * (n:ℝ)^((1:ℝ)/2+1/4) +
        2 * Real.sqrt n * Real.log n ^ 3 / Real.log 2 < c*n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : 0 < (1:ℝ)/2)).bound (show 0 < c * Real.log 2 / 8 by positivity)
  have hb := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
    (Filter.eventually_ge_atTop (2*C/c))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha,
    tendsto_natCast_atTop_atTop.eventually hb, Filter.eventually_ge_atTop 2] with n hlog hq hn
  have hp : (0:ℝ) < n := by positivity
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg h1) _),
    ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hsmall : 2 * Real.sqrt n * Real.log n ^ 3 / Real.log 2 ≤ c*n/4 := by
    rw [div_le_iff₀ h2]
    apply le_trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    apply le_of_eq
    linear_combination c * Real.log 2 / 4 * Real.sq_sqrt hp.le
  have hlarge : C * (n:ℝ)^((1:ℝ)/2+1/4) ≤ c*n/2 := by
    have ht : C ≤ c/2 * (n:ℝ)^((1:ℝ)/4) := by
      linarith [(div_le_iff₀ hc).mp hq]
    apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [mul_assoc, ← Real.rpow_add hp, show (1:ℝ)/4+(1/2+1/4) = 1 by norm_num, Real.rpow_one]
    exact le_of_eq (by ring)
  linarith [mul_pos hc hp]

theorem Conjectures.Goldbach.LiuSmoothAeventual : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let Diag := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n →
      ‖R W n n - (n:ℂ)*S n*D W 1‖ ≤ C*(n:ℝ)^((1:ℝ)/2+ε)
    Diag → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) := by
  classical
  intro twin S V R Good Small D J Diag h
  obtain ⟨W, hd, hc, hs, hw, hdpos⟩ := weight
  have hsmall : Small W := ⟨⟨hd,hc,fun _ hx => (hs hx).1⟩,hs⟩
  have hd' : 0 < ‖D W 1‖ := hdpos
  have ht : 0 < twin := twin_pos
  obtain ⟨C, _, M, hM⟩ := h W hsmall (1/4) (by norm_num)
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp (dominates (2*twin*‖D W 1‖) C (by positivity))
  refine ⟨max 2 (max M L), ?_⟩
  intro n hn he
  have hn2 : 2 ≤ n := by omega
  have hS : 2 * twin ≤ S n := by
    unfold S
    rw [if_pos he]
    exact le_mul_of_one_le_right (by positivity) (even_factor n)
  by_contra hfail
  have hu : ‖R W n n‖ ≤ 2 * Real.sqrt n * Real.log n ^ 3 / Real.log 2 :=
    tail W hw n hn2 hfail
  have hmain : 2*twin*‖D W 1‖*n ≤ ‖(n:ℂ)*S n*D W 1‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ S n from le_trans (by positivity) hS)]
    calc
      _ ≤ S n * ‖D W 1‖ * n := by gcongr
      _ = _ := by ring
  have htri := norm_le_norm_sub_add ((n:ℂ)*S n*D W 1) (R W n n)
  rw [norm_sub_rev] at htri
  exact (not_lt_of_ge (hmain.trans (htri.trans (add_le_add (hM n (by omega)) hu)))) (hL n (by omega))
