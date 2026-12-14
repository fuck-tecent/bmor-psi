import Mathlib
import Conjectures.Goldbach.GrhWindowsMajorPhase

/- The Ramanujan identity is taken from SingleNGallagherMajorArcGrh,
the geometric estimate from AlpogeWangRamanujanLowArcProfileModelGap
and the orthogonality proof from KcOmegaMajorMinorIneq. -/
namespace MiddleArc
open Finset MeasureTheory
open GoldbachMajorPhase
noncomputable section
section A_ramanujan

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Sum of the primitive n-th roots of unity. -/
theorem A_sumPrimitive (n : ℕ) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (μ n : ℂ) := by
  classical
  let F : ArithmeticFunction ℂ := ⟨fun k => ∑ z ∈ primitiveRoots k ℂ, z, by simp⟩
  have hF : F * (ζ : ArithmeticFunction ℂ) = 1 := by
    ext k
    by_cases hk : k = 0
    · subst k
      simp
    let : NeZero k := ⟨hk⟩
    have hk' := Nat.pos_of_ne_zero hk
    let z := Complex.exp (2 * Real.pi * Complex.I / k)
    have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk
    rw [coe_mul_zeta_apply]
    change (∑ i ∈ k.divisors, ∑ t ∈ primitiveRoots i ℂ, t) = _
    rw [← Finset.sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij),
      ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    have hall : (∑ j ∈ Finset.range k, z ^ j) = ∑ t ∈ nthRootsFinset k (1 : ℂ), t := by
      apply Finset.sum_bij (fun j _ => z ^ j)
      · intro j _
        apply (mem_nthRootsFinset hk' _).mpr
        rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      · intro i hi j hj eq
        exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
      · intro x hx
        obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hk' _).mp hx)
        exact ⟨j, Finset.mem_range.mpr hj, he⟩
      · intros
        rfl
    rw [← hall]
    by_cases h : k = 1
    · subst k
      simp
    · rw [hz.geom_sum_eq_zero (by omega)]
      simp [h]
  have hμ : F = (μ : ArithmeticFunction ℂ) := by
    calc
      F = (F * (ζ : ArithmeticFunction ℂ)) * (μ : ArithmeticFunction ℂ) := by
        rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
      _ = _ := by rw [hF, one_mul]
  exact congrArg (fun f : ArithmeticFunction ℂ => f n) hμ

/-- Ramanujan sum over reduced residues in range q, at a coprime numerator. -/
theorem A_ramanujan_range (q h : ℕ) (hq : 0 < q) (hh : h.Coprime q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Complex.exp (((2 * Real.pi * (h : ℝ) * a / q : ℝ) : ℂ) * Complex.I)) = (μ q : ℂ) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let θ : ℂ := 2 * Real.pi * Complex.I * ((h : ℂ) / q)
  have hz : IsPrimitiveRoot (Complex.exp θ) q :=
    Complex.isPrimitiveRoot_exp_of_coprime h q hq.ne' hh
  rw [← A_sumPrimitive q]
  apply Finset.sum_bij (fun i _ => Complex.exp θ ^ i)
  · intro i hi
    exact (mem_primitiveRoots hq).mpr (hz.pow_of_coprime i (Finset.mem_filter.mp hi).2)
  · intro i hi j hj
    exact hz.pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  · intro x hx
    obtain ⟨i, hi, hc, he⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hq).mp hx)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hc⟩, he⟩
  · intro i _
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring

end A_ramanujan
lemma orth_int (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have h2pi : (2 * Real.pi * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      intro h
      exact hk (Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2pi))
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, mul_comm (2 * Real.pi * Complex.I) (k : ℂ)⟩
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc
    rw [h]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
    rw [hexp]
    simp [hk]

def D (X : ℕ) (t : ℝ) := ∑ j ∈ Icc 1 X, E (j*t)
def S (X : ℕ) (x : ℝ) := ∑ j ∈ Icc 1 X, (ArithmeticFunction.vonMangoldt j : ℂ)*E (j*x)
def B (X : ℕ) := Icc (X / 5 + 1) (X / 3)
def K (X : ℕ) (t : ℝ) := ∑ i ∈ B X, E (-(i:ℝ)*t)
def T (X : ℕ) := (Ioc (X/2) X).filter Even
def coef (V : Set ℝ) (f : ℝ → ℂ) (n : ℕ) :=
  ∫ x in V, f x * E (-(n:ℝ)*x)
def I := Set.Icc (0:ℝ) 1

lemma contE : Continuous E := by unfold E; fun_prop
lemma contD (X : ℕ) : Continuous (D X) := by
  unfold D
  exact continuous_finsetSum _ fun _ _ => contE.comp (by fun_prop : Continuous (fun x : ℝ => _ * x))
lemma contK (X : ℕ) : Continuous (K X) := by
  unfold K
  exact continuous_finsetSum _ fun _ _ => contE.comp (by fun_prop : Continuous (fun x : ℝ => _ * x))
lemma contS (X : ℕ) : Continuous (S X) := by
  unfold S E
  fun_prop

lemma orth (a b : ℕ) (r : ℝ) :
    (∫ x in I, E ((a:ℝ)*(x-r)) * E (-(b:ℝ)*(x-r))) = if a = b then 1 else 0 := by
  have h (x : ℝ) : E ((a:ℝ)*(x-r)) * E (-(b:ℝ)*(x-r)) =
      E (((b:ℝ)-a)*r) * Complex.exp (2 * Real.pi * Complex.I * (((a:ℤ)-b:ℤ) : ℂ) * (x : ℂ)) := by
    unfold E
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  unfold I
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), orth_int]
  by_cases ha : a = b
  · subst a; simp [E]
  · simp [ha, sub_eq_zero]

lemma K2 (X : ℕ) (r : ℝ) :
    (∫ x in I, ‖K X (x-r)‖^2) = ((B X).card : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h (x : ℝ) : ((‖K X (x-r)‖^2:ℝ):ℂ) =
      ∑ i ∈ B X, ∑ j ∈ B X, E ((i:ℝ)*(x-r)) * E (-(j:ℝ)*(x-r)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    have hc (i : ℕ) : starRingEnd ℂ (E (-(i:ℝ)*(x-r))) = E ((i:ℝ)*(x-r)) := by
      unfold E
      rw [← Complex.exp_conj]
      simp [map_ofNat]
    simp only [K, map_sum, hc, sum_mul, mul_sum]
    exact sum_comm
  simp_rw [h]
  rw [integral_finsetSum]
  · simp only [Complex.ofReal_natCast]
    calc
      _ = ∑ _i ∈ B X, (1:ℂ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [integral_finsetSum]
        · simp_rw [orth]
          simp [hi]
        · intro j _
          exact (show Continuous (fun x : ℝ => E ((i:ℝ)*(x-r)) * E (-(j:ℝ)*(x-r))) by
            unfold E; fun_prop).integrableOn_Icc
      _ = _ := by simp
  · intro i _
    apply Continuous.integrableOn_Icc
    unfold E
    fun_prop

lemma mBound {X : ℕ} (h : 60 ≤ X) : (X:ℝ) ≤ 10 * ((B X).card:ℝ) := by
  exact_mod_cast (show X ≤ 10 * (B X).card by simp only [B, Nat.card_Icc]; omega)

lemma triple {X i j k : ℕ} (hi : i ∈ B X) (hj : j ∈ B X) (hk : k ∈ B X) :
    X/2 < i+j+k ∧ i+j+k ≤ X := by
  simp only [B, mem_Icc] at *
  omega

def W (X : ℕ) (f : ℝ → ℂ) (r : ℝ) := ∫ x in I, f x * K X (x-r)^3
def F (_X : ℕ) (r : ℝ) (f : ℝ → ℂ) (n : ℕ) :=
  ∫ x in I, f x * E (-(n:ℝ)*(x-r))

lemma W_sum (X : ℕ) (f : ℝ → ℂ) (r : ℝ)
    (hf : ∀ g : ℝ → ℂ, Continuous g → IntegrableOn (fun x => f x * g x) I) :
    W X f r = ∑ i ∈ B X, ∑ j ∈ B X, ∑ k ∈ B X, F X r f (i+j+k) := by
  let G := fun i j k : ℕ => fun x : ℝ => f x * E (-((i+j+k:ℕ):ℝ)*(x-r))
  have hg (i j k) : IntegrableOn (G i j k) I := hf _ (by unfold E; fun_prop)
  have h (x : ℝ) : f x * K X (x-r)^3 =
      ∑ i ∈ B X, ∑ j ∈ B X, ∑ k ∈ B X, G i j k x := by
    simp only [K, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    unfold G
    rw [← E_add, ← E_add]
    push_cast
    ring_nf
  unfold W
  simp_rw [h]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine sum_congr rfl fun j _ => integral_finsetSum _ (fun k _ => hg i j k)
    · exact fun j _ => integrable_finsetSum _ fun k _ => hg i j k
  · exact fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hg i j k

lemma model (X n : ℕ) (r : ℝ) (z : ℂ) (hn : n ≤ X) :
    F X r (fun x => (z * D X (x-r))^2) n = z^2 * ((n-1:ℕ):ℂ) := by
  let G := fun i j : ℕ => fun x : ℝ => E (((i+j:ℕ):ℝ)*(x-r)) * E (-(n:ℝ)*(x-r))
  have hg (i j) : IntegrableOn (G i j) I := by
    apply Continuous.integrableOn_Icc
    unfold G E
    fun_prop
  have h (x : ℝ) : (z * D X (x-r))^2 * E (-(n:ℝ)*(x-r)) =
      z^2 * ∑ i ∈ Icc 1 X, ∑ j ∈ Icc 1 X, G i j x := by
    rw [mul_pow, mul_assoc, sq (D _ _)]
    congr 1
    simp only [D, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold G
    rw [← E_add]
    push_cast
    ring_nf
  unfold F
  simp_rw [h]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    calc
      _ = ∑ i ∈ Icc 1 X, if i < n then (1:ℂ) else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [integral_finsetSum _ (fun j _ => hg i j)]
        unfold G
        simp_rw [orth]
        by_cases hin : i < n
        · rw [ite_eq_left hin, sum_eq_single_of_mem (n-i) (by simp only [mem_Icc]; omega)]
          · simp [show i+(n-i)=n by omega]
          · intro j _ hne
            exact ite_eq_right (by omega)
        · rw [ite_eq_right hin]
          exact sum_eq_zero fun j hj => ite_eq_right (by rw [mem_Icc] at hj; omega)
      _ = _ := by
        rw [← sum_filter]
        have he : (Icc 1 X).filter (fun i => i < n) = Icc 1 (n-1) := by
          ext i; simp only [mem_filter, mem_Icc]; omega
        rw [he]
        simp
  · exact fun i _ => integrable_finsetSum _ fun j _ => hg i j

open Filter


def Good (f : ℝ → ℂ) := ∀ g : ℝ → ℂ, Continuous g → IntegrableOn (fun x => f x * g x) I

lemma peak (X : ℕ) (hx : 60 ≤ X) (r A : ℝ) (ha : 0 < A)
    (z : ℂ) (hz : z^2 = (A:ℂ)) (f : ℝ → ℂ) (hf : Good f)
    (he : ∀ x ∈ I, ‖f x - (z * D X (x-r))^2‖ * ‖K X (x-r)‖ ≤ A * X^3 / 1000) :
    A * X / 5 * ((B X).card:ℝ)^3 ≤ (W X f r).re := by
  let M := fun x => (z * D X (x-r))^2
  have hm : Continuous M := by unfold M D E; fun_prop
  have hg : Good M := fun g hg => (hm.mul hg).integrableOn_Icc
  have hb : A * X / 3 * ((B X).card:ℝ)^3 ≤ (W X M r).re := by
    rw [W_sum _ _ _ hg]
    simp only [Complex.re_sum]
    calc
      _ = ∑ _i ∈ B X, ∑ _j ∈ B X, ∑ _k ∈ B X, A * X / 3 := by
        simp only [sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
        obtain ⟨hn,hn'⟩ := triple hi hj hk
        dsimp only [M]
        rw [model _ _ _ _ hn', hz, Complex.re_ofReal_mul, Complex.natCast_re]
        have hn'' : (X:ℝ) ≤ 3 * ((i+j+k-1:ℕ):ℝ) := by
          exact_mod_cast (show X ≤ 3 * (i+j+k-1) by omega)
        linarith [mul_le_mul_of_nonneg_left hn'' ha.le]
  have hK : Continuous (fun x : ℝ => K X (x-r)) := (contK _).comp (continuous_id.sub continuous_const)
  have hK' : Continuous (fun x : ℝ => K X (x-r)^3) := by fun_prop
  have hE : ‖W X f r - W X M r‖ ≤ A * X^3 / 1000 * ((B X).card:ℝ) := by
    unfold W
    rw [← integral_sub (hf _ hK') (hg _ hK')]
    have hi : IntegrableOn (fun x => A * (X:ℝ)^3 / 1000 * ‖K X (x-r)‖^2) I :=
      (continuous_const.mul (hK.norm.pow 2)).integrableOn_Icc
    refine (norm_integral_le_of_norm_le hi (ae_restrict_of_forall_mem measurableSet_Icc ?_)).trans_eq ?_
    · intro x hx'
      rw [← sub_mul, norm_mul, norm_pow, show ‖K X (x-r)‖^3 = ‖K X (x-r)‖ * ‖K X (x-r)‖^2 by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he x hx') (sq_nonneg _)
    · rw [integral_const_mul, K2]
  have hp := (Complex.abs_re_le_norm _).trans hE
  rw [Complex.sub_re, abs_le] at hp
  have hb' : A * X^3 / 1000 * ((B X).card:ℝ) ≤ A * X / 10 * ((B X).card:ℝ)^3 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (mBound hx) 2
    have hx' : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have h' : (X:ℝ)^2 ≤ 100 * ((B X).card:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ A * X * ((B X).card:ℝ) by positivity)]
  linarith [show 0 ≤ A * X * ((B X).card:ℝ)^3 by positivity]

lemma F_shift (X n : ℕ) (f : ℝ → ℂ) (r : ℝ) :
    F X r f n = E (n*r) * coef I f n := by
  unfold F coef
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [mul_left_comm (E _) (f x), ← E_add]
    ring_nf

lemma pair_bound (X n : ℕ) (f : ℝ → ℂ) (r : ℝ) :
    (F X r f n).re + (F X (r+1/2) f n).re ≤
      if Even n then 2 * ‖coef I f n‖ else 0 := by
  by_cases hn : Even n
  · rw [ite_eq_left hn, two_mul]
    have H (t : ℝ) : (F X t f n).re ≤ ‖coef I f n‖ := by
      apply (Complex.re_le_norm _).trans
      rw [F_shift, norm_mul, norm_E, one_mul]
    exact add_le_add (H _) (H _)
  rw [ite_eq_right hn]
  have he : E (1/2) = -1 := by
    unfold E
    rw [show 2*Real.pi*(1/2) = Real.pi by ring]
    exact Complex.exp_pi_mul_I
  have he' : E ((n:ℝ)*(1/2)) = -1 := by
    rw [E_nat_mul, he, (Nat.not_even_iff_odd.mp hn).neg_one_pow]
  rw [F_shift, F_shift, mul_add, E_add, he']
  simp

lemma pair_sum (X : ℕ) (f : ℝ → ℂ) (hf : Good f) (r : ℝ) :
    (W X f r).re + (W X f (r+1/2)).re ≤
      ((B X).card:ℝ)^2 * (2 * ∑ n ∈ T X, ‖coef I f n‖) := by
  rw [W_sum _ _ _ hf, W_sum _ _ _ hf]
  simp only [Complex.re_sum, ← sum_add_distrib]
  let g := fun n => if Even n then 2 * ‖coef I f n‖ else 0
  have he : (∑ n ∈ Ioc (X/2) X, g n) = 2 * ∑ n ∈ T X, ‖coef I f n‖ := by
    unfold g T
    rw [← sum_filter, mul_sum]
  calc
    _ ≤ ∑ _i ∈ B X, ∑ _j ∈ B X, (2 * ∑ n ∈ T X, ‖coef I f n‖) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rw [← he]
      have hsub : (B X).image (fun k => i+j+k) ⊆ Ioc (X/2) X := by
        intro n hn
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
        exact mem_Ioc.mpr (triple hi hj hk)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := g) hsub (by
        intro n _ _; unfold g; split <;> positivity))
      rw [sum_image (by intro k _ l _ h; simpa using h)]
      exact sum_le_sum fun k _ => pair_bound _ _ _ _
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

lemma energy (X : ℕ) (hx : 60 ≤ X) (A : ℝ) (ha : 0 < A) (f : ℝ → ℂ) (hf : Good f)
    (r : ℝ) (h : ∀ t ∈ ({r,r+1/2}:Finset ℝ), A * X / 5 * ((B X).card:ℝ)^3 ≤ (W X f t).re) :
    A^2 * X^3 / 2500 ≤ ∑ n ∈ T X, ‖coef I f n‖^2 := by
  have hb := mBound hx
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hm : (0:ℝ) < (B X).card := by linarith
  have hs := (add_le_add (h r (by simp)) (h (r+1/2) (by simp))).trans (pair_sum X f hf r)
  have hs' : A * (X:ℝ)^2 / 50 ≤ ∑ n ∈ T X, ‖coef I f n‖ := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
    linarith only [hs, mul_le_mul_of_nonneg_left hb
      (show 0 ≤ A * X * ((B X).card:ℝ)^2 by positivity)]
  have ht : ((T X).card:ℝ) ≤ X := by
    exact_mod_cast (card_filter_le _ _).trans (show (Ioc (X/2) X).card ≤ X by simp)
  have hcs := sum_mul_sq_le_sq_mul_sq (T X) (fun _ => (1:ℝ)) (fun n => ‖coef I f n‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hu := (pow_le_pow_left₀ (by positivity) hs' 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right ht (sum_nonneg fun _ _ => sq_nonneg _)))
  apply le_of_mul_le_mul_left _ hx'
  linarith only [hu]


def U (X : ℕ) := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ a q : ℕ,
        0 < q ∧ a ≤ q ∧ a.Coprime q ∧ X^2 ≤ q^5 ∧ q^5 ≤ X^3 ∧
        |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2}
def Mset (X : ℕ) := {x : ℝ | ∃ a q : ℕ, 0 < q ∧ a ≤ q ∧ a.Coprime q ∧
        (q:ℝ) ≤ (Real.log X)^20 ∧ |x-(a:ℝ)/q| ≤ (Real.log X)^20/X}
def V (X : ℕ) := {x : ℝ | x ∈ I ∧ x ∉ U X ∧ x ∉ Mset X}

lemma meas (X : ℕ) : MeasurableSet (V X) := by
  have h : MeasurableSet (U X) := by
    unfold U
    simp only [Set.ofPred_and, Set.ofPred_exists]
    measurability
  have h' : MeasurableSet (Mset X) := by
    unfold Mset
    simp only [Set.ofPred_exists, Set.ofPred_and]
    measurability
  exact measurableSet_Icc.inter (h.compl.inter h'.compl)

lemma apart {a q b s : ℕ} (hq : 0 < q) (hs : 0 < s) (ha : a.Coprime q) (hb : b.Coprime s)
    (hne : q ≠ s) (x : ℝ) :
    1 ≤ q * (s:ℝ) * |x-(a:ℝ)/q| + q * (s:ℝ) * |x-(b:ℝ)/s| := by
  have hd : a*s ≠ b*q := by
    intro he
    apply hne
    exact Nat.dvd_antisymm (ha.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left q b : q ∣ a*s))
      (hb.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left s a : s ∣ b*q))
  have h1 : (1:ℝ) ≤ |(b:ℝ)*q-a*s| := by
    rcases lt_or_gt_of_ne hd with h|h
    · exact le_trans (show (1:ℝ) ≤ (b:ℝ)*q-a*s from
        (by linarith [show (a:ℝ)*s+1 ≤ b*q by exact_mod_cast h])) (le_abs_self _)
    · have h' : (b:ℝ)*q+1 ≤ a*s := by exact_mod_cast h
      exact (show (1:ℝ) ≤ -((b:ℝ)*q-a*s) by linarith).trans (neg_le_abs _)
  have h2 : (b:ℝ)*q-a*s = (q:ℝ)*s*(x-(a:ℝ)/q) - (q:ℝ)*s*(x-(b:ℝ)/s) := by
    field_simp
    ring
  rw [h2] at h1
  simpa only [abs_mul, Nat.abs_cast] using h1.trans (abs_sub _ _)

lemma inside (X a q : ℕ) (hx : 60 ≤ X) (hq : 0 < q) (ha : a.Coprime q)
    (hlarge : (Real.log X)^20 < (q:ℝ)) (hQ : (4000 * (q:ℝ)^2)^5 ≤ X)
    (x : ℝ) (hxI : x ∈ I) (ht : |x-(a:ℝ)/q| ≤ 1000 * q / (X:ℝ)) :
    x ∈ V X := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have xp : (0:ℝ) < X := by linarith
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq
  let R := 4000 * (q:ℝ)^2
  have hR : 2 * (q:ℝ) ≤ R := by dsimp [R]; nlinarith
  have hsmall (s : ℕ) (hs : R * s ≤ X) :
      (q:ℝ)*s*|x-(a:ℝ)/q| ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ (q:ℝ)*s by positivity)).trans
    rw [← mul_div_assoc, div_le_iff₀ xp]
    dsimp [R] at hs
    linarith
  refine ⟨hxI, ?_, ?_⟩
  · rintro ⟨_,b,s,hs,_,hb,hlo,hhi,ht'⟩
    have hs' : (0:ℝ) < s := by positivity
    have hR' : R ≤ (s:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) hs'.le
      exact hQ.trans ((show (X:ℝ) ≤ (X:ℝ)^2 by nlinarith).trans (by exact_mod_cast hlo))
    have hsx : R * s ≤ X := by
      apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) xp.le
      rw [mul_pow]
      exact (mul_le_mul hQ (show (s:ℝ)^5 ≤ (X:ℝ)^3 by exact_mod_cast hhi)
        (by positivity) xp.le).trans (by rw [← pow_succ']; exact pow_le_pow_right₀ hx' (by decide))
    have hn : q ≠ s := by intro e; subst s; linarith
    have hu : (q:ℝ)*s*|x-(b:ℝ)/s| ≤ 1/2 := by
      apply (mul_le_mul_of_nonneg_left ht' (show 0 ≤ (q:ℝ)*s by positivity)).trans
      field_simp
      linarith
    linarith [apart hq hs ha hb hn x, hsmall s hsx]
  · rintro ⟨b,s,hs,_,hb,hlo,ht'⟩
    have hR1 : 1 ≤ R := by linarith
    have hsx : R * s ≤ X := by
      have hl : (s:ℝ) ≤ R := by linarith
      exact (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ R)).trans
        (by rw [← sq]; exact (pow_le_pow_right₀ hR1 (by decide : 2 ≤ 5)).trans hQ)
    have hn : q ≠ s := by intro e; subst s; linarith
    have hu : (q:ℝ)*s*|x-(b:ℝ)/s| ≤ 1/4 := by
      have h' : |x-(b:ℝ)/s| ≤ 1000 * q / (X:ℝ) :=
        ht'.trans (div_le_div_of_nonneg_right (by linarith) xp.le)
      apply (mul_le_mul_of_nonneg_left h' (show 0 ≤ (q:ℝ)*s by positivity)).trans
      rw [← mul_div_assoc, div_le_iff₀ xp]
      dsimp [R] at hsx
      linarith
    linarith [apart hq hs ha hb hn x, hsmall s hsx]
private theorem goldbach_geometric_sum_le_inv_twice_round_distance (θ:ℝ) (K:ℕ)
  (hθ:0< |θ-(round θ:ℝ)|):
  ‖∑j∈Finset.range K,Complex.exp (((2*Real.pi*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)‖ ≤
   1/(2* |θ-(round θ:ℝ)|):=by
 let k:ℤ:=round θ
 let d:ℝ:=θ-(k:ℝ)
 let z:ℂ:=Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)
 have hpos:0< |d| :=hθ
 have habs: |d| ≤1/2:=abs_sub_round θ
 have hphase:z=Complex.exp (Complex.I*((2*Real.pi*d:ℝ):ℂ)):=by
  have hsplit:
    (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)=
     Complex.I*((2*Real.pi*d:ℝ):ℂ)+
      (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by
   dsimp [d]
   push_cast
   ring
  dsimp only [z]
  rw [hsplit,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
 have harg: |Real.pi*d| ≤Real.pi/2:=by
  rw [abs_mul,abs_of_pos Real.pi_pos,show Real.pi/2=Real.pi*(1/2) by ring]
  exact mul_le_mul_of_nonneg_left habs Real.pi_pos.le
 have hsin:2* |d| ≤ |Real.sin (Real.pi*d)| :=calc
  _=2/Real.pi* |Real.pi*d| :=by
   rw [abs_mul,abs_of_pos Real.pi_pos]
   field_simp [Real.pi_pos.ne']
  _≤_:=Real.mul_abs_le_abs_sin harg
 have hdenom:4* |d| ≤ ‖z-1‖ :=by
  rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*Real.pi*d)/2=Real.pi*d by ring,
   Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
  linarith only [hsin]
 have hunit: ‖z‖ =1:=Complex.norm_exp_ofReal_mul_I _
 have hprod: ‖∑j∈Finset.range K,z^j‖ * ‖z-1‖ ≤2:=by
  rw [← norm_mul,geom_sum_mul]
  calc
   _≤ ‖z^K‖ + ‖(1:ℂ)‖ :=norm_sub_le _ _
   _=2:=by norm_num [norm_pow,hunit]
 have hscaled: ‖∑j∈Finset.range K,z^j‖ *(4* |d|)≤2:=
  (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)).trans hprod
 have hterm (j:ℕ):
   Complex.exp (((2*Real.pi*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)=z^j:=by
  have he:(((2*Real.pi*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)=
   (j:ℂ)*((((2*Real.pi*θ:ℝ):ℂ))*Complex.I):=by
   push_cast
   ring
  simpa only [z,he] using Complex.exp_nat_mul
   ((((2*Real.pi*θ:ℝ):ℂ))*Complex.I) j
 simp_rw [hterm]
 change ‖∑j∈Finset.range K,z^j‖ ≤1/(2* |d|)
 apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).2
 nlinarith only [hscaled]

lemma Kdist (X a q : ℕ) (ha : 0 < a) (haq : a < q)
    (x : ℝ) (hx : x ∈ I) :
    ‖K X (x-a/(q:ℝ))‖ * |x-a/(q:ℝ)| ≤ q := by
  let t := x - a/(q:ℝ)
  have qp : (0:ℝ) < q := by exact_mod_cast (ha.trans haq)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have ht : |t| ≤ 1 - 1 / (q:ℝ) := by
    have al : (1:ℝ) ≤ a := by exact_mod_cast ha
    have au : (a:ℝ)+1 ≤ q := by exact_mod_cast haq
    have h1 := div_le_div_of_nonneg_right al qp.le
    have h2 : (a:ℝ)/q + 1/q ≤ 1 := by rw [← add_div, div_le_iff₀ qp, one_mul]; exact au
    dsimp [t]
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have he : |t| ≤ (q:ℝ) * |(-t) - (round (-t):ℝ)| := by
    by_cases hr : round (-t) = 0
    · simp only [hr, Int.cast_zero, sub_zero, abs_neg]
      exact le_mul_of_one_le_left (abs_nonneg _) hq
    have hr' : 1 ≤ |(round (-t):ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |round (-t)| by have hp := abs_pos.mpr hr; omega)
    have hh : 1 / (q:ℝ) ≤ |(-t) - (round (-t):ℝ)| := by
      have g := abs_sub_le (round (-t):ℝ) (-t) 0
      rw [sub_zero, sub_zero, abs_neg, abs_sub_comm] at g
      linarith
    have hh' := (div_le_iff₀ qp).mp hh
    linarith [one_div_pos.mpr qp]
  change ‖K X t‖ * |t| ≤ q
  by_cases hz : |t| = 0
  · rw [hz, mul_zero]; exact qp.le
  have hpos : 0 < |(-t) - (round (-t):ℝ)| := pos_of_mul_pos_right
    (lt_of_lt_of_le (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)) he) qp.le
  have hb : ‖K X t‖ ≤ 1 / (2 * |(-t) - (round (-t):ℝ)|) := by
    unfold K B
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    have hh (i : ℕ) : E (-((X/5+1+i:ℕ):ℝ)*t) =
        E (-((X/5+1:ℕ):ℝ)*t) * Complex.exp (((2*Real.pi*(i:ℝ)*(-t):ℝ):ℂ)*Complex.I) := by
      unfold E
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hh]
    rw [← mul_sum, norm_mul, norm_E, one_mul]
    exact goldbach_geometric_sum_le_inv_twice_round_distance _ _ hpos
  apply (mul_le_mul hb he (abs_nonneg _) (by positivity)).trans
  field_simp
  linarith

lemma K_le (X : ℕ) (t : ℝ) : ‖K X t‖ ≤ X := by
  apply (norm_sum_le _ _).trans
  simp only [norm_E, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (show (B X).card ≤ X by simp only [B,Nat.card_Icc]; omega)

lemma D_le (X : ℕ) (t : ℝ) : ‖D X t‖ ≤ X := by
  apply (norm_sum_le _ _).trans
  simp [norm_E]

lemma S_le (X : ℕ) (x : ℝ) : ‖S X x‖ ≤ X * Real.log X := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ Icc 1 X, Real.log X := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hj).1) (by exact_mod_cast (mem_Icc.mp hj).2))
    _ = _ := by simp


def G (X : ℕ) := (V X).indicator (fun x => S X x ^ 2)

lemma goodG (X : ℕ) : Good (G X) := by
  intro g hg
  have h : (fun x => G X x * g x) = (V X).indicator (fun x => S X x^2 * g x) := by
    ext x
    by_cases hx : x ∈ V X <;> simp [G,hx]
  rw [h]
  exact (((contS X).pow 2).mul hg).integrableOn_Icc.indicator (meas X)

lemma coefG (X n : ℕ) : coef I (G X) n = coef (V X) (fun x => S X x^2) n := by
  have h : (fun x => G X x * E (-(n:ℝ)*x)) =
      (V X).indicator (fun x => S X x^2 * E (-(n:ℝ)*x)) := by
    ext x
    by_cases hx : x ∈ V X <;> simp [G,hx]
  unfold coef
  rw [h, setIntegral_indicator (meas X), Set.inter_eq_self_of_subset_right (show V X ⊆ I from fun x hx => hx.1)]

def Major (C : ℝ) := ∀ (X q a : ℕ) (t : ℝ), 2 ≤ X → 0 < q → a.Coprime q →
    ‖S X ((a:ℝ)/q+t) - M q a * D X t‖ ≤
      C*q*Real.sqrt X*(Real.log (2*(q:ℝ)*X))^2*(1+X*|t|)

lemma weighted (C : ℝ) (hc : 0 < C) (h : Major C) (X q a : ℕ)
    (hx : 60 ≤ X) (ha : 0 < a) (haq : a < q) (hcop : a.Coprime q)
    (hqx : q ≤ X) (x : ℝ) (hi : x ∈ I) :
    ‖(S X x)^2 - (M q a * D X (x-a/(q:ℝ)))^2‖ * ‖K X (x-a/(q:ℝ))‖ ≤
      C*q*Real.sqrt X*(3*Real.log X)^2 * (1+q:ℝ) * (Real.log X+1) * (X:ℝ)^2 := by
  let t := x-a/(q:ℝ)
  have qp := ha.trans haq
  have xp : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast qp
  have hq' : (q:ℝ) ≤ X := by exact_mod_cast hqx
  have h0 : 1 ≤ 2*(q:ℝ)*X := by nlinarith
  have hl : Real.log (2*(q:ℝ)*X) ≤ 3*Real.log X := by
    have hu : 2*(q:ℝ)*X ≤ (X:ℝ)^3 := by
      rw [pow_succ, sq]
      gcongr
    simpa using Real.log_le_log (by linarith : 0 < 2*(q:ℝ)*X) hu |>.trans_eq (Real.log_pow _ _)
  have hl' := pow_le_pow_left₀ (Real.log_nonneg h0) hl 2
  have h1 : ‖S X x - M q a * D X t‖ * ‖K X t‖ ≤
      C*q*Real.sqrt X*(3*Real.log X)^2 * ((X:ℝ)*(1+q)) := by
    have h2 := h X q a t (by omega) qp hcop
    rw [show a/(q:ℝ)+t=x by dsimp [t];ring] at h2
    apply (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
    rw [mul_assoc _ (1+_)]
    have hd : ‖K X t‖ * |t| ≤ q := Kdist X a q ha haq x hi
    have h3 : (1 + X*|t|) * ‖K X t‖ ≤ (X:ℝ)*(1+q) := by
      linarith [K_le X t, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg X)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl' (by positivity)) h3 (by positivity) (by positivity)
  have h2 : ‖S X x + M q a * D X t‖ ≤ X * (Real.log X+1) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,mul_add,mul_one]
    exact add_le_add (S_le X x) ((mul_le_of_le_one_left (norm_nonneg _) (norm_M_le q a qp)).trans (D_le _ _))
  rw [sq_sub_sq, norm_mul, mul_assoc]
  apply (mul_le_mul h2 h1 (by positivity) (by have := Real.log_nonneg (by linarith : (1:ℝ) ≤ X); positivity)).trans
  exact le_of_eq (by ring)

lemma peak_at (C : ℝ) (hc : 0 < C) (h : Major C) (X q a : ℕ)
    (hx : 60 ≤ X) (ha : 0 < a) (haq : a < q) (hcop : a.Coprime q)
    (hlarge : (Real.log X)^20 < (q:ℝ)) (hQ : (4000 * (q:ℝ)^2)^5 ≤ X)
    (A : ℝ) (hA : 0 < A) (hz : (M q a)^2 = (A:ℂ))
    (hb : C*q*Real.sqrt X*(3*Real.log X)^2 * (1+q:ℝ) * (Real.log X+1) ≤ A * X / 1000) :
    A * X / 5 * ((B X).card:ℝ)^3 ≤ (W X (G X) (a/(q:ℝ))).re := by
  apply peak X hx _ A hA (M q a) hz _ (goodG X)
  intro x hi
  have qp := ha.trans haq
  have hq : (1:ℝ) ≤ q := by exact_mod_cast qp
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  by_cases hv : x ∈ V X
  · rw [G, Set.indicator_of_mem hv]
    have hqx : q ≤ X := by
      have hq2 : (q:ℝ) ≤ 4000*(q:ℝ)^2 := by nlinarith
      exact_mod_cast hq2.trans ((le_self_pow₀ (hq.trans hq2) (by decide : 5 ≠ 0)).trans hQ)
    exact (weighted C hc h X q a hx ha haq hcop hqx x hi).trans
      ((mul_le_mul_of_nonneg_right hb (sq_nonneg (X:ℝ))).trans_eq (by ring))
  rw [G, Set.indicator_of_notMem hv, zero_sub, norm_neg, mul_pow, hz, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  let t := x - a/(q:ℝ)
  have ht : 1000 * (q:ℝ) / X < |t| :=
    lt_of_not_ge (fun ht => hv (inside X a q hx qp hcop hlarge hQ x hi ht))
  have hk : ‖K X t‖ ≤ X / (1000:ℝ) := by
    have h' : ‖K X t‖ * (1000 * (q:ℝ) / X) ≤ q :=
      (mul_le_mul_of_nonneg_left ht.le (norm_nonneg _)).trans (Kdist X a q ha haq x hi)
    field_simp at h'
    linarith
  change A * ‖D X t‖^2 * ‖K X t‖ ≤ _
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (D_le X t) 2) hA.le)
    hk (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

lemma majorM (q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    M q a = (ArithmeticFunction.moebius q : ℂ) / (q.totient:ℂ) := by
  unfold M units phase E
  rw [← A_ramanujan_range q a hq ha]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  congr 2
  ring_nf

lemma squares (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p+2).Coprime (2*p) ∧
    M p 1 ^ 2 = ((1 / ((p:ℝ)-1)^2:ℝ):ℂ) ∧
    M (2*p) (p+2) ^ 2 = ((1 / ((p:ℝ)-1)^2:ℝ):ℂ) := by
  have h2 := (hp.odd_of_ne_two (by omega)).coprime_two_left
  have hcop : (p+2).Coprime (2*p) :=
    Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_add_self_left.mpr h2.symm,
      Nat.coprime_self_add_left.mpr h2⟩
  refine ⟨hcop, ?_, ?_⟩
  · rw [majorM p 1 hp.pos (by simp), Nat.totient_prime hp, ArithmeticFunction.moebius_apply_prime hp]
    norm_num [Nat.cast_sub hp.one_le, div_pow]
  · rw [majorM _ _ (by positivity) hcop, Nat.totient_mul h2, Nat.totient_prime hp,
      Nat.totient_prime Nat.prime_two, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h2,
      ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num [Nat.cast_sub hp.one_le, div_pow]


lemma log_growth (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, c * Real.log X ^ n ≤ Real.sqrt X := by
  have H := (isLittleO_log_rpow_rpow_atTop (n:ℝ) (by norm_num : (0:ℝ)<1/2)).bound
    (by positivity : 0 < 1/c)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually H,
    eventually_ge_atTop 1] with X h hx
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  simp only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (pow_nonneg hl n)] at h
  rw [mul_comm, ← le_div_iff₀ hc]
  simpa only [div_mul_eq_mul_div, one_mul] using h

lemma budget (X : ℕ) (C p q : ℝ) (hc : 0 < C)
    (hl : 4 ≤ Real.log X) (hp : 1 < p) (hq : 1 ≤ q)
    (hpx : p ≤ 4 * Real.log X ^20) (hqx : q ≤ 4 * Real.log X ^20)
    (h : (9216000*C) * Real.log X^83 ≤ Real.sqrt X) :
    C*q*Real.sqrt X*(3*Real.log X)^2 * (1+q) * (Real.log X+1) ≤
      (1 / (p-1)^2) * X / 1000 := by
  let L := Real.log X
  have hl1 : 1 ≤ L := by dsimp [L]; linarith
  have hl0 : 0 ≤ L := by linarith
  have hp0 : 0 < p-1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  have h1 : 1+q ≤ 2 * (4 * L ^ 20) := by dsimp [L]; linarith
  have h2 : L+1 ≤ 2*L := by linarith
  have h3 : p-1 ≤ 4*L^20 := by dsimp [L]; linarith
  have hb : C*q*Real.sqrt X*(3*L)^2*(1+q)*(L+1) * 1000 * (p-1)^2 ≤ X := by
    calc
      _ ≤ C*(4*L^20)*Real.sqrt X*(3*L)^2*(2*(4*L^20))*(2*L) * 1000 * (4*L^20)^2 := by
        gcongr
      _ = (9216000*C * L^83) * Real.sqrt X := by ring
      _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by positivity)
  rw [le_div_iff₀ (by norm_num), div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  exact hb

lemma oneX (X : ℕ) (C : ℝ) (hc : 0 < C) (h : Major C)
    (hx : 60 ≤ X) (hl : 4 ≤ Real.log X)
    (hgeo : (64000:ℝ)^5 * (Real.log X)^200 ≤ Real.sqrt X)
    (herr : 9216000*C * (Real.log X)^83 ≤ Real.sqrt X) :
    1/640000 * (X:ℝ)^3 ≤ Real.log X^80 * ∑ n ∈ T X, ‖coef (V X) (fun x => S X x^2) n‖^2 := by
  let P := (Real.log X)^20
  have hP : 4 ≤ P := hl.trans (le_self_pow₀ (by linarith) (by decide : 20 ≠ 0))
  have hfloor : 4 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa using hP)
  obtain ⟨p,hp,hlp,hup⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊P⌋₊ (by omega)
  have hlo : P < (p:ℝ) := Nat.floor_lt (by linarith) |>.mp hlp
  have hhi : (p:ℝ) ≤ 2 * P := by
    exact (show (p:ℝ) ≤ 2 * (⌊P⌋₊:ℝ) by exact_mod_cast hup).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
  have hp3 : 3 ≤ p := by omega
  have hp1 : 1 < (p:ℝ) := by linarith
  have hp0 : 0 < (p:ℝ)-1 := by linarith
  let A := 1 / ((p:ℝ)-1)^2
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨hcop,h1,h2⟩ := squares p hp hp3
  have hpeak (a q : ℕ) (ha : 0 < a) (haq : a < q) (hcq : a.Coprime q)
      (hq : P < (q:ℝ)) (hq' : (q:ℝ) ≤ 4*P) (hz : M q a ^ 2 = (A:ℂ)) :
      A * X / 5 * ((B X).card:ℝ)^3 ≤ (W X (G X) (a/(q:ℝ))).re := by
    have hg : (4000 * (q:ℝ)^2)^5 ≤ X := by
      calc
        _ ≤ (4000 * (4*P)^2)^5 := by gcongr
        _ = (64000:ℝ)^5 * (Real.log X)^200 := by unfold P; ring
        _ ≤ _ := hgeo.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ X by omega))))
    exact peak_at C hc h X q a hx ha haq hcq hq hg A hA hz
      (budget X C p q hc hl hp1 (by linarith) (by change (p:ℝ) ≤ 4 * P; linarith) hq' herr)
  have hp2 : (0:ℝ) < p := by linarith
  have hpeaks : ∀ t ∈ ({1/(p:ℝ),1/(p:ℝ)+1/2}:Finset ℝ),
      A * X / 5 * ((B X).card:ℝ)^3 ≤ (W X (G X) t).re := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl|rfl
    · simpa only [Nat.cast_one] using hpeak 1 p (by decide) (by omega) (by simp) hlo (by linarith) h1
    · rw [show 1/(p:ℝ)+1/2 = ((p+2:ℕ):ℝ)/((2*p:ℕ):ℝ) by push_cast; field_simp;ring]
      exact hpeak (p+2) (2*p) (by omega) (by omega) hcop
        (by push_cast; linarith) (by push_cast; linarith) h2
  have he := energy X hx A hA (G X) (goodG X) _ hpeaks
  simp_rw [coefG] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Real.log X ^ 80))
  have h4 : ((p:ℝ)-1)^4 ≤ 256 * (Real.log X)^80 := by
    calc
      _ ≤ (4 * P)^4 := by gcongr; linarith
      _ = _ := by unfold P; ring
  have hm : 1 ≤ 256 * (Real.log X)^80 * A^2 := by
    unfold A
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, ← pow_mul, one_le_div (by positivity)]
    exact h4
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (X:ℝ)^3 by positivity)]

end
end MiddleArc

open MiddleArc Filter

theorem Conjectures.Goldbach.RedGrhMiddleArcEnergyFloor : (by
  classical
  exact
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let S := fun (t : ℕ) (x : ℝ) => ∑ j ∈ Finset.Icc 1 t,
      (ArithmeticFunction.vonMangoldt j : ℂ)*e (j*x)
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let U := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ a q : ℕ,
        0 < q ∧ a ≤ q ∧ a.Coprime q ∧ X^2 ≤ q^5 ∧ q^5 ≤ X^3 ∧
        |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2}

      let L := Real.log X
      let M := {x : ℝ | ∃ a q : ℕ, 0 < q ∧ a ≤ q ∧ a.Coprime q ∧
        (q:ℝ) ≤ L^20 ∧ |x-(a:ℝ)/q| ≤ L^20/X}
      let V := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ x ∉ U ∧ x ∉ M}
      c*(X:ℝ)^3 ≤ L^80 *
        ∑ n ∈ (Finset.Ioc (X/2) X).filter Even,
          ‖∫ x in V, (S X x)^2 * e (-(n:ℝ)*x)‖^2) := by
  intro hgrh
  obtain ⟨C,hc,h⟩ := Conjectures.Goldbach.GrhWindowsMajorPhase hgrh
  have hm : Major C := h
  have H : ∀ᶠ X : ℕ in atTop, 60 ≤ X ∧ 4 ≤ Real.log X ∧
      (64000:ℝ)^5 * (Real.log X)^200 ≤ Real.sqrt X ∧
      9216000*C * (Real.log X)^83 ≤ Real.sqrt X := by
    exact (eventually_ge_atTop 60).and
      (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 4)).and ((log_growth 200 (64000^5) (by positivity)).and
          (log_growth 83 (9216000*C) (by positivity))))
  obtain ⟨N,hN⟩ := eventually_atTop.1 H
  refine ⟨1/640000, by norm_num, N, ?_⟩
  intro X hX
  obtain ⟨hx,hl,hg,he⟩ := hN X hX
  exact oneX X C hc hm hx hl hg he
