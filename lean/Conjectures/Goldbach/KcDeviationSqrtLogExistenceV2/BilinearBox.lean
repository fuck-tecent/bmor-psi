import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.BilinearSpacing
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.BilinearCutoff

open Finset OAI.Problem337
open scoped ArithmeticFunction

namespace KcSqrtLogBilinear

private theorem in_band (d s L : ℕ) (I : Finset ℕ) (hI : I ⊆ Icc 1 L)
    (z : TuplePair (↥I) s) :
    frequency (fun i : I => ((i.val^d : ℕ) : ℤ)) z ∈
      Ico (-((s*L^d : ℕ) : ℤ)) (-((s*L^d : ℕ) : ℤ) + (2*(s*L^d)+1 : ℕ)) := by
  let sc := fun x : Fin s → ↥I => ∑ i, (((x i : ℕ)^d : ℕ) : ℤ)
  have h (x : Fin s → ↥I) : 0 ≤ sc x ∧ sc x ≤ ((s*L^d : ℕ) : ℤ) := by
    refine ⟨sum_nonneg fun _ _ => by positivity, ?_⟩
    have : sc x ≤ ∑ _i : Fin s, ((L^d : ℕ) : ℤ) :=
      sum_le_sum fun i _ => by
        exact_mod_cast Nat.pow_le_pow_left (mem_Icc.mp (hI (x i).2)).2 d
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] using this
  have h1 := h z.1
  have h2 := h z.2
  change sc z.1 - sc z.2 ∈ _
  rw [mem_Ico]
  push_cast
  push_cast at h1 h2
  omega

noncomputable def rectangleBudget (d s M K q : ℕ) (A B : ℝ) : ℝ :=
  ((M : ℝ)^(2*s-1))^(2*s) *
    (((K : ℝ)^(2*s))^(2*s-1) *
      (A*(B*((2*((2*(s*M^d)+1 : ℕ) : ℝ)/q+1)*
        (2*((2*(s*K^d)+1 : ℕ) : ℝ)+4*(q : ℝ)*(1+Real.log (2*(q : ℝ))))))))

theorem power_rectangle (d s M K q : ℕ) (hs : 1 ≤ s) (hq : 0 < q)
    (I J : Finset ℕ) (hI : I ⊆ Icc 1 M) (hJ : J ⊆ Icc 1 K)
    (θ : ℝ) (r : ℤ) (hc : IsCoprime r (q : ℤ)) (hθ : |θ-(r : ℝ)/q| ≤ 1/(q : ℝ)^2)
    (A B : ℝ) (ha0 : 0 ≤ A) (hb0 : 0 ≤ B)
    (hA : ∀ u : ℤ, (((univ : Finset (TuplePair (↥J) s)).filter
      (fun z => frequency (fun n : J => ((n.val^d : ℕ) : ℤ)) z = u)).card : ℝ) ≤ A)
    (hB : ∀ u : ℤ, (((univ : Finset (TuplePair (↥I) s)).filter
      (fun z => frequency (fun n : I => ((n.val^d : ℕ) : ℤ)) z = u)).card : ℝ) ≤ B)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ I, ‖a m‖ ≤ 1) (hb : ∀ n ∈ J, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ I, a m * ∑ n ∈ J, b n * monomial d θ (m*n)‖^((2*s)*(2*s)) ≤
      rectangleBudget d s M K q A B := by
  classical
  let t := 2*s
  obtain h := rectangle_moment (fun i : I => ((i.val^d : ℕ) : ℤ))
    (fun i : J => ((i.val^d : ℕ) : ℤ))
    (fun i => a i.val) (fun i => b i.val)
    (fun i => ha _ i.2) (fun i => hb _ i.2)
    s s hs hs θ _ _ (in_band d s K J hJ) (in_band d s M I hI) A B ha0
    (fun u _ => hA u) (fun u _ => hB u)
  have heq : (∑ m : I, a m.val * ∑ n : J, b n.val * HyperbolaCorrelation.phase
      ((θ*((((m.val^d : ℕ) : ℤ) : ℝ)))*((((n.val^d : ℕ) : ℤ) : ℝ)))) =
      ∑ m ∈ I, a m * ∑ n ∈ J, b n * monomial d θ (m*n) := by
    have each (m n : ℕ) : HyperbolaCorrelation.phase
        ((θ*((((m^d : ℕ) : ℤ) : ℝ)))*((((n^d : ℕ) : ℤ) : ℝ))) = monomial d θ (m*n) := by
      unfold monomial
      congr 1
      push_cast
      ring
    simp_rw [each]
    have hj (m : ℕ) : (∑ n : J, b n.val * monomial d θ (m*n.val)) =
        ∑ n ∈ J, b n * monomial d θ (m*n) :=
      Finset.sum_coe_sort J (fun n : ℕ => b n * monomial d θ (m*n))
    simp_rw [hj]
    exact Finset.sum_coe_sort I (fun m : ℕ => a m * ∑ n ∈ J, b n * monomial d θ (m*n))
  rw [heq] at h
  refine h.trans ?_
  have hi : (Fintype.card (↥I) : ℝ) ≤ M := by
    rw [Fintype.card_coe]
    exact_mod_cast (card_le_card hI).trans_eq (by simp)
  have hj : (Fintype.card (TuplePair (↥J) s) : ℝ) ≤ (K : ℝ)^t := by
    have hcard : J.card ≤ K := (card_le_card hJ).trans_eq (by simp)
    dsimp [TuplePair,t]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
      Nat.cast_mul,Nat.cast_pow,two_mul,pow_add]
    gcongr
  have hgrid := linear_grid θ r q hq hc hθ (-((s*K^d : ℕ) : ℤ))
    (-((s*M^d : ℕ) : ℤ)) (2*(s*K^d)+1) (2*(s*M^d)+1)
  have hg0 : 0 ≤ (2*((2*(s*M^d)+1 : ℕ) : ℝ)/q+1)*
        (2*((2*(s*K^d)+1 : ℕ) : ℝ)+4*(q : ℝ)*(1+Real.log (2*(q : ℝ)))) :=
    (sum_nonneg fun _ _ => norm_nonneg _).trans hgrid
  unfold rectangleBudget
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hi _) _)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hj _)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrid hb0) ha0)
      (mul_nonneg ha0 (mul_nonneg hb0 (sum_nonneg fun _ _ => norm_nonneg _))) (by positivity))
    (by positivity) (by positivity)

private theorem weighted_rectangle {I J : Finset ℕ} {Z : ℕ → ℕ → ℂ} {B A D : ℝ}
    (hA : 0 < A) (hD : 0 < D)
    (H : ∀ a b : ℕ → ℂ, (∀ m ∈ I, ‖a m‖ ≤ 1) → (∀ n ∈ J, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ I, a m * ∑ n ∈ J,b n*Z m n‖ ≤ B)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ I, ‖a m‖ ≤ A) (hb : ∀ n ∈ J, ‖b n‖ ≤ D) :
    ‖∑ m ∈ I, a m * ∑ n ∈ J, b n * Z m n‖ ≤ A*D*B := by
  let a' := fun m => a m / (A : ℂ)
  let b' := fun n => b n / (D : ℂ)
  have h := H a' b' (fun m hm => by
    dsimp only [a']
    rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA]
    exact (div_le_one hA).2 (ha m hm)) (fun n hn => by
    dsimp only [b']
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]
    exact (div_le_one hD).2 (hb n hn))
  have A0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have D0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have eqn : ((A : ℂ)*(D : ℂ))*(∑ m ∈ I,a' m * ∑ n ∈ J,b' n * Z m n) =
      ∑ m ∈ I,a m * ∑ n ∈ J,b n * Z m n := by
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    dsimp only [a',b']
    field_simp
  rw [← eqn, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hA,abs_of_pos hD]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hA.le hD.le)

theorem vaughan_block (N U V j d : ℕ) (θ A D B : ℝ)
    (hA : 0 < A) (hD : 0 < D) (hB : 0 ≤ B)
    (hcoef : ∀ m ∈ VaughanDyadic.shell U N j, |Vaughan.typeIICoefficient U m| ≤ A)
    (hlog : Real.log N ≤ D)
    (hrect : ∀ a b : ℕ → ℂ,
      (∀ m ∈ VaughanDyadic.shell U N j, ‖a m‖ ≤ 1) →
      (∀ n ∈ Ioc V (N / 2^j), ‖b n‖ ≤ 1) →
      ‖∑ m ∈ VaughanDyadic.shell U N j, a m *
        ∑ n ∈ Ioc V (N/2^j), b n * monomial d θ (m*n)‖ ≤ B) :
    ‖Vaughan.typeIIBlock N U V j (monomial d θ)‖ ≤
      (3+2*Real.log ((N/2^j+1 : ℕ) : ℝ))*(A*D*B) := by
  let I := VaughanDyadic.shell U N j
  let K := N / 2^j
  let J := Ioc V K
  let T := fun m : ℕ => min K (N/m) + 1
  let a := fun m : ℕ => (Vaughan.typeIICoefficient U m : ℂ)
  let b := fun n : ℕ => (Λ n : ℂ)
  let Z := fun m n : ℕ => a m * (b n * monomial d θ (m*n))
  have eqn : Vaughan.typeIIBlock N U V j (monomial d θ) =
      ∑ m ∈ I, ∑ n ∈ J, if n<T m then Z m n else 0 := by
    unfold Vaughan.typeIIBlock VaughanDyadic.block
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    have hmpos : 0 < m := (Nat.zero_le U).trans_lt (VaughanDyadic.mem_shell.mp hm).1
    have hnK : n ≤ K := (mem_Ioc.mp hn).2
    have hiff : n < T m ↔ m*n ≤ N := by
      simp only [T,Nat.lt_succ_iff,le_min_iff,hnK,true_and,Nat.le_div_iff_mul_le hmpos,mul_comm n m]
    simp only [hiff,Z,a,b,mul_assoc]
  rw [eqn]
  apply KcSqrtLogCutoff.cutoff_le_rectangles (q:=K+1) I J
    (fun n hn => Nat.lt_succ_of_le (mem_Ioc.mp hn).2) T
    (fun m _ => Nat.succ_le_succ (min_le_left _ _)) Z (A*D*B) (by positivity)
  intro c e hc he
  have h := weighted_rectangle (Z:=fun m n => monomial d θ (m*n)) hA hD hrect
    (fun m => c m*a m) (fun n => e n*b n) (fun m hm => by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hc m hm)).trans ?_
      simpa only [a,Complex.norm_real, Real.norm_eq_abs] using hcoef m hm)
    (fun n hn => by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (he n hn)).trans ?_
      dsimp only [b]
      rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log
        (by exact_mod_cast (Nat.zero_le V).trans_lt (mem_Ioc.mp hn).1)
        (by exact_mod_cast (mem_Ioc.mp hn).2.trans (Nat.div_le_self N (2^j)))).trans hlog))
  convert h using 2
  simp only [Finset.mul_sum,Z]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  ring

end KcSqrtLogBilinear
