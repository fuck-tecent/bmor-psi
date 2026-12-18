import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart1
import Mathlib
import Conjectures.Goldbach.FqMonicThreeIrreducibles.JetSupportPart2
import Conjectures.Goldbach.FqMonicThreeIrreducibles.ClosingGeometryPart2

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFRoughTools in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFPrimeFormula

/-!
Prime polynomial formula and removal of powers, with a uniform
error for any complex weight of modulus at most one.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.TracePolynomial

def primes (n : ℕ) : Finset Poly := (monics n).filter Irreducible

theorem mem_primes {n : ℕ} {P : Poly} :
    P ∈ primes n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = n := by
  rw [primes,mem_filter,mem_monics]
  tauto

theorem monicDegree_eq (n : ℕ) : monicDegreePolys (𝓚) n = monics n := by
  ext P
  exact (mem_monicDegreePolys_iff _ _ P).trans mem_monics.symm

def von (f : Poly) := polyMangoldt (𝓚) f

theorem von_irred {f : Poly} (hm : f.Monic) (hi : Irreducible f) : von f = f.natDegree :=
  polyMangoldt_eq_natDegree_of_irreducible hm hi

theorem von_total (n : ℕ) (hn : 0 < n) : ∑ f ∈ monics n, von f = 𝓺^n := by
  simpa only [von,monicDegree_eq,Nat.card_eq_fintype_card,order_card] using
    monic_mangoldt_mass (𝓚) n hn

theorem von_powers (n : ℕ) (hn : 0 < n) :
    ∑ f ∈ (monics n).filter (fun f => ¬Irreducible f), von f < 2 * 𝓺^(n/2) := by
  simpa only [von,monicDegree_eq,Nat.card_eq_fintype_card,order_card] using
    properPower_mass_lt_two (𝓚) n hn

theorem prime_formula (n : ℕ) (hn : 0 < n) :
    n * (primes n).card ≤ 𝓺^n ∧ 𝓺^n < n * (primes n).card + 2*𝓺^(n/2) := by
  have h : ∑ f ∈ primes n, von f = n * (primes n).card := by
    rw [sum_congr rfl (g := fun _ => n) (fun P hp => ?_),sum_const,smul_eq_mul,mul_comm]
    obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
    exact (von_irred hm hi).trans hd
  unfold primes at h
  have he := sum_filter_add_sum_filter_not (monics n) Irreducible von
  rw [von_total n hn,h] at he
  unfold primes
  have ht := von_powers n hn
  omega

theorem power_cost (n : ℕ) (hn : 0 < n) (w : Poly → ℂ) (hw : ∀ f, ‖w f‖ ≤ 1) :
    ‖(∑ f ∈ monics n, (von f : ℂ)*w f) - n * ∑ f ∈ primes n, w f‖ ≤
      2 * (𝓺:ℝ)^(n/2) := by
  let W (P : Poly) : ℂ := (von P : ℂ) * w P
  have h : ∑ f ∈ primes n, W f = n * ∑ f ∈ primes n, w f := by
    rw [mul_sum]
    refine sum_congr rfl fun P hp => ?_
    obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
    unfold W
    rw [von_irred hm hi,hd]
  unfold primes at h
  have he := sum_filter_add_sum_filter_not (monics n) Irreducible W
  rw [h] at he
  change ‖(∑ f ∈ monics n, W f) - n * ∑ f ∈ (monics n).filter Irreducible, w f‖ ≤ _
  rw [← he,add_sub_cancel_left]
  refine le_trans (norm_sum_le _ _) ?_
  have hc : (∑ f ∈ (monics n).filter (fun f => ¬Irreducible f), (von f:ℝ)) ≤
      2 * (𝓺:ℝ)^(n/2) := by exact_mod_cast (von_powers n hn).le
  apply le_trans _ hc
  exact sum_le_sum fun f _ => by
    unfold W
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (hw f)

end
end OddGoldbach

end FFPrimeFormula

section CriticalNorm

/-!
# 线性因子乘积的二次特征

为有限域上的完全和构造多项式余类角色。模数是线性因子的无重乘积，
各根处的值相乘后施加二次特征。非主性由插值直接检验，避开余类环的一般分解。
-/

open Polynomial Finset FqMonicThree.Jet
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {K : Type} [Field K]

/-- 把给定的根集组成首一模数。 -/
def splitModulus (S : Finset K) : K[X] := ∏ a ∈ S, (X - C a)

/-- 每个因子首一，故模数亦首一。 -/
theorem splitModulus_monic (S : Finset K) : (splitModulus S).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- 互异根个数就是模数的次数。 -/
theorem splitModulus_degree (S : Finset K) : (splitModulus S).natDegree = S.card := by
  rw [splitModulus, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

/-- 在根集中的任意点代入，模数为零。 -/
theorem splitModulus_root (S : Finset K) (a : K) (ha : a ∈ S) :
    eval a (splitModulus S) = 0 := by
  rw [splitModulus, eval_prod]
  exact prod_eq_zero ha (by simp)

/-- 互素条件逐根判定。这个判据保证角色在零处的延拓正确。 -/
theorem coprime_splitModulus (S : Finset K) (f : K[X]) :
    IsCoprime f (splitModulus S) ↔ ∀ a ∈ S, eval a f ≠ 0 := by
  rw [splitModulus, IsCoprime.prod_right_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [isCoprime_comm, (irreducible_X_sub_C a).coprime_iff_not_dvd, dvd_iff_isRoot,
    IsRoot.def]

/-- 各根上的求值都能通过余类环，乘积定义乘法同态。 -/
def evalNorm (S : Finset K) : AdjoinRoot (splitModulus S) →* K :=
  ∏ a : S, (AdjoinRoot.lift (RingHom.id K) a.val (show
    eval₂ (RingHom.id K) a.val (splitModulus S) = 0 by
      rw [eval₂_id, splitModulus_root S a.val a.property])).toMonoidHom

/-- 在多项式代表元上，乘法同态取各根处的值的乘积。 -/
theorem evalNorm_mk (S : Finset K) (f : K[X]) :
    evalNorm S (AdjoinRoot.mk _ f) = ∏ a ∈ S, eval a f := by
  rw [evalNorm, MonoidHom.finsetProd_apply, ← S.prod_attach]
  rw [attach_eq_univ]
  apply prod_congr rfl
  intro a _
  have ha : eval₂ (RingHom.id K) a.val (splitModulus S) = 0 := by
    rw [eval₂_id, splitModulus_root S a.val a.property]
  exact (AdjoinRoot.lift_mk ha f).trans eval₂_id

variable [Fintype K] [DecidableEq K]

/-- 对剩余类的范数取二次特征，作为 Hayes 角色的有限处部分。 -/
def splitChar (S : Finset K) :
    ((AdjoinRoot (splitModulus S))ˣ × unitsAt K 0) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
    ((quadraticChar K).toUnitHom.comp
      ((Units.map (evalNorm S)).comp (MonoidHom.fst _ _)))

/-- 角色在可逆剩余类上的值不依赖无穷处坐标。 -/
theorem splitChar_eval (S : Finset K) (f : K[X]) (h : IsCoprime f (splitModulus S))
    (u : unitsAt K 0) :
    (splitChar S (residueUnit K f _ h, u) : ℂ) =
      (quadraticChar K (∏ a ∈ S, eval a f) : ℂ) := by
  change (↑(quadraticChar K (evalNorm S (residueUnit K f _ h))) : ℂ) = _
  rw [residueUnit_val, evalNorm_mk]

/-- 插值只在一个根处指定非平方值，从而得到值为负一的单位。 -/
theorem splitChar_ne_one (S : Finset K) (hS : S.Nonempty) (hc : ringChar K ≠ 2) :
    splitChar S ≠ 1 := by
  obtain ⟨a,ha⟩ := hS
  obtain ⟨b,hb⟩ := quadraticChar_exists_neg_one (F := K) hc
  have hb0 : b ≠ 0 := by
    intro he
    subst b
    rw [quadraticChar_zero] at hb
    norm_num at hb
  let y : K → K := fun x => if x = a then b else 1
  let f := Lagrange.interpolate S id y
  have hf (x : K) (hx : x ∈ S) : eval x f = y x :=
    Lagrange.eval_interpolate_at_node y (Set.injOn_id _) hx
  have hcop : IsCoprime f (splitModulus S) := by
    apply (coprime_splitModulus S f).2
    intro x hx
    rw [hf x hx]
    unfold y
    split <;> simp [hb0]
  have prod : (∏ x ∈ S, eval x f) = b := by
    rw [prod_congr rfl hf, show (∏ x ∈ S, y x) = b by
      simpa only [ite_eq_left ha] using prod_ite_eq' S a (fun _ => b)]
  -- 无穷处取单位元。若角色平凡，则刚才构造的值也必须为一。
  intro he
  have h := splitChar_eval S f hcop 1
  rw [prod, hb, he] at h
  norm_num at h

end

end OddGoldbach.Critical

end CriticalNorm

section CriticalWeil

/-!
# 用 Hayes 角色的平方根界证明完全线性特征和估计

在余类环上采用各个线性因子的二次特征乘积。在次数一的闭点上，
多项式 Λ 权都等于一。由已核验的混合角色平方根估计可直接得到
所需的常数，域也可取任意三元有限扩张。
-/

open Polynomial Finset FqMonicThree.Jet FqMonicThree.TrueL
open FqMonicThree.RayApprox FqMonicThree.Twist
open scoped Classical

namespace OddGoldbach

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- 将一般有限域的几何行见证接至混合 Hayes 角色的 Λ 权估计。 -/
theorem mixed_root_bound (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    HasMixedRootBound K := by
  obtain ⟨p,hp,e,hprime,hq⟩ := FiniteField.card' K
  let : Fact p.Prime := ⟨hprime⟩
  let : CharP K p := hp
  let Ω := algebraicClosure K (AlgebraicClosure (RatFunc K))
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  apply hasMixedRootBound_of_fixed_plane_rows (K := K) (Ω := Ω) p
  intro g hg l j hj _ a
  exact GoldbachDesk.Hayes.actualFieldClassRows K p e hq g hg l j hj a

namespace Critical

/-- 一次素多项式 X−x 的权值，含 x 属于根集而权值为零的情形。 -/
theorem rayWeight_linear (S : Finset K) (x : K) :
    rayWeight K (splitModulus S) 0 (splitChar S) (X - C x) =
      (quadraticChar K (∏ a ∈ S, (a - x)) : ℂ) := by
  unfold rayWeight
  split
  · rename_i h
    simp only [mixedRayAt, splitChar_eval, eval_sub, eval_X, eval_C]
  · rename_i h
    have hx : ∃ a ∈ S, eval a (X - C x) = 0 := by
      have hn : ¬ IsCoprime (X - C x) (splitModulus S) :=
        fun hc => h ⟨monic_X_sub_C x, hc⟩
      rw [coprime_splitModulus] at hn
      push Not at hn
      exact hn
    obtain ⟨a,ha,he⟩ := hx
    have hp : (∏ b ∈ S, (b - x)) = 0 := prod_eq_zero ha (by simpa using he)
    rw [hp, quadraticChar_zero, Int.cast_zero]

/-- 以根 a 减去求和变量 x 为方向的完全和。 -/
theorem weil_reverse (S : Finset K) (hS : S.Nonempty) (hc : ringChar K ≠ 2) :
    ‖∑ x : K, (quadraticChar K (∏ a ∈ S, (a - x)) : ℂ)‖ ≤
      ((S.card - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card K) := by
  -- 只需要基域上的一次闭点，因此最小多项式及其次数均能显式化简。
  have h := mixed_root_bound K _ (splitModulus_monic S) 0 1 (by decide)
    (splitChar S) (splitChar_ne_one S hS hc)
  have hsum := mixedLambda_eq_closedPoints K (splitModulus S) 0 (splitChar S) K
  simp only [Module.finrank_self, minpoly.eq_X_sub_C', natDegree_X_sub_C, Nat.div_one,
    pow_one, rayWeight_linear] at hsum
  rw [hsum, splitModulus_degree, Nat.add_zero, pow_one] at h
  exact h

/-- 在二次特征中乘一个非零常数不改变和的绝对值。 -/
theorem norm_sum_quadratic_scale (c : K) (hc : c ≠ 0) (f : K → K) :
    ‖∑ x : K, (quadraticChar K (c * f x) : ℂ)‖ =
      ‖∑ x : K, (quadraticChar K (f x) : ℂ)‖ := by
  simp only [map_mul, Int.cast_mul, ← mul_sum, norm_mul]
  rcases quadraticChar_dichotomy hc with h | h <;> simp [h]

end Critical

open Critical

/-- 互异一次因子的完全二次特征和。常数为因子数减一。 -/
theorem weil_linear (hc : ringChar K ≠ 2) (S : Finset K) (hS : S.Nonempty) :
    ‖∑ x : K, (quadraticChar K (∏ a ∈ S, (x - a)) : ℂ)‖ ≤
      ((S.card - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card K) := by
  have hp (x : K) :
      (∏ a ∈ S, (x - a)) = (-1 : K) ^ S.card * ∏ a ∈ S, (a - x) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun a _ => by ring
  simp only [hp]
  rw [norm_sum_quadratic_scale _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (fun x => ∏ a ∈ S, (a - x))]
  exact weil_reverse S hS hc

/-- 非零斜率、互异根的多个仿射因子的完全和。先提取斜率的乘积。 -/
theorem weil_affine (hc : ringChar K ≠ 2) {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (a b : ι → K) (ha : ∀ i ∈ I, a i ≠ 0)
    (hinj : Set.InjOn (fun i => -b i / a i) ↑I) :
    ‖∑ x : K, (quadraticChar K (∏ i ∈ I, (a i * x + b i)) : ℂ)‖ ≤
      ((I.card - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card K) := by
  let r := fun i => -b i / a i
  have he (x : K) : (∏ i ∈ I, (a i * x + b i)) =
      (∏ i ∈ I, a i) * ∏ y ∈ I.image r, (x - y) := by
    rw [prod_image hinj, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have h := ha i hi
    field_simp
    ring
  simp only [he]
  rw [norm_sum_quadratic_scale _ (prod_ne_zero_iff.mpr ha)
    (fun x => ∏ y ∈ I.image r, (x - y))]
  have h := weil_linear hc (I.image r) (hI.image r)
  rw [card_image_of_injOn hinj] at h
  exact h

end

end OddGoldbach

end CriticalWeil

section FFHayes

/-!
Hayes prime sums over the ternary field. We use the verified
FqMonicThree mixed character bound for Mangoldt weights, with
an explicit cost to remove all proper powers. The finite modulus
may have repeated factors. The infinite component is unrestricted.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet FqMonicThree.TrueL FqMonicThree.RayApprox

abbrev Hayes (g : Poly) (l : ℕ) := (AdjoinRoot g)ˣ × unitsAt (𝓚) l
abbrev HayesChar (g : Poly) (l : ℕ) := Hayes g l →* ℂˣ

def ray {g : Poly} {l : ℕ} (χ : HayesChar g l) (f : Poly) : ℂ :=
  rayWeight (𝓚) g l χ f

theorem ray_bounded {g : Poly} (hg : g.Monic) {l : ℕ} (χ : HayesChar g l) (f : Poly) :
    ‖ray χ f‖ ≤ 1 := by
  let _ := residueUnitsFintype g hg
  unfold ray rayWeight
  split
  · exact (norm_eval_character _ _).le
  · norm_num

theorem ray_mul {g f h : Poly} {l : ℕ} (χ : HayesChar g l) (hf : f.Monic) (hh : h.Monic) :
    ray χ (f*h) = ray χ f * ray χ h := rayWeight_mul _ _ _ _ hf hh

theorem ray_one {g : Poly} {l : ℕ} (χ : HayesChar g l) : ray χ 1 = 1 :=
  rayWeight_one _ _ _ _

theorem ray_trivial {g f : Poly} {l : ℕ} (hf : f.Monic) :
    ray (1 : HayesChar g l) f = if IsCoprime f g then 1 else 0 := by
  simp [ray,rayWeight,hf]

theorem sqhalf (n : ℕ) : (𝓺:ℝ)^(n/2) ≤ Real.sqrt ((𝓺:ℝ)^n) := by
  rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul]
  exact pow_le_pow_right₀ order_gt_one_real.le (by omega)

theorem hayes_lambda {g : Poly} (hg : g.Monic) {l n : ℕ} (hn : 0 < n)
    {χ : HayesChar g l} (hχ : χ ≠ 1) :
    ‖∑ f ∈ monics n, (von f:ℂ) * ray χ f‖ ≤
      ((g.natDegree+l-1:ℕ):ℝ)*Real.sqrt ((𝓺:ℝ)^n) := by
  have h := mixed_root_bound (𝓚) g hg l n hn χ hχ
  rw [mixedLambda_eq_monic,monicDegree_eq,order_card] at h
  exact_mod_cast h

theorem hayes_primes {g : Poly} (hg : g.Monic) {l n : ℕ} (hn : 0 < n)
    {χ : HayesChar g l} (hχ : χ ≠ 1) :
    (n:ℝ)*‖∑ P ∈ primes n, ray χ P‖ ≤
      ((g.natDegree:ℝ)+l+2)*Real.sqrt ((𝓺:ℝ)^n) := by
  let A : ℂ := ∑ f ∈ monics n, (von f:ℂ) * ray χ f
  let B : ℂ := (n:ℂ) * ∑ P ∈ primes n, ray χ P
  have he : ‖A-B‖ ≤ 2 * Real.sqrt ((𝓺:ℝ)^n) :=
    (power_cost n hn _ (ray_bounded hg χ)).trans (by gcongr; exact sqhalf n)
  have hv : ‖A‖ ≤ ((g.natDegree:ℝ)+l) * Real.sqrt ((𝓺:ℝ)^n) := by
    refine (hayes_lambda hg hn hχ).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact_mod_cast Nat.sub_le (g.natDegree+l) 1
  have hB : ‖B‖ ≤ ‖A‖ + ‖A-B‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le A (A-B)
  have ht : ‖B‖ ≤ ((g.natDegree:ℝ)+l+2)*Real.sqrt ((𝓺:ℝ)^n) := by
    linarith only [hB,he,hv]
  simpa only [B,norm_mul,Complex.norm_natCast] using ht

end
end OddGoldbach

end FFHayes

section FFProjection

/-!
A single projection estimate for all quotients of Hayes classes.
The test norm is the unnormalized Euclidean norm. A point test
costs one, and a bounded test on the full quotient costs at most
the square root of its order.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet

variable {G : Type*} [CommGroup G] [Fintype G]

theorem test_bound (a f : G → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (ha : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖rayMoment a χ‖ ≤ E) :
    ‖centered a f‖ ≤ E * Real.sqrt (∑ t : G, ‖f t‖^2) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hs : (Nat.card {χ : G →* ℂˣ // coefficient f χ ≠ 0} : ℝ) ≤ Fintype.card G := by
    have h : Nat.card {χ : G →* ℂˣ // coefficient f χ ≠ 0} ≤ Nat.card (G →* ℂˣ) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ,Nat.card_eq_fintype_card (α := G)] at h
    exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ ≤ _ := centered_sq_le_analytic_energy a f E hE ha
    _ ≤ E^2 * (Fintype.card G:ℝ) * ∑ t : G, ‖f t‖^2 := by gcongr
    _ = _ := by ring

variable {α : Type*} {g : Poly} {l : ℕ}

def onRay (q : Hayes g l →* G) (f : G → ℂ) (P : Poly) : ℂ :=
  if h : P.Monic ∧ IsCoprime P g then f (q (mixedRayAt (𝓚) l g ⟨P,h⟩)) else 0

def bucket (q : Hayes g l →* G) (T : Finset α) (w : α → ℂ) (P : α → Poly) (t : G) : ℂ :=
  ∑ x ∈ T, w x * onRay q (fun u => if u = t then 1 else 0) (P x)

theorem bucket_test (q : Hayes g l →* G) (T : Finset α) (w : α → ℂ) (P : α → Poly)
    (f : G → ℂ) :
    (∑ t : G, bucket q T w P t * f t) = ∑ x ∈ T, w x * onRay q f (P x) := by
  unfold bucket
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [onRay]
  split <;> simp [mul_ite,ite_mul]

theorem bucket_moment (q : Hayes g l →* G) (T : Finset α) (w : α → ℂ) (P : α → Poly)
    (χ : G →* ℂˣ) :
    rayMoment (bucket q T w P) χ = ∑ x ∈ T, w x * ray (χ.comp q) (P x) := by
  unfold rayMoment
  rw [bucket_test q T w P (fun t => (χ t:ℂ))]
  rfl

theorem projection (q : Hayes g l →* G) (hq : Function.Surjective q)
    (T : Finset α) (w : α → ℂ) (P : α → Poly) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ χ : HayesChar g l, χ ≠ 1 → ‖∑ x ∈ T, w x * ray χ (P x)‖ ≤ E)
    (f : G → ℂ) :
    ‖(∑ x ∈ T, w x * onRay q f (P x)) -
      (∑ x ∈ T, w x * ray (1 : HayesChar g l) (P x)) * (∑ t : G, f t) / Fintype.card G‖ ≤
      E * Real.sqrt (∑ t : G, ‖f t‖^2) := by
  have hm (χ : G →* ℂˣ) (hχ : χ ≠ 1) : ‖rayMoment (bucket q T w P) χ‖ ≤ E := by
    rw [bucket_moment]
    apply h
    intro he
    apply hχ
    apply MonoidHom.ext
    intro t
    obtain ⟨u,rfl⟩ := hq t
    exact DFunLike.congr_fun he u
  have he := bucket_moment q T w P 1
  have h1 : (1 : G →* ℂˣ).comp q = 1 := rfl
  rw [h1] at he
  simp only [rayMoment,MonoidHom.one_apply,Units.val_one,mul_one] at he
  have hb := test_bound _ f hE hm
  rw [centered,bucket_test,he] at hb
  exact hb

end
end OddGoldbach

end FFProjection

section FFSlots

/-!
Ordered prime factors of prescribed degrees. The character sum
factors exactly across slots, even for non-reduced moduli.
No identifications by equal-degree permutations are made here.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def slots (D : ι → ℕ) : Finset (ι → Poly) := Fintype.piFinset fun i => primes (D i)

theorem mem_slots {D : ι → ℕ} {x : ι → Poly} :
    x ∈ slots D ↔ ∀ i, (x i).Monic ∧ Irreducible (x i) ∧ (x i).natDegree = D i := by
  simp only [slots,Fintype.mem_piFinset,mem_primes]

def slotProduct (x : ι → Poly) : Poly := ∏ i, x i

theorem slot_degree {D : ι → ℕ} {x : ι → Poly} (hx : x ∈ slots D) :
    monicAt (∑ i, D i) (slotProduct x) := by
  have h (i : ι) (_ : i ∈ univ) : (x i).Monic := (mem_slots.mp hx i).1
  refine ⟨monic_prod_of_monic _ _ h,?_⟩
  rw [slotProduct,natDegree_prod_of_monic _ _ h]
  exact sum_congr rfl fun i _ => (mem_slots.mp hx i).2.2

variable {g : Poly} {l : ℕ}

omit [Fintype ι] in
theorem ray_product (χ : HayesChar g l) (s : Finset ι) (x : ι → Poly)
    (hx : ∀ i ∈ s, (x i).Monic) :
    ray χ (∏ i ∈ s, x i) = ∏ i ∈ s, ray χ (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [ray_one]
  | @insert i s h ih =>
    have hs (j : ι) (hj : j ∈ s) : (x j).Monic := hx j (mem_insert_of_mem hj)
    rw [prod_insert h,prod_insert h,
      ray_mul _ (hx i (mem_insert_self _ _)) (monic_prod_of_monic _ _ hs),ih hs]

theorem slot_factor (χ : HayesChar g l) (D : ι → ℕ) :
    (∑ x ∈ slots D, ray χ (slotProduct x)) = ∏ i, ∑ P ∈ primes (D i), ray χ P := by
  rw [prod_univ_sum (fun i => primes (D i)) (fun _ P => ray χ P)]
  exact sum_congr rfl fun x hx => ray_product χ univ x fun i _ => (mem_slots.mp hx i).1

def slotError (g : Poly) (l : ℕ) (D : ι → ℕ) : ℝ :=
  ((g.natDegree:ℝ)+l+2)^Fintype.card ι * Real.sqrt ((𝓺:ℝ)^(∑ i, D i))

theorem slot_square_root (hg : g.Monic) (D : ι → ℕ) (hd : ∀ i, 0 < D i)
    {χ : HayesChar g l} (hχ : χ ≠ 1) :
    ‖∑ x ∈ slots D, ray χ (slotProduct x)‖ ≤ slotError g l D := by
  rw [slot_factor,norm_prod]
  calc
    _ ≤ ∏ i, (((g.natDegree:ℝ)+l+2) * Real.sqrt ((𝓺:ℝ)^(D i))) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      refine le_trans ?_ (hayes_primes hg (hd i) hχ)
      exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hd i)
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,← Real.sqrt_prod _ (fun _ _ => by positivity),
        prod_pow_eq_pow_sum]
      rfl

variable {G : Type*} [CommGroup G] [Fintype G]

theorem slot_projection (hg : g.Monic) (q : Hayes g l →* G) (hq : Function.Surjective q)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i) (f : G → ℂ) :
    ‖(∑ x ∈ slots D, onRay q f (slotProduct x)) -
      (∑ x ∈ slots D, ray (1 : HayesChar g l) (slotProduct x)) *
        (∑ t : G, f t) / Fintype.card G‖ ≤
      slotError g l D * Real.sqrt (∑ t : G, ‖f t‖^2) := by
  have h (χ : HayesChar g l) (hχ : χ ≠ 1) :
      ‖∑ x ∈ slots D, (1:ℂ) * ray χ (slotProduct x)‖ ≤ slotError g l D := by
    simpa only [one_mul] using slot_square_root hg D hd hχ
  have he : 0 ≤ slotError g l D := by unfold slotError; positivity
  simpa only [one_mul] using projection q hq (slots D) (fun _ => 1) slotProduct he h f

end
end OddGoldbach

end FFSlots

section FFClasses

/-!
Counting prescribed prime products in a single class of a quotient
of the Hayes group. The principal term still counts only unit products.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet FqMonicThree.RayApprox

variable {g : Poly} {l : ℕ} {G : Type*} [CommGroup G]

def falls (q : Hayes g l →* G) (t : G) (P : Poly) : Prop :=
  ∃ h : P.Monic ∧ IsCoprime P g, q (mixedRayAt (𝓚) l g ⟨P,h⟩) = t

theorem pointTest (q : Hayes g l →* G) (t : G) (P : Poly) :
    onRay q (fun u => if u = t then 1 else 0) P = if falls q t P then 1 else 0 := by
  unfold onRay falls
  by_cases h : P.Monic ∧ IsCoprime P g
  · simp [h]
  · simp [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def unitSlots (D : ι → ℕ) (g : Poly) : Finset (ι → Poly) :=
  (slots D).filter fun x => IsCoprime (slotProduct x) g

def classSlots (D : ι → ℕ) (q : Hayes g l →* G) (t : G) : Finset (ι → Poly) :=
  (slots D).filter fun x => falls q t (slotProduct x)

theorem principal_slots (D : ι → ℕ) (g : Poly) (l : ℕ) :
    (∑ x ∈ slots D, ray (1 : HayesChar g l) (slotProduct x)) = ((unitSlots D g).card : ℂ) := by
  rw [unitSlots,← sum_boole]
  exact sum_congr rfl fun x hx => ray_trivial (slot_degree hx).1

theorem class_slots [Fintype G] (hg : g.Monic) (q : Hayes g l →* G)
    (hq : Function.Surjective q) (D : ι → ℕ) (hd : ∀ i, 0 < D i) (t : G) :
    |((classSlots D q t).card : ℝ) - (unitSlots D g).card / (Nat.card G:ℝ)| ≤
      slotError g l D := by
  let f (u : G) : ℂ := if u = t then 1 else 0
  have he : ∑ u : G, ‖f u‖^2 = 1 := by simp [f,apply_ite norm,ite_pow]
  have ht : ∑ u : G, f u = 1 := by simp [f]
  have h := slot_projection hg q hq D hd f
  have hp : (∑ x ∈ slots D, onRay q f (slotProduct x)) = ((classSlots D q t).card:ℂ) := by
    rw [classSlots,← sum_boole]
    exact sum_congr rfl fun x _ => pointTest q t _
  rw [he,ht,hp,principal_slots,Real.sqrt_one,mul_one,mul_one] at h
  rw [Nat.card_eq_fintype_card,← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  exact h

theorem full_slots (hg : g.Monic) (D : ι → ℕ) (hd : ∀ i, 0 < D i) (t : Hayes g l) :
    |((classSlots D (MonoidHom.id (Hayes g l)) t).card : ℝ) -
      (unitSlots D g).card / (Nat.card (Hayes g l):ℝ)| ≤ slotError g l D := by
  let _ := residueUnitsFintype g hg
  exact class_slots hg (MonoidHom.id _) Function.surjective_id D hd t

theorem unitSlots_eq (D : ι → ℕ) (g : Poly) :
    unitSlots D g = Fintype.piFinset fun i => (primes (D i)).filter fun P => IsCoprime P g := by
  ext x
  rw [unitSlots,mem_filter,slots,Fintype.mem_piFinset,Fintype.mem_piFinset,slotProduct]
  simp only [mem_filter]
  rw [IsCoprime.prod_left_iff]
  simp only [mem_univ,true_implies,forall_and]

end
end OddGoldbach

end FFClasses

section FFSpecified

/-!
Residue classes and at most one leading coefficient. Prescribing
the next coefficient is necessary when the prime slots form the
long endpoint and the difference has to be monic of degree one less.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet

theorem isCoprime_transfer {F P g : Poly} (hf : IsCoprime F g) (hd : g ∣ F-P) :
    IsCoprime P g := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨q,hq⟩ := hd
  exact ⟨a,b+a*q,by linear_combination h - a*hq⟩

theorem equal_residue {P F g : Poly} (hp : IsCoprime P g) (hf : IsCoprime F g) :
    residueUnit (𝓚) P g hp = residueUnit (𝓚) F g hf ↔ g ∣ F-P := by
  rw [← AdjoinRoot.mk_eq_mk,eq_comm]
  exact ⟨fun h => by simpa only [residueUnit_val] using congrArg Units.val h,
    fun h => Units.ext (by rw [residueUnit_val,residueUnit_val]; exact h)⟩

theorem equal_reciprocal {P H : Poly} (hp : P.Monic) (hh : H.Monic)
    {l : ℕ} (hl : l ≤ 1) :
    reciprocalAt (𝓚) l P hp = reciprocalAt (𝓚) l H hh ↔
      (l = 0 ∨ P.nextCoeff = H.nextCoeff) := by
  have he : reciprocalAt (𝓚) l P hp = reciprocalAt (𝓚) l H hh ↔
      (X:Poly)^(l+1) ∣ P.reverse - H.reverse := by
    rw [← AdjoinRoot.mk_eq_mk]
    constructor
    · intro h
      have hc := congrArg (fun u : unitsAt (𝓚) l => (u.1 : TruncAt (𝓚) l)) h
      rw [reciprocalAt_val,reciprocalAt_val] at hc
      exact hc
    · intro h
      apply Subtype.ext
      apply Units.ext
      rw [reciprocalAt_val,reciprocalAt_val]
      exact h
  rw [he,X_pow_dvd_iff]
  constructor
  · intro h
    by_cases h0 : l = 0
    · exact Or.inl h0
    · exact Or.inr (by simpa only [coeff_sub,sub_eq_zero,coeff_one_reverse] using h 1 (by omega))
  · intro h i hi
    rw [coeff_sub,sub_eq_zero]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [coeff_zero_reverse,coeff_zero_reverse,hp,hh]
    · rw [coeff_one_reverse,coeff_one_reverse]
      exact h.resolve_left (by omega)

def designated {F g : Poly} (hf : IsCoprime F g) (l : ℕ) (a : 𝓚) : Hayes g l :=
  (residueUnit (𝓚) F g hf,reciprocalAt (𝓚) l (X + C a) (monic_X_add_C _))

theorem falls_designated {F P g : Poly} (hf : IsCoprime F g) (hp : P.Monic)
    {l : ℕ} (hl : l ≤ 1) (a : 𝓚) :
    falls (MonoidHom.id _) (designated hf l a) P ↔
      g ∣ F-P ∧ (l = 0 ∨ P.nextCoeff = a) := by
  have e (h : P.Monic ∧ IsCoprime P g) :
      (MonoidHom.id _) (mixedRayAt (𝓚) l g ⟨P,h⟩) = designated hf l a ↔
        g ∣ F-P ∧ (l = 0 ∨ P.nextCoeff = a) := by
    simp only [MonoidHom.id_apply,designated,mixedRayAt,Prod.mk.injEq,
      equal_residue,equal_reciprocal _ _ hl,nextCoeff_X_add_C]
  exact ⟨fun ⟨h,hh⟩ => (e h).mp hh,fun h =>
    ⟨⟨hp,isCoprime_transfer hf h.1⟩,(e _).mpr h⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def specified (D : ι → ℕ) (g F : Poly) (l : ℕ) (a : 𝓚) : Finset (ι → Poly) :=
  (slots D).filter fun x => g ∣ F-slotProduct x ∧ (l = 0 ∨ (slotProduct x).nextCoeff = a)

def phi (g : Poly) : ℕ := Nat.card (AdjoinRoot g)ˣ

theorem hayes_card (g : Poly) (l : ℕ) :
    Nat.card (Hayes g l) = phi g * 𝓺^l := by
  rw [Nat.card_prod,cardinalAt,Nat.card_eq_fintype_card (α := 𝓚),order_card]
  rfl

theorem specified_bound {F g : Poly} (hg : g.Monic) (hf : IsCoprime F g)
    {l : ℕ} (hl : l ≤ 1) (a : 𝓚) (D : ι → ℕ) (hd : ∀ i, 0 < D i) :
    |((specified D g F l a).card : ℝ) - (unitSlots D g).card / ((phi g:ℝ) * (𝓺:ℝ)^l)| ≤
      slotError g l D := by
  have he : classSlots D (MonoidHom.id _) (designated hf l a) = specified D g F l a := by
    apply filter_congr
    exact fun x hx => falls_designated hf (slot_degree hx).1 hl a
  have h := full_slots hg D hd (designated hf l a)
  rw [he,hayes_card,Nat.cast_mul,Nat.cast_pow] at h
  exact h

end
end OddGoldbach

end FFSpecified

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFRoughTools in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFDivisor

/-!
Subexponential divisor bound with an explicit cutoff. Prime factors
of degree at most r are encoded by their multiplicities. The remaining
factors are a submultiset with at most N divided by r+1 entries.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open UniqueFactorizationMonoid

theorem factor_monic {P A : Poly} (hp : P ∈ normalizedFactors A) : P.Monic :=
  (Polynomial.normalize_eq_self_iff_monic (irreducible_of_normalized_factor P hp).ne_zero).mp
    (normalize_normalized_factor P hp)

theorem monic_factorization {D : Poly} (hd : D.Monic) : (normalizedFactors D).prod = D :=
  (prod_normalizedFactors_eq hd.ne_zero).trans hd.normalize_eq_self

def largePart (r : ℕ) (D : Poly) : Multiset Poly :=
  (normalizedFactors D).filter (fun P => r < P.natDegree)

theorem subfactor_degree {A : Poly} (ha : A ≠ 0) (s : Multiset Poly)
    (hs : s ≤ normalizedFactors A) (k : ℕ) (hk : ∀ P ∈ s, k ≤ P.natDegree) :
    s.card * k ≤ A.natDegree := by
  have hm : ∀ P ∈ s, P.Monic := fun P hP =>
    factor_monic (Multiset.mem_of_le hs hP)
  have hd : s.prod ∣ A :=
    (Multiset.prod_dvd_prod_of_le hs).trans (prod_normalizedFactors ha).dvd
  have h := natDegree_le_of_dvd hd ha
  rw [natDegree_multiset_prod_of_monic _ hm] at h
  have hle := Multiset.sum_map_le_sum_map (s := s) (fun _ => k) natDegree hk
  simpa only [Multiset.map_const',Multiset.sum_replicate,smul_eq_mul] using hle.trans h

theorem factors_size {A : Poly} (ha : A ≠ 0) :
    (normalizedFactors A).card ≤ A.natDegree := by
  simpa only [mul_one] using subfactor_degree ha _ le_rfl 1
    (fun P hP => (irreducible_of_normalized_factor P hP).natDegree_pos)

theorem large_size {A : Poly} (r : ℕ) (ha : A ≠ 0) :
    (largePart r A).card ≤ A.natDegree / (r+1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  exact subfactor_degree ha _ (Multiset.filter_le _ _) _ fun P hp => (Multiset.mem_filter.mp hp).2

theorem divisor_count (r N : ℕ) (A : Poly) (ha : A ≠ 0) (hN : A.natDegree ≤ N)
    (S : Finset Poly) (hs : ∀ D ∈ S, D.Monic ∧ D ∣ A) :
    S.card ≤ (N+1)^(𝓺^(r+1)) * 2^(N/(r+1)) := by
  let V := vectors (r+1)
  let T := (largePart r A).powerset.toFinset
  let m (D : Poly) (P : V) : Fin (N+1) :=
    ⟨min ((normalizedFactors D).count P.val) N,Nat.lt_succ_of_le (min_le_right _ _)⟩
  let e (D : Poly) := (m D,largePart r D)
  have sub (D : Poly) (hD : D ∈ S) : normalizedFactors D ≤ normalizedFactors A :=
    (dvd_iff_normalizedFactors_le_normalizedFactors (hs D hD).1.ne_zero ha).mp (hs D hD).2
  have mv (D : Poly) (hD : D ∈ S) (P : V) :
      (m D P).val = (normalizedFactors D).count P.val := by
    apply min_eq_left
    exact (Multiset.count_le_of_le _ (sub D hD)).trans
      ((Multiset.count_le_card _ _).trans ((factors_size ha).trans hN))
  have hm : Set.MapsTo e ↑S ↑((univ : Finset (V → Fin (N+1))) ×ˢ T) := by
    intro D hD
    exact mem_product.mpr ⟨mem_univ _,Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
      (Multiset.filter_le_filter _ (sub D hD)))⟩
  have hi : Set.InjOn e ↑S := by
    intro D hD E hE he
    have heq : normalizedFactors D = normalizedFactors E := by
      apply Multiset.ext.mpr
      intro P
      by_cases hp : r < P.natDegree
      · have hh : largePart r D = largePart r E := congrArg Prod.snd he
        simpa only [largePart,Multiset.count_filter,ite_eq_left hp] using
          congrArg (Multiset.count P) hh
      · have hx : P ∈ V := by
          apply mem_vectors.mpr
          by_cases h : P = 0
          · simp [h]
          rw [degree_eq_natDegree h]
          exact_mod_cast (show P.natDegree < r+1 by omega)
        let p : V := ⟨P,hx⟩
        exact (mv D hD p).symm.trans ((congrArg Fin.val
          (congrFun (congrArg Prod.fst he) p)).trans (mv E hE p))
    exact (monic_factorization (hs D hD).1).symm.trans
      ((congrArg Multiset.prod heq).trans (monic_factorization (hs E hE).1))
  refine (card_le_card_of_injOn e hm hi).trans ?_
  have hV : V.card = 𝓺^(r+1) := card_vectors _
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hV]
  refine Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans ?_)
  rw [Multiset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) ((large_size r ha).trans (Nat.div_le_div_right hN))

end
end OddGoldbach

end FFDivisor

section FFMobius

/-!
Polynomial Möbius inversion on monic divisors. The proof uses
the powerset of the support of the canonical factor multiset.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open UniqueFactorizationMonoid

def factors (A : Poly) := (normalizedFactors A).toFinset

def μ (D : Poly) : ℝ :=
  if (normalizedFactors D).Nodup then (-1:ℝ)^(normalizedFactors D).card else 0

theorem mu_le (A : Poly) : |μ A| ≤ 1 := by
  unfold μ
  split <;> simp [abs_pow]

theorem mem_factors {P A : Poly} (ha : A ≠ 0) :
    P ∈ factors A ↔ P.Monic ∧ Irreducible P ∧ P ∣ A := by
  rw [factors,Multiset.mem_toFinset]
  constructor
  · intro h
    exact ⟨factor_monic h,irreducible_of_normalized_factor P h,
      (Multiset.dvd_prod h).trans (prod_normalizedFactors ha).dvd⟩
  · rintro ⟨hm,hi,hp⟩
    have h := (dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero ha).mp hp
    rw [normalizedFactors_irreducible hi,hm.normalize_eq_self] at h
    exact Multiset.mem_of_le h (Multiset.mem_singleton_self _)

theorem factor_choice {A : Poly} {T : Finset Poly} (ht : T ⊆ factors A) :
    normalizedFactors T.val.prod = T.val := by
  have h (P : Poly) (hP : P ∈ T.val) : P ∈ normalizedFactors A :=
    Multiset.mem_toFinset.mp (ht hP)
  rw [normalizedFactors_prod_eq _ (fun P hp => irreducible_of_normalized_factor P (h P hp))]
  exact (Multiset.map_congr (f := normalize) (g := fun x => x) rfl
    (fun P hp => (factor_monic (h P hp)).normalize_eq_self)).trans (Multiset.map_id' _)

theorem factor_choice_monic {A : Poly} {T : Finset Poly} (ht : T ⊆ factors A) :
    T.val.prod.Monic := by
  rw [prod_val]
  exact monic_prod_of_monic _ _ fun P hp => factor_monic (A := A) (Multiset.mem_toFinset.mp (ht hp))

theorem support_monic {A : Poly} (ha : A.Monic) :
    factors A = ∅ ↔ A = 1 := by
  constructor
  · intro he
    have hz : normalizedFactors A = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro a h
      have hp : a ∈ factors A := Multiset.mem_toFinset.mpr h
      rw [he] at hp
      exact notMem_empty _ hp
    rw [← monic_factorization ha,hz,Multiset.prod_zero]
  · rintro rfl
    simp [factors]

theorem moebius_divisors {A : Poly} (ha : A.Monic) (S : Finset Poly)
    (hs : ∀ D, D ∈ S ↔ D.Monic ∧ D ∣ A) :
    ∑ D ∈ S, μ D = if A = 1 then 1 else 0 := by
  let f (T : Finset Poly) := T.val.prod
  let U := (factors A).powerset
  have hf : Set.InjOn f ↑U := by
    intro T hT V hV he
    apply Finset.val_injective
    have he' := congrArg normalizedFactors he
    rw [factor_choice (mem_powerset.mp hT),factor_choice (mem_powerset.mp hV)] at he'
    exact he'
  have sub : U.image f ⊆ S := by
    intro D hD
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hD
    have ht := mem_powerset.mp hT
    have hle : T.val ≤ normalizedFactors A :=
      (Multiset.le_iff_subset T.nodup).mpr fun _ hp => Multiset.mem_toFinset.mp (ht hp)
    exact (hs _).mpr ⟨factor_choice_monic ht,
      (Multiset.prod_dvd_prod_of_le hle).trans (prod_normalizedFactors ha.ne_zero).dvd⟩
  have hz (D : Poly) (hD : D ∈ S) (hd : D ∉ U.image f) : μ D = 0 := by
    obtain ⟨hm,hdiv⟩ := (hs D).mp hD
    apply ite_eq_right
    intro hn
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero ha.ne_zero).mp hdiv
    have hsub : factors D ⊆ factors A := fun _ hp =>
      Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
    apply hd
    refine mem_image.mpr ⟨factors D,mem_powerset.mpr hsub,?_⟩
    dsimp only [f,factors]
    rw [Multiset.toFinset_val,hn.dedup,monic_factorization hm]
  have he (T : Finset Poly) (ht : T ∈ U) : μ (f T) = ∏ _P ∈ T, (-1:ℝ) := by
    dsimp only [μ,f]
    rw [factor_choice (mem_powerset.mp ht),ite_eq_left T.nodup,prod_const]
    rfl
  rw [← sum_subset sub hz,sum_image hf,sum_congr rfl he]
  change (∑ T ∈ (factors A).powerset, ∏ _P ∈ T, (-1:ℝ)) = _
  rw [← prod_one_add (f := fun _ => (-1:ℝ))]
  simp only [← support_monic ha]
  by_cases h : factors A = ∅
  · simp [h]
  · obtain ⟨P,hp⟩ := nonempty_iff_ne_empty.mpr h
    exact (prod_eq_zero hp (by norm_num)).trans (ite_eq_right h).symm

theorem moebius_sum {A B : Poly} (ha : A.Monic) (hb : B.Monic) (S : Finset Poly)
    (hs : ∀ D, D ∈ S ↔ D.Monic ∧ B*D ∣ A) :
    ∑ D ∈ S, μ D = if A = B then 1 else 0 := by
  by_cases h : B ∣ A
  · obtain ⟨Q,rfl⟩ := h
    have hq := Polynomial.Monic.of_mul_monic_left hb ha
    have he : B*Q = B ↔ Q = 1 := mul_eq_left₀ hb.ne_zero
    simp only [he]
    exact moebius_divisors hq S fun D => by rw [hs,mul_dvd_mul_iff_left hb.ne_zero]
  · have he : A ≠ B := by rintro rfl; exact h dvd_rfl
    have hs' : S = ∅ := eq_empty_iff_forall_notMem.mpr fun D hp =>
      h ((dvd_mul_right _ D).trans ((hs D).mp hp).2)
    rw [hs',sum_empty,ite_eq_right he]

end
end OddGoldbach

end FFMobius

section FFPhi

/-!
Cardinalities of the finite parts of the Hayes groups.
The squarefree formula is sufficient for sieving a marked divisor
using a disjoint product of small primes.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.RayApprox OddGoldbach.Crt

theorem phi_pos {g : Poly} (hg : g.Monic) : 0 < phi g := by
  let _ := residueUnitsFintype g hg
  exact Nat.card_pos

theorem phi_le {g : Poly} (hg : g.Monic) : phi g ≤ 𝓺^g.natDegree := by
  have : Finite (AdjoinRoot g) := (Nat.card_pos_iff.mp (by rw [rc hg]; positivity)).2
  rw [← rc hg]
  exact Nat.card_le_card_of_injective Units.val Units.val_injective

theorem phi_mul {A B : Poly} (hc : IsCoprime A B) : phi (A*B) = phi A * phi B := by
  let e : AdjoinRoot (A*B) ≃+* AdjoinRoot A × AdjoinRoot B := by
    have f := Ideal.quotientMulEquivQuotientProd _ _ ((Ideal.isCoprime_span_singleton_iff A B).mpr hc)
    rw [Ideal.span_singleton_mul_span_singleton] at f
    exact f
  rw [phi,phi,phi,← Nat.card_prod]
  exact Nat.card_congr ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits).toEquiv

theorem phi_one : phi 1 = 1 := by
  have h := phi_mul (isCoprime_one_left (x := (1:Poly)))
  rw [one_mul] at h
  exact Nat.eq_of_mul_eq_mul_left (phi_pos monic_one) ((mul_one _).trans h).symm

theorem phi_prime {P : Poly} (hm : P.Monic) (hi : Irreducible P) :
    phi P = 𝓺^P.natDegree - 1 := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  rw [phi,Nat.card_units,rc hm]

def primeFamily (S : Finset Poly) : Prop := ∀ P ∈ S, P.Monic ∧ Irreducible P

theorem family_coprime {S : Finset Poly} (h : primeFamily S) {P : Poly}
    (hm : P.Monic) (hi : Irreducible P) (hn : P ∉ S) :
    IsCoprime P (∏ Q ∈ S, Q) := by
  refine IsCoprime.prod_right fun Q hQ => hi.coprime_iff_not_dvd.mpr fun hd => ?_
  have he := eq_of_monic_of_associated hm (h Q hQ).1 (hi.associated_of_dvd (h Q hQ).2 hd)
  exact hn (he ▸ hQ)

theorem phi_family (S : Finset Poly) (h : primeFamily S) :
    phi (∏ P ∈ S, P) = ∏ P ∈ S, (𝓺^P.natDegree - 1) := by
  induction S using Finset.induction_on with
  | empty => simp [phi_one]
  | @insert P S hn ih =>
    obtain ⟨hm,hi⟩ := h P (mem_insert_self _ _)
    have hs : primeFamily S := fun Q hQ => h Q (mem_insert_of_mem hQ)
    rw [prod_insert hn,prod_insert hn,phi_mul (family_coprime hs hm hi hn),
      phi_prime hm hi,ih hs]

theorem phi_family_real (S : Finset Poly) (h : primeFamily S) :
    (phi (∏ P ∈ S, P):ℝ) = ∏ P ∈ S, ((𝓺:ℝ)^P.natDegree - 1) := by
  rw [phi_family S h,Nat.cast_prod]
  refine prod_congr rfl fun P _ => ?_
  rw [Nat.cast_sub (show 1 ≤ 𝓺^P.natDegree from Nat.succ_le_of_lt (by positivity))]
  push_cast
  rfl

end
end OddGoldbach

end FFPhi

section FFMertens

/-!
Remove one prime at a time from the monic polynomials of bounded degree.
The polynomials divisible by P are contained in the image of multiplication
by P on the previously surviving set. This gives a Mertens upper bound
without a formal power series expansion or an estimate for prime counts.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section


def normRecip (P : Poly) : ℝ := 1 / (𝓺:ℝ)^P.natDegree

def partialSieve (d : ℕ) (s : Finset Poly) : Finset Poly :=
  (polyBox d).filter fun A => A.Monic ∧ ∀ P ∈ s, ¬ P ∣ A

theorem mem_partial {d : ℕ} {s : Finset Poly} {A : Poly} :
    A ∈ partialSieve d s ↔ A.natDegree ≤ d ∧ A.Monic ∧ ∀ P ∈ s, ¬ P ∣ A := by
  rw [partialSieve, mem_filter, mem_polyBox]

theorem recip_pos (P : Poly) : 0 < normRecip P := by unfold normRecip; positivity

theorem one_minus_recip_pos {P : Poly} (hp : 0 < P.natDegree) :
    0 < 1 - normRecip P := by
  unfold normRecip
  rw [sub_pos, div_lt_iff₀ (by positivity),one_mul]
  linarith only [prime_norm hp]

theorem total_recip (d : ℕ) :
    ∑ A ∈ partialSieve d ∅, normRecip A = (d:ℝ) + 1 := by
  let t := partialSieve d ∅
  have hr : ∀ A ∈ t, A.natDegree ∈ range (d+1) :=
    fun _ hA => mem_range.mpr (Nat.lt_succ_of_le (mem_partial.mp hA).1)
  rw [← sum_fiberwise_of_maps_to (g := fun P : Poly => P.natDegree) hr]
  have ho (j : ℕ) (hj : j ∈ range (d+1)) :
      (∑ P ∈ t.filter (fun P => P.natDegree = j), normRecip P) = 1 := by
    have he : t.filter (fun P => P.natDegree = j) = monics j := by
      ext P
      rw [mem_filter,mem_monics]
      unfold t
      rw [mem_partial]
      exact ⟨fun h => ⟨h.1.2.1,h.2⟩,fun h =>
        ⟨⟨h.2.le.trans (Nat.le_of_lt_succ (mem_range.mp hj)),h.1,by simp⟩,h.2⟩⟩
    rw [he, sum_congr rfl (g := fun _ => 1 / (𝓺:ℝ)^j) (fun P hP => by
      rw [normRecip, (mem_monics.mp hP).2]), sum_const, nsmul_eq_mul, card_monics]
    push_cast
    field_simp
  rw [sum_congr rfl ho, sum_const, card_range, nsmul_eq_mul]
  simp

theorem partial_insert (d : ℕ) (s : Finset Poly) (P : Poly) :
    partialSieve d (insert P s) = (partialSieve d s).filter fun A => ¬ P ∣ A := by
  ext A
  simp only [mem_filter,mem_partial,forall_mem_insert]
  tauto

theorem partial_step (d : ℕ) (s : Finset Poly) {P : Poly} (hm : P.Monic) :
    (1-normRecip P) * (∑ A ∈ partialSieve d s, normRecip A) ≤
      ∑ A ∈ partialSieve d (insert P s), normRecip A := by
  let t := partialSieve d s
  have hsub : t.filter (fun A => P ∣ A) ⊆ t.image (fun A => P*A) := by
    intro A hA
    obtain ⟨ha,B,rfl⟩ := mem_filter.mp hA
    obtain ⟨hd,hmA,hf⟩ := mem_partial.mp ha
    have hmB := hm.of_mul_monic_left hmA
    have hB : B ∈ t := by
      apply mem_partial.mpr
      rw [natDegree_mul hm.ne_zero hmB.ne_zero] at hd
      exact ⟨by omega,hmB,fun R hR hr => hf R hR (hr.trans (dvd_mul_left _ _))⟩
    exact mem_image.mpr ⟨B,hB,rfl⟩
  have hle : (∑ A ∈ t.filter (fun A => P ∣ A), normRecip A) ≤
      normRecip P * ∑ A ∈ t, normRecip A := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => (recip_pos A).le)).trans_eq ?_
    rw [sum_image (fun A _ B _ hab => mul_left_cancel₀ hm.ne_zero hab),mul_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [normRecip, natDegree_mul hm.ne_zero (mem_partial.mp hA).2.1.ne_zero,
      pow_add, normRecip, normRecip, one_div, one_div, one_div, mul_inv]
  rw [partial_insert]
  have he := sum_filter_add_sum_filter_not t (fun A => P ∣ A) normRecip
  change (1-normRecip P)*∑ A ∈ t, normRecip A ≤ ∑ A ∈ t with ¬P ∣ A, normRecip A
  linarith only [hle,he]

theorem partial_bound (d : ℕ) (s : Finset Poly) (hs : s ⊆ primeSet d) :
    (∏ P ∈ s, (1 - normRecip P)) * ((d:ℝ) + 1) ≤ ∑ A ∈ partialSieve d s, normRecip A := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,one_mul,total_recip]
  | @insert P t hPt ih =>
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp (hs (mem_insert_self P t))
    have hsub : t ⊆ primeSet d := (subset_insert _ _).trans hs
    rw [prod_insert hPt, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hsub)
      (one_minus_recip_pos (prime_deg_pos hm hi)).le).trans (partial_step d t hm)

theorem partial_at_full_degree (d : ℕ) : partialSieve d (primeSet d) = {1} := by
  ext A
  rw [mem_partial,mem_singleton]
  constructor
  · rintro ⟨hd,hm,hp⟩
    by_contra hne
    obtain ⟨P,hP,hi,hdiv⟩ := exists_monic_irreducible_factor A (by
      intro hu
      exact hne (hm.isUnit_iff.mp hu))
    exact hp P (mem_primeSet.mpr ⟨hP,hi,(natDegree_le_of_dvd hdiv hm.ne_zero).trans hd⟩) hdiv
  · rintro rfl
    refine ⟨by simp,monic_one,?_⟩
    exact fun P hP hdiv => (mem_primeSet.mp hP).2.1.not_isUnit (isUnit_of_dvd_one hdiv)

def euler (d : ℕ) : ℝ := ∏ P ∈ primeSet d, (1 - normRecip P)

theorem euler_pos (d : ℕ) : 0 < euler d := by
  apply prod_pos
  intro P hP
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hP
  exact one_minus_recip_pos (prime_deg_pos hm hi)

theorem euler_upper (d : ℕ) : euler d * ((d:ℝ)+1) ≤ 1 := by
  have h := partial_bound d (primeSet d) (Subset.refl _)
  rw [partial_at_full_degree,sum_singleton] at h
  simpa only [normRecip, natDegree_one, pow_zero, div_one, euler] using h

theorem avoid_eq (d : ℕ) (F : Poly) : avoid d F = singular d F * euler d ^ 2 := by
  unfold avoid singular euler
  rw [← prod_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro P hp
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hp
  exact (div_mul_cancel₀ (localWeight F P)
    (pow_ne_zero 2 (one_minus_recip_pos (prime_deg_pos hm hi)).ne')).symm

theorem avoid_upper (d : ℕ) (F : Poly) : avoid d F * ((d:ℝ)+1)^2 ≤ singular d F := by
  rw [avoid_eq, mul_assoc, ← mul_pow]
  apply mul_le_of_le_one_right (singular_pos _ _).le
  exact pow_le_one₀ (mul_nonneg (euler_pos d).le (by positivity)) (euler_upper d)


end
end OddGoldbach

end FFMertens

section FFAllBins

/-!
In a progression the long product is a unit. Hence for each prime
away from the target a single unit class is forbidden, with density
one over the norm minus one. In contrast with the unrestricted
row this is at most one half even at a linear place.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52DyadicModel

def apProb (F P : Poly) : ℝ :=
  if P ∣ F then 0 else 1/((𝓺:ℝ)^P.natDegree - 1)

theorem ap_nonneg (F P : Poly) : 0 ≤ apProb F P := by
  unfold apProb
  split
  · exact le_rfl
  · exact div_nonneg zero_le_one (sub_nonneg.mpr (one_le_pow₀ order_gt_one_real.le))

theorem ap_half (F P : Poly) (hd : 0 < P.natDegree) : apProb F P ≤ 1/2 := by
  unfold apProb
  split
  · norm_num
  · exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [prime_norm hd])

theorem ap_le (F P : Poly) (hd : 0 < P.natDegree) : apProb F P ≤ badProb F P := by
  have h := prime_norm hd
  rw [apProb,badProb]
  split
  · positivity
  · rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith

theorem local_ap (F P : Poly) (hd : 0 < P.natDegree) :
    (1-apProb F P) = adjustedWeight F P * (1 - 1/(𝓺:ℝ)^P.natDegree) := by
  have h := prime_norm hd
  have h1 : (𝓺:ℝ)^P.natDegree - 1 ≠ 0 := by linarith
  have h2 : 1 - 1/(𝓺:ℝ)^P.natDegree ≠ 0 := by
    have h3 : 1/(𝓺:ℝ)^P.natDegree < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    exact sub_ne_zero.mpr h3.ne'
  rw [adjustedWeight,pow_two,div_mul_eq_div_div,div_mul_cancel₀ _ h2,localWeight,apProb]
  rw [eq_div_iff h2]
  split <;> field_simp <;> ring

theorem ap_model (F : Poly) (z : ℕ) :
    model (primeSet z) (apProb F) = singular z F * euler z := by
  unfold model singular euler
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun P hp => ?_
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hp
  exact local_ap F P (prime_deg_pos hm hi)

def blocks (z j : ℕ) : Finset Poly := if j = z+1 then primeSet tinyCut else bin tinyProduct z j

theorem old_block {z j : ℕ} (hj : j ∈ range (z+1)) :
    blocks z j = bin tinyProduct z j := ite_eq_right (mem_range.mp hj).ne

theorem blocks_all {z : ℕ} (hz : 1 ≤ z) (inst : DecidableEq Poly) :
    @Finset.biUnion ℕ Poly inst (range (z+2)) (blocks z) = primeSet z := by
  have he : (range (z+1)).biUnion (blocks z) = larger z := by
    rw [← part_all z inst]
    exact biUnion_congr rfl fun j hj => old_block hj
  rw [range_add_one,biUnion_insert,he,show blocks z (z+1) = primeSet tinyCut from ite_eq_left rfl]
  convert union_sdiff_of_subset (tiny_subset hz) using 1
  unfold larger
  congr!

theorem block_disjoint (z : ℕ) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (blocks z i) (blocks z j) := by
  have h (j : ℕ) : Disjoint (primeSet tinyCut) (bin tinyProduct z j) := by
    refine disjoint_left.mpr fun P hp hP => ?_
    exact (band_info hP).2.2.1.not_ge (mem_primeSet.mp hp).2.2
  unfold blocks
  split_ifs <;> first | exact h _ | exact (h _).symm | exact bins_disjoint _ _ hne | omega

theorem block_half (z j : ℕ) (F P : Poly) (hp : P ∈ blocks z j) :
    apProb F P ≤ 1/2 := by
  apply ap_half
  unfold blocks at hp
  split at hp
  · obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hp
    exact prime_deg_pos hm hi
  · exact lt_of_le_of_lt (Nat.zero_le _) (band_info hp).2.2.1

theorem block_mass (z j : ℕ) (F : Poly) : ∑ P ∈ blocks z j, apProb F P ≤ 2 := by
  unfold blocks
  split
  · refine le_trans (sum_le_sum fun P hp => ap_le F P
      (prime_deg_pos (mem_primeSet.mp hp).1 (mem_primeSet.mp hp).2.1)) ?_
    have hp (P : Poly) (hP : P ∈ primeSet tinyCut) :
        P.Monic ∧ Irreducible P ∧ P.natDegree = 1 := by
      obtain ⟨hm,hi,hd⟩ := mem_primeSet.mp hP
      exact ⟨hm,hi,le_antisymm (hd.trans tiny_le) (prime_deg_pos hm hi)⟩
    simpa using layer_prob F (primeSet tinyCut) 1 1 (by decide) le_rfl hp
  · exact le_trans (sum_le_sum fun P hp =>
      ap_le F P (lt_of_le_of_lt (Nat.zero_le _) (band_info hp).2.2.1)) (band_prob F z j)

end
end OddGoldbach

end FFAllBins

section FFTestCost

/-!
Number and degree of the moduli arising from block tests.
The map sending a subset of primes to the corresponding product
injects all relevant tests into one polynomial vector space.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open UniqueFactorizationMonoid Sieve SuperPolyChar2.Part52DyadicModel

def budget (z k : ℕ) := 3 + 4*(k+2)*z

theorem test_budget {z k : ℕ} {D : Finset Poly} (hs : D ⊆ primeSet z)
    (hc : admissible (range (z+2)) (blocks z) k D) :
    (∑ P ∈ D, P.natDegree) ≤ budget z k := by
  by_cases hz : 1 ≤ z
  case neg =>
    rw [show z = 0 by omega,primeSet_zero] at hs
    rw [subset_empty.mp hs,sum_empty]
    exact Nat.zero_le _
  let H := D \ primeSet tinyCut
  have h1 : H ⊆ primeSet z \ primeSet tinyCut := sdiff_subset_sdiff hs (Subset.refl _)
  have h2 : admissible (range (z+1)) (bin tinyProduct z) k H := by
    intro j hj
    have he := hc j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self _)))
    rw [old_block hj] at he
    refine le_trans ?_ he
    apply card_le_card
    intro P hp
    have aux {α : Type} (V W : Finset α) {x : α} : x ∈ V ∩ W ↔ x ∈ V ∧ x ∈ W := mem_inter
    exact (aux _ _).mpr ⟨sdiff_subset (aux _ _ |>.mp hp).1,(aux _ _ |>.mp hp).2⟩
  refine le_trans ?_ (degree_cost z k H h1 h2 hz)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro P hp
  by_cases h : P ∈ primeSet tinyCut
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)

theorem product_factors {S : Finset Poly} (h : primeFamily S) :
    normalizedFactors (∏ P ∈ S, P) = S.val := by
  change normalizedFactors (S.prod id) = _
  rw [← prod_val,normalizedFactors_prod_eq _ (fun P hp => (h P hp).2)]
  exact (Multiset.map_congr (f := normalize) (g := fun x => x) rfl
    (fun P hp => (h P hp).1.normalize_eq_self)).trans (Multiset.map_id' _)

theorem tests_spec {z k : ℕ} (hz : 1 ≤ z) {D : Finset Poly}
    (hD : D ∈ tests (range (z+2)) (blocks z) k) :
    primeFamily D ∧ (∑ P ∈ D, P.natDegree) ≤ budget z k := by
  obtain ⟨hs,hc⟩ := mem_filter.mp hD
  rw [blocks_all hz] at hs
  have h := mem_powerset.mp hs
  refine ⟨fun P hp => ?_,test_budget h hc⟩
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp (h hp)
  exact ⟨hm,hi⟩

theorem num_tests (z k : ℕ) (hz : 1 ≤ z) :
    (tests (range (z+2)) (blocks z) k).card ≤ 𝓺^(budget z k+1) := by
  rw [← card_vectors]
  apply card_le_card_of_injOn (fun D : Finset Poly => ∏ P ∈ D, P)
  · intro D hD
    obtain ⟨hf,hdeg⟩ := tests_spec hz hD
    have hm := monic_prod_of_monic D (fun P => P) (fun P hp => (hf P hp).1)
    rw [mem_coe,mem_vectors,degree_eq_natDegree hm.ne_zero,
      natDegree_prod_of_monic D (fun P => P) (fun P hp => (hf P hp).1)]
    exact_mod_cast Nat.lt_succ_of_le hdeg
  · intro D hD E hE he
    apply Finset.val_injective
    exact (product_factors (tests_spec hz hD).1).symm.trans
      ((congrArg normalizedFactors he).trans (product_factors (tests_spec hz hE).1))

end
end OddGoldbach

end FFTestCost

section FFProgressions

/-!
A progression sieve with one potentially forbidden unit class per prime.
No independence hypothesis is assumed, only absolute errors on joint tests.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {Ω : Type*}

def smallFactors (z : ℕ) (A : Poly) : Finset Poly := (primeSet z).filter fun P => P ∣ A

theorem contains_small {D : Finset Poly} {z : ℕ} (hD : D ⊆ primeSet z) (A : Poly) :
    D ⊆ smallFactors z A ↔ (∏ P ∈ D, P) ∣ A := by
  constructor
  · intro hd
    refine prod_dvd_of_coprime (fun P hp Q hq hne => ?_) (fun P hp => (mem_filter.mp (hd hp)).2)
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp (hD hp)
    obtain ⟨km,ki,_⟩ := mem_primeSet.mp (hD hq)
    exact hi.coprime_iff_not_dvd.mpr fun h => hne
      (eq_of_monic_of_associated hm km (hi.associated_of_dvd ki h))
  · exact fun h P hp => mem_filter.mpr ⟨hD hp,(dvd_prod_of_mem _ hp).trans h⟩

theorem no_small (z : ℕ) (A : Poly) :
    Disjoint (smallFactors z A) (primeSet z) ↔ rough z A := by
  rw [disjoint_left]
  simp only [smallFactors,mem_filter,rough]
  grind

theorem total_rough (z : ℕ) (T : Finset Ω) (f : Ω → Poly) :
    total (primeSet z) T (fun _ => 1) (fun x => smallFactors z (f x)) =
      ((T.filter fun x => rough z (f x)).card:ℝ) := by
  rw [total,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp [clean,no_small]

theorem count_joint (z : ℕ) (T : Finset Ω) (f : Ω → Poly) {D : Finset Poly} (hd : D ⊆ primeSet z) :
    joint T (fun _ => 1) (fun x => smallFactors z (f x)) D =
      ((T.filter fun x => (∏ P ∈ D, P) ∣ f x).card:ℝ) := by
  simp only [joint,sum_filter,contains_small hd]
  rw [sum_boole]

def sieveError (k z : ℕ) (E Z : ℝ) (F : Poly) : ℝ :=
  Z * (singular z F * euler z) * rate 2 k +
    (1+((z:ℝ)+2)*2) * (𝓺:ℝ)^(budget z k+1) * E

set_option maxHeartbeats 500000 in
theorem ap_sieve (k z : ℕ) (hz : 1 ≤ z) (F : Poly) (T : Finset Ω) (f : Ω → Poly)
    {E Z : ℝ} (he : 0 ≤ E) (hZ : 0 ≤ Z)
    (h : ∀ D ⊆ primeSet z, (∑ P ∈ D, P.natDegree) ≤ budget z k →
      |((T.filter fun x => (∏ P ∈ D, P) ∣ f x).card:ℝ) - Z * ∏ P ∈ D, apProb F P| ≤ E) :
    |((T.filter fun x => rough z (f x)).card:ℝ) - Z * (singular z F * euler z)| ≤
      sieveError k z E Z F := by
  have hw (x : Ω) (_ : x ∈ T) : (0:ℝ) ≤ 1 := zero_le_one
  have H := approx_sieve (range (z+2)) (blocks z) (fun _ _ _ _ hn => block_disjoint z hn)
    k (apProb F) (ap_nonneg F) (fun j _ P => block_half z j F P) (by norm_num : (0:ℝ) ≤ 2)
    (fun j _ => block_mass z j F) T (fun _ => 1) (fun x => smallFactors z (f x)) hZ hw he
  rw [blocks_all hz] at H
  have hm (D : Finset Poly) (hD : D ⊆ primeSet z)
      (hc : admissible (range (z+2)) (blocks z) k D) :
      |joint T (fun _ => 1) (fun x => smallFactors z (f x)) D - Z * ∏ P ∈ D, apProb F P| ≤ E := by
    rw [count_joint z T f hD]
    exact h D hD (test_budget hD hc)
  have hh := H hm
  rw [total_rough,ap_model,card_range,Nat.cast_add,Nat.cast_ofNat] at hh
  refine hh.trans ?_
  unfold sieveError
  have hnum : ((tests (range (z+2)) (blocks z) k).card:ℝ) ≤ (𝓺:ℝ)^(budget z k+1) :=
    by exact_mod_cast num_tests z k hz
  gcongr

end
end OddGoldbach

end FFProgressions

section FFMarkTests

/-!
Small-place tests on ordered tuples. The case of common
prime factors with the target is handled before taking a ray.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

theorem disjoint_rough {z : ℕ} {E : Poly} (hE : rough z E)
    {S : Finset Poly} (hs : S ⊆ primeSet z) :
    IsCoprime E (∏ P ∈ S, P) := by
  exact IsCoprime.prod_right fun P hP =>
    ((mem_primeSet.mp (hs hP)).2.1.coprime_iff_not_dvd.mpr (hE P (hs hP))).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem slot_rough {D : ι → ℕ} {z : ℕ} (hd : ∀ i, z < D i) {x : ι → Poly}
    (hx : x ∈ slots D) : rough z (slotProduct x) := by
  intro P hp
  obtain ⟨hm,hi,hl⟩ := mem_primeSet.mp hp
  apply hi.coprime_iff_not_dvd.mp
  refine IsCoprime.prod_right fun i _ => hi.coprime_iff_not_dvd.mpr fun h => ?_
  obtain ⟨hm',hi',he⟩ := mem_slots.mp hx i
  have eq := eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' h)
  exact (hd i).not_ge (he ▸ (eq ▸ hl))

theorem unit_extension {D : ι → ℕ} {z : ℕ} (hd : ∀ i, z < D i) (E : Poly)
    {S : Finset Poly} (hs : S ⊆ primeSet z) :
    unitSlots D (E * ∏ P ∈ S, P) = unitSlots D E := by
  refine filter_congr fun x hx => ?_
  rw [IsCoprime.mul_right_iff]
  exact and_iff_left (disjoint_rough (slot_rough hd hx) hs)

theorem marks_extension (D : ι → ℕ) {E T : Poly} (hc : IsCoprime E T)
    (F : Poly) (l : ℕ) (a : 𝓚) :
    ((specified D E F l a).filter fun x => T ∣ F-slotProduct x) =
      specified D (E*T) F l a := by
  rw [specified,filter_filter]
  refine filter_congr fun x _ => ?_
  exact ⟨fun ⟨⟨h,r⟩,g⟩ => ⟨hc.mul_dvd h g,r⟩,
    fun ⟨h,r⟩ => ⟨⟨(dvd_mul_right E T).trans h,r⟩,(dvd_mul_left T E).trans h⟩⟩

def slotMain (D : ι → ℕ) (E : Poly) (l : ℕ) : ℝ :=
  (unitSlots D E).card / ((phi E:ℝ) * (𝓺:ℝ)^l)

theorem multiplicative_test {D : ι → ℕ} {z : ℕ} (hd : ∀ i, z < D i) (E : Poly)
    (he : rough z E) {S : Finset Poly} (hs : S ⊆ primeSet z) (F : Poly)
    (hf : ∀ P ∈ S, ¬ P ∣ F) (l : ℕ) :
    slotMain D (E * ∏ P ∈ S, P) l = slotMain D E l * ∏ P ∈ S, apProb F P := by
  have hS : primeFamily S := fun P h =>
    ⟨(mem_primeSet.mp (hs h)).1,(mem_primeSet.mp (hs h)).2.1⟩
  rw [slotMain,unit_extension hd E hs,phi_mul (disjoint_rough he hs),
    Nat.cast_mul,phi_family_real _ hS,slotMain]
  have e : (∏ P ∈ S, apProb F P) = 1 / ∏ P ∈ S, ((𝓺:ℝ)^P.natDegree-1) := by
    calc
      _ = ∏ P ∈ S, (1 / ((𝓺:ℝ)^P.natDegree-1)) :=
        prod_congr rfl fun P hP => ite_eq_right (hf P hP)
      _ = _ := by rw [prod_div_distrib,Finset.prod_const_one]
  rw [e]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end OddGoldbach

end FFMarkTests

section FFUnsigned

/-!
An unsigned comparison for a tuple of large prime factors
against a marked, sifted complementary endpoint.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def uniformSlotError (D : ι → ℕ) (E : Poly) (l z k : ℕ) : ℝ :=
  ((E.natDegree:ℝ)+budget z k+l+2)^Fintype.card ι * Real.sqrt ((𝓺:ℝ)^(∑ i, D i))

theorem slot_test {F E : Poly} (hm : E.Monic) (hc : IsCoprime F E)
    {z l : ℕ} (he : rough z E) (hl : l ≤ 1) (a : 𝓚)
    (D : ι → ℕ) (hd : ∀ i, z < D i) (k : ℕ)
    (S : Finset Poly) (hs : S ⊆ primeSet z) (hb : (∑ P ∈ S, P.natDegree) ≤ budget z k) :
    |(((specified D E F l a).filter fun x => (∏ P ∈ S, P) ∣ F-slotProduct x).card:ℝ)
      - slotMain D E l * ∏ P ∈ S, apProb F P| ≤ uniformSlotError D E l z k := by
  by_cases hf : ∀ P ∈ S, ¬ P ∣ F
  · have hms : ∀ P ∈ S, P.Monic := fun P hP => (mem_primeSet.mp (hs hP)).1
    have hmn := monic_prod_of_monic S (fun P => P) hms
    have hC : IsCoprime F (E * ∏ P ∈ S, P) := hc.mul_right (IsCoprime.prod_right
      fun P hP => ((mem_primeSet.mp (hs hP)).2.1.coprime_iff_not_dvd.mpr (hf P hP)).symm)
    rw [marks_extension D (disjoint_rough he hs),← multiplicative_test hd E he hs F hf]
    refine (specified_bound (hm.mul hmn) hC hl a D (fun i => Nat.zero_lt_of_lt (hd i))).trans ?_
    unfold slotError uniformSlotError
    rw [natDegree_mul hm.ne_zero hmn.ne_zero,natDegree_prod_of_monic S (fun P => P) hms,Nat.cast_add]
    gcongr
  · push Not at hf
    obtain ⟨P,hP,hpf⟩ := hf
    have h0 : (∏ Q ∈ S, apProb F Q) = 0 :=
      prod_eq_zero hP (by simp [apProb,hpf])
    have h1 : ((specified D E F l a).filter fun x => (∏ Q ∈ S, Q) ∣ F-slotProduct x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx',hx''⟩ := mem_filter.mp hx
      have hh : P ∣ F-slotProduct x := (dvd_prod_of_mem _ hP).trans hx''
      exact (slot_rough hd (mem_filter.mp hx').1 P (hs hP)) (by
        simpa only [sub_sub_cancel] using dvd_sub hpf hh)
    rw [h0,h1,card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
    unfold uniformSlotError
    positivity

def siftedSlots (D : ι → ℕ) (E F : Poly) (l : ℕ) (a : 𝓚) (z : ℕ) :=
  (specified D E F l a).filter fun x => rough z (F-slotProduct x)

theorem sifted_slots_bound {F E : Poly} (hm : E.Monic) (hc : IsCoprime F E)
    {z l : ℕ} (hz : 1 ≤ z) (he : rough z E) (hl : l ≤ 1) (a : 𝓚)
    (D : ι → ℕ) (hd : ∀ i, z < D i) (k : ℕ) :
    |((siftedSlots D E F l a z).card:ℝ) - slotMain D E l * (singular z F * euler z)| ≤
      sieveError k z (uniformSlotError D E l z k) (slotMain D E l) F := by
  exact ap_sieve k z hz F (specified D E F l a) (fun x => F-slotProduct x)
    (by unfold uniformSlotError; positivity) (by unfold slotMain; positivity)
    (slot_test hm hc he hl a D hd k)

end
end OddGoldbach

end FFUnsigned

section FFRoughTools

/-!
Smooth and rough factors. For this construction the smooth cutoff
can be reduced until the whole sample is automatically prime to B.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open UniqueFactorizationMonoid

def smoothAt (a : ℕ) (F : Poly) : Prop :=
  ∀ P : Poly, P.Monic → Irreducible P → P ∣ F → P.natDegree ≤ a

variable {F G P B : Poly} {a b : ℕ}

theorem smoothAt.small (hf : F.Monic) (hd : F.natDegree ≤ a) : smoothAt a F :=
  fun _ _ _ h => (natDegree_le_of_dvd h hf.ne_zero).trans hd

theorem smoothAt.mul (hf : smoothAt a F) (hg : smoothAt a G) : smoothAt a (F*G) := by
  intro P hm hi hp
  exact (hi.prime.dvd_or_dvd hp).elim (hf P hm hi) (hg P hm hi)

theorem smoothAt.prod {ι : Type*} (T : Finset ι) (f : ι → Poly)
    (h : ∀ i ∈ T, smoothAt a (f i)) : smoothAt a (∏ i ∈ T, f i) := by
  induction T using Finset.induction_on with
  | empty => rw [prod_empty]; exact smoothAt.small monic_one (by simp)
  | @insert i T hn ih =>
    rw [prod_insert hn]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem smoothAt.coprime (hf : smoothAt a F) (hm : F.Monic) (hb : rough a B) :
    IsCoprime B F := by
  have hs (s : Multiset Poly) (ht : ∀ P ∈ s, IsCoprime B P) : IsCoprime B s.prod := by
    induction s using Multiset.induction_on with
    | empty => rw [Multiset.prod_zero]; exact isCoprime_one_right
    | @cons P s ih =>
      rw [Multiset.prod_cons]
      exact (ht P (Multiset.mem_cons_self _ _)).mul_right
        (ih fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ))
  rw [← monic_factorization hm]
  refine hs _ fun P hP => ?_
  obtain ⟨hp,hi,hd⟩ := (mem_factors hm.ne_zero).mp (Multiset.mem_toFinset.mpr hP)
  exact (hi.coprime_iff_not_dvd.mpr (hb P (mem_primeSet.mpr ⟨hp,hi,hf P hp hi hd⟩))).symm

theorem rough_mono {z : ℕ} (hr : rough z B) (h : a ≤ z) : rough a B :=
  fun P hp => hr P (primeSet_mono h hp)

theorem rough.mul (hf : rough a F) (hg : rough a G) : rough a (F*G) := by
  intro P hp h
  exact ((mem_primeSet.mp hp).2.1.prime.dvd_or_dvd h).elim (hf P hp) (hg P hp)

theorem rough_small (hc : rough a B) (hf : F.Monic) (hl : F.natDegree ≤ a) :
    IsCoprime B F := (smoothAt.small hf hl).coprime hf hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {x : ι → Poly}

theorem slot_smooth (hx : x ∈ slots D) (hd : ∀ i, D i ≤ a) :
    smoothAt a (slotProduct x) :=
  smoothAt.prod _ _ fun i _ => smoothAt.small (mem_slots.mp hx i).1
    ((mem_slots.mp hx i).2.2.le.trans (hd i))

theorem slot_coprime {I : Poly} (hb : rough a B) (hi : I.Monic)
    (hl : ∀ i, I.natDegree < D i) (hu : ∀ i, D i ≤ a) (hx : x ∈ slots D) :
    IsCoprime (B^2*I) (slotProduct x) := by
  apply IsCoprime.mul_left
  · exact ((slot_smooth hx hu).coprime (slot_degree hx).1 hb).pow_left
  · exact (rough_small (slot_rough hl hx) hi le_rfl).symm

end
end OddGoldbach

end FFRoughTools

end
