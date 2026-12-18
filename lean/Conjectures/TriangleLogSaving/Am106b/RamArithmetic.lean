import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Summable
namespace RamPrefix
open Finset
noncomputable section
open scoped Classical

def e (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

def residues (q : ℕ) := (Finset.Ico 1 q).filter (fun a => Nat.Coprime a q)

def shell (q n : ℕ) : ℂ := ∑ a ∈ residues q,
  e (2*Real.pi*a*n/q) / (1-e (-2*Real.pi*a/q))

def v (q : ℕ) : ℝ := if Squarefree q then 1/(q.totient:ℝ)^2 else 0

def B (Q n : ℕ) : ℂ := ∑ q ∈ Finset.Icc 2 Q, (v q:ℂ) * shell q n

def w (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1

def S (C : ℝ) (n : ℕ) : ℝ :=
  if Even n then 2*C*(∏ p ∈ n.primeFactors.erase 2, ((p:ℝ)-1)/((p:ℝ)-2)) else 0

def U (C : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, ((k:ℝ)-1)*(S C k-1))/(n:ℝ)

end
end RamPrefix

namespace RamPrefix
open Nat Finset Filter
noncomputable section

structure EulerData (f : ℕ → ℝ) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  mul : ∀ {m n : ℕ}, m.Coprime n → f (m*n) = f m * f n
  stop : ∀ {p k : ℕ}, p.Prime → 3 ≤ k → f (p^k) = 0
  bound : ∃ g : ℕ → ℝ, Summable g ∧ (∀ n, 0 ≤ g n) ∧
    ∀ {p : ℕ}, p.Prime → |f p| + |f (p^2)| ≤ g p

variable {f : ℕ → ℝ}

theorem EulerData.summable (h : EulerData f) : Summable (fun n => |f n|) := by
  obtain ⟨g,hg,hg₀,hg₁⟩ := h.bound
  have h₁ : |f 1| = 1 := by rw [h.one,abs_one]
  have h₂ : ∀ {m n : ℕ}, m.Coprime n → |f (m*n)| = |f m| * |f n| :=
    fun hmn => by rw [h.mul hmn,abs_mul]
  have h₃ {p : ℕ} (hp : p.Prime) :
      HasSum (fun k : ℕ => |f (p^k)|) (1 + |f p| + |f (p^2)|) := by
    have hm := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional ℕ) (f:=fun k : ℕ => |f (p^k)|) (s:=range 3)
      (fun k hk => by rw [h.stop hp (le_of_not_gt (mt mem_range.mpr hk)),abs_zero])
    simpa only [sum_range_succ,sum_range_zero,pow_zero,pow_one,h₁,zero_add] using hm
  have h₄ : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖|f (p^k)|‖) :=
    fun hp => (h₃ hp).summable.norm
  apply summable_of_sum_range_le (fun _ => abs_nonneg _) (c:=Real.exp (∑' n, g n))
  intro N
  have ht := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=fun n => |f n|) h₁ h₂ h₄ N).2
  let s := (range N).erase 0
  have hs (n : ℕ) (hn : n ∈ s) : n ∈ smoothNumbers N :=
    mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero (mem_erase.mp hn).1)
      (mem_range.mp (mem_erase.mp hn).2)
  let t := s.attach.image (fun n => (⟨n.val,hs _ n.property⟩ : smoothNumbers N))
  have he : (∑ n ∈ range N, |f n|) = ∑ n ∈ t, |f n| := by
    have hz : |f 0| = 0 := by rw [h.zero,abs_zero]
    unfold t
    rw [sum_image (by intro x _ y _ hxy; exact Subtype.ext (congrArg (fun t : smoothNumbers N => t.val) hxy))]
    change _ = ∑ n ∈ s.attach, |f n.val|
    rw [sum_attach s (fun n => |f n|)]
    exact (Finset.sum_erase (range N) (f:=fun n => |f n|) hz).symm
  rw [he]
  apply (ht.summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans
  rw [ht.tsum_eq]
  calc
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (g p) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact tsum_nonneg (fun _ => abs_nonneg _)
      · intro p hp
        have hp' := prime_of_mem_primesBelow hp
        rw [(h₃ hp').tsum_eq]
        linarith [hg₁ hp',Real.add_one_le_exp (g p)]
    _ ≤ _ := by
      rw [←Real.exp_sum]
      exact Real.exp_le_exp.mpr (hg.sum_le_tsum _ (fun _ _ => hg₀ _))

theorem EulerData.product (h : EulerData f) :
    HasProd (fun p : ℕ => if p.Prime then 1 + f p + f (p^2) else 1) (∑' n, f n) := by
  have ha : Summable (fun n => ‖f n‖) := by simpa only [Real.norm_eq_abs] using h.summable
  have ht := EulerProduct.eulerProduct_hasProd_mulIndicator h.one h.mul ha h.zero
  have he : (fun p : ℕ => if p.Prime then 1 + f p + f (p^2) else 1) =
      Set.mulIndicator {p | Nat.Prime p} (fun p : ℕ => ∑' k : ℕ, f (p^k)) := by
    funext p
    by_cases hp : p.Prime
    · rw [ite_eq_left hp,Set.mulIndicator_of_mem hp]
      have hm := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional ℕ) (f:=fun k : ℕ => f (p^k)) (s:=range 3)
        (fun k hk => h.stop hp (le_of_not_gt (mt mem_range.mpr hk)))
      simpa only [sum_range_succ,sum_range_zero,pow_zero,pow_one,h.one,zero_add] using hm.tsum_eq.symm
    · rw [ite_eq_right hp,Set.mulIndicator_of_notMem hp]
  exact he.symm ▸ ht

end
end RamPrefix

namespace RamPrefix
open Nat Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def sfprod (g : ℕ → ℝ) : ArithmeticFunction ℝ where
  toFun n := if Squarefree n then ∏ p ∈ n.primeFactors, g p else 0
  map_zero' := by simp

variable {p m n k : ℕ}

theorem sf_apply (g : ℕ → ℝ) (n : ℕ) :
    sfprod g n = if Squarefree n then ∏ p ∈ n.primeFactors, g p else 0 := rfl

theorem sf_mult (g : ℕ → ℝ) : (sfprod g).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [sf_apply]
  intro x y hx hy hxy
  simp only [sf_apply,Nat.squarefree_mul hxy,primeFactors_mul hx hy,
    prod_union hxy.disjoint_primeFactors]
  split_ifs <;> simp_all

theorem sf_prime (g : ℕ → ℝ) (hp : p.Prime) : sfprod g p = g p := by
  rw [sf_apply,ite_eq_left hp.prime.squarefree,hp.primeFactors,prod_singleton]

theorem sf_stop (g : ℕ → ℝ) (hp : p.Prime) (hk : 2 ≤ k) :
    sfprod g (p^k) = 0 := by
  rw [sf_apply,ite_eq_right]
  rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
  omega

theorem sf_div (g : ℕ → ℝ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, sfprod g d) = ∏ p ∈ n.primeFactors, (1+g p) := by
  have he : (∑ d ∈ n.divisors, sfprod g d) =
      ∑ d ∈ n.divisors with Squarefree d, sfprod g d := by
    apply (sum_subset (filter_subset _ _) _).symm
    intro i hi hie
    rw [sf_apply,ite_eq_right (fun h => hie (mem_filter.mpr ⟨hi,h⟩))]
  rw [he,sum_divisors_filter_squarefree hn,Nat.factors_eq,prod_one_add]
  change (∑ i ∈ n.primeFactors.powerset, sfprod g i.val.prod) = _
  apply sum_congr rfl
  intro t ht
  rw [t.prod_val,Function.id_def,(sf_mult g).map_prod_of_subset_primeFactors n t
    (mem_powerset.mp ht)]
  exact prod_congr rfl (fun _ hp => sf_prime g (prime_of_mem_primeFactors (mem_powerset.mp ht hp)))

def loc (p : ℕ) : ℝ := (p:ℝ)/((p:ℝ)-2)

def base := sfprod loc

def correction : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) * base

theorem base_mult : base.IsMultiplicative := sf_mult loc

theorem correction_mult : correction.IsMultiplicative :=
  (isMultiplicative_moebius.intCast).mul base_mult

theorem base_nonneg (n : ℕ) : 0 ≤ base n := by
  rw [base,sf_apply]
  split
  · apply prod_nonneg
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (by positivity) (sub_nonneg.mpr h)
  · exact le_rfl

theorem base_even (h : 2 ∣ n) : base n = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [base,sf_apply]
  split
  · exact prod_eq_zero (mem_primeFactors.mpr ⟨prime_two,h,hn⟩) (by norm_num [loc])
  · rfl

theorem base_div (hn : 0 < n) : (∑ d ∈ n.divisors, correction d) = base n :=
  (sum_eq_iff_sum_mul_moebius_eq (f:=fun d => correction d) (g:=fun d => base d)).mpr
    (fun _ _ => by simp only [correction,ArithmeticFunction.mul_apply,intCoe_apply]) _ hn

theorem correction_succ (hp : p.Prime) (k : ℕ) :
    correction (p^(k+1)) = base (p^(k+1)) - base (p^k) := by
  have ha := base_div (pow_pos hp.pos k)
  have hb := base_div (pow_pos hp.pos (k+1))
  rw [sum_divisors_prime_pow hp] at ha
  rw [sum_divisors_prime_pow hp,sum_range_succ,ha] at hb
  linarith

theorem correction_prime (hp : p.Prime) : correction p = loc p - 1 := by
  have h := correction_succ hp 0
  rw [pow_zero,pow_one,base_mult.map_one,base,sf_prime loc hp] at h
  exact h

theorem correction_sq (hp : p.Prime) : correction (p^2) = -loc p := by
  rw [correction_succ hp 1,pow_one,base,sf_stop loc hp (by decide),sf_prime loc hp,zero_sub]

theorem correction_stop (hp : p.Prime) (hk : 3 ≤ k) : correction (p^k) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [correction_succ hp,base,sf_stop loc hp (by omega),sf_stop loc hp (by omega),sub_zero]

theorem loc_bound (hp : p.Prime) : |loc p| ≤ 3 ∧ |loc p-1| ≤ 6 / (p:ℝ) := by
  by_cases h : p = 2
  · norm_num [loc,h]
  have h₃ : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le;omega)
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hd : 0 < (p:ℝ)-2 := by linarith
  unfold loc
  rw [abs_of_pos (by positivity : 0 < (p:ℝ)/(p-2)),div_le_iff₀ hd]
  have he : (p:ℝ)/(p-2)-1 = 2/(p-2) := by field_simp;ring
  rw [he,abs_of_pos (by positivity : 0 < (2:ℝ)/(p-2)),div_le_div_iff₀ hd hp₀]
  constructor <;> linarith

end
end RamPrefix

namespace RamPrefix
open Nat Finset ArithmeticFunction
noncomputable section

def twist (a : ArithmeticFunction ℝ) (s : ℝ) (n : ℕ) := a n / (n:ℝ)^s

variable {s : ℝ} {p n : ℕ}

theorem twist_mul {a : ArithmeticFunction ℝ} (ha : a.IsMultiplicative) (s : ℝ)
    {m n : ℕ} (hc : m.Coprime n) :
    twist a s (m*n) = twist a s m * twist a s n := by
  rw [twist,twist,twist,ha.2 hc,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem prime_rpow (hp : p.Prime) {x y : ℝ} (hxy : x ≤ y) :
    (p:ℝ)^x ≤ (p:ℝ)^y :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hxy

theorem base_data (hs : (3/2:ℝ) ≤ s) : EulerData (twist base s) := by
  refine ⟨by simp [twist],by simp [twist,base_mult.map_one],twist_mul base_mult s,?_,?_⟩
  · intro p k hp hk
    rw [twist,base,sf_stop loc hp (by omega),zero_div]
  · refine ⟨fun n => 3*(1/(n:ℝ)^(3/2:ℝ)),
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left 3,
      fun _ => by positivity,?_⟩
    intro p hp
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    dsimp only
    rw [twist,twist,base,sf_prime loc hp,sf_stop loc hp (by decide),zero_div,abs_zero, add_zero,abs_div,abs_of_pos (by positivity : 0 < (p:ℝ)^s),←mul_div_assoc,mul_one]
    exact div_le_div₀ (by norm_num) (loc_bound hp).1 (by positivity) (prime_rpow hp hs)

theorem corr_data (hs : (3/4:ℝ) ≤ s) : EulerData (twist correction s) := by
  refine ⟨by simp [twist],by simp [twist,correction_mult.map_one],
    twist_mul correction_mult s,?_,?_⟩
  · intro p k hp hk
    rw [twist,correction_stop hp hk,zero_div]
  refine ⟨fun n => 9*(1/(n:ℝ)^(3/2:ℝ)),
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left 9,
    fun _ => by positivity,?_⟩
  intro p hp
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [twist,twist,correction_prime hp,correction_sq hp,Nat.cast_pow,abs_div,abs_div,abs_neg,
    abs_of_pos (by positivity : 0 < (p:ℝ)^s),
    abs_of_pos (by positivity : 0 < ((p:ℝ)^2)^s)]
  have h₁ : |loc p-1| / (p:ℝ)^s ≤ 6/(p:ℝ)^(3/2:ℝ) := by
    apply (div_le_div_of_nonneg_right (loc_bound hp).2 (by positivity : 0 ≤ (p:ℝ)^s)).trans
    rw [show 6/(p:ℝ)/(p:ℝ)^s = 6/((p:ℝ)*(p:ℝ)^s) by ring]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have he : (p:ℝ) * (p:ℝ)^s = (p:ℝ)^(1+s) := by
      rw [Real.rpow_add hp₀,Real.rpow_one]
    rw [he]
    exact prime_rpow hp (by linarith)
  have h₂ : |loc p| / ((p:ℝ)^2)^s ≤ 3/(p:ℝ)^(3/2:ℝ) := by
    apply div_le_div₀ (by norm_num) (loc_bound hp).1 (by positivity)
    rw [←Real.rpow_natCast_mul hp₀.le]
    exact prime_rpow hp (by norm_num;linarith)
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

def weight (n : ℕ) := base n / (n:ℝ)^2

theorem weight_eq : weight = twist base 2 := by
  funext n
  rw [weight,twist,Real.rpow_two]

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  div_nonneg (base_nonneg n) (sq_nonneg _)

theorem weight_sum : Summable weight :=
  (base_data (by norm_num : (3/2:ℝ) ≤ 2)).summable.congr
    (fun n => by rw [←weight_eq,abs_of_nonneg (weight_nonneg n)])

theorem weight_pos : 0 < ∑' n, weight n := by
  have h := weight_sum.sum_le_tsum ({1} : Finset ℕ) (fun n _ => weight_nonneg n)
  rw [sum_singleton] at h
  exact lt_of_lt_of_le (by simp [weight,base_mult.map_one]) h

theorem correction_sum : Summable (fun n => |correction n| / (n:ℝ)^(3/4:ℝ)) :=
  (corr_data le_rfl).summable.congr (fun n => by
    rw [twist,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(3/4:ℝ))])

theorem corr_l1 : Summable (fun n => correction n / (n:ℝ)) := by
  apply Summable.of_norm
  apply (corr_data (by norm_num : (3/4:ℝ) ≤ 1)).summable.congr
  intro n
  rw [twist,Real.rpow_one,Real.norm_eq_abs]

theorem inverse_product : HasProd w (∑' n, weight n)⁻¹ := by
  have ht := (base_data (by norm_num : (3/2:ℝ) ≤ 2)).product
  have hn := weight_pos
  rw [weight_eq] at hn ⊢
  apply (ht.inv₀ hn.ne').congr_fun
  intro p
  unfold w
  by_cases hp : p.Prime
  · rw [ite_eq_left hp,twist,twist,base,sf_prime loc hp,sf_stop loc hp (by decide),zero_div, add_zero,Real.rpow_two]
    by_cases h : p = 2
    · norm_num [h,loc]
    have h₀ : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := hp.two_le;omega)
    rw [ite_eq_left (show p.Prime ∧ 2 < p from ⟨hp,by exact_mod_cast h₀⟩),loc]
    have hd : 0 < (p:ℝ)-2 := by linarith
    have hp₀ : 0 < (p:ℝ) := by linarith
    have ha : 0 < (p:ℝ)-1 := by linarith
    have hb : 0 < 1 + ((p:ℝ)/(p-2))/p^2 := by positivity
    field_simp
    ring
  · simp [hp]

theorem corr_value : (∑' n, correction n / (n:ℝ)) = (1/2:ℝ)*(∑' n, weight n) := by
  have ht := (corr_data (by norm_num : (3/4:ℝ) ≤ 1)).product
  have hs := (base_data (by norm_num : (3/2:ℝ) ≤ 2)).product
  have htw : twist correction 1 = (fun n => correction n / (n:ℝ)) := by
    funext n
    rw [twist,Real.rpow_one]
  rw [htw] at ht
  rw [weight_eq]
  apply ht.unique
  apply ((hasProd_ite_eq 2 (1/2:ℝ)).mul hs).congr_fun
  intro p
  by_cases hp : p.Prime
  · dsimp only
    rw [ite_eq_left hp,ite_eq_left hp,twist,twist,base,sf_prime loc hp,sf_stop loc hp (by decide),
      zero_div,add_zero,Real.rpow_two,correction_prime hp,correction_sq hp,Nat.cast_pow]
    by_cases h : p = 2
    · norm_num [loc,h]
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hd : 0 < (p:ℝ)-2 := by
      have h₁ : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := hp.two_le;omega)
      linarith
    rw [ite_eq_right h,one_mul,loc]
    field_simp
    ring
  · have h : p ≠ 2 := by rintro rfl;exact hp prime_two
    simp [hp,h]

end
end RamPrefix

namespace RamPrefix
open Nat Finset
noncomputable section

def twin : ℝ := (∑' n, weight n)⁻¹

theorem twin_pos : 0 < twin := inv_pos.mpr weight_pos

def mass (h : ℕ) : ℝ := if 2 ∣ h then twin * weight (h/2) else 0

theorem mass_even (d : ℕ) : mass (2*d) = twin * weight d := by
  rw [mass,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide)]

theorem mass_zero : mass 0 = 0 := by simp [mass,weight]

theorem mass_nonneg (h : ℕ) : 0 ≤ mass h := by
  rw [mass]
  split
  · exact mul_nonneg twin_pos.le (weight_nonneg _)
  · exact le_rfl

theorem mass_sum : HasSum mass 1 := by
  have hi : Function.Injective (fun d : ℕ => 2*d) := by intro a b hab;dsimp at hab;omega
  apply (hi.hasSum_iff _).mp
  · have he : mass ∘ (fun d : ℕ => 2*d) = (fun d => twin * weight d) :=
      funext (fun d => mass_even d)
    rw [he]
    have ht := weight_sum.hasSum.mul_left twin
    rwa [show twin * (∑' n, weight n) = 1 from inv_mul_cancel₀ weight_pos.ne'] at ht
  · intro h hh
    rw [mass,ite_eq_right]
    exact fun ⟨d,hd⟩ => hh ⟨d,hd.symm⟩

theorem mass_support {n : ℕ} (hn : mass n ≠ 0) : 2 ∣ n ∧ Squarefree n := by
  by_cases he : 2 ∣ n
  · refine ⟨he,?_⟩
    obtain ⟨d,rfl⟩ := he
    rw [mass_even,weight] at hn
    have ho : ¬ 2 ∣ d := by intro h; simp [base_even h] at hn
    have hs : Squarefree d := by
      by_contra h
      rw [base,sf_apply,ite_eq_right h,zero_div,mul_zero] at hn
      exact hn rfl
    exact (Nat.squarefree_mul (prime_two.coprime_iff_not_dvd.mpr ho)).mpr
      ⟨prime_two.prime.squarefree,hs⟩
  · exact (hn (by simp [mass,he])).elim

theorem sf_factor (n : ℕ) :
    base n / (n:ℝ) = sfprod (fun p => 1/((p:ℝ)-2)) n := by
  rw [base,sf_apply,sf_apply]
  split
  · rename_i h
    have he : (∏ p ∈ n.primeFactors, (p:ℝ)) = (n:ℝ) := by
      rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree h]
    rw [←he,←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (prime_of_mem_primeFactors hp).pos
    rw [loc,div_right_comm,div_self hp₀.ne']
  · exact zero_div _

theorem base_factor {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, base d / (d:ℝ)) =
      ∏ p ∈ n.primeFactors.erase 2, ((p:ℝ)-1)/((p:ℝ)-2) := by
  simp_rw [sf_factor]
  rw [sf_div _ hn]
  have he : (fun p : ℕ => 1 + 1 / ((p:ℝ)-2)) 2 = 1 := by norm_num
  rw [←prod_erase _ (f:=fun p : ℕ => 1 + 1 / ((p:ℝ)-2)) he]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := mem_erase.mp hp
  have hp₀ := (prime_of_mem_primeFactors hp₂).two_le
  have h : 0 < (p:ℝ)-2 := sub_pos.mpr
    (by exact_mod_cast (show 2 < p by omega))
  field_simp
  ring

theorem S_div {n : ℕ} (hn : 0 < n) :
    S twin n = ∑ d ∈ n.divisors, (d:ℝ)*mass d := by
  rw [S]
  by_cases he : 2 ∣ n
  · rw [ite_eq_left (even_iff_two_dvd.mpr he)]
    obtain ⟨m,rfl⟩ := he
    have hm : 0 < m := by omega
    rw [primeFactors_mul (by decide) hm.ne',prime_two.primeFactors,singleton_union,
      erase_insert_eq_erase,←base_factor hm.ne',mul_sum]
    rw [←sum_filter_of_ne (s:=(2*m).divisors) (f:=fun d => (d:ℝ)*mass d) (p:=fun d : ℕ => 2 ∣ d)
      (by intro d _ hd;exact (mass_support (right_ne_zero_of_mul hd)).1)]
    apply sum_bij (fun d _ => 2*d)
    · intro d hd
      exact mem_filter.mpr ⟨mem_divisors.mpr ⟨mul_dvd_mul_left 2 (dvd_of_mem_divisors hd),
        hn.ne'⟩,dvd_mul_right _ _⟩
    · intro a _ b _ hab
      omega
    · intro h hh
      obtain ⟨hh₁,⟨d,rfl⟩⟩ := mem_filter.mp hh
      exact ⟨d,mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        (dvd_of_mem_divisors hh₁),hm.ne'⟩,rfl⟩
    · intro d hd
      have h₀ : 0 < (d:ℝ) := by exact_mod_cast pos_of_mem_divisors hd
      rw [mass_even,weight,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
  · rw [ite_eq_right (fun h => he (even_iff_two_dvd.mp h))]
    symm
    apply sum_eq_zero
    intro d hd
    have h : ¬ 2 ∣ d := fun h => he (h.trans (dvd_of_mem_divisors hd))
    simp [mass,h]

end
end RamPrefix

namespace RamPrefix
open Nat Finset
noncomputable section

def atDiv (q h : ℕ) : ℝ := if q ∣ h then mass h else 0

def total (q : ℕ) : ℝ := ∑' h, atDiv q h

def trunc (D q : ℕ) : ℝ := ∑ h ∈ Icc 1 D, atDiv q h

variable {p q m n : ℕ}

theorem atDiv_pos (q h : ℕ) : 0 ≤ atDiv q h := by
  unfold atDiv
  split <;> first | exact mass_nonneg h | exact le_rfl

theorem atDiv_sum (q : ℕ) : Summable (atDiv q) := by
  apply mass_sum.summable.of_nonneg_of_le (atDiv_pos q)
  intro h
  unfold atDiv
  split
  · exact le_rfl
  · exact mass_nonneg h

theorem weight_mul (hc : m.Coprime n) : weight (m*n) = weight m*weight n := by
  rw [weight,weight,weight,base_mult.2 hc,Nat.cast_mul,mul_pow]
  ring

theorem mass_mul (hp : p.Prime) (hp₂ : p ≠ 2) :
    mass (p*n) = if p ∣ n then 0 else weight p * mass n := by
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    by_contra h
    exact hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul (mass_support h).2) hd
  rw [ite_eq_right hd]
  have hpc := hp.coprime_iff_not_dvd.mpr hd
  by_cases hn : 2 ∣ n
  · obtain ⟨d,rfl⟩ := hn
    rw [mul_left_comm, mass_even,mass_even,
      weight_mul (hpc.of_dvd_right (dvd_mul_left d 2))]
    ring
  · have hp' : ¬ 2 ∣ p :=
      prime_two.coprime_iff_not_dvd.mp (coprime_primes prime_two hp |>.mpr hp₂.symm)
    have h : ¬ 2 ∣ p*n := fun h => (prime_two.dvd_mul.mp h).elim hp' hn
    simp [mass,h,hn]

theorem total_mul (hp : p.Prime) (hp₂ : p ≠ 2) (hc : p.Coprime q) :
    total (p*q) = weight p * (total q - total (p*q)) := by
  have hi : Function.Injective (fun d => p*d) := fun _ _ h => mul_left_cancel₀ hp.ne_zero h
  have he : total (p*q) = ∑' n, atDiv (p*q) (p*n) := by
    symm
    apply hi.tsum_eq
    intro n hn
    change atDiv (p*q) n ≠ 0 at hn
    by_cases hd : p*q ∣ n
    · obtain ⟨d,rfl⟩ := hd
      exact ⟨q*d,(mul_assoc p q d).symm⟩
    · exact (hn (by simp [atDiv,hd])).elim
  have hsub (n : ℕ) : atDiv (p*q) (p*n) = weight p * (atDiv q n - atDiv (p*q) n) := by
    have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [atDiv,Nat.mul_dvd_mul_iff_left hp.pos,mass_mul hp hp₂,hiff]
    split_ifs <;> simp_all
  conv_lhs => rw [he]
  simp_rw [hsub]
  rw [((atDiv_sum q).sub (atDiv_sum (p*q))).tsum_mul_left,
    (atDiv_sum q).tsum_sub (atDiv_sum (p*q))]
  rfl

theorem total_two (hc : Nat.Coprime 2 q) : total (2*q) = total q := by
  unfold total
  apply tsum_congr
  intro n
  by_cases hn : mass n = 0
  · simp [atDiv,hn]
  have he := (mass_support hn).1
  have hi : 2*q ∣ n ↔ q ∣ n :=
    ⟨dvd_trans (dvd_mul_left _ _), hc.mul_dvd_of_dvd_of_dvd he⟩
  simp only [atDiv,hi]

theorem v_mul (hc : p.Coprime q) : v (p*q) = v p*v q := by
  simp only [v,Nat.squarefree_mul hc,Nat.totient_mul hc,Nat.cast_mul,mul_pow]
  split_ifs <;> simp_all [mul_comm]

theorem v_prime (hp : p.Prime) : v p = 1 / ((p:ℝ)-1)^2 := by
  rw [v,ite_eq_left hp.prime.squarefree,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,
    Nat.cast_one]

theorem total_v (q : ℕ) : total q = v q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hs : Squarefree q
    · by_cases hq : q = 1
      · subst q
        simpa [total,atDiv,v] using mass_sum.tsum_eq
      obtain ⟨p,hp,r,hqr⟩ := Nat.exists_prime_and_dvd hq
      subst q
      have hc := Nat.coprime_of_squarefree_mul hs
      have hr : 0 < r := Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne_zero)
      have hi := ih r (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr)
      rw [v_mul hc,v_prime hp]
      by_cases hp₂ : p = 2
      · subst p
        rw [total_two hc,hi]
        norm_num
      have he := total_mul hp hp₂ hc
      rw [hi,weight,base,sf_prime loc hp,loc] at he
      have h₀ : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := hp.two_le;omega)
      have hp₀ : 0 < (p:ℝ) := by linarith
      have hp₁ : 0 < (p:ℝ)-1 := by linarith
      have hd : 0 < (p:ℝ)-2 := by linarith
      field_simp at he ⊢
      linarith
    · rw [v,ite_eq_right hs,total]
      have hzero : atDiv q = fun _ => 0 := by
        funext h
        unfold atDiv
        split
        · rename_i hh
          by_contra hne
          exact hs (Squarefree.squarefree_of_dvd hh (mass_support hne).2)
        · rfl
      simp [hzero]

theorem trunc_range (D q : ℕ) : 0 ≤ trunc D q ∧ trunc D q ≤ v q := by
  rw [←total_v]
  exact ⟨sum_nonneg (fun _ _ => atDiv_pos _ _),
    (atDiv_sum q).sum_le_tsum _ (fun _ _ => atDiv_pos _ _)⟩

end
end RamPrefix

namespace RamPrefix
open Finset Filter
noncomputable section

def pot (q : ℕ) := v q ^ 2 * (q:ℝ)^(47/16:ℝ)

theorem v_stop {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : v (p^k) = 0 := by
  rw [v,ite_eq_right]
  rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
  omega

theorem pot_nonneg (q : ℕ) : 0 ≤ pot q := by unfold pot;positivity

theorem pot_data : EulerData pot := by
  refine ⟨by norm_num [pot,v],by norm_num [pot,v],?_,?_,?_⟩
  · intro m n h
    rw [pot,pot,pot,v_mul h,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
    ring
  · intro p k hp hk
    rw [pot,v_stop hp (by omega),zero_pow (by decide : 2 ≠ (0:ℕ)),zero_mul]
  refine ⟨fun n => 16*(1/(n:ℝ)^(17/16:ℝ)),
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 17/16)).mul_left 16,
    fun _ => by positivity,?_⟩
  intro p hp
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p:ℝ) := by linarith
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  dsimp only
  rw [abs_of_nonneg (pot_nonneg _),abs_of_nonneg (pot_nonneg _),pot,pot,v_prime hp,
    v_stop hp (by decide),zero_pow (by decide : 2 ≠ (0:ℕ)),zero_mul,add_zero,←mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity),mul_assoc,←Real.rpow_add hp₀]
  have he : (p:ℝ)^((47/16:ℝ)+17/16) = (p:ℝ)^4 := by
    rw [show (47/16:ℝ)+17/16 = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [he]
  have h₃ := pow_le_pow_left₀ hp₀.le (show (p:ℝ) ≤ 2*(p-1) by linarith) 4
  field_simp
  linarith

theorem pot_sum : Summable pot :=
  pot_data.summable.congr (fun q => abs_of_nonneg (pot_nonneg q))

def budget := ∑' q, pot q

theorem budget_pos : 0 ≤ budget := tsum_nonneg pot_nonneg

def delta (D Q q : ℕ) := trunc D q - if q ≤ Q then v q else 0

theorem delta_bound (D Q q : ℕ) : |delta D Q q| ≤ v q := by
  have h := trunc_range D q
  rw [abs_le,delta]
  split <;> constructor <;> linarith [h.1,h.2]

theorem delta_sq (D Q q : ℕ) : delta D Q q ^ 2 ≤ v q ^ 2 :=
  sq_le_sq.mpr ((delta_bound _ _ _).trans (le_abs_self _))

theorem off_power {D Q : ℕ} :
    (∑ q ∈ Icc 2 D, delta D Q q ^ 2 * (q:ℝ)^3) ≤ budget * (D:ℝ)^(1/16:ℝ) := by
  calc
    _ ≤ ∑ q ∈ Icc 2 D, pot q * (D:ℝ)^(1/16:ℝ) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
      have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
      have he : (q:ℝ)^3 = (q:ℝ)^(47/16:ℝ)*(q:ℝ)^(1/16:ℝ) := by
        rw [←Real.rpow_add hq₀,show (47/16:ℝ)+1/16 = ((3:ℕ):ℝ) by norm_num,
          Real.rpow_natCast]
      rw [he,←mul_assoc,pot]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (delta_sq _ _ _) (by positivity))
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq₂) (by norm_num))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (pot_sum.sum_le_tsum _ (fun q _ => pot_nonneg q))
        (by positivity)

theorem trunc_lim (q : ℕ) : Tendsto (fun D => trunc D q) atTop (nhds (v q)) := by
  have ht := (atDiv_sum q).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [←total_v]
  apply ht.congr'
  filter_upwards with D
  change (∑ h ∈ range (D+1), atDiv q h) = _
  have hz : atDiv q 0 = 0 := by simp [atDiv,mass_zero]
  rw [←sum_erase _ hz,trunc]
  congr 1
  ext i
  simp
  omega

theorem diag_limit : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ Q : ℕ, M ≤ Q →
    ∀ᶠ D : ℕ in atTop, (∑ q ∈ Icc 2 D, delta D Q q ^ 2 * (q:ℝ)^2) ≤ ε := by
  intro ε he
  have ht : Tendsto (fun N : ℕ => ∑ q ∈ range N, pot q) atTop (nhds budget) :=
    pot_sum.hasSum.tendsto_sum_nat
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually
    (lt_mem_nhds (show budget-ε/2 < budget by linarith)))
  refine ⟨M,?_⟩
  intro Q hQ
  have hl : Tendsto (fun D => ∑ q ∈ range (Q+1),
      (trunc D q - v q)^2 * (q:ℝ)^2) atTop (nhds 0) := by
    simpa using tendsto_finsetSum (range (Q+1))
      (fun q _ => (((trunc_lim q).sub_const (v q)).pow 2).mul_const ((q:ℝ)^2))
  filter_upwards [hl.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity)),
    eventually_ge_atTop (Q+1)] with D hD hQD
  have hlow := hM (Q+1) (by omega)
  let f : ℕ → ℝ := fun q => delta D Q q ^ 2 * (q:ℝ)^2
  have hf₀ : ∀ q, 0 ≤ f q := fun q => by dsimp [f]; positivity
  have hsub : Icc 2 D ⊆ range (D+1) :=
    fun _ hq => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hq).2)
  apply (sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun _ _ _ => hf₀ _)).trans
  rw [←sum_range_add_sum_Ico f (show Q+1 ≤ D+1 by omega)]
  have hlo : (∑ q ∈ range (Q+1), f q) < ε/2 := by
    apply lt_of_eq_of_lt _ hD
    exact sum_congr rfl (fun q hq => by
      dsimp [f,delta]; rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hq))])
  have hhi : (∑ q ∈ Ico (Q+1) (D+1), f q) ≤ budget - ∑ q ∈ range (Q+1), pot q := by
    apply le_trans _ (sub_le_sub_right (pot_sum.sum_le_tsum (range (D+1))
      (fun q _ => pot_nonneg q)) (∑ q ∈ range (Q+1), pot q))
    rw [←sum_Ico_eq_sub pot (show Q+1 ≤ D+1 by omega)]
    apply sum_le_sum
    intro q hq
    have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by have := (mem_Ico.mp hq).1;omega)
    unfold f pot
    apply mul_le_mul (delta_sq _ _ _) _ (by positivity) (sq_nonneg _)
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hq₁ (by norm_num)
  linarith

end
end RamPrefix
