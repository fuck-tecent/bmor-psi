import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped ComplexConjugate Classical
namespace PrunedCoset
noncomputable section
variable {p n : ℕ} [Fact p.Prime]

abbrev V (p n : ℕ) := Fin n → ZMod p

def chi (z x : V p n) : ℂ := ZMod.stdAddChar (∑ i, z i * x i)
lemma chi_norm (z x : V p n) : ‖chi z x‖ = 1 := by
  simp [chi,ZMod.stdAddChar_apply]
lemma chi_plus (z x y : V p n) : chi z (x+y) = chi z x * chi z y := by
  simp only [chi,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]
lemma chi_sub (z x y : V p n) : chi z (x-y) = chi z x * conj (chi z y) := by
  rw [← Complex.inv_eq_conj (chi_norm z y)]
  simp only [chi,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv]
lemma chi_scalar (c : ZMod p) (z x : V p n) : chi z (c • x) = chi (c • z) x := by
  unfold chi
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring
lemma orth (x : V p n) :
    (∑ z, chi z x) = if x = 0 then (p:ℂ)^n else 0 := by
  split
  · subst x
    simp [chi,AddChar.map_zero_eq_one,ZMod.card]
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    let u : V p n := Pi.single i 1
    have hu : chi u x ≠ 1 := by
      unfold chi
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      apply ZMod.injective_stdAddChar.ne
      simpa [u,Pi.single_apply,ite_mul] using hi
    have he : (∑ z, chi z x) * chi u x = ∑ z, chi z x := by
      rw [sum_mul,← Equiv.sum_comp (Equiv.addRight u) (fun z => chi z x)]
      exact sum_congr rfl fun z _ => by
        change chi z x * chi u x = chi (z+u) x
        simp only [chi,Pi.add_apply,add_mul,sum_add_distrib,AddChar.map_add_eq_mul]
    exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,he,sub_self] :
      (∑ z, chi z x) * (chi u x-1) = 0)).resolve_right (sub_ne_zero.mpr hu)

def power (D : Finset (V p n)) (z : V p n) : ℝ := ‖∑ x ∈ D, chi z x‖^2

lemma power_zero (D : Finset (V p n)) : power D 0 = (D.card:ℝ)^2 := by
  simp [power,chi,AddChar.map_zero_eq_one]

lemma power_eq (D : Finset (V p n)) (z : V p n) :
    (power D z : ℂ) = ∑ t ∈ D ×ˢ D, chi z (t.1 - t.2) := by
  rw [power,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_product]
  simp only [chi_sub]
  rw [sum_mul]
  simp only [mul_sum]

lemma parseval (D : Finset (V p n)) :
    (∑ z, power D z) = (p:ℝ)^n * D.card := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,power_eq,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [sum_comm,sum_product]
  simp only [orth,sub_eq_zero,sum_ite_eq]
  rw [sum_congr rfl (fun x hx => ite_eq_left hx),sum_const,nsmul_eq_mul,mul_comm]

abbrev Space (p n : ℕ) [Fact p.Prime] := Submodule (ZMod p) (V p n)

def size (U : Space p n) : ℝ := Fintype.card U

lemma sz_pos (U : Space p n) : 0 < size U := by
  unfold size
  exact_mod_cast Fintype.card_pos

lemma sz_eq (U : Space p n) : size U = (p:ℝ)^Module.finrank (ZMod p) U := by
  rw [size,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card,Nat.cast_pow]

lemma sz_le (U : Space p n) : size U ≤ (p:ℝ)^n := by
  have h := Fintype.card_le_of_injective (fun u : U => (u:V p n)) Subtype.val_injective
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  unfold size
  exact_mod_cast h

def slice (D : Finset (V p n)) (U : Space p n) (x : V p n) :=
  D.filter (fun y => y-x ∈ U)

lemma slice_le (D : Finset (V p n)) (U : Space p n) (x : V p n) :
    ((slice D U x).card:ℝ) ≤ size U := by
  let f : ↥(slice D U x) → U := fun y => ⟨y.val-x,(mem_filter.mp y.property).2⟩
  have hi : Function.Injective f := by
    intro y z he
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe] at h
  exact Nat.cast_le.mpr h

def best (D : Finset (V p n)) (U : Space p n) (x : V p n) :=
  ∀ (W : Space p n) (y : V p n),
    ((slice D W y).card:ℝ)^2 * size U ≤ ((slice D U x).card:ℝ)^2 * size W

lemma pick (D : Finset (V p n)) : ∃ U x, best D U x := by
  let _ : Fintype (Space p n) :=
    Fintype.ofInjective (fun U : Space p n => (U : Set (V p n))) SetLike.coe_injective
  let f := fun q : Space p n × V p n => ((slice D q.1 q.2).card:ℝ)^2 / size q.1
  obtain ⟨q,_,h⟩ := exists_max_image univ f univ_nonempty
  exact ⟨q.1,q.2,fun W y => (div_le_div_iff₀ (sz_pos W) (sz_pos q.1)).mp
    (h (W,y) (mem_univ _))⟩

lemma gains (hp : 5 ≤ p) {D : Finset (V p n)} {U : Space p n} {x : V p n}
    (h : best D U x) {a : ℝ} (ha : 0 ≤ a)
    (hd : (p:ℝ)^n * (p:ℝ)^(-a) ≤ D.card) :
    ((n-Module.finrank (ZMod p) U : ℕ):ℝ) ≤ 2*a ∧
      (p:ℝ)^(-a) ≤ (slice D U x).card / size U := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : 0 < (p:ℝ) := by linarith
  have hm := sz_pos U
  have hs := slice_le D U x
  have htop := h ⊤ 0
  rw [show slice D ⊤ 0 = D by simp [slice]] at htop
  have hh : (p:ℝ)^n * ((p:ℝ)^(-a))^2 * size U ≤ ((slice D U x).card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)^n)
    calc
      _ = ((p:ℝ)^n * (p:ℝ)^(-a))^2 * size U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2) hm.le
      _ ≤ _ := htop
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (sz_le _) (sq_nonneg _)
  constructor
  · have hu : (p:ℝ)^n * ((p:ℝ)^(-a))^2 ≤ size U := by
      apply le_of_mul_le_mul_right _ hm
      exact hh.trans ((pow_le_pow_left₀ (by positivity) hs 2).trans (le_of_eq (sq _)))
    rw [sz_eq,← Real.rpow_natCast,← Real.rpow_mul_natCast hp0.le,← Real.rpow_add hp0,
      ← Real.rpow_natCast] at hu
    have hi := (Real.strictMono_rpow_of_base_gt_one hp1).le_iff_le.mp hu
    by_cases he : Module.finrank (ZMod p) U ≤ n
    · rw [Nat.cast_sub he]
      norm_num at hi
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),Nat.cast_zero]
      positivity
  · rw [le_div_iff₀ hm]
    have hl : ((p:ℝ)^(-a) * size U)^2 ≤ ((slice D U x).card:ℝ)^2 := by
      refine le_trans (b := size U * ((p:ℝ)^(-a))^2 * size U) (le_of_eq (by ring)) ?_
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sz_le U) (sq_nonneg _)) hm.le) hh
    nlinarith [Nat.cast_nonneg (α:=ℝ) (slice D U x).card]

def dot (z : V p n) : V p n →ₗ[ZMod p] ZMod p where
  toFun y := ∑ i, z i * y i
  map_add' := by intro a b; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro c a
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => by ring

def ann (U : Space p n) := univ.filter (fun z : V p n => ∀ u ∈ U, dot z u = 0)

lemma plane_size (U : Space p n) {z : V p n} (hz : z ∉ ann U) :
    (p:ℝ) * size (U ⊓ LinearMap.ker (dot z)) ≤ size U := by
  unfold ann at hz
  simp only [mem_filter,mem_univ,true_and] at hz
  push Not at hz
  obtain ⟨u,hu,hne⟩ := hz
  let H := U ⊓ LinearMap.ker (dot z)
  let e : ZMod p × H → U := fun a =>
    ⟨a.1 • u + a.2.val,U.add_mem (U.smul_mem _ hu) a.2.property.1⟩
  have hi : Function.Injective e := by
    rintro ⟨c,y⟩ ⟨d,w⟩ he
    have h : c • u + y.val = d • u + w.val := congrArg Subtype.val he
    have hy : dot z y.val = 0 := y.property.2
    have hw : dot z w.val = 0 := w.property.2
    have hm := congrArg (dot z) h
    rw [map_add,map_add,map_smul,map_smul,hy,hw,add_zero,add_zero,
      smul_eq_mul,smul_eq_mul] at hm
    have hcd := mul_right_cancel₀ hne hm
    subst d
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,ZMod.card] at h
  unfold size
  exact_mod_cast h

lemma fibre {D : Finset (V p n)} {U : Space p n} {x : V p n} (h : best D U x)
    {z : V p n} (hz : z ∉ ann U) (y : V p n) (hy : y ∈ slice D U x) :
    Real.sqrt p * (((slice D U x).filter (fun w => dot z w = dot z y)).card:ℝ) ≤
      (slice D U x).card := by
  let W := U ⊓ LinearMap.ker (dot z)
  have hsub : (slice D U x).filter (fun w => dot z w = dot z y) ⊆ slice D W y := by
    intro w hw
    obtain ⟨hw,hz⟩ := mem_filter.mp hw
    obtain ⟨hw,hu⟩ := mem_filter.mp hw
    have ht : w - y ∈ U := by
      have he := U.sub_mem hu (mem_filter.mp hy).2
      rwa [sub_sub_sub_cancel_right] at he
    exact mem_filter.mpr ⟨hw,ht,LinearMap.mem_ker.mpr (by rw [map_sub,hz,sub_self])⟩
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
    (Real.sqrt_nonneg _)).trans ?_
  have h2 : (Real.sqrt p * ((slice D W y).card:ℝ))^2 ≤ ((slice D U x).card:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (sz_pos U)
    rw [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ p),mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h W y) (by positivity : (0:ℝ) ≤ p)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (plane_size U hz) (sq_nonneg _)
  nlinarith [Nat.cast_nonneg (α:=ℝ) (slice D U x).card]

lemma scalar_orth (a : ZMod p) :
    (∑ t, ZMod.stdAddChar (a*t)) = if a = 0 then (p:ℂ) else 0 := by
  split
  · subst a
    simp [AddChar.map_zero_eq_one,ZMod.card]
  · rename_i hn
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hn)


lemma line_id (D : Finset (V p n)) (z : V p n) :
    ∑ c : ZMod p, power D (c • z) =
      (p:ℝ) * ∑ y ∈ D, ((D.filter (fun w => dot z w = dot z y)).card:ℝ) := by
  have he (y w : V p n) (c : ZMod p) :
      chi (c • z) (y-w) = ZMod.stdAddChar ((dot z y - dot z w)*c) := by
    rw [← map_sub,chi,mul_comm]
    change ZMod.stdAddChar _ = ZMod.stdAddChar (c * ∑ i, z i * (y-w) i)
    simp only [Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,power_eq]
  rw [sum_comm,sum_product,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [he,scalar_orth,sub_eq_zero,eq_comm (a := dot z y)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma line_bound {D : Finset (V p n)} {U : Space p n} {x : V p n} (h : best D U x)
    {z : V p n} (hz : z ∉ ann U) :
    ∑ c ∈ univ.erase (0 : ZMod p), power (slice D U x) (c • z) ≤
      ((p:ℝ)-1) * (((slice D U x).card:ℝ)^2 / Real.sqrt p) := by
  let S := slice D U x
  have hp := (Fact.out : p.Prime).pos
  have hs : 0 < Real.sqrt p := by positivity
  have hl := line_id S z
  rw [← add_sum_erase _ _ (mem_univ 0),zero_smul,power_zero] at hl
  have he : Real.sqrt p * (∑ y ∈ S, ((S.filter fun w => dot z w = dot z y).card:ℝ)) ≤
      (S.card:ℝ)^2 := by
    rw [mul_sum,sq]
    refine le_trans (sum_le_sum fun y hy => fibre h hz y hy) ?_
    rw [sum_const,nsmul_eq_mul]
  have h1 : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast hp)
  apply le_of_mul_le_mul_left _ hs
  rw [mul_left_comm (Real.sqrt p) ((p:ℝ)-1),mul_div_cancel₀ _ hs.ne']
  change Real.sqrt p * (∑ c ∈ univ.erase (0 : ZMod p), power S (c • z)) ≤
    ((p:ℝ)-1) * (S.card:ℝ)^2
  nlinarith only [congrArg (fun y : ℝ => Real.sqrt p * y) hl,
    mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ p),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (S.card:ℝ))]

lemma vanish {U : Space p n} {z v : V p n} (hz : z ∈ ann U) (hv : v ∈ U) : chi z v = 1 := by
  change ZMod.stdAddChar (dot z v) = 1
  rw [(mem_filter.mp hz).2 v hv,AddChar.map_zero_eq_one]

lemma ann_size (U : Space p n) : ((ann U).card:ℝ)*size U = (p:ℝ)^n := by
  have he (z : V p n) :
      (∑ v : U, chi z v.val) = if z ∈ ann U then (Fintype.card U:ℂ) else 0 := by
    split
    · rename_i hz
      simp [fun v : U => vanish hz v.property]
    · rename_i hz
      simp only [ann,mem_filter,mem_univ,true_and] at hz
      push Not at hz
      obtain ⟨u,hu,hne⟩ := hz
      have h1 : chi z u ≠ 1 := by
        rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
        exact ZMod.injective_stdAddChar.ne hne
      have ht : (∑ v : U, chi z v.val) * chi z u = ∑ v : U, chi z v.val := by
        rw [sum_mul,← Equiv.sum_comp (Equiv.addRight (⟨u,hu⟩ : U)) (fun v => chi z v.val)]
        exact sum_congr rfl fun v _ => (chi_plus z v.val u).symm
      exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,ht,sub_self] :
        (∑ v : U, chi z v.val) * (chi z u-1) = 0)).resolve_right (sub_ne_zero.mpr h1)
  apply Complex.ofReal_injective
  calc
    _ = ∑ z, ∑ v : U, chi z v.val := by
      simp only [he,size,Complex.ofReal_mul,Complex.ofReal_natCast]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [orth,Complex.ofReal_pow,Complex.ofReal_natCast]
      rw [sum_eq_single_of_mem (0:U) (mem_univ _)]
      · exact ite_eq_left rfl
      · exact fun v _ hv => ite_eq_right (fun heq => hv (Subtype.ext heq))

lemma ann_power (D : Finset (V p n)) {U : Space p n} (x : V p n)
    {z : V p n} (hz : z ∈ ann U) (c : ZMod p) :
    power (slice D U x) (c • z) = ((slice D U x).card:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [power_eq]
  have he (t : V p n × V p n) (ht : t ∈ slice D U x ×ˢ slice D U x) :
      chi (c • z) (t.1 - t.2) = 1 := by
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have hd := U.sub_mem (mem_filter.mp ha).2 (mem_filter.mp hb).2
    rw [sub_sub_sub_cancel_right] at hd
    rw [← chi_scalar,vanish hz (U.smul_mem c hd)]
  rw [sum_congr rfl he]
  simp [sq]

variable {r : ℕ}

def mass (S : Finset (V p n)) (c : Fin r → ZMod p) (z : V p n) :=
  ∏ i, power S (c i • z)

lemma mass_nn (S : Finset (V p n)) (c : Fin r → ZMod p) (z : V p n) :
    0 ≤ mass S c z := prod_nonneg fun _ _ => sq_nonneg _

def tail (S : Finset (V p n)) (U : Space p n) (c : Fin r → ZMod p) :=
  ∑ z ∈ univ \ ann U, mass S c z

lemma add_coeff {D : Finset (V p n)} {U : Space p n} {x : V p n} (h : best D U x)
    (c : Fin r → ZMod p) :
    let S := slice D U x
    ∃ t : ZMod p, t ≠ 0 ∧ tail S U (Fin.cons t c) ≤
      tail S U c * ((S.card:ℝ)^2 / Real.sqrt p) := by
  intro S
  let T := univ.erase (0 : ZMod p)
  let B := (S.card:ℝ)^2 / Real.sqrt p
  have hs : ∑ t ∈ T, tail S U (Fin.cons t c) ≤
      (T.card:ℝ) * (tail S U c * B) := by
    have hp := (Fact.out : p.Prime).pos
    have ht : (T.card:ℝ) = (p:ℝ)-1 := by
      unfold T
      rw [card_erase_of_mem (mem_univ _),
        card_univ,ZMod.card,Nat.cast_sub hp,Nat.cast_one]
    have he (t : ZMod p) (z : V p n) :
        mass S (Fin.cons t c) z = power S (t • z) * mass S c z := by
      simp [mass,Fin.prod_univ_succ]
    simp only [tail,he]
    rw [sum_comm,sum_mul,mul_sum,ht]
    refine sum_le_sum fun z hz => ?_
    rw [← sum_mul,mul_comm (mass S c z),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (line_bound h (mem_sdiff.mp hz).2) (mass_nn _ _ _)
  by_contra! hn
  have hl : ∑ _t ∈ T, tail S U c * B < ∑ t ∈ T, tail S U (Fin.cons t c) :=
    sum_lt_sum_of_nonempty (show T.Nonempty from ⟨1,by simp [T]⟩)
      fun t ht => hn t (mem_erase.mp ht).1
  rw [sum_const,nsmul_eq_mul] at hl
  exact hl.not_ge hs

lemma coefficients {D : Finset (V p n)} {U : Space p n} {x : V p n} (h : best D U x)
    (l : ℕ) :
    let S := slice D U x
    ∃ c : Fin (l+1) → ZMod p, (∀ i, c i ≠ 0) ∧
      tail S U c ≤ (p:ℝ)^n * S.card * ((S.card:ℝ)^2 / Real.sqrt p)^l := by
  intro S
  induction l with
  | zero =>
    refine ⟨fun _ => 1,fun _ => one_ne_zero,?_⟩
    simp only [tail,mass,one_smul,prod_const,card_univ,Fintype.card_fin,Nat.zero_add,pow_one,pow_zero,mul_one,← parseval]
    apply sum_le_sum_of_subset_of_nonneg sdiff_subset
    exact fun _ _ _ => sq_nonneg _
  | succ l ih =>
    obtain ⟨c,hc,ht⟩ := ih
    obtain ⟨t,hne,he⟩ := add_coeff h c
    refine ⟨Fin.cons t c,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hne
      · simpa using hc j
    · rw [pow_succ _ l,← mul_assoc]
      exact he.trans (mul_le_mul_of_nonneg_right ht (by positivity))

def pairs (S : Finset (V p n)) (c : Fin r → ZMod p) (v : V p n) :=
  (Fintype.piFinset (fun _ : Fin r => S ×ˢ S)).filter fun t =>
    (∑ i, c i • ((t i).1 - (t i).2)) = v

lemma count_le (S : Finset (V p n)) (c : Fin r → ZMod p) (v : V p n) :
    (pairs S c v).card ≤
      (univ.filter fun z : (Fin r → V p n) × (Fin r → V p n) =>
        (∀ i, z.1 i ∈ S ∧ z.2 i ∈ S) ∧ (∑ i, c i • (z.1 i - z.2 i)) = v).card := by
  let f (t : Fin r → V p n × V p n) := (fun i => (t i).1,fun i => (t i).2)
  apply card_le_card_of_injOn f
  · intro t ht
    change t ∈ pairs S c v at ht
    obtain ⟨hs,he⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,fun i => mem_product.mp (Fintype.mem_piFinset.mp hs i),he⟩
  · intro t _ u _ he
    exact funext fun i => Prod.ext (congrFun (congrArg Prod.fst he) i)
      (congrFun (congrArg Prod.snd he) i)

lemma chi_sum (z : V p n) (f : Fin r → V p n) (A : Finset (Fin r)) :
    chi z (∑ i ∈ A, f i) = ∏ i ∈ A, chi z (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [chi,AddChar.map_zero_eq_one]
  | @insert i A hi ih => rw [sum_insert hi,prod_insert hi,chi_plus,ih]

lemma inversion (S : Finset (V p n)) (c : Fin r → ZMod p) (v : V p n) :
    ∑ z, (mass S c z : ℂ) * conj (chi z v) =
      (((p:ℝ)^n * (pairs S c v).card:ℝ):ℂ) := by
  let A := Fintype.piFinset (fun _ : Fin r => S ×ˢ S)
  let g (t : Fin r → V p n × V p n) := ∑ i, c i • ((t i).1 - (t i).2)
  calc
    _ = ∑ z, ∑ t ∈ A, chi z (g t - v) := by
      refine sum_congr rfl fun z _ => ?_
      simp only [mass,Complex.ofReal_prod,power_eq,g,chi_sub z _ v,chi_sum,chi_scalar]
      rw [prod_univ_sum (fun _ : Fin r => S ×ˢ S)
        (fun i (t : V p n × V p n) => chi (c i • z) (t.1 - t.2)),sum_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [orth,sub_eq_zero]
      rw [← sum_filter,sum_const,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_natCast,Complex.ofReal_natCast,mul_comm]
      rfl

lemma enough (D : Finset (V p n)) {U : Space p n} (x : V p n) (c : Fin r → ZMod p)
    {v : V p n} (hv : v ∈ U) :
    let S := slice D U x
    tail S U c ≤ (ann U).card * (S.card:ℝ)^(2*r)/2 →
    (ann U).card * (S.card:ℝ)^(2*r)/2 ≤ (p:ℝ)^n * (pairs S c v).card := by
  intro S hc
  let f := fun z : V p n => (mass S c z : ℂ) * conj (chi z v)
  have hn : ‖∑ z ∈ univ \ ann U, f z‖ ≤ tail S U c := by
    apply le_trans (norm_sum_le _ _)
    apply le_of_eq
    refine sum_congr rfl fun z _ => ?_
    simp only [f,norm_mul,RCLike.norm_conj,chi_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mass_nn _ _ _)]
  have ha : ∑ z ∈ ann U, f z = (((ann U).card * (S.card:ℝ)^(2*r):ℝ):ℂ) := by
    have he (z : V p n) (hz : z ∈ ann U) :
        f z = (((S.card:ℝ)^(2*r):ℝ):ℂ) := by
      have hm : mass S c z = (S.card:ℝ)^(2*r) := by
        simp only [mass,S,ann_power D x hz,prod_const,card_univ,Fintype.card_fin,pow_mul]
      simp only [f,vanish hz hv,map_one,mul_one,hm]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  have ht : ∑ z, f z = (((p:ℝ)^n * (pairs S c v).card:ℝ):ℂ) := inversion S c v
  rw [← sum_sdiff (subset_univ (ann U)),ha] at ht
  have hl := (abs_le.mp (Complex.abs_re_le_norm (∑ z ∈ univ \ ann U, f z))).1
  have hh := congrArg Complex.re ht
  rw [Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at hh
  linarith only [hl,hh,hn,hc]

omit [Fact p.Prime] in
lemma decay (hp : 5 ≤ p) (a : ℝ) :
    2 * (p:ℝ)^a ≤ (Real.sqrt p)^(⌈2*a⌉₊+2) := by
  have hp1 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) ≤ p := by positivity
  rw [pow_add,Real.sq_sqrt hp0,mul_comm (2:ℝ)]
  refine mul_le_mul ?_ (by linarith) (by norm_num) (by positivity)
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp0]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.le_ceil (2*a)])

lemma tail_bound (hp : 5 ≤ p) {a : ℝ} (U : Space p n) (S : Finset (V p n))
    (h : (p:ℝ)^(-a) ≤ S.card / size U) :
    let l := ⌈2*a⌉₊+2
    (p:ℝ)^n * S.card * ((S.card:ℝ)^2 / Real.sqrt p)^l ≤
      (ann U).card * (S.card:ℝ)^(2*(l+1))/2 := by
  intro l
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [Real.rpow_neg hp0.le,inv_eq_one_div,div_le_div_iff₀ (by positivity) (sz_pos U),one_mul] at h
  have hh : 2 * size U ≤ S.card * (Real.sqrt p)^l := by
    calc
      _ ≤ 2 * (S.card * (p:ℝ)^a) := by gcongr
      _ = S.card * (2 * (p:ℝ)^a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (decay hp a) (by positivity)
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),pow_mul,pow_succ _ l,← ann_size U]
  have hh' := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ ((ann U).card:ℝ) * S.card * ((S.card:ℝ)^2)^l)
  linarith only [hh']

lemma main_bound (U : Space p n) (S : Finset (V p n)) (c : Fin r → ZMod p)
    (v : V p n) (hr : 0 < r)
    (h : (ann U).card * (S.card:ℝ)^(2*r)/2 ≤ (p:ℝ)^n * (pairs S c v).card) :
    ((S.card:ℝ)/size U)^(2*r) * size U^(2*r-1) / 2 ≤ ((pairs S c v).card:ℝ) := by
  have hp := (Fact.out : p.Prime).pos
  have hm := sz_pos U
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (p:ℝ)^n)
  refine le_trans (le_of_eq ?_) h
  have he : size U^(2*r) = size U * size U^(2*r-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [← ann_size U,div_pow,he]
  field_simp

end
end PrunedCoset
open PrunedCoset

theorem Conjectures.BenGreen.U4Pruning : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    let cnt := fun (r : ℕ) (D : Finset V) (c : Fin r → ZMod p) (v : V) =>
      let ok := fun z : (Fin r → V) × (Fin r → V) =>
        (∀ i, z.1 i ∈ D ∧ z.2 i ∈ D) ∧ (∑ i, c i • (z.1 i - z.2 i)) = v
      ((Finset.univ.filter ok).card : ℝ)
    ∀ (D : Finset V) (a : ℝ), 0 ≤ a → N * (p : ℝ)^(-a) ≤ D.card →
    let r := ⌈2*a⌉₊ + 3
    ∃ (U : Submodule (ZMod p) V) (x : V) (c : Fin r → ZMod p),
     ((n - Module.finrank (ZMod p) U : ℕ) : ℝ) ≤ 2*a ∧ (∀ i, c i ≠ 0) ∧
     let S := D.filter (fun y => y - x ∈ U)
     let M := (Fintype.card U : ℝ)
     let η := (S.card : ℝ) / M
     (p : ℝ)^(-a) ≤ η ∧ (∀ v ∈ U, η^(2*r) * M^(2*r-1) / 2 ≤ cnt r S c v)) := by
  intro p _ hp n V N cnt D a ha hd r
  obtain ⟨U,x,h⟩ := pick D
  obtain ⟨hdim,hden⟩ := gains hp h ha hd
  obtain ⟨c,hc,ht⟩ := coefficients h (⌈2*a⌉₊ + 2)
  refine ⟨U,x,c,hdim,hc,hden,?_⟩
  intro v hv
  have hb := enough D x c hv (ht.trans (tail_bound hp U (slice D U x) hden))
  have hm := main_bound U (slice D U x) c v (by omega) hb
  exact hm.trans (Nat.cast_le.mpr (count_le (slice D U x) c v))
