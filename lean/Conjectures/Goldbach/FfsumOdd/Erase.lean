import Conjectures.Goldbach.FfsumOdd.WindowSupply
import Conjectures.Goldbach.FfsumOdd.JetCells
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.UnitWindows
import Conjectures.Goldbach.FfsumOdd.RegularData
import Conjectures.Goldbach.FfsumOdd.DirectionMean

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFInserted in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFBoxSplit

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

variable {E B I A : Poly} {a j h : ℕ}

theorem critical_unit (hr : regularSample B a (wronskian B A)) : IsCoprime B A := by
  obtain ⟨u,v,e⟩ := hr.1
  refine ⟨u+v*derivative A,-v*derivative B,?_⟩
  unfold wronskian Polynomial.wronskian at e
  linear_combination e

def partCount (B E : Poly) (a h : ℕ) (u : BoxData I j) (z : AdjoinRoot E) : ℕ :=
  ((partBox E u z h).filter fun Y => regularSample B a (wronskian B Y)).card

theorem sample_count [Fintype (AdjoinRoot E)ˣ] (hd : E ∣ B)
    (u : BoxData I j) (a h : ℕ) :
    (sampleIn B a h u).card = ∑ z : (AdjoinRoot E)ˣ, partCount B E a h u z.val := by
  let S := sampleIn B a h u
  let T : Finset (AdjoinRoot E) := univ.image (fun z : (AdjoinRoot E)ˣ => z.val)
  have hh : Set.MapsTo (AdjoinRoot.mk E) ↑S ↑T := by
    intro Y hY
    have hb := critical_unit (B := B) (A := Y) (a := a) (mem_filter.mp hY).2
    obtain ⟨w,rfl⟩ := hd
    have he := (IsCoprime.mul_left_iff.mp hb).1
    exact mem_image.mpr ⟨residueUnit (𝓚) Y E he.symm,mem_univ _,residueUnit_val _ _ _ _⟩
  rw [card_eq_sum_card_fiberwise hh]
  unfold T
  rw [sum_image (fun _ _ _ _ hh => Units.ext hh)]
  refine sum_congr rfl fun z _ => ?_
  unfold partCount partBox S sampleIn
  rw [filter_filter,filter_filter]
  exact congrArg Finset.card (filter_congr fun _ _ => and_comm)

def applyDigits (v : (AdjoinRoot I)ˣ × unitsAt (𝓚) j) (u : BoxData I j) :
    BoxData I j := (v.1.val*u.1,v.2*u.2)

def sampleScore (B : Poly) (a h : ℕ) (u : BoxData I j) (t : DoubleRay E I j) : ℕ :=
  partCount B E a h (applyDigits t.2 u) t.1.val

theorem sampleScore_le (he : E.Monic) (hi : I.Monic) (hc : IsCoprime E I)
    (hh : j+I.natDegree+E.natDegree ≤ h) (B : Poly) (a : ℕ)
    (u : BoxData I j) (t : DoubleRay E I j) :
    sampleScore B a h u t ≤ 𝓺^(h-j-I.natDegree-E.natDegree) := by
  unfold sampleScore partCount
  exact (card_filter_le _ _).trans (partBox_card he hi hc hh _ _).le

theorem score_average [Fintype (AdjoinRoot E)ˣ]
    [Fintype ((AdjoinRoot I)ˣ × unitsAt (𝓚) j)]
    (he : E.Monic) (hd : E ∣ B) (hh : j+I.natDegree+E.natDegree ≤ h)
    (u : BoxData I j) {U H : ℕ}
    (hb : ∀ v : BoxData I j, U*𝓺^(h-j-I.natDegree) ≤ H*(sampleIn B a h v).card) :
    U*𝓺^(h-j-I.natDegree-E.natDegree)*Fintype.card (DoubleRay E I j) ≤
      H*∑ t : DoubleRay E I j, sampleScore B a h u t := by
  have hp : Fintype.card (AdjoinRoot E)ˣ ≤ 𝓺^E.natDegree := by
    rw [← Nat.card_eq_fintype_card]
    exact phi_le he
  let T := (AdjoinRoot I)ˣ × unitsAt (𝓚) j
  rw [Fintype.sum_prod_type,sum_comm,Fintype.card_prod,← mul_assoc,mul_sum,mul_comm _ (Fintype.card T),
    ← smul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun v _ => ?_
  calc
    _ ≤ U*𝓺^(h-j-I.natDegree-E.natDegree)*𝓺^E.natDegree := Nat.mul_le_mul_left _ hp
    _ = U*𝓺^(h-j-I.natDegree) := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
    _ ≤ _ := by
      have ht := hb (applyDigits v u)
      rw [sample_count hd] at ht
      exact ht

end
end OddGoldbach

end FFBoxSplit

section FFFactorBox

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet

variable {E I A R : Poly} {h j : ℕ}

def rootRay (E I : Poly) (j : ℕ) (z : (AdjoinRoot E)ˣ) : DoubleRay E I j := (z,1)

def withProduct (E I : Poly) (j : ℕ) (z : (AdjoinRoot E)ˣ)
    (hr : R.Monic ∧ IsCoprime R (E*I)) : DoubleRay E I j :=
  rootRay E I j z * splitRay E I j (mixedRayAt (𝓚) j (E*I) ⟨R,hr⟩)

theorem product_labels (z : (AdjoinRoot E)ˣ) (hr : R.Monic ∧ IsCoprime R (E*I))
    (ha : A.Monic) (u : BoxData I j) :
    let t := withProduct E I j z hr
    (digits I j (A*R) = applyDigits t.2 u ∧ AdjoinRoot.mk E (A*R) = t.1.val) ↔
      digits I j A = u ∧ AdjoinRoot.mk E A = z.val := by
  obtain ⟨he,hi,hh⟩ := split_eval hr j
  let v := splitRay E I j (mixedRayAt (𝓚) j (E*I) ⟨R,hr⟩)
  change (digits I j (A*R) = applyDigits ((1 : (AdjoinRoot I)ˣ × unitsAt (𝓚) j)*v.2) u ∧
    AdjoinRoot.mk E (A*R) = (z*v.1).val) ↔ _
  rw [one_mul,digits,applyDigits,Prod.mk.injEq,map_mul,map_mul,high_mul j ha hr.1,
    ← he,← hi,← hh,Units.val_mul,digits,Prod.ext_iff]
  dsimp only
  rw [mul_comm v.2.1.val,mul_comm v.2.2]
  exact and_congr (and_congr v.2.1.isUnit.mul_left_inj (mul_left_inj _))
    v.1.isUnit.mul_left_inj

theorem product_box (z : (AdjoinRoot E)ˣ) (hr : R.Monic ∧ IsCoprime R (E*I))
    (u : BoxData I j) (P : Poly → Prop) (h : ℕ) :
    let t := withProduct E I j z hr
    ((partBox E u z.val h).filter fun A => P (A*R)).card =
      ((partBox E (applyDigits t.2 u) t.1.val (h+R.natDegree)).filter
        fun Y => P Y ∧ R ∣ Y).card := by
  dsimp only
  apply card_bij (fun A _ => A*R)
  · intro A hA
    obtain ⟨hA,hp⟩ := mem_filter.mp hA
    obtain ⟨ha,hl⟩ := mem_partBox.mp hA
    exact mem_filter.mpr ⟨mem_partBox.mpr ⟨monicAt_mul ha ⟨hr.1,rfl⟩,
      (product_labels z hr ha.1 u).mpr hl⟩,hp,dvd_mul_left _ _⟩
  · intro A _ C _ he
    exact mul_right_cancel₀ hr.1.ne_zero he
  · intro Y hY
    obtain ⟨hY,hp,⟨A,rfl⟩⟩ := mem_filter.mp hY
    obtain ⟨ha,hl⟩ := mem_partBox.mp hY
    have hm := Polynomial.Monic.of_mul_monic_left hr.1 ha.1
    have hd := ha.2
    rw [natDegree_mul hr.1.ne_zero hm.ne_zero] at hd
    rw [mul_comm] at hl hp
    exact ⟨A,mem_filter.mpr ⟨mem_partBox.mpr ⟨⟨hm,by omega⟩,
      (product_labels z hr hm u).mp hl⟩,hp⟩,mul_comm _ _⟩

end
end OddGoldbach

end FFFactorBox

section CriticalErase

/-!
# 在取临界值时删除乘数整除条件

令 R 平方自由且与 BI 互素。平移量 BI z³ 在模 R 意义下恰好
不重不漏地给出所有余数。因此任意对此平移稳定的有限集，恰有
𝓺^(−deg R) 的比例是 R 的倍数。若 I 也是特征次幂，该结论对任意
附加的临界值条件仍成立。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {R D B M : Poly}

/-- 模平方自由 R 的特征次幂平移在短窗口上没有碰撞。 -/
theorem cube_mod_injective (hr : R ≠ 0) (hs : Squarefree R) (hc : IsCoprime R D)
    {x y : Poly} (hx : x ∈ vectors R.natDegree) (hy : y ∈ vectors R.natDegree)
    (h : R ∣ D*x^𝓹-D*y^𝓹) : x = y := by
  rw [← mul_sub,← sub_pow_char] at h
  have hd : R ∣ x-y := (hs.dvd_pow_iff_dvd (char_pos.ne')).mp
    (hc.dvd_of_dvd_mul_left h)
  apply sub_eq_zero.mp
  by_contra hne
  have hl := mem_vectors.mp (vector_sub hx hy)
  rw [← degree_eq_natDegree hr] at hl
  exact hl.not_ge (degree_le_of_dvd hd hne)

/-- 窗口大小与余类环相同，故每个余类都由一个短平移量代表。 -/
theorem cube_mod_onto (hr : R ≠ 0) (hs : Squarefree R) (hc : IsCoprime R D)
    (t : Poly) : ∃ x ∈ vectors R.natDegree, R ∣ t-D*x^𝓹 := by
  let E := (AdjoinRoot.powerBasis hr).basis.equivFun
  let : Fintype (AdjoinRoot R) := Fintype.ofEquiv _ E.symm.toEquiv
  let code := fun x : Poly => AdjoinRoot.mk R (D*x^𝓹)
  have hinj : Set.InjOn code ↑(vectors R.natDegree) := by
    intro x hx y hy he
    apply cube_mod_injective hr hs hc hx hy
    rw [← AdjoinRoot.mk_eq_zero,map_sub,sub_eq_zero]
    exact he
  have hon : (vectors R.natDegree).image code = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr hinj,card_vectors,card_univ,Fintype.card_congr E.toEquiv,
      Fintype.card_fun,order_card,Fintype.card_fin,AdjoinRoot.powerBasis_dim]
  obtain ⟨x,hx,he⟩ := mem_image.mp (show AdjoinRoot.mk R t ∈ (vectors R.natDegree).image code
    from hon.symm ▸ mem_univ _)
  refine ⟨x,hx,?_⟩
  rw [← AdjoinRoot.mk_eq_zero,map_sub,sub_eq_zero]
  exact he.symm

/-- 任意平移稳定的有限集中，每个 R 的倍数对应 𝓺^deg R 个元素。 -/
theorem erase_divisor (hr : R ≠ 0) (hs : Squarefree R) (hc : IsCoprime R D)
    (S : Finset Poly)
    (hS : ∀ g ∈ S, ∀ x ∈ vectors R.natDegree, g + D*x^𝓹 ∈ S) :
    (S.filter fun g => R ∣ g).card * 𝓺^R.natDegree = S.card := by
  rw [← card_vectors,← card_product]
  apply card_bij (fun t _ => t.1 + D*t.2^𝓹)
  · intro t ht
    obtain ⟨hg,hx⟩ := mem_product.mp ht
    exact hS _ (mem_filter.mp hg).1 _ hx
  · intro t ht w hw he
    obtain ⟨hg,hx⟩ := mem_product.mp ht
    obtain ⟨hh,hy⟩ := mem_product.mp hw
    have hd : R ∣ D*t.2^𝓹-D*w.2^𝓹 := by
      rw [show D*t.2^𝓹-D*w.2^𝓹 = w.1-t.1 by linear_combination he]
      exact dvd_sub (mem_filter.mp hh).2 (mem_filter.mp hg).2
    have hxy := cube_mod_injective hr hs hc hx hy hd
    rw [hxy] at he
    exact Prod.ext (add_right_cancel he) hxy
  · intro g hg
    obtain ⟨x,hx,hd⟩ := cube_mod_onto hr hs hc g
    have hnx : -x ∈ vectors R.natDegree := mem_vectors.mpr (by
      rw [degree_neg]; exact mem_vectors.mp hx)
    have hg' : g-D*x^𝓹 ∈ S := by
      have he : g + D*(-x)^𝓹 = g-D*x^𝓹 := by rw [char_odd.neg_pow,mul_neg,sub_eq_add_neg]
      rw [← he]
      exact hS _ hg _ hnx
    exact ⟨(g-D*x^𝓹,x),mem_product.mpr ⟨mem_filter.mpr ⟨hg',hd⟩,hx⟩,sub_add_cancel _ _⟩

/-- 平移方向为 B M³ z³ 时，删除 R 整除不改变任何临界值事件的相对质量。 -/
theorem erase_critical_divisor (hr : R ≠ 0) (hs : Squarefree R) (hc : IsCoprime R (B*M^𝓹))
    (S : Finset Poly)
    (hS : ∀ g ∈ S, ∀ x ∈ vectors R.natDegree, g + B*M^𝓹*x^𝓹 ∈ S)
    (P : Poly → Prop) :
    (S.filter fun g => P (wronskian B g) ∧ R ∣ g).card * 𝓺^R.natDegree =
      (S.filter fun g => P (wronskian B g)).card := by
  rw [← filter_filter]
  apply erase_divisor hr hs hc
  intro g hg x hx
  obtain ⟨hg,hp⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨hS g hg x hx,?_⟩
  rw [mul_assoc B,← mul_pow,wronskian_translate,derivative_flat,mul_zero,add_zero]
  exact hp

end
end OddGoldbach.Critical

end CriticalErase

section FFEraseBox

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

variable {E B I M R A : Poly} {j h a : ℕ}

theorem part_add {z : AdjoinRoot E} {u : BoxData I j}
    (ha : A ∈ partBox E u z h) {g : Poly}
    (hd : E ∣ g) (hi : I ∣ g) (hj : j ≤ h) (hg : g ∈ vectors (h-j)) :
    A+g ∈ partBox E u z h := by
  obtain ⟨hm,rfl,rfl⟩ := mem_partBox.mp ha
  have hgm := mem_vectors.mp hg
  have ht := monicAt_add hm (hgm.trans_le (by exact_mod_cast Nat.sub_le h j))
  rw [mem_partBox,digits_eq ht hm hj,AdjoinRoot.mk_eq_mk,add_sub_cancel_left]
  exact ⟨ht,⟨hi,hgm⟩,hd⟩

theorem cube_room (hb : B.Monic) (hm : M.Monic)
    (hh : j+B.natDegree+(M^𝓹).natDegree+𝓹*R.natDegree ≤ h)
    {x : Poly} (hx : x ∈ vectors R.natDegree) : B*M^𝓹*x^𝓹 ∈ vectors (h-j) := by
  by_cases hz : x = 0
  · simp [hz,mem_vectors,char_pos.ne']
  have hnn := (hb.mul (hm.pow 𝓹)).ne_zero
  have hk := mem_vectors.mp hx
  rw [degree_eq_natDegree hz] at hk
  norm_cast at hk
  rw [mem_vectors,degree_eq_natDegree (mul_ne_zero hnn (pow_ne_zero _ hz)),
    natDegree_mul hnn (pow_ne_zero _ hz),natDegree_mul hb.ne_zero (hm.pow _).ne_zero,
    natDegree_pow x]
  norm_cast
  have := Nat.mul_lt_mul_of_pos_left hk char_pos
  omega

def pickedCount (B R E : Poly) (a h : ℕ) (u : BoxData I j) (z : AdjoinRoot E) : ℕ :=
  ((partBox E u z h).filter fun C => regularSample B a (wronskian B (C*R))).card

theorem selected_count (hb : B.Monic) (hm : M.Monic) (hd : E ∣ B)
    (hr : R.Monic ∧ IsCoprime R (E*M^𝓹)) (hs : Squarefree R)
    (hc : IsCoprime R (B*M^𝓹))
    (hh : j+B.natDegree+(M^𝓹).natDegree+(𝓹-1)*R.natDegree ≤ h)
    (z : (AdjoinRoot E)ˣ) (u : BoxData (M^𝓹) j) (a : ℕ) :
    pickedCount B R E a h u z.val * 𝓺^R.natDegree =
      sampleScore B a (h+R.natDegree) u (withProduct E (M^𝓹) j z hr) := by
  unfold pickedCount
  rw [product_box z hr u (fun Y => regularSample B a (wronskian B Y))]
  refine erase_critical_divisor hr.1.ne_zero hs hc _ ?_ (regularSample B a)
  intro g hg x hx
  exact part_add hg (hd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
    ((dvd_mul_left _ _).trans (dvd_mul_right _ _)) (by omega) (cube_room hb hm (by have hg := congrArg (· * R.natDegree) char_pred; rw [add_mul,one_mul] at hg; omega) hx)

end
end OddGoldbach

end FFEraseBox

section FFConvolution

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet

variable {G : Type*} [CommGroup G] [Fintype G]

def shiftTest (a f : G → ℂ) (z : G) : ℂ :=
  (∑ x : G, a x*f (z*x)) - (∑ x : G, a x)*(∑ x : G, f x)/Fintype.card G

theorem shiftTest_one (a f : G → ℂ) : coefficient (shiftTest a f) 1 = 0 := by
  have hc : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [coefficient,MonoidHom.one_apply,inv_one,Units.val_one,mul_one,shiftTest,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_comm,mul_div_cancel₀ _ hc]
  simp_rw [← mul_sum]
  have he (x : G) : (∑ z : G, f (z*x)) = ∑ z : G, f z := Equiv.sum_comp (Equiv.mulRight x) f
  simp_rw [he,← sum_mul,sub_self]

theorem shiftTest_nontrivial (a f : G → ℂ) {χ : G →* ℂˣ} (hχ : χ ≠ 1) :
    coefficient (shiftTest a f) χ = coefficient f χ * rayMoment a χ := by
  have hzero (b : ℂ) : coefficient (fun _ : G => b) χ = 0 := by
    by_contra hn
    apply hχ
    apply MonoidHom.ext
    intro z
    exact nonzero_restrict ⊤ (fun _ => b) 1 (by simp) hn ⟨z,trivial⟩
  unfold coefficient at hzero ⊢
  simp only [shiftTest,sub_mul,sum_sub_distrib,hzero,sub_zero]
  conv_lhs => simp only [sum_mul]
  rw [sum_comm,rayMoment,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight x) (fun z => f z * (↑((χ z)⁻¹):ℂ)),sum_mul]
  refine sum_congr rfl fun z _ => ?_
  change _ = f (z*x) * (↑((χ (z*x))⁻¹):ℂ) * (a x*(χ x:ℂ))
  simp only [map_mul,mul_inv_rev,Units.val_mul]
  rw [show f (z*x)*((↑((χ x)⁻¹):ℂ)*(↑((χ z)⁻¹):ℂ))*(a x*(χ x : ℂ)) =
      (↑((χ x)⁻¹):ℂ) * (χ x:ℂ) * (a x*f (z*x)*(↑((χ z)⁻¹):ℂ)) by ring]
  simp

theorem shiftTest_energy (a f : G → ℂ) {E : ℝ}
    (ha : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖rayMoment a χ‖ ≤ E) :
    (∑ z : G, ‖shiftTest a f z‖^2) ≤ E^2 * ∑ t : G, ‖f t‖^2 := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_left_comm (Fintype.card G:ℝ) (E^2),← normsq_plancherel,← normsq_plancherel,mul_sum]
  refine sum_le_sum fun χ _ => ?_
  by_cases hχ : χ = 1
  · rw [hχ,shiftTest_one,norm_zero,zero_pow (by decide)]
    positivity
  rw [shiftTest_nontrivial _ _ hχ,norm_mul,mul_pow,mul_comm]
  gcongr
  exact ha χ hχ

end
end OddGoldbach

end FFConvolution

section FFMix

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Type*} [CommGroup G] [Fintype G] {g : Poly} {j : ℕ}

def score (D : ι → ℕ) (q : Hayes g j →* G) (w : G → ℕ) (z : G) : ℕ :=
  ∑ x : G, (classSlots D q x).card * w (z*x)

theorem score_eq (D : ι → ℕ) (q : Hayes g j →* G) (w : G → ℕ) (z : G) :
    (score D q w z:ℂ) =
      ∑ x ∈ slots D, onRay q (fun u => w (z*u)) (slotProduct x) := by
  rw [← slot_class_sum]
  simp [score]

theorem score_energy (hg : g.Monic) (q : Hayes g j →* G) (hq : Function.Surjective q)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i) {W : ℕ} (w : G → ℕ) (hw : ∀ z, w z ≤ W) :
    (∑ z : G, ((score D q w z:ℝ) -
      (unitSlots D g).card * (↑(∑ t : G, w t) : ℝ) / Fintype.card G)^2) ≤
      (↑((g.natDegree+j+2)^(2*Fintype.card ι)*𝓺^(∑ i, D i)*Fintype.card G*W^2 : ℕ):ℝ) := by
  let a := bucket q (slots D) (fun _ => 1) slotProduct
  let f (t : G) := (w t:ℂ)
  have hm (χ : G →* ℂˣ) (hχ : χ ≠ 1) : ‖rayMoment a χ‖ ≤ slotError g j D := by
    unfold a
    rw [bucket_moment]
    simp only [one_mul]
    apply slot_square_root hg D hd
    intro he
    apply hχ
    apply MonoidHom.ext
    intro t
    obtain ⟨u,rfl⟩ := hq t
    exact DFunLike.congr_fun he u
  have he := bucket_moment q (slots D) (fun _ => 1) slotProduct 1
  have h1 : (1 : G →* ℂˣ).comp q = 1 := rfl
  rw [h1] at he
  simp only [rayMoment,MonoidHom.one_apply,Units.val_one,mul_one,one_mul,principal_slots] at he
  have hh (z : G) : shiftTest a f z =
      ((score D q w z:ℝ) - (unitSlots D g).card * (↑(∑ t : G, w t) : ℝ) /
        Fintype.card G : ℝ) := by
    unfold shiftTest a f
    rw [he,bucket_test q _ _ _ (fun t => (w (z*t):ℂ))]
    push_cast
    rw [score_eq]
    simp only [one_mul]
  have h := shiftTest_energy a f hm
  simp_rw [hh,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  apply h.trans
  have hw' : (∑ t : G, ‖f t‖^2) ≤ (Fintype.card G:ℝ)*W^2 := by
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z _ => ?_
    simp only [f,Complex.norm_natCast]
    gcongr
    exact hw z
  apply (mul_le_mul_of_nonneg_left hw' (sq_nonneg (slotError g j D))).trans
  rw [slotError,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,Nat.mul_comm _ 2]
  push_cast
  exact le_of_eq (by ring)

end
end OddGoldbach

end FFMix

section FFWeak

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

variable {G : Type*} [Fintype G]

def tooSmall (s : G → ℕ) (H T : ℕ) : Finset G :=
  univ.filter fun z => 2*H*s z < T

theorem tooSmall_bound (s : G → ℕ) (H T L : ℕ) (a : ℝ)
    (ha : (T:ℝ) ≤ H*a) (he : ∑ z : G, ((s z:ℝ)-a)^2 ≤ (L:ℝ)) :
    (tooSmall s H T).card * T^2 ≤ (2*H)^2 * L := by
  have h : ((tooSmall s H T).card:ℝ) * (T:ℝ)^2 ≤ (2*(H:ℝ))^2 * L := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (tooSmall s H T)) fun _ _ _ => by positivity)
    refine sum_le_sum fun z hz => ?_
    have hh : 2*(H:ℝ)*s z < T := by exact_mod_cast (mem_filter.mp hz).2
    rw [← neg_sq ((s z:ℝ)-a),neg_sub,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hh,ha]
  exact_mod_cast h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [CommGroup G] {g : Poly} {j : ℕ}

theorem tooSmall_score (hg : g.Monic) (q : Hayes g j →* G) (hq : Function.Surjective q)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i) {W : ℕ} (hW : 0 < W)
    (w : G → ℕ) (hw : ∀ z, w z ≤ W) {U H : ℕ}
    (h : U*W*Fintype.card G ≤ H*∑ t : G, w t) :
    (tooSmall (score D q w) H (U*W*(unitSlots D g).card)).card *
        (U*(unitSlots D g).card)^2 ≤
      (2*H)^2 * (g.natDegree+j+2)^(2*Fintype.card ι)*𝓺^(∑ i, D i)*Fintype.card G := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ha : ((U*W*(unitSlots D g).card:ℕ):ℝ) ≤
      H * ((unitSlots D g).card * (↑(∑ t : G, w t) : ℝ) / Fintype.card G) := by
    rw [← mul_div_assoc,le_div_iff₀ hc]
    have hh := Nat.mul_le_mul_left (unitSlots D g).card h
    push_cast
    have ht : (↑(unitSlots D g).card : ℝ) * (↑U * ↑W * ↑(Fintype.card G)) ≤
        ↑(unitSlots D g).card * ((H:ℝ) * ∑ t : G, (w t:ℝ)) := by exact_mod_cast hh
    linarith only [ht]
  have ht := tooSmall_bound _ _ _ _ _ ha (score_energy hg q hq D hd w hw)
  apply (Nat.mul_le_mul_right_iff (show 0 < W^2 by positivity)).mp
  convert ht using 1 <;> ring

end
end OddGoldbach

end FFWeak

section FFRaySample

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E B I M : Poly} {j h a : ℕ}
    {D : ι → ℕ} {r : ℕ}

def multiCount (B E : Poly) (D : ι → ℕ) (a h : ℕ) (u : BoxData I j) (z : AdjoinRoot E) :=
  ∑ x ∈ slots D, pickedCount B (slotProduct x) E a h u z

theorem multi_score [Fintype (DoubleRay E (M^𝓹) j)]
    (hb : B.Monic) (hm : M.Monic) (hd : E ∣ B)
    (hs : ∀ x ∈ slots D, Squarefree (slotProduct x))
    (hc : ∀ x ∈ slots D, IsCoprime (slotProduct x) (E*M^𝓹) →
      IsCoprime (slotProduct x) (B*M^𝓹))
    (hr : (∑ i, D i) = r)
    (hh : j+B.natDegree+(M^𝓹).natDegree+(𝓹-1)*r ≤ h)
    (z : (AdjoinRoot E)ˣ) (u : BoxData (M^𝓹) j) (a : ℕ) :
    score D (splitRay E (M^𝓹) j) (sampleScore B a (h+r) u) (rootRay E (M^𝓹) j z) ≤
      multiCount B E D a h u z.val * 𝓺^r := by
  let term := fun x : ι → Poly => pickedCount B (slotProduct x) E a h u z.val * 𝓺^r
  let T := slots D
  have he : score D (splitRay E (M^𝓹) j) (sampleScore B a (h+r) u) (rootRay E (M^𝓹) j z) =
      ∑ x ∈ T, if IsCoprime (slotProduct x) (E*M^𝓹) then term x else 0 := by
    apply (Nat.cast_injective (R := ℂ))
    rw [score_eq,Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    have hmx := (slot_degree hx).1
    have hx' := (slot_degree hx).2.trans hr
    by_cases he : IsCoprime (slotProduct x) (E*M^𝓹)
    · rw [onRay,dite_eq_left (And.intro hmx he),ite_eq_left he]
      have H := selected_count (h := h) hb hm hd ⟨hmx,he⟩ (hs x hx) (hc x hx he)
        (by rw [hx']; exact hh) z u a
      rw [hx'] at H
      exact congrArg Nat.cast H.symm
    · simp [onRay,he]
  rw [he,multiCount,sum_mul]
  exact sum_le_sum fun x _ => by split <;> simp only [term,le_refl,Nat.zero_le]

end
end OddGoldbach

end FFRaySample

section FFSeed

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet

variable {E J J' F A C I : Poly} {d j : ℕ}

def classUnit (E Y : Poly) : (AdjoinRoot E)ˣ :=
  if h : IsCoprime E Y then residueUnit (𝓚) Y E h.symm else 1

def rowSeed (E F J : Poly) : (AdjoinRoot E)ˣ := classUnit E F / classUnit E J

theorem classUnit_eval (h : IsCoprime E J) :
    (classUnit E J).val = AdjoinRoot.mk E J := by
  rw [classUnit,dite_eq_left h,residueUnit_val]

theorem rowSeed_eval (hf : IsCoprime E F) (hc : IsCoprime E J) (he : E*A+J*C = F) :
    AdjoinRoot.mk E C = (rowSeed E F J).val := by
  apply (classUnit E J).isUnit.mul_right_inj.mp
  rw [← Units.val_mul,rowSeed,mul_comm (classUnit E J) _,div_mul_cancel, classUnit_eval hf,classUnit_eval hc,← map_mul,← he,
    map_add,map_mul _ E A,show AdjoinRoot.mk E E = 0 from AdjoinRoot.mk_eq_zero.mpr dvd_rfl,
    zero_mul,zero_add]

theorem monic_low_eq (hj : monicAt d J) (hj' : monicAt d J') (hd : d ≤ E.natDegree)
    (he : AdjoinRoot.mk E J = AdjoinRoot.mk E J') : J = J' := by
  by_contra hn
  have h0 := sub_ne_zero.mpr hn
  have hl := diff_degree hj hj'
  rw [degree_eq_natDegree h0] at hl
  exact (show (J-J').natDegree < d by exact_mod_cast hl).not_ge
    (hd.trans (natDegree_le_of_dvd (AdjoinRoot.mk_eq_mk.mp he) h0))

theorem rowSeed_inj (F : Poly) (hd : d ≤ E.natDegree) :
    Set.InjOn (rowSeed E F) ↑((monics d).filter fun J => IsCoprime E J) := by
  intro J hJ J' hJ' h
  obtain ⟨hj,hc⟩ := mem_filter.mp hJ
  obtain ⟨hj',hc'⟩ := mem_filter.mp hJ'
  apply monic_low_eq (mem_monics.mp hj) (mem_monics.mp hj') hd
  rw [← classUnit_eval hc,← classUnit_eval hc']
  exact congrArg Units.val (by simpa only [rowSeed,div_eq_mul_inv,mul_right_inj,inv_inj] using h)

end
end OddGoldbach

end FFSeed

section FFThin

/-!
The cost of prescribing a residue F/J. The degree of J can
equal the degree of E because both representatives are monic.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet FqMonicThree.RayApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E B I M : Poly}
  {j h a H U d r : ℕ} {D : ι → ℕ}

def thin (B E F : Poly) (D : ι → ℕ) (a h H U d : ℕ) (u : BoxData I j) : Finset Poly :=
  ((monics d).filter fun J => IsCoprime E J).filter fun J =>
    2*H*multiCount B E D a h u (rowSeed E F J).val <
      U*𝓺^(h-j-I.natDegree-E.natDegree)*(unitSlots D (E*I)).card

theorem doubleRay_le (he : E.Monic) (hi : I.Monic) (j : ℕ) :
    Nat.card (DoubleRay E I j) ≤ 𝓺^(E.natDegree+I.natDegree+j) := by
  rw [Nat.card_prod,Nat.card_prod,cardinalAt,Nat.card_eq_fintype_card (α := 𝓚),order_card,
    pow_add,pow_add,mul_assoc]
  exact Nat.mul_le_mul (phi_le he) (Nat.mul_le_mul_right _ (phi_le hi))

theorem thin_bound (F : Poly) (he : E.Monic) (hb : B.Monic) (hm : M.Monic)
    (hd : E ∣ B) (hi : IsCoprime E (M^𝓹)) (hj : d ≤ E.natDegree)
    (hs : ∀ x ∈ slots D, Squarefree (slotProduct x))
    (hc : ∀ x ∈ slots D, IsCoprime (slotProduct x) (E*M^𝓹) →
      IsCoprime (slotProduct x) (B*M^𝓹))
    (hp : ∀ i, 0 < D i) (hr : (∑ i, D i) = r)
    (hh : j+B.natDegree+(M^𝓹).natDegree+(𝓹-1)*r ≤ h)
    (u : BoxData (M^𝓹) j)
    (hg : ∀ v : BoxData (M^𝓹) j,
      U*𝓺^(h+r-j-(M^𝓹).natDegree) ≤ H*(sampleIn B a (h+r) v).card) :
    (thin B E F D a h H U d u).card * (U*(unitSlots D (E*M^𝓹)).card)^2 ≤
      (2*H)^2 * ((E*M^𝓹).natDegree+j+2)^(2*Fintype.card ι)*𝓺^r*
        𝓺^(E.natDegree+(M^𝓹).natDegree+j) := by
  let _ := residueUnitsFintype E he
  let _ := residueUnitsFintype (M^𝓹) (hm.pow _)
  let G := DoubleRay E (M^𝓹) j
  let W := 𝓺^(h+r-j-(M^𝓹).natDegree-E.natDegree)
  have h₀ := natDegree_le_of_dvd hd hb.ne_zero
  have ht : j+(M^𝓹).natDegree+E.natDegree ≤ h+r := by omega
  have hu := tooSmall_score (he.mul (hm.pow 𝓹)) (splitRay E (M^𝓹) j) (split_onto hi j)
    D hp (show 0 < W by unfold W; positivity) _
    (sampleScore_le he (hm.pow 𝓹) hi ht B a u) (score_average he hd ht u hg)
  rw [hr,← Nat.card_eq_fintype_card (α := G)] at hu
  refine le_trans (Nat.mul_le_mul_right _ ?_) (hu.trans
    (Nat.mul_le_mul_left _ (doubleRay_le he (hm.pow 𝓹) j)))
  apply card_le_card_of_injOn (fun J => rootRay E (M^𝓹) j (rowSeed E F J))
  · intro J hJ
    have hlt := (mem_filter.mp hJ).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (multi_score hb hm hd hs hc hr hh
      (rowSeed E F J) u a)) ?_
    have ht' : W = 𝓺^(h-j-(M^𝓹).natDegree-E.natDegree)*𝓺^r := by
      unfold W
      rw [← pow_add]
      congr 1
      omega
    rw [ht']
    convert Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < 𝓺^r) using 1 <;> ring
  · intro J hJ K hK he'
    exact rowSeed_inj F hj (mem_filter.mp hJ).1 (mem_filter.mp hK).1 (congrArg Prod.fst he')

end
end OddGoldbach

end FFThin

section FFDisjointSlots

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {x y : ι → Poly} {B : Poly}

theorem disjoint_square (hd : Function.Injective D) (hx : x ∈ slots D) (S : Finset ι) :
    Squarefree (∏ i ∈ S, x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    obtain ⟨hp,hi,he⟩ := mem_slots.mp hx i
    have hc : IsCoprime (x i) (∏ k ∈ S, x k) := by
      refine IsCoprime.prod_right fun k hk => hi.coprime_iff_not_dvd.mpr fun h => ?_
      obtain ⟨hm,hki,hd'⟩ := mem_slots.mp hx k
      have pe := eq_of_monic_of_associated hp hm (hi.associated_of_dvd hki h)
      have ie := hd (he.symm.trans ((congrArg natDegree pe).trans hd'))
      exact hn (ie ▸ hk)
    rw [prod_insert hn,squarefree_mul_iff]
    exact ⟨hc.isRelPrime,hi.squarefree,ih⟩

theorem disjoint_inj (hd : Function.Injective D) :
    Set.InjOn (slotProduct (ι := ι)) ↑(slots D) := by
  intro x hx y hy h
  funext i
  obtain ⟨hp,hi,he⟩ := mem_slots.mp hx i
  by_contra hn
  have hc : IsCoprime (x i) (slotProduct y) := by
    refine IsCoprime.prod_right fun k _ => hi.coprime_iff_not_dvd.mpr fun hdv => ?_
    obtain ⟨hm,hk,hy'⟩ := mem_slots.mp hy k
    have hp' := eq_of_monic_of_associated hp hm (hi.associated_of_dvd hk hdv)
    have e := hd (he.symm.trans ((congrArg natDegree hp').trans hy'))
    exact hn (e ▸ hp')
  rw [← h] at hc
  exact hi.coprime_iff_not_dvd.mp hc (dvd_prod_of_mem _ (mem_univ i))

theorem disjoint_loss (hd : Function.Injective D) {a : ℕ} (hb : B.Monic) (hr : rough a B) :
    ((slots D).filter fun x => ¬ IsCoprime (slotProduct x) B).card ≤
      B.natDegree * 𝓺^((∑ i, D i)-a) := by
  let T := (slots D).image slotProduct
  have ht : T ⊆ monics (∑ i, D i) := by
    intro Y hY
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hY
    exact mem_monics.mpr (slot_degree hx)
  refine le_trans ?_ (nonunit_bound hb hr ht)
  apply card_le_card_of_injOn slotProduct
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ hx,fun hc => hn hc.symm⟩
  · exact (disjoint_inj hd).mono (by intro x hx; exact (mem_filter.mp hx).1)

theorem slots_lower {N : ℕ} (hd : ∀ i, 0 < D i) (hu : ∀ i, D i ≤ N) :
    𝓺^(∑ i, D i) ≤ (3*N)^Fintype.card ι * (slots D).card := by
  have h (i : ι) : 𝓺^(D i) ≤ (3*N)*(primes (D i)).card :=
    (primes_floor _ (hd i)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hu i)))
  have he := Finset.prod_le_prod (s := univ) (fun i _ => h i)
  rw [prod_pow_eq_pow_sum,prod_mul_distrib,prod_const,card_univ,← Fintype.card_piFinset] at he
  exact he

end
end OddGoldbach

end FFDisjointSlots
