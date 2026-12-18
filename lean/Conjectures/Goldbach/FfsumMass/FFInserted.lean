import Conjectures.Goldbach.FfsumMass.FFBoxMeasure
import Conjectures.Goldbach.FfsumMass.FFRejection
import Conjectures.Goldbach.FfsumMass.FFScreenError
import Conjectures.Goldbach.FfsumMass.FFUnitWindows
import Conjectures.Goldbach.FfsumMass.CriticalRegularData
import Conjectures.Goldbach.FfsumMass.CriticalDirectionMean

section FFBoxSplit

namespace FFSum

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
    exact mem_image.mpr ⟨residueUnit (ZMod 3) Y E he.symm,mem_univ _,residueUnit_val _ _ _ _⟩
  rw [card_eq_sum_card_fiberwise hh]
  unfold T
  rw [sum_image (fun _ _ _ _ hh => Units.ext hh)]
  refine sum_congr rfl fun z _ => ?_
  unfold partCount partBox S sampleIn
  rw [filter_filter,filter_filter]
  exact congrArg Finset.card (filter_congr fun _ _ => and_comm)

def applyDigits (v : (AdjoinRoot I)ˣ × unitsAt (ZMod 3) j) (u : BoxData I j) :
    BoxData I j := (v.1.val*u.1,v.2*u.2)

def sampleScore (B : Poly) (a h : ℕ) (u : BoxData I j) (t : DoubleRay E I j) : ℕ :=
  partCount B E a h (applyDigits t.2 u) t.1.val

theorem sampleScore_le (he : E.Monic) (hi : I.Monic) (hc : IsCoprime E I)
    (hh : j+I.natDegree+E.natDegree ≤ h) (B : Poly) (a : ℕ)
    (u : BoxData I j) (t : DoubleRay E I j) :
    sampleScore B a h u t ≤ 3^(h-j-I.natDegree-E.natDegree) := by
  unfold sampleScore partCount
  exact (card_filter_le _ _).trans (partBox_card he hi hc hh _ _).le

theorem score_average [Fintype (AdjoinRoot E)ˣ]
    [Fintype ((AdjoinRoot I)ˣ × unitsAt (ZMod 3) j)]
    (he : E.Monic) (hd : E ∣ B) (hh : j+I.natDegree+E.natDegree ≤ h)
    (u : BoxData I j) {U H : ℕ}
    (hb : ∀ v : BoxData I j, U*3^(h-j-I.natDegree) ≤ H*(sampleIn B a h v).card) :
    U*3^(h-j-I.natDegree-E.natDegree)*Fintype.card (DoubleRay E I j) ≤
      H*∑ t : DoubleRay E I j, sampleScore B a h u t := by
  have hp : Fintype.card (AdjoinRoot E)ˣ ≤ 3^E.natDegree := by
    rw [← Nat.card_eq_fintype_card]
    exact phi_le he
  let T := (AdjoinRoot I)ˣ × unitsAt (ZMod 3) j
  rw [Fintype.sum_prod_type,sum_comm,Fintype.card_prod,← mul_assoc,mul_sum,mul_comm _ (Fintype.card T),
    ← smul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun v _ => ?_
  calc
    _ ≤ U*3^(h-j-I.natDegree-E.natDegree)*3^E.natDegree := Nat.mul_le_mul_left _ hp
    _ = U*3^(h-j-I.natDegree) := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
    _ ≤ _ := by
      have ht := hb (applyDigits v u)
      rw [sample_count hd] at ht
      exact ht

end
end FFSum

end FFBoxSplit

section FFFactorBox

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet

variable {E I A R : Poly} {h j : ℕ}

def rootRay (E I : Poly) (j : ℕ) (z : (AdjoinRoot E)ˣ) : DoubleRay E I j := (z,1)

def withProduct (E I : Poly) (j : ℕ) (z : (AdjoinRoot E)ˣ)
    (hr : R.Monic ∧ IsCoprime R (E*I)) : DoubleRay E I j :=
  rootRay E I j z * splitRay E I j (mixedRayAt (ZMod 3) j (E*I) ⟨R,hr⟩)

theorem product_labels (z : (AdjoinRoot E)ˣ) (hr : R.Monic ∧ IsCoprime R (E*I))
    (ha : A.Monic) (u : BoxData I j) :
    let t := withProduct E I j z hr
    (digits I j (A*R) = applyDigits t.2 u ∧ AdjoinRoot.mk E (A*R) = t.1.val) ↔
      digits I j A = u ∧ AdjoinRoot.mk E A = z.val := by
  obtain ⟨he,hi,hh⟩ := split_eval hr j
  let v := splitRay E I j (mixedRayAt (ZMod 3) j (E*I) ⟨R,hr⟩)
  change (digits I j (A*R) = applyDigits ((1 : (AdjoinRoot I)ˣ × unitsAt (ZMod 3) j)*v.2) u ∧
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
end FFSum

end FFFactorBox

section CriticalErase

/-!
# 在取临界值时删除乘数整除条件

令 R 平方自由且与 BI 互素。平移量 BI z³ 在模 R 意义下恰好
不重不漏地给出所有余数。因此任意对此平移稳定的有限集，恰有
3^(−deg R) 的比例是 R 的倍数。若 I 也是立方，该结论对任意
附加的临界值条件仍成立。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {R D B M : Poly}

/-- 模平方自由 R 的立方平移在短窗口上没有碰撞。 -/
theorem cube_mod_injective (hr : R ≠ 0) (hs : Squarefree R) (hc : IsCoprime R D)
    {x y : Poly} (hx : x ∈ vectors R.natDegree) (hy : y ∈ vectors R.natDegree)
    (h : R ∣ D*x^3-D*y^3) : x = y := by
  rw [← mul_sub,← sub_pow_char] at h
  have hd : R ∣ x-y := (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (hc.dvd_of_dvd_mul_left h)
  apply sub_eq_zero.mp
  by_contra hne
  have hl := mem_vectors.mp (vector_sub hx hy)
  rw [← degree_eq_natDegree hr] at hl
  exact hl.not_ge (degree_le_of_dvd hd hne)

/-- 窗口大小与余类环相同，故每个余类都由一个短平移量代表。 -/
theorem cube_mod_onto (hr : R ≠ 0) (hs : Squarefree R) (hc : IsCoprime R D)
    (t : Poly) : ∃ x ∈ vectors R.natDegree, R ∣ t-D*x^3 := by
  let E := (AdjoinRoot.powerBasis hr).basis.equivFun
  let : Fintype (AdjoinRoot R) := Fintype.ofEquiv _ E.symm.toEquiv
  let code := fun x : Poly => AdjoinRoot.mk R (D*x^3)
  have hinj : Set.InjOn code ↑(vectors R.natDegree) := by
    intro x hx y hy he
    apply cube_mod_injective hr hs hc hx hy
    rw [← AdjoinRoot.mk_eq_zero,map_sub,sub_eq_zero]
    exact he
  have hon : (vectors R.natDegree).image code = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr hinj,card_vectors,card_univ,Fintype.card_congr E.toEquiv,
      Fintype.card_fun,ZMod.card,Fintype.card_fin,AdjoinRoot.powerBasis_dim]
  obtain ⟨x,hx,he⟩ := mem_image.mp (show AdjoinRoot.mk R t ∈ (vectors R.natDegree).image code
    from hon.symm ▸ mem_univ _)
  refine ⟨x,hx,?_⟩
  rw [← AdjoinRoot.mk_eq_zero,map_sub,sub_eq_zero]
  exact he.symm

/-- 任意平移稳定的有限集中，每个 R 的倍数对应 3^deg R 个元素。 -/
theorem erase_divisor (hr : R ≠ 0) (hs : Squarefree R) (hc : IsCoprime R D)
    (S : Finset Poly)
    (hS : ∀ g ∈ S, ∀ x ∈ vectors R.natDegree, g + D*x^3 ∈ S) :
    (S.filter fun g => R ∣ g).card * 3^R.natDegree = S.card := by
  rw [← card_vectors,← card_product]
  apply card_bij (fun t _ => t.1 + D*t.2^3)
  · intro t ht
    obtain ⟨hg,hx⟩ := mem_product.mp ht
    exact hS _ (mem_filter.mp hg).1 _ hx
  · intro t ht w hw he
    obtain ⟨hg,hx⟩ := mem_product.mp ht
    obtain ⟨hh,hy⟩ := mem_product.mp hw
    have hd : R ∣ D*t.2^3-D*w.2^3 := by
      rw [show D*t.2^3-D*w.2^3 = w.1-t.1 by linear_combination he]
      exact dvd_sub (mem_filter.mp hh).2 (mem_filter.mp hg).2
    have hxy := cube_mod_injective hr hs hc hx hy hd
    rw [hxy] at he
    exact Prod.ext (add_right_cancel he) hxy
  · intro g hg
    obtain ⟨x,hx,hd⟩ := cube_mod_onto hr hs hc g
    have hnx : -x ∈ vectors R.natDegree := mem_vectors.mpr (by
      rw [degree_neg]; exact mem_vectors.mp hx)
    have hg' : g-D*x^3 ∈ S := by
      have he : g + D*(-x)^3 = g-D*x^3 := by ring
      rw [← he]
      exact hS _ hg _ hnx
    exact ⟨(g-D*x^3,x),mem_product.mpr ⟨mem_filter.mpr ⟨hg',hd⟩,hx⟩,sub_add_cancel _ _⟩

/-- 平移方向为 B M³ z³ 时，删除 R 整除不改变任何临界值事件的相对质量。 -/
theorem erase_critical_divisor (hr : R ≠ 0) (hs : Squarefree R) (hc : IsCoprime R (B*M^3))
    (S : Finset Poly)
    (hS : ∀ g ∈ S, ∀ x ∈ vectors R.natDegree, g + B*M^3*x^3 ∈ S)
    (P : Poly → Prop) :
    (S.filter fun g => P (wronskian B g) ∧ R ∣ g).card * 3^R.natDegree =
      (S.filter fun g => P (wronskian B g)).card := by
  rw [← filter_filter]
  apply erase_divisor hr hs hc
  intro g hg x hx
  obtain ⟨hg,hp⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨hS g hg x hx,?_⟩
  rw [mul_assoc B,← mul_pow,wronskian_translate,derivative_cube,mul_zero,add_zero]
  exact hp

end
end FFSum.Critical

end CriticalErase

section FFEraseBox

namespace FFSum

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
    (hh : j+B.natDegree+(M^3).natDegree+3*R.natDegree ≤ h)
    {x : Poly} (hx : x ∈ vectors R.natDegree) : B*M^3*x^3 ∈ vectors (h-j) := by
  by_cases hz : x = 0
  · simp [hz,mem_vectors]
  have hnn := (hb.mul (hm.pow 3)).ne_zero
  have hk := mem_vectors.mp hx
  rw [degree_eq_natDegree hz] at hk
  norm_cast at hk
  rw [mem_vectors,degree_eq_natDegree (mul_ne_zero hnn (pow_ne_zero _ hz)),
    natDegree_mul hnn (pow_ne_zero _ hz),natDegree_mul hb.ne_zero (hm.pow _).ne_zero,
    natDegree_pow x]
  norm_cast
  omega

def pickedCount (B R E : Poly) (a h : ℕ) (u : BoxData I j) (z : AdjoinRoot E) : ℕ :=
  ((partBox E u z h).filter fun C => regularSample B a (wronskian B (C*R))).card

theorem selected_count (hb : B.Monic) (hm : M.Monic) (hd : E ∣ B)
    (hr : R.Monic ∧ IsCoprime R (E*M^3)) (hs : Squarefree R)
    (hc : IsCoprime R (B*M^3))
    (hh : j+B.natDegree+(M^3).natDegree+2*R.natDegree ≤ h)
    (z : (AdjoinRoot E)ˣ) (u : BoxData (M^3) j) (a : ℕ) :
    pickedCount B R E a h u z.val * 3^R.natDegree =
      sampleScore B a (h+R.natDegree) u (withProduct E (M^3) j z hr) := by
  unfold pickedCount
  rw [product_box z hr u (fun Y => regularSample B a (wronskian B Y))]
  refine erase_critical_divisor hr.1.ne_zero hs hc _ ?_ (regularSample B a)
  intro g hg x hx
  exact part_add hg (hd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
    ((dvd_mul_left _ _).trans (dvd_mul_right _ _)) (by omega) (cube_room hb hm (by omega) hx)

end
end FFSum

end FFEraseBox

section FFConvolution

namespace FFSum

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
end FFSum

end FFConvolution

section FFMix

namespace FFSum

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
      (↑((g.natDegree+j+2)^(2*Fintype.card ι)*3^(∑ i, D i)*Fintype.card G*W^2 : ℕ):ℝ) := by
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
end FFSum

end FFMix

section FFWeak

namespace FFSum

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
      (2*H)^2 * (g.natDegree+j+2)^(2*Fintype.card ι)*3^(∑ i, D i)*Fintype.card G := by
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
end FFSum

end FFWeak

section FFRaySample

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E B I M : Poly} {j h a : ℕ}
    {D : ι → ℕ} {r : ℕ}

def multiCount (B E : Poly) (D : ι → ℕ) (a h : ℕ) (u : BoxData I j) (z : AdjoinRoot E) :=
  ∑ x ∈ slots D, pickedCount B (slotProduct x) E a h u z

theorem multi_score [Fintype (DoubleRay E (M^3) j)]
    (hb : B.Monic) (hm : M.Monic) (hd : E ∣ B)
    (hs : ∀ x ∈ slots D, Squarefree (slotProduct x))
    (hc : ∀ x ∈ slots D, IsCoprime (slotProduct x) (E*M^3) →
      IsCoprime (slotProduct x) (B*M^3))
    (hr : (∑ i, D i) = r)
    (hh : j+B.natDegree+(M^3).natDegree+2*r ≤ h)
    (z : (AdjoinRoot E)ˣ) (u : BoxData (M^3) j) (a : ℕ) :
    score D (splitRay E (M^3) j) (sampleScore B a (h+r) u) (rootRay E (M^3) j z) ≤
      multiCount B E D a h u z.val * 3^r := by
  let term := fun x : ι → Poly => pickedCount B (slotProduct x) E a h u z.val * 3^r
  let T := slots D
  have he : score D (splitRay E (M^3) j) (sampleScore B a (h+r) u) (rootRay E (M^3) j z) =
      ∑ x ∈ T, if IsCoprime (slotProduct x) (E*M^3) then term x else 0 := by
    apply (Nat.cast_injective (R := ℂ))
    rw [score_eq,Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    have hmx := (slot_degree hx).1
    have hx' := (slot_degree hx).2.trans hr
    by_cases he : IsCoprime (slotProduct x) (E*M^3)
    · rw [onRay,dite_eq_left (And.intro hmx he),ite_eq_left he]
      have H := selected_count (h := h) hb hm hd ⟨hmx,he⟩ (hs x hx) (hc x hx he)
        (by rw [hx']; exact hh) z u a
      rw [hx'] at H
      exact congrArg Nat.cast H.symm
    · simp [onRay,he]
  rw [he,multiCount,sum_mul]
  exact sum_le_sum fun x _ => by split <;> simp only [term,le_refl,Nat.zero_le]

end
end FFSum

end FFRaySample

section FFSeed

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet

variable {E J J' F A C I : Poly} {d j : ℕ}

def classUnit (E Y : Poly) : (AdjoinRoot E)ˣ :=
  if h : IsCoprime E Y then residueUnit (ZMod 3) Y E h.symm else 1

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
end FFSum

end FFSeed

section FFThin

/-!
The cost of prescribing a residue F/J. The degree of J can
equal the degree of E because both representatives are monic.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet FqMonicThree.RayApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E B I M : Poly}
  {j h a H U d r : ℕ} {D : ι → ℕ}

def thin (B E F : Poly) (D : ι → ℕ) (a h H U d : ℕ) (u : BoxData I j) : Finset Poly :=
  ((monics d).filter fun J => IsCoprime E J).filter fun J =>
    2*H*multiCount B E D a h u (rowSeed E F J).val <
      U*3^(h-j-I.natDegree-E.natDegree)*(unitSlots D (E*I)).card

theorem doubleRay_le (he : E.Monic) (hi : I.Monic) (j : ℕ) :
    Nat.card (DoubleRay E I j) ≤ 3^(E.natDegree+I.natDegree+j) := by
  rw [Nat.card_prod,Nat.card_prod,cardinalAt,Nat.card_eq_fintype_card (α := ZMod 3),ZMod.card,
    pow_add,pow_add,mul_assoc]
  exact Nat.mul_le_mul (phi_le he) (Nat.mul_le_mul_right _ (phi_le hi))

theorem thin_bound (F : Poly) (he : E.Monic) (hb : B.Monic) (hm : M.Monic)
    (hd : E ∣ B) (hi : IsCoprime E (M^3)) (hj : d ≤ E.natDegree)
    (hs : ∀ x ∈ slots D, Squarefree (slotProduct x))
    (hc : ∀ x ∈ slots D, IsCoprime (slotProduct x) (E*M^3) →
      IsCoprime (slotProduct x) (B*M^3))
    (hp : ∀ i, 0 < D i) (hr : (∑ i, D i) = r)
    (hh : j+B.natDegree+(M^3).natDegree+2*r ≤ h)
    (u : BoxData (M^3) j)
    (hg : ∀ v : BoxData (M^3) j,
      U*3^(h+r-j-(M^3).natDegree) ≤ H*(sampleIn B a (h+r) v).card) :
    (thin B E F D a h H U d u).card * (U*(unitSlots D (E*M^3)).card)^2 ≤
      (2*H)^2 * ((E*M^3).natDegree+j+2)^(2*Fintype.card ι)*3^r*
        3^(E.natDegree+(M^3).natDegree+j) := by
  let _ := residueUnitsFintype E he
  let _ := residueUnitsFintype (M^3) (hm.pow _)
  let G := DoubleRay E (M^3) j
  let W := 3^(h+r-j-(M^3).natDegree-E.natDegree)
  have h₀ := natDegree_le_of_dvd hd hb.ne_zero
  have ht : j+(M^3).natDegree+E.natDegree ≤ h+r := by omega
  have hu := tooSmall_score (he.mul (hm.pow 3)) (splitRay E (M^3) j) (split_onto hi j)
    D hp (show 0 < W by unfold W; positivity) _
    (sampleScore_le he (hm.pow 3) hi ht B a u) (score_average he hd ht u hg)
  rw [hr,← Nat.card_eq_fintype_card (α := G)] at hu
  refine le_trans (Nat.mul_le_mul_right _ ?_) (hu.trans
    (Nat.mul_le_mul_left _ (doubleRay_le he (hm.pow 3) j)))
  apply card_le_card_of_injOn (fun J => rootRay E (M^3) j (rowSeed E F J))
  · intro J hJ
    have hlt := (mem_filter.mp hJ).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (multi_score hb hm hd hs hc hr hh
      (rowSeed E F J) u a)) ?_
    have ht' : W = 3^(h-j-(M^3).natDegree-E.natDegree)*3^r := by
      unfold W
      rw [← pow_add]
      congr 1
      omega
    rw [ht']
    convert Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < 3^r) using 1 <;> ring
  · intro J hJ K hK he'
    exact rowSeed_inj F hj (mem_filter.mp hJ).1 (mem_filter.mp hK).1 (congrArg Prod.fst he')

end
end FFSum

end FFThin

section FFDisjointSlots

namespace FFSum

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
      B.natDegree * 3^((∑ i, D i)-a) := by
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
    3^(∑ i, D i) ≤ (3*N)^Fintype.card ι * (slots D).card := by
  have h (i : ι) : 3^(D i) ≤ (3*N)*(primes (D i)).card :=
    (primes_floor _ (hd i)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hu i)))
  have he := Finset.prod_le_prod (s := univ) (fun i _ => h i)
  rw [prod_pow_eq_pow_sum,prod_mul_distrib,prod_const,card_univ,← Fintype.card_piFinset] at he
  exact he

end
end FFSum

end FFDisjointSlots

section FFExceptions

/-!
Collect the losses before average over auxiliary primes.
The scale U absorbs all polynomial factors.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {U H w r u v k L P Q S A W N T : ℕ}

theorem sparse (hU : 2 ≤ U) (hh : 8*H ≤ 3^U) (hp : P ≤ 3^U)
    (hw : w ≤ U) (hr : v+32*U ≤ u+r) (hq : 3^r ≤ 3^(2*U)*Q)
    (he : L*(U*Q)^2 ≤ (2*H)^2*P*3^r*3^(v+w)) :
    L*3^(16*U) ≤ 3^u := by
  have hl : 3^r ≤ 3^(2*U)*(U*Q) :=
    hq.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
  have hk := Nat.mul_le_mul_left L (Nat.pow_le_pow_left hl 2)
  rw [mul_pow,mul_left_comm] at hk
  have hx : L * 3^(r*2) ≤ 3^(2*U*2+U*2+U+r+(v+w)) := by
    rw [pow_mul]
    refine le_trans hk ((Nat.mul_le_mul_left _ he).trans ?_)
    rw [← pow_mul,pow_add _ _ (v+w),pow_add _ _ r,pow_add _ _ U,
      pow_add _ (2*U*2),pow_mul _ U 2]
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    gcongr
    omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^(r*2))
  rw [mul_right_comm,← pow_add]
  exact (Nat.mul_le_mul_right _ hx).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))

theorem sparse_union {α β : Type*} [DecidableEq β] [Fintype α] (f : α → Finset β)
    (ha : Fintype.card α ≤ 3^U) (hf : ∀ x, (f x).card * 3^(16*U) ≤ 3^u) :
    (univ.biUnion f).card * 3^(15*U) ≤ 3^u := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^U)
  rw [mul_assoc,← pow_add,show 15*U+U=16*U by omega]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul,mul_comm (3^u)]
  refine (sum_le_sum fun x _ => hf x).trans ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ha

theorem relative_loss (hr : 4*U ≤ r) (hy : 4*U ≤ w) (hv : v ≤ 3^U)
    (hs : 3^r ≤ 3^U*S) (hl : L ≤ v*3^(r-w)) :
    3^U*L ≤ S := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℕ)^U)
  refine le_trans ?_ hs
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (hl.trans (Nat.mul_le_mul_right _ hv)))).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem keep_half (hU : 2 ≤ U) (hl : 3^U*L ≤ S) (hs : S ≤ Q+L) :
    S ≤ 2*Q := by
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hU
  have h := (Nat.mul_le_mul_right _ h3).trans hl
  omega

theorem exclude (hu : 0 < U) (h : U*W*Q ≤ 2*H*A) (hs : S ≤ 2*Q)
    (he : A ≤ T+L*W) (hl : 8*H*L ≤ S) :
    U*W*S ≤ 8*H*T := by
  have hw : U*W*S ≤ 4*H*A := by
    calc
      _ ≤ U*W*(2*Q) := Nat.mul_le_mul_left _ hs
      _ = 2*(U*W*Q) := by ring
      _ ≤ 2*(2*H*A) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have hh : 8*H*L*W ≤ U*W*S :=
    (Nat.mul_le_mul_right _ hl).trans (by rw [mul_comm S,mul_assoc]; exact Nat.le_mul_of_pos_left _ hu)
  have h₁ := hw.trans (Nat.mul_le_mul_left _ he)
  linarith only [h₁,hh]

end Pick

end
end FFSum

end FFExceptions

section FFPanel

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

structure Panel {ι : Type*} [Fintype ι] (D : ι → ℕ) (u v s r h j i H U y : ℕ) : Prop where
  scale : 2 ≤ U
  order : u ≤ v
  length : (∑ k, D k) = r
  range : v+32*U ≤ u+r
  space : j+(v+s)+i+2*r ≤ h
  cutoff : 4*U ≤ y
  labels : j+i ≤ U
  big : y < s
  lower : ∀ k, y < D k
  upper : ∀ k, D k < s
  distinct : Function.Injective D
  degrees : v+u ≤ 3^U
  large : 8*H ≤ 3^U
  primeCost : 3*s ≤ 3^U
  slotsCost : (3*s)^Fintype.card ι ≤ 3^U
  rayCost : (v+i+j+2)^(2*Fintype.card ι) ≤ 3^U

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i H U y : ℕ} {E J I P : Poly}
    (p : Panel D u v s r h j i H U y)
include p

omit [DecidableEq ι] in
theorem Panel.small : i ≤ y := by have := p.labels; have := p.cutoff; omega

theorem Panel.full : 3^r ≤ 3^U*(slots D).card := by
  rw [← p.length]
  exact (slots_lower (fun k => (Nat.zero_le y).trans_lt (p.lower k))
    (fun k => (p.upper k).le)).trans (Nat.mul_le_mul_right _ p.slotsCost)

theorem Panel.slot_loss (he : E.Monic) (hr : rough y E) (hv : E.natDegree ≤ 3^U) :
    3^U*((slots D).filter fun x => ¬ IsCoprime (slotProduct x) E).card ≤ (slots D).card := by
  have h := disjoint_loss p.distinct he hr
  rw [p.length] at h
  have hn := p.range
  have ho := p.order
  exact relative_loss (by omega) p.cutoff hv p.full h

theorem Panel.unit_many (he : monicAt v E) (hr : rough y E)
    (hi : monicAt i I) : (slots D).card ≤ 2*(unitSlots D (E*I)).card := by
  have hs := p.slot_loss he.1 hr (by rw [he.2]; exact (Nat.le_add_right _ _).trans p.degrees)
  refine keep_half p.scale hs ?_
  refine (card_filter_add_card_filter_not (s := slots D) (fun x => IsCoprime (slotProduct x) E)).ge.trans ?_
  exact Nat.add_le_add_right (by
    apply card_le_card
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    have hf := slot_rough p.lower hx
    exact mem_filter.mpr ⟨hx,hc.mul_right (rough_small hf hi.1 (hi.2.le.trans p.small))⟩) _

theorem Panel.unit_floor (he : monicAt v E) (hr : rough y E) (hi : monicAt i I) :
    3^r ≤ 3^(2*U)*(unitSlots D (E*I)).card := by
  have hu := p.scale
  have hz : 2 ≤ 3^U := (by decide : 2 ≤ 3^2).trans (Nat.pow_le_pow_right (by decide) hu)
  refine p.full.trans ((Nat.mul_le_mul_left _ (p.unit_many he hr hi)).trans ?_)
  rw [← mul_assoc,two_mul U,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hz)

omit [DecidableEq ι] in
theorem Panel.prime_loss (he : E.Monic) (hr : rough y E) (hv : E.natDegree ≤ 3^U) :
    3^U*((primes s).filter fun P => ¬ IsCoprime P E).card ≤ (primes s).card := by
  have hbig := p.big
  have h := (primes_floor _ (show 0 < s by omega)).trans (Nat.mul_le_mul_right _ p.primeCost)
  have hb : primes s ⊆ monics s := by
    intro P hp
    obtain ⟨hm,_,hs⟩ := mem_primes.mp hp
    exact mem_monics.mpr ⟨hm,hs⟩
  refine relative_loss (p.cutoff.trans hbig.le) p.cutoff hv h ?_
  exact (card_le_card (filter_subset_filter _ hb)).trans (by
    have e : ((monics s).filter fun Y => ¬ IsCoprime Y E) =
        ((monics s).filter fun Y => ¬ IsCoprime E Y) :=
      filter_congr fun _ _ => not_congr ⟨IsCoprime.symm,IsCoprime.symm⟩
    rw [e]; exact nonunit_bound he hr (Subset.refl _))

end Pick

end
end FFSum

end FFPanel

section FFShortage

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}

def supply (B I : Poly) (a h j H U : ℕ) : Prop :=
  ∀ v : BoxData I j, U*3^(h-j-I.natDegree) ≤ H*(sampleIn B a h v).card

def shortage (B E F I : Poly) (D : ι → ℕ) (a h j H U u : ℕ) : Finset Poly :=
  (monics u).filter fun J => ∃ b : BoxData I j, J ∈ thin B E F D a h H U u b

theorem mem_shortage : J ∈ shortage B E F I D a h j H U u ↔
    J ∈ monics u ∧ ∃ b : BoxData I j, J ∈ thin B E F D a h H U u b := mem_filter

theorem prime_rough (hp : P ∈ primes s) (hy : y < s) : rough y P := by
  obtain ⟨hm,hi,he⟩ := mem_primes.mp hp
  intro A hA hd
  obtain ⟨ha,hk,hl⟩ := mem_primeSet.mp hA
  have he' := eq_of_monic_of_associated ha hm (hk.associated_of_dvd hi hd)
  rw [he',he] at hl
  exact hy.not_ge hl

variable (p : Panel D u v s r h j i H U y)
include p

theorem Panel.prime_coprime (hp : P ∈ primes s) {x : ι → Poly} (hx : x ∈ slots D) :
    IsCoprime (slotProduct x) P :=
  ((slot_smooth hx (fun k => Nat.le_sub_one_of_lt (p.upper k))).coprime (slot_degree hx).1
    (prime_rough hp (Nat.sub_lt (Nat.zero_le y |>.trans_lt p.big) (by decide)))).symm

theorem Panel.few_thin (F : Poly) (he : monicAt v E) (hr : rough y E) (hm : M.Monic)
    (hi : (M^3).natDegree=i) (hp : P ∈ primes s)
    (hg : supply (E*P) (M^3) a (h+r) j H U) (b : BoxData (M^3) j) :
    (thin (E*P) E F D a h H U u b).card * 3^(16*U) ≤ 3^u := by
  have ht : monicAt i (M^3) := ⟨hm.pow _,hi⟩
  have h₀ := mem_primes.mp hp
  have hf : monicAt (v+s) (E*P) := monicAt_mul he ⟨h₀.1,h₀.2.2⟩
  have hh := thin_bound F he.1 hf.1 hm (dvd_mul_right E P)
    (rough_small hr ht.1 (hi.le.trans p.small)) (p.order.trans he.2.ge)
    (fun _ hx => disjoint_square p.distinct hx _)
    (fun _ hx hc => by
      rw [IsCoprime.mul_right_iff] at hc
      exact (hc.1.mul_right (p.prime_coprime hp hx)).mul_right hc.2)
    (fun k => (Nat.zero_le y).trans_lt (p.lower k)) p.length
    (h := h) (by rw [hf.2,hi]; exact p.space) b hg
  rw [natDegree_mul he.1.ne_zero ht.1.ne_zero,he.2,hi,add_assoc v i j,add_comm i j] at hh
  exact sparse p.scale p.large (by rw [show v+(j+i) = v+i+j by omega]; exact p.rayCost)
    p.labels p.range (p.unit_floor he hr ht) hh

theorem Panel.few (F : Poly) (he : monicAt v E) (hr : rough y E) (hm : M.Monic)
    (hi : (M^3).natDegree=i) (hp : P ∈ primes s)
    (hg : supply (E*P) (M^3) a (h+r) j H U) :
    (shortage (E*P) E F (M^3) D a h j H U u).card * 3^(15*U) ≤ 3^u := by
  have hh := digits_card (hm.pow 3) j
  rw [hi] at hh
  have ht : Finite (BoxData (M^3) j) := (Nat.card_pos_iff.mp (by rw [hh]; positivity)).2
  let _ := Fintype.ofFinite (BoxData (M^3) j)
  have H₀ : Fintype.card (BoxData (M^3) j) ≤ 3^U := by
    rw [← Nat.card_eq_fintype_card,hh]
    exact Nat.pow_le_pow_right (by decide) p.labels
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (sparse_union _ H₀ (p.few_thin F he hr hm hi hp hg))
  intro J hJ
  obtain ⟨b,hb⟩ := (mem_shortage.mp hJ).2
  exact mem_biUnion.mpr ⟨b,mem_univ _,hb⟩

end Pick

end
end FFSum

end FFShortage

section FFTrial

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}

def accept (E J P R : Poly) (a : ℕ) (C : Poly) : Prop :=
  IsCoprime P (E*J) ∧ IsCoprime R (E*J) ∧ regularSample (E*P) a (wronskian (E*P) (C*R))

def choices (E J F P : Poly) (D : ι → ℕ) (a h : ℕ) (b : BoxData I j) : ℕ :=
  ∑ x ∈ slots D, ((partBox E b (rowSeed E F J).val h).filter
    (accept E J P (slotProduct x) a)).card

theorem throw_out (hc : IsCoprime P (E*J)) (F : Poly) (D : ι → ℕ) (a h : ℕ) (b : BoxData I j) :
    multiCount (E*P) E D a h b (rowSeed E F J).val ≤ choices E J F P D a h b +
      ((slots D).filter fun x => ¬IsCoprime (slotProduct x) (E*J)).card *
        (partBox E b (rowSeed E F J).val h).card := by
  have H (T : Finset (ι → Poly)) (c : ℕ) : T.card*c = ∑ _ ∈ T, c := by
    rw [sum_const,smul_eq_mul]
  rw [multiCount,choices,H,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : IsCoprime (slotProduct x) (E*J)
  · refine le_add_right (card_le_card ?_)
    intro C hC
    exact mem_filter.mpr ⟨(mem_filter.mp hC).1,hc,hx,(mem_filter.mp hC).2⟩
  · rw [ite_eq_left hx]
    exact le_add_left (card_filter_le _ _)

variable (p : Panel D u v s r h j i H U y)
include p

theorem Panel.many (he : monicAt v E) (hr : rough y E) (hk : monicAt u J)
    (hj : rough y J) (hej : IsCoprime E J) (hi : monicAt i I)
    (hc : IsCoprime P (E*J)) (b : BoxData I j)
    (hh : J ∉ shortage (E*P) E F I D a h j H U u) :
    U*3^(h-j-i-v)*(slots D).card ≤ 8*H*choices E J F P D a h b := by
  have ht := p.space
  have hw : (partBox E b (rowSeed E F J).val h).card = 3^(h-j-i-v) := by
    rw [partBox_card he.1 hi.1 (rough_small hr hi.1 (hi.2.le.trans p.small))
      (by rw [he.2,hi.2]; omega),he.2,hi.2]
  have hf := throw_out hc F D a h b
  rw [hw] at hf
  have hl := p.slot_loss (he.1.mul hk.1) (hr.mul hj)
    (by rw [natDegree_mul he.1.ne_zero hk.1.ne_zero,he.2,hk.2]; exact p.degrees)
  refine exclude (by have := p.scale; omega : 0 < U) ?_ (p.unit_many he hr hi) hf
    ((Nat.mul_le_mul_right _ p.large).trans hl)
  by_contra! hn
  apply hh
  refine mem_shortage.mpr ⟨mem_monics.mpr hk,b,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_monics.mpr hk,hej⟩,?_⟩⟩
  rw [he.2,hi.2]
  exact hn

end Pick

end
end FFSum

end FFTrial

section FFBoxShift

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical

variable {E I C : Poly} {h j n : ℕ}

theorem shift_part (he : E.Monic) (hc : IsCoprime E I) (hm : monicAt h C)
    (hr : j+E.natDegree+n=h) (P : Poly → Prop) :
    ((shifts I n).filter fun t => P (C-E*t)).card =
      ((partBox E (digits I j C) (AdjoinRoot.mk E C) h).filter P).card := by
  have hh : h-j = E.natDegree+n := by omega
  have hC : C ∈ partBox E (digits I j C) (AdjoinRoot.mk E C) h :=
    mem_partBox.mpr ⟨hm,rfl,rfl⟩
  apply card_bij (fun t _ => C-E*t)
  · intro t ht
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    obtain ⟨hv,hd⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨?_,hp⟩
    rw [sub_eq_add_neg]
    refine part_add hC (dvd_neg.mpr (dvd_mul_right _ _))
      (dvd_neg.mpr (dvd_mul_of_dvd_right hd _)) (by omega) ?_
    rw [hh,mem_vectors,degree_neg,← mem_vectors,vector_mul he.ne_zero]
    exact hv
  · intro t _ t' _ e
    exact mul_left_cancel₀ he.ne_zero (by linear_combination -e)
  · intro Y hY
    obtain ⟨hY,hp⟩ := mem_filter.mp hY
    obtain ⟨hy,hd,he'⟩ := mem_partBox.mp hY
    obtain ⟨hi,hy'⟩ := (digits_eq hm hy (by omega : j ≤ h)).mp hd.symm
    obtain ⟨t,ht⟩ := AdjoinRoot.mk_eq_mk.mp he'.symm
    rw [ht] at hi
    rw [hh,ht,← mem_vectors,vector_mul he.ne_zero] at hy'
    have hCY : C-E*t = Y := by rw [← ht]; abel
    exact ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨hy',hc.symm.dvd_of_dvd_mul_left hi⟩,
      hCY.symm ▸ hp⟩,hCY⟩

end
end FFSum

end FFBoxShift

section FFSignal

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}
variable {m c n : ℕ} {A C x : Poly}

def signal (E J C : Poly) (a : ℕ) (t : Poly × (ι → Poly)) (x : Poly) : ℂ :=
  if accept E J t.1 (slotProduct t.2) a (C-E*x) then 1 else 0

omit [DecidableEq ι] in
theorem signal_bound (E J C : Poly) (a : ℕ) (t : Poly × (ι → Poly)) (x : Poly) :
    ‖signal E J C a t x‖ ≤ 1 := by unfold signal; split <;> simp

theorem signal_stable (E J C : Poly) (a : ℕ)
    (hl : s+2*(∑ i, D i)+3*c ≤ m+2) :
    Stable m c (directions s D) direction (signal E J C a) := by
  intro t ht z hz
  obtain ⟨hp,hx⟩ := mem_product.mp ht
  obtain ⟨h₁,_,h₂⟩ := mem_primes.mp hp
  have hr := slot_degree hx
  constructor
  · by_cases hn : z = 0
    · simp [hn,mem_vectors]
    have hq := mem_vectors.mp hz
    rw [degree_eq_natDegree hn] at hq
    norm_cast at hq
    have hh := hr.1.pow 2
    have ht := (h₁.mul hh).ne_zero
    rw [mem_vectors,direction,degree_eq_natDegree (mul_ne_zero ht (pow_ne_zero _ hn)),
      natDegree_mul ht (pow_ne_zero _ hn),natDegree_mul h₁.ne_zero hh.ne_zero,
      natDegree_pow,natDegree_pow,hr.2,h₂]
    norm_cast
    omega
  · intro x _
    let R := slotProduct t.2
    have he : (C-E*(x+direction t*z^3))*R =
        (C-E*x)*R-E*(t.1*(R*z)^3) := by unfold direction R; ring
    have hm := (wronskian_row_translate E J 0 ((C-E*x)*R) t.1 (R*z)).1
    unfold signal accept
    rw [he,hm]

theorem signal_mass (he : E.Monic) (hc : IsCoprime E I)
    (hm : monicAt h (C-E*x)) (hr : j+E.natDegree+n=h)
    (hf : IsCoprime E F) (hj : IsCoprime E J) (ha : E*A+J*C=F)
    (D : ι → ℕ) (s a : ℕ) :
    (∑ t ∈ shifts I n, ∑ w ∈ directions s D, signal E J C a w (x+t)) =
      ((∑ P ∈ primes s, choices E J F P D a h (digits I j (C-E*x)):ℕ):ℂ) := by
  have ht := rowSeed_eval hf hj (show E*(A+J*x)+J*(C-E*x)=F by linear_combination ha)
  rw [sum_comm,directions,sum_product,Nat.cast_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [choices,Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← ht,← shift_part he hc hm hr]
  simp only [signal,show ∀ t : Poly, C-E*(x+t) = C-E*x-E*t by intro t; ring,sum_boole]

end Pick

end
end FFSum

end FFSignal

section FFIncidence

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {α β : Type*} {S : Finset α} {T : Finset β} {U u : ℕ}

def exceptions (S : Finset α) (T : Finset β) (f : β → Finset α) : Finset α :=
  S.filter fun J => T.card < 4*(T.filter fun P => J ∈ f P).card

theorem exception_cost (hu : 2 ≤ U) (ht : 0 < T.card)
    {f : β → Finset α} (hf : ∀ P ∈ T, (f P).card*3^(15*U) ≤ 3^u) :
    (exceptions S T f).card*3^(14*U) ≤ 3^u := by
  let L := exceptions S T f
  have ht' : L.card*T.card ≤ 4*∑ J ∈ L, (T.filter fun P => J ∈ f P).card := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun J hJ => ((mem_filter.mp hJ).2).le
  have hc : (∑ J ∈ L, (T.filter fun P => J ∈ f P).card) ≤ ∑ P ∈ T, (f P).card := by
    simp_rw [Finset.card_filter]
    rw [sum_comm]
    refine sum_le_sum fun P _ => ?_
    rw [← Finset.card_filter]
    exact card_le_card fun J hJ => (mem_filter.mp hJ).2
  have hq : 4*3^(14*U) ≤ 3^(15*U) := by
    rw [show 15*U=U+14*U by omega,pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 3^2).trans (Nat.pow_le_pow_right (by decide) hu))
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ (ht'.trans (Nat.mul_le_mul_left 4 hc))).trans ?_
  rw [mul_comm 4,mul_assoc]
  refine (Nat.mul_le_mul_left _ hq).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]

theorem many_good (hu : 2 ≤ U) (f : β → Finset α) {J : α} (hJ : J ∈ S)
    (h : J ∉ exceptions S T f) (p : β → Prop) [DecidablePred p]
    (hl : 3^U*(T.filter fun P => ¬p P).card ≤ T.card) :
    T.card ≤ 2*(T.filter fun P => p P ∧ J ∉ f P).card := by
  have hd : 4*(T.filter fun P => J ∈ f P).card ≤ T.card := by
    exact le_of_not_gt fun hn => h (mem_filter.mpr ⟨hJ,hn⟩)
  have hv := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) hu)).trans hl
  have he := card_filter_add_card_filter_not (s := T) p
  have hg := card_filter_add_card_filter_not (s := T.filter p) (fun P => J ∈ f P)
  have hs : ((T.filter p).filter fun P => J ∈ f P).card ≤ (T.filter fun P => J ∈ f P).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  rw [filter_filter p (fun P => J ∉ f P) T] at hg
  omega

end Pick

end
end FFSum

end FFIncidence

section FFSelection

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}

def goodSupply (E I : Poly) (a s h r j H U : ℕ) : Prop :=
  ∀ P ∈ primes s, IsCoprime P E → supply (E*P) I a (h+r) j H U

theorem supplies {C A n d : ℕ} (hc : 0 < C) (hU : Cost.Large C A U)
    (q : Cost.Scope C A n d j M.natDegree y a U)
    (hn : 2*(v+s)+d=n) (hd : 3 ∣ d) (hs : y < s)
    (he : monicAt v E) (hk : Squarefree E) (hm : M.Monic) (hr : rough y E)
    (hh : h+r = v+s+d+1) :
    goodSupply E (M^3) a s h r j (Cost.marginalPrice C*n) U := by
  intro P hp hP b
  obtain ⟨h₁,h₂,h₃⟩ := mem_primes.mp hp
  have hf := monicAt_mul he (show monicAt s P from ⟨h₁,h₃⟩)
  exact box_marginal hc hU q (by rw [hf.2]; exact hn) hd hf.1
    (squarefree_mul_iff.mpr ⟨hP.symm.isRelPrime,hk,h₂.squarefree⟩) hm
    (hr.mul (prime_rough hp hs)) (by rw [hf.2]; exact hh) b

def failList (E F I : Poly) (D : ι → ℕ) (a h j H U u : ℕ) (P : Poly) : Finset Poly :=
  if IsCoprime P E then shortage (E*P) E F I D a h j H U u else ∅

def rare (E F I : Poly) (D : ι → ℕ) (a h j H U u s : ℕ) :=
  exceptions (monics u) (primes s) (failList E F I D a h j H U u)

variable (p : Panel D u v s r h j i H U y)
include p

theorem Panel.rare_cost (F : Poly) (he : monicAt v E) (hr : rough y E)
    (hm : M.Monic) (hi : (M^3).natDegree=i) (hg : goodSupply E (M^3) a s h r j H U) :
    (rare E F (M^3) D a h j H U u s).card * 3^(14*U) ≤ 3^u := by
  have hp := p.big
  have ht : 0 < (primes s).card := by
    have hf := primes_floor s (by omega)
    by_contra! hx
    rw [Nat.eq_zero_of_le_zero hx,mul_zero] at hf
    exact (by positivity : 0 < (3:ℕ)^s).not_ge hf
  refine exception_cost p.scale ht fun P hP => ?_
  by_cases hc : IsCoprime P E
  · rw [failList,ite_eq_left hc]
    exact p.few F he hr hm hi hP (hg P hP hc)
  · simp [failList,hc]

set_option maxHeartbeats 500000 in
theorem Panel.average (he : monicAt v E) (hr : rough y E) (hk : monicAt u J)
    (hj : rough y J) (hej : IsCoprime E J) (hi : monicAt i I)
    (b : BoxData I j) (hh : J ∉ rare E F I D a h j H U u s) :
    U*3^(h-j-i-v)*((primes s).card*(slots D).card) ≤
      16*H*∑ P ∈ primes s, choices E J F P D a h b := by
  have hl := p.prime_loss (he.1.mul hk.1) (hr.mul hj)
    (by rw [natDegree_mul he.1.ne_zero hk.1.ne_zero,he.2,hk.2]; exact p.degrees)
  let f := failList E F I D a h j H U u
  let T := (primes s).filter fun P => IsCoprime P (E*J) ∧ J ∉ f P
  have ht : (primes s).card ≤ 2*T.card := by
    have ht₀ := many_good (T := primes s) (S := monics u) p.scale f (mem_monics.mpr hk) hh
      (fun P => IsCoprime P (E*J)) hl
    refine ht₀.trans_eq ?_
    apply congrArg (fun S : Finset Poly => 2*S.card)
    have heq (q : Poly → Prop) (a b : DecidablePred q) :
        @Finset.filter _ q a (primes s) = @Finset.filter _ q b (primes s) := by rw [Subsingleton.elim a b]
    exact heq _ _ _
  calc
    _ ≤ U*3^(h-j-i-v)*(2*T.card*(slots D).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = 2*∑ _P ∈ T, U*3^(h-j-i-v)*(slots D).card := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ 2*∑ P ∈ T, 8*H*choices E J F P D a h b := by
      apply Nat.mul_le_mul_left
      refine sum_le_sum fun P hP => ?_
      obtain ⟨hc,hn⟩ := (mem_filter.mp hP).2
      unfold f failList at hn
      rw [ite_eq_left (IsCoprime.mul_right_iff.mp hc).1] at hn
      exact p.many he hr hk hj hej hi hc b hn
    _ = 16*H*∑ P ∈ T, choices E J F P D a h b := by rw [← mul_sum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (show T ⊆ primes s from filter_subset _ _))

end Pick

end
end FFSum

end FFSelection

section FFProjectionMean

/-!
Local density in every projection cell of a nonexceptional row.
The selection is a real indicator, and its local average is the
real part of the truncated Fourier expansion.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}
variable {m n : ℕ} {A C x : Poly}

theorem row_move (he : monicAt v E) (hm : monicAt h C)
    (hl : v+m ≤ h) (hx : x ∈ vectors m) : monicAt h (C-E*x) := by
  have hd : (E*x).degree < h := (small_mul_iff he.1.ne_zero
    (by rw [he.2]; omega : E.natDegree ≤ h)).mpr
    ((mem_vectors.mp hx).trans_le (by rw [he.2]; exact_mod_cast (show m ≤ h-v by omega)))
  rw [sub_eq_add_neg]
  exact monicAt_add hm (by rw [degree_neg]; exact hd)

def localDensity (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (x : Poly) : ℝ :=
  (wave (keptModes m I n) (combined m (directions s D) (signal E J C a)) x).re

theorem proj_identity (he : monicAt v E) (hc : IsCoprime E I)
    (hm : monicAt h C) (hl : v+m ≤ h) (hx : x ∈ vectors m) (hn : n ≤ m)
    (ht : j+v+n=h) (hf : IsCoprime E F) (hj : IsCoprime E J) (ha : E*A+J*C=F)
    (D : ι → ℕ) (s a : ℕ) :
    ((shifts I n).card:ℝ)*localDensity E J C I a m n s D x =
      ((∑ P ∈ primes s, choices E J F P D a h (digits I j (C-E*x)):ℕ):ℝ) := by
  have H := probe_projection (directions s D) (signal E J C a) hx hn I
  rw [signal_mass (j := j) he.1 hc (row_move he hm hl hx) (by rw [he.2]; exact ht) hf hj ha] at H
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,localDensity]
    using congrArg Complex.re H.symm

theorem Panel.density (p : Panel D u v s r h j i H U y)
    (he : monicAt v E) (hr : rough y E) (hk : monicAt u J) (hj : rough y J)
    (hej : IsCoprime E J) (hi : monicAt i I) (hm : monicAt h C)
    (hl : v+m ≤ h) (hx : x ∈ vectors m) (hn : n ≤ m) (ht : j+v+n=h)
    (hf : IsCoprime E F) (ha : E*A+J*C=F)
    (hh : J ∉ rare E F I D a h j H U u s) :
    (U:ℝ)*(directions s D).card ≤ 16*H*localDensity E J C I a m n s D x := by
  have hs : i ≤ n := by have := p.space; omega
  have hc := rough_small hr hi.1 (hi.2.le.trans p.small)
  have h₀ := p.average he hr hk hj hej hi (digits I j (C-E*x)) hh
  have h₁ := proj_identity he hc hm hl hx hn ht hf hej ha D s a
  rw [shifts_card hi.1.ne_zero (by rw [hi.2]; exact hs),hi.2] at h₁
  rw [show h-j-i-v = n-i by omega] at h₀
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((3^(n-i):ℕ):ℝ))).mp
  rw [directions,card_product,mul_left_comm _ (16*(H:ℝ)),h₁,← mul_assoc _ (U:ℝ),
    mul_comm _ (U:ℝ)]
  exact_mod_cast h₀

end Pick

end
end FFSum

end FFProjectionMean

section FFRecovered

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {m n : ℕ} {I : Poly} {T : Finset Frequency}
  {H F : Poly → ℂ} {R L : ℝ}

theorem phase_mul (f g : Frequency) (x : Poly) :
    phase f x * phase g x = phase (f+g) x := by
  simp only [phase,LinearMap.add_apply,AddChar.map_add_eq_mul]

theorem wave_shift (b : Frequency → ℂ) {t : Poly} (ht : t ∈ shifts I n) (m : ℕ) (x : Poly) :
    wave (keptModes m I n) b (x+t) = wave (keptModes m I n) b x := by
  obtain ⟨hv,hd⟩ := mem_filter.mp ht
  refine sum_congr rfl fun f hf => ?_
  rw [phase_add,(phase_one f t).mpr ((mem_filter.mp hf).2 t hv hd),mul_one]

def periodicOn (H : Poly → ℂ) (m n : ℕ) (I : Poly) : Prop :=
  ∀ t ∈ shifts I n, ∀ x ∈ vectors m, H (x+t) = H x

theorem restore_expansion (hn : n ≤ m) (hh : periodicOn H m n I)
    {x : Poly} (hx : x ∈ vectors m) :
    wave (keptModes m I n) (Critical.fourier m H) x = H x := by
  refine Eq.trans ?_ (inversion H hx)
  apply sum_subset (filter_subset _ _)
  intro f hf h
  have hn' : ¬ Through n I f := fun he => h (mem_filter.mpr ⟨hf,he⟩)
  unfold Through at hn'
  push Not at hn'
  obtain ⟨t,ht,hd,hne⟩ := hn'
  have ht' : t ∈ vectors m :=
    mem_vectors.mpr ((mem_vectors.mp ht).trans_le (by exact_mod_cast hn))
  rw [fourier_zero ht' hne (hh t (mem_filter.mpr ⟨ht,hd⟩)),zero_mul]

theorem fourier_bound (hb : ∀ x ∈ vectors m, ‖H x‖ ≤ L) (f : Frequency) : ‖Critical.fourier m H f‖ ≤ L := by
  rw [Critical.fourier,norm_div,norm_pow,Complex.norm_ofNat]
  refine (div_le_iff₀ (by positivity)).mpr ((norm_sum_le _ _).trans ?_)
  have he : L*3^m = (∑ _x ∈ vectors m, L) := by
    rw [sum_const,nsmul_eq_mul,card_vectors,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  rw [he]
  refine sum_le_sum fun x hx => ?_
  rw [norm_mul,Complex.norm_conj,phase_norm,mul_one]
  exact hb x hx

theorem restore_bound (hn : n ≤ m) (hh : periodicOn H m n I)
    (hb : ∀ x ∈ vectors m, ‖H x‖ ≤ L) (hl : 0 ≤ L)
    (hf : ∀ f : Frequency, ‖∑ x ∈ vectors m, F x*phase f x‖ ≤ R)
    (g : Frequency) :
    ‖∑ x ∈ vectors m, H x * F x * phase g x‖ ≤
      (keptModes m I n).card * (L*R) := by
  have he : ∑ x ∈ vectors m, H x * F x * phase g x =
      ∑ f ∈ keptModes m I n, Critical.fourier m H f * ∑ x ∈ vectors m, F x * phase (f+g) x := by
    simp_rw [mul_sum]
    rw [sum_comm (s := keptModes m I n)]
    refine sum_congr rfl fun x hx => ?_
    rw [← restore_expansion hn hh hx,wave,sum_mul,sum_mul]
    refine sum_congr rfl fun f _ => ?_
    rw [← phase_mul]
    ring
  rw [he,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (fourier_bound hb f) (hf (f+g)) (norm_nonneg _) hl

end Pick

end
end FFSum

end FFRecovered

section FFInverse

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}
variable {m n : ℕ} {A C : Poly} {L : ℝ}

def projectionValue (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (x : Poly) : ℂ :=
  wave (keptModes m I n) (combined m (directions s D) (signal E J C a)) x

def restore (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (x : Poly) : ℂ :=
  (directions s D).card / projectionValue E J C I a m n s D x

def thick (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (L : ℝ) : Prop :=
  ∀ x ∈ vectors m, ((directions s D).card:ℝ) ≤ L*localDensity E J C I a m n s D x

theorem Panel.thick (p : Panel D u v s r h j i H U y)
    (he : monicAt v E) (hr : rough y E) (hk : monicAt u J) (hj : rough y J)
    (hej : IsCoprime E J) (hi : monicAt i I) (hm : monicAt h C)
    (hl : v+m ≤ h) (hn : n ≤ m) (ht : j+v+n=h) (hf : IsCoprime E F)
    (ha : E*A+J*C=F) (hh : J ∉ rare E F I D a h j H U u s) :
    Pick.thick E J C I a m n s D (16*(H:ℝ)/U) := by
  intro x hx
  have hu := p.scale
  have hu' : 0 < (U:ℝ) := by exact_mod_cast (by omega : 0 < U)
  rw [div_mul_eq_mul_div,le_div_iff₀ hu',mul_comm]
  exact p.density he hr hk hj hej hi hm hl hx hn ht hf ha hh

theorem restore_periodic (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) :
    periodicOn (restore E J C I a m n s D) m n I := by
  intro t ht x _
  rw [restore,restore,projectionValue,projectionValue,wave_shift _ ht]

theorem restore_eval (ht : thick E J C I a m n s D L) (hL : 0 ≤ L)
    {x : Poly} (hx : x ∈ vectors m) :
    ‖restore E J C I a m n s D x‖ ≤ L ∧
    restore E J C I a m n s D x * projectionValue E J C I a m n s D x = (directions s D).card := by
  let q := projectionValue E J C I a m n s D x
  have h : ((directions s D).card:ℝ) ≤ L*‖q‖ :=
    (ht x hx).trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm q) hL)
  by_cases hz : q = 0
  · rw [hz,norm_zero,mul_zero] at h
    have h0 : (directions s D).card = 0 := by exact_mod_cast h.antisymm (by positivity)
    simp [restore,h0,hL]
  exact ⟨by rw [restore,norm_div,Complex.norm_natCast]; exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr h,
    div_mul_cancel₀ _ hz⟩

theorem restore_point (ht : thick E J C I a m n s D L) (hL : 0 ≤ L)
    {x : Poly} (hx : x ∈ vectors m) (z : ℂ) :
    ‖(directions s D).card - restore E J C I a m n s D x * z‖ ≤
      L*‖z - projectionValue E J C I a m n s D x‖ := by
  obtain ⟨hu,he⟩ := restore_eval ht hL hx
  rw [← he,← mul_sub,norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end Pick

end
end FFSum

end FFInverse

section FFWeights

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52BinnedEventPolynomial
open SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part63.S86CaseTwo

open Critical

namespace Trunc

variable {m z k L : ℕ} {F A B : Poly}

def pass (z : ℕ) (F Y : Poly) : ℝ :=
  if rough z Y ∧ rough z (F-Y) then 1 else 0

def weight (z k : ℕ) (F Y : Poly) : ℝ :=
  testWeight z (3+4*(k+2)*z) (coeff z k) (fun _ => True) (fun _ => True) F Y

theorem pass_iff (F A B : Poly) (z : ℕ) (x : Poly) :
    survives (affineTests F A B) (primeSet z) x ↔ rough z (A+B*x) ∧ rough z (F-(A+B*x)) := by
  simp only [survives,tests_iff,rough]
  grind

theorem pass_eq (F A B : Poly) (z : ℕ) (x : Poly) :
    direct z (affineTests F A B) x = pass z F (A+B*x) := by
  unfold direct pass
  by_cases h : survives (affineTests F A B) (primeSet z) x
  · rw [ite_eq_left h,ite_eq_left ((pass_iff _ _ _ _ _).mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt (pass_iff _ _ _ _ _).mpr h)]

theorem valid_affine (F A B : Poly) (z : ℕ) :
    valid (affineTests F A B) (fun _ => True) (fun _ => True) F A B z := by
  intro P _ x
  have he := tests_iff F A B P x
  simp only [true_and]
  exact not_iff_not.mp (he.trans not_or.symm)

theorem prob_affine (F A : Poly) (hz : 1 ≤ z) (hb : rough z B) :
    prob z (affineTests F A B) (badProb F) = avoid z F := by
  have he (P : Poly) (hp : P ∈ primeSet 1) :
      freq P (affineTests F A B P)ᶜ = localWeight F P :=
    affineTests_compl F A B P (mem_primeSet.mp hp).1 (mem_primeSet.mp hp).2.1
      (hb P (primeSet_mono hz hp))
  rw [prob,prod_congr rfl he]
  change (∏ P ∈ primeSet 1, localWeight F P) * (∏ P ∈ primeSet z \ primeSet 1,
    localWeight F P) = _
  rw [← prod_union sdiff_disjoint.symm,union_sdiff_of_subset (primeSet_mono hz)]
  rfl

theorem weight_error (F A : Poly) (hz : 1 ≤ z) (hd : 3+4*(k+2)*z ≤ m) (hb : rough z B) :
    (∑ x ∈ vectors m, |weight z k F (A+B*x) - pass z F (A+B*x)|) ≤
      3^m * avoid z F * rate 2 k := by
  have he := screen_error hz (valid_affine F A B z) hd (badProb_nonneg F) (fun _ => le_rfl)
    (fun P hp => affineTests_freq F A B P (mem_primeSet.mp (mem_sdiff.mp hp).1).2.1
      (hb P (mem_sdiff.mp hp).1))
  simp_rw [pass_eq,prob_affine F A hz hb] at he
  exact he

end Trunc

end
end FFSum

end FFWeights

section FFInsertion

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {A T Q P b : ℂ} {d w L : ℝ}

theorem insertion (hb : ‖b‖ ≤ 1) (hq : ‖Q‖ ≤ d) (hr : ‖A‖ ≤ L) (hl : 0 ≤ L)
    (hp : A*P = (d:ℂ)) (T : ℂ) (p : Prop) [Decidable p] :
    ‖(d:ℂ) * ((if p then (1:ℂ) else 0)*b) - A*(Q*(w:ℂ)*b)‖ ≤
      L*((if p then ‖T-P‖ else 0)+‖T-Q‖+d*|w-(if p then (1:ℝ) else 0)|) := by
  let t := if p then (1:ℝ) else 0
  have ht : ‖(t:ℂ)‖ ≤ 1 := by unfold t; split <;> simp
  have he : ‖P*t-Q*w‖ ≤ (if p then ‖T-P‖ else 0)+‖T-Q‖+d*|w-t| := by
    have h₁ : ‖(P-T)*t‖ ≤ if p then ‖T-P‖ else 0 := by
      unfold t
      split <;> simp [norm_sub_rev P T]
    have h₂ : ‖(T-Q)*t‖ ≤ ‖T-Q‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ht
    have h₃ : ‖Q*((t:ℂ)-w)‖ ≤ d*|w-t| := by
      rw [norm_mul,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    rw [show P*(t:ℂ)-Q*w = (P-T)*t+(T-Q)*t+Q*(t-w) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  rw [show (if p then (1:ℂ) else 0) = (t:ℂ) by unfold t; split <;> simp,
    ← hp,show A*P*((t:ℂ)*b)-A*(Q*w*b) = A*(P*t-Q*w)*b by ring,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hb).trans ?_
  rw [norm_mul]
  exact mul_le_mul hr he (norm_nonneg _) hl

variable {m n : ℕ} {I : Poly} {G H : Poly → ℂ} {M R : ℝ}

theorem band_transfer (hn : n ≤ m) (hh : periodicOn H m n I)
    (hb : ∀ x ∈ vectors m, ‖H x‖ ≤ L) (hl : 0 ≤ L) (hd : 0 ≤ d)
    (F : Poly → ℂ)
    (he : (∑ x ∈ vectors m, ‖(d:ℂ)*F x-H x*G x‖) ≤ M)
    (hg : ∀ f : Frequency, ‖∑ x ∈ vectors m, G x*phase f x‖ ≤ R)
    (f : Frequency) :
    d*‖∑ x ∈ vectors m, F x*phase f x‖ ≤ M + (keptModes m I n).card * (L*R) := by
  let v := ∑ x ∈ vectors m, H x * G x * phase f x
  let u := (d:ℂ) * ∑ x ∈ vectors m, F x * phase f x
  have hv : ‖v‖ ≤ _ := restore_bound hn hh hb hl hg f
  have hu : ‖u-v‖ ≤ M := by
    unfold u v
    rw [mul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans he)
    intro x _
    rw [← mul_assoc,← sub_mul,norm_mul,phase_norm,mul_one]
  have h := (norm_add_le (u-v) v).trans (add_le_add hu hv)
  rw [sub_add_cancel] at h
  simpa only [u,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] using h

end Pick

end
end FFSum

end FFInsertion

section FFInserted

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}
variable {m n k : ℕ} {A C X V : Poly} {L R : ℝ} {G W : Poly → ℂ}

def hit (E J C : Poly) (a s : ℕ) (D : ι → ℕ) (x : Poly) : ℂ :=
  ∑ t ∈ directions s D, signal E J C a t x

def deviation (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (S : Finset Poly) : ℝ :=
  ∑ x ∈ S, ‖hit E J C a s D x - projectionValue E J C I a m n s D x‖

def omission (E J C : Poly) (a m s : ℕ) (D : ι → ℕ) (G : Poly → ℂ) : ℝ :=
  ∑ x ∈ vectors m, ‖hit E J C a s D x - G x‖

theorem hit_error (ht : thick E J C I a m n s D L) (hl : 0 ≤ L)
    (hw : ∀ x ∈ vectors m, ‖W x‖ ≤ 1)
    (hg : ∀ x ∈ vectors m, ‖G x‖ ≤ (directions s D).card)
    (hy : 1 ≤ y) (hm : 3+4*(k+2)*y ≤ m) (hv : rough y V) (F X : Poly) :
    (∑ x ∈ vectors m, ‖((directions s D).card:ℂ)*((Trunc.pass y F (X+V*x):ℂ)*W x) -
      restore E J C I a m n s D x*(G x*Trunc.weight y k F (X+V*x)*W x)‖) ≤
      L*(deviation E J C I a m n s D (sifted m y F X V) + omission E J C a m s D G +
        (directions s D).card*(3^m*avoid y F*SuperPolyChar2.Part52JointBinBound.rate 2 k)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Trunc.weight_error F X hy hm hv) (Nat.cast_nonneg _))) hl)
  rw [deviation,sifted,sum_filter,omission,mul_sum (s := vectors m) (a := ((directions s D).card:ℝ)),
    ← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨h₁,h₂⟩ := restore_eval ht hl hx
  rw [← Complex.ofReal_natCast] at h₂
  have he := insertion (w := Trunc.weight y k F (X+V*x)) (hw x hx) (hg x hx) h₁ hl h₂
    (hit E J C a s D x) (rough y (X+V*x) ∧ rough y (F-(X+V*x)))
  by_cases hp : rough y (X+V*x) ∧ rough y (F-(X+V*x)) <;>
    simpa [hp,Trunc.pass] using he

def correlation (m : ℕ) (W : Poly → ℂ) (f : Frequency) : ℂ :=
  ∑ x ∈ vectors m, W x*phase f x

theorem row_transfer (ht : thick E J C I a m n s D L) (hl : 0 ≤ L) (hn : n ≤ m)
    (hw : ∀ x ∈ vectors m, ‖W x‖ ≤ 1)
    (hg : ∀ x ∈ vectors m, ‖G x‖ ≤ (directions s D).card)
    (hy : 1 ≤ y) (hm : 3+4*(k+2)*y ≤ m) (hv : rough y V) (F X : Poly)
    (hR : ∀ f, ‖correlation m (fun x => G x*Trunc.weight y k F (X+V*x)*W x) f‖ ≤ R)
    (f : Frequency) :
    (directions s D).card*‖correlation m (fun x => (Trunc.pass y F (X+V*x):ℂ)*W x) f‖ ≤
      L*(deviation E J C I a m n s D (sifted m y F X V) + omission E J C a m s D G +
        (directions s D).card*(3^m*avoid y F*SuperPolyChar2.Part52JointBinBound.rate 2 k)) +
      (keptModes m I n).card*(L*R) := by
  have he := hit_error ht hl hw hg hy hm hv F X
  simp_rw [← Complex.ofReal_natCast (directions s D).card] at he
  exact band_transfer hn (restore_periodic _ _ _ _ _ _ _ _ _)
    (fun _ hx => (restore_eval ht hl hx).1) hl (Nat.cast_nonneg _) _ he hR f

end Pick

end
end FFSum

end FFInserted
