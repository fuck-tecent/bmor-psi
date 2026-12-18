import Conjectures.BenGreen.U4Quadratic.Covering

/-
Version 4.36 port of PFRLogM by Tomás Correia, with the Goldbach cube and exponent comparison.
https://github.com/Toolbloxindex/solved-problems/tree/460b965a5f8614f2d6ca46ba9380830bb163d9e7/research/pfr-optimal-log-torsion/verify/lean4

MIT License

Copyright (c) 2026 Tomás Correia

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- PFRLogM.Inverse.Fourier -/
/-!
Averages are normalized by the cardinality of the domain. Frequency sums are
unnormalized. The character expc carries a minus sign. The function cube is the
eighth power of the Gowers norm, as proved by cube_eq in Twist.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset

abbrev V (p n : ℕ) := Fin n → ZMod p
variable {p n : ℕ} [Fact p.Prime]

def dot (u v : V p n) := ∑ i, u i * v i
def expc (a : ZMod p) : ℂ := ZMod.stdAddChar (-a)
def χ (u v : V p n) : ℂ := expc (dot u v)

@[simp] theorem expc_zero : expc (0 : ZMod p) = 1 := by
  simp [expc,AddChar.map_zero_eq_one]

theorem expc_add (a b : ZMod p) : expc (a+b) = expc a * expc b := by
  simp only [expc,neg_add,AddChar.map_add_eq_mul]

@[simp] theorem norm_expc (a : ZMod p) : ‖expc a‖ = 1 := by
  exact Circle.norm_coe _

theorem expc_conj (a : ZMod p) : conj (expc a) = expc (-a) := by
  apply mul_left_cancel₀ (show expc a ≠ 0 from norm_ne_zero_iff.mp (by simp))
  rw [← expc_add,add_neg_cancel,expc_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_expc]
  norm_num

theorem dot_comm (u v : V p n) : dot u v = dot v u := by simp [dot,mul_comm]
theorem dot_add (u v w : V p n) : dot (u+v) w = dot u w + dot v w := by
  simp [dot,add_mul,Finset.sum_add_distrib]
theorem dot_sub (u v w : V p n) : dot (u-v) w = dot u w - dot v w := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem chi_zero (u : V p n) : χ 0 u = 1 := by simp [χ,dot]
@[simp] theorem chi_zero' (u : V p n) : χ u 0 = 1 := by simp [χ,dot]
@[simp] theorem chi_norm (u v : V p n) : ‖χ u v‖ = 1 := norm_expc _
theorem chi_comm (u v : V p n) : χ u v = χ v u := congrArg expc (dot_comm _ _)
theorem chi_add (u v w : V p n) : χ (u+v) w = χ u w * χ v w := by rw [χ,dot_add,expc_add]; rfl
theorem chi_add' (u v w : V p n) : χ u (v+w) = χ u v * χ u w := by
  rw [chi_comm,chi_add,chi_comm v,chi_comm w]
theorem chi_sub (u v w : V p n) : χ (u-v) w = χ u w * conj (χ v w) := by
  unfold χ
  rw [dot_sub,expc_conj,sub_eq_add_neg,expc_add]
theorem chi_sub' (u v w : V p n) : χ u (v-w) = χ u v * conj (χ u w) := by
  rw [chi_comm,chi_sub,chi_comm v,chi_comm w]

variable {α β : Type*} [Fintype α] [Fintype β]

theorem avg_eq {f g : α → ℂ} (h : ∀ i, f i = g i) : 𝔼 i, f i = 𝔼 i, g i :=
  congrArg (Finset.expect univ) (funext h)

theorem avg_shift [AddCommGroup α] (f : α → ℂ) (a : α) :
    𝔼 i, f (i+a) = 𝔼 i, f i := Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem norm_avg (f : α → ℂ) : ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem conj_avg (f : α → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp [Fintype.expect_eq_sum_div_card]

theorem cast_avg (f : α → ℝ) : ((𝔼 i, f i : ℝ) : ℂ) = 𝔼 i, (f i : ℂ) := by
  simp [Fintype.expect_eq_sum_div_card]

theorem cast_norm_sq (a : ℂ) : ((‖a‖^2:ℝ):ℂ) = a * conj a := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem cancel_avg [AddCommGroup α] (f : α → ℂ)
    (hf : ∀ x y, f (x+y) = f x * f y) {y : α} (hy : f y ≠ 1) :
    𝔼 x, f x = 0 := by
  have he := avg_shift f y
  simp_rw [hf,← Finset.expect_mul] at he
  apply (mul_eq_zero.mp (show (𝔼 x, f x) * (f y - 1) = 0 by rw [mul_sub,he,mul_one,sub_self])).resolve_right
  exact sub_ne_zero.mpr hy

theorem chi_avg (u : V p n) : 𝔼 x, χ u x = if u = 0 then 1 else 0 := by
  split
  · subst u; simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine cancel_avg (χ u) (chi_add' u) (y := Pi.single i 1) ?_
    have hd : dot u (Pi.single i 1) = u i := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [χ,hd,expc,← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
    exact fun he => hi (neg_eq_zero.mp (ZMod.injective_stdAddChar he))

def ft (f : V p n → ℂ) (u : V p n) := 𝔼 x, f x * χ u x
def deriv (f : V p n → ℂ) (h x : V p n) := f (x+h) * conj (f x)
def bias (f : V p n → ℂ) (h u : V p n) := ‖ft (deriv f h) u‖^2
def cube (f : V p n → ℂ) : ℝ := 𝔼 h, 𝔼 k, ‖𝔼 x, deriv (deriv f h) k x‖^2

theorem ft_sq (f : V p n → ℂ) (u : V p n) :
    ((‖ft f u‖^2:ℝ):ℂ) = 𝔼 h, (𝔼 x, deriv f h x) * χ u h := by
  rw [cast_norm_sq,ft,conj_avg,Finset.mul_expect]
  simp_rw [Finset.expect_mul]
  conv_rhs => rw [Finset.expect_comm]
  apply avg_eq
  intro x
  rw [← avg_shift (fun y => f y * χ u y * conj (f x * χ u x)) x]
  apply avg_eq
  intro h
  rw [chi_add',map_mul,deriv,add_comm h x]
  have he := cast_norm_sq (χ u x)
  rw [chi_norm] at he
  norm_num at he
  calc _ = (f (x+h)*conj (f x)*χ u h) * (χ u x * conj (χ u x)) := by ring
       _ = _ := by rw [← he,mul_one]

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Spectrum -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset
variable {p n : ℕ} [Fact p.Prime]

theorem chi_sum (u : V p n) : ∑ x, χ u x = if u = 0 then (Fintype.card (V p n):ℂ) else 0 := by
  have hh := chi_avg u
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hh
  rw [hh]
  split <;> simp

theorem inverse_sq (f : V p n → ℂ) (t : V p n) :
    ∑ u, ((‖ft f u‖^2:ℝ):ℂ) * conj (χ u t) = 𝔼 x, deriv f t x := by
  simp_rw [ft_sq,Finset.expect_mul _ (fun h => (𝔼 x, deriv f h x) * χ _ h),mul_assoc,← chi_sub']
  rw [← Finset.expect_sum_comm]
  simp_rw [← Finset.mul_sum,fun u y => chi_comm u (y-t),chi_sum]
  simp only [sub_eq_zero, mul_ite,mul_zero]
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_ite_eq']
  simp

theorem parseval (f : V p n → ℂ) : ∑ u, ‖ft f u‖^2 = 𝔼 x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,cast_avg,← show (𝔼 x, deriv f 0 x) = 𝔼 x, ((‖f x‖^2:ℝ):ℂ) by
    simp only [deriv,add_zero,cast_norm_sq]]
  simpa only [chi_zero',map_one,mul_one] using inverse_sq f 0

theorem fourth (f : V p n → ℂ) :
    ∑ u, (‖ft f u‖^2)^2 = 𝔼 h, ‖𝔼 x, deriv f h x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,cast_avg]
  have he (u : V p n) :
      (((‖ft f u‖^2)^2:ℝ):ℂ) =
        𝔼 h, conj (𝔼 x, deriv f h x) * (((‖ft f u‖^2:ℝ):ℂ) * conj (χ u h)) := by
    rw [Complex.ofReal_pow,sq]
    conv_lhs => rhs; rw [← Complex.conj_ofReal, ft_sq,conj_avg]
    rw [Finset.mul_expect]
    apply avg_eq
    intro h
    rw [map_mul]
    ring
  simp_rw [he]
  rw [← Finset.expect_sum_comm]
  apply avg_eq
  intro h
  rw [← Finset.mul_sum,inverse_sq,cast_norm_sq,mul_comm]

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Dual -/
/-!
Squaring a Fourier coefficient of a derivative and interchanging the two
derivative directions gives a transform identity on pairs of a point and a
frequency. The normalization factor in dual_mass is the size of the original
vector space.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset
variable {p n : ℕ} [Fact p.Prime]

def angle (a b : V p n × V p n) : ℂ := χ a.2 b.1 * conj (χ b.2 a.1)
def mass (f : V p n → ℂ) (a : V p n × V p n) := bias f a.1 a.2

theorem selfdual (f : V p n → ℂ) (h u : V p n) :
    (bias f h u : ℂ) = 𝔼 k, ∑ v, (bias f k v : ℂ) * angle (h,u) (k,v) := by
  unfold bias
  rw [ft_sq]
  apply avg_eq
  intro k
  have hd : (𝔼 x, deriv (deriv f h) k x) = 𝔼 x, deriv (deriv f k) h x := by
    apply avg_eq
    intro x
    simp only [deriv,map_mul,starRingEnd_self_apply,add_assoc,add_comm k h]
    ring
  rw [hd,← inverse_sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  unfold angle
  dsimp only
  ring

theorem dual_mass (f : V p n → ℂ) (u : V p n × V p n) :
    (mass f u : ℂ) * Fintype.card (V p n) = ∑ v, (mass f v : ℂ) * angle u v := by
  rw [mass,selfdual,Fintype.expect_eq_sum_div_card,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    Fintype.sum_prod_type]
  rfl

theorem spec_sum (f : V p n → ℂ) :
    ∑ a, mass f a ^ 2 = cube f * Fintype.card (V p n) := by
  rw [cube,Fintype.expect_eq_sum_div_card,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun h _ => fourth (deriv f h)

theorem mass_nn (f : V p n → ℂ) (a : V p n × V p n) : 0 ≤ mass f a := sq_nonneg _

theorem deriv_le {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h x : V p n) :
    ‖deriv f h x‖ ≤ 1 := by
  rw [deriv,norm_mul,RCLike.norm_conj]
  exact PFRLogM.product_le_one (hf _) (norm_nonneg _) (hf _)

theorem sum_bias_le {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h : V p n) :
    ∑ u, bias f h u ≤ 1 := by
  unfold bias
  rw [parseval]
  exact Finset.expect_le univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (deriv_le hf h x)

theorem mass_le {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (a : V p n × V p n) :
    mass f a ≤ 1 :=
  (single_le_sum (f := bias f a.1) (fun _ _ => sq_nonneg _) (mem_univ a.2)).trans (sum_bias_le hf _)

theorem mass_total {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ a, mass f a ≤ Fintype.card (V p n) := by
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum (fun h _ => sum_bias_le hf h)).trans (by simp)

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Graph -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

abbrev Pair (p n : ℕ) := V p n × V p n

theorem large_graph {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (hu : 2*a ≤ cube f) :
    ∃ S : Finset (Pair p n), Set.InjOn Prod.fst (S : Set (Pair p n)) ∧
      (∀ u ∈ S, a ≤ mass f u) ∧ a * Fintype.card (V p n) ≤ ∑ u ∈ S, mass f u := by
  classical
  choose v hv using fun h => Finset.exists_max_image univ (bias f h) univ_nonempty
  let T := univ.filter (fun h => a ≤ bias f h (v h))
  let g : V p n → Pair p n := fun h => (h,v h)
  refine ⟨T.image g, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact fun he => congrArg g he
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  · have hm (h : V p n) : ∑ u, bias f h u ^ 2 ≤ a + if a ≤ bias f h (v h) then bias f h (v h) else 0 := by
      calc
        _ ≤ ∑ u, bias f h (v h) * bias f h u := Finset.sum_le_sum fun u _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right ((hv h).2 u (mem_univ _)) (sq_nonneg _)
        _ ≤ bias f h (v h) := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (sq_nonneg _) (sum_bias_le hf h)
        _ ≤ _ := by split <;> linarith
    have hh := Finset.sum_le_sum (s := univ) (fun h _ => hm h)
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,card_univ,nsmul_eq_mul] at hh
    have he := spec_sum f
    rw [Fintype.sum_prod_type] at he
    rw [Finset.sum_image (show Set.InjOn g ↑T from fun _ _ _ _ h => congrArg Prod.fst h)]
    change a * _ ≤ ∑ i ∈ T, bias f i (v i)
    unfold mass at he
    dsimp only at he
    unfold T
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (Fintype.card (V p n)))]

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Lift -/
/-!
A linear section over the range of the first projection extends to the whole
space. Within a coset of the subgroup, a graph point and any vertical residual
determine a subgroup element. Injectivity bounds the number of residuals.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

abbrev MatrixMap (p n : ℕ) [Fact p.Prime] := V p n →ₗ[ZMod p] V p n

theorem lift_linear (H : AddSubgroup (Pair p n)) :
    ∃ M : MatrixMap p n, ∀ a ∈ H, (a.1, M a.1) ∈ H := by
  let L := AddSubgroup.toZModSubmodule p H
  let π := (LinearMap.fst (ZMod p) (V p n) (V p n)).comp L.subtype
  obtain ⟨g,hg⟩ := π.rangeRestrict.exists_rightInverse_of_surjective π.range_rangeRestrict
  obtain ⟨F,hF⟩ := g.exists_extend
  refine ⟨(LinearMap.snd (ZMod p) (V p n) (V p n)).comp (L.subtype.comp F),?_⟩
  intro a ha
  let x : L := ⟨a,ha⟩
  have he : π (F a.1) = a.1 := by
    have hh : F a.1 = g (π.rangeRestrict x) := LinearMap.congr_fun hF (π.rangeRestrict x)
    rw [hh]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (π.rangeRestrict x))
  have hm : (F a.1).val ∈ H := (F a.1).property
  exact (show (F a.1).val = (a.1,(F a.1).val.2) from Prod.ext he rfl) ▸ hm

theorem big_fibre {α β : Type} [DecidableEq β] {A : Finset α} (ha : A.Nonempty)
    {X : Finset β} (f : α → β) (hf : ∀ a ∈ A, f a ∈ X) :
    ∃ x ∈ X, A.card ≤ X.card * (A.filter fun a => f a = x).card := by
  obtain ⟨a,h⟩ := ha
  obtain ⟨x,hx,he⟩ := Finset.exists_max_image X (fun x => (A.filter fun a => f a = x).card)
    ⟨f a,hf a h⟩
  refine ⟨x,hx,?_⟩
  conv_lhs => rw [card_eq_sum_card_fiberwise hf]
  simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum he


theorem graph_coset {H : AddSubgroup (Pair p n)} {A : Finset (Pair p n)}
    (hi : Set.InjOn Prod.fst (A : Set (Pair p n))) {x : Pair p n} (hx : ∀ a ∈ A, a-x ∈ H) :
    ∃ (M : MatrixMap p n) (b : Pair p n → V p n),
      A.card * (A.image b).card ≤ Nat.card H ∧
      ∀ a : Pair p n, a.2 = M a.1 + (b a + (x.2 - M x.1)) := by
  classical
  obtain ⟨M,hm⟩ := lift_linear H
  let b := fun a : Pair p n => (a-x).2 - M (a-x).1
  refine ⟨M,b,?_,fun a => by simp only [b,Prod.fst_sub,Prod.snd_sub,map_sub]; abel⟩
  let T := A ×ˢ A.image b
  let g : Pair p n × V p n → Pair p n :=
    fun z => ((z.1-x).1, M (z.1-x).1 + z.2)
  have hg : Set.InjOn g (T : Set _) := by
    rintro ⟨a,u⟩ h1 ⟨c,v⟩ h2 he
    simp only [g,Prod.fst_sub,Prod.mk.injEq,sub_left_inj] at he
    obtain rfl := hi (mem_product.mp h1).1 (mem_product.mp h2).1 he.1
    exact Prod.ext rfl (add_left_cancel he.2)
  have he : T.image g ⊆ (H : Set (Pair p n)).toFinset := by
    intro z hz
    obtain ⟨⟨a,u⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hu⟩ := mem_product.mp h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    have hc' : ((0:V p n),b c) ∈ H := by
      have he : c-x - ((c-x).1,M (c-x).1) = ((0:V p n),b c) :=
        Prod.ext (sub_self _) rfl
      rw [← he]
      exact H.sub_mem (hx c hc) (hm _ (hx c hc))
    simpa [g] using H.add_mem (hm _ (hx a ha)) hc'
  have hc := Finset.card_le_card he
  rw [card_image_of_injOn hg,Set.toFinset_card] at hc
  rw [← Finset.card_product,Nat.card_eq_fintype_card]
  exact hc


theorem covered_graph {T : Finset (Pair p n)} (ht : T.Nonempty)
    (hi : Set.InjOn Prod.fst (T : Set (Pair p n))) {H : AddSubgroup (Pair p n)}
    (hh : Nat.card H ≤ T.card) {X : Finset (Pair p n)}
    (hx : ∀ a ∈ T, ∃ x ∈ X, a-x ∈ H) :
    ∃ (M : MatrixMap p n) (w : V p n) (B : Finset (Pair p n)), B ⊆ T ∧
      T.card ≤ X.card^2*B.card ∧ ∀ a ∈ B, a.2 = M a.1 + w := by
  classical
  choose! g hg hg' using hx
  obtain ⟨x,_,hc⟩ := big_fibre ht g hg
  let A := T.filter fun a => g a = x
  have ha : A ⊆ T := filter_subset _ _
  have hp : A.Nonempty := by
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left (ht.card_pos.trans_le hc))
  obtain ⟨M,b,hb,he⟩ := graph_coset (H := H) (x := x) (hi.mono ha)
    (fun a h => by rw [← (mem_filter.mp h).2]; exact hg' a (ha h))
  have hk : (A.image b).card ≤ X.card := by
    apply Nat.le_of_mul_le_mul_left _ hp.card_pos
    rw [mul_comm _ X.card]
    exact hb.trans (hh.trans hc)
  obtain ⟨z,_,hz⟩ := big_fibre (X := A.image b) hp b (fun a h => mem_image_of_mem b h)
  refine ⟨M,z + (x.2-M x.1),A.filter (fun a => b a = z),(filter_subset _ _).trans ha,?_,?_⟩
  · rw [sq,mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ (hz.trans (Nat.mul_le_mul_right _ hk)))
  · intro a h
    rw [he a,(mem_filter.mp h).2]

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Energy -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def rep (S : Finset G) (d : G) : ℝ := (S.filter fun x => x-d ∈ S).card

omit [Fintype G] in
theorem rep_nn (S : Finset G) (d : G) : 0 ≤ rep S d := Nat.cast_nonneg _

theorem sum_rep {R : Type} [CommRing R] (S : Finset G) (f : G → R) :
    ∑ d, ((S.filter fun x => x-d ∈ S).card : R) * f d =
      ∑ x ∈ S, ∑ y ∈ S, f (x-y) := by
  simp_rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he := Fintype.sum_equiv (Equiv.subLeft x)
    (fun d => if x-d ∈ S then f d else 0) (fun y => if y ∈ S then f (x-y) else 0)
    (fun d => by simp)
  simpa [← Finset.sum_filter] using he

variable {p n : ℕ} [Fact p.Prime]

def waves (S : Finset (Pair p n)) (v : Pair p n) := ∑ u ∈ S, angle u v

theorem angle_sub (x y v : Pair p n) :
    angle (x-y) v = angle x v * conj (angle y v) := by
  simp only [angle,Prod.fst_sub,Prod.snd_sub,chi_sub,chi_sub',map_mul,starRingEnd_self_apply]
  ring

theorem waves_sq (S : Finset (Pair p n)) (v : Pair p n) :
    ((‖waves S v‖^2:ℝ):ℂ) = ∑ d, (rep S d:ℂ) * angle d v := by
  simp only [rep,Complex.ofReal_natCast,sum_rep,angle_sub,cast_norm_sq,waves,map_sum,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem angle_sum (x y : Pair p n) :
    ∑ v, angle (x-y) v = if x=y then (Fintype.card (V p n):ℂ)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [angle,Prod.fst_sub,Prod.snd_sub,← Finset.mul_sum,← Finset.sum_mul,← map_sum,
    fun u => chi_comm u (x.1 - y.1),chi_sum,sub_eq_zero,Prod.ext_iff]
  split_ifs <;> simp_all [sq]


theorem waves_four (S : Finset (Pair p n)) :
    ∑ v, (‖waves S v‖^2)^2 = (Fintype.card (V p n):ℝ)^2 * ∑ d, rep S d ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum,Finset.mul_sum]
  have he (v : Pair p n) :
      (((‖waves S v‖^2)^2:ℝ):ℂ) =
      ∑ x, ∑ y, ((rep S x:ℂ)*rep S y)*angle (x-y) v := by
    rw [Complex.ofReal_pow,sq]
    conv_lhs => rhs; rw [← Complex.conj_ofReal]
    rw [waves_sq,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [angle_sub,map_mul,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,angle_sum,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq]
  simp [mul_comm,sq,mul_assoc]

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Moment -/
/-!
The graph has at most one frequency above each point. Summing the transform
identity over this graph gives a large weighted moment. Two Cauchy-Schwarz
inequalities and the fourth moment of the character sum give additive energy.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

theorem weighted_sq {ι : Type} [Fintype ι] {w : ι → ℝ} (g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {N : ℝ} (hN : ∑ i, w i ≤ N) :
    (∑ i, w i * g i)^2 ≤ N * ∑ i, w i * (g i)^2 := by
  have hn (i : ι) (_ : i ∈ univ) := mul_nonneg (hw i) (sq_nonneg (g i))
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => hw i) hn ?_).trans
    (mul_le_mul_of_nonneg_right hN (sum_nonneg hn))
  intro i _
  exact le_of_eq (by ring)

theorem graph_energy {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (hu : 2*a ≤ cube f) :
    ∃ S : Finset (Pair p n), Set.InjOn Prod.fst (S : Set (Pair p n)) ∧
      (∀ u ∈ S, a ≤ mass f u) ∧ a * Fintype.card (V p n) ≤ S.card ∧
      a^4 * (S.card:ℝ)^3 ≤ ∑ d, rep S d ^ 2 := by
  obtain ⟨S,hi,hs,hm⟩ := large_graph hf ha hu
  let N := (Fintype.card (V p n):ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hc : (S.card:ℝ) ≤ N := by
    unfold N
    exact_mod_cast (Finset.card_image_of_injOn hi).symm.trans_le (Finset.card_le_univ _)
  refine ⟨S,hi,hs,hm.trans ?_,?_⟩
  · simpa using Finset.sum_le_sum (s := S) (fun u _ => mass_le hf u)
  have bound : a*N*N ≤ ∑ v, mass f v * ‖waves S v‖ := by
    have h : ((∑ u ∈ S, mass f u) * N : ℝ) = ‖∑ v, (mass f v:ℂ) * waves S v‖ := by
      have hh : (((∑ u ∈ S, mass f u) * N : ℝ):ℂ) = ∑ v, (mass f v:ℂ) * waves S v := by
        simp only [N,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,Finset.sum_mul,dual_mass,
          waves,Finset.mul_sum]
        exact Finset.sum_comm
      rw [← hh,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (sum_nonneg (fun _ _ => mass_nn _ _)) hn.le)]
    refine (mul_le_mul_of_nonneg_right hm hn.le).trans (h.trans_le ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_nn _ _)]
  have h1 := (pow_le_pow_left₀ (by positivity) bound 2).trans
    (weighted_sq (fun v => ‖waves S v‖) (mass_nn f) (mass_total hf))
  have h2 := weighted_sq (fun v => ‖waves S v‖^2) (mass_nn f) (mass_total hf)
  apply le_of_mul_le_mul_left _ (show 0 < N^5 by positivity)
  calc
    _ ≤ N^5 * (a^4 * N^3) := by gcongr
    _ = ((a*N*N)^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = N^2 * (∑ v, mass f v * ‖waves S v‖^2)^2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg N)
    _ ≤ N^2 * (N * ∑ v, (‖waves S v‖^2)^2) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hn.le) (sq_nonneg _)
      intro v _
      exact mul_le_of_le_one_left (sq_nonneg _) (mass_le hf v)
    _ = _ := by rw [waves_four]; unfold N; ring

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Popular -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def nb (S D : Finset G) (v : G) := S.filter fun u => u-v ∈ D

theorem popular [Fintype G] {S : Finset G} (hs : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (he : 2*r*(S.card:ℝ)^3 ≤ ∑ d, rep S d ^ 2) :
    ∃ D : Finset G, (D.card:ℝ)*r ≤ S.card ∧
      r*(S.card:ℝ)^2 ≤ ∑ v ∈ S, ((nb S D v).card : ℝ) := by
  let D := univ.filter (fun d => r*S.card ≤ rep S d)
  have ht : ∑ d, rep S d = (S.card:ℝ)^2 := by
    simpa [rep,sq] using sum_rep S (fun _ => (1:ℝ))
  have hh : ∑ d ∈ D, rep S d = ∑ v ∈ S, ((nb S D v).card : ℝ) := by
    have hh := sum_rep S (fun d => if d ∈ D then (1:ℝ) else 0)
    conv_rhs at hh => rw [Finset.sum_comm]
    simpa [rep,nb,mul_ite,← Finset.sum_filter] using hh
  have hp : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  refine ⟨D,?_,?_⟩
  · have hh' := Finset.sum_le_sum (s := D) (f := fun _ => r*S.card) (g := rep S)
      (fun d hd => (mem_filter.mp hd).2)
    rw [Finset.sum_const,nsmul_eq_mul] at hh'
    have h := hh'.trans (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun d _ _ => rep_nn S d))
    rw [ht,← mul_assoc,sq] at h
    exact le_of_mul_le_mul_right h hp
  · have h (d : G) (_ : d ∈ univ) :
        rep S d ^ 2 ≤ r*S.card * rep S d + S.card * (if d ∈ D then rep S d else 0) := by
      have h := rep_nn S d
      have hl : rep S d ≤ S.card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      rw [sq]
      split
      · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right hl h)
      · rename_i hn
        simp only [D,mem_filter,mem_univ,true_and,not_le] at hn
        rw [mul_zero,add_zero]
        exact mul_le_mul_of_nonneg_right hn.le h
    have hx := he.trans (Finset.sum_le_sum h)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ht,← Finset.sum_filter] at hx
    simp only [filter_mem_eq_inter,univ_inter,hh] at hx
    apply le_of_mul_le_mul_left _ hp
    linarith


def joint (S D : Finset G) (u z : G) := S.filter fun w => u-w ∈ D ∧ z-w ∈ D

def bad (S D : Finset G) (t : ℝ) (U : Finset G) (u : G) :=
  U.filter (fun z => ((joint S D u z).card : ℝ) < t)

def loss (S D : Finset G) (t : ℝ) (U : Finset G) : ℝ :=
  ∑ u ∈ U, ((bad S D t U u).card:ℝ)

theorem loss_total (S D : Finset G) {t : ℝ} (ht : 0 ≤ t) :
    ∑ w ∈ S, loss S D t (nb S D w) ≤ (S.card:ℝ)^2 * t := by
  let F (u z w : G) : ℝ := if ((joint S D u z).card:ℝ) < t then
    (if u-w ∈ D ∧ z-w ∈ D then 1 else 0) else 0
  have he (w : G) : loss S D t (nb S D w) = ∑ u ∈ S, ∑ z ∈ S, F u z w := by
    unfold loss bad nb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcard (s : Finset G) : (s.card:ℝ) = ∑ _x ∈ s, (1:ℝ) := by simp
    rw [hcard,Finset.sum_filter,Finset.sum_filter]
    split
    · rename_i h
      exact Finset.sum_congr rfl fun z _ => by simp only [F,h,true_and]; split_ifs <;> rfl
    · rename_i h
      simp [F,h]
  simp_rw [he]
  rw [Finset.sum_comm, sq, mul_assoc, ← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z _
  by_cases h : ((joint S D u z).card:ℝ) < t
  · simp [F,h]
    exact h.le
  · simpa [F,h] using ht

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Trim -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem neighborhood {S D : Finset G} (hs : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (hd : r*(S.card:ℝ)^2 ≤ ∑ v ∈ S, ((nb S D v).card : ℝ)) :
    ∃ U ⊆ S, r*S.card/2 ≤ U.card ∧
      16 * loss S D (r^2*S.card/32) U ≤ (U.card:ℝ)^2 := by
  let t := r^2*S.card/32
  have hp : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun v => ((nb S D v).card:ℝ))
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  have hh : r^2*(S.card:ℝ)^3 ≤ ∑ i ∈ S, ((nb S D i).card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hp
    exact (by ring : (S.card:ℝ)*(r^2*(S.card:ℝ)^3) = (r*(S.card:ℝ)^2)^2).trans_le
      ((pow_le_pow_left₀ (by positivity) hd 2).trans hc)
  have he : ∑ _v ∈ S, (r*S.card)^2 / 2 ≤ ∑ v ∈ S,
      (((nb S D v).card:ℝ)^2 - 16 * loss S D t (nb S D v)) := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    have hl := loss_total S D (t := t) (by unfold t; positivity)
    unfold t at *
    linarith
  obtain ⟨v,_,hv⟩ := Finset.exists_le_of_sum_le hs he
  refine ⟨nb S D v,filter_subset _ _,?_,?_⟩
  · have hl : 0 ≤ loss S D t (nb S D v) := by unfold loss; positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (nb S D v).card]
  · nlinarith [sq_nonneg (r*S.card)]


theorem trim {S D U : Finset G} {t : ℝ} (hu : (0:ℝ) < U.card)
    (h : 16 * loss S D t U ≤ (U.card:ℝ)^2) :
    ∃ T ⊆ U, (U.card:ℝ)/2 ≤ T.card ∧ ∀ u ∈ T, ∀ v ∈ T,
      ∃ Z : Finset G, (U.card:ℝ)/2 ≤ Z.card ∧ ∀ z ∈ Z,
        t ≤ (joint S D u z).card ∧ t ≤ (joint S D v z).card := by
  let B := U.filter fun u => (U.card:ℝ) / 4 < (bad S D t U u).card
  have hb (u : G) (hu' : u ∈ U \ B) : ((bad S D t U u).card:ℝ) ≤ (U.card:ℝ)/4 :=
    le_of_not_gt fun hh => (mem_sdiff.mp hu').2 (mem_filter.mpr ⟨(mem_sdiff.mp hu').1,hh⟩)
  refine ⟨U \ B,sdiff_subset,?_,?_⟩
  · have hh : ∑ _u ∈ B, (U.card:ℝ)/4 ≤ loss S D t U := by
      exact (Finset.sum_le_sum (g := fun u => ((bad S D t U u).card:ℝ))
        (fun u hu => (mem_filter.mp hu).2.le)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    have hc : (U.card:ℝ) ≤ (U \ B).card + (B.card:ℝ) := by exact_mod_cast card_le_card_sdiff_add_card
    apply le_of_mul_le_mul_left _ hu
    nlinarith
  · intro u hu' v hv
    let W := bad S D t U u ∪ bad S D t U v
    refine ⟨U \ W,?_,?_⟩
    · have h1 : (U.card:ℝ) ≤ (U \ W).card + (W.card:ℝ) := by exact_mod_cast card_le_card_sdiff_add_card
      have h2 : (W.card:ℝ) ≤ (bad S D t U u).card + ((bad S D t U v).card:ℝ) := by
        exact_mod_cast card_union_le _ _
      linarith [hb u hu',hb v hv]
    · intro z hz
      obtain ⟨hz',hn⟩ := mem_sdiff.mp hz
      exact ⟨le_of_not_gt fun ht => hn (mem_union_left _ (mem_filter.mpr ⟨hz',ht⟩)),
        le_of_not_gt fun ht => hn (mem_union_right _ (mem_filter.mpr ⟨hz',ht⟩))⟩

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Paths -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

abbrev Quad (G : Type) := (G × G) × G × G
def gap (x : Quad G) := x.1.1 - x.1.2 + x.2.1 - x.2.2
def quad (D : Finset G) := (D ×ˢ D) ×ˢ (D ×ˢ D)

theorem paths {S D Z : Finset G} {u v : G} {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ z ∈ Z, t ≤ (joint S D u z).card ∧ t ≤ (joint S D v z).card) :
    (Z.card:ℝ)*t^2 ≤ ((quad D).filter (fun x => gap x = u-v)).card := by
  let P := Z.sigma (fun z => joint S D u z ×ˢ joint S D v z)
  let f : (Σ _z : G, G × G) → Quad G := fun ⟨z,w,w'⟩ => ((u-w,z-w),(z-w',v-w'))
  have hi : Function.Injective f := by
    rintro ⟨z,w,w'⟩ ⟨a,b,c⟩ h
    simp only [f,Prod.mk.injEq,sub_right_inj] at h
    obtain ⟨⟨rfl,hz'⟩,_,rfl⟩ := h
    obtain rfl := sub_left_inj.mp hz'
    rfl
  have hc : P.image f ⊆ (quad D).filter (fun x => gap x = u-v) := by
    intro x hx
    obtain ⟨⟨z,w,w'⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨_,h⟩ := mem_sigma.mp hy
    obtain ⟨h1,h2⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr (mem_filter.mp h1).2,
      mem_product.mpr (mem_filter.mp h2).2.symm⟩,by simp only [f,gap]; abel⟩
  have he := card_le_card hc
  rw [card_image_of_injective _ hi] at he
  refine le_trans ?_ (Nat.cast_le.mpr he)
  unfold P
  rw [card_sigma,Nat.cast_sum,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z h
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul (hz z h).1 (hz z h).2 ht (by positivity)

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.BSG -/
/-!
The popular differences define a bipartite graph. A neighbourhood with few
bad pairs gives many paths of length four for every surviving pair of endpoints.
Counting these paths by their four differences bounds the difference set.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem bsg [Fintype G] {S : Finset G} (hs : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (he : 2*r*(S.card:ℝ)^3 ≤ ∑ d, rep S d ^ 2) :
    ∃ T ⊆ S, r*S.card/4 ≤ T.card ∧ ((T-T).card:ℝ) ≤ (16384/r^10)*T.card := by
  obtain ⟨D,hD,hd⟩ := popular hs hr he
  obtain ⟨U,hu,hc,hl⟩ := neighborhood hs hr hd
  have hp : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  obtain ⟨T,ht,hn,hz⟩ := trim (lt_of_lt_of_le (by positivity) hc) hl
  have hsize : r*S.card/4 ≤ T.card := by linarith
  refine ⟨T,ht.trans hu,hsize,?_⟩
  have hh : ((T-T).card:ℝ) * (r^5*(S.card:ℝ)^3/4096) ≤ (D.card:ℝ)^4 := by
    have hg : ((quad D).card:ℝ) = (D.card:ℝ)^4 := by simp [quad]; ring
    rw [← hg,← nsmul_eq_mul,← Finset.sum_const]
    have hb := card_filter_le (quad D) (fun x => gap x ∈ T-T)
    rw [← sum_card_fiberwise_eq_card_filter] at hb
    refine le_trans ?_ (Nat.cast_le.mpr hb)
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro d hd'
    obtain ⟨u,hu',v,hv,rfl⟩ := mem_sub.mp hd'
    obtain ⟨Z,hZ,hz'⟩ := hz u hu' v hv
    refine le_trans ?_ (paths (by positivity) hz')
    calc
      _ = (r*S.card/4)*(r^2*S.card/32)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (S.card:ℝ)^3 by positivity)
  calc
    _ = (((T-T).card:ℝ) * (r^5*(S.card:ℝ)^3/4096) * r^4) * (4096*r) := by ring
    _ ≤ ((D.card:ℝ)*r)^4 * (4096*r) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
    _ ≤ (S.card:ℝ)^4 * (4096*r) := by gcongr
    _ = 16384 * (r*S.card/4) * (S.card:ℝ)^3 := by ring
    _ ≤ _ := by gcongr

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.LinearBias -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def PairCover (p : ℕ) [Fact p.Prime] (C : ℝ) : Prop :=
  ∀ {d : ℕ} {T : Finset (Pair p d)}, T.Nonempty → ∀ {K : ℝ}, ((T-T).card:ℝ) ≤ K*T.card →
    ∃ (H : AddSubgroup (Pair p d)) (X : Finset (Pair p d)), Nat.card H ≤ T.card ∧
      (X.card:ℝ) ≤ p*K^C ∧ ∀ a ∈ T, ∃ x ∈ X, a-x ∈ H

def linearMean (f : V p n → ℂ) (M : MatrixMap p n) (w : V p n) :=
  𝔼 h, bias f h (M h + w)

theorem large_linearMean {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {C : ℝ}
    (hC : PairCover p C) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : 2*r = a^4) (hu : 2*a ≤ cube f) :
    ∃ (M : MatrixMap p n) (w : V p n),
      a^2 * r / (4 * ((p:ℝ) * (16384/r^10)^C)^2) ≤ linearMean f M w := by
  obtain ⟨S,hi,hs,hc,he⟩ := graph_energy hf ha hu
  have hp : (0:ℝ) < S.card := lt_of_lt_of_le (by positivity) hc
  rw [← hra] at he
  obtain ⟨T,ht,hn,hd⟩ := bsg (Finset.card_pos.mp (by exact_mod_cast hp)) hr he
  have ht' : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) hn
  have ht0 := Finset.card_pos.mp (show 0 < T.card by exact_mod_cast ht')
  obtain ⟨H,X,hh,hX,hx⟩ := hC ht0 hd
  obtain ⟨M,w,B,hb,hb',hg⟩ := covered_graph ht0 (hi.mono ht) hh hx
  refine ⟨M,w,?_⟩
  let R := (p:ℝ) * (16384/r^10)^C
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have hR : 0 < R := by unfold R; positivity
  have h1 : (T.card:ℝ) ≤ R^2 * B.card := by
    refine le_trans (b := (X.card:ℝ)^2*B.card) (by exact_mod_cast hb') ?_
    unfold R
    gcongr
  have h2 : (B.card:ℝ)*a ≤ ∑ h, bias f h (M h + w) := by
    refine le_trans (b := ∑ h ∈ B.image Prod.fst, bias f h (M h + w)) ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    rw [Finset.sum_image (hi.mono (hb.trans ht)),← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro u hu'
    rw [← hg u hu']
    exact hs u (ht (hb hu'))
  rw [linearMean,Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc
    _ = r*(a * Fintype.card (V p n))/4 * a * 4 := by ring
    _ ≤ (T.card:ℝ)*a*4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((by gcongr : r*(a * Fintype.card (V p n))/4 ≤ r*S.card/4).trans hn) ha.le) (by norm_num)
    _ ≤ R^2*B.card*a*4 := by gcongr
    _ = (B.card:ℝ)*a*(4*R^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Cover -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def Cover (p : ℕ) [Fact p.Prime] (C : ℝ) : Prop :=
  ∀ {d : ℕ} {T : Finset (V p d)}, T.Nonempty → ∀ {K : ℝ}, ((T-T).card:ℝ) ≤ K*T.card →
    ∃ (H : AddSubgroup (V p d)) (X : Finset (V p d)), Nat.card H ≤ T.card ∧
      (X.card:ℝ) ≤ p*K^C ∧ ∀ a ∈ T, ∃ x ∈ X, a-x ∈ H

def join (p n : ℕ) [Fact p.Prime] : Pair p n ≃+ V p (n+n) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) (ZMod p) (ZMod p)).symm.toAddEquiv.trans
    { toEquiv := Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)
      map_add' := by intro a b; rfl }

theorem pair_cover {C : ℝ} (hc : Cover p C) : PairCover p C := by
  intro d T ht K hd
  let e := join p d
  have he : T.image e - T.image e ⊆ (T-T).image e := by
    intro x hx
    obtain ⟨_,ha,_,hb,rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨a,ha0,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨a-b,Finset.mem_sub.mpr ⟨a,ha0,b,hb0,rfl⟩,map_sub _ _ _⟩
  have h : ((T.image e - T.image e).card:ℝ) ≤ K*(T.image e).card := by
    rw [Finset.card_image_of_injective _ e.injective]
    exact (Nat.cast_le.mpr ((card_le_card he).trans card_image_le)).trans hd
  obtain ⟨H,X,hH,hX,hx⟩ := hc (ht.image e) h
  rw [card_image_of_injective _ e.injective] at hH
  refine ⟨H.map e.symm.toAddMonoidHom,X.image e.symm,?_,?_,?_⟩
  · rw [AddSubgroup.card_map_of_injective e.symm.injective]
    exact hH
  · rwa [card_image_of_injective _ e.symm.injective]
  · intro a ha
    obtain ⟨x,hx',h⟩ := hx (e a) (mem_image_of_mem e ha)
    refine ⟨e.symm x,mem_image_of_mem _ hx',AddSubgroup.mem_map.mpr ⟨_,h,?_⟩⟩
    change e.symm (e a - x) = _
    rw [map_sub,e.symm_apply_apply]

theorem vector_torsion : HasTorsion p (V p n) := by
  apply hasTorsion_pi
  intro g
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem cover_log (hp : 3 ≤ p) : Cover p (188*(Nat.clog 2 p:ℝ)-72) := by
  intro d T ht K hd
  obtain ⟨H,X,_,hh,hx,h⟩ := log_cover_ambient (by omega : 2 ≤ p) vector_torsion ht (Or.inr hd)
  have he : maxPrimeFactor p = p := by
    simpa using maxPrimeFactor_prime_pow (a := 1) (Fact.out : p.Prime) le_rfl
  rw [he] at hx
  exact ⟨H,X,hh,hx,h⟩

theorem cover_three : Cover 3 (797/50) := by
  intro d T ht K hd
  obtain ⟨H,X,_,hh,hx,h⟩ := ternary_cover_ambient vector_torsion ht (Or.inr hd)
  exact ⟨H,X,hh,by simpa using hx,h⟩

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Twist -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

theorem zero_ft (g : V p n → ℂ) :
    ((‖𝔼 x, g x‖^2:ℝ):ℂ) = 𝔼 k, 𝔼 x, deriv g k x := by
  simpa [ft] using ft_sq g 0

theorem cube_eq (f : V p n → ℂ) :
    (cube f:ℂ) = 𝔼 h, 𝔼 k, 𝔼 a, 𝔼 x, deriv (deriv (deriv f h) k) a x := by
  simp only [cube,cast_avg,zero_ft]

def twist (g ω : V p n → ℂ) (h : V p n) := ‖𝔼 x, deriv g h x * ω x‖^2

theorem twist_eq (g ω : V p n → ℂ) (ho : ∀ x y, ω (x+y) = ω x * ω y) (hn : ∀ x, ‖ω x‖ = 1) :
    ((𝔼 h, twist g ω h : ℝ):ℂ) = 𝔼 k, ((‖𝔼 x, deriv g k x‖^2:ℝ):ℂ) * ω k := by
  rw [cast_avg]
  simp_rw [twist,zero_ft,Finset.expect_mul]
  rw [Finset.expect_comm]
  apply avg_eq
  intro k
  apply avg_eq
  intro h
  apply avg_eq
  intro x
  have he := cast_norm_sq (ω x)
  rw [hn] at he
  norm_num at he
  simp only [deriv,ho,map_mul,starRingEnd_self_apply,add_assoc,add_comm k h]
  conv_rhs => rw [← mul_one (_ * ω k),he]
  ring

theorem twist_bound {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (ω : V p n → ℂ)
    (ho : ∀ x y, ω (x+y) = ω x * ω y) (hn : ∀ x, ‖ω x‖ = 1) :
    ∃ u, (𝔼 h, twist g ω h) ≤ ‖ft g u‖^2 := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image univ (fun u => ‖ft g u‖^2) univ_nonempty
  refine ⟨u,le_trans (b := ∑ u, (‖ft g u‖^2)^2) ?_ ?_⟩
  · have hh : 0 ≤ 𝔼 h, twist g ω h := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
    rw [← Real.norm_of_nonneg hh,← Complex.norm_real,twist_eq g ω ho hn,fourth]
    refine (norm_avg _).trans (Finset.expect_le_expect ?_)
    intro k _
    rw [norm_mul,hn,mul_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  · calc
      _ ≤ ∑ v, ‖ft g u‖^2 * ‖ft g v‖^2 := by
        apply Finset.sum_le_sum
        intro v hv
        rw [sq (‖ft g v‖^2)]
        exact mul_le_mul_of_nonneg_right (hu v hv) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum,parseval]
        exact mul_le_of_le_one_right (sq_nonneg _) (Finset.expect_le univ_nonempty
          (fun x _ => pow_le_one₀ (norm_nonneg _) (hg x)))

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Skew -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

theorem dot_add' (u v w : V p n) : dot u (v+w) = dot u v + dot u w := by
  rw [dot_comm,dot_add,dot_comm v,dot_comm w]

theorem dot_sub' (u v w : V p n) : dot u (v-w) = dot u v - dot u w := by
  rw [dot_comm,dot_sub,dot_comm v,dot_comm w]

def skew (M : MatrixMap p n) (x y : V p n) := dot (M x) y - dot (M y) x

theorem skew_add (M : MatrixMap p n) (x y z : V p n) :
    skew M (x+y) z = skew M x z + skew M y z := by
  simp only [skew,map_add,dot_add,dot_add']
  ring

theorem skew_sub (M : MatrixMap p n) (x y z : V p n) :
    skew M x (y-z) = skew M x y - skew M x z := by
  simp only [skew,map_sub,dot_sub,dot_sub']
  ring

def rad (M : MatrixMap p n) (y : V p n) : ℝ := if ∀ x, skew M x y = 0 then 1 else 0

theorem rad_nn (M : MatrixMap p n) (y : V p n) : 0 ≤ rad M y := by unfold rad; split <;> simp

theorem skew_avg (M : MatrixMap p n) (y : V p n) :
    𝔼 x, expc (skew M x y) = (rad M y : ℂ) := by
  unfold rad
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨x,hx⟩ := not_forall.mp h
    rw [Complex.ofReal_zero]
    refine cancel_avg (fun z => expc (skew M z y)) (fun a b => by rw [skew_add,expc_add]) (y := x) ?_
    rw [expc,← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
    exact fun he => hx (neg_eq_zero.mp (ZMod.injective_stdAddChar he))

theorem avg_sq {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → ℂ) :
    ‖𝔼 i, g i‖^2 ≤ 𝔼 i, ‖g i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_avg g) 2).trans ?_
  simpa using Finset.expect_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => ‖g i‖)

theorem shift_rad (M : MatrixMap p n) (z : V p n) :
    𝔼 y, rad M (y-z) = 𝔼 y, rad M y :=
  Fintype.expect_equiv (Equiv.subRight z) _ _ (fun _ => rfl)


def kernel (M : MatrixMap p n) (B : V p n → ℂ) (x : V p n) :=
  𝔼 y, B y * expc (skew M x y)

theorem kernel_sq (M : MatrixMap p n) (B : V p n → ℂ) :
    ((𝔼 x, ‖kernel M B x‖^2:ℝ):ℂ) =
      𝔼 z, 𝔼 y, B y * conj (B z) * (rad M (y-z) : ℂ) := by
  rw [cast_avg]
  simp_rw [cast_norm_sq,kernel,conj_avg,Finset.mul_expect,Finset.expect_mul]
  rw [Finset.expect_comm]
  apply avg_eq
  intro z
  rw [Finset.expect_comm]
  apply avg_eq
  intro y
  rw [← skew_avg,Finset.mul_expect]
  apply avg_eq
  intro x
  rw [map_mul,expc_conj,skew_sub,sub_eq_add_neg,expc_add]
  ring

theorem skew_bound (M : MatrixMap p n) {A B : V p n → ℂ} (ha : ∀ x, ‖A x‖ ≤ 1)
    (hb : ∀ x, ‖B x‖ ≤ 1) :
    ‖𝔼 x, A x * kernel M B x‖^2 ≤ 𝔼 y, rad M y := by
  refine (avg_sq _).trans (le_trans (b := 𝔼 x, ‖kernel M B x‖^2) ?_ ?_)
  · refine Finset.expect_le_expect fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha x)
  have he : 0 ≤ 𝔼 x, ‖kernel M B x‖^2 := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  rw [← Real.norm_of_nonneg he,← Complex.norm_real,kernel_sq]
  refine (norm_avg _).trans (Finset.expect_le univ_nonempty ?_)
  intro z _
  rw [← shift_rad M z]
  refine (norm_avg _).trans (Finset.expect_le_expect ?_)
  intro y _
  rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (rad_nn _ _)]
  exact mul_le_of_le_one_left (rad_nn _ _) (PFRLogM.product_le_one (hb y) (norm_nonneg _) (hb z))

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Symmetry -/
/-!
In the squared Fourier coefficient put y = x + h and s = 2x + h + k.
At fixed s the phase splits into two single-variable factors times the
alternating character. Orthogonality then controls the density of its radical.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def leftFactor (f : V p n → ℂ) (M : MatrixMap p n) (w s x : V p n) :=
  f x * f (s-x) * expc (-dot (M x) (s-x) - dot w x)

def rightFactor (f : V p n → ℂ) (M : MatrixMap p n) (w s y : V p n) :=
  conj (f y * f (s-y)) * expc (dot (M y+w) (s-y))

theorem rotate_avg {ι : Type} [Fintype ι] (F : ι → ι → ι → ℂ) :
    𝔼 h, 𝔼 k, 𝔼 x, F h k x = 𝔼 x, 𝔼 h, 𝔼 k, F h k x := by
  have he (h : ι) : 𝔼 k, 𝔼 x, F h k x = 𝔼 x, 𝔼 k, F h k x := Finset.expect_comm _ _ _
  simp_rw [he]
  exact Finset.expect_comm _ _ _

theorem separation (f : V p n → ℂ) (M : MatrixMap p n) (w : V p n) :
    (linearMean f M w : ℂ) =
    𝔼 s, 𝔼 x, leftFactor f M w s x * kernel M (rightFactor f M w s) x := by
  rw [linearMean,cast_avg]
  simp_rw [bias,ft_sq,Finset.expect_mul,kernel,Finset.mul_expect]
  rw [rotate_avg]
  conv_rhs => rw [← rotate_avg]
  apply avg_eq
  intro x
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ ?_
  intro h
  change (𝔼 k, deriv (deriv f h) k x * χ (M h+w) k) =
    𝔼 s, leftFactor f M w s x * (rightFactor f M w s (x+h) * expc (skew M x (x+h)))
  refine Fintype.expect_equiv (Equiv.addLeft (x+(x+h))) _ _ ?_
  intro k
  simp only [show Equiv.addLeft (x+(x+h)) k = x+(x+h)+k by rfl,deriv,leftFactor,rightFactor,skew,χ,map_mul,starRingEnd_self_apply]
  rw [show x+(x+h)+k-x = x+k+h by abel,show x+(x+h)+k-(x+h) = x+k by abel]
  have he : dot (M h+w) k =
      -dot (M x) (x+k+h) - dot w x + dot (M (x+h)+w) (x+k) +
      (dot (M x) (x+h) - dot (M (x+h)) x) := by
    simp only [map_add,dot_add,dot_add']
    ring
  rw [he,expc_add,expc_add]
  ring

theorem symmetry {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (M : MatrixMap p n) (w : V p n) :
    linearMean f M w ^ 2 ≤ 𝔼 y, rad M y := by
  rw [← sq_abs,← Real.norm_eq_abs,← Complex.norm_real,separation]
  refine (avg_sq _).trans (Finset.expect_le univ_nonempty ?_)
  intro s _
  apply skew_bound
  · intro x
    rw [leftFactor,norm_mul,norm_expc,mul_one,norm_mul]
    exact PFRLogM.product_le_one (hf _) (norm_nonneg _) (hf _)
  · intro y
    rw [rightFactor,norm_mul,norm_expc,mul_one,RCLike.norm_conj,norm_mul]
    exact PFRLogM.product_le_one (hf _) (norm_nonneg _) (hf _)

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Phase -/
/-!
The derivative of the quadratic phase gives the symmetric part of the linear
map. On each translate of the radical the remaining skew term is a fixed
character. Averaging over translates lets us use one such character throughout.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def quadPart (M : MatrixMap p n) (x : V p n) := dot (M x) x / 2

def chirp (f : V p n → ℂ) (M : MatrixMap p n) (x : V p n) := f x * expc (quadPart M x)

def offset (M : MatrixMap p n) (w z x : V p n) := expc (dot w x - skew M x z / 2)

theorem half_expand (hp : 3 ≤ p) (M : MatrixMap p n) (w z h x : V p n)
    (hs : ∀ x, skew M x (h-z) = 0) :
    quadPart M (x+h) + -quadPart M x + (dot w x - skew M x z / 2)
      = dot (M h+w) x + quadPart M h := by
  have he : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hx := hs x
  rw [skew_sub,sub_eq_zero] at hx
  rw [← hx]
  simp only [quadPart,map_add,dot_add,dot_add',skew]
  field_simp
  ring

theorem twist_rad (hp : 3 ≤ p) (f : V p n → ℂ) (M : MatrixMap p n) (w z h : V p n) :
    rad M (h-z) * bias f h (M h+w) ≤ twist (chirp f M) (offset M w z) h := by
  unfold rad
  split
  · rename_i hs
    have he (x : V p n) : deriv (chirp f M) h x * offset M w z x =
        deriv f h x * χ (M h+w) x * expc (quadPart M h) := by
      simp only [deriv,chirp,offset,map_mul,expc_conj,χ]
      conv_rhs => rw [mul_assoc,← expc_add,← half_expand hp M w z h x hs,expc_add,expc_add]
      ring
    simp only [one_mul,twist,he,← Finset.expect_mul,norm_mul,norm_expc,mul_one,bias,ft,le_refl]
  · rw [zero_mul]
    exact sq_nonneg _

theorem phase_sq (hp : 3 ≤ p) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (M : MatrixMap p n)
    (w : V p n) : ∃ u, (linearMean f M w)^3 ≤ ‖ft (chirp f M) u‖^2 := by
  have hn : 0 ≤ linearMean f M w := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  have he : (linearMean f M w)^3 ≤
      𝔼 z, 𝔼 h, rad M (h-z) * bias f h (M h+w) := by
    rw [Finset.expect_comm,pow_succ]
    refine (mul_le_mul_of_nonneg_right (symmetry hf M w) hn).trans ?_
    rw [linearMean,Finset.mul_expect]
    apply Finset.expect_le_expect
    intro h _
    rw [← Finset.expect_mul]
    have he : 𝔼 z, rad M (h-z) = 𝔼 z, rad M z :=
      Fintype.expect_equiv (Equiv.subLeft h) _ _ (fun _ => rfl)
    rw [he]
  obtain ⟨z,_,hz⟩ := Finset.exists_le_of_le_expect univ_nonempty he
  have hg (x : V p n) : ‖chirp f M x‖ ≤ 1 := by simpa [chirp] using hf x
  have ho (x y : V p n) : offset M w z (x+y) = offset M w z x * offset M w z y := by
    rw [offset,offset,offset,← expc_add,dot_add',skew_add]
    congr 1
    ring
  obtain ⟨u,hu⟩ := twist_bound hg _ ho (fun _ => norm_expc _)
  exact ⟨u,hz.trans ((Finset.expect_le_expect fun h _ => twist_rad hp f M w z h).trans hu)⟩

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Explicit -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def qphase (M : MatrixMap p n) (u x : V p n) : ZMod p := quadPart M x + dot u x

theorem inverse_explicit (hp : 3 ≤ p) {C : ℝ} (hc : 1 ≤ C) (hC : Cover p C)
    {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ (M : MatrixMap p n) (u : V p n),
      η^(147 + 5*(Nat.clog 2 p:ℝ) + 1920*C) ≤ ‖𝔼 x, f x * expc (qphase M u x)‖ := by
  let a := η^8/2
  let r := a^4/2
  let K := 16384/r^10
  have ha : 0 < a := by unfold a; positivity
  have hr : 0 < r := by unfold r; positivity
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨M,w,hw⟩ := large_linearMean hf (pair_cover hC) ha hr (by unfold r; ring)
    (by unfold a; linarith)
  obtain ⟨u,he⟩ := phase_sq hp hf M w
  refine ⟨M,u,?_⟩
  have hh : (𝔼 x, f x * expc (qphase M u x)) = ft (chirp f M) u := by
    simp only [ft,qphase,expc_add,chirp,χ,mul_assoc]
  rw [hh]
  obtain ⟨ha',hr',hk'⟩ := k_bound hη hhalf (a := a) (r := r) rfl rfl
  have hR := r_bound (p := p) hc hη hhalf hk.le hk'
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have hh' := (mean_bound hη hhalf ha' hr' (by positivity) hR).trans hw
  have hs := (pow_le_pow_left₀ (by positivity) hh' 3).trans he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine le_trans ?_ hs
  rw [← Real.rpow_mul_natCast hη.le,← Real.rpow_mul_natCast hη.le]
  apply Real.rpow_le_rpow_of_exponent_ge hη (by linarith)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 p)]

end
end PFRLogM.Inverse

/- PFRLogM.Inverse.Polynomial -/
namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

open MvPolynomial

def rowPoly (u : V p n) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ i, MvPolynomial.C (u i) * X i

def phasePoly (M : MatrixMap p n) (u : V p n) : MvPolynomial (Fin n) (ZMod p) :=
  (∑ j, rowPoly (fun i => M (Pi.single i 1) j) * X j) * MvPolynomial.C (2:ZMod p)⁻¹ + rowPoly u

theorem row_degree (u : V p n) : (rowPoly u).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])

theorem phase_degree (M : MatrixMap p n) (u : V p n) : (phasePoly M u).totalDegree ≤ 2 := by
  unfold phasePoly
  refine (totalDegree_add _ _).trans (max_le ?_ ((row_degree u).trans (by decide)))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,add_zero]
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  exact Nat.add_le_add_right (row_degree _) _

theorem row_eval (u x : V p n) : MvPolynomial.eval x (rowPoly u) = dot u x := by
  simp [rowPoly,dot]

theorem phase_eval (M : MatrixMap p n) (u x : V p n) :
    MvPolynomial.eval x (phasePoly M u) = qphase M u x := by
  have hh (j : Fin n) : dot (fun i => M (Pi.single i 1) j) x = M x j := by
    have he : x = ∑ i, x i • (Pi.single i 1 : V p n) := by
      ext k
      rw [Finset.sum_apply,Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    conv_rhs => rw [he,map_sum,Finset.sum_apply]
    simp [dot,mul_comm]
  simp only [phasePoly,map_add,map_mul,map_sum,eval_X,eval_C,row_eval,hh,qphase,quadPart,div_eq_mul_inv]
  rfl

theorem inverse_u3 (hp : 3 ≤ p) {C : ℝ} (hc : 1 ≤ C) (hC : Cover p C)
    {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ 2 ∧
      η^(147 + 5*(Nat.clog 2 p:ℝ) + 1920*C) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖ := by
  obtain ⟨M,u,he⟩ := inverse_explicit hp hc hC hη hhalf hf hu
  refine ⟨phasePoly M u,phase_degree M u,?_⟩
  simpa only [phase_eval] using he

theorem inverse_log (hp : 3 ≤ p) {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ 2 ∧
      η^(360965*(Nat.clog 2 p:ℝ)-138093) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖ := by
  have hl : 1 ≤ Nat.clog 2 p := by
    by_contra! h
    have he := Nat.le_pow_clog (by decide : 1 < 2) p
    rw [show Nat.clog 2 p = 0 by omega,pow_zero] at he
    omega
  have hc : 1 ≤ 188*(Nat.clog 2 p:ℝ)-72 := by
    linarith [show (1:ℝ) ≤ Nat.clog 2 p by exact_mod_cast hl]
  rw [show 360965*(Nat.clog 2 p:ℝ)-138093 =
    147 + 5*(Nat.clog 2 p:ℝ) + 1920*(188*(Nat.clog 2 p:ℝ)-72) by ring]
  exact inverse_u3 hp hc (cover_log hp) hη hhalf hf hu

theorem inverse_three {η : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2) {f : V 3 n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η^8 ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod 3), q.totalDegree ≤ 2 ∧
      η^(153809/5:ℝ) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖ := by
  rw [show (153809/5:ℝ) = 147 + 5*(Nat.clog 2 3:ℝ) + 1920*(797/50) by
    rw [show Nat.clog 2 3 = 2 by decide]
    norm_num]
  exact inverse_u3 (by decide : 3 ≤ 3) (by norm_num) cover_three hη hhalf hf hu

end
end PFRLogM.Inverse
