import Conjectures.Erdos.P364.Height
import Conjectures.Erdos.P364.IntegralRows
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2
import Mathlib.Algebra.Order.BigOperators.Expect

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- FiniteSums.lean -/
section
noncomputable section

namespace BealWork.Weighted

open Function Filter Topology Real OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K]

 
def wsum (f : FinPlace K → ℝ) : ℝ :=
  ∑ᶠ v, v.place.weight * f v

 
structure Total (f : FinPlace K → ℝ) (a : ℝ) : Prop where
  finite : f.HasFiniteSupport
  eq : wsum f = a

variable {f g : FinPlace K → ℝ} {a b : ℝ}

lemma total_wsum (h : f.HasFiniteSupport) : Total f (wsum f) := ⟨h, rfl⟩

lemma total_wsum' (h : ∀ᶠ v in cofinite, f v = 0) : Total f (wsum f) :=
  total_wsum (eventually_cofinite.mp h)

lemma total_zero : Total (fun _ : FinPlace K ↦ 0) 0 :=
  ⟨hasFiniteSupport_zero, by simp [wsum]⟩

namespace Total

lemma eventually (h : Total f a) : ∀ᶠ v in cofinite, f v = 0 :=
  eventually_cofinite.mpr h.finite

lemma finite' (h : Total f a) :
    HasFiniteSupport (fun v ↦ v.place.weight * f v) :=
  h.finite.mul_right (fun v ↦ v.place.weight)

lemma unique (h : Total f a) (h' : Total f b) : a = b := h.eq.symm.trans h'.eq

lemma congr (h : Total f a) (he : ∀ v, f v = g v) : Total g a :=
  funext he ▸ h

lemma le (hf : Total f a) (hg : Total g b) (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact finsum_le_finsum hf.finite' hg.finite' fun v ↦
    mul_le_mul_of_nonneg_left (h v) v.place.weight_pos.le

lemma add (hf : Total f a) (hg : Total g b) : Total (fun v ↦ f v + g v) (a + b) := by
  refine ⟨hf.finite.add hg.finite, ?_⟩
  rw [← hf.eq, ← hg.eq]
  simp only [wsum, mul_add]
  exact finsum_add_distrib hf.finite' hg.finite'

lemma mul (c : ℝ) (hf : Total f a) : Total (fun v ↦ c * f v) (c * a) := by
  refine ⟨hf.finite.mul_right (fun _ ↦ c), ?_⟩
  rw [← hf.eq, wsum, wsum, mul_finsum]
  exact finsum_congr fun v ↦ mul_left_comm ..

lemma neg (hf : Total f a) : Total (fun v ↦ -f v) (-a) := by simpa using hf.mul (-1)

lemma sub (hf : Total f a) (hg : Total g b) : Total (fun v ↦ f v - g v) (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma div (hf : Total f a) (b : ℝ) : Total (fun v ↦ f v / b) (a / b) := by
  simpa only [div_eq_inv_mul] using hf.mul b⁻¹

lemma sum {ι : Type*} {s : Finset ι} {f : ι → FinPlace K → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Total (f i) (a i)) :
    Total (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact total_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Total

lemma total_resPrime (K : Type*) [Field K] [NumberField K]
    {f : Nat.Primes → ℝ} (hf : f.HasFiniteSupport) :
    Total (fun v : FinPlace K ↦ f v.resPrime) (∑ᶠ p, f p) := by
  let g (o : Option Nat.Primes) := o.elim 0 f
  have hg : g.HasFiniteSupport := by
    refine (hf.image some).subset ?_
    rintro (_ | p) hp
    · exact (hp rfl).elim
    · exact ⟨p, hp, rfl⟩
  have h := Place.hasFiniteSupport_base (K := K) hg
  refine ⟨h.preimage Place.fin_injective.injOn, ?_⟩
  have h' := Place.weighted_base K hg
  rw [finsum_option (f := g) hf, Place.finsum_split] at h'
  · simpa [g, wsum] using h'
  · exact h.mul_right Place.weight

 
lemma total_log (x : K) :
    Total (fun v ↦ log (v.abv x)) (-(𝔼 σ : K →+* ℂ, log ‖σ x‖)) := by
  have h := Place.hasFiniteSupport_log x
  refine ⟨h.preimage Place.fin_injective.injOn, ?_⟩
  apply eq_neg_of_add_eq_zero_right
  have he : (𝔼 σ : K →+* ℂ, log ‖σ x‖) =
      ∑ᶠ v : Place K, (if v.base = none then v.weight * log (v.abv x) else 0) :=
    Emb.expect_place none (fun v ↦ log (v.abv x))
  rw [he, Place.finsum_split]
  · have hp := Place.product_formula x
    rw [Place.finsum_split] at hp
    · simpa [wsum] using hp
    · exact h.mul_right Place.weight
  · exact (Place.finite_base K none).subset (fun v hv ↦ Classical.byContradiction fun hn ↦ hv (ite_eq_right hn))

lemma tendsto_wsum {ι : Type*} {l : Filter ι} {g : ι → FinPlace K → ℝ}
    (h : ∀ v, Tendsto (fun i ↦ g i v) l (𝓝 (f v)))
    (hf : ∀ᶠ v in cofinite, f v = 0 ∧ ∀ i, g i v = 0) :
    Tendsto (fun i ↦ wsum (g i)) l (𝓝 (wsum f)) := by
  let s := (eventually_cofinite.mp hf).toFinset
  have hout (v : FinPlace K) (hv : v ∉ s) : f v = 0 ∧ ∀ i, g i v = 0 := by
    simpa [s] using hv
  have he (k : FinPlace K → ℝ) (hk : ∀ v ∉ s, k v = 0) :
      wsum k = ∑ v ∈ s, v.place.weight * k v := by
    exact finsum_eq_sum_of_support_subset _ (fun v hv ↦ Classical.byContradiction
      fun hn ↦ hv (by simp [hk v hn]))
  have hg (i : ι) := he (g i) (fun v hv ↦ (hout v hv).2 i)
  simp only [he f (fun v hv ↦ (hout v hv).1), hg]
  exact tendsto_finsetSum _ (fun v _ ↦ (h v).const_mul _)

end BealWork.Weighted

end
end

/- LocalEnergy.lean -/
section
namespace BealWork.Cover
open NumberField OAI.NumberTheory.Transcendence.Arith
noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B]
lemma map_quad (f : A →+* B) (s x y : A) : f (quad s x y) = quad (f s) (f x) (f y) := by
  simp [quad]

variable {K : Type*} [Field K] [CharZero K] {s i z : K} {n : ℕ}

lemma scaled_quad (a : Axis s i) (c t : K) :
    quad s (c*(t+1)) (c*(phase s i*t+phase s (-i))) = c^2 * t := by
  rw [mul_add c t,mul_one,
      show c*(phase s i*t+phase s (-i)) =
        phase s i*(c*t)+phase s (-i)*c by ring,quad_row a]
  ring

lemma Point.ratios_int (h : Point i n z) (a : Axis s i) (m : ℕ)
    (hx : rowX (cayley i z) m ≠ 0) :
    let x := rowX (cayley i z) m
    let y := rowY s (cayley i z) m
    let q := quad s x y
    q ≠ 0 ∧ IsIntegral ℤ (x^2/q) ∧ IsIntegral ℤ (y^2/q) := by
  dsimp only
  rw [h.rowX_eq] at hx
  have hc := left_ne_zero_of_mul hx
  have hz := h.ne
  rw [h.rowX_eq,h.rowY_eq,scaled_quad a]
  refine ⟨mul_ne_zero (pow_ne_zero _ hc) hz,?_,?_⟩
  · convert ((h.int.add isIntegral_one).pow 2).mul h.inv_int using 1
    field_simp
  · convert (((a.phase_int.mul h.int).add a.phase_bar_int).pow 2).mul h.inv_int using 1
    field_simp

variable {u v w : Ω}

def reprForm (u v w : Ω) (m : ℕ) :=
  quad (realEntry u v w) (reprX u v w m) (reprY u v w m)

theorem repr_integrality (a : Axis u v) (h : Point v n w) (m : ℕ) :
    reprForm u v w m ≠ 0 ∧
    IsIntegral ℤ ((reprX u v w m)^2/reprForm u v w m) ∧
    IsIntegral ℤ ((reprY u v w m)^2/reprForm u v w m) := by
  let f := algebraMap (pointField u v w) Ω
  have hx := (map_ne_zero_iff f f.injective).mpr (reprX_ne h m u)
  have he : f (reprX u v w m) = rowX (cayley v w) m := rowX_map _ _ _
  have hf : f (reprY u v w m) = rowY u (cayley v w) m := rowY_map _ _ _ _
  rw [← map_ne_zero_iff f f.injective,← isIntegral_algebraMap_iff (B := Ω),
    ← isIntegral_algebraMap_iff (B := Ω) (x := (reprY u v w m)^2/reprForm u v w m)]
  rw [he] at hx
  change f _ ≠ 0 ∧ IsIntegral ℤ (f _) ∧ IsIntegral ℤ (f _)
  simp only [reprForm,map_div₀,map_pow,map_quad,he,hf]
  exact h.ratios_int a m hx

omit [CharZero K] in
lemma abs_quad_le (F : AbsoluteValue K ℝ) (na : IsNonarchimedean F) {s : K} (hs : F s ≤ 1)
    (x y : K) : F (quad s x y) ≤ (max (F x) (F y))^2 := by
  have hx := le_max_left (F x) (F y)
  have hy := le_max_right (F x) (F y)
  have hxy : F x*F y ≤ max (F x) (F y)^2 := by
    rw [sq]
    exact mul_le_mul hx hy (F.nonneg _) ((F.nonneg x).trans hx)
  rw [quad,sub_eq_add_neg]
  refine (na _ _).trans (max_le ((na _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_pow]; exact pow_le_pow_left₀ (F.nonneg _) hx _
  · rw [F.map_neg,map_mul,map_mul,mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (F.nonneg _) (F.nonneg _)) hs).trans hxy
  rw [map_pow]; exact pow_le_pow_left₀ (F.nonneg _) hy _

variable {E : Type*} [Field E] [NumberField E]

lemma abs_sq_le_of_int (p : FinPlace E) {x q : E} (hq : q ≠ 0) (hi : IsIntegral ℤ (x^2/q)) :
    p.abv x ^ 2 ≤ p.abv q := by
  have ht : p.abv (x^2/q) ≤ 1 := p.abv_le_one ⟨_,hi⟩
  rw [map_div₀,map_pow,div_le_iff₀ (p.abv.pos hq),one_mul] at ht
  exact ht

theorem finite_quad (a : Axis u v) (h : Point v n w) (m : ℕ)
    (p : FinPlace (pointField u v w)) :
    p.abv (reprForm u v w m) =
      (max (p.abv (reprX u v w m)) (p.abv (reprY u v w m)))^2 := by
  have hs : p.abv (realEntry u v w) ≤ 1 := p.abv_le_one ⟨_,int_sqrt (entry_sq a w)⟩
  obtain ⟨hq,hx,hy⟩ := repr_integrality a h m
  apply le_antisymm (abs_quad_le p.abv p.isNonarchimedean hs _ _)
  rcases le_total (p.abv (reprX u v w m)) (p.abv (reprY u v w m)) with e|e
  · rw [max_eq_right e]
    exact abs_sq_le_of_int p hq hy
  rw [max_eq_left e]
  exact abs_sq_le_of_int p hq hx

end
end BealWork.Cover
end

/- ProductHeight.lean -/
section
namespace BealWork.Cover
open scoped BigOperators
open Real Filter Topology BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Transcendence.Arith
noncomputable section

variable {G : Type*} [Fintype G]

lemma expect_converges {f : ℕ → G → ℝ} {g : G → ℝ}
    (h : ∀ x, Tendsto (fun m => f m x) atTop (𝓝 (g x))) :
    Tendsto (fun m => 𝔼 x, f m x) atTop (𝓝 (𝔼 x, g x)) := by
  simp only [Finset.expect_eq_sum_div_card]
  apply Tendsto.div_const
  exact tendsto_finsetSum _ fun x _ => h x

variable {s i z : Ω} {n : ℕ}

def delta (s i z : Ω) (m : ℕ) (p : FinPlace (pointField s i z)) :=
  -log (max (p.abv (reprX s i z m)) (p.abv (reprY s i z m)))

def infinitySum (s i z : Ω) (m : ℕ) :=
  𝔼 σ : pointField s i z →+* ℂ,
    log (energy (σ (realEntry s i z)) (σ (reprX s i z m)) (σ (reprY s i z m)))/2

lemma finite_log (a : Axis s i) (h : Point i n z) (m : ℕ)
    (p : FinPlace (pointField s i z)) :
    -log (p.abv (reprForm s i z m)) / 2 = delta s i z m p := by
  rw [delta,finite_quad a h,log_pow]
  norm_num
  ring

lemma real_log_form {t : ℂ} (h : Point Complex.I n t) (m : ℕ) :
    log (rowEnergy t m) / 2 = log ‖scalar t m ^ 2 * t‖ / 2 + splitHeight n := by
  have hc := norm_pos_iff.mpr (h.scalar_ne m)
  have ht := norm_pos_iff.mpr h.ne
  rw [rowEnergy,log_mul (by positivity) (by positivity),norm_mul,norm_pow,
    log_mul (by positivity) (by positivity)]
  linarith only [h.split_log]

lemma arch_log (a : Axis s i) (h : Point i n z) (m : ℕ)
    (σ : pointField s i z →+* ℂ) :
    log (energy (σ (realEntry s i z)) (σ (reprX s i z m)) (σ (reprY s i z m))) / 2 =
      log ‖σ (reprForm s i z m)‖ / 2 + splitHeight n := by
  have hx : σ (reprX s i z m) = _ := embeddedX h m σ 1
  have hy : σ (reprY s i z m) = _ := embeddedY h m σ 1
  have he : energy (σ (realEntry s i z)) (σ (reprX s i z m)) (σ (reprY s i z m)) =
      rowEnergy (ratio h σ 1) m := embedded_energy a h m σ 1
  rw [he,reprForm,map_quad,hx,hy,scaled_quad (complex_axis a σ)]
  exact real_log_form (ratio_point h σ 1) m

theorem split_height (a : Axis s i) (h : Point i n z) (m : ℕ) :
    Total (delta s i z m) (infinitySum s i z m - splitHeight n) := by
  have he : infinitySum s i z m =
      (𝔼 σ : pointField s i z →+* ℂ, log ‖σ (reprForm s i z m)‖)/2 + splitHeight n := by
    unfold infinitySum
    simp_rw [arch_log a h]
    rw [Finset.expect_add_distrib,← Finset.expect_div,Finset.expect_const Finset.univ_nonempty]
  rw [he,add_sub_cancel_right]
  have hf := ((total_log (reprForm s i z m)).neg.div 2).congr (finite_log a h m)
  rwa [neg_neg] at hf

theorem infinite_limit (a : Axis s i) (h : Point i n z) :
    Tendsto (fun m => infinitySum s i z m - log (scaleSq n m)/2) atTop (𝓝 0) := by
  let f := fun m (σ : pointField s i z →+* ℂ) =>
    log (energy (σ (realEntry s i z)) (σ (reprX s i z m)) (σ (reprY s i z m)))/2 -
      log (scaleSq n m)/2
  have hl (σ : pointField s i z →+* ℂ) : Tendsto (fun m => f m σ) atTop (𝓝 0) := by
    have he (m : ℕ) : energy (σ (realEntry s i z)) (σ (reprX s i z m)) (σ (reprY s i z m)) =
        rowEnergy (ratio h σ 1) m := embedded_energy a h m σ 1
    simp only [f,he]
    exact (ratio_point h σ 1).log_balanced
  have hm := expect_converges (f := f) (g := fun _ => 0) hl
  simpa only [f,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    infinitySum] using hm

theorem delta_limit (a : Axis s i) (h : Point i n z) :
    Tendsto (fun m => wsum (delta s i z m) - log (scaleSq n m)/2) atTop (𝓝 (-splitHeight n)) := by
  have hl := (infinite_limit a h).sub_const (splitHeight n)
  rw [zero_sub] at hl
  refine hl.congr fun m => ?_
  rw [(split_height a h m).eq]
  ring

end
end BealWork.Cover
end

/- Wedge.lean -/
section
namespace BealWork.Cover
open Real BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators
noncomputable section

lemma norm_cross (x y u v : ℂ) :
    ‖x*v-y*u‖^2 ≤ (‖x‖^2+‖y‖^2)*(‖u‖^2+‖v‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x*v) (y*u)) 2).trans
  rw [norm_mul,norm_mul]
  nlinarith [sq_nonneg (‖x‖*‖u‖-‖y‖*‖v‖)]

lemma split_cross {s : ℂ} (a : Axis s Complex.I) (x y u v : ℂ) :
    ‖x*v-y*u‖^2 ≤ energy s x y * energy s u v := by
  rw [split_det a,norm_mul,norm_neg,Complex.norm_I,one_mul]
  exact norm_cross _ _ _ _

lemma split_cross_log {s : ℂ} (a : Axis s Complex.I) {x y u v : ℂ} (hne : x*v-y*u ≠ 0)
    (hf : 0 < energy s x y) (hg : 0 < energy s u v) :
    log ‖x*v-y*u‖ ≤ log (energy s x y)/2 + log (energy s u v)/2 := by
  have hx := norm_pos_iff.mpr hne
  have hn := Real.log_le_log (by positivity) (split_cross a x y u v)
  rw [log_mul hf.ne' hg.ne',log_pow] at hn
  norm_num at hn
  linarith

variable {s i z : Ω} {n : ℕ}
variable (a : Axis s i) (h : Point i n z) (m j : ℕ)

def wedge (s i z : Ω) (m j : ℕ) :=
  (flag (realEntry s i z) j).x * reprY s i z m - (flag (realEntry s i z) j).y * reprX s i z m

lemma flag_fixed (τ : GroupE s i z) (j : ℕ) :
    τ (flag (realEntry s i z) j).x = (flag (realEntry s i z) j).x ∧
    τ (flag (realEntry s i z) j).y = (flag (realEntry s i z) j).y := by
  have he : (flag (realEntry s i z) j).map τ.toRingEquiv.toRingHom =
      flag (realEntry s i z) j := by
    rw [map_flag,show τ.toRingEquiv.toRingHom (realEntry s i z) = _ from real_fixed τ]
  exact ⟨congrArg BasisRow.x he,congrArg BasisRow.y he⟩

include a h in
theorem wedge_ne : wedge s i z m j ≠ 0 := by
  intro e
  let b := flag (realEntry s i z) j
  have he (τ : GroupE s i z) : b.x * τ (reprY s i z m) - b.y * τ (reprX s i z m) = 0 := by
    have hg := congrArg τ e
    rw [wedge,map_sub,map_mul,map_mul,map_zero,(flag_fixed τ j).1,(flag_fixed τ j).2] at hg
    exact hg
  obtain ⟨τ,υ,hd⟩ := conjugate_rank a h m
  have hx : b.x = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hd
    linear_combination τ (reprX s i z m) * he υ - υ (reprX s i z m) * he τ
  have hy : b.y = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (reprX_ne h m s)
    change b.x * reprY s i z m - b.y * reprX s i z m = 0 at e
    simpa [hx] using e
  have hu : b.det = 1 := flag_det (entry_sq a z) j
  simp [BasisRow.det,hx,hy] at hu

include a h in
lemma arch_wedge (σ : pointField s i z →+* ℂ) :
    log ‖σ (wedge s i z m j)‖ ≤
      log (flagEnergy (σ (realEntry s i z)) j)/2 +
      log (energy (σ (realEntry s i z)) (σ (reprX s i z m)) (σ (reprY s i z m)))/2 := by
  have hn := (map_ne_zero_iff σ σ.injective).mpr (wedge_ne a h m j)
  have hx := congrArg BasisRow.x (map_flag (realEntry s i z) σ j)
  have hy := congrArg BasisRow.y (map_flag (realEntry s i z) σ j)
  simp only [BasisRow.map] at hx hy
  rw [wedge,map_sub,map_mul,map_mul,hx,hy] at hn ⊢
  have he : energy (σ (realEntry s i z)) (σ (reprX s i z m)) (σ (reprY s i z m)) =
      rowEnergy (ratio h σ 1) m := embedded_energy a h m σ 1
  exact split_cross_log (complex_axis a σ) hn (flag_energy_pos (complex_axis a σ).real_sq j)
    (he.symm ▸ (ratio_point h σ 1).rowEnergy_pos m)

include a h in
lemma avg_wedge :
    (𝔼 σ : pointField s i z →+* ℂ, log ‖σ (wedge s i z m j)‖) ≤ log 2/2 + infinitySum s i z m := by
  have hb := Finset.expect_le_expect (s := Finset.univ) (fun σ _ => arch_wedge a h m j σ)
  rw [Finset.expect_add_distrib] at hb
  have he : (𝔼 σ : pointField s i z →+* ℂ, log (flagEnergy (σ (realEntry s i z)) j)/2) =
      log 2/2 := by
    rw [Finset.expect_eq_sum_div_card,flag_height_sum (entry_sq a z),Finset.card_univ]
    have hc : 0 < (Fintype.card (pointField s i z →+* ℂ):ℝ) := by positivity
    field_simp
  rw [he] at hb
  exact hb

include a h in
theorem wedge_bound {c : FinPlace (pointField s i z) → ℝ} {C : ℝ} (ht : Total c C)
    (hv : ∀ v, log (v.abv (wedge s i z m j)) ≤ -delta s i z m v - c v) :
    C ≤ splitHeight n + log 2/2 := by
  have hf := (total_log (wedge s i z m j)).le ((split_height a h m).neg.sub ht) hv
  linarith only [hf,avg_wedge a h m j]

end
end BealWork.Cover
end

/- Weights.lean -/
section
namespace BealWork.Cover
open Real Filter BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Transcendence.Arith
noncomputable section
variable {E : Type*} [Field E] [NumberField E]
variable {n p : ℕ}

lemma prime_atom (hp : p.Prime) (a : ℝ) :
    Total (fun v : FinPlace E => if p = v.resPrime.val then a else 0) a := by
  let f : Nat.Primes → ℝ := fun q => if p = q.val then a else 0
  let S : Finset Nat.Primes := {⟨p,hp⟩}
  have hs : Function.support f ⊆ S := by
    intro q hq
    change (if p = q.val then a else 0) ≠ 0 at hq
    apply Finset.mem_singleton.mpr
    exact Subtype.ext (by split at hq <;> simp_all)
  have hf : Function.HasFiniteSupport f := S.finite_toSet.subset hs
  have ht := total_resPrime E hf
  rw [finsum_eq_sum_of_support_subset f hs] at ht
  erw [Finset.sum_singleton] at ht
  simpa only [f,ite_true] using ht

lemma lift_prime (f : ℕ → ℝ) (hz : ∀ p, p ∉ primesFor n → f p = 0) :
    Total (fun v : FinPlace E => f v.resPrime.val) (∑ p ∈ primesFor n, f p) := by
  have ht := Total.sum (K := E) (s := primesFor n)
    (f := fun p v => if p = v.resPrime.val then f p else 0) (a := f)
    (fun p h => prime_atom (primesFor_prime h) (f p))
  apply ht.congr
  intro v
  rw [Finset.sum_ite_eq']
  split
  · rfl
  exact (hz _ ‹_›).symm

def charge (n p : ℕ) := mass p (n.factorization p) ((n^2-1).factorization p) * log p
def near (n p : ℕ) := proximity p (n.factorization p) * log p
def jet (n p : ℕ) := slope p (n.factorization p) ((n^2-1).factorization p) * log p
def psi (n p : ℕ) := envelope (near n p) (jet n p) (charge n p)

lemma charge_bounds (n p : ℕ) :
    0 ≤ near n p ∧ near n p ≤ charge n p ∧ charge n p ≤ sStar * near n p := by
  obtain ⟨h1,h2⟩ := mass_bounds p (n.factorization p) ((n^2-1).factorization p)
  have hn := log_natCast_nonneg p
  exact ⟨mul_nonneg (prox_value_bounds _ _).1 hn,mul_le_mul_of_nonneg_right h1 hn,
    (mul_le_mul_of_nonneg_right h2 hn).trans_eq (mul_assoc _ _ _)⟩

lemma charge_nonneg (n p : ℕ) : 0 ≤ charge n p :=
  (charge_bounds n p).1.trans (charge_bounds n p).2.1

lemma jet_le (n p : ℕ) : jet n p ≤ near n p :=
  mul_le_mul_of_nonneg_right (slope_upper _ _ _) (log_natCast_nonneg _)

lemma outside (hp : p ∉ primesFor n) :
    charge n p = 0 ∧ near n p = 0 ∧ jet n p = 0 ∧ psi n p = 0 := by
  have hm := factor_zero (fun h => hp (primesFor_near n h))
  have hr := factor_zero (fun h => hp (primesFor_far n h))
  have hp3 : p ≠ 3 := by intro e; exact hp (e.symm ▸ primesFor_three n)
  simp [psi,charge,near,jet,hm,hr,mass,proximity,BealWork.Triples.slope,defect,hp3,envelope_inactive le_rfl]

theorem charge_total (n : ℕ) :
    Total (fun v : FinPlace E => charge n v.resPrime.val) (weightTotal n) :=
  lift_prime (n := n) (charge n) fun _ hp => (outside hp).1

theorem near_total (n : ℕ) :
    Total (fun v : FinPlace E => near n v.resPrime.val) (proximityTotal n) :=
  lift_prime (n := n) (near n) fun _ hp => (outside hp).2.1

theorem psi_total (n : ℕ) :
    Total (fun v : FinPlace E => psi n v.resPrime.val - log 2 * charge n v.resPrime.val)
      (localTotal n) := by
  have ht := lift_prime (E := E) (n := n)
    (fun p => psi n p - charge n p * log 2)
    (fun p hp => by rw [(outside hp).2.2.2,(outside hp).1]; ring)
  exact ht.congr fun v => by rw [mul_comm]

theorem bare_total (n : ℕ) :
    Total (fun v : FinPlace E => psi n v.resPrime.val) (localTotal n + log 2 * weightTotal n) :=
  ((psi_total n).add ((charge_total n).mul (log 2))).congr fun _ => sub_add_cancel _ _

end
end BealWork.Cover
end

/- FlagLines.lean -/
section
namespace BealWork.Cover
open NumberField Filter Real BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Transcendence.Arith
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s i : K}

def cross (b : BasisRow K) (x y : K) := b.x*y-b.y*x
def pivot (b : BasisRow K) (x y : K) := x*b.v-y*b.u
def quotient (b : BasisRow K) (x y : K) := cross b x y / pivot b x y

omit [CharZero K] in
lemma cross_shared {b c : BasisRow K} {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hb : cross b x y = 0) (hc : cross c x y = 0) : cross b c.x c.y = 0 := by
  unfold cross at *
  rcases hxy with hx|hy
  · apply (mul_eq_zero.mp _).resolve_right hx
    linear_combination c.x*hb-b.x*hc
  apply (mul_eq_zero.mp _).resolve_right hy
  linear_combination c.y*hb-b.y*hc

lemma split_flag_ne (a : Axis s i) (j : ℕ) :
    sndSplit s i (flag s j).x (flag s j).y ≠ 0 := by
  apply right_ne_zero_of_mul
  rw [split_mul a]
  exact (flag_form_unit a.real_sq j).ne_zero

lemma flag_unique (a : Axis s i) {j k : ℕ} (hj : j < 12) (hk : k < 12)
    (he : cross (flag s j) (flag s k).x (flag s k).y = 0) : j = k := by
  rw [cross,split_det a,split_flag_ratio a (a.flag_rep j),split_flag_ratio a (a.flag_rep k)] at he
  have hz := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (imag_ne_zero a.imag_sq))
  apply a.phase_primitive.pow_inj hj hk
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_right (mul_ne_zero (split_flag_ne a j) (split_flag_ne a k))
  linear_combination hz

variable {E : Type*} [Field E] [NumberField E]

omit [NumberField E] in
lemma integral_flag {s : E} (hs : IsIntegral ℤ s) (j : ℕ) :
    IsIntegral ℤ (flag s j).x ∧ IsIntegral ℤ (flag s j).y ∧
    IsIntegral ℤ (flag s j).u ∧ IsIntegral ℤ (flag s j).v := by
  let f := algebraMap (𝓞 E) E
  have he : flag s j = (flag (⟨s,hs⟩ : 𝓞 E) j).map f := (map_flag (⟨s,hs⟩ : 𝓞 E) f j).symm
  rw [he]
  exact ⟨RingOfIntegers.isIntegral_coe _,RingOfIntegers.isIntegral_coe _,
    RingOfIntegers.isIntegral_coe _,RingOfIntegers.isIntegral_coe _⟩

lemma finite_cross_le {s : E} (hs : IsIntegral ℤ s) (j : ℕ) (x y : E) (p : FinPlace E) :
    p.abv (cross (flag s j) x y) ≤ max (p.abv x) (p.abv y) := by
  obtain ⟨hx,hy,_⟩ := integral_flag hs j
  rw [cross,sub_eq_add_neg]
  apply (p.isNonarchimedean _ _).trans
  rw [p.abv.map_neg,map_mul,map_mul]
  exact max_le ((mul_le_of_le_one_left (p.abv.nonneg _) (p.abv_le_one ⟨_,hx⟩)).trans (le_max_right _ _))
    ((mul_le_of_le_one_left (p.abv.nonneg _) (p.abv_le_one ⟨_,hy⟩)).trans (le_max_left _ _))

variable {u v w : Ω} {n : ℕ}

lemma finite_wedge_le (a : Axis u v) (h : Point v n w) (m j : ℕ)
    (p : FinPlace (pointField u v w)) :
    log (p.abv (wedge u v w m j)) ≤ -delta u v w m p := by
  rw [delta,neg_neg]
  exact Real.log_le_log (p.abv.pos (wedge_ne a h m j))
    (finite_cross_le (int_sqrt (entry_sq a w)) j _ _ p)

def Improved (u v w : Ω) (n m : ℕ) (l : FinPlace (pointField u v w) → ℕ) : Prop :=
  ∀ p, log (p.abv (wedge u v w m (l p))) ≤ -delta u v w m p - near n p.resPrime.val

def along (n j : ℕ) (l : FinPlace E → ℕ) (p : FinPlace E) :=
  if l p = j then near n p.resPrime.val else 0

lemma along_total (n j : ℕ) (l : FinPlace E → ℕ) : Total (along n j l) (wsum (along n j l)) := by
  apply total_wsum'
  filter_upwards [(near_total (E := E) n).eventually] with p hp
  simp [along,hp]

theorem along_bound (a : Axis u v) (h : Point v n w) {l : FinPlace (pointField u v w) → ℕ}
    {m : ℕ} (hi : Improved u v w n m l) (j : ℕ) :
    wsum (along n j l) ≤ splitHeight n + log 2/2 := by
  apply wedge_bound a h m j (along_total _ _ _)
  intro p
  rw [along]
  split_ifs with hp
  · rw [← hp]; exact hi p
  rw [sub_zero]
  exact finite_wedge_le a h _ _ _

end
end BealWork.Cover
end

/- Stability.lean -/
section
namespace BealWork.Cover
open Real Filter BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Transcendence.Arith
noncomputable section
open scoped Classical

variable {s i z : Ω} {n : ℕ}
variable (a : Axis s i) (h : Point i n z)
variable {l : FinPlace (pointField s i z) → ℕ}

include a in
lemma entries_unique {j k : ℕ} (hj : j < 12) (hk : k < 12)
    (he : cross (flag (realEntry s i z) j) (flag (realEntry s i z) k).x
      (flag (realEntry s i z) k).y = 0) : j = k := by
  let f := algebraMap (pointField s i z) Ω
  have hf (t : ℕ) : (flag (realEntry s i z) t).map f = flag s t := map_flag _ f t
  apply flag_unique a hj hk
  rw [← hf j,← hf k]
  simpa only [cross,BasisRow.map,map_sub,map_mul,map_zero] using congrArg f he

include a in
lemma line_index (hl : ∀ p, l p < 12) {x y : pointField s i z} (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ j : ℕ, ∀ p, cross (flag (realEntry s i z) (l p)) x y = 0 → l p = j := by
  by_cases ht : ∃ p, cross (flag (realEntry s i z) (l p)) x y = 0
  · obtain ⟨p,hp⟩ := ht
    exact ⟨l p,fun q hq => entries_unique a (hl q) (hl p) (cross_shared hne hq hp)⟩
  exact ⟨0,fun p hp => (ht ⟨p,hp⟩).elim⟩

def onLine (n : ℕ) (l : FinPlace (pointField s i z) → ℕ) (x y : pointField s i z)
    (p : FinPlace (pointField s i z)) : ℝ :=
  if cross (flag (realEntry s i z) (l p)) x y = 0 then charge n p.resPrime.val else 0

lemma line_total (n : ℕ) (l : FinPlace (pointField s i z) → ℕ) (x y : pointField s i z) :
    Total (onLine n l x y) (wsum (onLine n l x y)) := by
  apply total_wsum'
  filter_upwards [(charge_total (E := pointField s i z) n).eventually] with p hp
  simp [onLine,hp]

include a h in
theorem concentration {m : ℕ} (hl : ∀ p, l p < 12) (hi : Improved s i z n m l)
    {x y : pointField s i z} (hne : x ≠ 0 ∨ y ≠ 0) :
    wsum (onLine n l x y) ≤ sStar * (splitHeight n + log 2/2) := by
  obtain ⟨j,hj⟩ := line_index a hl hne
  apply le_trans _ (mul_le_mul_of_nonneg_left (along_bound a h hi j) sStar_pos.le)
  apply (line_total _ _ _ _).le ((along_total n j l).mul sStar)
  intro p
  have hc := charge_bounds n p.resPrime.val
  unfold onLine along
  split_ifs with he hp hp
  · exact hc.2.2
  · exact (hp (hj p he)).elim
  · exact mul_nonneg sStar_pos.le hc.1
  rw [mul_zero]

def Stable (s i z : Ω) (n : ℕ) (l : FinPlace (pointField s i z) → ℕ) : Prop :=
  ∃ ρ > R/2, ∀ x y : pointField s i z, x ≠ 0 ∨ y ≠ 0 →
    ρ ≤ wsum (fun p => charge n p.resPrime.val / 2 - onLine n l x y p)

include a h in
theorem stability {m : ℕ} (hm : R/2 < margin n) (hl : ∀ p, l p < 12)
    (hi : Improved s i z n m l) : Stable s i z n l := by
  refine ⟨margin n,hm,?_⟩
  intro x y hne
  rw [((charge_total n).div 2 |>.sub (line_total n l x y)).eq,margin]
  exact sub_le_sub_left (concentration a h hl hi hne) _

end
end BealWork.Cover
end
