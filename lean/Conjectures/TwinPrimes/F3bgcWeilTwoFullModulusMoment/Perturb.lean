import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Dagger

namespace FullMoment.Affine.HVar
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {I J U : Type} {w : I → ℝ} {p : J → ℝ} {q : U → ℝ} {A B σ τ : ℝ}
    {x y : I → K} {T E : (I → K) → (J → K)} {L κ : (I → K) → I → K}
    {η : (J → K) → I → K} {P : (I → K) → J → K}

def Size (w : I → ℝ) (x : I → K) (A : ℝ) : Prop := ∀ i, ‖x i‖ * w i ≤ A

def Dom (w : I → ℝ) (x : I → K) : Prop := ∃ A, 0 ≤ A ∧ Size w x A

structure Op (w : I → ℝ) (p : J → ℝ) (σ : ℝ) (T : (I → K) → J → K) : Prop where
  nonneg : 0 ≤ σ
  add : ∀ {x y}, Dom w x → Dom w y → T (x+y) = T x + T y
  smul : ∀ (a : K) {x}, Dom w x → T (a • x) = a • T x
  bound : ∀ {A x}, 0 ≤ A → Size w x A → Size p (T x) (σ*A)

structure Split (w : I → ℝ) (p : J → ℝ) (L : (I → K) → I → K) (σ : ℝ)
    (κ : (I → K) → I → K) (η : (J → K) → I → K) (P : (I → K) → J → K) : Prop where
  pos : 0 < σ
  main : Op w w σ L
  back : Op w w σ⁻¹ κ
  incl : Op p w 1 η
  proj : Op w p 1 P
  back_main : ∀ {x}, Dom w x → κ (L x) = x
  back_incl : ∀ {x}, Dom p x → κ (η x) = 0
  proj_main : ∀ {x}, Dom w x → P (L x) = 0
  proj_incl : ∀ {x}, Dom p x → P (η x) = x
  decomp : ∀ {x}, Dom w x → L (κ x) + η (P x) = x

lemma Size.dom (h : Size w x A) (hA : 0 ≤ A) : Dom w x := ⟨_,hA,h⟩

lemma Size.mono (h : Size w x A) (hAB : A ≤ B) : Size w x B := fun i => (h i).trans hAB

lemma Size.zero (w : I → ℝ) : Size w 0 0 := by intro i;simp

lemma Size.smul (h : Size w x A) (a : K) : Size w (a • x) (‖a‖*A) := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

lemma Size.neg (h : Size w x A) : Size w (-x) A := by
  intro i
  rw [Pi.neg_apply,norm_neg]
  exact h i

lemma Size.add (hx : Size w x A) (hy : Size w y A) (hw : ∀ i, 0 < w i) : Size w (x+y) A := by
  intro i
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (hw i).le).trans ?_
  rw [max_mul_of_nonneg _ _ (hw i).le]
  exact max_le (hx _) (hy _)

lemma Size.sub (hx : Size w x A) (hy : Size w y A) (hw : ∀ i, 0 < w i) : Size w (x-y) A := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg hw

lemma Dom.zero (w : I → ℝ) : Dom w 0 := (Size.zero w).dom le_rfl

lemma Dom.smul (h : Dom w x) (a : K) : Dom w (a • x) := by
  obtain ⟨_,hA,h⟩ := h
  exact (h.smul a).dom (mul_nonneg (norm_nonneg _) hA)

lemma Dom.neg (h : Dom w x) : Dom w (-x) := by
  obtain ⟨_,hA,h⟩ := h
  exact h.neg.dom hA

lemma Dom.add (hx : Dom w x) (hy : Dom w y) (hw : ∀ i, 0 < w i) : Dom w (x+y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,_,hy⟩ := hy
  exact ((hx.mono (le_max_left a b)).add (hy.mono (le_max_right _ _)) hw).dom
    (ha.trans (le_max_left _ _))

lemma Dom.sub (hx : Dom w x) (hy : Dom w y) (hw : ∀ i, 0 < w i) : Dom w (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg hw

lemma Op.dom (h : Op w p σ T) (hx : Dom w x) : Dom p (T x) := by
  obtain ⟨_,hA,hx⟩ := hx
  exact (h.bound hA hx).dom (mul_nonneg h.nonneg hA)

lemma Op.zero (h : Op w p σ T) : T 0 = 0 := by
  simpa using h.smul 0 (Dom.zero w)

lemma Op.neg (h : Op w p σ T) (hx : Dom w x) : T (-x) = -T x := by
  simpa using h.smul (-1) hx

lemma Op.sub (h : Op w p σ T) (hx : Dom w x) (hy : Dom w y) : T (x-y) = T x - T y := by
  rw [sub_eq_add_neg,h.add hx hy.neg,h.neg hy,sub_eq_add_neg]

lemma Op.comp {F : (J → K) → U → K} (hf : Op p q τ F) (h : Op w p σ T) :
    Op w q (τ*σ) (F ∘ T) where
  nonneg := mul_nonneg hf.nonneg h.nonneg
  add hx hy := by simp only [Function.comp_apply,h.add hx hy,hf.add (h.dom hx) (h.dom hy)]
  smul a _ hx := by simp only [Function.comp_apply,h.smul a hx,hf.smul a (h.dom hx)]
  bound hA hx := by rw [mul_assoc]; exact hf.bound (mul_nonneg h.nonneg hA) (h.bound hA hx)

lemma Op.mono (h : Op w p σ T) (hστ : σ ≤ τ) : Op w p τ T where
  nonneg := h.nonneg.trans hστ
  add := h.add
  smul := h.smul
  bound hA hx := (h.bound hA hx).mono (mul_le_mul_of_nonneg_right hστ hA)

lemma Op.id (w : I → ℝ) : Op w w 1 (fun x => x) where
  nonneg := zero_le_one
  add _ _ := rfl
  smul _ _ _ := rfl
  bound _ hx := by rwa [one_mul]

lemma Op.opZero (w : I → ℝ) (p : J → ℝ) : Op w p 0 (fun _ => 0) where
  nonneg := le_rfl
  add _ _ := by simp
  smul _ _ _ := by simp
  bound _ _ := by rw [zero_mul];exact Size.zero _

lemma Op.plus (h : Op w p σ T) (he : Op w p τ E) (hp : ∀ j, 0 < p j) :
    Op w p (max σ τ) (fun x => T x + E x) where
  nonneg := h.nonneg.trans (le_max_left _ _)
  add hx hy := by rw [h.add hx hy,he.add hx hy];abel
  smul a _ hx := by rw [h.smul a hx,he.smul a hx,smul_add]
  bound hA hx := ((h.mono (le_max_left σ τ)).bound hA hx).add
    ((he.mono (le_max_right σ τ)).bound hA hx) hp

lemma Op.opNeg (h : Op w p σ T) : Op w p σ (fun x => -T x) where
  nonneg := h.nonneg
  add hx hy := by rw [h.add hx hy];abel
  smul a _ hx := by rw [h.smul a hx,smul_neg]
  bound hA hx := (h.bound hA hx).neg

lemma Op.minus (h : Op w p σ T) (he : Op w p τ E) (hp : ∀ j, 0 < p j) :
    Op w p (max σ τ) (fun x => T x - E x) := by
  simp only [sub_eq_add_neg]
  exact h.plus he.opNeg hp

lemma Op.scale (h : Op w p σ T) (a : K) : Op w p (‖a‖*σ) (fun x => a • T x) where
  nonneg := mul_nonneg (norm_nonneg _) h.nonneg
  add hx hy := by rw [h.add hx hy,smul_add]
  smul b _ hx := by rw [h.smul b hx,smul_comm]
  bound hA hx := by rw [mul_assoc]; exact (h.bound hA hx).smul a

lemma Op.congr (h : Op w p σ T) (hw : ∀ i, 0 < w i) (he : ∀ x, Dom w x → T x = E x) :
    Op w p σ E where
  nonneg := h.nonneg
  add hx hy := by rw [← he _ (hx.add hy hw),← he _ hx,← he _ hy,h.add hx hy]
  smul a _ hx := by rw [← he _ (hx.smul a),← he _ hx,h.smul a hx]
  bound hA hx := by rw [← he _ (hx.dom hA)]; exact h.bound hA hx


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {I J U : Type} {w : I → ℝ} {p : J → ℝ} {q : U → ℝ} {A B σ τ : ℝ}
    {x y : I → K} {T E : (I → K) → (J → K)} {L κ : (I → K) → I → K}
    {η : (J → K) → I → K} {P : (I → K) → J → K}

lemma Size.vanish (hw : ∀ i, 0 < w i) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ n : ℕ, Size w x (q^n * A)) : x = 0 := by
  funext i
  have hlim : Tendsto (fun n : ℕ => q^n * A) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const A
  have hx : ‖x i‖ * w i ≤ 0 := ge_of_tendsto' hlim (fun n => h n i)
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hx (hw i))

lemma Size.tsum {f : ℕ → I → K} (hw : ∀ i, 0 < w i)
    (hA : 0 ≤ A) (hf : ∀ n, Size w (f n) A) : Size w (fun i => ∑' n : ℕ, f n i) A := by
  intro i
  rw [← le_div_iff₀ (hw i)]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hA (hw i).le)
  exact fun n => (le_div_iff₀ (hw i)).mpr (hf n i)

variable {F : (I → K) → I → K}

lemma Op.iter_size (h : Op w w σ F) (hA : 0 ≤ A) (hx : Size w x A) (n : ℕ) :
    Size w (F^[n] x) (σ^n*A) := by
  induction n with
  | zero => rwa [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact h.bound (mul_nonneg (pow_nonneg h.nonneg _) hA) ih

lemma Op.iter_dom (h : Op w w σ F) (hx : Dom w x) (n : ℕ) :
    Dom w (F^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.dom ih

def neumann (F : (I → K) → I → K) (x : I → K) (i : I) := ∑' n : ℕ, F^[n] x i

lemma Op.neumann_size (h : Op w w σ F) (hw : ∀ i, 0 < w i) (hs : σ < 1)
    (hA : 0 ≤ A) (hx : Size w x A) : Size w (neumann F x) A := by
  exact Size.tsum (f := fun n => F^[n] x) hw hA fun n =>
    (h.iter_size hA hx n).mono (mul_le_of_le_one_left hA (pow_le_one₀ h.nonneg hs.le))

lemma Op.neumann_sum (h : Op w w σ F) (hw : ∀ i, 0 < w i) (hs : σ < 1)
    (hx : Dom w x) (i : I) : Summable (fun n : ℕ => F^[n] x i) := by
  obtain ⟨A,hA,hx⟩ := hx
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h.nonneg hs).mul_right (A / w i))
  intro n
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (hw i)).mpr (h.iter_size hA hx n i)

def partialGeo (F : (I → K) → I → K) (x : I → K) (n : ℕ) :=
  ∑ j ∈ range n, F^[j] x

lemma Op.neumann_tail (h : Op w w σ F) (hw : ∀ i, 0 < w i) (hs : σ < 1)
    (hA : 0 ≤ A) (hx : Size w x A) (n : ℕ) :
    Size w (neumann F x - partialGeo F x n) (σ^n*A) := by
  have he : neumann F x - partialGeo F x n = neumann F (F^[n] x) := by
    funext i
    rw [Pi.sub_apply,partialGeo,Finset.sum_apply,neumann,neumann,
      ← (h.neumann_sum hw hs (hx.dom hA) i).sum_add_tsum_nat_add n,add_comm,add_sub_cancel_right]
    exact tsum_congr (fun j => by rw [Function.iterate_add_apply])
  rw [he]
  exact h.neumann_size hw hs (mul_nonneg (pow_nonneg h.nonneg _) hA) (h.iter_size hA hx n)

lemma Op.partial_dom (h : Op w w σ F) (hw : ∀ i, 0 < w i) (hx : Dom w x) (n : ℕ) :
    Dom w (partialGeo F x n) := by
  induction n with
  | zero => rw [partialGeo,sum_range_zero];exact Dom.zero _
  | succ n ih =>
    rw [partialGeo,sum_range_succ]
    exact ih.add (h.iter_dom hx n) hw

lemma Op.partial_step (h : Op w w σ F) (hw : ∀ i, 0 < w i) (hx : Dom w x) (n : ℕ) :
    x + F (partialGeo F x n) = partialGeo F x (n+1) := by
  induction n with
  | zero => simp [partialGeo,h.zero]
  | succ n ih =>
    have hp (k : ℕ) : partialGeo F x (k+1) = partialGeo F x k + F^[k] x := sum_range_succ _ _
    rw [hp n,h.add (h.partial_dom hw hx n) (h.iter_dom hx n),← add_assoc,ih,hp (n+1),
      Function.iterate_succ_apply']

lemma Op.neumann_dom (h : Op w w σ F) (hw : ∀ i, 0 < w i) (hs : σ < 1)
    (hx : Dom w x) : Dom w (neumann F x) := by
  obtain ⟨_,hA,hx⟩ := hx
  exact (h.neumann_size hw hs hA hx).dom hA

lemma Op.neumann_fix (h : Op w w σ F) (hw : ∀ i, 0 < w i) (hs : σ < 1)
    (hx : Dom w x) : neumann F x = x + F (neumann F x) := by
  obtain ⟨A,hA,hxa⟩ := hx
  have hx := hxa.dom hA
  apply sub_eq_zero.mp
  apply Size.vanish (A := σ*A) hw h.nonneg hs
  intro n
  have h1 := h.neumann_tail hw hs hA hxa (n+1)
  have h2 := h.bound (mul_nonneg (pow_nonneg h.nonneg _) hA) (h.neumann_tail hw hs hA hxa n)
  rw [pow_succ,mul_assoc] at h1
  rw [h.sub (h.neumann_dom hw hs hx) (h.partial_dom hw hx n),← mul_assoc,
    mul_comm σ (σ^n),mul_assoc] at h2
  have h3 := h1.sub h2 hw
  rw [← h.partial_step hw hx n] at h3
  convert h3 using 1
  abel

lemma Op.neumann_unique (h : Op w w σ F) (hw : ∀ i, 0 < w i) (hs : σ < 1)
    (hx : Dom w x) (hy : Dom w y) (he : y = x + F y) : neumann F x = y := by
  let z := neumann F x - y
  have hz : z = F z := by
    unfold z
    rw [h.sub (h.neumann_dom hw hs hx) hy]
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      conv_lhs => lhs;rw [h.neumann_fix hw hs hx]
      conv_rhs => rhs;rw [he]
      abel)
  obtain ⟨a,ha,hh⟩ := (h.neumann_dom hw hs hx).sub hy hw
  apply sub_eq_zero.mp
  apply Size.vanish (A := a) hw h.nonneg hs
  intro n
  have hi : F^[n] z = z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,← hz]
  have hi' := h.iter_size (x := z) ha hh n
  rw [hi] at hi'
  exact hi'

lemma Op.neumann_op (h : Op w w σ F) (hw : ∀ i, 0 < w i) (hs : σ < 1) :
    Op w w 1 (neumann F) where
  nonneg := zero_le_one
  add hx hy := by
    apply h.neumann_unique hw hs (hx.add hy hw)
      ((h.neumann_dom hw hs hx).add (h.neumann_dom hw hs hy) hw)
    rw [h.add (h.neumann_dom hw hs hx) (h.neumann_dom hw hs hy)]
    conv_lhs => lhs;rw [h.neumann_fix hw hs hx]
    conv_lhs => rhs;rw [h.neumann_fix hw hs hy]
    abel
  smul a _ hx := by
    apply h.neumann_unique hw hs (hx.smul a) ((h.neumann_dom hw hs hx).smul a)
    rw [h.smul a (h.neumann_dom hw hs hx),← smul_add,← h.neumann_fix hw hs hx]
  bound hA hx := by rw [one_mul]; exact h.neumann_size hw hs hA hx


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {I J U : Type} {w : I → ℝ} {p : J → ℝ} {q : U → ℝ} {A B σ τ : ℝ}
    {x y : I → K} {T E : (I → K) → (J → K)} {L κ : (I → K) → I → K}
    {η : (J → K) → I → K} {P : (I → K) → J → K}

variable {D A' F : (I → K) → I → K}

def renorm (D κ : (I → K) → I → K) := neumann (fun x => -D (κ x))

lemma Split.contract (h : Split w p L σ κ η P) (hd : Op w w τ D) :
    Op w w (τ * σ⁻¹) (fun x => -D (κ x)) := (hd.comp h.back).opNeg

lemma Split.rate (h : Split w p L σ κ η P) (hr : τ < σ) : τ * σ⁻¹ < 1 := by
  rw [← div_eq_mul_inv]
  exact (div_lt_one h.pos).mpr hr

lemma Split.renorm_op (h : Split w p L σ κ η P) (hw : ∀ i, 0 < w i)
    (hd : Op w w τ D) (hr : τ < σ) : Op w w 1 (renorm D κ) :=
  (h.contract hd).neumann_op hw (h.rate hr)

lemma Split.renorm_fix (h : Split w p L σ κ η P) (hw : ∀ i, 0 < w i)
    (hd : Op w w τ D) (hr : τ < σ) (hx : Dom w x) :
    renorm D κ x + D (κ (renorm D κ x)) = x := by
  have hh : renorm D κ x = x + -D (κ (renorm D κ x)) :=
    (h.contract hd).neumann_fix hw (h.rate hr) hx
  rw [← sub_eq_add_neg] at hh
  exact eq_sub_iff_add_eq.mp hh

lemma Split.renorm_main (h : Split w p L σ κ η P) (hw : ∀ i, 0 < w i)
    (hd : Op w w τ D) (hr : τ < σ) (hx : Dom w x) :
    renorm D κ (L x + D x) = L x := by
  apply (h.contract hd).neumann_unique hw (h.rate hr)
    ((h.main.dom hx).add (hd.dom hx) hw) (h.main.dom hx)
  rw [h.back_main hx,add_assoc,add_neg_cancel,add_zero]

lemma Split.renorm_incl (h : Split w p L σ κ η P) (hw : ∀ i, 0 < w i)
    (hd : Op w w τ D) (hr : τ < σ) {y : J → K} (hy : Dom p y) :
    renorm D κ (η y) = η y := by
  apply (h.contract hd).neumann_unique hw (h.rate hr) (h.incl.dom hy) (h.incl.dom hy)
  rw [h.back_incl hy,hd.zero,neg_zero,add_zero]

theorem Split.perturb (h : Split w p L σ κ η P) (hw : ∀ i, 0 < w i)
    (hd : Op w w τ D) (hr : τ < σ) {T : (I → K) → I → K}
    (ht : ∀ x, Dom w x → T x = L x + D x) :
    Split w p T σ (κ ∘ renorm D κ) η (P ∘ renorm D κ) := by
  have hi := h.renorm_op hw hd hr
  refine ⟨h.pos,?_,?_,h.incl,?_,?_,?_,?_,?_,?_⟩
  · have hh := h.main.plus hd hw
    rw [max_eq_left hr.le] at hh
    exact hh.congr hw (fun x hx => (ht x hx).symm)
  · simpa only [mul_one] using h.back.comp hi
  · simpa only [mul_one] using h.proj.comp hi
  · intro x hx
    rw [Function.comp_apply,ht x hx,h.renorm_main hw hd hr hx,h.back_main hx]
  · intro y hy
    rw [Function.comp_apply,h.renorm_incl hw hd hr hy,h.back_incl hy]
  · intro x hx
    rw [Function.comp_apply,ht x hx,h.renorm_main hw hd hr hx,h.proj_main hx]
  · intro y hy
    rw [Function.comp_apply,h.renorm_incl hw hd hr hy,h.proj_incl hy]
  · intro x hx
    rw [Function.comp_apply,Function.comp_apply,
      ht _ (h.back.dom (hi.dom hx)),add_right_comm,h.decomp (hi.dom hx),h.renorm_fix hw hd hr hx]

def compress (P : (I → K) → J → K) (η : (J → K) → I → K)
    (F : (I → K) → I → K) : (J → K) → J → K := P ∘ F ∘ η

lemma Split.compressed (h : Split w p L σ κ η P) (hf : Op w w τ F) :
    Op p p τ (compress P η F) := by
  simpa only [compress,one_mul,mul_one] using h.proj.comp (hf.comp h.incl)

lemma Split.correct (h : Split w p L σ κ η P)
    {L₀ : (J → K) → J → K} {u : ℝ} (h₀ : Op p p u L₀) (hd : Op w w τ D)
    (hf : ∀ x, Dom p x → F (η x) = η (L₀ x) + D (η x)) {x : J → K} (hx : Dom p x) :
    compress P η F x = L₀ x + compress P η D x := by
  change P (F (η x)) = L₀ x + P (D (η x))
  rw [hf x hx,h.proj.add (h.incl.dom (h₀.dom hx)) (hd.dom (h.incl.dom hx)),
    h.proj_incl (h₀.dom hx)]

lemma Split.compress_error (h : Split w p L σ κ η P)
    {L₀ : (J → K) → J → K} {u : ℝ} (h₀ : Op p p u L₀) (hd : Op w w τ D)
    (hf : ∀ x, Dom p x → F (η x) = η (L₀ x) + D (η x)) (hp : ∀ j, 0 < p j) :
    Op p p τ (fun x => compress P η F x - L₀ x) := by
  apply (h.compressed hd).congr hp
  intro x hx
  rw [h.correct h₀ hd hf hx,add_comm,add_sub_cancel_right]

lemma Split.injective (h : Split w p L σ κ η P) (hx : Dom w x) (hy : Dom w y)
    (he : L x = L y) : x = y :=
  (h.back_main hx).symm.trans ((congrArg κ he).trans (h.back_main hy))

lemma Split.exact (h : Split w p L σ κ η P) (hx : Dom w x) (he : P x = 0) :
    L (κ x) = x := by
  simpa only [he,h.incl.zero,add_zero] using h.decomp hx

lemma Split.intertwine (h : Split w p L σ κ η P) (hf : Op w w τ F)
    (hc : ∀ x, Dom w x → F (L x) = L (F x)) (hx : Dom w x) :
    P (F x) = compress P η F (P x) := by
  conv_lhs => rw [← h.decomp hx]
  rw [hf.add (h.main.dom (h.back.dom hx)) (h.incl.dom (h.proj.dom hx)),
    h.proj.add (hf.dom (h.main.dom (h.back.dom hx))) (hf.dom (h.incl.dom (h.proj.dom hx))),
    hc _ (h.back.dom hx),h.proj_main (hf.dom (h.back.dom hx)),zero_add]
  rfl

lemma Split.comm (h : Split w p L σ κ η P) {u : ℝ} (hf : Op w w τ F) (hd : Op w w u D)
    (hfl : ∀ x, Dom w x → F (L x) = L (F x)) (hdl : ∀ x, Dom w x → D (L x) = L (D x))
    (hfd : ∀ x, Dom w x → F (D x) = D (F x)) {x : J → K} (hx : Dom p x) :
    compress P η F (compress P η D x) = compress P η D (compress P η F x) := by
  have he := congrArg P (hfd _ (h.incl.dom hx))
  rw [h.intertwine hf hfl (hd.dom (h.incl.dom hx)),
    h.intertwine hd hdl (hf.dom (h.incl.dom hx))] at he
  exact he

lemma Split.intertwine_of_preserve (h : Split w p L σ κ η P) (hf : Op w w τ F)
    (hc : ∀ x, Dom w x → ∃ y, Dom w y ∧ F (L x) = L y) (hx : Dom w x) :
    P (F x) = compress P η F (P x) := by
  obtain ⟨y,hy,he⟩ := hc _ (h.back.dom hx)
  conv_lhs => rw [← h.decomp hx]
  rw [hf.add (h.main.dom (h.back.dom hx)) (h.incl.dom (h.proj.dom hx)),
    h.proj.add (hf.dom (h.main.dom (h.back.dom hx))) (hf.dom (h.incl.dom (h.proj.dom hx))),
    he,h.proj_main hy,zero_add]
  rfl

lemma Split.compress_comm_covariant (h : Split w p L σ κ η P) (hw : ∀ i, 0 < w i)
    {u : ℝ} (hf : Op w w τ F) (hd : Op w w u D)
    (hfl : ∀ x, Dom w x → F (L x) = L (F x - x)) (hdl : ∀ x, Dom w x → D (L x) = L (D x))
    (hfd : ∀ x, Dom w x → F (D x) = D (F x - x)) {x : J → K} (hx : Dom p x) :
    compress P η F (compress P η D x) = compress P η D (compress P η F x - x) := by
  have hil (y : I → K) (hy : Dom w y) : ∃ z, Dom w z ∧ F (L y) = L z :=
    ⟨_,(hf.dom hy).sub hy hw,hfl y hy⟩
  have hi := h.incl.dom hx
  have he := congrArg P (hfd _ hi)
  rw [h.intertwine_of_preserve hf hil (hd.dom hi),
    h.intertwine hd hdl ((hf.dom hi).sub hi hw),h.proj.sub (hf.dom hi) hi,h.proj_incl hx] at he
  exact he

lemma Split.compress_incl (h : Split w p L σ κ η P)
    {F₀ : (J → K) → J → K} (h₀ : Op p p τ F₀)
    (hf : ∀ x, Dom p x → F (η x) = η (F₀ x)) {x : J → K} (hx : Dom p x) :
    compress P η F x = F₀ x := by
  change P (F (η x)) = F₀ x
  rw [hf x hx,h.proj_incl (h₀.dom hx)]

lemma Split.compress_affine (h : Split w p L σ κ η P)
    {u : ℝ} {F₀ : (J → K) → J → K} (h₀ : Op p p τ F₀) (hd : Op w w u D) (a : K)
    (hf : ∀ x, Dom p x → F (η x) = D (η x) + a • η (F₀ x)) {x : J → K} (hx : Dom p x) :
    compress P η F x = compress P η D x + a • F₀ x := by
  change P (F (η x)) = P (D (η x)) + a • F₀ x
  have hi := h.incl.dom (h₀.dom hx)
  rw [hf x hx,h.proj.add (hd.dom (h.incl.dom hx)) (hi.smul a),h.proj.smul a hi,
    h.proj_incl (h₀.dom hx)]

end
end FullMoment.Affine.HVar
