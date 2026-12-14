import Mathlib
/- Elementary majority transfer: conditional identity for the frozen gap problem.
   Input-free equivalence P959Vote.iff_bare; no unit-distance lower bound assumed true.
   Additional bridge P959Vote.from_lean_eval is an implication. -/
section
open Filter

namespace P959Endpoint

noncomputable def freq {n : ℕ} (Q : Fin n → ℝ × ℝ) (s : ℝ) : ℝ := by
  classical
  exact (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ij => ij.1 < ij.2 ∧
      ((Q ij.1).1-(Q ij.2).1)^2 + ((Q ij.1).2-(Q ij.2).2)^2 = s)).card : ℝ)

theorem freq_nonneg {n : ℕ} (Q : Fin n → ℝ × ℝ) (s : ℝ) : 0 ≤ freq Q s := by
  unfold freq
  positivity

def Frozen : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ᶠ n : ℕ in atTop, ∀ Q : Fin n → ℝ × ℝ, Function.Injective Q →
    (n:ℝ)^(1+ε) < freq Q 1 → (∀ s : ℝ, s≠1 → freq Q s < freq Q 1) →
    ∃ s : ℝ, s≠1 ∧ freq Q 1 ≤ (n:ℝ)^(1+ε) + freq Q s

end P959Endpoint
namespace P959Landing
open Filter Function P959Endpoint

theorem freq_zero_nonpos {N : ℕ} (Q : Fin N → ℝ × ℝ) (hi : Injective Q)
    {s : ℝ} (hs : s≤0) : freq Q s = 0 := by
  classical
  unfold freq
  suffices h : ((Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter
    (fun ij => ij.1 < ij.2 ∧ ((Q ij.1).1-(Q ij.2).1)^2+((Q ij.1).2-(Q ij.2).2)^2=s))=∅ by
    rw [h]; simp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hlt,heq⟩ := (Finset.mem_filter.mp hp).2
  apply (ne_of_lt hlt) (hi (Prod.ext ?_ ?_))
  · nlinarith [sq_nonneg ((Q p.1).2-(Q p.2).2), sq_nonneg ((Q p.1).1-(Q p.2).1)]
  · nlinarith [sq_nonneg ((Q p.1).2-(Q p.2).2), sq_nonneg ((Q p.1).1-(Q p.2).1)]
end P959Landing
theorem P959Endpoint.exact_statement : P959Endpoint.Frozen ↔ (
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∀ᶠ n : ℕ in Filter.atTop,
          ∀ Q : Fin n → ℝ × ℝ, Function.Injective Q →
            (n : ℝ) ^ (1 + ε) < (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
            (fun ij => ij.1 < ij.2 ∧
              ((Q ij.1).1 - (Q ij.2).1) ^ 2 +
                ((Q ij.1).2 - (Q ij.2).2) ^ 2 = 1)).card : ℝ) →
            (∀ s : ℝ, s ≠ 1 → (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
            (fun ij => ij.1 < ij.2 ∧
              ((Q ij.1).1 - (Q ij.2).1) ^ 2 +
                ((Q ij.1).2 - (Q ij.2).2) ^ 2 = s)).card : ℝ) < (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
            (fun ij => ij.1 < ij.2 ∧
              ((Q ij.1).1 - (Q ij.2).1) ^ 2 +
                ((Q ij.1).2 - (Q ij.2).2) ^ 2 = 1)).card : ℝ)) →
            ∃ s : ℝ, s ≠ 1 ∧
              (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
            (fun ij => ij.1 < ij.2 ∧
              ((Q ij.1).1 - (Q ij.2).1) ^ 2 +
                ((Q ij.1).2 - (Q ij.2).2) ^ 2 = 1)).card : ℝ) ≤ (n : ℝ) ^ (1 + ε) + (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
            (fun ij => ij.1 < ij.2 ∧
              ((Q ij.1).1 - (Q ij.2).1) ^ 2 +
                ((Q ij.1).2 - (Q ij.2).2) ^ 2 = s)).card : ℝ)
) := Iff.rfl
end
section
open Polynomial
namespace P959Rigid
noncomputable def spin (t : ℝ) : ℂ := ((t:ℂ)+Complex.I)/((t:ℂ)-Complex.I)

private theorem denom (t : ℝ) : (t:ℂ)-Complex.I ≠ 0 := by
  intro hh
  have := congrArg Complex.im hh
  simp at this

theorem spin_unit (t : ℝ) : Complex.normSq (spin t)=1 := by
  rw [spin,Complex.normSq_div]
  have h0 : Complex.normSq ((t:ℂ)-Complex.I) ≠ 0 := by
    simp [Complex.normSq_apply]
    nlinarith [sq_nonneg t]
  apply (div_eq_one_iff_eq h0).mpr
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
    ring

theorem spin_inj : Function.Injective spin := by
  intro a b h
  unfold spin at h
  have e := (div_eq_div_iff (denom a) (denom b)).mp h
  have := congrArg Complex.im e
  simp [Complex.mul_im] at this; linarith

noncomputable def curve (t : ℝ) : ℂ := ⟨t,t^2⟩
noncomputable def poly (z : ℂ) : ℝ[X] :=
  (X-C z.re)^2 + (X^2-C z.im)^2

theorem eval_poly (z : ℂ) (t : ℝ) : (poly z).eval t=Complex.normSq (curve t-z) := by
  simp [poly,Complex.normSq_apply,curve,pow_two]

theorem poly_inj : Function.Injective poly := by
  intro a b h
  have H (x:ℝ) := congrArg (Polynomial.eval x) h
  have p := H 0; have q := H 1; have r := H (-1)
  simp only [poly,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C] at p q r
  apply Complex.ext <;> nlinarith

theorem poly_ne_const (a : ℂ) (r : ℝ) : poly a ≠ C r := by
  intro hh
  have H (x:ℝ) := congrArg (Polynomial.eval x) hh
  have u:=H 0;have v:=H 1;have w:=H (-1);have g:=H 2;have j:=H (-2)
  simp only [poly,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C] at u v w g j
  have ht : (24:ℝ) = 0 := by linear_combination j - 4*w + 6*u - 4*v + g
  norm_num at ht

theorem one_extension {α β : Type*} [Fintype α] [Fintype β] (P : α → ℂ) (Q : β → ℂ)
    (hP : Function.Injective P) (hQ : Function.Injective Q) (F : Finset ℝ) :
    ∃ u v : ℂ, Complex.normSq u=1 ∧
      Function.Injective (fun x : α×β => Complex.normSq (P x.1-(u*Q x.2+v))) ∧
      ∀ x:α×β, Complex.normSq (P x.1-(u*Q x.2+v)) ∉ F := by
  classical
  let R : Finset ℂ := Finset.univ.image (fun e : (α×β)×(α×β) =>
    (P e.1.1-P e.2.1)/(Q e.1.2-Q e.2.2))
  obtain ⟨t,ht⟩ := (R.finite_toSet.preimage spin_inj.injOn).exists_notMem
  let u := spin t
  have hu : u ∉ R := ht
  let c (x : α×β) := P x.1-u*Q x.2
  have hc : Function.Injective c := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eqc
    change P i-u*Q a=P j-u*Q b at eqc
    by_cases hab : a=b
    · subst b
      exact Prod.ext (hP (by linear_combination eqc)) rfl
    · exfalso
      apply hu
      apply Finset.mem_image.mpr
      refine ⟨((i,a),(j,b)),Finset.mem_univ _,?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr (fun h=>hab (hQ h)))).mpr
      linear_combination eqc
  let A : Finset (ℝ[X]) := (Finset.univ.filter (fun e : (α×β)×(α×β)=>e.1≠e.2)).image
     (fun e=>poly (c e.1)-poly (c e.2))
  let B : Finset (ℝ[X]) := (Finset.univ ×ˢ F).image (fun e : (α×β)×ℝ => poly (c e.1)-C e.2)
  have hA (p:ℝ[X]) (hp:p∈A) : p≠0 := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact sub_ne_zero.mpr (fun h=>(Finset.mem_filter.mp he).2 (hc (poly_inj h)))
  have hB (p:ℝ[X]) (hp:p∈B) : p≠0 := by
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
    exact sub_ne_zero.mpr (poly_ne_const _ _)
  have allNZ (p:ℝ[X]) (hp:p∈A∪B) : p≠0 := (Finset.mem_union.mp hp).elim (hA p) (hB p)
  have finiteBad := (A∪B).finite_toSet.biUnion (fun p hp=> Polynomial.finite_setOfPred_isRoot (allNZ p hp))
  obtain ⟨s,hs⟩ := finiteBad.exists_notMem
  have avoid (p:ℝ[X]) (hp:p∈A∪B) : p.eval s ≠ 0 := by
    intro he;apply hs;exact Set.mem_iUnion₂.mpr ⟨p,hp,he⟩
  have ev (x:α×β) : (poly (c x)).eval s = Complex.normSq (P x.1-(u*Q x.2+curve s)) := by
    rw [eval_poly,show curve s-c x = -(P x.1-(u*Q x.2+curve s)) by dsimp [c];ring]
    exact Complex.normSq_neg _
  refine ⟨u,curve s,spin_unit _,?_,?_⟩
  · intro x y h;dsimp only at h;by_contra xy
    have hm : poly (c x)-poly (c y) ∈ A := Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,xy⟩,rfl⟩
    exact avoid _ (Finset.mem_union_left _ hm) (by rw [Polynomial.eval_sub,ev,ev,h,sub_self])
  · intro x hx
    let a:=Complex.normSq (P x.1-(u*Q x.2+curve s))
    have hm : poly (c x)-C a ∈ B := Finset.mem_image.mpr ⟨(x,a),Finset.mem_product.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    exact avoid _ (Finset.mem_union_right _ hm) (by rw [Polynomial.eval_sub,ev,Polynomial.eval_C];exact sub_self _)
end P959Rigid


end
namespace P959Geo
open Function P959Landing P959Endpoint
noncomputable section
open scoped Classical
variable {α β : Type*} [Fintype α] [Fintype β]

def d (z w : ℂ) := Complex.normSq (z - w)

def mark (s : ℝ) (z w : ℂ) := if d z w = s then (1:ℝ) else 0

theorem d_comm (z w : ℂ) : d z w = d w z := by
  unfold d
  rw [←neg_sub w z,Complex.normSq_neg]

theorem sym (s : ℝ) (z w : ℂ) : mark s z w = mark s w z := by
  simp only [mark,d_comm z w]

def count (P : α → ℂ) (s : ℝ) := (∑ i, ∑ j, mark s (P i) (P j))/2

theorem count_nonneg (P : α → ℂ) (s : ℝ) : 0 ≤ count P s := by
  unfold count mark
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem count_equiv (P : α → ℂ) (e : β ≃ α) (s : ℝ) : count (P ∘ e) s = count P s := by
  simp only [count,Function.comp_apply]
  have hi (x : α) : (∑ j, mark s (P x) (P (e j))) = ∑ y, mark s (P x) (P y) :=
    Equiv.sum_comp e (fun y => mark s (P x) (P y))
  simp only [hi]
  rw [Equiv.sum_comp e (fun x => ∑ y, mark s (P x) (P y))]

def xy (z : ℂ) : ℝ × ℝ := (z.re,z.im)
def pt (a : ℝ × ℝ) : ℂ := ⟨a.1,a.2⟩

theorem inj_xy : Injective xy := fun _ _ h => Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
theorem inj_pt : Injective pt := fun _ _ h => Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

/-- The unoriented count used in the frozen ProofMesh statement counts half the
ordered off-diagonal incidences; the reindexing of scaled copies need not respect order. -/
theorem freq_count {n : ℕ} (P : Fin n → ℂ) {s : ℝ} (hs : 0<s) :
    freq (xy ∘ P) s = count P s := by
  let cut (i j : Fin n) : ℝ := if i < j ∧ d (P i) (P j) = s then 1 else 0
  have hfreq : freq (xy ∘ P) s = ∑ i, ∑ j, cut i j := by
    unfold freq
    rw [←Finset.sum_boole, Finset.sum_product]
    simp only [cut,d,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,pow_two,
       Function.comp_apply,xy]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have irr (p : Prop) {a b : Decidable p} : @ite ℝ p a 1 0 = @ite ℝ p b 1 0 := by
      rw [Subsingleton.elim a b]
    exact irr _
  have he (i j : Fin n) : mark s (P i) (P j) = cut i j + cut j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [cut,mark,h,not_lt.mpr h.le]
    · subst j
      simp [cut,mark,d,hs.ne]
    · simp [cut,mark,h,not_lt.mpr h.le,d_comm (P j) (P i)]
  rw [hfreq,count]
  simp only [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => cut j i)]
  ring

theorem count_freq {n : ℕ} (Q : Fin n → ℝ × ℝ) {s : ℝ} (hs : 0<s) :
    count (pt ∘ Q) s = freq Q s := by
  rw [←freq_count _ hs]
  rfl

def scale (P : α → ℂ) (x : ℝ) (i : α) : ℂ := P i / (Real.sqrt x : ℂ)

omit [Fintype α] in
theorem inj_scale (P : α → ℂ) (hi : Injective P) (x : ℝ) (hx : 0 < x) :
    Injective (scale P x) := by
  have h : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hx)
  intro i j e
  apply hi
  exact (div_left_inj₀ h).mp e

theorem count_scale (P : α → ℂ) (x : ℝ) (hx : 0 < x) (r : ℝ) :
    count (scale P x) r = count P (r*x) := by
  have e (i j : α) : d (scale P x i) (scale P x j) = d (P i) (P j)/x := by
    rw [d, d,scale,scale,←sub_div, Complex.normSq_div,Complex.normSq_ofReal,←pow_two,
        Real.sq_sqrt hx.le]
  simp only [count,mark,e,div_eq_iff hx.ne']

def move (P : α → ℂ) (u v : ℂ) (i : α) := u*P i + v

omit [Fintype α] in
theorem inj_move (P : α → ℂ) (hi : Injective P) {u : ℂ} (hu : Complex.normSq u=1) (v : ℂ) :
    Injective (move P u v) := by
  have h : u≠0 := by intro h; simp [h] at hu
  intro i j e
  exact hi (mul_left_cancel₀ h (add_right_cancel e))

theorem count_move (P : α → ℂ) {u : ℂ} (hu : Complex.normSq u=1) (v : ℂ) (s : ℝ) :
    count (move P u v) s = count P s := by
  have e (i j : α) : d (move P u v i) (move P u v j) = d (P i) (P j) := by
    unfold d move
    rw [add_sub_add_right_eq_sub,←mul_sub,Complex.normSq_mul,hu,one_mul]
  simp only [count,mark,e]

def cross (P : α → ℂ) (Q : β → ℂ) (s : ℝ) : ℝ := ∑ i, ∑ j, mark s (P i) (Q j)

theorem count_add (P : α → ℂ) (Q : β → ℂ) (s : ℝ) :
    count (Sum.elim P Q) s = count P s + count Q s + cross P Q s := by
  have hh : (∑ j, ∑ i, mark s (Q j) (P i)) = ∑ i, ∑ j, mark s (P i) (Q j) := by
    rw [Finset.sum_comm]
    simp only [sym s (Q _) (P _)]
  simp only [count,cross,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_add_distrib,hh]
  ring

theorem cross_bounds (P : α → ℂ) (Q : β → ℂ)
    (h : Injective (fun a:α×β => d (P a.1) (Q a.2))) (s : ℝ) :
    0 ≤ cross P Q s ∧ cross P Q s ≤ 1 := by
  have hh : cross P Q s =
      (((Finset.univ : Finset (α×β)).filter fun a => d (P a.1) (Q a.2)=s).card : ℝ) := by
    rw [←Finset.sum_boole,Fintype.sum_prod_type]
    rfl
  rw [hh]
  constructor
  · positivity
  · norm_cast
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact h (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2.symm))

def prior (P : α → ℂ) : Finset ℝ :=
  insert 0 ((Finset.univ : Finset (α×α)).image fun a => d (P a.1) (P a.2))

theorem count_empty (P : α → ℂ) {s : ℝ} (hn : s ∉ prior P) : count P s = 0 := by
  have hh (i j : α) : d (P i) (P j) ≠ s := by
    intro h
    exact hn (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,h⟩))
  simp [count,mark,hh]

theorem cross_empty (P : α → ℂ) (Q : β → ℂ)
    (h : ∀ a:α×β, d (P a.1) (Q a.2) ∉ prior P)
    {s : ℝ} (hs : s ∈ prior P) : cross P Q s = 0 := by
  have hh (i : α) (j : β) : d (P i) (Q j) ≠ s := fun h' => h (i,j) (h'.symm ▸ hs)
  simp [cross,mark,hh]
end
end P959Geo




namespace P959Geo
open Function P959Landing P959Endpoint
noncomputable section
open scoped Classical
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Insert one more configured copy, avoiding all earlier distances. At any
positive squared distance s, we gain precisely the within-copy contribution
and at most one extra incidence. An extra incidence forces the old count
to vanish, so the error budget of one never accumulates. -/
theorem extend (P : α → ℂ) (Q : β → ℂ) (hp : Injective P) (hq : Injective Q)
    (M : ℝ → ℝ) (hm : ∀ s, 0 < s → 0 ≤ M s)
    (he : ∀ s, 0 < s → M s ≤ count P s ∧ count P s ≤ M s + 1) :
    ∃ T : (α ⊕ β) → ℂ, Injective T ∧
      ∀ s, 0 < s → M s + count Q s ≤ count T s ∧ count T s ≤ M s + count Q s + 1 := by
  obtain ⟨u,v,hu,hc,ha⟩ := P959Rigid.one_extension P Q hp hq (prior P)
  let R := move Q u v
  have hc' : Injective (fun a : α×β => d (P a.1) (R a.2)) := hc
  have ha' : ∀ a : α×β, d (P a.1) (R a.2) ∉ prior P := ha
  have hj : Injective (Sum.elim P R) := by
    apply Sum.elim_injective.mpr
    refine ⟨hp,inj_move Q hq hu v,?_⟩
    intro i j h
    apply ha' (i,j)
    change d (P i) (R j) ∈ prior P
    rw [h,d,sub_self, map_zero]
    exact Finset.mem_insert_self ..
  refine ⟨Sum.elim P R, hj, ?_⟩
  intro s hs
  have hh : count R s = count Q s := count_move Q hu v s
  obtain ⟨hl,hr⟩ := he s hs
  obtain ⟨hlc,hrc⟩ := cross_bounds P R hc' s
  rw [count_add,hh]
  constructor
  · linarith only [hl,hlc]
  · by_cases h : s ∈ prior P
    · rw [cross_empty P R ha' h]
      linarith only [hr]
    · rw [count_empty P h]
      linarith only [hrc,hm s hs]

end
end P959Geo

namespace P959Geo
open Function P959Endpoint
noncomputable section
open scoped Classical
variable {ι : Type*} {B : ι → Type*} [∀ i, Fintype (B i)]

/-- Combine arbitrarily many possibly different finite point configurations.
The additive error is at most one for every positive squared distance, not
one per copy. The original sets may have different sizes and can be empty. -/
theorem assemble (I : Finset ι) (P : ∀ i : ι, B i → ℂ) (hp : ∀ i, Injective (P i)) :
    ∃ T : Fin (∑ i ∈ I, Fintype.card (B i)) → ℂ, Injective T ∧
      ∀ s : ℝ, 0<s → (∑ i ∈ I, count (P i) s) ≤ count T s ∧
        count T s ≤ (∑ i ∈ I, count (P i) s) + 1 := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0,fun i _ _ => Fin.elim0 i,fun _ hs => by simp [count,mark,d,hs.ne]⟩
  | @insert i I h ih =>
    obtain ⟨A,hA,ha⟩ := ih
    have hm (s : ℝ) (_ : 0<s) : 0 ≤ ∑ j ∈ I, count (P j) s :=
      Finset.sum_nonneg fun j _ => count_nonneg _ _
    obtain ⟨T,hT,ht⟩ := extend A (P i) hA (hp i) _ hm ha
    let e : Fin (∑ j ∈ insert i I, Fintype.card (B j)) ≃
        Fin (∑ j ∈ I, Fintype.card (B j)) ⊕ B i :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_sum,Fintype.card_fin,Finset.sum_insert h,add_comm])).symm
    refine ⟨T ∘ e,hT.comp e.injective,fun s hs => ?_⟩
    rw [count_equiv,Finset.sum_insert h,add_comm (count (P i) s)]
    exact ht s hs

theorem assemble_freq (I : Finset ι) (P : ∀ i : ι, B i → ℂ) (hp : ∀ i, Injective (P i)) :
    ∃ T : Fin (∑ i ∈ I, Fintype.card (B i)) → ℝ × ℝ, Injective T ∧
      ∀ s : ℝ, 0<s → (∑ i ∈ I, count (P i) s) ≤ freq T s ∧
        freq T s ≤ (∑ i ∈ I, count (P i) s) + 1 := by
  obtain ⟨T,hT,ht⟩ := assemble I P hp
  refine ⟨xy ∘ T,inj_xy.comp hT,fun s hs => ?_⟩
  rw [freq_count T hs]
  exact ht s hs
end
end P959Geo

namespace P959Geo
open Function
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α]

def inside (P : α → ℂ) (q : α → Bool) (s : ℝ) : ℝ :=
  (∑ i, ∑ j, if q i = q j then mark s (P i) (P j) else 0)/2

def group (P : α → ℂ) (q : α → Bool) (b : Bool) (i : {x // q x = b}) : ℂ := P i.val

theorem inside_count (P : α → ℂ) (q : α → Bool) (s : ℝ) :
    ∑ b, count (group P q b) s = inside P q s := by
  unfold inside count
  rw [← Finset.sum_div]
  congr 1
  rw [← Fintype.sum_fiberwise q (fun i => ∑ j, if q i = q j then mark s (P i) (P j) else 0)]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro i _
  rw [i.property,← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp [eq_comm]) (fun j => mark s (P i.val) (P j))).symm

theorem grouped (P : α → ℂ) (hp : Injective P) {W : ℕ} (q : Fin W → α → Bool) :
    ∃ T : Fin (Fintype.card α * W) → ℂ, Injective T ∧ ∀ s, 0<s →
      (∑ w, inside P (q w) s) ≤ count T s ∧ count T s ≤ (∑ w, inside P (q w) s)+1 := by
  let B (r : Fin W × Bool) := {i // q r.1 i = r.2}
  let G : ∀ r : Fin W × Bool, B r → ℂ := fun r => group P (q r.1) r.2
  have hi (r : Fin W × Bool) : Injective (G r) := hp.comp Subtype.val_injective
  have hc : (∑ r : Fin W × Bool, Fintype.card (B r)) = Fintype.card α * W := by
    have h1 (w : Fin W) : ∑ b, Fintype.card (B (w,b)) = Fintype.card α := by
      simpa [B] using (Fintype.sum_fiberwise (q w) (fun _ => (1:ℕ)))
    rw [Fintype.sum_prod_type]
    simp only [h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm W]
  have hs (s : ℝ) : (∑ r : Fin W × Bool, count (G r) s) = ∑ w, inside P (q w) s := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun w _ => inside_count P (q w) s
  rw [← hc]
  obtain ⟨T,hT,ht⟩ := assemble Finset.univ G hi
  refine ⟨T,hT,fun s h => ?_⟩
  rw [← hs]
  exact ht s h

end
end P959Geo
noncomputable section
open scoped BigOperators Classical
open Finset
namespace P959Vote
abbrev Cube (α : Type*) := α → Bool
variable {α : Type*} [Fintype α] [DecidableEq α]

def bit (x : Cube α) (i : α) : ℝ := if x i then 1 else -1
def negAll (x : Cube α) : Cube α := fun i => !(x i)
def flip (i : α) (x : Cube α) : Cube α := fun j => if j = i then !(x j) else x j

omit [Fintype α] [DecidableEq α] in
@[simp] theorem bit_neg (x : Cube α) (i : α) : bit (negAll x) i = -bit x i := by
  cases h : x i <;> simp [h,bit,negAll]

omit [Fintype α] in
@[simp] theorem bit_flip_self (x : Cube α) (i : α) : bit (flip i x) i = -bit x i := by
  cases h : x i <;> simp [h,bit,flip]

omit [Fintype α] in
theorem bit_flip_other (x : Cube α) {i j : α} (h : j ≠ i) : bit (flip i x) j = bit x j := by
  simp [bit, flip, h]

omit [Fintype α] [DecidableEq α] in
@[simp] theorem bit_sq (x : Cube α) (i : α) : (bit x i)^2 = 1 := by
  unfold bit
  split <;> norm_num

theorem odd_zero {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (e : Ω → Ω)
    (he : Function.Involutive e) (hf : ∀ x, f (e x) = -f x) :
    (𝔼 x, f x) = 0 := by
  have h : (𝔼 x, f x) = 𝔼 x, -f x :=
    Fintype.expect_equiv he.toPerm _ _ (fun x => by change f x = -f (e x); rw [hf, neg_neg])
  rw [expect_neg_distrib] at h
  linarith

omit [Fintype α] in
theorem flip_inv (i : α) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flip,h]

omit [Fintype α] [DecidableEq α] in
theorem neg_inv : Function.Involutive (negAll (α:=α)) := by
  intro x
  funext j
  simp [negAll]

theorem bit_mean (i : α) : (𝔼 x : Cube α, bit x i) = 0 :=
  odd_zero _ negAll neg_inv (fun x => bit_neg x i)

theorem bit_pair {i j : α} (h : i ≠ j) : (𝔼 x : Cube α, bit x i * bit x j) = 0 := by
  apply odd_zero _ (flip j) (flip_inv j)
  intro x
  rw [bit_flip_other x h, bit_flip_self, mul_neg]

def Uses (s : Finset α) (f : Cube α → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def OddVote (f : Cube α → ℝ) : Prop := ∀ x, f (negAll x) = -f x

theorem odd_mean {f : Cube α → ℝ} (h : OddVote f) : (𝔼 x, f x) = 0 :=
  odd_zero _ negAll neg_inv h

theorem odd_pair {f : Cube α → ℝ} (h : OddVote f) (i j : α) :
    (𝔼 x, f x * bit x i * bit x j) = 0 := by
  apply odd_zero _ negAll neg_inv
  intro x
  rw [h x,bit_neg,bit_neg]
  ring

theorem uses_disjoint {s : Finset α} {f : Cube α → ℝ} (h : Uses s f)
    {i : α} (hi : i ∉ s) : (𝔼 x, f x * bit x i) = 0 := by
  apply odd_zero _ (flip i) (flip_inv i)
  intro x
  have he : f (flip i x) = f x := by
    apply h
    intro j hj
    have hn : j ≠ i := by rintro rfl; exact hi hj
    simp [flip,hn]
  rw [he, bit_flip_self, mul_neg]

def share (s : Finset α) (x y : Cube α) := ∏ i ∈ s, (1 + bit x i * bit y i)

theorem share_mean (s : Finset α) (x : Cube α) : (𝔼 y, share s x y) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [share]
  | @insert i s hi ih =>
    have h₀ : (𝔼 y : Cube α, (bit x i * bit y i) * share s x y) = 0 := by
      apply odd_zero _ (flip i) (flip_inv i)
      intro y
      have he : share s x (flip i y) = share s x y := by
        apply prod_congr rfl
        intro j hj
        have hn : j ≠ i := by rintro rfl; exact hi hj
        rw [bit_flip_other y hn]
      rw [he, bit_flip_self]
      ring
    have he (y : Cube α) : share (insert i s) x y =
        share s x y + (bit x i * bit y i) * share s x y := by
      simp [share, prod_insert hi, add_mul]
    simp_rw [he]
    rw [expect_add_distrib, ih, h₀, add_zero]

def mix (s : Finset α) (x y : Cube α) : Cube α := fun i => if i ∈ s then x i else y i
def mixPair (s : Finset α) (p : Cube α × Cube α) :=
  (mix s p.1 p.2, mix s p.2 p.1)

omit [Fintype α] in
theorem mix_inv (s : Finset α) : Function.Involutive (mixPair s) := by
  intro p
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [mixPair,mix,h]

/-- Averaging two independent cubes with the matching-bit kernel on the
overlap exactly reproduces the same-cube correlation. -/
theorem join_share {s t : Finset α} {f g : Cube α → ℝ} (hf : Uses s f) (hg : Uses t g) :
    (𝔼 x, f x * g x) = 𝔼 x, 𝔼 y, f x * g y * share (s ∩ t) x y := by
  let A (p : Cube α × Cube α) := f p.1 * g p.1 * share (s ∩ t) p.1 p.2
  let B (p : Cube α × Cube α) := f p.1 * g p.2 * share (s ∩ t) p.1 p.2
  have he : (𝔼 p, A p) = 𝔼 p, B p := by
    apply Fintype.expect_equiv (mix_inv s).toPerm
    rintro ⟨x,y⟩
    change f x * g x * share (s ∩ t) x y =
      f (mix s x y) * g (mix s y x) * share (s ∩ t) (mix s x y) (mix s y x)
    have hshare : share (s ∩ t) (mix s x y) (mix s y x) = share (s ∩ t) x y := by
      apply prod_congr rfl
      intro i hi
      simp [bit, mix, (mem_inter.mp hi).1]
    rw [hshare]
    by_cases hxy : ∀ i ∈ s ∩ t, x i = y i
    · have h₁ : f (mix s x y) = f x := hf _ _ (fun i hi => by simp [mix,hi])
      have h₂ : g (mix s y x) = g x := by
        apply hg
        intro i hi
        by_cases h : i ∈ s
        · simp [mix,h,hxy i (mem_inter.mpr ⟨h,hi⟩)]
        · simp [mix,h]
      rw [h₁,h₂]
    · push Not at hxy
      obtain ⟨i,hi,hne⟩ := hxy
      have hz : share (s ∩ t) x y = 0 := by
        apply prod_eq_zero hi
        unfold bit
        cases hx : x i <;> cases hy : y i <;> simp_all
      rw [hz, mul_zero, mul_zero]
  rw [← univ_product_univ, expect_product, expect_product] at he
  have h₁ (x : Cube α) : (𝔼 y, A (x,y)) = f x * g x := by
    change (𝔼 y, f x * g x * share (s ∩ t) x y) = _
    rw [← mul_expect, share_mean, mul_one]
  simp_rw [h₁] at he
  exact he

/-- For odd responses reading at most two common inputs, only their
linear Walsh coefficients on those common inputs can contribute. -/
theorem two_shared {s t : Finset α} {f g : Cube α → ℝ}
    (hf : Uses s f) (hg : Uses t g) (hf' : OddVote f)
    (hc : (s ∩ t).card ≤ 2) :
    (𝔼 x, f x * g x) = ∑ i ∈ s ∩ t, (𝔼 x, f x * bit x i) * (𝔼 x, g x * bit x i) := by
  rw [join_share hf hg]
  generalize hst : s ∩ t = u at *
  clear hst
  have h0 := odd_mean hf'
  have hu : u.card = 0 ∨ u.card = 1 ∨ u.card = 2 := by omega
  rcases hu with hu|hu|hu
  · have he := card_eq_zero.mp hu
    subst u
    simp only [share, prod_empty, mul_one, sum_empty]
    rw [← Fintype.expect_mul_expect, h0, zero_mul]
  · obtain ⟨i,hi⟩ := card_eq_one.mp hu
    subst u
    have ex (x y : Cube α) : f x * g y * share {i} x y =
        f x * g y + (f x * bit x i) * (g y * bit y i) := by
      simp only [share, prod_singleton]
      ring
    simp_rw [ex, expect_add_distrib]
    rw [← Fintype.expect_mul_expect f g, h0, zero_mul, zero_add,
      ← Fintype.expect_mul_expect (fun x => f x * bit x i) (fun x => g x * bit x i),
      sum_singleton]
  · obtain ⟨i,j,hij,hi⟩ := card_eq_two.mp hu
    subst u
    have ex (x y : Cube α) : f x * g y * share {i,j} x y =
        f x * g y + (f x * bit x i) * (g y * bit y i) +
        (f x * bit x j) * (g y * bit y j) +
        (f x * bit x i * bit x j) * (g y * bit y i * bit y j) := by
      simp only [share, prod_pair hij]
      ring
    simp_rw [ex, expect_add_distrib]
    rw [← Fintype.expect_mul_expect f g, h0, zero_mul, zero_add,
      ← Fintype.expect_mul_expect (fun x => f x * bit x i) (fun x => g x * bit x i),
      ← Fintype.expect_mul_expect (fun x => f x * bit x j) (fun x => g x * bit x j),
      ← Fintype.expect_mul_expect (fun x => f x * bit x i * bit x j)
        (fun x => g x * bit x i * bit x j), odd_pair hf' i j,
      zero_mul, add_zero, sum_pair hij]

end P959Vote

end
noncomputable section
open scoped BigOperators Classical
open Finset
namespace P959Vote
variable {α : Type*} [Fintype α] [DecidableEq α]

def score (s : Finset α) (x : Cube α) : ℝ := ∑ i ∈ s, bit x i
def maj (s : Finset α) (x : Cube α) : ℝ := if 0 < score s x then 1 else -1
def coef (s : Finset α) (i : α) := 𝔼 x, maj s x * bit x i

omit [Fintype α] [DecidableEq α] in
theorem score_uses (s : Finset α) : Uses s (score s) := by
  intro x y h
  apply sum_congr rfl
  intro i hi
  simp only [bit, h i hi]

omit [Fintype α] [DecidableEq α] in
theorem maj_uses (s : Finset α) : Uses s (maj s) := by
  intro x y h
  simp only [maj, score_uses s x y h]

omit [Fintype α] [DecidableEq α] in
theorem score_ne {s : Finset α} (h : Odd s.card) (x : Cube α) : score s x ≠ 0 := by
  have he : score s x = 2 * ((s.filter fun i => x i = true).card : ℝ) - (s.card : ℝ) := by
    calc
      _ = ∑ i ∈ s, (2 * (if x i = true then (1:ℝ) else 0) - 1) := by
        apply sum_congr rfl
        intro i _
        unfold bit
        split <;> norm_num
      _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp
  rw [he, ne_eq, sub_eq_zero]
  intro he'
  have hn : 2 * (s.filter fun i => x i = true).card = s.card := by exact_mod_cast he'
  obtain ⟨k,hk⟩ := h
  omega

omit [Fintype α] [DecidableEq α] in
theorem odd_maj {s : Finset α} (h : Odd s.card) : OddVote (maj s) := by
  intro x
  have he : score s (negAll x) = -score s x := by simp [score]
  have hn := score_ne h x
  unfold maj
  rw [he]
  rcases lt_or_gt_of_ne hn with ht|ht
  · rw [ite_eq_left (neg_pos.mpr ht), ite_eq_right (not_lt.mpr ht.le), neg_neg]
  · rw [ite_eq_right (not_lt.mpr (neg_nonpos.mpr ht.le)), ite_eq_left ht]

theorem score_moments (s : Finset α) :
    (𝔼 x, (score s x)^2) = (s.card : ℝ) ∧
    (𝔼 x, (score s x)^4) = 3 * (s.card : ℝ)^2 - 2 * (s.card : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [score]
  | @insert i s hi ih =>
    have h₁ := uses_disjoint (score_uses s) hi
    have h₃ : (𝔼 x, (score s x)^3 * bit x i) = 0 := by
      apply uses_disjoint (s:=s) (f:=fun x => (score s x)^3) _ hi
      intro x y h
      exact congrArg (fun z : ℝ => z^3) (score_uses s x y h)
    have h₂ (x : Cube α) : (score (insert i s) x)^2 =
        (score s x)^2 + 1 + 2 * (score s x * bit x i) := by
      have he : score (insert i s) x = bit x i + score s x := sum_insert hi
      rw [he, add_sq, bit_sq]
      ring
    have h₄ (x : Cube α) : (score (insert i s) x)^4 =
        (score s x)^4 + 1 + 6 * (score s x)^2 + 4 * ((score s x)^3 * bit x i) +
        4 * (score s x * bit x i) := by
      have he : score (insert i s) x = bit x i + score s x := sum_insert hi
      rw [he]
      have hb := bit_sq x i
      linear_combination ((bit x i)^2 + 1 + 4 * score s x * bit x i + 6 * (score s x)^2) * hb
    constructor
    · simp only [h₂, expect_add_distrib, ← mul_expect, Fintype.expect_const, h₁,
        ih.1, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [h₄, expect_add_distrib, ← mul_expect, Fintype.expect_const, h₁,h₃,
        ih.1, ih.2, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      ring

omit [Fintype α] [DecidableEq α] in
theorem abs_lower (z r : ℝ) (hr : 0 ≤ r) :
    12 * r^2 * z^2 - z^4 ≤ 16 * r^3 * |z| := by
  have he : 16 * r^3 * |z| - (12 * r^2 * z^2 - z^4) =
      |z| * (|z| - 2*r)^2 * (|z| + 4*r) := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_nonpos h]; ring
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem score_abs (s : Finset α) (hs : 0 < s.card) :
    Real.sqrt (s.card : ℝ) / 2 ≤ (𝔼 x, |score s x|) ∧
    (𝔼 x, |score s x|) ≤ Real.sqrt (s.card : ℝ) := by
  let r := Real.sqrt (s.card : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr₂ : r^2 = (s.card : ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨h₂,h₄⟩ := score_moments s
  constructor
  · have he := expect_le_expect (s:=univ)
        (f:=fun x => 12 * r^2 * (score s x)^2 - (score s x)^4)
        (g:=fun x => 16 * r^3 * |score s x|)
        (fun x _ => abs_lower (score s x) r hr.le)
    rw [expect_sub_distrib, ← mul_expect, ← mul_expect, h₂, h₄, ← hr₂] at he
    apply (mul_le_mul_iff_right₀ (show 0 < 16*r^3 by positivity)).mp
    change 16 * r^3 * (r / 2) ≤ _
    nlinarith only [he, sq_nonneg r, sq_nonneg (r^2)]
  · have he := expect_mul_sq_le_sq_mul_sq univ (fun x => |score s x|) (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, sq_abs, Fintype.expect_const, h₂] at he
    exact Real.le_sqrt_of_sq_le he

theorem coef_same {s : Finset α} {i j : α} (hi : i ∈ s) (hj : j ∈ s) :
    coef s i = coef s j := by
  let e : α ≃ α := Equiv.swap i j
  have hem (a : α) : a ∈ s ↔ e a ∈ s := by
    by_cases h : a = i
    · simp [e,h,hi,hj]
    by_cases h' : a = j
    · simp [e,h',hi,hj]
    rw [show e a = a from Equiv.swap_apply_of_ne_of_ne h h']
  let u (x : Cube α) := x ∘ e
  have hu : Function.Involutive u := by
    intro x
    funext a
    simp [u,e]
  apply Fintype.expect_equiv hu.toPerm
  intro x
  change maj s x * bit x i = maj s (u x) * bit (u x) j
  have he : score s (u x) = score s x :=
    sum_equiv e hem (fun _ _ => rfl)
  simp only [maj,he]
  simp [bit,u,e]

theorem coef_total {s : Finset α} {i : α} (hi : i ∈ s) :
    (s.card : ℝ) * coef s i = 𝔼 x, |score s x| := by
  calc
    _ = ∑ j ∈ s, coef s j := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl (fun j hj => coef_same hi hj)
    _ = 𝔼 x, maj s x * score s x := by
      simp only [coef, score, mul_sum, expect_sum_comm]
    _ = _ := by
      apply expect_congr rfl
      intro x _
      unfold maj
      split
      · rename_i h; rw [abs_of_pos h, one_mul]
      · rename_i h; rw [abs_of_nonpos (not_lt.mp h), neg_one_mul]

theorem coef_bound {s : Finset α} {i : α} (hi : i ∈ s) :
    1/(2 * Real.sqrt (s.card : ℝ)) ≤ coef s i ∧
    coef s i ≤ 1 / Real.sqrt (s.card : ℝ) := by
  have hs := card_pos.mpr ⟨i,hi⟩
  have hr : 0 < Real.sqrt (s.card : ℝ) := by positivity
  obtain ⟨h₁,h₂⟩ := score_abs s hs
  rw [← coef_total hi] at h₁ h₂
  constructor
  · rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_one]
    have h := Real.sq_sqrt (show 0 ≤ (s.card : ℝ) by positivity)
    linear_combination 2*h₁ - 2 * coef s i * h
  · rw [le_div_iff₀ hr]
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_one]
    have h := Real.sq_sqrt (show 0 ≤ (s.card : ℝ) by positivity)
    linear_combination h₂ + coef s i * h

end P959Vote

end
noncomputable section
open scoped BigOperators Classical
open Finset
namespace P959Vote
variable {Ω κ : Type*} [Fintype Ω] [Nonempty Ω]

/-- A greedy exact second-moment estimate. No concentration theorem or
independence across different coordinates is required. -/
theorem panel (S : Finset κ) (F : Ω → κ → ℝ) (R : κ → ℝ)
    (hF : ∀ t ∈ S, ∀ x, 0 ≤ F x t ∧ F x t ≤ R t) (W : ℕ) :
    ∃ q : Fin W → Ω, (∑ t ∈ S, ((∑ w, F (q w) t) - W * (𝔼 x, F x t))^2)
        ≤ W * ∑ t ∈ S, (R t)^2 := by
  induction W with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ W ih =>
    obtain ⟨q,hq⟩ := ih
    let μ (t : κ) := 𝔼 x, F x t
    let D (t : κ) := (∑ w, F (q w) t) - W * μ t
    let Z (x : Ω) (t : κ) := F x t - μ t
    have hdot : (𝔼 x, ∑ t ∈ S, D t * Z x t) ≤ 0 := by
      rw [expect_sum_comm]
      apply le_of_eq
      apply sum_eq_zero
      intro t _
      rw [← mul_expect]
      simp only [Z, expect_sub_distrib, Fintype.expect_const, μ, sub_self, mul_zero]
    obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty hdot
    have hZ : ∑ t ∈ S, (Z x t)^2 ≤ ∑ t ∈ S, (R t)^2 := by
      apply sum_le_sum
      intro t ht
      have h₀ : 0 ≤ μ t := expect_nonneg (fun i _ => (hF t ht i).1)
      have h₁ : μ t ≤ R t := expect_le univ_nonempty (fun i _ => (hF t ht i).2)
      obtain ⟨hy,hy'⟩ := hF t ht x
      unfold Z
      exact sq_le_sq' (by linarith) (by linarith)
    refine ⟨Fin.cons x q, ?_⟩
    calc
      _ = (∑ t ∈ S, (D t)^2) + 2 * (∑ t ∈ S, D t * Z x t) +
          (∑ t ∈ S, (Z x t)^2) := by
            rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
            apply sum_congr rfl
            intro t _
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, D, Z, μ, Nat.cast_add, Nat.cast_one]
            ring
      _ ≤ _ := by
        change (∑ t ∈ S, (D t)^2) ≤ _ at hq
        push_cast
        linarith only [hq,hx,hZ]

/-- Uniform simultaneous control over all distances with nonzero support.
The parameter n is the vertex count, d the optimal pair density. -/
theorem panel_gap (S : Finset κ) (F : Ω → κ → ℝ) (R : κ → ℝ) (t₀ : κ)
    (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hF : ∀ t, ∀ x, 0 ≤ F x t ∧ F x t ≤ R t)
    (hout : ∀ t, t ∉ S → R t = 0)
    (hmax : ∀ t ∈ S, R t ≤ n*d) (hsum : ∑ t ∈ S, R t ≤ (n:ℝ)^2)
    (hgap : ∀ t, t ≠ t₀ → n * Real.sqrt d / 64 ≤ (𝔼 x, F x t₀) - (𝔼 x, F x t)) :
    ∃ q : Fin (65536*n) → Ω, ∀ t, t ≠ t₀ →
      (65536*n:ℝ) * n * Real.sqrt d / 128 ≤ (∑ w, F (q w) t₀) - (∑ w, F (q w) t) := by
  obtain ⟨q,hq⟩ := panel S F R (fun t _ => hF t) (65536*n)
  let W : ℝ := 65536*n
  have hW : 0 ≤ W := by unfold W; positivity
  have hR : ∑ t ∈ S, (R t)^2 ≤ (n*d) * (n:ℝ)^2 := by
    calc
      _ ≤ ∑ t ∈ S, (n*d) * R t := by
        apply sum_le_sum
        intro t ht
        let x : Ω := Classical.arbitrary Ω
        have h : 0 ≤ R t := (hF t x).1.trans (hF t x).2
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hmax t ht) h
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
  push_cast at hq
  have err (t : κ) :
      |(∑ w, F (q w) t) - W * (𝔼 x, F x t)| ≤ W * n * Real.sqrt d / 256 := by
    by_cases ht : t ∈ S
    · apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      calc
        _ ≤ ∑ s ∈ S, ((∑ w, F (q w) s) - W * (𝔼 x, F x s))^2 :=
          single_le_sum (fun _ _ => sq_nonneg _) ht
        _ ≤ W * ∑ s ∈ S, (R s)^2 := hq
        _ ≤ W * ((n*d) * (n:ℝ)^2) := mul_le_mul_of_nonneg_left hR hW
        _ = _ := by
          unfold W
          rw [div_pow, mul_pow, Real.sq_sqrt hd]
          ring
    · have hz (x : Ω) : F x t = 0 :=
        le_antisymm ((hF t x).2.trans_eq (hout t ht)) (hF t x).1
      simp only [hz, sum_const_zero, expect_const_zero, mul_zero, sub_self, abs_zero]
      positivity
  refine ⟨q, ?_⟩
  intro t ht
  have h₁ := (abs_le.mp (err t₀)).1
  have h₂ := (abs_le.mp (err t)).2
  have h₃ := mul_le_mul_of_nonneg_left (hgap t ht) hW
  change W * n * Real.sqrt d / 128 ≤ _
  linarith only [h₁,h₂,h₃]

end P959Vote

end
noncomputable section
open scoped BigOperators Classical
open Finset
namespace P959Vote
variable {α : Type*} [Fintype α] [DecidableEq α]

def cut (A : α → Finset α) (ω : Cube α × Cube α) (i : α) : Bool :=
  if ω.2 i then ω.1 i else decide (0 < score (A i) ω.1)

omit [Fintype α] [DecidableEq α] in
theorem cut_bit (A : α → Finset α) (x y : Cube α) (i : α) :
    bit (cut A (x,y)) i =
      ((bit x i + maj (A i) x) + (bit x i - maj (A i) x) * bit y i) / 2 := by
  cases h : y i <;> simp [cut,bit,h,maj]
  split_ifs <;> norm_num

omit [Fintype α] [DecidableEq α] in
theorem same_bit (x : Cube α) (i j : α) :
    (if x i = x j then (1:ℝ) else 0) = (1 + bit x i * bit x j)/2 := by
  cases h : x i <;> cases h' : x j <;> norm_num [bit,h,h']

theorem coins {i j : α} (hij : i ≠ j) (a b c e : ℝ) :
    (𝔼 y : Cube α, ((a + b * bit y i)/2) * ((c + e * bit y j)/2)) = a*c/4 := by
  have he (y : Cube α) : ((a + b * bit y i)/2) * ((c + e * bit y j)/2) =
      a*c/4 + (b*c/4) * bit y i + (a*e/4) * bit y j +
        (b*e/4) * (bit y i * bit y j) := by ring
  simp only [he, expect_add_distrib, ← mul_expect, bit_mean, bit_pair hij,
    Fintype.expect_const, mul_zero, add_zero]

def both (s t : Finset α) := ∑ l ∈ s ∩ t, coef s l * coef t l

theorem vote_corr (A : α → Finset α) {i j : α} (hij : i ≠ j)
    (hi : Odd (A i).card) (hh : ((A i) ∩ (A j)).card ≤ 2) :
    (𝔼 ω, bit (cut A ω) i * bit (cut A ω) j) =
      (coef (A i) j + coef (A j) i + both (A i) (A j)) / 4 := by
  have herm (x : Cube α) :
      (𝔼 y, bit (cut A (x,y)) i * bit (cut A (x,y)) j) =
        (bit x i * bit x j + maj (A i) x * bit x j +
          maj (A j) x * bit x i + maj (A i) x * maj (A j) x)/4 := by
    simp_rw [cut_bit]
    rw [coins hij]
    ring
  have hab := two_shared (maj_uses (A i)) (maj_uses (A j)) (odd_maj hi) hh
  rw [← univ_product_univ, expect_product]
  simp_rw [herm]
  rw [← expect_div, expect_add_distrib, expect_add_distrib, expect_add_distrib,
    bit_pair hij, zero_add,hab]
  rfl

def prob (A : α → Finset α) (i j : α) :=
  𝔼 ω, if cut A ω i = cut A ω j then (1:ℝ) else 0

theorem same_prob (A : α → Finset α) {i j : α} (hij : i ≠ j)
    (hi : Odd (A i).card) (hh : ((A i) ∩ (A j)).card ≤ 2) :
    prob A i j = 1/2 + (coef (A i) j + coef (A j) i + both (A i) (A j)) / 8 := by
  unfold prob
  simp_rw [same_bit]
  rw [← expect_div, expect_add_distrib, Fintype.expect_const, vote_corr A hij hi hh]
  ring

theorem coef_nn (s : Finset α) (i : α) : 0 ≤ coef s i := by
  by_cases hi : i ∈ s
  · exact le_trans (by positivity) (coef_bound hi).1
  · exact le_of_eq (uses_disjoint (maj_uses s) hi).symm

theorem both_nn (s t : Finset α) : 0 ≤ both s t :=
  sum_nonneg fun l _ => mul_nonneg (coef_nn _ l) (coef_nn _ l)

theorem both_upper {s t : Finset α} {m : ℕ} (hs : s.card = m)
    (ht : t.card = m) (hh : (s ∩ t).card ≤ 2) :
    both s t ≤ 2 / (m : ℝ) := by
  calc
    _ ≤ ∑ _l ∈ s ∩ t, (1 / (m : ℝ)) := by
      apply sum_le_sum
      intro l hl
      obtain ⟨hl₁,hl₂⟩ := mem_inter.mp hl
      have h₁ := (coef_bound hl₁).2
      have h₂ := (coef_bound hl₂).2
      rw [hs] at h₁
      rw [ht] at h₂
      have he := mul_le_mul h₁ h₂ (coef_nn _ _) (by positivity)
      rw [← sq, div_pow, Real.sq_sqrt (by positivity), one_pow] at he
      exact he
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem same_lower (A : α → Finset α) {i j : α} {m : ℕ}
    (hij : i ≠ j) (hi : Odd (A i).card) (hm : (A i).card = m)
    (hh : ((A i) ∩ (A j)).card ≤ 2) :
    1/2 + (if j ∈ A i then 1/(16 * Real.sqrt (m:ℝ)) else 0) ≤ prob A i j := by
  rw [same_prob A hij hi hh]
  have h₀ := coef_nn (A i) j
  have h₁ := coef_nn (A j) i
  have h₂ := both_nn (A i) (A j)
  split
  · rename_i hj
    have hc := (coef_bound hj).1
    rw [hm] at hc
    rw [show 1/(16 * Real.sqrt (m:ℝ)) = 1/(2 * Real.sqrt (m:ℝ))/8 by ring]
    linarith
  · linarith

theorem other_upper (A : α → Finset α) {i j : α} {m : ℕ}
    (hij : i ≠ j) (hi : Odd (A i).card) (hm : (A i).card = m) (hm' : (A j).card = m)
    (hh : ((A i) ∩ (A j)).card ≤ 2) (h₁ : j ∉ A i) (h₂ : i ∉ A j) :
    prob A i j ≤ 1/2 + 1/(4 * (m:ℝ)) := by
  rw [same_prob A hij hi hh]
  have he : coef (A i) j = 0 := uses_disjoint (maj_uses (A i)) h₁
  have he' : coef (A j) i = 0 := uses_disjoint (maj_uses (A j)) h₂
  have hb := both_upper hm hm' hh
  rw [show 1/(4 * (m:ℝ)) = (2/(m:ℝ))/8 by ring]
  linarith

end P959Vote

end

noncomputable section
open scoped BigOperators Classical
open Finset Function P959Geo
namespace P959Vote
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A row contains m distinct chosen neighbours. It need not be symmetric. -/
structure Fans (P : α → ℂ) (A : α → Finset α) (m : ℕ) : Prop where
  odd : Odd m
  size : ∀ i, (A i).card = m
  near : ∀ i j, j ∈ A i → d (P i) (P j) = 1
  few : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 2

theorem mean_inside (P : α → ℂ) (A : α → Finset α) (s : ℝ) :
    (𝔼 ω, inside P (cut A ω) s) = (∑ i, ∑ j, prob A i j * mark s (P i) (P j))/2 := by
  unfold inside
  rw [← expect_div, expect_sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro j _
  unfold prob
  rw [expect_mul]
  apply expect_congr rfl
  intro ω _
  split <;> simp

theorem target_mean (P : α → ℂ) (A : α → Finset α) {m : ℕ}
    (h : Fans P A m) (hm : 0 < m) :
    count P 1 / 2 + (Fintype.card α:ℝ) * Real.sqrt (m:ℝ) / 32 ≤
    𝔼 ω, inside P (cut A ω) 1 := by
  let c := 1 / (16 * Real.sqrt (m:ℝ))
  have hpos : 0 < Real.sqrt (m:ℝ) := by positivity
  have hc : (m:ℝ)*c = Real.sqrt (m:ℝ)/16 := by
    unfold c
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)]
  have row (i : α) :
      (∑ j, mark 1 (P i) (P j))/2 + Real.sqrt (m:ℝ)/16 ≤
      ∑ j, prob A i j * mark 1 (P i) (P j) := by
    have ht : (∑ j : α, if j ∈ A i then c else 0) = Real.sqrt (m:ℝ)/16 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, h.size, nsmul_eq_mul]
      exact hc
    rw [← ht, sum_div, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases he : d (P i) (P j) = 1
    · have hij : i ≠ j := by rintro rfl; simp [d] at he
      have ho : Odd (A i).card := by rw [h.size]; exact h.odd
      simpa only [mark, he, ite_true, mul_one, c] using
        same_lower A hij ho (h.size i) (h.few i j hij)
    · have hn : j ∉ A i := fun h' => he (h.near i j h')
      simp [mark,he,hn]
  rw [mean_inside]
  have he := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul] at he
  unfold count
  linarith only [he]

theorem other_mean (P : α → ℂ) (A : α → Finset α) {m : ℕ}
    (h : Fans P A m) (s : ℝ) (hs : 0 < s) (hs' : s ≠ 1) :
    (𝔼 ω, inside P (cut A ω) s) ≤ (1/2 + 1/(4*(m:ℝ))) * count P s := by
  rw [mean_inside, count, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases he : d (P i) (P j) = s
  · have hij : i ≠ j := by
      rintro rfl
      have hz : d (P i) (P i) = 0 := by simp [d]
      exact hs.ne (hz.symm.trans he)
    have h₁ : j ∉ A i := fun h' => hs' (he.symm.trans (h.near i j h'))
    have h₂ : i ∉ A j := fun h' => hs' (he.symm.trans ((d_comm _ _).trans (h.near j i h')))
    have ho : Odd (A i).card := by rw [h.size]; exact h.odd
    simpa only [mark,he,ite_true,mul_one] using
      other_upper A hij ho (h.size i) (h.size j) (h.few i j hij) h₁ h₂
  · simp [mark,he]

theorem numeric_gap {n ρ m : ℝ} (hn : 0 ≤ n) (hρ : 16384 ≤ ρ) (hm : ρ/2 ≤ m) :
    n * Real.sqrt ρ / 64 ≤ n*ρ/2 + n * Real.sqrt m /32 - (1/2+1/(4*m)) * (n*ρ) := by
  have hp : 0 < m := by linarith
  have hr : 96 ≤ Real.sqrt ρ := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hs : 2 * Real.sqrt ρ ≤ 3 * Real.sqrt m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ ρ),Real.sq_sqrt hp.le]
    linarith
  have he : 1/(4*m) * (n*ρ) ≤ n/2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hm hn]
  linarith only [he, mul_le_mul_of_nonneg_left hs hn, mul_le_mul_of_nonneg_left hr hn]

theorem vote_gap (P : α → ℂ) (A : α → Finset α) {m : ℕ} {ρ : ℝ}
    (h : Fans P A m) (hρ : 16384 ≤ ρ) (hm : ρ/2 ≤ m)
    (h₁ : count P 1 = Fintype.card α * ρ)
    (hmax : ∀ s, 0 < s → count P s ≤ Fintype.card α * ρ)
    (s : ℝ) (hs : 0 < s) (hs' : s ≠ 1) :
    Fintype.card α * Real.sqrt ρ / 64 ≤
      (𝔼 ω, inside P (cut A ω) 1) - (𝔼 ω, inside P (cut A ω) s) := by
  have hp : 0 < m := by exact_mod_cast (by linarith : 0 < (m:ℝ))
  have ht := target_mean P A h hp
  rw [h₁] at ht
  exact (numeric_gap (Nat.cast_nonneg _) hρ hm).trans
    (sub_le_sub ht ((other_mean P A h s hs hs').trans
      (mul_le_mul_of_nonneg_left (hmax s hs) (by positivity))))

omit [DecidableEq α] in
theorem inside_bounds (P : α → ℂ) (q : α → Bool) (s : ℝ) :
    0 ≤ inside P q s ∧ inside P q s ≤ count P s := by
  constructor
  · unfold inside mark
    positivity
  · unfold inside count
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    unfold mark
    split_ifs <;> norm_num

omit [DecidableEq α] in
theorem sum_count (P : α → ℂ) (S : Finset ℝ) :
    (∑ t ∈ S, count P t) ≤ (Fintype.card α : ℝ)^2 := by
  have h (i j : α) : (∑ t ∈ S, mark t (P i) (P j)) ≤ 1 := by
    simp only [mark,sum_ite_eq]
    split <;> norm_num
  unfold count
  rw [← sum_div,sum_comm]
  have hi (i : α) : (∑ t ∈ S, ∑ j, mark t (P i) (P j)) ≤ (Fintype.card α : ℝ) := by
    rw [sum_comm]
    simpa using sum_le_sum (s:=univ) (fun j _ => h i j)
  have ht := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  nlinarith only [ht, sq_nonneg (Fintype.card α : ℝ)]

theorem transfer (P : α → ℂ) (hp : Injective P) (A : α → Finset α) {m : ℕ} {ρ : ℝ}
    (h : Fans P A m) (hρ : 16384 ≤ ρ) (hm : ρ/2 ≤ m)
    (h₁ : count P 1 = Fintype.card α * ρ)
    (hmax : ∀ s, 0 < s → count P s ≤ Fintype.card α * ρ) :
    ∃ T : Fin (Fintype.card α * (65536*Fintype.card α)) → ℂ, Injective T ∧
      ∀ s, 0 < s → s ≠ 1 →
        (Fintype.card α:ℝ) * (65536*Fintype.card α) * Real.sqrt ρ /128 - 1 ≤
          count T 1 - count T s := by
  let R (s : ℝ) := if 0 < s then count P s else 0
  let F (ω : Cube α × Cube α) (s : ℝ) := if 0 < s then inside P (cut A ω) s else 0
  have hb (s : ℝ) (ω) : 0 ≤ F ω s ∧ F ω s ≤ R s := by
    unfold F R
    split
    · exact inside_bounds P _ _
    · simp
  have hout (s : ℝ) (hs : s ∉ prior P) : R s = 0 := by simp [R,count_empty P hs]
  have hmax' (s : ℝ) (_hs : s ∈ prior P) : R s ≤ Fintype.card α * ρ := by
    unfold R
    split
    · rename_i h'; exact hmax s h'
    · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hsum : ∑ s ∈ prior P, R s ≤ (Fintype.card α : ℝ)^2 := by
    apply le_trans _ (sum_count P (prior P))
    apply sum_le_sum
    intro s _
    unfold R
    split
    · exact le_rfl
    · exact count_nonneg P _
  have hv (s : ℝ) (hs : 0 < s) (hs' : s ≠ 1) :
      Fintype.card α * Real.sqrt ρ / 64 ≤ (𝔼 ω, F ω 1) - (𝔼 ω, F ω s) := by
    simpa [F,hs] using vote_gap P A h hρ hm h₁ hmax s hs hs'
  have hg (s : ℝ) (hs' : s ≠ 1) :
      Fintype.card α * Real.sqrt ρ / 64 ≤ (𝔼 ω, F ω 1) - (𝔼 ω, F ω s) := by
    by_cases hs : 0 < s
    · exact hv s hs hs'
    · apply le_trans (hv 2 (by norm_num) (by norm_num))
      apply sub_le_sub_left
      apply expect_le_expect
      intro ω _
      simpa only [F, ite_eq_right hs] using (hb 2 ω).1
  obtain ⟨q,hq⟩ := panel_gap (prior P) F R 1 (Fintype.card α) ρ
    (by linarith) hb hout hmax' hsum hg
  obtain ⟨T,hT,he⟩ := grouped P hp (fun i => cut A (q i))
  refine ⟨T,hT,?_⟩
  intro s hs hs'
  have hq' := hq s hs'
  simp only [F, ite_eq_left hs, ite_eq_left zero_lt_one] at hq'
  have hx := (he 1 zero_lt_one).1
  have hy := (he s hs).2
  linarith only [hq',hx,hy]

end P959Vote

end
noncomputable section
open scoped BigOperators ComplexConjugate Classical
open Finset Function P959Geo
namespace P959Vote

/-- Distinct unit-circle centres have at most two common neighbours.
An elementary quadratic identity suffices, with no analytic dependencies. -/
theorem two_circles {a b z w : ℂ} (hab : a ≠ b)
    (hz₁ : d a z = 1) (hz₂ : d b z = 1) (hw₁ : d a w = 1) (hw₂ : d b w = 1) :
    z = w ∨ z = a+b-w := by
  have prod (v : ℂ) (hv₁ : d a v = 1) (hv₂ : d b v = 1) :
      (a-v)*(b-v)*(conj a - conj b) = b-a := by
    have h₁ : (a-v) * (conj a - conj v) = 1 := by
      rw [← map_sub,Complex.mul_conj]
      exact_mod_cast hv₁
    have h₂ : (b-v) * (conj b - conj v) = 1 := by
      rw [← map_sub,Complex.mul_conj]
      exact_mod_cast hv₂
    linear_combination (b-v)*h₁ - (a-v)*h₂
  have hn : conj a - conj b ≠ 0 := sub_ne_zero.mpr (fun h => hab (by
    simpa using congrArg (fun u : ℂ => conj u) h))
  have he : (a-z)*(b-z) = (a-w)*(b-w) :=
    mul_right_cancel₀ hn ((prod z hz₁ hz₂).trans (prod w hw₁ hw₂).symm)
  have hf : (z-w) * (z - (a+b-w)) = 0 := by linear_combination he
  simpa only [mul_eq_zero,sub_eq_zero] using hf

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem common_bound (P : α → ℂ) (hp : Injective P) (A : α → Finset α)
    (hedge : ∀ i j, j ∈ A i → d (P i) (P j) = 1) (i j : α) (hij : i ≠ j) :
    (A i ∩ A j).card ≤ 2 := by
  rcases (A i ∩ A j).eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
  obtain ⟨hw₁,hw₂⟩ := mem_inter.mp hw
  have hsub : (A i ∩ A j).image P ⊆ {P w, P i + P j - P w} := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨hk₁,hk₂⟩ := mem_inter.mp hk
    simpa only [mem_insert,mem_singleton] using
      two_circles (hp.ne hij) (hedge i k hk₁) (hedge j k hk₂)
        (hedge i w hw₁) (hedge j w hw₂)
  rw [← card_image_of_injective _ hp]
  exact (card_le_card hsub).trans card_le_two

def block (P : α → ℂ) (S : Finset α) (s : ℝ) :=
  (∑ i ∈ S, ∑ j ∈ S, mark s (P i) (P j))/2

omit [Fintype α] [DecidableEq α] in
theorem block_subtype (P : α → ℂ) (S : Finset α) (s : ℝ) :
    block P S s = count (fun i : S => P i) s := by
  unfold block count
  congr 1
  rw [sum_subtype S (p:=fun i => i ∈ S) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  exact sum_subtype S (p:=fun j => j ∈ S) (fun _ => Iff.rfl) _

omit [Fintype α] in
theorem delete_vertex (P : α → ℂ) (S : Finset α) (s : ℝ) (hs : 0 < s)
    {i : α} (hi : i ∈ S) :
    block P (S.erase i) s + (∑ j ∈ S, mark s (P i) (P j)) = block P S s := by
  let e (j k : α) := mark s (P j) (P k)
  have self : e i i = 0 := by simp [e,mark,d,hs.ne]
  have h₁ := sum_erase_add S (fun j => ∑ k ∈ S, e j k) hi
  have h₂ : (∑ j ∈ S.erase i, ∑ k ∈ S, e j k) =
      (∑ j ∈ S.erase i, ∑ k ∈ S.erase i, e j k) + (∑ j ∈ S.erase i, e i j) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have he : e i j = e j i := P959Geo.sym s _ _
    rw [he]
    exact (sum_erase_add S (e j) hi).symm
  have h₃ := sum_erase_add S (e i) hi
  rw [self,add_zero] at h₃
  unfold block
  unfold e at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

set_option maxHeartbeats 1200000 in
/-- A maximizer of pairs per point has minimum degree at least its pair
density, even if the original graph has highly skewed vertex degrees. -/
theorem densest (P : α → ℂ) (hp : Injective P)
    (hbase : 16384 ≤ count P 1 / (Fintype.card α:ℝ)) :
    ∃ (S : Finset α) (Q : S → ℂ) (ρ : ℝ),
      Injective Q ∧ count P 1 / (Fintype.card α:ℝ) ≤ ρ ∧
      count Q 1 = (Fintype.card S:ℝ)*ρ ∧
      (∀ s, 0 < s → count Q s ≤ (Fintype.card S:ℝ)*ρ) ∧
      (∀ i : S, ρ ≤ ∑ j : S, mark 1 (Q i) (Q j)) ∧
      ρ ≤ (Fintype.card S:ℝ) := by
  let U : Finset (Finset α × ℝ) :=
    (univ : Finset α).powerset ×ˢ insert 1 ((prior P).filter (fun t => 0 < t))
  let f (a : Finset α × ℝ) := block P a.1 a.2 / (a.1.card : ℝ)
  have hu : ((univ:Finset α), (1:ℝ)) ∈ U := by simp [U]
  obtain ⟨⟨S,t⟩,hst,hmax⟩ := U.exists_max_image f ⟨_,hu⟩
  let ρ := f (S,t)
  have hl : count P 1 / (Fintype.card α : ℝ) ≤ ρ := by
    have hx : block P univ 1 / ((univ:Finset α).card : ℝ) ≤ ρ := hmax ((univ:Finset α),1) hu
    rw [card_univ] at hx
    exact hx
  have hρ : 0 < ρ := by linarith
  have ht : 0 < t := by
    rcases mem_insert.mp (mem_product.mp hst).2 with h|h
    · change t = 1 at h; rw [h]; norm_num
    · exact (mem_filter.mp h).2
  have hn : 0 < S.card := by
    by_contra! hz
    have h0 := Nat.eq_zero_of_le_zero hz
    have : ρ = 0 := by simp [ρ,f,h0]
    linarith
  have hs : block P S t = (S.card:ℝ)*ρ := by
    have h : 0 < (S.card:ℝ) := by positivity
    change _ = (S.card:ℝ)*(block P S t / (S.card:ℝ))
    field_simp
  have ub (B : Finset α) (s : ℝ) (hs' : 0 < s) : block P B s ≤ (B.card:ℝ)*ρ := by
    rcases B.eq_empty_or_nonempty with hB|hB
    · simp [hB,block]
    by_cases h : s ∈ prior P
    · have hu' : (B,s) ∈ U := by simp [U,h,hs']
      have he : block P B s / (B.card:ℝ) ≤ ρ := hmax (B,s) hu'
      have hb : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
      rw [mul_comm]
      exact (div_le_iff₀ hb).mp he
    · have he (i j : α) : d (P i) (P j) ≠ s := by
        intro h'
        exact h (mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_univ _,h'⟩))
      have hz : block P B s = 0 := by simp [block,mark,he]
      rw [hz]
      exact mul_nonneg (Nat.cast_nonneg B.card) hρ.le
  let B : S → ℂ := fun i => P i
  let Q := scale B t
  have hB : Injective B := hp.comp Subtype.val_injective
  have hQ := inj_scale B hB t ht
  have hcount (s : ℝ) : count Q s = block P S (s*t) :=
    (count_scale B t ht s).trans (block_subtype P S (s*t)).symm
  have hmin (i : S) : ρ ≤ ∑ j : S, mark 1 (Q i) (Q j) := by
    have hd := delete_vertex P S t ht i.property
    have he := ub (S.erase i.val) t ht
    rw [card_erase_of_mem i.property, Nat.cast_sub (show 1 ≤ S.card from hn),
      Nat.cast_one] at he
    have hm (j : S) : mark 1 (Q i) (Q j) = mark t (P i.val) (P j.val) := by
      have he' : d (Q i) (Q j) = d (P i.val) (P j.val)/t := by
        unfold Q B
        rw [d,d,scale,scale,←sub_div,Complex.normSq_div,Complex.normSq_ofReal,←pow_two,
          Real.sq_sqrt ht.le]
      simp [mark, he',div_eq_iff ht.ne']
    simp_rw [hm]
    rw [← sum_subtype S (p:=fun j => j ∈ S) (fun _ => Iff.rfl)
        (fun j => mark t (P i.val) (P j))]
    linarith only [hd,he,hs]
  refine ⟨S,Q,ρ,hQ,hl,?_,?_,hmin,?_⟩
  · rw [hcount,one_mul,hs,Fintype.card_coe]
  · intro s h
    rw [hcount,Fintype.card_coe]
    exact ub S _ (mul_pos h ht)
  · obtain ⟨i,hi⟩ := card_pos.mp hn
    apply le_trans (hmin ⟨i,hi⟩)
    simpa using (sum_le_sum (s:=univ) (fun j _ =>
      show mark 1 (Q ⟨i,hi⟩) (Q j) ≤ 1 by unfold mark; split <;> norm_num))

theorem choose_odd {ρ : ℝ} (hρ : 16384 ≤ ρ) :
    ∃ m : ℕ, Odd m ∧ ρ/2 ≤ m ∧ (m:ℝ) ≤ ρ := by
  let k := ⌊ρ/2⌋₊
  have hk : (k:ℝ) ≤ ρ/2 := Nat.floor_le (by linarith)
  have hk' : ρ/2 < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : 1 ≤ k := by exact_mod_cast (by linarith : (1:ℝ) ≤ k)
  refine ⟨2*k-1,⟨k-1,by omega⟩,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ 2*k)]
  push_cast
  constructor <;> linarith

omit [DecidableEq α] in
theorem choose_rows (P : α → ℂ) {m : ℕ} {ρ : ℝ} (hm : (m:ℝ) ≤ ρ)
    (hmin : ∀ i, ρ ≤ ∑ j, mark 1 (P i) (P j)) :
    ∃ A : α → Finset α, (∀ i, (A i).card = m) ∧
      (∀ i j, j ∈ A i → d (P i) (P j) = 1) := by
  have h (i : α) : ∃ s : Finset α, s ⊆ univ.filter (fun j => d (P i) (P j) = 1) ∧
      s.card = m := by
    apply exists_subset_card_eq
    have he := hm.trans (hmin i)
    simp only [mark,sum_boole] at he
    exact_mod_cast he
  choose A hA hA' using h
  exact ⟨A,hA',fun i j hj => (mem_filter.mp (hA i hj)).2⟩

end P959Vote

end
noncomputable section
open scoped BigOperators Classical
open Filter Function P959Geo P959Endpoint
namespace P959Vote

/-- Erdos 90 in exactly the unordered squared-distance normalization of
the frozen problem. No height, field, special shape, or isolation hypotheses. -/
def BareUnit : Prop := ∃ δ : ℝ, 0 < δ ∧
  ∃ᶠ n : ℕ in atTop, ∃ P : Fin n → ℝ × ℝ, Injective P ∧
    (n:ℝ)^(1+δ) ≤ freq P 1

theorem power_growth {δ ε : ℝ} (he : 0 < ε) (hfit : 4*ε < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (ρ : ℝ), 1 ≤ N → N ≤ 65536*n^2 →
      (n:ℝ)^δ ≤ ρ → (N:ℝ)^(1+ε) < (N:ℝ) * Real.sqrt ρ / 128 - 1 := by
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(δ/2-2*ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ/2-2*ε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_gt_atTop (256*(65536:ℝ)^ε)),
    eventually_ge_atTop (1:ℕ)] with n hbig hn
  intro N ρ hN htop hρ
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hA : 256*(N:ℝ)^ε < Real.sqrt ρ := by
    calc
      _ ≤ 256 * ((65536:ℝ)*(n:ℝ)^2)^ε := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.rpow_le_rpow hN0.le (by exact_mod_cast htop) he.le
      _ = (256*(65536:ℝ)^ε) * (n:ℝ)^(2*ε) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast_mul hn'.le]
        norm_num
        ring
      _ < (n:ℝ)^(δ/2-2*ε) * (n:ℝ)^(2*ε) :=
        mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hn' _)
      _ = Real.sqrt ((n:ℝ)^δ) := by
        rw [← Real.rpow_add hn', sub_add_cancel, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hn'.le]
        congr 1
        ring
      _ ≤ _ := Real.sqrt_le_sqrt hρ
  have hunit : 1 ≤ (N:ℝ)^(1+ε) := Real.one_le_rpow hN' (by linarith)
  rw [Real.rpow_add hN0,Real.rpow_one] at hunit ⊢
  linarith only [mul_lt_mul_of_pos_left hA hN0,hunit]

/-- The finite transfer forces counterexamples for every epsilon strictly
below one quarter of the input exponent. -/
theorem dense_gap {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) (hfit : 4*ε < δ)
    (rich : ∃ᶠ n : ℕ in atTop, ∃ P : Fin n → ℝ × ℝ, Injective P ∧
      (n:ℝ)^(1+δ) ≤ freq P 1) (n₀ : ℕ) :
    ∃ N : ℕ, n₀ ≤ N ∧ ∃ Q : Fin N → ℝ × ℝ, Injective Q ∧
      ∀ s : ℝ, s ≠ 1 → (N:ℝ)^(1+ε) < freq Q 1 - freq Q s := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, ⟨P,hP,hp⟩, hpow, hn, hb⟩ :=
    (rich.and_eventually ((power_growth he hfit).and ((eventually_ge_atTop (1:ℕ)).and
      (lim.eventually (eventually_ge_atTop (max (n₀:ℝ) 16384)))))).exists
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hd : (n:ℝ)^δ ≤ count (pt ∘ P) 1 / (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin,count_freq _ zero_lt_one,le_div_iff₀ hn',mul_comm]
    rw [Real.rpow_add hn', Real.rpow_one] at hp
    exact hp
  have hmin : 16384 ≤ (n:ℝ)^δ := (le_max_right _ _).trans hb
  obtain ⟨S,B,ρ,hB,hρ',h₁,hmax,hdeg,hsize⟩ :=
    densest (pt ∘ P) (inj_pt.comp hP) (hmin.trans hd)
  have hρ := hd.trans hρ'
  have hρ0 := hmin.trans hρ
  obtain ⟨m,hodd,hm,hm'⟩ := choose_odd hρ0
  obtain ⟨A,hA,hA'⟩ := choose_rows B hm' hdeg
  have hf : Fans B A m := ⟨hodd,hA,hA',common_bound B hB A hA'⟩
  obtain ⟨T,hT,hg⟩ := transfer B hB A hf hρ0 hm h₁ hmax
  let k := Fintype.card S
  let N := k * (65536*k)
  have hk : 0 < k := by
    have h : (0:ℝ) < k := lt_of_lt_of_le (by linarith : 0 < ρ) hsize
    exact_mod_cast h
  have hkn : k ≤ n := by
    simpa [k,Fintype.card_coe] using Finset.card_le_univ S
  have hkN : k ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
  have hnN : n₀ ≤ k := by
    exact_mod_cast (show (n₀:ℝ) ≤ k from
      (le_max_left _ _).trans (hb.trans (hρ.trans hsize)))
  have hN : N ≤ 65536*n^2 := by
    calc
      _ = 65536*k^2 := by unfold N; ring
      _ ≤ _ := by gcongr
  have high := hpow N ρ (hk.trans_le hkN) hN hρ
  let Q := xy ∘ T
  have hQ : Injective Q := inj_xy.comp hT
  have pos_gap (s : ℝ) (hs : 0 < s) (hs' : s ≠ 1) :
      (N:ℝ)^(1+ε) < freq Q 1 - freq Q s := by
    apply high.trans_le
    unfold Q
    rw [freq_count _ zero_lt_one, freq_count _ hs]
    simpa only [N,k,Nat.cast_mul,Nat.cast_ofNat] using hg s hs hs'
  refine ⟨N,hnN.trans hkN,Q,hQ,?_⟩
  intro s hs'
  rcases lt_or_ge 0 s with hs|hs
  · exact pos_gap s hs hs'
  · rw [P959Landing.freq_zero_nonpos Q hQ hs]
    exact (pos_gap 2 (by norm_num) (by norm_num)).trans_le
      (sub_le_sub_left (freq_nonneg Q 2) _)

theorem not_frozen_of_bare (h : BareUnit) : ¬Frozen := by
  obtain ⟨δ,hδ,rich⟩ := h
  let ε := min (δ/8) (1/4:ℝ)
  have he : 0 < ε := lt_min (by linarith) (by norm_num)
  have he' : ε ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have hfit : 4*ε < δ := by
    have : ε ≤ δ/8 := min_le_left _ _
    linarith
  intro hfr
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (hfr ε he he')
  obtain ⟨N,hN,Q,hQ,hg⟩ := dense_gap hδ he hfit rich n₀
  have hpos : (N:ℝ)^(1+ε) < freq Q 1 := by
    linarith only [hg 0 (by norm_num),freq_nonneg Q 0]
  have hmax (s : ℝ) (hs : s ≠ 1) : freq Q s < freq Q 1 := by
    linarith only [hg s hs,Real.rpow_nonneg (Nat.cast_nonneg N) (1+ε)]
  obtain ⟨s,hs,hh⟩ := h₀ N hN Q hQ hpos hmax
  linarith only [hg s hs,hh]

/-- The frozen gap statement fails if and only if some positive polynomial
gain over linear unit-distance multiplicity occurs arbitrarily far out. -/
theorem iff_bare : ¬Frozen ↔ BareUnit := by
  refine ⟨?_,not_frozen_of_bare⟩
  intro hn
  by_contra hb
  apply hn
  intro ε he _
  have h : ¬ ∃ᶠ n : ℕ in atTop, ∃ P : Fin n → ℝ × ℝ, Injective P ∧
      (n:ℝ)^(1+ε) ≤ freq P 1 := fun hr => hb ⟨ε,he,hr⟩
  rw [not_frequently] at h
  filter_upwards [h] with n h'
  intro Q hQ hq _
  exact False.elim (h' ⟨Q,hQ,hq.le⟩)

end P959Vote

end
noncomputable section
open scoped BigOperators Classical
open Filter Finset Function P959Geo P959Endpoint
namespace P959Vote
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def embed (x : Plane) : ℂ := ⟨x 0,x 1⟩

theorem embed_inj : Injective embed := by
  intro x y h
  have h₀ : x 0 = y 0 := congrArg Complex.re h
  have h₁ : x 1 = y 1 := congrArg Complex.im h
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

theorem embed_sq (x y : Plane) : d (embed x) (embed y) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs,d,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,embed]
  ring

/-- Direct adapter for the other challenge's ordered off-diagonal count
divided by two *in Nat*. Only the easy direction of rounding is needed. -/
theorem eval_bound (S : Finset Plane) :
    (((S.offDiag.filter fun p => dist p.1 p.2 = 1).card / 2 : ℕ) : ℝ) ≤
      count (fun i : S => embed i) 1 := by
  let A := S.offDiag.filter fun p => dist p.1 p.2 = 1
  let B := (S ×ˢ S).filter fun p => d (embed p.1) (embed p.2) = 1
  have h : A ⊆ B := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp h₁
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,by rw [embed_sq,h₂,one_pow]⟩
  have hu : (B.card:ℝ) = ∑ i ∈ S, ∑ j ∈ S, mark 1 (embed i) (embed j) := by
    unfold B
    rw [← sum_boole, sum_product]
    rfl
  rw [← block_subtype embed S 1, block, ← hu]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact_mod_cast (Nat.div_mul_le_self A.card 2).trans (card_le_card h)

/-- Input matches the mathematical signature of the evaluation benchmark for Erdos 90.
This is an implication, not the imported truth of that premise. -/
theorem from_lean_eval
    (h90 : ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, ∃ (n : ℕ) (S : Finset Plane),
      L ≤ n ∧ S.card = n ∧ (n:ℝ)^(1+δ) ≤
        (((S.offDiag.filter fun p => dist p.1 p.2 = 1).card / 2 : ℕ) : ℝ)) :
    ¬Frozen := by
  obtain ⟨δ,hδ,h⟩ := h90
  apply not_frozen_of_bare
  refine ⟨δ,hδ,frequently_atTop.mpr ?_⟩
  intro L
  obtain ⟨n,S,hL,hS,hfreq⟩ := h L
  let e : S ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hS])
  let P (i : S) := embed i
  have hi : Injective P := embed_inj.comp Subtype.val_injective
  refine ⟨n,hL,xy ∘ (P ∘ e.symm),inj_xy.comp (hi.comp e.symm.injective),?_⟩
  rw [freq_count _ zero_lt_one,count_equiv]
  exact hfreq.trans (eval_bound S)

end P959Vote

end



/-!
# Erdős 959: from ProofMesh’s child to the official Goldbach task

The official statistic is the highest distance frequency minus the
second highest, not the difference between arbitrary distance frequencies.
This bridge addresses precisely that statistic. It also verifies the
official set's admissibility requirement that two distances occur.
-/

namespace P959Official
open Filter
open scoped Classical
noncomputable section

def sqdist (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def dist2 (p q : ℝ × ℝ) : ℝ := Real.sqrt (sqdist p q)

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  letI := Classical.propDecidable;
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2

def freq (n : ℕ) (P : Fin n → ℝ × ℝ) (d : ℝ) : ℕ :=
  letI := Classical.propDecidable;
  ((pairs n).filter fun ij => dist2 (P ij.1) (P ij.2) = d).card

def vals (n : ℕ) (P : Fin n → ℝ × ℝ) : Finset ℝ :=
  letI := Classical.propDecidable;
  (pairs n).image fun ij => dist2 (P ij.1) (P ij.2)

def gap (n : ℕ) (P : Fin n → ℝ × ℝ) : ℕ :=
  letI := Classical.propDecidable;
  (vals n P).sup fun d => freq n P d - ((vals n P).erase d).sup (freq n P)

def M (n : ℕ) : ℝ :=
  letI := Classical.propDecidable;
  sSup {x : ℝ | ∃ P : Fin n → ℝ × ℝ, Function.Injective P ∧ 2 ≤ (vals n P).card ∧
    x = (gap n P : ℝ)}

def Official : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, M n ≤ (n : ℝ) ^ (1 + ε)

private theorem dist_nonneg (p q : ℝ × ℝ) : 0 ≤ dist2 p q := Real.sqrt_nonneg _

private theorem dist_sq (p q : ℝ × ℝ) : (dist2 p q) ^ 2 = sqdist p q := by
  unfold dist2 sqdist
  exact Real.sq_sqrt (by positivity)

private theorem dist_of_sqdist (p q : ℝ × ℝ) {d : ℝ} (hd : 0 ≤ d) :
    dist2 p q = d ↔ sqdist p q = d ^ 2 := by
  constructor
  · intro h
    rw [← dist_sq, h]
  · intro h
    have h' := (dist_sq p q).trans h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with he|he
    · exact he
    · have hn := dist_nonneg p q
      linarith

theorem freq_sq {n : ℕ} (P : Fin n → ℝ × ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (freq n P d : ℝ) = P959Endpoint.freq P (d^2) := by
  unfold freq P959Endpoint.freq
  congr 2
  ext ij
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  rw [dist_of_sqdist _ _ hd]
  rfl

theorem freq_one {n : ℕ} (P : Fin n → ℝ × ℝ) :
    (freq n P 1 : ℝ) = P959Endpoint.freq P 1 := by
  simpa using freq_sq P (d := 1) (by norm_num)

private theorem mem_vals_of_freq_pos {n : ℕ} {P : Fin n → ℝ × ℝ} {d : ℝ}
    (hf : 0 < freq n P d) : d ∈ vals n P := by
  unfold freq at hf
  obtain ⟨ij, hij⟩ := Finset.card_pos.mp hf
  exact Finset.mem_image.mpr ⟨ij, (Finset.mem_filter.mp hij).1, (Finset.mem_filter.mp hij).2⟩

private theorem val_nonneg {n : ℕ} {P : Fin n → ℝ × ℝ} {d : ℝ} (hd : d ∈ vals n P) :
    0 ≤ d := by
  obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hd
  exact dist_nonneg _ _

private def dot (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

private theorem dot_unit {a b o : ℝ × ℝ}
    (ha : sqdist a o = 1) (hb : sqdist b o = 1) (hab : sqdist a b = 1) :
    dot (a-o) (b-o) = 1/2 := by
  unfold sqdist at ha hb hab
  change (a.1-o.1)*(b.1-o.1) + (a.2-o.2)*(b.2-o.2) = 1/2
  linear_combination (ha + hb - hab) / 2

private theorem dot_self {a o : ℝ × ℝ} (ha : sqdist a o = 1) :
    dot (a-o) (a-o) = 1 := by
  unfold sqdist at ha
  change (a.1-o.1)*(a.1-o.1) + (a.2-o.2)*(a.2-o.2) = 1
  simpa only [pow_two] using ha

private theorem gram_three (a b c : ℝ × ℝ) :
    dot a a * dot b b * dot c c + 2 * dot a b * dot b c * dot c a
      - dot a a * (dot b c)^2 - dot b b * (dot c a)^2 - dot c c * (dot a b)^2 = 0 := by
  unfold dot
  ring

private theorem sqdist_comm (a b : ℝ × ℝ) : sqdist a b = sqdist b a := by
  unfold sqdist
  ring

private theorem not_four_unit (o a b c : ℝ × ℝ)
    (h01 : sqdist o a = 1) (h02 : sqdist o b = 1) (h03 : sqdist o c = 1)
    (h12 : sqdist a b = 1) (h13 : sqdist a c = 1) (h23 : sqdist b c = 1) :
    False := by
  rw [sqdist_comm] at h01 h02 h03
  have h := gram_three (a-o) (b-o) (c-o)
  rw [dot_self h01, dot_self h02, dot_self h03, dot_unit h01 h02 h12,
    dot_unit h02 h03 h23, dot_unit h03 h01 ((sqdist_comm c a).trans h13)] at h
  norm_num at h

theorem two_vals_of_unit {n : ℕ} (hn : 4 ≤ n) (P : Fin n → ℝ × ℝ)
    (h1 : 1 ∈ vals n P) : 2 ≤ (vals n P).card := by
  by_contra! hc
  have hle : (vals n P).card ≤ 1 := by omega
  have huni {i j : Fin n} (hij : i < j) : sqdist (P i) (P j) = 1 := by
    have h : dist2 (P i) (P j) ∈ vals n P := Finset.mem_image.mpr
      ⟨(i,j), by simp [pairs, hij], rfl⟩
    have heq := Finset.card_le_one.mp hle _ h 1 h1
    simpa using (dist_of_sqdist (P i) (P j) (d:=1) (by norm_num)).mp heq
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  exact not_four_unit (P i0) (P i1) (P i2) (P i3)
    (huni (i:=i0) (j:=i1) (by change (0:ℕ) < 1; decide))
    (huni (i:=i0) (j:=i2) (by change (0:ℕ) < 2; decide))
    (huni (i:=i0) (j:=i3) (by change (0:ℕ) < 3; decide))
    (huni (i:=i1) (j:=i2) (by change (1:ℕ) < 2; decide))
    (huni (i:=i1) (j:=i3) (by change (1:ℕ) < 3; decide))
    (huni (i:=i2) (j:=i3) (by change (2:ℕ) < 3; decide))

private theorem gap_le_sq (n : ℕ) (P : Fin n → ℝ × ℝ) : gap n P ≤ n^2 := by
  unfold gap
  apply Finset.sup_le
  intro d _
  apply (Nat.sub_le _ _).trans
  unfold freq
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_prod,Fintype.card_fin,sq])

theorem gap_le_M {n : ℕ} {P : Fin n → ℝ × ℝ} (hinj : Function.Injective P)
    (hv : 2 ≤ (vals n P).card) : (gap n P : ℝ) ≤ M n := by
  unfold M
  apply le_csSup
  · refine ⟨((n ^ 2 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨Q, _, _, rfl⟩
    exact_mod_cast gap_le_sq n Q
  · exact ⟨P, hinj, hv, rfl⟩

/-- Pointwise: the official upper bound on the gap forces a runner-up
witness in the squared-distance formulation whenever one distance peaks at 1. -/
theorem pointwise_of_M {n : ℕ} (hn : 4 ≤ n) (P : Fin n → ℝ × ℝ)
    (hinj : Function.Injective P) {t : ℝ} (ht : 0 ≤ t)
    (hM : M n ≤ t) (hfreq : t < P959Endpoint.freq P 1)
    (hmax : ∀ s : ℝ, s ≠ 1 → P959Endpoint.freq P s < P959Endpoint.freq P 1) :
    ∃ s : ℝ, s ≠ 1 ∧ P959Endpoint.freq P 1 ≤ t + P959Endpoint.freq P s := by
  have hpos : (0 : ℝ) < freq n P 1 := by
    rw [freq_one]
    exact ht.trans_lt hfreq
  have h1 : (1:ℝ) ∈ vals n P := mem_vals_of_freq_pos (by exact_mod_cast hpos)
  have h2 := two_vals_of_unit hn P h1
  have hnon : ((vals n P).erase 1).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem h1]
    omega
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup ((vals n P).erase 1) hnon (freq n P)
  have hen := (Finset.mem_erase.mp he).1
  have he0 := val_nonneg (Finset.mem_erase.mp he).2
  have hes : e^2 ≠ (1:ℝ) := by
    intro h
    rw [← one_pow 2] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h'|h'
    · exact hen h'
    · linarith
  have hf : freq n P e ≤ freq n P 1 := by
    have H := hmax (e^2) hes
    rw [← freq_sq P he0, ← freq_one] at H
    exact le_of_lt (by exact_mod_cast H)
  have hgap : freq n P 1 - freq n P e ≤ gap n P := by
    unfold gap
    rw [← heq]
    exact Finset.le_sup (f := fun d => freq n P d - ((vals n P).erase d).sup (freq n P)) h1
  have h := (gap_le_M hinj h2).trans hM
  have hc : ((freq n P 1 - freq n P e : ℕ) : ℝ) ≤ t :=
    (Nat.cast_le.mpr hgap).trans h
  rw [Nat.cast_sub hf, freq_one, freq_sq P he0] at hc
  exact ⟨e^2, hes, by linarith⟩

theorem child_of_official (H : Official) : P959Endpoint.Frozen := by
  intro ε hε _
  filter_upwards [H ε hε, eventually_ge_atTop (4 : ℕ)] with n hM hn
  intro P hinj hfreq hmax
  exact pointwise_of_M hn P hinj (Real.rpow_nonneg (Nat.cast_nonneg _) _) hM hfreq hmax

theorem not_official_of_not_child (H : ¬ P959Endpoint.Frozen) : ¬ Official :=
  fun h => H (child_of_official h)

end
end P959Official


section OfficialExactStatement
theorem P959Official.official_signature : P959Official.Official ↔ (
letI := Classical.propDecidable;
let dist2 (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2);
let pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2;
let freq (n : ℕ) (P : Fin n → ℝ × ℝ) (d : ℝ) : ℕ :=
  ((pairs n).filter fun ij => dist2 (P ij.1) (P ij.2) = d).card;
let vals (n : ℕ) (P : Fin n → ℝ × ℝ) : Finset ℝ :=
  (pairs n).image fun ij => dist2 (P ij.1) (P ij.2);
let gap (n : ℕ) (P : Fin n → ℝ × ℝ) : ℕ :=
  (vals n P).sup fun d => freq n P d - ((vals n P).erase d).sup (freq n P);
let M (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ P : Fin n → ℝ × ℝ, Function.Injective P ∧ 2 ≤ (vals n P).card ∧ x = (gap n P : ℝ)};
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, M n ≤ (n : ℝ) ^ (1 + ε)
) := Iff.rfl

/-- Frozen Goldbach refutation target, as prepared by the official CLI.
The only premise is the negation of the exact ProofMesh child. -/
theorem P959Official.refute5023_of_not_child (h : ¬ P959Endpoint.Frozen) :
    ¬ (
letI := Classical.propDecidable;
let dist2 (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2);
let pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2;
let freq (n : ℕ) (P : Fin n → ℝ × ℝ) (d : ℝ) : ℕ :=
  ((pairs n).filter fun ij => dist2 (P ij.1) (P ij.2) = d).card;
let vals (n : ℕ) (P : Fin n → ℝ × ℝ) : Finset ℝ :=
  (pairs n).image fun ij => dist2 (P ij.1) (P ij.2);
let gap (n : ℕ) (P : Fin n → ℝ × ℝ) : ℕ :=
  (vals n P).sup fun d => freq n P d - ((vals n P).erase d).sup (freq n P);
let M (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ P : Fin n → ℝ × ℝ, Function.Injective P ∧ 2 ≤ (vals n P).card ∧ x = (gap n P : ℝ)};
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, M n ≤ (n : ℝ) ^ (1 + ε)
) :=
  fun H => P959Official.not_official_of_not_child h
    (P959Official.official_signature.mpr H)

end OfficialExactStatement
noncomputable section
open scoped Classical
open Filter P959Geo Function
namespace P959Vote

/-- A global upper bound on unit distances yields the same bound for every
positive distance by scaling, and hence also for the actual supremum of gaps. -/
theorem official_of_no_bare (hn : ¬BareUnit) : P959Official.Official := by
  intro ε he
  have h : ¬ ∃ᶠ n : ℕ in atTop, ∃ P : Fin n → ℝ × ℝ, Injective P ∧
      (n:ℝ)^(1+ε) ≤ P959Endpoint.freq P 1 := fun hr => hn ⟨ε,he,hr⟩
  rw [not_frequently] at h
  filter_upwards [h] with n hn'
  let R := (n:ℝ)^(1+ε)
  have hR : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have small (P : Fin n → ℝ × ℝ) (hi : Injective P) (r : ℝ)
      (hr : r ∈ P959Official.vals n P) : (P959Official.freq n P r : ℝ) ≤ R := by
    have hr₀ : 0 ≤ r := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
      exact Real.sqrt_nonneg _
    rw [P959Official.freq_sq P hr₀]
    rcases hr₀.eq_or_lt with hz|hp
    · rw [←hz,zero_pow (by decide : (2:ℕ) ≠ 0),P959Landing.freq_zero_nonpos P hi le_rfl]
      exact hR
    have h2 : 0 < r^2 := by positivity
    let Q := scale (pt ∘ P) (r^2)
    have hQ : Injective Q := inj_scale _ (inj_pt.comp hi) _ h2
    have hbound : P959Endpoint.freq (xy ∘ Q) 1 < R :=
      lt_of_not_ge (fun ht => hn' ⟨_,inj_xy.comp hQ,ht⟩)
    rw [freq_count _ zero_lt_one,show Q = scale (pt ∘ P) (r^2) from rfl,
      count_scale _ _ h2,one_mul,count_freq P h2] at hbound
    exact hbound.le
  have hg (P : Fin n → ℝ × ℝ) (hi : Injective P) : (P959Official.gap n P : ℝ) ≤ R := by
    have hbound : P959Official.gap n P ≤ ⌊R⌋₊ := by
      unfold P959Official.gap
      apply Finset.sup_le
      intro r hr
      exact (Nat.sub_le _ _).trans (Nat.le_floor (small P hi r hr))
    exact (Nat.cast_le.mpr hbound).trans (Nat.floor_le hR)
  let U := {x : ℝ | ∃ P : Fin n → ℝ × ℝ, Injective P ∧
    2 ≤ (P959Official.vals n P).card ∧ x = (P959Official.gap n P:ℝ)}
  change sSup U ≤ R
  rcases U.eq_empty_or_nonempty with hu|hu
  · rw [hu,Real.sSup_empty]; exact hR
  · apply csSup_le hu
    rintro x ⟨P,hi,_,rfl⟩
    exact hg P hi

theorem official_iff_bare : ¬P959Official.Official ↔ BareUnit := by
  constructor
  · intro hn
    by_contra hb
    exact hn (official_of_no_bare hb)
  · intro hb
    exact P959Official.not_official_of_not_child (not_frozen_of_bare hb)

theorem official_iff_child : P959Official.Official ↔ P959Endpoint.Frozen := by
  apply not_iff_not.mp
  exact official_iff_bare.trans iff_bare.symm

end P959Vote
end


theorem P959Official.refute5023_of_bare (H : P959Vote.BareUnit) : ¬ (
letI := Classical.propDecidable;
let dist2 (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2);
let pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2;
let freq (n : ℕ) (P : Fin n → ℝ × ℝ) (d : ℝ) : ℕ :=
  ((pairs n).filter fun ij => dist2 (P ij.1) (P ij.2) = d).card;
let vals (n : ℕ) (P : Fin n → ℝ × ℝ) : Finset ℝ :=
  (pairs n).image fun ij => dist2 (P ij.1) (P ij.2);
let gap (n : ℕ) (P : Fin n → ℝ × ℝ) : ℕ :=
  (vals n P).sup fun d => freq n P d - ((vals n P).erase d).sup (freq n P);
let M (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ P : Fin n → ℝ × ℝ, Function.Injective P ∧ 2 ≤ (vals n P).card ∧ x = (gap n P : ℝ)};
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, M n ≤ (n : ℝ) ^ (1 + ε)
) :=
  P959Official.refute5023_of_not_child (P959Vote.not_frozen_of_bare H)


noncomputable section
open scoped Classical
open Filter Function Finset P959Geo P959Endpoint
namespace P959Vote

/-- The benchmark's exact numerical statement, written without any
non-Mathlib imports. The count is the ordered off-diagonal cardinality
with natural-number division by two. -/
def Eval90 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, ∃ (n : ℕ) (S : Finset Plane),
  L ≤ n ∧ S.card = n ∧ (n:ℝ)^(1+δ) ≤
    (((S.offDiag.filter fun p => dist p.1 p.2 = 1).card / 2 : ℕ) : ℝ)

def vec (z : ℂ) : Plane := WithLp.toLp 2 ![z.re,z.im]

theorem embed_vec (z : ℂ) : embed (vec z) = z := by
  exact Complex.ext rfl rfl

theorem eval_twice (S : Finset Plane) :
    ((S.offDiag.filter fun p => dist p.1 p.2 = 1).card : ℝ) =
      2 * count (fun i : S => embed i) 1 := by
  have he : (S.offDiag.filter fun p => dist p.1 p.2 = 1) =
      (S ×ˢ S).filter fun p => d (embed p.1) (embed p.2) = 1 := by
    ext p
    simp only [mem_filter,mem_offDiag,mem_product, embed_sq]
    constructor
    · rintro ⟨⟨hi,hj,_⟩,hp⟩
      exact ⟨⟨hi,hj⟩,by rw [hp,one_pow]⟩
    · rintro ⟨⟨hi,hj⟩,hp⟩
      have hdist : dist p.1 p.2 = 1 := by nlinarith [dist_nonneg (x:=p.1) (y:=p.2)]
      have hne : p.1 ≠ p.2 := by intro h; rw [h,dist_self] at hdist; norm_num at hdist
      exact ⟨⟨hi,hj,hne⟩,hdist⟩
  rw [he, ← block_subtype embed S 1,block,← sum_boole,sum_product]
  unfold mark
  ring

theorem eval_of_bare (hb : BareUnit) : Eval90 := by
  obtain ⟨δ,hδ,rich⟩ := hb
  refine ⟨δ,hδ,?_⟩
  intro L
  obtain ⟨n,hL,P,hi,hP⟩ := frequently_atTop.mp rich L
  let f (i : Fin n) := vec (pt (P i))
  have hf : Injective f := by
    intro x y h
    apply hi
    apply inj_pt
    simpa only [f,embed_vec] using congrArg embed h
  let S := univ.image f
  let a (i : Fin n) : S := ⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have ha : Bijective a := by
    constructor
    · intro i j h
      exact hf (congrArg Subtype.val h)
    · intro x
      obtain ⟨i,_,he⟩ := mem_image.mp x.property
      exact ⟨i,Subtype.ext he⟩
  let e := Equiv.ofBijective a ha
  have he : ((fun i : S => embed i) ∘ e) = pt ∘ P := by
    funext i
    exact embed_vec _
  have hc : ((S.offDiag.filter fun p => dist p.1 p.2 = 1).card:ℝ) =
      2 * freq P 1 := by
    rw [eval_twice,← count_equiv (fun i : S => embed i) e,he,count_freq _ zero_lt_one]
  obtain ⟨m,hm⟩ : ∃ m : ℕ, freq P 1 = (m:ℝ) := by unfold freq; exact ⟨_,rfl⟩
  rw [hm] at hc hP
  have hc' : (S.offDiag.filter fun p => dist p.1 p.2 = 1).card = 2 * m := by exact_mod_cast hc
  refine ⟨n,S,hL,?_,?_⟩
  · simp only [S,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
  · rw [hc',Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact hP

theorem official_iff_90 : ¬P959Official.Official ↔ Eval90 := by
  refine ⟨fun h => eval_of_bare (official_iff_bare.mp h),?_⟩
  intro h
  exact P959Official.not_official_of_not_child (from_lean_eval h)

end P959Vote
end

open scoped Classical
/-- Both boundary statements expanded in one theorem. No tower premises
or claims about the truth of the right-hand side are introduced. -/
theorem P959Vote.exact_equivalence : (¬ (
letI := Classical.propDecidable;
let dist2 (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2);
let pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2;
let freq (n : ℕ) (P : Fin n → ℝ × ℝ) (d : ℝ) : ℕ :=
  ((pairs n).filter fun ij => dist2 (P ij.1) (P ij.2) = d).card;
let vals (n : ℕ) (P : Fin n → ℝ × ℝ) : Finset ℝ :=
  (pairs n).image fun ij => dist2 (P ij.1) (P ij.2);
let gap (n : ℕ) (P : Fin n → ℝ × ℝ) : ℕ :=
  (vals n P).sup fun d => freq n P d - ((vals n P).erase d).sup (freq n P);
let M (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ P : Fin n → ℝ × ℝ, Function.Injective P ∧ 2 ≤ (vals n P).card ∧ x = (gap n P : ℝ)};
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, M n ≤ (n : ℝ) ^ (1 + ε)
)) ↔ (∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
  N ≤ n ∧ P.card = n ∧ (n:ℝ)^(1+δ) ≤
    (((P.offDiag.filter fun pq => dist pq.1 pq.2 = 1).card / 2 : ℕ) : ℝ)) := by
  classical
  exact P959Vote.official_iff_90
