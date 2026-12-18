import Conjectures.BenGreen.OrchardDensity.Proof03C

noncomputable section
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
variable {w : Line → SectionID} {r : SectionID}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rich_size (o : Marked A T p) (e : r ∈ rich T w p m R) :
    m^2 ≤ R^2*(part T w r).card := by
  obtain ⟨a,h⟩ := mem_filter.mp e
  have good := card_pos.mpr (exists_part a)
  have size := support_bound o (show part T w r ⊆ T from filter_subset ..)
  apply Nat.le_of_mul_le_mul_left _ good
  calc
    _ ≤ (support p (part T w r)).card^2*m^2 := Nat.mul_le_mul_right _ size
    _ = ((support p (part T w r)).card*m)^2 := by ring
    _ ≤ (R*(part T w r).card)^2 := Nat.pow_le_pow_left h _
    _ = _ := by ring
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
variable {w : Line → SectionID} {r : SectionID}
variable {ι : Type} [Fintype ι] {e : ι ↪ SectionID}
open OMA.R_Green69_green_69_R1_H2_R1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def combined (T : Finset Line) (w : Line → SectionID) (e : ι ↪ SectionID) :=
  univ.biUnion fun i => part T w (e i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma included (w : Line → SectionID) (T : Finset Line) (e : ι ↪ SectionID) (i : ι) :
    part T w (e i) ⊆ combined T w e :=
  fun _ a => mem_biUnion.mpr ⟨i,mem_univ _,a⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sub_lines (T : Finset Line) (w : Line → SectionID) (e : ι ↪ SectionID) :
    combined T w e ⊆ T := by
  intro l a
  obtain ⟨i,_,b⟩ := mem_biUnion.mp a
  exact (mem_filter.mp b).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma on_support (o : Marked A T p) (s : U ⊆ T) : Marked (support p U) U p :=
  fun _ a => ⟨(o _ (s a)).1,fun i => ⟨supported p a i,((o _ (s a)).2.1 i).2⟩,(o _ (s a)).2.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma combined_small (e : ι ↪ SectionID)
    (h : ∀ r, (support p (part T w r)).card ≤ (3*k+1)*m) :
    (support p (combined T w e)).card ≤ Fintype.card ι*(3*k+1)*m := by
  let U (i) := support p (part T w (e i))
  have sub : support p (combined T w e) ⊆ univ.biUnion U := by
    intro q b
    obtain ⟨l,i,j,rfl⟩ := in_support.mp b
    obtain ⟨a,_,s⟩ := mem_biUnion.mp i
    exact mem_biUnion.mpr ⟨a,mem_univ _,supported p s j⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum
    (fun i _ => h (e i))).trans_eq ?_))
  rw [sum_const,smul_eq_mul,card_univ,mul_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bounds (o : Marked A T p) (e : ι ↪ SectionID) (i : ι)
    (r : e i ∈ rich T w p m R)
    (s : ∀ r, (support p (part T w r)).card ≤ (3*k+1)*m) :
    m ≤ R*(support p (combined T w e)).card ∧
    (support p (combined T w e)).card^2 ≤ (Fintype.card ι*(3*k+1)*R)^2*
      (part T w (e i)).card := by
  have a := rich_size o r
  constructor
  · by_contra! bad
    have sub : support p (part T w (e i)) ⊆ support p (combined T w e) :=
      support_sub (on_support o (sub_lines T w e)) (included w T e i)
    have b := (support_bound o (show part T w (e i) ⊆ T from filter_subset ..)).trans
      (Nat.pow_le_pow_left (card_le_card sub) 2)
    exact (Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)).not_ge
      (a.trans ((Nat.mul_le_mul_left _ b).trans_eq (mul_pow ..).symm))
  have u := Nat.pow_le_pow_left (combined_small e s) 2
  rw [mul_pow] at u
  rw [mul_pow (Fintype.card ι*(3*k+1)) R,mul_assoc]
  exact u.trans (Nat.mul_le_mul_left _ a)
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
variable {w : Line → SectionID} {r : SectionID}
variable {β : Type} [Fintype β]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def expense (C k m : ℕ) (β : Type) [Fintype β] :=
  C*(2*((k+3)*Fintype.card β*((3*k+1)*m)^2))+1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma many_parts (o : Marked A T p) (mass : A.card^2 ≤ C*T.card)
    (pl : L > 0) (pc : C > 0) (cost : (visits T w p).card*m ≤ L*A.card^2)
    (small : ∀ r, (support p (part T w r)).card ≤ (3*k+1)*m)
    (big : expense C k m β ≤ A.card) :
    (k+3)*(A.card*Fintype.card β) < (rich T w p m (2*L*C)).card := by
  have upper (r : SectionID) (_ : r ∈ rich T w p m (2*L*C)) :
      (part T w r).card ≤ ((3*k+1)*m)^2 :=
    (support_bound o (filter_subset ..)).trans (Nat.pow_le_pow_left (small _) _)
  have h := (weight cost mass pc pl).trans (Nat.mul_le_mul_left _ (sum_le_sum upper))
  rw [sum_const,smul_eq_mul] at h
  by_contra! r
  have pos : 0 < A.card := lt_of_lt_of_le (Nat.succ_pos _) big
  unfold expense at big
  exact (Nat.not_lt_of_ge (show A.card^2 ≤ C*(2*((k+3)*Fintype.card β*((3*k+1)*m)^2))*A.card by
    calc
      _ ≤ _ := mass.trans (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ r))))
      _ = _ := by ring)) (by rw [sq A.card];exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_succ_le big) pos)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma duplicates {D : Finset SectionID}
    (a : D.card > (k+3)*(A.card*Fintype.card β)) (c : SectionID → β)
    (s : ∀ r ∈ D, r.2 ∈ A.image g) :
    ∃ e : Fin (k+3) ↪ SectionID, (∀ i, e i ∈ D) ∧
      (∀ i j, (e i).2 = (e j).2) ∧ ∀ i j, c (e i) = c (e j) := by
  let f (r : SectionID) := (r.2,c r)
  have sub : D.image f ⊆ A.image g ×ˢ univ :=
    image_subset_iff.mpr fun r h => mem_product.mpr ⟨s r h,mem_univ _⟩
  have b : (D.image f).card ≤ A.card*Fintype.card β :=
    (card_le_card sub).trans (by rw [card_product,card_univ];exact Nat.mul_le_mul_right _ card_image_le)
  have found : ∃ x, k+3 ≤ (D.filter fun j => f j = x).card := by
    by_contra! bad
    exact a.not_ge ((card_le_mul_card_image D (f := f) (k+3)
      (fun j _ => (bad j).le)).trans (Nat.mul_le_mul_left _ b))
  obtain ⟨x,h⟩ := found
  let E := D.filter fun j => f j = x
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+3)) ≤ Fintype.card ↥E by simpa using h)
  let e : Fin (k+3) ↪ SectionID := u.trans (Function.Embedding.subtype _)
  have b (i) : e i ∈ D ∧ f (e i) = x := mem_filter.mp (u i).property
  exact ⟨e,fun i => (b i).1,fun i j => congrArg Prod.fst ((b i).2.trans (b j).2.symm),
    fun i j => congrArg Prod.snd ((b i).2.trans (b j).2.symm)⟩
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
variable {w : Line → SectionID} {r : SectionID}
variable {ι : Type} [Fintype ι] {e : ι ↪ SectionID}
open OMA.R_Green69_green_69_R1_H2_R1
variable {f : Line → Word n}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Pattern (T : Finset Line) (w : Line → SectionID) (f : Line → Word n)
    (e : ι ↪ SectionID) : Prop where
  one : ∀ i j, (e i).2 = (e j).2
  same : ∀ i j, (part T w (e i)).image f = (part T w (e j)).image f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem concurrent (o : Names T p w f) (pattern : Pattern T w f e) (i₀ : ι) :
    ∃ v : ι → Line → Line,
      (∀ i, parallelLists (combined T w e) (part T w (e i₀)) p 0 (v i)) ∧
      ∀ l ∈ part T w (e i₀), Function.Injective (fun i => v i l) := by
  let U (i) := part T w (e i)
  have recover (i) (l) (a : l ∈ U i₀) : ∃ j ∈ U i, f j = f l :=
    mem_image.mp ((pattern.same i₀ i) ▸ (show f l ∈ (part T w (e i₀)).image f from
      mem_image_of_mem _ a))
  choose! v which exactF using recover
  have inT (i) (l) (a : l ∈ U i₀) : v i l ∈ T := (mem_filter.mp (which i l a)).1
  have idx (i) (l) (a : l ∈ U i₀) : w (v i l) = e i :=
    (mem_filter.mp (which i l a)).2
  refine ⟨v,fun i => ⟨?_,?_⟩,?_⟩
  · intro l a
    refine ⟨included _ _ _ i (which i l a),?_⟩
    have k : (w (v i l)).2 = (w l).2 := by
      rw [idx _ _ a,show w l = e i₀ from (mem_filter.mp a).2]
      exact pattern.one ..
    exact (o.across _ (inT i l a) _ (mem_filter.mp a).1 k).mp (congrFun (exactF i l a) 0)
  · intro s l a j b
    have k := (idx i l a).trans (idx i j b).symm
    have u : w l = w j :=
      (show w l = e i₀ from (mem_filter.mp a).2).trans (mem_filter.mp b).2.symm
    rw [←o.here _ (inT i l a) _ (inT i j b) k s,
      ←o.here _ (mem_filter.mp a).1 _ (mem_filter.mp b).1 u s,exactF i l a,exactF i j b]
  intro l a i j eq
  exact e.injective ((idx i l a).symm.trans ((congrArg w eq).trans (idx j l a)))
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Web
open Derivation
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem assign [CharZero K] {ι : Type*} {x : ι → L} (h : AlgebraicIndependent K x) (v : ι → L) :
    ∃ H : Derivation K L L, ∀ i, H (x i) = v i := by
  obtain ⟨g,hg,c,e⟩ := Motion.free_motion h v
  let f : L →ₗ[K] L :=
    { toFun := fun a => (g a).snd
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by
        intro a b
        rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,map_mul,
          TrivSqZeroExt.snd_mul,hg,c,smul_zero,add_zero,smul_eq_mul] }
  have prod (a b : L) : f (a*b) = a • f b + b • f a := by
    change (g (a*b)).snd = _
    rw [map_mul,TrivSqZeroExt.snd_mul,hg,hg,op_smul_eq_smul]
    rfl
  exact ⟨Derivation.mk' f prod,e⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Fixed (K : Type*) [Field K] [Algebra K L] (x : L) :=
  ∀ H : Derivation K L L, H x = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem algebraic_of_fixed [CharZero K] {x : L} (h : Fixed K x) : IsAlgebraic K x := by
  by_contra n
  have hv : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr n
  obtain ⟨H,e⟩ := assign hv (fun _ => 1)
  exact zero_ne_one ((h H).symm.trans (e ()))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Vertical (u v : L) (E : Derivation K L L) : Prop where
  eu : E u = 0
  ev : E v = 1
variable {u v x y : L} {E : Derivation K L L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Link (u v : L) (E : Derivation K L L) (x y : L) :=
  ∀ H : Derivation K L L, H y = H u * E x + H v * E y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Link.shift (p : Vertical u v E) (h : Link u v E x y) :
    Link u v E (E x) (E y) := by
  intro H
  have e := h ⁅H,E⁆
  simp only [commutator_apply,p.eu,p.ev,map_zero,Derivation.map_one_eq_zero,zero_sub] at e
  rw [h H,map_add,leibniz,leibniz] at e
  simp only [smul_eq_mul] at e
  linear_combination e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Link.stop (p : Vertical u v E) (du : ∃ H : Derivation K L L, H u = 1)
    (h : Link u v E x y) (ey : E y = 0) : E (E x) = 0 := by
  obtain ⟨H,hu⟩ := du
  have e := h.shift p H
  rw [ey,map_zero,map_zero,mul_zero,add_zero,hu,one_mul] at e
  exact e.symm
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Filter Polynomial Motion
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Base := ↥coeffField
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def specialize (p : Polynomial (ℕ → ℝ)) (n : ℕ) :=
  Polynomial.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma past_eval (x : Tests → ℝ) (p : Polynomial (ℕ → ℝ)) :
    aeval (sample x) (Polynomial.map param p) =
      sample fun s => (specialize p (cost s)).eval (x s) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [specialize,Polynomial.map_add,map_add,hp,hq,eval_add]
    rfl
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,specialize,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,map_mul,map_pow,Polynomial.map_X,aeval_C,aeval_X,eval_mul,eval_C,
      eval_pow,eval_X]
    rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma root_down (p : Polynomial Base) (x : Limit) (hit : aeval x p = 0) :
    ∃ y : Base, aeval (algebraMap Base Limit y) p = 0 := by
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective param onto p
  induction x using Germ.inductionOn with
  | _ x =>
    change aeval (sample x) (Polynomial.map param p) = 0 at hit
    rw [past_eval] at hit
    let R (n : ℕ) (r : ℝ) := (specialize p n).eval r = 0
    have hh (n : ℕ) : ∃ y : ℝ, ∀ r, R n r → R n y := by
      by_cases e : ∃ r, R n r
      · exact ⟨e.choose,fun _ _ => e.choose_spec⟩
      exact ⟨0,fun r h => False.elim (e ⟨r,h⟩)⟩
    choose y hy using hh
    refine ⟨param y,?_⟩
    change aeval (sample (y ∘ cost)) (Polynomial.map param p) = 0
    rw [past_eval]
    have e : ∀ᶠ s in along, R (cost s) (x s) := (Germ.coe_eq (g := fun _ => 0)).mp hit
    exact (Germ.coe_eq (g := fun _ => 0)).mpr (e.mono fun s hs => hy _ (x s) hs)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fixed_down {x : Limit} (h : Fixed Base x) :
    ∃ y : ℕ → ℝ, sample (y ∘ cost) = x := by
  have hi : IsIntegral Base x := (algebraic_of_fixed h).isIntegral
  obtain ⟨y,hy⟩ := root_down _ x (minpoly.aeval Base x)
  have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hy (minpoly.monic hi)
  have hx := minpoly.aeval Base x
  rw [e,minpoly.eq_X_sub_C,map_sub,aeval_X,aeval_C,sub_eq_zero] at hx
  obtain ⟨f,rfl⟩ := onto y
  exact ⟨f,hx.symm⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma fixed_sample (x : ℕ → ℝ) : Fixed Base (sample (x ∘ cost)) :=
  fun H => H.map_algebraMap (param x)
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Derivation
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def CubicAt (K : Type*) [Field K] [Algebra K L] (x y : L) :=
  ∃ a b c d e f g h i j : L,
    Fixed K a ∧ Fixed K b ∧ Fixed K c ∧ Fixed K d ∧ Fixed K e ∧ Fixed K f ∧
    Fixed K g ∧ Fixed K h ∧ Fixed K i ∧ Fixed K j ∧
    (g ≠ 0 ∨ h ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0) ∧
    a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3 = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma vanish_ofNat (H : Derivation K L L) (n : ℕ) [n.AtLeastTwo] :
    H (OfNat.ofNat n : L) = 0 := H.map_natCast n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
theorem descend [CharZero L] {a b c d u v x : L} {E : Derivation K L L}
    (ev : Vertical u v E) (du : ∃ H : Derivation K L L, H u = 1)
    (ha : Link u v E 0 a) (hb : Link u v E a b) (hc : Link u v E b c)
    (hd : Link u v E c d) (ed : E d = 0) (nd : d ≠ 0)
    (root : a + b*x + c*x^2 + d*x^3 = 0) : CubicAt K x (u*x+v) := by
  have ec := hd.stop ev du ed
  have eb := (hc.shift ev).stop ev du ec
  have ea := ((hb.shift ev).shift ev).stop ev du eb
  have ha' := ha.shift ev
  have ha'' := ha'.shift ev
  have ha''' := ha''.shift ev
  have hb' := hb.shift ev
  have hb'' := hb'.shift ev
  have hc' := hc.shift ev
  refine ⟨6*a - 6*v*E a + 3*v*v*E (E a) - v*v*v*E (E (E a)),
    6*b - 6*v*E b + 3*v*v*E (E b) - 6*u*E a + 6*u*v*E (E a) - 3*u*v*v*E (E (E a)),
    6*E a - 6*v*E (E a) + 3*v*v*E (E (E a)),
    6*c - 6*v*E c - 6*u*E b + 6*u*v*E (E b) + 3*u*u*E (E a) - 3*u*u*v*E (E (E a)),
    6*E b - 6*v*E (E b) - 6*u*E (E a) + 6*u*v*E (E (E a)),
    3*E (E a) - 3*v*E (E (E a)),
    6*d - 6*u*E c + 3*u*u*E (E b) - u*u*u*E (E (E a)),
    6*E c - 6*u*E (E b) + 3*u*u*E (E (E a)),
    3*E (E b) - 3*u*E (E (E a)), E (E (E a)), ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_11 =>
    by_contra! h
    obtain ⟨g,h,i,j⟩ := h
    apply nd
    linear_combination g/6 + u*h/6 + u^2*i/6 + u^3*j/6
  case refine_12 => linear_combination 6 * root
  all_goals
    intro H
    simp only [map_add,map_sub,leibniz,smul_eq_mul,vanish_ofNat H 6,vanish_ofNat H 3,ha H,ha' H,ha'' H,
      ha''' H,hb H,hb' H,hb'' H,hc H,hc' H,hd H,ed,ec,eb,ea,map_zero]
    ring
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Derivation
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {E : Derivation K L L} {u v p q r s t w : L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Along (u v : L) (E : Derivation K L L) (p : L) :=
  ∀ H : Derivation K L L, H p = (p * H u + H v) * E p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Link.plus (a : Link u v E p s) (b : Link u v E q t) :
    Link u v E (p+q) (s+t) := by
  intro H
  rw [map_add,a H,b H,map_add,map_add]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Link.moment (a : Along u v E p) (b : Link u v E (p*s) s) :
    Link u v E (p*(p*s)) (p*s) := by
  intro H
  simp only [leibniz,smul_eq_mul,a H,b H]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Link.vert_zero (du : ∃ H : Derivation K L L, H u = 1)
    (h : Link u v E p 0) : E p = 0 := by
  obtain ⟨H,hu⟩ := du
  have e := h H
  rw [map_zero,map_zero,hu,one_mul,mul_zero,add_zero] at e
  exact e.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Link.reciprocal (a : Link u v E (p*w) w) (ew : E w = 0) (nw : w ≠ 0) :
    ∀ H : Derivation K L L, H w⁻¹ = -H u * w⁻¹ * E p := by
  intro H
  rw [leibniz_inv,a H,leibniz,ew]
  simp only [smul_eq_mul]
  field_simp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 720000 in
theorem scale_exists (du : ∃ H : Derivation K L L, H u = 1)
    (l : Along u v E p) (m : Along u v E q) (n : Along u v E r)
    (pq : p ≠ q) (pr : p ≠ r) (nz : s ≠ 0)
    (a : Link u v E (p*s) s) (b : Link u v E (q*t) t)
    (c : Link u v E (r*w) w)
    (zero : s+t+w=0) (one : p*s+q*t+r*w=0) :
    ∃ d : L, d ≠ 0 ∧ E d = 0 ∧ ∀ H : Derivation K L L, H d = -H u * d * E (p+q+r) := by
  have a' := a.moment l
  have b' := b.moment m
  have c' := c.moment n
  have first := (a'.plus b').plus c'
  have second := ((a'.moment l).plus (b'.moment m)).plus (c'.moment n)
  let W := p*(p*s)+q*(q*t)+r*(r*w)
  rw [one] at first
  have ew : E W = 0 := first.vert_zero du
  have nw : W ≠ 0 := by
    intro z
    apply mul_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr pq)) (sub_ne_zero.mpr pr)
    unfold W at z
    linear_combination z - (q+r)*one + q*r*zero
  have triple : p*(p*(p*s))+q*(q*(q*t))+r*(r*(r*w)) = (p+q+r)*W := by
    unfold W
    linear_combination -(p*q+p*r+q*r)*one + p*q*r*zero
  rw [triple] at second
  exact ⟨W⁻¹,inv_ne_zero nw,by rw [leibniz_inv,ew,smul_zero], second.reciprocal ew nw⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma last_weight (a : Link u v E (p*s) s) (b : Link u v E (r*w) w)
    (zero : s+t+w=0) (one : p*s+q*t+r*w=0) : Link u v E (q*t) t := by
  intro H
  have e := congrArg H zero
  have e' := congrArg E zero
  have g := congrArg E one
  simp only [map_add,map_zero] at e e' g
  linear_combination e - H u * g - H v * e' - a H - b H
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1250000 in
theorem inverse_abel [CharZero L] (ev : Vertical u v E)
    (du : ∃ H : Derivation K L L, H u = 1)
    (l : Along u v E p) (m : Along u v E q) (n : Along u v E r)
    (pq : p ≠ q) (pr : p ≠ r) (nz : s ≠ 0)
    (a : Link u v E (p*s) s) (c : Link u v E (r*w) w)
    (balance : (p-q)*s + (r-q)*w = 0) : CubicAt K p (u*p+v) := by
  let t := -s-w
  have zero : s+t+w=0 := by unfold t; ring
  have one : p*s+q*t+r*w=0 := by unfold t; linear_combination balance
  obtain ⟨d,nd,ed,hd⟩ := scale_exists du l m n pq pr nz a
    (last_weight a c zero one) c zero one
  refine descend (a := -(d*p*q*r)) (b := d*(p*q+p*r+q*r)) (c := -(d*(p+q+r)))
    ev du ?_ ?_ ?_ ?_ ed nd (by ring)
  all_goals
    intro H
    simp only [map_add,map_neg,map_zero,leibniz,smul_eq_mul,l H,m H,n H,hd H,ed]
    ring
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Derivation
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Mark (F : Type*) := (F × F) × (F × F)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def area (p q r : Mark L) :=
  (p.1.1-q.1.1)*(r.1.2-q.1.2) - (p.1.2-q.1.2)*(r.1.1-q.1.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pitch (p q r : Mark L) :=
  p.2.1*(r.1.1-q.1.1) + p.2.2*(r.1.2-q.1.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Join (p q r : Mark L) : Prop where
  inc : area p q r = 0
  pq : p.1.1 ≠ q.1.1
  pr : p.1.1 ≠ r.1.1
  qr : q.1.1 ≠ r.1.1
  left : pitch p q r ≠ 0
  center : pitch q p r ≠ 0
  right : pitch r q p ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Rest (H : Derivation K L L) (p : Mark L) :=
  H p.1.1 = 0 ∧ H p.1.2 = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Quiet (H : Derivation K L L) (p : Mark L) :=
  Rest H p ∧ H p.2.1 = 0 ∧ H p.2.2 = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Guided (K : Type*) [Field K] [Algebra K L] (p : Mark L) : Prop where
  normal : ∀ H : Derivation K L L, p.2.1 * H p.1.1 + p.2.2 * H p.1.2 = 0
  still : ∀ H : Derivation K L L, Rest H p → Quiet H p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Speed (H : Derivation K L L) (p : Mark L) (s : L) : Prop where
  fst : H p.1.1 = -p.2.2 * s
  snd : H p.1.2 = p.2.1 * s
variable {p q r : Mark L} {H : Derivation K L L} {s t : L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Join.flip (j : Join p q r) : Join r q p := by
  refine ⟨?_,Ne.symm j.qr,Ne.symm j.pr,Ne.symm j.pq,j.right,?_,j.left⟩
  · have := j.inc
    unfold area at *
    linear_combination -this
  intro e
  apply j.center
  unfold pitch at *
  linear_combination -e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Guided.speed (g : Guided K p) (j : Join p q r) (H : Derivation K L L) :
    ∃ s, Speed H p s := by
  have e := g.normal H
  by_cases h : p.2.1 = 0
  · have z : p.2.2 ≠ 0 := by
      intro b
      apply j.left
      simp [pitch,h,b]
    rw [h,zero_mul,zero_add] at e
    refine ⟨-H p.1.1/p.2.2,?_,?_⟩
    · field_simp
    · rw [h,zero_mul]
      exact (mul_eq_zero.mp e).resolve_left z
  refine ⟨H p.1.2/p.2.1,?_,?_⟩
  · field_simp
    linear_combination e
  field_simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Match (p q r : Mark L) (s t : L) :=
  pitch p q r * s = pitch r q p * t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Join.speeds (j : Join p q r) (l : Speed H p s) (m : Rest H q)
    (n : Speed H r t) : Match p q r s t := by
  have e := congrArg H j.inc
  simp only [area,map_sub,leibniz,smul_eq_mul,l.fst,l.snd,m.1,m.2,n.fst,n.snd,map_zero] at e
  unfold Match pitch
  linear_combination -e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Join.pivot_rest (j : Join p q r) (g : Guided K q)
    (hp : Rest H p) (hr : Rest H r) : Rest H q := by
  have e := congrArg H j.inc
  simp only [area,map_sub,leibniz,smul_eq_mul,hp.1,hp.2,hr.1,hr.2,map_zero] at e
  have a := g.normal H
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_left j.center
    unfold pitch
    linear_combination (r.1.1-p.1.1)*a - q.2.2*e
  refine (mul_eq_zero.mp ?_).resolve_left j.center
  unfold pitch
  linear_combination (r.1.2-p.1.2)*a + q.2.1*e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Match.rest (e : Match p q r s t) (j : Join p q r)
    (a : Quiet H p) (b : Rest H q) (c : Quiet H r) (h : H t = 0) : H s = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left j.left
  have w := congrArg H e
  simp only [pitch,leibniz,map_add,map_sub,smul_eq_mul,a.1.1,a.1.2,a.2.1,a.2.2,
    b.1,b.2,c.1.1,c.1.2,c.2.1,c.2.2,h] at w
  unfold pitch
  linear_combination w
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Derivation
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cut (u v : L) (p : Mark L) := p.1.2 = u*p.1.1+v
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def normAt (u : L) (p : Mark L) := p.2.1+u*p.2.2
variable {p q r : Mark L} {u v : L} {H E : Derivation K L L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Join.chart (j : Join p q r) :
    ∃ u v, cut u v p ∧ cut u v q ∧ cut u v r := by
  let u := (p.1.2-q.1.2)/(p.1.1-q.1.1)
  refine ⟨u,q.1.2-u*q.1.1,?_,?_,?_⟩
  · unfold cut u
    have := sub_ne_zero.mpr j.pq
    field_simp
    ring
  · unfold cut
    ring
  unfold cut u
  have := sub_ne_zero.mpr j.pq
  have e := j.inc
  unfold area at e
  field_simp
  linear_combination e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pitch_eq (p : Mark L) (cq : cut u v q) (cr : cut u v r) :
    pitch p q r = normAt u p * (r.1.1-q.1.1) := by
  unfold cut at cq cr
  unfold pitch normAt
  rw [cr,cq]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma normal_ne (e : pitch p q r ≠ 0) (cq : cut u v q) (cr : cut u v r) :
    normAt u p ≠ 0 := by
  rw [pitch_eq p cq cr] at e
  exact left_ne_zero_of_mul e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cut.rule (cp : cut u v p) (g : Guided K p) (H : Derivation K L L) :
    normAt u p * H p.1.1 = -p.2.2 * (p.1.1 * H u + H v) := by
  have e := congrArg H cp
  rw [map_add,leibniz,smul_eq_mul,smul_eq_mul] at e
  unfold normAt
  linear_combination g.normal H - p.2.2*e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def AssignPair (K : Type*) [Field K] [Algebra K L] (x y : L) :=
  ∀ a b : L, ∃ H : Derivation K L L, H x = a ∧ H y = b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma assign_line (f : AssignPair K p.1.1 r.1.1) (j : Join p q r)
    (g : Guided K p) (l : Guided K r)
    (cp : cut u v p) (cq : cut u v q) (cr : cut u v r) : AssignPair K u v := by
  have np := normal_ne j.left cq cr
  have nr := normal_ne j.right cq cp
  obtain ⟨F,f1,f2⟩ := f 1 1
  have np' : p.2.2 ≠ 0 := by
    intro e
    apply np
    have h := cp.rule g F
    rwa [f1,mul_one,e,neg_zero,zero_mul] at h
  have nr' : r.2.2 ≠ 0 := by
    intro e
    apply nr
    have h := cr.rule l F
    rwa [f2,mul_one,e,neg_zero,zero_mul] at h
  intro a b
  obtain ⟨H,hp,hr⟩ := f ((-p.2.2*(p.1.1*a+b))/normAt u p) ((-r.2.2*(r.1.1*a+b))/normAt u r)
  have e := cp.rule g H
  have t := cr.rule l H
  rw [hp,mul_div_cancel₀ _ np] at e
  rw [hr,mul_div_cancel₀ _ nr] at t
  have e1 := mul_left_cancel₀ (neg_ne_zero.mpr np') e
  have e2 := mul_left_cancel₀ (neg_ne_zero.mpr nr') t
  have a' : H u = a := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr j.pr))
    linear_combination e2 - e1
  exact ⟨H,a',by rw [a'] at e1; exact (add_left_cancel e1).symm⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma along_cut (ev : Vertical u v E) (cp : cut u v p) (g : Guided K p)
    (ne : normAt u p ≠ 0) : Along u v E p.1.1 := by
  intro H
  apply mul_left_cancel₀ ne
  have e := cp.rule g E
  rw [ev.eu,ev.ev,mul_zero,zero_add,mul_one] at e
  linear_combination cp.rule g H - (p.1.1 * H u + H v)*e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def attached (K : Type*) [Field K] [Algebra K L] (p : Mark L) (s : L) :=
  ∀ H : Derivation K L L, Rest H p → H s = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma link_cut {s : L} (ev : Vertical u v E) (cp : cut u v p) (g : Guided K p)
    (ne : normAt u p ≠ 0) (hs : attached K p s) (ns : s ≠ 0) :
    Link u v E (p.1.1 * (normAt u p * s)⁻¹) ((normAt u p * s)⁻¹) := by
  intro H
  let k := p.1.1*H u + H v
  let M := H - k • E
  have a : M p.1.1 = 0 := by
    change H p.1.1 - k * E p.1.1 = 0
    exact sub_eq_zero.mpr (along_cut ev cp g ne H)
  have b : M p.1.2 = 0 := by
    have e := congrArg M cp
    rw [map_add,leibniz,smul_eq_mul,smul_eq_mul,a] at e
    change M p.1.2 = u*0 + p.1.1*(H u-k*E u) + (H v-k*E v) at e
    rw [e,ev.eu,ev.ev]
    unfold k
    ring
  have e := g.still M ⟨a,b⟩
  have eq : M ((normAt u p * s)⁻¹) = H u * (normAt u p * s)⁻¹ * E p.1.1 := by
    have eu : M u = H u := by
      change H u-k*E u = H u
      rw [ev.eu,mul_zero,sub_zero]
    have r := cp.rule g E
    rw [ev.eu,ev.ev,mul_zero,zero_add,mul_one] at r
    have eq : M (normAt u p) = -normAt u p * E p.1.1 * H u := by
      unfold normAt
      rw [map_add,leibniz,e.2.1,e.2.2,eu,smul_eq_mul,smul_eq_mul]
      unfold normAt at r
      linear_combination H u*r
    rw [leibniz_inv,leibniz,eq,hs M ⟨a,b⟩,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  change H _ - k * E _ = _ at eq
  rw [leibniz,smul_eq_mul,smul_eq_mul]
  unfold k at eq
  linear_combination eq
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Derivation
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {p q r w : Mark L} {s t : L} {u v : L} {E : Derivation K L L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Link.neg (a : Link u v E s t) : Link u v E (-s) (-t) := by
  intro H
  rw [map_neg,map_neg,map_neg,a H]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Match.flip (a : Match p q r s t) : Match r q p t s := Eq.symm a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Match.attach (f : Match p q r s t) (j : Join p q r)
    (a : Guided K p) (b : Guided K q)
    (c : ∀ H : Derivation K L L, Quiet H r) (h : Fixed K t) : attached K p s := by
  intro H hp
  exact f.rest j (a.still H hp) (j.pivot_rest b hp (c H).1) (c H) (h H)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Match.balance (a : Match p q r s t)
    (j : Join p q r) (cp : cut u v p) (cq : cut u v q) (cr : cut u v r)
    (ns : s ≠ 0) (nt : t ≠ 0) :
    (p.1.1-q.1.1)*(normAt u p*s)⁻¹ + (r.1.1-q.1.1)*(-(normAt u r*t)⁻¹) = 0 := by
  have np := normal_ne j.left cq cr
  have nr := normal_ne j.right cq cp
  unfold Match at a
  rw [pitch_eq _ cq cr,pitch_eq _ cq cp] at a
  field_simp
  linear_combination -a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cubic_of_match [CharZero L] (j : Join p q r)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (ns : s ≠ 0) (nt : t ≠ 0) (a : attached K p s) (b : attached K r t)
    (e : Match p q r s t) : CubicAt K p.1.1 p.1.2 := by
  obtain ⟨u,v,cp,cq,cr⟩ := j.chart
  have pair := assign_line x j g m cp cq cr
  obtain ⟨E,eu,ev⟩ := pair 0 1
  obtain ⟨D,du,_⟩ := pair 1 0
  have vert : Vertical u v E := ⟨eu,ev⟩
  have np := normal_ne j.left cq cr
  have nq := normal_ne j.center cp cr
  have nr := normal_ne j.right cq cp
  have bc := e.balance j cp cq cr ns nt
  have d := (link_cut vert cr m nr b nt).neg
  rw [← mul_neg] at d
  rw [show p.1.2 = u*p.1.1+v from cp]
  exact inverse_abel vert ⟨D,du⟩ (along_cut vert cp g np)
    (along_cut vert cq l nq) (along_cut vert cr m nr) j.pq j.pr
    (inv_ne_zero (mul_ne_zero np ns)) (link_cut vert cp g np a ns) d bc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Corner (p q r d b w z : Mark L) (s t i j : L) : Prop where
  base : Join p q r
  west : Join p d w
  east : Join r b z
  ns : s ≠ 0
  nt : t ≠ 0
  agree : Match p q r s t
  left : Match p d w s i
  right : Match r b z t j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Corner.cubic [CharZero L] {d b z : Mark L} {i j : L}
    (o : Corner p q r d b w z s t i j)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (gd : Guided K d) (gb : Guided K b)
    (cw : ∀ H : Derivation K L L, Quiet H w)
    (cz : ∀ H : Derivation K L L, Quiet H z)
    (ci : Fixed K i) (cj : Fixed K j) : CubicAt K p.1.1 p.1.2 :=
  cubic_of_match o.base x g l m o.ns o.nt (o.left.attach o.west g gd cw ci)
    (o.right.attach o.east m gb cz cj) o.agree
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cubic {R : Type*} [CommRing R] (a b c d e f g h i j : R) : MvPolynomial (Fin 2) R :=
  C a + C b * X 0 + C c * X 1 + C d * X 0^2 + C e * (X 0*X 1) + C f * X 1^2 +
    C g * X 0^3 + C h * (X 0^2*X 1) + C i * (X 0*X 1^2) + C j * X 1^3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma deg3 {R : Type*} [CommRing R] (a b c d e f g h i j : R) :
    (cubic a b c d e f g h i j).totalDegree ≤ 3 := by
  have add {p q : MvPolynomial (Fin 2) R} (g : p.totalDegree ≤ 3) (h : q.totalDegree ≤ 3) :
      (p + q).totalDegree ≤ 3 := (totalDegree_add ..).trans (max_le g h)
  have mul (c : R) {p : MvPolynomial (Fin 2) R} (h : p.totalDegree ≤ 3) :
      (C c * p).totalDegree ≤ 3 := (totalDegree_mul ..).trans (by simpa using h)
  have x (i : Fin 2) (a : ℕ) : (X i ^ a : MvPolynomial (Fin 2) R).totalDegree ≤ a := by
    cases subsingleton_or_nontrivial R with
    | inl h => rw [Subsingleton.elim ((X i)^a : MvPolynomial (Fin 2) R) 0]; simp
    | inr h => simp
  have y (a b : ℕ) (hab : a+b ≤ 3) :
      ((X 0)^a*(X 1)^b : MvPolynomial (Fin 2) R).totalDegree ≤ 3 :=
    (totalDegree_mul ..).trans ((Nat.add_le_add (x _ _) (x _ _)).trans hab)
  exact add (add (add (add (add (add (add (add (add (by simp) (mul b (by
    simpa only [pow_one] using (x 0 1).trans (show 1 ≤ 3 by decide)))) (mul c (by
    simpa only [pow_one] using (x 1 1).trans (show 1 ≤ 3 by decide))))
    (mul d ((x 0 2).trans (by decide)))) (mul e (by simpa only [pow_one] using y 1 1 (by decide))))
    (mul f ((x 1 2).trans (by decide)))) (mul g (x 0 3)))
    (mul h (by simpa only [pow_one] using y 2 1 (by decide))))
    (mul i (by simpa only [pow_one] using y 1 2 (by decide)))) (mul j (x 1 3))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma val_cubic (a b c d e f g h i j x y : ℝ) :
    value (cubic a b c d e f g h i j) (x,y) =
      a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3 := by
  simp [value,cubic,atPt,mul_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cubic_ne {a b c d e f g h i j : ℝ} (n : g ≠ 0 ∨ h ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0) :
    cubic a b c d e f g h i j ≠ 0 := by
  intro z
  have ev (x y : ℝ) := (val_cubic a b c d e f g h i j x y).symm
  simp only [z,value,map_zero] at ev
  have v (t : ℝ) : g + h*t + i*t^2 + j*t^3 = 0 := by
    linear_combination (ev 3 (3*t) - 3 * ev 2 (2*t) + 3 * ev 1 t - ev 0 0)/6
  have e := v 0
  have o := v 1
  have u := v (-1)
  have w := v 2
  rcases n with n|n|n|n <;> apply n <;> linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pass_cubic {x y : Tests → ℝ} (h : CubicAt Base (sample x) (sample y)) :
    ∃ F : Family, F.totalDegree ≤ 3 ∧
      ∀ᶠ s in along, spec F (cost s) ≠ 0 ∧ value (spec F (cost s)) (x s,y s) = 0 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,fa,fb,fc,fd,fe,ff,fg,fh,fi,fj,nz,eq⟩ := h
  obtain ⟨a,rfl⟩ := fixed_down fa
  obtain ⟨b,rfl⟩ := fixed_down fb
  obtain ⟨c,rfl⟩ := fixed_down fc
  obtain ⟨d,rfl⟩ := fixed_down fd
  obtain ⟨e,rfl⟩ := fixed_down fe
  obtain ⟨f,rfl⟩ := fixed_down ff
  obtain ⟨g,rfl⟩ := fixed_down fg
  obtain ⟨h,rfl⟩ := fixed_down fh
  obtain ⟨i,rfl⟩ := fixed_down fi
  obtain ⟨j,rfl⟩ := fixed_down fj
  refine ⟨cubic a b c d e f g h i j,deg3 ..,?_⟩
  have ev : ∀ᶠ s in along,
      a (cost s) + b (cost s)*x s + c (cost s)*y s + d (cost s)*x s^2 +
      e (cost s)*x s*y s + f (cost s)*y s^2 + g (cost s)*x s^3 +
      h (cost s)*x s^2*y s + i (cost s)*x s*y s^2 + j (cost s)*y s^3 = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp eq
  have nt (f : ℕ → ℝ) (h : sample (f ∘ cost) ≠ 0) :
      ∀ᶠ s in along, f (cost s) ≠ 0 := by
    apply (Ultrafilter.eventually_not (f := observer)).mpr
    intro e
    apply h
    exact (Germ.coe_eq (g := fun _ => 0)).mpr e
  have n : ∀ᶠ s in along, g (cost s) ≠ 0 ∨ h (cost s) ≠ 0 ∨ i (cost s) ≠ 0 ∨ j (cost s) ≠ 0 := by
    rcases nz with n|n|n|n
    · exact (nt _ n).mono fun _ hs => .inl hs
    · exact (nt _ n).mono fun _ hs => .inr (.inl hs)
    · exact (nt _ n).mono fun _ hs => .inr (.inr (.inl hs))
    exact (nt _ n).mono fun _ hs => .inr (.inr (.inr hs))
  filter_upwards [n,ev] with s ns es
  have hs : spec (cubic a b c d e f g h i j) (cost s) =
      cubic (a (cost s)) (b (cost s)) (c (cost s)) (d (cost s)) (e (cost s))
        (f (cost s)) (g (cost s)) (h (cost s)) (i (cost s)) (j (cost s)) := by
    simp [spec,cubic]
  rw [hs,val_cubic]
  exact ⟨cubic_ne ns, es⟩
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Local
open OrchardRoots.Web
open scoped Classical
noncomputable section
open Derivation
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def formula (a b c d e f g h i j x y : L) :=
  a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Simul (K : Type*) [Field K] [Algebra K L] (x y s t z w : L) :=
  ∃ a b c d e f g h i j : L,
    Fixed K a ∧ Fixed K b ∧ Fixed K c ∧ Fixed K d ∧ Fixed K e ∧ Fixed K f ∧
    Fixed K g ∧ Fixed K h ∧ Fixed K i ∧ Fixed K j ∧
    (g ≠ 0 ∨ h ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0) ∧
    formula a b c d e f g h i j x y = 0 ∧
    formula a b c d e f g h i j s t = 0 ∧
    formula a b c d e f g h i j z w = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2600000 in
theorem descend_all [CharZero L] {a b c d u v x p q : L} {E : Derivation K L L}
    (ev : Vertical u v E) (du : ∃ H : Derivation K L L, H u = 1)
    (ha : Link u v E 0 a) (hb : Link u v E a b) (hc : Link u v E b c)
    (hd : Link u v E c d) (ed : E d = 0) (nd : d ≠ 0)
    (root : a + b*x + c*x^2 + d*x^3 = 0) (root' : a + b*p + c*p^2 + d*p^3 = 0)
    (root'' : a + b*q + c*q^2 + d*q^3 = 0) :
    Simul K x (u*x+v) p (u*p+v) q (u*q+v) := by
  have ec := hd.stop ev du ed
  have eb := (hc.shift ev).stop ev du ec
  have ea := ((hb.shift ev).shift ev).stop ev du eb
  have ha' := ha.shift ev
  have ha'' := ha'.shift ev
  have ha''' := ha''.shift ev
  have hb' := hb.shift ev
  have hb'' := hb'.shift ev
  have hc' := hc.shift ev
  refine ⟨6*a - 6*v*E a + 3*v*v*E (E a) - v*v*v*E (E (E a)),
    6*b - 6*v*E b + 3*v*v*E (E b) - 6*u*E a + 6*u*v*E (E a) - 3*u*v*v*E (E (E a)),
    6*E a - 6*v*E (E a) + 3*v*v*E (E (E a)),
    6*c - 6*v*E c - 6*u*E b + 6*u*v*E (E b) + 3*u*u*E (E a) - 3*u*u*v*E (E (E a)),
    6*E b - 6*v*E (E b) - 6*u*E (E a) + 6*u*v*E (E (E a)),
    3*E (E a) - 3*v*E (E (E a)),
    6*d - 6*u*E c + 3*u*u*E (E b) - u*u*u*E (E (E a)),
    6*E c - 6*u*E (E b) + 3*u*u*E (E (E a)),
    3*E (E b) - 3*u*E (E (E a)), E (E (E a)), ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_11 =>
    by_contra! h
    obtain ⟨g,h,i,j⟩ := h
    apply nd
    linear_combination g/6 + u*h/6 + u^2*i/6 + u^3*j/6
  case refine_12 =>
    unfold formula
    exact ⟨by linear_combination 6 * root, by linear_combination 6 * root',
      by linear_combination 6 * root''⟩
  all_goals
    intro H
    simp only [map_add,map_sub,leibniz,smul_eq_mul,vanish_ofNat H 6,vanish_ofNat H 3,ha H,ha' H,ha'' H,
      ha''' H,hb H,hb' H,hb'' H,hc H,hc' H,hd H,ed,ec,eb,ea,map_zero]
    ring
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open OrchardRoots.Web
open scoped Classical
noncomputable section
open Derivation
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
section
variable {E : Derivation K L L} {u v p q r s t w : L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 1250000 in
theorem abel_all [CharZero L] (ev : Vertical u v E)
    (du : ∃ H : Derivation K L L, H u = 1)
    (l : Along u v E p) (m : Along u v E q) (n : Along u v E r)
    (pq : p ≠ q) (pr : p ≠ r) (nz : s ≠ 0)
    (a : Link u v E (p*s) s) (c : Link u v E (r*w) w)
    (balance : (p-q)*s + (r-q)*w = 0) : Simul K p (u*p+v) q (u*q+v) r (u*r+v) := by
  let t := -s-w
  have zero : s+t+w=0 := by unfold t; ring
  have one : p*s+q*t+r*w=0 := by unfold t; linear_combination balance
  obtain ⟨d,nd,ed,hd⟩ := scale_exists du l m n pq pr nz a
    (last_weight a c zero one) c zero one
  refine descend_all (a := -(d*p*q*r)) (b := d*(p*q+p*r+q*r)) (c := -(d*(p+q+r)))
    ev du ?_ ?_ ?_ ?_ ed nd (by ring) (by ring) (by ring)
  all_goals
    intro H
    simp only [map_add,map_neg,map_zero,leibniz,smul_eq_mul,l H,m H,n H,hd H,ed]
    ring
end
variable {p q r w : Mark L} {s t : L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem match_all [CharZero L] (j : Join p q r)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (ns : s ≠ 0) (nt : t ≠ 0) (a : attached K p s) (b : attached K r t)
    (e : Match p q r s t) : Simul K p.1.1 p.1.2 q.1.1 q.1.2 r.1.1 r.1.2 := by
  obtain ⟨u,v,cp,cq,cr⟩ := j.chart
  have pair := assign_line x j g m cp cq cr
  obtain ⟨E,eu,ev⟩ := pair 0 1
  obtain ⟨D,du,_⟩ := pair 1 0
  have vert : Vertical u v E := ⟨eu,ev⟩
  have np := normal_ne j.left cq cr
  have nq := normal_ne j.center cp cr
  have nr := normal_ne j.right cq cp
  have bc := e.balance j cp cq cr ns nt
  have d := (link_cut vert cr m nr b nt).neg
  rw [← mul_neg] at d
  rw [show p.1.2 = u*p.1.1+v from cp, show q.1.2 = u*q.1.1+v from cq,
    show r.1.2 = u*r.1.1+v from cr]
  exact abel_all vert ⟨D,du⟩ (along_cut vert cp g np)
    (along_cut vert cq l nq) (along_cut vert cr m nr) j.pq j.pr
    (inv_ne_zero (mul_ne_zero np ns)) (link_cut vert cp g np a ns) d bc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem corner_all [CharZero L] {d b z : Mark L} {i j : L}
    (o : Corner p q r d b w z s t i j)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (gd : Guided K d) (gb : Guided K b)
    (cw : ∀ H : Derivation K L L, Quiet H w)
    (cz : ∀ H : Derivation K L L, Quiet H z)
    (ci : Fixed K i) (cj : Fixed K j) : Simul K p.1.1 p.1.2 q.1.1 q.1.2 r.1.1 r.1.2 :=
  match_all o.base x g l m o.ns o.nt (o.left.attach o.west g gd cw ci)
    (o.right.attach o.east m gb cz cj) o.agree
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Local
open Motion Web Finset MvPolynomial Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pass_all {x y u v p q : Tests → ℝ}
    (h : Simul Base (sample x) (sample y) (sample u) (sample v) (sample p) (sample q)) :
    ∃ F : Family, F.totalDegree ≤ 3 ∧
      ∀ᶠ s in along, spec F (cost s) ≠ 0 ∧ value (spec F (cost s)) (x s,y s) = 0 ∧
        value (spec F (cost s)) (u s,v s) = 0 ∧ value (spec F (cost s)) (p s,q s) = 0 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,fa,fb,fc,fd,fe,ff,fg,fh,fi,fj,nz,e₁,e₂,e₃⟩ := h
  obtain ⟨a,rfl⟩ := fixed_down fa
  obtain ⟨b,rfl⟩ := fixed_down fb
  obtain ⟨c,rfl⟩ := fixed_down fc
  obtain ⟨d,rfl⟩ := fixed_down fd
  obtain ⟨e,rfl⟩ := fixed_down fe
  obtain ⟨f,rfl⟩ := fixed_down ff
  obtain ⟨g,rfl⟩ := fixed_down fg
  obtain ⟨h,rfl⟩ := fixed_down fh
  obtain ⟨i,rfl⟩ := fixed_down fi
  obtain ⟨j,rfl⟩ := fixed_down fj
  refine ⟨cubic a b c d e f g h i j,deg3 ..,?_⟩
  have van {x y : Tests → ℝ}
      (z : formula (sample (a ∘ cost)) (sample (b ∘ cost)) (sample (c ∘ cost))
        (sample (d ∘ cost)) (sample (e ∘ cost)) (sample (f ∘ cost)) (sample (g ∘ cost))
        (sample (h ∘ cost)) (sample (i ∘ cost)) (sample (j ∘ cost)) (sample x) (sample y) = 0) : ∀ᶠ s in along,
      a (cost s) + b (cost s)*x s + c (cost s)*y s + d (cost s)*x s^2 +
      e (cost s)*x s*y s + f (cost s)*y s^2 + g (cost s)*x s^3 +
      h (cost s)*x s^2*y s + i (cost s)*x s*y s^2 + j (cost s)*y s^3 = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp z
  have nt (f : ℕ → ℝ) (h : sample (f ∘ cost) ≠ 0) :
      ∀ᶠ s in along, f (cost s) ≠ 0 := by
    apply (Ultrafilter.eventually_not (f := observer)).mpr
    intro e
    apply h
    exact (Germ.coe_eq (g := fun _ => 0)).mpr e
  have n : ∀ᶠ s in along, g (cost s) ≠ 0 ∨ h (cost s) ≠ 0 ∨ i (cost s) ≠ 0 ∨ j (cost s) ≠ 0 := by
    rcases nz with n|n|n|n
    · exact (nt _ n).mono fun _ hs => .inl hs
    · exact (nt _ n).mono fun _ hs => .inr (.inl hs)
    · exact (nt _ n).mono fun _ hs => .inr (.inr (.inl hs))
    exact (nt _ n).mono fun _ hs => .inr (.inr (.inr hs))
  filter_upwards [n,van e₁,van e₂,van e₃] with s ns h₁ h₂ h₃
  have hs : spec (cubic a b c d e f g h i j) (cost s) =
      cubic (a (cost s)) (b (cost s)) (c (cost s)) (d (cost s)) (e (cost s))
        (f (cost s)) (g (cost s)) (h (cost s)) (i (cost s)) (j (cost s)) := by
    simp [spec,cubic]
  rw [hs,val_cubic,val_cubic,val_cubic]
  exact ⟨cubic_ne ns,h₁,h₂,h₃⟩
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type} {X : Set I} {m : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Cover (m : ℕ) (S : Set I) (p r : I → P) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ m ∧
    ∃ B : Finset Curve, B.card ≤ m ∧ (∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) ∧
      ∀ a ∈ S, value F ((p a).1,(r a).1) = 0 ∨ ∃ G ∈ B, value G (p a) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def smallList (s : Tests) : Tests :=
  s.filter fun F => 0 < F.totalDegree ∧ F.totalDegree ≤ 3 ∧ spec F (cost s) ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma small_bound (s : Tests) : (smallList s).card ≤ cost s := by
  have h (F) (hf : F ∈ smallList s) : 1 ≤ F.totalDegree := (Finset.mem_filter.mp hf).2.1
  calc
    _ = ∑ _ ∈ smallList s, 1 := by simp
    _ ≤ ∑ F ∈ smallList s, F.totalDegree := Finset.sum_le_sum h
    _ ≤ cost s := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma select_pair (p r : I → P) (s : Tests) (h : ¬ Cover (cost s) X p r) :
    ∃ a ∈ X, ∀ F ∈ s, spec F (cost s) ≠ 0 →
      value (spec F (cost s)) ((p a).1,(r a).1) ≠ 0 ∧
      (F.totalDegree ≤ 3 → value (spec F (cost s)) (p a) ≠ 0) := by
  let T := s.filter fun F => spec F (cost s) ≠ 0
  let A := ∏ F ∈ T, spec F (cost s)
  let B := (smallList s).image fun F => spec F (cost s)
  have deg (F : Family) : (spec F (cost s)).totalDegree ≤ F.totalDegree :=
    Finset.sup_mono (support_map_subset (Pi.evalRingHom (fun _ : ℕ => ℝ) (cost s)) F)
  have nz : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have small : A.totalDegree ≤ cost s := by
    refine (totalDegree_finsetProd T _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => deg i)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset ..))
  by_contra! bad
  refine h ⟨A,nz,small,B,Finset.card_image_le.trans (small_bound s),?_,?_⟩
  · intro G hG
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨_,_,sf,ng⟩ := Finset.mem_filter.mp hF
    exact ⟨ng,(deg F).trans sf⟩
  intro a ha
  obtain ⟨F,hF,nF,e⟩ := bad a ha
  by_cases v : value (spec F (cost s)) ((p a).1,(r a).1) = 0
  · left
    unfold value A
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hF,nF⟩) v
  obtain ⟨sd,hit⟩ := e v
  have pos : 0 < F.totalDegree := by
    by_contra! t
    have hz := totalDegree_eq_zero_iff_eq_C.mp ((deg F).trans t |>.antisymm (Nat.zero_le _))
    rw [hz] at hit nF
    simp only [value,eval_C] at hit
    exact nF (by rw [hit,map_zero])
  exact .inr ⟨_,Finset.mem_image.mpr ⟨F,Finset.mem_filter.mpr ⟨hF,pos,sd,nF⟩,rfl⟩,hit⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem escape_pair (p r : I → P) (S : ℕ → Set I)
    (h : ∀ m, ¬ Cover m (S m) p r) :
    ∃ a : Tests → I, (∀ s, a s ∈ S (cost s)) ∧
      AssignPair Base (sample fun s => (p (a s)).1) (sample fun s => (r (a s)).1) ∧
      ¬ CubicAt Base (sample fun s => (p (a s)).1) (sample fun s => (p (a s)).2) := by
  choose a ha good using fun s => select_pair p r s (h (cost s))
  refine ⟨a,ha,?_,?_⟩
  · let x (s : Tests) := atPt ((p (a s)).1,(r (a s)).1)
    have ind : AlgebraicIndependent Base (fun i => sample fun s => x s i) := by
      refine algebraicIndependent_iff.mpr ?_
      intro F zero
      obtain ⟨F,rfl⟩ := map_surjective param onto F
      rw [pass x] at zero
      have he : ∀ᶠ s in along, eval (x s) (spec F (cost s)) = 0 :=
        (Germ.coe_eq (g := fun _ => 0)).mp zero
      ext m
      rw [coeff_map,MvPolynomial.coeff_zero]
      change sample (F.coeff m ∘ cost) = sample (fun _ => 0)
      apply Germ.coe_eq.mpr
      filter_upwards [he,test F] with s hs hf
      have e : spec F (cost s) = 0 := by
        by_contra ns
        exact (good s F hf ns).1 hs
      have h' := congrArg (coeffLegacy m) e
      rw [coeffLegacy,spec,coeff_map,coeffLegacy,MvPolynomial.coeff_zero] at h'
      exact h'
    intro v w
    obtain ⟨H,hH⟩ := assign ind ![v,w]
    exact ⟨H,hH 0,hH 1⟩
  intro ca
  obtain ⟨F,sm,hf⟩ := pass_cubic ca
  obtain ⟨s,⟨ng,eg⟩,mem⟩ := (hf.and (test F)).exists
  exact (good s F mem ng).2 sm eg
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma fixed_support (d : ℕ) : ∃ S : Finset (Fin 2 →₀ ℕ), ∀ f : Curve,
    f.totalDegree ≤ d → f.support ⊆ S := by
  let A := Finset.range (d+1)
  refine ⟨(A ×ˢ A).image fun w => Finsupp.single 0 w.1 + Finsupp.single 1 w.2,?_⟩
  intro f small m hm
  have h := (le_totalDegree hm).trans small
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
  refine Finset.mem_image.mpr ⟨(m 0,m 1),?_,?_⟩
  · simp only [Finset.mem_product,A,Finset.mem_range]
    omega
  ext i
  fin_cases i <;> simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_curves {d : ℕ} (f : ℕ → Curve) (e : ∀ n, (f n).totalDegree ≤ d) :
    ∃ F : Family, ∀ n, spec F n = f n := by
  obtain ⟨S,hS⟩ := fixed_support d
  refine ⟨∑ m ∈ S, monomial m (fun n => (f n).coeff m),?_⟩
  intro n
  ext m
  simp only [spec,coeff_map,coeff_sum,coeff_monomial,Finset.sum_ite_eq']
  by_cases h : m ∈ S
  · simp [h]
  have g := notMem_support_iff.mp (mt (@hS (f n) (e n) m) h)
  simp [h,g]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def mark (F : Curve) (p : P) : Mark ℝ :=
  (p,(value (pderiv 0 F) p,value (pderiv 1 F) p))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def meets (F : Curve) (p : Mark ℝ) := value F p.1 = 0 ∧ p = mark F p.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def takeMark (p : Tests → Mark ℝ) : Mark Limit :=
  ((sample fun s => (p s).1.1,sample fun s => (p s).1.2),
    (sample fun s => (p s).2.1,sample fun s => (p s).2.2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma quiet_const (p : ℕ → Mark ℝ) (H : Derivation Base Limit Limit) :
    Quiet H (takeMark (p ∘ cost)) :=
  ⟨⟨fixed_sample (fun n => (p n).1.1) H,fixed_sample (fun n => (p n).1.2) H⟩,
    fixed_sample (fun n => (p n).2.1) H,fixed_sample (fun n => (p n).2.2) H⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def observe (p : Tests → Mark ℝ) (f : Family) :=
  sample fun s => value (spec f (cost s)) (p s).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma chain (p : Tests → Mark ℝ) (f : Family) (H : Derivation Base Limit Limit) :
    H (observe p f) =
      observe p (pderiv 0 f) * H (takeMark p).1.1 +
      observe p (pderiv 1 f) * H (takeMark p).1.2 := by
  have zero : observe p 0 = 0 := by simp [observe,spec,value]; rfl
  have add (a b : Family) : observe p (a+b) = observe p a + observe p b := by
    simp only [observe,spec,value,map_add]
    rfl
  have mul (a b : Family) : observe p (a*b) = observe p a * observe p b := by
    simp only [observe,spec,value,map_mul]
    rfl
  have one : observe p 1 = 1 := by simp only [observe,spec,value,map_one]; rfl
  have x0 : observe p (X 0) = (takeMark p).1.1 := by
    simp [observe,spec,value,atPt,takeMark]
  have x1 : observe p (X 1) = (takeMark p).1.2 := by
    simp [observe,spec,value,atPt,takeMark]
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C,pderiv_C,zero,zero_mul,zero_mul,zero_add]
    have h : observe p (C a) = sample (a ∘ cost) := by
      simp [observe,spec,value,Function.comp_def]
    rw [h]
    exact fixed_sample a H
  | add a b ha hb =>
    simp only [map_add,add,ha,hb]
    ring
  | mul_X a i h =>
    fin_cases i <;>
      simp only [Fin.zero_eta,Fin.mk_one,pderiv_X_self,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),add,mul,x0,x1,one,zero,Derivation.leibniz,
        smul_eq_mul,h] <;> ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem guide {d : ℕ} (f : ℕ → Curve) (small : ∀ n, (f n).totalDegree ≤ d)
    {p : Tests → Mark ℝ} (on : ∀ s, meets (f (cost s)) (p s)) :
    Guided Base (takeMark p) := by
  obtain ⟨F,h⟩ := lift_curves f small
  have eq : observe p F = 0 := by
    apply (Germ.coe_eq (g := fun _ => 0)).mpr
    exact Eventually.of_forall fun s => by simp only [h]; exact (on s).1
  have fst : (takeMark p).2.1 = observe p (pderiv 0 F) := by
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun s => ?_
    have e := congrArg (fun v : Mark ℝ => v.2.1) (on s).2
    simp only [← h,mark,spec,pderiv_map] at e
    exact e
  have snd : (takeMark p).2.2 = observe p (pderiv 1 F) := by
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun s => ?_
    have e := congrArg (fun v : Mark ℝ => v.2.2) (on s).2
    simp only [← h,mark,spec,pderiv_map] at e
    exact e
  constructor
  · intro H
    rw [fst,snd,← chain,eq,map_zero]
  intro H hp
  refine ⟨hp,?_,?_⟩
  · rw [fst,chain,hp.1,hp.2,mul_zero,mul_zero,zero_add]
  rw [snd,chain,hp.1,hp.2,mul_zero,mul_zero,zero_add]
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Filter
open scoped Classical
noncomputable section
variable {p q r : Tests → Mark ℝ} {s t : Tests → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma across_eq {x y : Tests → ℝ} (e : ∀ i, x i = y i) : sample x = sample y :=
  Germ.coe_eq.mpr (Eventually.of_forall e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma across_ne {x y : Tests → ℝ} (e : ∀ i, x i ≠ y i) : sample x ≠ sample y := by
  intro g
  obtain ⟨i,h⟩ := (Germ.coe_eq.mp g).exists
  exact e i h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma across_nz {x : Tests → ℝ} (e : ∀ i, x i ≠ 0) : sample x ≠ 0 :=
  across_ne (y := fun _ => 0) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma across_join (a : ∀ i, Join (p i) (q i) (r i)) :
    Join (takeMark p) (takeMark q) (takeMark r) :=
  ⟨across_eq (x := fun i => area (p i) (q i) (r i)) (y := fun _ => 0) (fun i => (a i).inc),
    across_ne (x := fun i => (p i).1.1) (y := fun i => (q i).1.1) (fun i => (a i).pq),
    across_ne (x := fun i => (p i).1.1) (y := fun i => (r i).1.1) (fun i => (a i).pr),
    across_ne (x := fun i => (q i).1.1) (y := fun i => (r i).1.1) (fun i => (a i).qr),
    across_nz (x := fun i => pitch (p i) (q i) (r i)) (fun i => (a i).left),
    across_nz (x := fun i => pitch (q i) (p i) (r i)) (fun i => (a i).center),
    across_nz (x := fun i => pitch (r i) (q i) (p i)) (fun i => (a i).right)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma across_match (a : ∀ i, Match (p i) (q i) (r i) (s i) (t i)) :
    Match (takeMark p) (takeMark q) (takeMark r) (sample s) (sample t) :=
  across_eq (x := fun i => pitch (p i) (q i) (r i) * s i)
    (y := fun i => pitch (r i) (q i) (p i) * t i) a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma across_corner {d b w z : Tests → Mark ℝ} {x y : Tests → ℝ}
    (a : ∀ i, Corner (p i) (q i) (r i) (d i) (b i) (w i) (z i) (s i) (t i) (x i) (y i)) :
    Corner (takeMark p) (takeMark q) (takeMark r) (takeMark d) (takeMark b)
      (takeMark w) (takeMark z) (sample s) (sample t) (sample x) (sample y) :=
  ⟨across_join (fun i => (a i).base),across_join (fun i => (a i).west),
    across_join (fun i => (a i).east),across_nz (fun i => (a i).ns),
    across_nz (fun i => (a i).nt),across_match (fun i => (a i).agree),
    across_match (fun i => (a i).left),across_match (fun i => (a i).right)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Tip where
  p : Mark ℝ
  q : Mark ℝ
  r : Mark ℝ
  d : Mark ℝ
  b : Mark ℝ
  s : ℝ
  t : ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tips (P Q R D B : Curve) (w z : Mark ℝ) (i j : ℝ) : Set Tip :=
  {a | Corner a.p a.q a.r a.d a.b w z a.s a.t i j ∧
    meets P a.p ∧ meets Q a.q ∧ meets R a.r ∧ meets D a.d ∧ meets B a.b}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cover_corners (k : ℕ) : ∃ m : ℕ, ∀ P Q R D B : Curve,
    P.totalDegree ≤ k → Q.totalDegree ≤ k → R.totalDegree ≤ k →
    D.totalDegree ≤ k → B.totalDegree ≤ k →
    ∀ (w z : Mark ℝ) (i j : ℝ),
      Cover m (tips P Q R D B w z i j) (fun a => a.p.1) (fun a => a.r.1) := by
  by_contra! h
  choose P Q R D B hp hq hr hd hb w z i j H using h
  obtain ⟨a,ha,x,nc⟩ :=
    escape_pair _ _ (fun m => tips (P m) (Q m) (R m) (D m) (B m) (w m) (z m) (i m) (j m)) H
  have c : Corner (takeMark fun s => (a s).p) (takeMark fun s => (a s).q)
      (takeMark fun s => (a s).r) (takeMark fun s => (a s).d) (takeMark fun s => (a s).b)
      (takeMark (w ∘ cost)) (takeMark (z ∘ cost)) (sample fun s => (a s).s)
      (sample fun s => (a s).t) (sample (i ∘ cost)) (sample (j ∘ cost)) :=
    across_corner fun s => (ha s).1
  exact nc (c.cubic x (guide P hp fun s => (ha s).2.1) (guide Q hq fun s => (ha s).2.2.1)
    (guide R hr fun s => (ha s).2.2.2.1) (guide D hd fun s => (ha s).2.2.2.2.1)
    (guide B hb fun s => (ha s).2.2.2.2.2) (quiet_const w) (quiet_const z)
    (fixed_sample i) (fixed_sample j))
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Local
open Motion Web Finset MvPolynomial Filter
open scoped Classical
noncomputable section
variable {I : Type} {X : Set I} {m : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def AllOn (F : Curve) (p q r : P) :=
  value F p = 0 ∧ value F q = 0 ∧ value F r = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def JointCover (m : ℕ) (S : Set I) (p q r : I → P) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ m ∧
    ∃ B : Finset Curve, B.card ≤ m ∧ (∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) ∧
      ∀ a ∈ S, value F ((p a).1,(r a).1) = 0 ∨ ∃ G ∈ B, AllOn G (p a) (q a) (r a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma select_joint (p q r : I → P) (s : Tests) (h : ¬ JointCover (cost s) X p q r) :
    ∃ a ∈ X, ∀ F ∈ s, spec F (cost s) ≠ 0 →
      value (spec F (cost s)) ((p a).1,(r a).1) ≠ 0 ∧
      (F.totalDegree ≤ 3 → ¬ AllOn (spec F (cost s)) (p a) (q a) (r a)) := by
  let T := s.filter fun F => spec F (cost s) ≠ 0
  let A := ∏ F ∈ T, spec F (cost s)
  let B := (smallList s).image fun F => spec F (cost s)
  have deg (F : Family) : (spec F (cost s)).totalDegree ≤ F.totalDegree :=
    Finset.sup_mono (support_map_subset (Pi.evalRingHom (fun _ : ℕ => ℝ) (cost s)) F)
  have nz : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have small : A.totalDegree ≤ cost s := by
    refine (totalDegree_finsetProd T _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => deg i)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset ..))
  by_contra! bad
  refine h ⟨A,nz,small,B,Finset.card_image_le.trans (small_bound s),?_,?_⟩
  · intro G hG
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨_,_,sf,ng⟩ := Finset.mem_filter.mp hF
    exact ⟨ng,(deg F).trans sf⟩
  intro a ha
  obtain ⟨F,hF,nF,e⟩ := bad a ha
  by_cases v : value (spec F (cost s)) ((p a).1,(r a).1) = 0
  · left
    unfold value A
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hF,nF⟩) v
  obtain ⟨sd,hit⟩ := e v
  have pos : 0 < F.totalDegree := by
    by_contra! t
    have hz := totalDegree_eq_zero_iff_eq_C.mp ((deg F).trans t |>.antisymm (Nat.zero_le _))
    have hh := hit.1
    rw [hz] at hh nF
    simp only [value,eval_C] at hh
    exact nF (by rw [hh,map_zero])
  exact .inr ⟨_,Finset.mem_image.mpr ⟨F,Finset.mem_filter.mpr ⟨hF,pos,sd,nF⟩,rfl⟩,hit⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem escape_common (p q r : I → P) (S : ℕ → Set I)
    (h : ∀ m, ¬ JointCover m (S m) p q r) :
    ∃ a : Tests → I, (∀ s, a s ∈ S (cost s)) ∧
      AssignPair Base (sample fun s => (p (a s)).1) (sample fun s => (r (a s)).1) ∧
      ¬ Simul Base (sample fun s => (p (a s)).1) (sample fun s => (p (a s)).2)
        (sample fun s => (q (a s)).1) (sample fun s => (q (a s)).2)
        (sample fun s => (r (a s)).1) (sample fun s => (r (a s)).2) := by
  choose a ha good using fun s => select_joint p q r s (h (cost s))
  refine ⟨a,ha,?_,?_⟩
  · let x (s : Tests) := atPt ((p (a s)).1,(r (a s)).1)
    have ind : AlgebraicIndependent Base (fun i => sample fun s => x s i) := by
      refine algebraicIndependent_iff.mpr ?_
      intro F zero
      obtain ⟨F,rfl⟩ := map_surjective param onto F
      rw [pass x] at zero
      have he : ∀ᶠ s in along, eval (x s) (spec F (cost s)) = 0 :=
        (Germ.coe_eq (g := fun _ => 0)).mp zero
      ext m
      rw [coeff_map,MvPolynomial.coeff_zero]
      change sample (F.coeff m ∘ cost) = sample (fun _ => 0)
      apply Germ.coe_eq.mpr
      filter_upwards [he,test F] with s hs hf
      have e : spec F (cost s) = 0 := by
        by_contra ns
        exact (good s F hf ns).1 hs
      have h' := congrArg (coeffLegacy m) e
      rw [coeffLegacy,spec,coeff_map,coeffLegacy,MvPolynomial.coeff_zero] at h'
      exact h'
    intro v w
    obtain ⟨H,hH⟩ := assign ind ![v,w]
    exact ⟨H,hH 0,hH 1⟩
  intro ca
  obtain ⟨F,sm,hf⟩ := pass_all ca
  obtain ⟨s,⟨ng,eg⟩,mem⟩ := (hf.and (test F)).exists
  exact (good s F mem ng).2 sm eg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma infinite_tip {k : ℕ} (P Q R D B : ℕ → Curve)
    (hp : ∀ n, (P n).totalDegree ≤ k) (hq : ∀ n, (Q n).totalDegree ≤ k)
    (hr : ∀ n, (R n).totalDegree ≤ k) (hd : ∀ n, (D n).totalDegree ≤ k)
    (hb : ∀ n, (B n).totalDegree ≤ k) (w z : ℕ → Mark ℝ) (i j : ℕ → ℝ)
    (a : Tests → Tip)
    (ha : ∀ s, a s ∈ tips (P (cost s)) (Q (cost s)) (R (cost s)) (D (cost s)) (B (cost s))
      (w (cost s)) (z (cost s)) (i (cost s)) (j (cost s)))
    (x : AssignPair Base (takeMark fun s => (a s).p).1.1 (takeMark fun s => (a s).r).1.1) :
    Simul Base (takeMark fun s => (a s).p).1.1 (takeMark fun s => (a s).p).1.2
      (takeMark fun s => (a s).q).1.1 (takeMark fun s => (a s).q).1.2
      (takeMark fun s => (a s).r).1.1 (takeMark fun s => (a s).r).1.2 := by
  have c : Corner (takeMark fun s => (a s).p) (takeMark fun s => (a s).q)
      (takeMark fun s => (a s).r) (takeMark fun s => (a s).d) (takeMark fun s => (a s).b)
      (takeMark (w ∘ cost)) (takeMark (z ∘ cost)) (sample fun s => (a s).s)
      (sample fun s => (a s).t) (sample (i ∘ cost)) (sample (j ∘ cost)) :=
    across_corner fun s => (ha s).1
  exact corner_all c x (guide P hp fun s => (ha s).2.1) (guide Q hq fun s => (ha s).2.2.1)
    (guide R hr fun s => (ha s).2.2.2.1) (guide D hd fun s => (ha s).2.2.2.2.1)
    (guide B hb fun s => (ha s).2.2.2.2.2) (quiet_const w) (quiet_const z)
    (fixed_sample i) (fixed_sample j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma from_escape {k : ℕ} (P Q R D B : ℕ → Curve)
    (hp : ∀ n, (P n).totalDegree ≤ k) (hq : ∀ n, (Q n).totalDegree ≤ k)
    (hr : ∀ n, (R n).totalDegree ≤ k) (hd : ∀ n, (D n).totalDegree ≤ k)
    (hb : ∀ n, (B n).totalDegree ≤ k) (w z : ℕ → Mark ℝ) (i j : ℕ → ℝ)
    (H : ∀ m, ¬JointCover m
      (tips (P m) (Q m) (R m) (D m) (B m) (w m) (z m) (i m) (j m))
      (fun a => a.p.1) (fun a => a.q.1) (fun a => a.r.1)) : False := by
  obtain ⟨a,ha,x,nc⟩ :=
    escape_common (fun a : Tip => a.p.1) (fun a => a.q.1) (fun a => a.r.1) (fun m => tips (P m) (Q m) (R m) (D m) (B m) (w m) (z m) (i m) (j m)) H
  exact nc (infinite_tip P Q R D B hp hq hr hd hb w z i j a ha x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem three_corners (k : ℕ) : ∃ m : ℕ, ∀ P Q R D B : Curve,
    P.totalDegree ≤ k → Q.totalDegree ≤ k → R.totalDegree ≤ k →
    D.totalDegree ≤ k → B.totalDegree ≤ k →
    ∀ (w z : Mark ℝ) (i j : ℝ),
      JointCover m (tips P Q R D B w z i j) (fun a => a.p.1) (fun a => a.q.1) (fun a => a.r.1) := by
  by_contra! h
  choose P Q R D B hp hq hr hd hb w z i j H using h
  exact from_escape P Q R D B hp hq hr hd hb w z i j H
end
end OrchardRoots.Local
end
section
namespace OrchardRoots.Web
open Derivation
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Face (p q r d b h w z : Mark L) : Prop where
  base : Join p q r
  west : Join p d w
  east : Join r b z
  far : Join w h z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def balanced (p q r d b h w z : Mark L) :=
  pitch p q r * pitch w d p * pitch z h w * pitch r b z =
  pitch r q p * pitch z b r * pitch p d w * pitch w h z
variable {p q r d b h w z : Mark L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cycle_rule {A B C D E F G H s t i j : L}
    (ns : s ≠ 0) (a : A*s=B*t) (c : C*s=D*i) (e : E*t=F*j) (g : G*i=H*j) :
    A*D*H*E = B*F*C*G := by
  apply mul_left_cancel₀ ns
  linear_combination D*H*E*a - B*F*G*c + B*D*H*e - B*D*F*g
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Face.motion (o : Face p q r d b h w z) (gp : Guided K p) (gr : Guided K r)
    (gw : Guided K w) (gz : Guided K z) (H : Derivation K L L) (n : H p.1.1 ≠ 0)
    (hq : Rest H q) (hd : Rest H d) (hb : Rest H b) (hh : Rest H h) :
    balanced p q r d b h w z := by
  obtain ⟨s,hs⟩ := gp.speed o.base H
  obtain ⟨t,ht⟩ := gr.speed o.east H
  obtain ⟨i,hi⟩ := gw.speed o.far H
  obtain ⟨j,hj⟩ := gz.speed o.far.flip H
  have ns : s ≠ 0 := fun e => n (by rw [hs.fst,e,mul_zero])
  exact cycle_rule ns (o.base.speeds hs hq ht) (o.west.speeds hs hd hi)
    (o.east.speeds ht hb hj) (o.far.speeds hi hh hj)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def step (p q r : Mark L) := pitch r q p / pitch p q r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Face.tip (o : Face p q r d b h w z) (e : balanced p q r d b h w z) :
    Corner p q r d b w z (step p d w * step w h z) (step r b z) (step w h z) 1 := by
  have c := o.west.left
  have a := o.west.right
  have g := o.east.left
  have f := o.east.right
  have i := o.far.left
  have j := o.far.right
  refine ⟨o.base,o.west,o.east,mul_ne_zero (div_ne_zero a c) (div_ne_zero j i),
    div_ne_zero f g,?_,?_,?_⟩
  · unfold Match step
    unfold balanced at e
    field_simp
    linear_combination e
  · unfold Match step
    rw [← mul_assoc,mul_div_cancel₀ _ c]
  unfold Match step
  rw [mul_div_cancel₀ _ g,mul_one]
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma scalar_escape {I : Type} (x : I → ℝ) (S : ℕ → Set I)
    (h : ∀ m, ∀ B : Finset ℝ, B.card ≤ m → ∃ i ∈ S m, x i ∉ B) :
    ∃ a : Tests → I, (∀ s, a s ∈ S (cost s)) ∧
      ∃ H : Derivation Base Limit Limit, H (sample fun s => x (a s)) ≠ 0 := by
  let T (s : Tests) := s.filter fun F => 0 < F.totalDegree
  let B (s : Tests) := (T s).image fun F : Family => (F.coeff 0 : ℕ → ℝ) (cost s)
  have b (s : Tests) : (B s).card ≤ cost s := by
    refine Finset.card_image_le.trans ?_
    calc
      _ = ∑ _ ∈ T s, 1 := by simp
      _ ≤ ∑ F ∈ T s, F.totalDegree := Finset.sum_le_sum fun _ e => (Finset.mem_filter.mp e).2
      _ ≤ cost s := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  choose a ha no using fun s => h (cost s) (B s) (b s)
  refine ⟨a,ha,?_⟩
  by_contra! stuck
  obtain ⟨f,hf⟩ := fixed_down stuck
  let p : Family := C f + X 0
  have pos : 0 < p.totalDegree := by
    have hit : Finsupp.single (0 : Fin 2) 1 ∈ p.support := by
      have e : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (by simp)
      simp [mem_support_iff,p,coeff_X,coeff_C,e]
    have d := le_totalDegree hit
    change 1 ≤ p.totalDegree
    simpa using d
  obtain ⟨s,e,hp⟩ := ((Germ.coe_eq.mp hf).and (test p)).exists
  apply no s
  refine Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,pos⟩,?_⟩
  have v : p.coeff 0 = f := by simp [p,coeff_X,coeff_C]
  rw [v]
  exact e
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Filter Motion
open scoped Classical
noncomputable section
variable {p q r d b h w z : Tests → Mark ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma across_face (o : ∀ i, Face (p i) (q i) (r i) (d i) (b i) (h i) (w i) (z i)) :
    Face (takeMark p) (takeMark q) (takeMark r) (takeMark d) (takeMark b) (takeMark h)
      (takeMark w) (takeMark z) :=
  ⟨across_join fun i => (o i).base,across_join fun i => (o i).west,
    across_join fun i => (o i).east,across_join fun i => (o i).far⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma across_bad (bad : ∀ i, ¬ balanced (p i) (q i) (r i) (d i) (b i) (h i) (w i) (z i)) :
    ¬ balanced (takeMark p) (takeMark q) (takeMark r) (takeMark d) (takeMark b) (takeMark h)
      (takeMark w) (takeMark z) :=
  across_ne (x := fun i => pitch (p i) (q i) (r i) * pitch (w i) (d i) (p i) *
      pitch (z i) (h i) (w i) * pitch (r i) (b i) (z i))
    (y := fun i => pitch (r i) (q i) (p i) * pitch (z i) (b i) (r i) *
      pitch (p i) (d i) (w i) * pitch (w i) (h i) (z i)) bad
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Rim where
  p : Mark ℝ
  r : Mark ℝ
  w : Mark ℝ
  z : Mark ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def failures (P R W Z : Curve) (q d b h : Mark ℝ) : Set Rim :=
  {a | Face a.p q a.r d b h a.w a.z ∧
    meets P a.p ∧ meets R a.r ∧ meets W a.w ∧ meets Z a.z ∧ ¬ balanced a.p q a.r d b h a.w a.z}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_failures (k : ℕ) : ∃ m : ℕ, ∀ P R W Z : Curve,
    P.totalDegree ≤ k → R.totalDegree ≤ k → W.totalDegree ≤ k → Z.totalDegree ≤ k →
    ∀ q d b h : Mark ℝ, ∃ S : Finset ℝ, S.card ≤ m ∧
      ∀ a ∈ failures P R W Z q d b h, a.p.1.1 ∈ S := by
  by_contra! e
  choose P R W Z hp hr hw hz q d b h hit using e
  let T (m) := failures (P m) (R m) (W m) (Z m) (q m) (d m) (b m) (h m)
  obtain ⟨a,ha,H,n⟩ := scalar_escape (fun a : Rim => a.p.1.1) T hit
  let p (s) := (a s).p
  let r (s) := (a s).r
  let w (s) := (a s).w
  let z (s) := (a s).z
  have o := across_face (p := p) (r := r) (w := w) (z := z)
    (q := q ∘ cost) (d := d ∘ cost) (b := b ∘ cost) (h := h ∘ cost) (fun s => (ha s).1)
  have bad := across_bad (p := p) (r := r) (w := w) (z := z)
    (q := q ∘ cost) (d := d ∘ cost) (b := b ∘ cost) (h := h ∘ cost)
    (fun s => (ha s).2.2.2.2.2)
  exact bad (o.motion (guide P hp fun s => (ha s).2.1)
    (guide R hr fun s => (ha s).2.2.1) (guide W hw fun s => (ha s).2.2.2.1)
    (guide Z hz fun s => (ha s).2.2.2.2.1) H n (quiet_const q H).1
    (quiet_const d H).1 (quiet_const b H).1 (quiet_const h H).1)
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
variable {I X : Type} {S : Finset I} {A : Finset P} {n k m K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma group_bound (f : I → X) (T : Finset X) {c : ℕ}
    (h : ∀ a ∈ S, f a ∈ T)
    (one : ∀ b ∈ T, ∀ U ⊆ S, (∀ a ∈ U, f a = b) → U.card ≤ c) : S.card ≤ T.card*c := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) (show Set.MapsTo f (↑S) (↑T) from fun _ => h _)]
  refine (sum_le_sum (s := T) (g := fun _ => c) fun b hb =>
    one b hb _ (filter_subset ..) fun _ ha => (mem_filter.mp ha).2).trans_eq ?_
  rw [sum_const,smul_eq_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma count_groups [DecidableEq X] (f : I → X) (a c : ℕ) (h : (S.image f).card ≤ a)
    (one : ∀ b ∈ S, ∀ U ⊆ S, (∀ i ∈ U, f i = f b) → U.card ≤ c) : S.card ≤ a*c := by
  refine (group_bound f (S.image f) (c := c) (fun _ hi => mem_image_of_mem _ hi) ?_).trans
    (Nat.mul_le_mul_right c h)
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact one b hb
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma two_cases (f : I → Prop) (a b : ℕ)
    (pos : ∀ T ⊆ S, (∀ i ∈ T, f i) → T.card ≤ a)
    (neg : ∀ T ⊆ S, (∀ i ∈ T, ¬ f i) → T.card ≤ b) : S.card ≤ a+b := by
  rw [← card_filter_add_card_filter_not (s := S) f]
  exact Nat.add_le_add (pos _ (filter_subset ..) fun _ h => (mem_filter.mp h).2)
    (neg _ (filter_subset ..) fun _ h => (mem_filter.mp h).2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scalarGrid (S : Finset ℝ) (F : Curve) :=
  (Fintype.piFinset fun _ : Fin 2 => S).filter fun p => MvPolynomial.eval p F = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grid_bound (S : Finset ℝ) {F : Curve} (nf : F ≠ 0) :
    (scalarGrid S F).card ≤ F.totalDegree*S.card := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    apply le_trans (card_filter_le ..)
    simp
  have hn := card_pos.mpr h
  have g := MvPolynomial.schwartz_zippel_totalDegree nf S
  have x := (div_le_div_iff₀ (by positivity) (by positivity)).mp g
  have y : (scalarGrid S F).card * S.card ≤ F.totalDegree * S.card^2 := by
    unfold scalarGrid
    exact_mod_cast x
  apply le_of_mul_le_mul_right _ hn
  exact y.trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridPairs (A : Finset P) (F : Curve) :=
  (A ×ˢ A).filter fun e => value F (e.1.1,e.2.1) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grid_count (cap : Capped A k) (an : A.card ≤ n) {F : Curve}
    (nf : F ≠ 0) (df : F.totalDegree ≤ m) :
    (gridPairs A F).card ≤ m*n*k^2 := by
  let D := A.image Prod.fst
  let f := fun t : P × P => atPt (t.1.1,t.2.1)
  have len : (scalarGrid D F).card ≤ m*n :=
    (grid_bound D nf).trans (Nat.mul_le_mul df (card_image_le.trans an))
  refine (group_bound f (scalarGrid D F) (c := k^2) ?_ ?_).trans (Nat.mul_le_mul_right _ len)
  · intro t ht
    obtain ⟨g,h⟩ := mem_filter.mp ht
    obtain ⟨a,b⟩ := mem_product.mp g
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩
    intro i
    fin_cases i
    · exact mem_image.mpr ⟨t.1,a,rfl⟩
    exact mem_image.mpr ⟨t.2,b,rfl⟩
  intro u _ T sub same
  let V (x : ℝ) := A.filter fun p => p.1 = x
  have incl : T ⊆ V (u 0) ×ˢ V (u 1) := by
    intro t ht
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (sub ht)).1
    rw [← same t ht]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨a,rfl⟩,mem_filter.mpr ⟨b,rfl⟩⟩
  apply (card_le_card incl).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul (Spatial.vertical_bound cap _) (Spatial.vertical_bound cap _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cubic_cost (A : Finset P) (an : A.card ≤ n) (av : avoids A n K 3)
    (B : Finset Curve) (bl : B.card ≤ m) (good : ∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) :
    K * ((B.biUnion fun G => A.filter fun p => value G p = 0) ×ˢ A).card ≤ m*n^2 := by
  rw [card_product,← mul_assoc,sq,← mul_assoc]
  apply Nat.mul_le_mul _ an
  refine (Nat.mul_le_mul_left K card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => n)
    (fun i hi => av i (good i hi).1 (good i hi).2)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ bl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Cover.count {J : Type} {S : Finset J} {T : Set I}
    {p r : I → P} (h : Cover m T p r)
    (cap : Capped A k) (an : A.card ≤ n) (av : avoids A n K 3)
    (f : J → I) (sub : ∀ a ∈ S, f a ∈ T)
    (mem : ∀ a ∈ S, p (f a) ∈ A ∧ r (f a) ∈ A)
    (inj : Set.InjOn (fun a => (p (f a),r (f a))) (↑S)) :
    K*S.card ≤ K*(m*n*k^2)+m*n^2 := by
  obtain ⟨F,nf,df,B,bl,good,cover⟩ := h
  let U := (B.biUnion fun G => A.filter fun p => value G p = 0) ×ˢ A
  have maps : Set.MapsTo (fun a => (p (f a),r (f a))) (↑S) (↑(gridPairs A F ∪ U)) := by
    intro a ha
    obtain ⟨x,y⟩ := mem a ha
    apply mem_union.mpr
    rcases cover _ (sub a ha) with e|⟨G,hg,e⟩
    · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨x,y⟩,e⟩)
    exact .inr (mem_product.mpr ⟨mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨x,e⟩⟩,y⟩)
  have b := (card_le_card_of_injOn _ maps inj).trans (card_union_le ..)
  refine (Nat.mul_le_mul_left _ b).trans ?_
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (grid_count cap an nf df))
    (cubic_cost A an av B bl good)
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev space (d : ℕ) := restrictTotalDegree (Fin 2) ℝ d
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pair_sum (a : Fin 2 →₀ ℕ) :
    (a.sum fun _ e => e) = a 0 + a 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def triangle (d : ℕ) :
    {a : Fin 2 →₀ ℕ // (a.sum fun _ e => e) ≤ d} ≃ (Σ i : Fin (d+1), Fin (i+1)) where
  toFun a := by
    have h := a.2
    rw [pair_sum] at h
    exact ⟨⟨a.1 0 + a.1 1,by omega⟩,⟨a.1 0,by dsimp; omega⟩⟩
  invFun p := ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val - p.2.val],by
    rw [pair_sum]
    simp
    omega⟩
  left_inv a := by
    ext i
    fin_cases i <;> simp
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    dsimp at hj
    have heq_fin : ∀ {a b : ℕ} (x : Fin a) (y : Fin b), a = b → x.val = y.val → HEq x y := by
      rintro _ _ x y rfl h
      exact heq_of_eq (Fin.ext h)
    have e : j + (i-j) = i := by omega
    apply Sigma.ext
    · exact Fin.ext e
    · exact heq_fin _ _ (congrArg Nat.succ e) rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma dim (d : ℕ) : 2 * Module.finrank ℝ (space d) = (d+1)*(d+2) := by
  unfold space restrictTotalDegree
  erw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _),
    Nat.card_congr (triangle d),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,mul_add,ih]
    ring
variable {d : ℕ} {S : Finset P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def planeEval (S : Finset P) (d : ℕ) : space d →ₗ[ℝ] (↥S → ℝ) :=
  LinearMap.pi fun a => (aeval (atPt a.val) : Curve →ₐ[ℝ] ℝ).toLinearMap.comp
    (space d).subtype
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma planeEval_val (F : space d) (a : ↥S) : planeEval S d F a = value F.val a.val := by
  simp only [planeEval,LinearMap.pi_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    AlgHom.toLinearMap_apply,aeval_eq_eval,value]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma isolate (S : Finset P) (p : ↥S) :
    ∃ f : Curve, f.totalDegree ≤ S.card ∧ value f p ≠ 0 ∧ ∀ q : ↥S, q ≠ p → value f q = 0 := by
  let i (q : P) : Fin 2 := if p.val.1 = q.1 then 1 else 0
  let L (q : P) : Curve := X (i q) - C (atPt q (i q))
  let f := ∏ q ∈ S.erase p.val, L q
  refine ⟨f,?_,?_,?_⟩
  · apply (totalDegree_finsetProd ..).trans
    refine (sum_le_sum (g := fun _ => (1:ℕ)) (fun q _ => ?_)).trans ?_
    · exact (totalDegree_sub ..).trans (by simp)
    simp
  · unfold value f
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro q h
    simp only [L,map_sub,eval_X,eval_C,sub_ne_zero]
    have ne : q ≠ p.val := (mem_erase.mp h).1
    unfold i
    split
    · next eq =>
      exact fun e => ne (Prod.ext eq.symm (Eq.symm e))
    next eq => exact eq
  · intro q h
    unfold value f
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨(fun e => h (Subtype.ext e)),q.2⟩) (by simp [L])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma onto (h : S.card ≤ d) : Function.Surjective (planeEval S d) := by
  choose f deg good zero using isolate S
  intro t
  let g (p : ↥S) := C (t p / value (f p) p) * f p
  have b : (∑ p, g p).totalDegree ≤ d :=
    totalDegree_finsetSum_le (fun p _ => (totalDegree_mul ..).trans
      (by simpa using (deg p).trans h))
  refine ⟨⟨_,(mem_restrictTotalDegree ..).mpr b⟩,?_⟩
  ext q
  rw [planeEval_val]
  simp only [value,map_sum,g,map_mul,eval_C]
  rw [sum_eq_single_of_mem q (mem_univ _) (fun p _ ne => ?_)]
  · exact div_mul_cancel₀ _ (good q)
  exact mul_eq_zero_of_right _ (zero p q ne.symm)
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section
variable {f g : Curve} {S : Finset P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def times (f : Curve) (d m : ℕ) (h : f.totalDegree + d ≤ m) : space d →ₗ[ℝ] space m :=
  LinearMap.codRestrict (space m)
    ((LinearMap.mul ℝ _ f).comp (space d).subtype) fun u =>
      (mem_restrictTotalDegree ..).mpr ((totalDegree_mul f u.val).trans
        ((Nat.add_le_add_left ((mem_restrictTotalDegree ..).mp u.2) _).trans h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Coeffs (f g : Curve) (n : ℕ) :=
  space (n+g.totalDegree) × space (n+f.totalDegree)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def difference (f g : Curve) (n : ℕ) : Coeffs f g n →ₗ[ℝ] space (n+f.totalDegree+g.totalDegree) :=
  (times f _ _ (by omega)).comp (LinearMap.fst ..) -
    (times g _ _ (by omega)).comp (LinearMap.snd ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def multiples (f g : Curve) (n : ℕ) : space n →ₗ[ℝ] Coeffs f g n :=
  (times g _ _ (by omega)).prod (times f _ _ (by omega))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma ker_le (hf : Irreducible f) (bad : ¬ f ∣ g) (n : ℕ) :
    LinearMap.ker (difference f g n) ≤ LinearMap.range (multiples f g n) := by
  rintro ⟨u,v⟩ h
  change difference f g n (u,v) = 0 at h
  have eq : f * u.val = g * v.val := sub_eq_zero.mp (congrArg Subtype.val h)
  obtain ⟨w,hw⟩ := (hf.prime.dvd_or_dvd (show f ∣ g * v.val from ⟨_,eq.symm⟩)).resolve_left bad
  have b : w.totalDegree ≤ n := by
    by_cases nw : w = 0
    · simp [nw]
    have le := (mem_restrictTotalDegree ..).mp v.2
    rw [hw,totalDegree_mul_of_isDomain hf.ne_zero nw] at le
    omega
  refine ⟨⟨w,(mem_restrictTotalDegree ..).mpr b⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext hw.symm)⟩
  change g * w = u.val
  apply mul_left_cancel₀ hf.ne_zero
  rw [eq,hw,mul_left_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma range_le (F : ∀ p ∈ S, value f p = 0) (G : ∀ p ∈ S, value g p = 0) (n : ℕ) :
    LinearMap.range (difference f g n) ≤ LinearMap.ker (planeEval S _) := by
  rintro _ ⟨⟨u,v⟩,rfl⟩
  rw [LinearMap.mem_ker]
  ext a
  rw [planeEval_val]
  change value (f * u.val - g * v.val) a.val = 0
  simp only [value,map_sub,map_mul,show eval (atPt a.val) f = 0 from F _ a.2,
    show eval (atPt a.val) g = 0 from G _ a.2,zero_mul,sub_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bezout (hf : Irreducible f) (bad : ¬ f ∣ g)
    (F : ∀ p ∈ S, value f p = 0) (G : ∀ p ∈ S, value g p = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  let n := S.card
  let d := n + f.totalDegree + g.totalDegree
  have a := (difference f g n).finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ (Coeffs f g n) = _ from Module.finrank_prod] at a
  have b := (Submodule.finrank_mono (ker_le hf bad n)).trans
    (multiples f g n).finrank_range_le
  have c := Submodule.finrank_mono (range_le F G n)
  have h := (planeEval S d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto (S := S) (d := d) (by unfold d n; omega)),
    finrank_top,Module.finrank_pi,Fintype.card_coe] at h
  have aux :
      Module.finrank ℝ (space (n+g.totalDegree)) + Module.finrank ℝ (space (n+f.totalDegree))
        + S.card ≤ Module.finrank ℝ (space d) + Module.finrank ℝ (space n) := by
    dsimp only [d] at h ⊢
    omega
  have aux' := Nat.mul_le_mul_left 2 aux
  rw [mul_add,mul_add,mul_add,
    dim,dim,dim,dim] at aux'
  unfold d at aux'
  nlinarith only [aux']
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial Erdos101OrderedGrid Erdos101Parabola Erdos101SecantOrder Erdos101SecantCuts Erdos101SecantBlocks Erdos101SecantPolynomials
open scoped Classical
noncomputable section
variable {d n : ℕ} {f : Curve} {U : Finset ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sectionPts (U : Finset ℝ) (f : Curve) :=
  (U ×ˢ U).filter fun p => value f p = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma whole_column (irr : Irreducible f) {x : ℝ} (all : ∀ y, value f (x,y) = 0) :
    ∀ p : P, value f p = 0 → p.1 = x := by
  let g : Curve := X 0 - C x
  have e (p : P) : value g p = p.1-x := by
    simp [g,value,atPt]
  have h : f ∣ g := by
    by_contra no
    let m := f.totalDegree*g.totalDegree
    let b := fun i : Fin (m+1) => (x,(i.val:ℝ))
    let S := univ.image b
    have card : S.card = m+1 := by
      have inj : Function.Injective b := by
        intro i j e
        exact Fin.ext (by exact_mod_cast (Prod.mk.inj e).2)
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have a : S.card ≤ m := by
      apply bezout irr no
      · intro p hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact all _
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      rw [e]
      exact sub_self _
    omega
  intro p hp
  obtain ⟨w,hw⟩ := h
  apply sub_eq_zero.mp
  rw [← e,hw]
  exact (map_mul (eval (atPt p)) _ _).trans (mul_eq_zero_of_left hp _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def boxCost (d : ℕ) := Fintype.card (Fin (d+1) → SignType) * (2*((d+1)*d+2)) + 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma box_count (irr : Irreducible f) (deg : f.totalDegree ≤ d) (U : Finset ℝ)
    (k : ℕ) : (occupied ((sectionPts U f).image (ranks U)) k).card ≤
      boxCost d * (U.card/k+1) := by
  by_cases vert : ∃ x, ∀ y, value f (x,y) = 0
  · obtain ⟨x,hx⟩ := vert
    have sub : occupied ((sectionPts U f).image (ranks U)) k ⊆
        {Erdos101Parabola.rank U x / k} ×ˢ range (U.card/k+1) := by
      intro c hc
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
      obtain ⟨m,e⟩ := mem_filter.mp hp
      have a := whole_column irr hx p e
      have b := rank_lt_card U (mem_product.mp m).2
      refine mem_product.mpr ⟨mem_singleton.mpr ?_,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right b.le))⟩
      exact congrArg (fun z => Erdos101Parabola.rank U z / k) a
    apply (card_le_card sub).trans
    rw [card_product,card_singleton,card_range]
    exact Nat.mul_le_mul_right _ (by unfold boxCost;omega)
  let B := Erdos101SecantCoordinates.subst f d input output (scalar 1)
  have bd : Box d B := by
    simpa [B] using Erdos101SecantCoordinates.subst_box deg box_input box_output
      ((box_scalar 1).mono (show 0 ≤ 1 from by decide))
  have same (x y : ℝ) : (specialize B x).eval y = value f (x,y) := by
    change evalAt x y B = _
    simpa only [one_pow,one_mul,B,Erdos101SecantCoordinates.value,Motion.value,atPt] using Erdos101SecantCoordinates.subst_value deg x y 1
      (x,y) input output (scalar 1) (by simp) (by simp) (by simp)
  have hits : ∀ p ∈ sectionPts U f, ∃ i, Branch (specialize B) d i p.1 p.2 := by
    intro p hp
    refine ⟨code d _ p.2,?_,(same p.1 p.2).trans (mem_filter.mp hp).2,rfl⟩
    intro h
    apply vert
    exact ⟨p.1,fun y => by rw [← same,h,Polynomial.eval_zero]⟩
  exact (colored_occupied _ (polynomial_pulls B bd) U _ (filter_subset ..) hits k).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial Erdos101OrderedGrid Erdos101Parabola
open scoped Classical
noncomputable section
variable {d n t : ℕ} {f g : Curve} {U : Finset ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridGraph (U : Finset ℝ) (B : Finset P) := B.image (ranks U)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma on_grid {B : Finset P} (h : B ⊆ U ×ˢ U) :
    gridGraph U B ⊆ grid U.card := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨l,r⟩ := mem_product.mp (h ha)
  exact mem_product.mpr ⟨mem_range.mpr (rank_lt_card U l),mem_range.mpr (rank_lt_card U r)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma nested (irr : Irreducible f) (df : f.totalDegree ≤ d) (dg : g.totalDegree ≤ d)
    {S : Finset Pos} (c : d^2 < S.card) (e : S ⊆ gridGraph U (sectionPts U f))
    (h : S ⊆ gridGraph U (sectionPts U g)) :
    sectionPts U f ⊆ sectionPts U g := by
  have dvd : f ∣ g := by
    by_contra bad
    let B := sectionPts U f ∩ sectionPts U g
    have le : S ⊆ gridGraph U B := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (e hp)
      obtain ⟨y,hy,eq⟩ := mem_image.mp (h hp)
      have same : y=x := ranks_inj U (mem_filter.mp hy).1 (mem_filter.mp hx).1 eq
      subst y
      exact mem_image.mpr ⟨_,mem_inter.mpr ⟨hx,hy⟩,rfl⟩
    have b : B.card ≤ f.totalDegree*g.totalDegree :=
      bezout irr bad (fun _ m => (mem_filter.mp (mem_inter.mp m).1).2)
        (fun _ m => (mem_filter.mp (mem_inter.mp m).2).2)
    rw [sq] at c
    exact c.not_ge ((card_le_card le).trans (card_image_le.trans (b.trans (Nat.mul_le_mul df dg))))
  obtain ⟨w,rfl⟩ := dvd
  intro p hp
  obtain ⟨m,hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨m,(map_mul (eval (atPt p)) _ _).trans (mul_eq_zero_of_left hp _)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def blockSize (d t : ℕ) := 4*t*(d^2+1)*boxCost d + 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sectionCost (d t : ℕ) := 8*t*blockSize d t^(2+2*(d^2+1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Section (U : Finset ℝ) (d : ℕ) (B : Finset P) : Prop :=
  ∃ f : Curve, Irreducible f ∧ f.totalDegree ≤ d ∧ B = sectionPts U f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Section.inside {B : Finset P} (h : Section U d B) : B ⊆ U ×ˢ U := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact filter_subset ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Section.cost {B : Finset P} (h : Section U d B) : B.card ≤ d*U.card := by
  obtain ⟨f,hf,df,rfl⟩ := h
  apply le_trans _ ((grid_bound U hf.ne_zero).trans (Nat.mul_le_mul_right _ df))
  refine card_le_card_of_injOn atPt ?_ ?_
  · intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,e⟩
    intro i
    fin_cases i
    · exact (mem_product.mp m).1
    exact (mem_product.mp m).2
  intro a _ b _ e
  exact Prod.ext (congrFun e 0) (congrFun e 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rich_sections (A : Finset (Finset P)) (size : U.card ≤ n) (big : blockSize d t ≤ n)
    (sec : ∀ B ∈ A, Section U d B) (rich : ∀ B ∈ A, n ≤ t * B.card) :
    A.card ≤ sectionCost d t * n := by
  have h := rich_components A (gridGraph U) (t := t) (r := d^2+1) (b := boxCost d) (M := 1)
    (show 0 < blockSize d t from Nat.succ_pos _) big (Nat.le_succ _)
  simp only [mul_one] at h
  apply h
  · intro B hb
    exact (on_grid (sec B hb).inside).trans <|
      product_subset_product (range_mono size) (range_mono size)
  · intro B hb
    obtain ⟨f,i,e,rfl⟩ := sec B hb
    exact (box_count i e U _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.div_le_div_right size) _))
  · intro B hb
    rw [gridGraph,card_image_of_injOn ((ranks_inj U).mono (coe_subset.mpr (sec B hb).inside))]
    exact rich B hb
  intro S hs
  apply card_le_one.mpr
  intro X hx Y hy
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨c,e⟩ := mem_filter.mp hy
  obtain ⟨f,i,u,rfl⟩ := sec X a
  obtain ⟨g,j,v,rfl⟩ := sec Y c
  exact Subset.antisymm (nested i u v (by omega) b e) (nested j v u (by omega) e b)
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure LatinTable (X Y Z : Type) where
  A : Finset X
  B : Finset Y
  C : Finset Z
  T : Finset (X × Y × Z)
  sub : T ⊆ A ×ˢ (B ×ˢ C)
  xy : ∀ x y z z', (x,y,z) ∈ T → (x,y,z') ∈ T → z = z'
  xz : ∀ x y y' z, (x,y,z) ∈ T → (x,y',z) ∈ T → y = y'
  yz : ∀ x x' y z, (x,y,z) ∈ T → (x',y,z) ∈ T → x = x'
namespace LatinTable
variable {X Y Z : Type} (L : LatinTable X Y Z)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Record (X Y Z : Type) := X × Y × Z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Anchor (X Y : Type) := X × X × Y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Rows (X : Type) := (X × X) × (X × X)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Cols (Y : Type) := (Y × Y) × (Y × Y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def link (x a : X) (y b : Y) : Prop :=
  ∃ z ∈ L.C, (x,y,z) ∈ L.T ∧ (a,b,z) ∈ L.T
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def square (q : Rows X) (w : Y × Y) : Prop :=
  L.link q.1.1 q.1.2 w.1 w.2 ∧ L.link q.2.1 q.2.2 w.1 w.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rows : Finset (Rows X) := (L.A ×ˢ L.A) ×ˢ (L.A ×ˢ L.A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cubes : Finset (Rows X × Cols Y) :=
  (L.rows ×ˢ ((L.B ×ˢ L.B) ×ˢ (L.B ×ˢ L.B))).filter
    (fun w => L.square w.1 w.2.1 ∧ L.square w.1 w.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def anchors : Finset (Anchor X Y) := L.A ×ˢ (L.A ×ˢ L.B)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def jump (a : Anchor X Y) (x x' : X) : Prop :=
  ∃ d ∈ L.B, L.link x a.1 d a.2.2 ∧ L.link x' a.2.1 d a.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pass (a : Anchor X Y) (z z' : Z) : Prop :=
  ∃ b ∈ L.B, (a.1,b,z) ∈ L.T ∧ (a.2.1,b,z') ∈ L.T
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def move (a : Anchor X Y) (t u : Record X Y Z) : Prop :=
  t ∈ L.T ∧ u ∈ L.T ∧ t.2.1 = u.2.1 ∧ L.jump a t.1 u.1 ∧ L.pass a t.2.2 u.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def usable (a : Anchor X Y) (t : Record X Y Z) : Prop := ∃ u, L.move a t u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dest (a : Anchor X Y) (t : Record X Y Z) :=
  if h : L.usable a t then Classical.choose h else t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma dest_spec {a : Anchor X Y} {t : Record X Y Z} (h : L.usable a t) :
    L.move a t (L.dest a t) := by
  rw [dest,dif_pos h]
  exact Classical.choose_spec h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma link_row {x a a' : X} {y b : Y}
    (u : L.link x a y b) (v : L.link x a' y b) : a = a' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h g
  exact L.yz _ _ _ _ h' g'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma link_base {x x' a : X} {y b : Y}
    (u : L.link x a y b) (v : L.link x' a y b) : x = x' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h' g'
  exact L.yz _ _ _ _ h g
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma link_col {x a : X} {y y' b : Y}
    (u : L.link x a y b) (v : L.link x a y' b) : y = y' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h' g'
  exact L.xz _ _ _ _ h g
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma link_right {x a : X} {y b b' : Y}
    (u : L.link x a y b) (v : L.link x a y b') : b = b' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h g
  exact L.xz _ _ _ _ h' g'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma jump_iff {a : Anchor X Y} {x x' v v' : X}
    (u : L.jump a x v) (w : L.jump a x' v') : v = v' ↔ x = x' := by
  obtain ⟨d,_,h,g⟩ := u
  obtain ⟨e,_,h',g'⟩ := w
  constructor
  · rintro rfl
    cases L.link_col g g'
    exact L.link_base h h'
  · rintro rfl
    cases L.link_col h h'
    exact L.link_base g g'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pass_iff {a : Anchor X Y} {z z' v v' : Z}
    (u : L.pass a z v) (w : L.pass a z' v') : v = v' ↔ z = z' := by
  obtain ⟨d,_,h,g⟩ := u
  obtain ⟨e,_,h',g'⟩ := w
  constructor
  · rintro rfl
    cases L.xz _ _ _ _ g g'
    exact L.xy _ _ _ _ h h'
  · rintro rfl
    cases L.xz _ _ _ _ h h'
    exact L.xy _ _ _ _ g g'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma aligned {a : Anchor X Y} {t u : Record X Y Z} (ht : L.usable a t) (hu : L.usable a u) :
    ((L.dest a t).1 = (L.dest a u).1 ↔ t.1 = u.1) ∧
    ((L.dest a t).2.1 = (L.dest a u).2.1 ↔ t.2.1 = u.2.1) ∧
    ((L.dest a t).2.2 = (L.dest a u).2.2 ↔ t.2.2 = u.2.2) := by
  obtain ⟨_,_,h,j,k⟩ := L.dest_spec ht
  obtain ⟨_,_,h',j',k'⟩ := L.dest_spec hu
  exact ⟨L.jump_iff j j', by rw [h,h'], L.pass_iff k k'⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma jump_bound (x x' : X) :
    (L.anchors.filter (fun a => L.jump a x x')).card ≤ L.B.card^2 := by
  let F := L.anchors.filter (fun a => L.jump a x x')
  have ex (a) (h : a ∈ F) := (show L.jump a x x' from (mem_filter.mp h).2)
  have hin (a) (h : a ∈ F) : a.2.2 ∈ L.B :=
    (mem_product.mp (mem_product.mp (mem_filter.mp h).1).2).2
  let code (a) (h : a ∈ F) := (Classical.choose (ex a h),a.2.2)
  let set := F.attach.image (fun a => code a.1 a.2)
  have uniq : Set.InjOn (fun a : ↥F => code a.1 a.2) (↑F.attach) := by
    intro a _ b _ eq
    obtain ⟨d,e⟩ := Prod.mk.inj eq
    obtain ⟨_,ha,ka⟩ := Classical.choose_spec (ex a.1 a.2)
    obtain ⟨_,hb,kb⟩ := Classical.choose_spec (ex b.1 b.2)
    rw [d,e] at ha ka
    exact Subtype.ext (Prod.ext (L.link_row ha hb) (Prod.ext (L.link_row ka kb) e))
  have sub : set ⊆ L.B ×ˢ L.B := by
    intro c hc
    obtain ⟨a,_,rfl⟩ := mem_image.mp hc
    exact mem_product.mpr ⟨(Classical.choose_spec (ex a.1 a.2)).1,hin _ a.2⟩
  calc
    _ = F.attach.card := card_attach.symm
    _ = set.card := (card_image_of_injOn uniq).symm
    _ ≤ (L.B ×ˢ L.B).card := card_le_card sub
    _ = _ := by rw [card_product,sq]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma size : L.T.card ≤ L.A.card * L.B.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun t => (t.1,t.2.1))
  · intro t ht
    obtain ⟨h,h'⟩ := mem_product.mp (L.sub ht)
    exact mem_product.mpr ⟨h,(mem_product.mp h').1⟩
  · rintro ⟨x,y,z⟩ h ⟨a,b,c⟩ h' e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [L.xy _ _ _ _ h h']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def footprint (w : Rows X × Cols Y) : X × Y × Anchor X Y :=
  (w.1.1.1, w.2.1.1, w.1.1.2, w.1.2.2, w.2.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma footprint_injective : Set.InjOn (footprint (X := X) (Y := Y)) (L.cubes : Set (Rows X × Cols Y)) := by
  rintro ⟨⟨⟨x,a⟩,r,s⟩,⟨b,c⟩,d,e⟩ hu ⟨⟨⟨x',a'⟩,r',s'⟩,⟨b',c'⟩,d',e'⟩ hv h
  change (x,b,a,s,e) = (x',b',a',s',e') at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  have p : L.link x a b c ∧ L.link r s b c := (mem_filter.mp hu).2.1
  have p' : L.link x a b c' ∧ L.link r' s b c' := (mem_filter.mp hv).2.1
  have q : L.link x a d e ∧ L.link r s d e := (mem_filter.mp hu).2.2
  have q' : L.link x a d' e ∧ L.link r' s d' e := (mem_filter.mp hv).2.2
  cases L.link_right p.1 p'.1
  cases L.link_base p.2 p'.2
  cases L.link_col q.1 q'.1
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cubes_le_moves :
    L.cubes.card ≤ ∑ t ∈ L.T, (L.anchors.filter (fun a => L.usable a t)).card := by
  let S := (L.T ×ˢ L.anchors).filter (fun w => L.usable w.2 w.1)
  let label (w : Record X Y Z × Anchor X Y) := (w.1.1,w.1.2.1,w.2)
  have sub : L.cubes.image footprint ⊆ S.image label := by
    intro l hl
    obtain ⟨⟨⟨⟨x,a⟩,r,s⟩,⟨b,c⟩,d,e⟩,hw,rfl⟩ := mem_image.mp hl
    obtain ⟨hp,first,last⟩ := mem_filter.mp hw
    have hs : (x ∈ L.A ∧ a ∈ L.A) ∧ r ∈ L.A ∧ s ∈ L.A := by
      simpa only [rows,mem_product] using (mem_product.mp hp).1
    have ht : (b ∈ L.B ∧ c ∈ L.B) ∧ d ∈ L.B ∧ e ∈ L.B := by
      simpa only [mem_product] using (mem_product.mp hp).2
    obtain ⟨⟨z,_,hx,ha⟩,w,_,hr,hv⟩ :=
      (show L.link x a b c ∧ L.link r s b c from first)
    have hm : L.move (a,s,e) (x,b,z) (r,b,w) :=
      ⟨hx,hr,rfl,⟨d,ht.2.1,last⟩,⟨c,ht.1.2,ha,hv⟩⟩
    have anc : (a,s,e) ∈ L.anchors :=
      mem_product.mpr ⟨hs.1.2,mem_product.mpr ⟨hs.2.2,ht.2.2⟩⟩
    exact mem_image.mpr ⟨((x,b,z),(a,s,e)),
      mem_filter.mpr ⟨mem_product.mpr ⟨hx,anc⟩,(r,b,w),hm⟩,rfl⟩
  calc
    _ = (L.cubes.image footprint).card := (card_image_of_injOn L.footprint_injective).symm
    _ ≤ (S.image label).card := card_le_card sub
    _ ≤ S.card := card_image_le
    _ = _ := by
      simp only [S,Finset.card_filter,sum_product]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def witnesses (q : Rows X) : Finset (Y × Y) :=
  (L.B ×ˢ L.B).filter (L.square q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cubes_eq_sum : L.cubes.card = ∑ q ∈ L.rows, (L.witnesses q).card ^ 2 := by
  calc
    _ = ∑ q ∈ L.rows,
        (((L.B ×ˢ L.B) ×ˢ (L.B ×ˢ L.B)).filter
          (fun w => L.square q w.1 ∧ L.square q w.2)).card := by
      rw [cubes,Finset.card_filter,sum_product]
      exact sum_congr rfl fun q _ => (Finset.card_filter ..).symm
    _ = _ := by simp_rw [filter_product,card_product,sq,witnesses]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def transitions (b c : Y) : Finset (X × X) :=
  (L.A ×ˢ L.A).filter (fun a => a.1 ≠ a.2 ∧ L.link a.1 a.2 b c)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def weight (q : Rows X) : ℕ :=
  ((L.B ×ˢ L.B).filter (fun b => b.1 ≠ b.2 ∧
      q.1 ∈ L.transitions b.1 b.2 ∧ q.2 ∈ L.transitions b.1 b.2)).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def energy : ℕ :=
  ∑ q ∈ L.rows.filter (fun q => q.1 ≠ q.2 ∧ 0 < L.weight q), L.weight q * (L.weight q - 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energy_le_moves :
    L.energy ≤ ∑ t ∈ L.T, (L.anchors.filter (fun a => L.usable a t)).card := by
  apply le_trans _ L.cubes_le_moves
  rw [L.cubes_eq_sum]
  have h (q : Rows X) : L.weight q ≤ (L.witnesses q).card := by
    apply card_le_card
    intro b hb
    obtain ⟨hm,_,h₁,h₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hm,(mem_filter.mp h₁).2.2,(mem_filter.mp h₂).2.2⟩
  unfold energy
  refine (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_le_sum fun q _ => ?_)
  rw [sq]
  exact Nat.mul_le_mul (h q) ((Nat.sub_le _ _).trans (h q))
end LatinTable
end
end OrchardRoots
end
section
namespace OrchardRoots.Web
open Motion Finset LatinTable
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Latin := LatinTable P P P
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Triple := P × P × P
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Diagram where
  p : P
  q : P
  r : P
  d : P
  b : P
  h : P
  w : P
  z : P
  x : P
  u : P
  v : P
  t : P
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Fits (L : Latin) (a : Diagram) : Prop where
  near₀ : (a.p,a.q,a.r) ∈ L.T
  near₁ : (a.p,a.d,a.w) ∈ L.T
  near₂ : (a.z,a.b,a.r) ∈ L.T
  near₃ : (a.z,a.h,a.w) ∈ L.T
  far₀ : (a.x,a.q,a.u) ∈ L.T
  far₁ : (a.x,a.d,a.v) ∈ L.T
  far₂ : (a.t,a.b,a.u) ∈ L.T
  far₃ : (a.t,a.h,a.v) ∈ L.T
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Diagram.raw (a : Diagram) : Rows P × Cols P :=
  (((a.p,a.z),(a.x,a.t)),((a.q,a.b),(a.d,a.h)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Diagram.outer (a : Diagram) := (a.x,a.u,a.v,a.t)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Diagram.key (a : Diagram) := (a.w,a.z,a.x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Diagram.base (a : Diagram) : Triple := (a.p,a.q,a.r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Diagram.anchor (a : Diagram) : Triple := (a.z,a.t,a.h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Diagram.hit (a : Diagram) : Triple := (a.x,a.q,a.u)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Diagram.point (a : Diagram) : Fin 8 → P := ![a.p,a.q,a.r,a.d,a.b,a.h,a.w,a.z]
variable {L : Latin} {a c : Diagram}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.raw (g : Fits L a) : a.raw ∈ L.cubes := by
  have m {x y z : P} (h : (x,y,z) ∈ L.T) : x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C := by
    simpa only [mem_product] using L.sub h
  refine mem_filter.mpr ⟨?_,?_,?_⟩
  · simp only [Diagram.raw,rows,mem_product]
    exact ⟨⟨⟨(m g.near₀).1,(m g.near₂).1⟩,(m g.far₀).1,(m g.far₂).1⟩,
      ⟨(m g.near₀).2.1,(m g.near₂).2.1⟩,(m g.near₁).2.1,(m g.near₃).2.1⟩
  · exact ⟨⟨_,(m g.near₀).2.2,g.near₀,g.near₂⟩,_,(m g.far₀).2.2,g.far₀,g.far₂⟩
  exact ⟨⟨_,(m g.near₁).2.2,g.near₁,g.near₃⟩,_,(m g.far₁).2.2,g.far₁,g.far₃⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Diagram.ext (g : a.raw = c.raw) (r : a.r = c.r) (w : a.w = c.w)
    (u : a.u = c.u) (v : a.v = c.v) : a = c := by
  cases a
  cases c
  simp only [Diagram.raw,Prod.mk.injEq] at g
  simp only at r w u v
  rcases g with ⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  subst_vars
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.unique (g : Fits L a) (j : Fits L c) (e : a.raw = c.raw) : a = c := by
  have m := e
  simp only [Diagram.raw,Prod.mk.injEq] at m
  rcases m with ⟨⟨⟨p,z⟩,x,t⟩,⟨q,b⟩,d,h⟩
  apply Diagram.ext e
  · exact L.xy _ _ _ _ (p ▸ q ▸ g.near₀) j.near₀
  · exact L.xy _ _ _ _ (p ▸ d ▸ g.near₁) j.near₁
  · exact L.xy _ _ _ _ (x ▸ q ▸ g.far₀) j.far₀
  exact L.xy _ _ _ _ (x ▸ d ▸ g.far₁) j.far₁
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.recover (g : Fits L a) (j : Fits L c)
    (p : a.p = c.p) (q : a.q = c.q) (z : a.z = c.z)
    (t : a.t = c.t) (h : a.h = c.h) : a = c := by
  apply g.unique j
  apply L.footprint_injective g.raw j.raw
  simp only [footprint,Diagram.raw,p,q,z,t,h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.by_outer (g : Fits L a) (j : Fits L c)
    (e : a.outer = c.outer) (p : a.p = c.p) : a = c := by
  simp only [Diagram.outer,Prod.mk.injEq] at e
  obtain ⟨x,u,v,t⟩ := e
  have q : a.q = c.q := L.xz _ _ _ _ (x ▸ u ▸ g.far₀) j.far₀
  have h : a.h = c.h := L.xz _ _ _ _ (t ▸ v ▸ g.far₃) j.far₃
  have b : a.b = c.b := L.xz _ _ _ _ (t ▸ u ▸ g.far₂) j.far₂
  have r : a.r = c.r := L.xy _ _ _ _ (p ▸ q ▸ g.near₀) j.near₀
  exact g.recover j p q (L.yz _ _ _ _ (b ▸ r ▸ g.near₂) j.near₂) t h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.by_key (g : Fits L a) (j : Fits L c)
    (e : a.key = c.key) (p : a.p = c.p) (r : a.r = c.r) : a = c := by
  simp only [Diagram.key,Prod.mk.injEq] at e
  obtain ⟨w,z,x⟩ := e
  have q : a.q = c.q := L.xz _ _ _ _ (p ▸ r ▸ g.near₀) j.near₀
  have b : a.b = c.b := L.xz _ _ _ _ (z ▸ r ▸ g.near₂) j.near₂
  have h : a.h = c.h := L.xz _ _ _ _ (z ▸ w ▸ g.near₃) j.near₃
  have u : a.u = c.u := L.xy _ _ _ _ (x ▸ q ▸ g.far₀) j.far₀
  exact g.recover j p q z (L.yz _ _ _ _ (b ▸ u ▸ g.far₂) j.far₂) h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.move (g : Fits L a) : L.move a.anchor a.base a.hit := by
  have m {x y z : P} (h : (x,y,z) ∈ L.T) : x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C := by
    simpa only [mem_product] using L.sub h
  exact ⟨g.near₀,g.far₀,rfl,⟨_,(m g.near₁).2.1,⟨_,(m g.near₁).2.2,g.near₁,g.near₃⟩,
    _,(m g.far₁).2.2,g.far₁,g.far₃⟩,_,(m g.near₂).2.1,g.near₂,g.far₂⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma diagrams_of_cubes (L : Latin) :
    ∃ S : Finset Diagram, L.cubes.card ≤ S.card ∧ ∀ a ∈ S, Fits L a := by
  have get : ∀ t ∈ L.cubes, ∃ a : Diagram, a.raw = t ∧ Fits L a := by
    rintro ⟨⟨⟨p,z⟩,x,t⟩,⟨q,b⟩,d,h⟩ e
    obtain ⟨_,f,g⟩ := mem_filter.mp e
    obtain ⟨⟨r,_,a0,a2⟩,u,_,b0,b2⟩ :=
      (show L.link p z q b ∧ L.link x t q b from f)
    obtain ⟨⟨w,_,a1,a3⟩,v,_,b1,b3⟩ :=
      (show L.link p z d h ∧ L.link x t d h from g)
    exact ⟨⟨p,q,r,d,b,h,w,z,x,u,v,t⟩,rfl,⟨a0,a1,a2,a3,b0,b1,b2,b3⟩⟩
  let : Nonempty Diagram := ⟨⟨0,0,0,0,0,0,0,0,0,0,0,0⟩⟩
  choose! f h u using get
  refine ⟨L.cubes.image f,?_,?_⟩
  · exact card_le_card_of_injOn f (fun _ g => mem_image_of_mem _ g)
      (fun _ hx _ hy e => (h _ hx).symm.trans ((congrArg Diagram.raw e).trans (h _ hy)))
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact u b hb
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial LatinTable
open scoped Classical
noncomputable section
variable {L : Latin} {n C D R : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sources (L : Latin) (w : P × P) :=
  (L.A ×ˢ L.A).filter fun x => L.link x.1 x.2 w.1 w.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def largePairs (L : Latin) (n D : ℕ) :=
  (L.B ×ˢ L.B).filter fun w => n ≤ D * (sources L w).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cs {I : Type} (U : Finset I) (f : I → ℕ) :
    (∑ i ∈ U, f i)^2 ≤ U.card * ∑ i ∈ U, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) U 1 f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma all_links (L : Latin) :
    L.T.card^2 ≤ L.C.card * ∑ w ∈ L.B ×ˢ L.B, (sources L w).card := by
  let f (z : P) := L.T.filter fun x => x.2.2 = z
  have sz : L.T.card = ∑ z ∈ L.C, (f z).card :=
    card_eq_sum_card_fiberwise (f := fun x : Triple => x.2.2)
      (fun _ h => (mem_product.mp (mem_product.mp (L.sub h)).2).2)
  rw [sz]
  apply (cs _ _).trans
  apply Nat.mul_le_mul_left
  let H := L.C.sigma fun z => f z ×ˢ f z
  have h : (∑ z ∈ L.C, (f z).card^2) = H.card := by
    simp only [H,card_sigma,card_product,sq]
  rw [h,← card_sigma]
  let key := fun a : (Σ _ : P, Triple × Triple) =>
    (⟨(a.2.1.2.1,a.2.2.2.1),(a.2.1.1,a.2.2.1)⟩ : Σ _ : P × P, P × P)
  refine card_le_card_of_injOn key ?_ ?_
  · rintro ⟨z,⟨x,y,r⟩,a,b,s⟩ m
    simp only [mem_coe,H,Finset.mem_sigma,mem_product,mem_filter,f] at m
    obtain ⟨z0,⟨u,rfl⟩,v,e⟩ := m
    subst s
    have p := L.sub u
    have q := L.sub v
    simp only [mem_product] at p q
    exact Finset.mem_sigma.mpr ⟨mem_product.mpr ⟨p.2.1,q.2.1⟩,mem_filter.mpr
      ⟨mem_product.mpr ⟨p.1,q.1⟩,_,z0,u,v⟩⟩
  rintro ⟨z,⟨x,y,r⟩,a,b,s⟩ m ⟨t,⟨u,v,h⟩,c,d,g⟩ p e
  simp only [mem_coe,H,Finset.mem_sigma,mem_product,mem_filter,f] at m p
  obtain ⟨_,⟨m,rfl⟩,_,eq⟩ := m
  obtain ⟨_,⟨p,rfl⟩,_,eq'⟩ := p
  have k := congrArg Sigma.fst e
  have k' := congrArg (fun a : Σ _ : P × P, P × P => a.2) e
  change (y,b) = (v,d) at k
  change (x,a) = (u,c) at k'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj k'
  cases L.xy _ _ _ _ m p
  subst_vars
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma large_mass (b : L.B.card ≤ n) (c : L.C.card ≤ n) (np : 0 < n)
    (many : n^2 ≤ C*L.T.card) :
    n^3 ≤ 2*C^2 * ∑ w ∈ largePairs L n (2*C^2), (sources L w).card := by
  let f (w : P × P) := (sources L w).card
  let U := L.B ×ˢ L.B
  let G := largePairs L n (2*C^2)
  have a : n^3 ≤ C^2 * ∑ w ∈ U, f w := by
    apply le_of_mul_le_mul_left _ np
    calc
      _ = (n^2)^2 := by ring
      _ ≤ (C*L.T.card)^2 := Nat.pow_le_pow_left many _
      _ = C^2*L.T.card^2 := mul_pow ..
      _ ≤ C^2*(n * ∑ w ∈ U, f w) := Nat.mul_le_mul_left _
        ((all_links L).trans (Nat.mul_le_mul_right _ c))
      _ = _ := by ring
  have h : (2*C^2) * ∑ w ∈ U \ G, f w ≤ n^3 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ U \ G, n := by
        apply sum_le_sum
        intro w hw
        obtain ⟨wm,wn⟩ := mem_sdiff.mp hw
        exact le_of_not_ge fun le => wn (mem_filter.mpr ⟨wm,le⟩)
      _ = (U \ G).card * n := by rw [sum_const,smul_eq_mul]
      _ ≤ U.card * n := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
      _ ≤ n^3 := by
        rw [show U.card = _ from card_product ..,pow_succ,sq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul b b)
  rw [← sum_sdiff (show G ⊆ U from filter_subset ..),mul_add] at a
  change n^3 ≤ 2*C^2 * ∑ w ∈ G, f w
  rw [mul_assoc] at h ⊢
  omega
end
end OrchardRoots.Cross
end
end
