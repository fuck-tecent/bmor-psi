import Conjectures.BenGreen.OrchardDensity.Proof03A

noncomputable section
section

namespace OrchardRoots.Motion
open MvPolynomial Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Curve := MvPolynomial (Fin 2) ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Family := MvPolynomial (Fin 2) (ℕ → ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def spec (p : Family) (n : ℕ) : Curve :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cost (s : Finset Family) := ∑ p ∈ s, p.totalDegree
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma select_point {X : Type} (S : ℕ → Set X) (x : X → Fin 2 → ℝ)
    (esc : ∀ n, ∀ F : Curve, F ≠ 0 → F.totalDegree ≤ n →
      ∃ t ∈ S n, eval (x t) F ≠ 0) (s : Finset Family) :
    ∃ t ∈ S (cost s), ∀ p ∈ s, spec p (cost s) ≠ 0 →
      eval (x t) (spec p (cost s)) ≠ 0 := by
  let T := s.filter fun p => spec p (cost s) ≠ 0
  let F := ∏ p ∈ T, spec p (cost s)
  have nz : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have small : F.totalDegree ≤ cost s := by
    refine (totalDegree_finsetProd T _).trans ?_
    calc
      _ ≤ ∑ p ∈ T, p.totalDegree := by
        exact Finset.sum_le_sum fun p _ => Finset.sup_mono
          (support_map_subset (Pi.evalRingHom (fun _ : ℕ => ℝ) (cost s)) p)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  obtain ⟨t,ht,e⟩ := esc _ F nz small
  unfold F at e
  rw [map_prod] at e
  exact ⟨t,ht,fun p hp hn => Finset.prod_ne_zero_iff.mp e p
    (Finset.mem_filter.mpr ⟨hp,hn⟩)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Tests := Finset Family
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def observer : Ultrafilter Tests := Ultrafilter.of atTop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev along : Filter Tests := (observer : Ultrafilter Tests)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Limit := Germ along ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sample (f : Tests → ℝ) : Limit := Germ.ofFun f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def coeffField : Subfield Limit := {
  carrier := Set.range fun f : ℕ → ℝ => sample (f ∘ cost),
  zero_mem' := ⟨0,rfl⟩,
  one_mem' := ⟨1,rfl⟩,
  mul_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f*g,rfl⟩,
  neg_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨-f,rfl⟩,
  inv_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨f⁻¹,rfl⟩, add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f+g,rfl⟩ }
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def param : (ℕ → ℝ) →+* coeffField where
  toFun f := ⟨sample (f ∘ cost),f,rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma onto : Function.Surjective param := by
  rintro ⟨_,f,rfl⟩
  exact ⟨f,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma test (p : Family) : ∀ᶠ s in along, p ∈ s :=
  (eventually_ge_atTop ({p} : Finset Family)).filter_mono
    (Ultrafilter.of_le atTop) |>.mono fun _ h => h (Finset.mem_singleton_self p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pass (x : Tests → Fin 2 → ℝ) (p : Family) :
    aeval (fun i => sample fun s => x s i) (MvPolynomial.map param p) =
    sample fun s => eval (x s) (spec p (cost s)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [map_C, aeval_C, spec, eval_C]; rfl
  | add p q hp hq => simp only [spec, map_add, hp, hq]; rfl
  | mul_X p i h => simp only [spec, map_mul, map_X, aeval_X, eval_X, h]; rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma generic {X : Type} (S : ℕ → Set X) (x : X → Fin 2 → ℝ)
    (esc : ∀ n, ∀ F : Curve, F ≠ 0 → F.totalDegree ≤ n →
      ∃ t ∈ S n, eval (x t) F ≠ 0) :
    ∃ y : Tests → X, (∀ s, y s ∈ S (cost s)) ∧
      AlgebraicIndependent (↥coeffField) (fun i => sample fun s => x (y s) i) := by
  choose y hy good using select_point S x esc
  refine ⟨y,hy,algebraicIndependent_iff.mpr ?_⟩
  intro F zero
  obtain ⟨p,rfl⟩ := map_surjective param onto F
  rw [pass (fun s => x (y s))] at zero
  have he : ∀ᶠ s in along, eval (x (y s)) (spec p (cost s)) = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp zero
  ext m
  rw [coeff_map, MvPolynomial.coeff_zero]
  change sample (p.coeff m ∘ cost) = sample (fun _ => 0)
  apply Germ.coe_eq.mpr
  filter_upwards [he, test p] with s hs hp
  have ez := not_ne_iff.mp (mt (good s p hp) (not_not.mpr hs))
  have h := congrArg (coeffLegacy m) ez
  rw [coeffLegacy,spec,coeff_map,coeffLegacy,MvPolynomial.coeff_zero] at h
  exact h
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open Filter TrivSqZeroExt MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Pt (R : Type*) := R × R
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev P := Pt ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev D := Dual ℝ
variable {ι : Type} {R S : Type*} [CommRing R] [CommRing S]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def wedge (v w : Pt R) := v.1*w.2-v.2*w.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def trio (x z : ι → Pt R) (i j h : ι) :=
  wedge (x i) (z i) * wedge (x j - z j) (x h - z h) +
  wedge (x j) (z j) * wedge (x h - z h) (x i - z i) +
  wedge (x h) (z h) * wedge (x i - z i) (x j - z j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def perspective (x z : ι → Pt R) := ∀ i j h, trio x z i j h = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def moving (x u : ι → P) (i : ι) : Pt D :=
  (((x i).1,(u i).1), ((x i).2,(u i).2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def admissible (x z u : ι → P) : Prop := perspective (moving x u) (moving z 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def atPt (x : P) : Fin 2 → ℝ := ![x.1,x.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def onPt (f : R →+* S) (x : ι → Pt R) (i : ι) : Pt S :=
  (f (x i).1, f (x i).2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma trio_map (f : R →+* S) (x z : ι → Pt R) (i j h : ι) :
    trio (onPt f x) (onPt f z) i j h = f (trio x z i j h) := by
  simp [trio, wedge, onPt]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma perspective_map (f : R →+* S) {x z : ι → Pt R} (e : perspective x z) :
    perspective (onPt f x) (onPt f z) := by
  intro i j h
  rw [trio_map, e i j h, map_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sampled (x : Tests → ι → P) (i : ι) : Pt Limit :=
  (sample fun s => (x s i).1, sample fun s => (x s i).2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sampled_eq (x z : Tests → ι → P) (i j h : ι) :
    trio (sampled x) (sampled z) i j h = sample (fun s => trio (x s) (z s) i j h) :=
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def joined (x : Tests → D) : Dual Limit :=
  (sample (fun s => (x s).fst),sample (fun s => (x s).snd))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma joined_mul (x y : Tests → D) : joined (fun s => x s * y s) = joined x * joined y := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma joined_add (x y : Tests → D) : joined (fun s => x s + y s) = joined x + joined y := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma joined_sub (x y : Tests → D) : joined (fun s => x s - y s) = joined x - joined y := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma joined_zero {x : Tests → D} (hz : joined x = 0) :
    ∀ᶠ s in along, x s = 0 := by
  have a : ∀ᶠ s in along, (x s).fst = 0 := (Germ.coe_eq (g := fun _ => 0)).mp
    (congrArg TrivSqZeroExt.fst hz)
  have b : ∀ᶠ s in along, (x s).snd = 0 := (Germ.coe_eq (g := fun _ => 0)).mp
    (congrArg TrivSqZeroExt.snd hz)
  filter_upwards [a,b] with s ha hb
  exact TrivSqZeroExt.ext ha hb
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def row (x u : Tests → ι → P) (i : ι) : Pt (Dual Limit) :=
  (((sampled x i).1,(sampled u i).1), ((sampled x i).2,(sampled u i).2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma joined_trio (x z u : Tests → ι → P) (i j h : ι) :
    trio (row x u) (row z 0) i j h =
      joined (fun s => trio (moving (x s) (u s)) (moving (z s) 0) i j h) := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma param_eq (f : Limit →+* Dual Limit)
    (hf : ∀ a : Limit, (f a).fst = a)
    (hc : ∀ b : ↥coeffField, (f (algebraMap (↥coeffField) Limit b)).snd = 0)
    (z : ℕ → ι → P) :
    onPt f (sampled (z ∘ cost)) = row (z ∘ cost) 0 := by
  funext i
  refine Prod.ext (TrivSqZeroExt.ext (hf _) ?_) (TrivSqZeroExt.ext (hf _) ?_)
  · exact hc (param fun n => (z n i).1)
  · exact hc (param fun n => (z n i).2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma representative (f : Limit →+* Dual Limit)
    (hf : ∀ a : Limit, (f a).fst = a) (x : Tests → ι → P) :
    ∃ u, onPt f (sampled x) = row x u := by
  have exists_rep (a : Limit) : ∃ g : Tests → ℝ, a = sample g :=
    Germ.inductionOn a fun g => ⟨g,rfl⟩
  choose g hg using exists_rep
  refine ⟨fun s i => (g (f (sampled x i).1).snd s, g (f (sampled x i).2).snd s),?_⟩
  funext i
  exact Prod.ext (TrivSqZeroExt.ext (hf _) (hg _)) (TrivSqZeroExt.ext (hf _) (hg _))
variable {J : Type}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stuck (z : J → ι → P) (i : ι) (x : ι → P) :=
  (∀ b, perspective x (z b)) ∧ ∃ v : P, ∀ u : ι → P, u i = v → ¬ ∀ b, admissible x (z b) u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pass_joins [Finite ι] [Finite J] (x : Tests → ι → P) (z : ℕ → J → ι → P)
    (hx : ∀ s b, perspective (x s) (z (cost s) b))
    (f : Limit →+* Dual Limit) (hf : ∀ a : Limit, (f a).fst = a)
    (hc : ∀ b : ↥coeffField, (f (algebraMap (↥coeffField) Limit b)).snd = 0)
    (u : Tests → ι → P) (hu : onPt f (sampled x) = row x u) :
    ∀ᶠ s in along, ∀ b, admissible (x s) (z (cost s) b) (u s) := by
  refine eventually_all.mpr fun b => ?_
  let w : ℕ → ι → P := fun n => z n b
  have hp : perspective (sampled x) (sampled (w ∘ cost)) := by
    intro i j h
    rw [sampled_eq]
    apply (Germ.coe_eq (g := fun _ => 0)).mpr
    exact Eventually.of_forall fun s => hx s b i j h
  have hy := perspective_map f hp
  rw [hu,param_eq f hf hc w] at hy
  unfold admissible perspective
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h => ?_
  exact joined_zero ((joined_trio x (w ∘ cost) u i j h).symm.trans (hy i j h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exceptional_curve [Finite ι] (J : Type) [Finite J] (i : ι) :
    ∃ d : ℕ, ∀ z : J → ι → P, ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ x, stuck z i x → eval (atPt (x i)) F = 0 := by
  by_contra! bad
  choose z esc using bad
  obtain ⟨x,hx,g⟩ := generic (fun n => {x | stuck (z n) i x}) (fun x => atPt (x i)) esc
  change ∀ s, stuck (z (cost s)) i (x s) at hx
  choose v hv using fun s => (hx s).2
  obtain ⟨f,hf,hc,e⟩ := free_motion g (fun j => sample fun s => atPt (v s) j)
  obtain ⟨u,hu⟩ := representative f hf x
  have eq : sampled u i = (sample (fun s => (v s).1),sample (fun s => (v s).2)) := by
    have a := congrArg (fun p => (p i).1.snd) hu
    have b := congrArg (fun p => (p i).2.snd) hu
    exact Prod.ext (a.symm.trans (e 0)) (b.symm.trans (e 1))
  have ev : ∀ᶠ s in along, u s i = v s := by
    have e1 : ∀ᶠ s in along, (u s i).1 = (v s).1 := Germ.coe_eq.mp (congrArg Prod.fst eq)
    have e2 : ∀ᶠ s in along, (u s i).2 = (v s).2 := Germ.coe_eq.mp (congrArg Prod.snd eq)
    filter_upwards [e1,e2] with s h1 h2
    exact Prod.ext h1 h2
  obtain ⟨s,hs,h⟩ := (ev.and (pass_joins x z (fun s => (hx s).1) f hf hc u hu)).exists
  exact hv s _ hs h
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def value (p : Curve) (a : P) := eval (atPt a) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def aff (a b c : ℝ) : Curve := C a + C b * X 0 + C c * X 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma aff_value (a b c : ℝ) (x : P) :
    value (aff a b c) x = a + b*x.1 + c*x.2 := by
  simp [value,aff,atPt]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma aff_deg (a b c : ℝ) : (aff a b c).totalDegree ≤ 1 := by
  refine (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans ?_) ?_)
  · refine max_le (by simp) ((totalDegree_mul ..).trans (by simp))
  exact (totalDegree_mul ..).trans (by simp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma as_aff {f : Curve} (small : f.totalDegree ≤ 1) :
    ∃ a b c, f = aff a b c := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have uu : u ≠ 0 := by simp [u]
  have vv : v ≠ 0 := by simp [v]
  have uv : u ≠ v := by
    intro e
    simpa [u,v] using congrArg (fun g : Fin 2 →₀ ℕ => g 0) e
  refine ⟨f.coeff 0,f.coeff u,f.coeff v,?_⟩
  ext m
  simp only [aff,MvPolynomial.coeff_add,coeff_C,coeff_C_mul,coeff_X]
  by_cases a : 0 = m
  · subst m; simp [← show u = Finsupp.single 0 1 from rfl,← show v = Finsupp.single 1 1 from rfl,uu,vv]
  by_cases b : u = m
  · subst m; simp [← show u = Finsupp.single 0 1 from rfl,← show v = Finsupp.single 1 1 from rfl,
      uu.symm,uv.symm]
  by_cases c : v = m
  · subst m; simp [← show u = Finsupp.single 0 1 from rfl,← show v = Finsupp.single 1 1 from rfl,
      vv.symm,uv]
  have hzero : f.coeff m = 0 := by
    by_contra h
    have e := (le_totalDegree (mem_support_iff.mpr h)).trans small
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at e
    rcases (show m 0 = 0 ∧ m 1 = 0 ∨ m 0 = 1 ∧ m 1 = 0 ∨ m 0 = 0 ∧ m 1 = 1 by omega)
      with e0|e1|e2
    · apply a; ext i; fin_cases i <;> simp [e0]
    · apply b; ext i; fin_cases i <;> simp [u,e1]
    · apply c; ext i; fin_cases i <;> simp [v,e2]
  change _ = _ + f.coeff u * (if u = m then 1 else 0) + f.coeff v * (if v = m then 1 else 0)
  simp [a,b,c,hzero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma prime_linear {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext m; simpa [z] using hx m
  simp [e] at h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def propTo (q p : Curve) : Prop := ∃ t : ℝ, t ≠ 0 ∧ q = C t * p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma prop_dvd {p q : Curve} (edge : p.totalDegree = 1) (short : q.totalDegree ≤ 1)
    (nz : q ≠ 0) (d : p ∣ q) : propTo q p := by
  obtain ⟨r,rfl⟩ := d
  have nr := right_ne_zero_of_mul nz
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) nr,edge] at short
  have e := (totalDegree_eq_zero_iff_eq_C (p := r)).mp (by omega)
  refine ⟨_,?_,(mul_comm p r).trans (congrArg (· * p) e)⟩
  intro h
  rw [h,map_zero] at e
  exact nr e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def edge (x z : P) : Curve := aff (wedge x z) (x.2-z.2) (z.1-x.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma edge_value (x z y : P) : value (edge x z) y = wedge (x-y) (z-y) := by
  rw [edge,aff_value]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma edge_at_left (x z : P) : value (edge x z) x = 0 := by
  rw [edge_value,sub_self]
  simp [wedge]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma edge_at_right (x z : P) : value (edge x z) z = 0 := by
  rw [edge_value,sub_self]
  simp [wedge]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma edge_flip (x z : P) : edge z x = -edge x z := by
  unfold edge aff
  rw [show wedge z x = -wedge x z by unfold wedge;ring,
    show z.2-x.2 = -(x.2-z.2) by ring,show x.1-z.1 = -(z.1-x.1) by ring]
  simp only [map_neg]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma edge_degree {x z : P} (h : x ≠ z) : (edge x z).totalDegree = 1 := by
  have small : (edge x z).totalDegree ≤ 1 := aff_deg ..
  by_contra hl
  have hc := (totalDegree_eq_zero_iff_eq_C (p := edge x z)).mp (by omega)
  have van (y : P) : value (edge x z) y = 0 := by
    rw [← edge_at_left x z, hc]
    simp [value]
  have a := van (0,0)
  have b := van (1,0)
  have c := van (0,1)
  simp only [edge,aff_value,mul_zero,mul_one,add_zero] at a b c
  exact h (Prod.ext (by linarith) (by linarith))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma edge_prime {x z : P} (h : x ≠ z) : Prime (edge x z) := prime_linear (edge_degree h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma aff_factors {x z : P} (ne : x ≠ z) {a b c : ℝ}
    (l : a+b*x.1+c*x.2 = 0) (r : a+b*z.1+c*z.2 = 0) :
    ∃ t : ℝ, a = t*wedge x z ∧ b = t*(x.2-z.2) ∧ c = t*(z.1-x.1) := by
  by_cases h : x.2-z.2 = 0
  · have k : z.1-x.1 ≠ 0 := sub_ne_zero.mpr fun e => ne (Prod.ext e.symm (sub_eq_zero.mp h))
    refine ⟨c/(z.1-x.1),?_,?_,(div_mul_cancel₀ _ k).symm⟩
    · unfold wedge
      field_simp
      linear_combination z.1*l - x.1*r
    · field_simp
      linear_combination r-l
  refine ⟨b/(x.2-z.2),?_,(div_mul_cancel₀ _ h).symm,?_⟩
  · unfold wedge
    field_simp
    linear_combination x.2*r - z.2*l
  field_simp
  linear_combination l-r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma unique_line {x z : P} (ne : x ≠ z) {f : Curve} (nz : f ≠ 0)
    (deg : f.totalDegree ≤ 1) (l : value f x = 0) (r : value f z = 0) :
    propTo f (edge x z) := by
  obtain ⟨a,b,c,rfl⟩ := as_aff deg
  rw [aff_value] at l r
  obtain ⟨t,rfl,rfl,rfl⟩ := aff_factors ne l r
  refine ⟨t,?_,?_⟩
  · rintro rfl
    exact nz (by simp [aff])
  simp only [aff,edge,map_mul]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma value_of_dvd {f g : Curve} {p : P} (h : f ∣ g) (v : value f p = 0) :
    value g p = 0 := by
  obtain ⟨b,rfl⟩ := h
  unfold value at *
  rw [map_mul,v,zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma split_quadratic {x z : P} {p q : Curve} (pd : p.totalDegree = 1)
    (qn : q ≠ 0) (qd : q.totalDegree ≤ 2) (d : p ∣ q) (ne : x ≠ z)
    (px : value p x ≠ 0) (pz : value p z ≠ 0)
    (qx : value q x = 0) (qz : value q z = 0) :
    propTo q (p * edge x z) := by
  obtain ⟨r,rfl⟩ := d
  have nr := right_ne_zero_of_mul qn
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul qn) nr,pd] at qd
  unfold value at qx qz px pz
  rw [map_mul] at qx qz
  obtain ⟨t,nt,rfl⟩ := unique_line ne nr (by omega)
    ((mul_eq_zero.mp qx).resolve_left px) ((mul_eq_zero.mp qz).resolve_left pz)
  exact ⟨t,nt,by ring⟩
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open TrivSqZeroExt
noncomputable section
variable {ι : Type} {R : Type*} [CommRing R]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma wedge_swap (a b : Pt R) : wedge a b = - wedge b a := by unfold wedge; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma self_wedge (a : Pt R) : wedge a a = 0 := by unfold wedge; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma wedge_smul (v w : Pt R) (t : R) : wedge (t • v) w = t * wedge v w := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma wedge_smul' (v w : Pt R) (t : R) : wedge v (t • w) = t * wedge v w := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma wedge_line (a b : Pt R) (y : Pt R) :
    wedge a b = wedge (a-y) (b-y) + wedge (a-b) y := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma syzygy (a b c y : Pt R) :
    wedge a y * wedge b c + wedge b y * wedge c a + wedge c y * wedge a b = 0 := by
  unfold wedge
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma move_origin (x z : ι → Pt R) (y : Pt R) (i j h : ι) :
    trio x z i j h =
    wedge (x i-y) (z i-y) * wedge (x j-z j) (x h-z h) +
    wedge (x j-y) (z j-y) * wedge (x h-z h) (x i-z i) +
    wedge (x h-y) (z h-y) * wedge (x i-z i) (x j-z j) := by
  unfold trio
  rw [wedge_line (x i) (z i) y, wedge_line (x j) (z j) y, wedge_line (x h) (z h) y]
  linear_combination syzygy (x i-z i) (x j-z j) (x h-z h) y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def AtPivot (x z : ι → P) (y : P) (s : ι → ℝ) : Prop :=
  ∀ i, x i-y = (1-s i) • (x i-z i) ∧ z i-y = (-s i) • (x i-z i)
variable {x z u v : ι → P} {y : P} {s : ι → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma AtPivot.col (p : AtPivot x z y s) (i : ι) : wedge (x i-y) (z i-y) = 0 := by
  rw [(p i).1,(p i).2,wedge_smul,wedge_smul',self_wedge,mul_zero,mul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma AtPivot.perspective (p : AtPivot x z y s) : perspective x z := by
  intro i j h
  rw [move_origin x z y]
  simp [p.col]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def fixedPt (y : P) : Pt D := ((y.1,0),(y.2,0))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shift (a : ℝ) : D := (0,a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma at_motion (p : AtPivot x z y s) (u : ι → P) (i : ι) :
    wedge (moving x u i - fixedPt y) (moving z 0 i - fixedPt y) =
      shift (s i * wedge (x i-z i) (u i)) := by
  apply TrivSqZeroExt.ext
  · exact p.col i
  have aux : wedge (u i) (z i-y) = s i * wedge (x i-z i) (u i) := by
    rw [(p i).2,wedge_smul',wedge_swap (u i)]
    ring
  rw [← aux]
  change ((x i).1-y.1)*(0-0) + ((u i).1-0)*((z i).2-y.2) -
    (((x i).2-y.2)*(0-0) + ((u i).2-0)*((z i).1-y.1)) =
    (u i).1*((z i).2-y.2)-(u i).2*((z i).1-y.1)
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma infinitesimal (a : ℝ) (b : D) : (shift a * b).snd = a*b.fst := by
  change (0:ℝ)*b.snd + a*b.fst = _
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def linearTerm (x u : ι → P) (y : P) (s : ι → ℝ) (i j h : ι) :=
  (s i * wedge (x i-y) (u i)) * wedge (x j-y) (x h-y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma derivative (p : AtPivot x z y s) (adm : admissible x z u) (i j h : ι) :
    linearTerm x u y s i j h + linearTerm x u y s j h i +
      linearTerm x u y s h i j = 0 := by
  have e := adm i j h
  rw [move_origin _ _ (fixedPt y),at_motion p,at_motion p,at_motion p] at e
  apply_fun TrivSqZeroExt.snd at e
  rw [snd_add,snd_add,infinitesimal,infinitesimal,infinitesimal] at e
  change s i * wedge (x i-z i) (u i) * wedge (x j-z j) (x h-z h) +
    s j * wedge (x j-z j) (u j) * wedge (x h-z h) (x i-z i) +
    s h * wedge (x h-z h) (u h) * wedge (x i-z i) (x j-z j) = 0 at e
  unfold linearTerm
  rw [(p i).1,(p j).1,(p h).1]
  simp only [wedge_smul,wedge_smul']
  linear_combination (1-s i)*(1-s j)*(1-s h) * e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ray (x u v : ι → P) (y : P) (i : ι) : P :=
  (wedge (x i-y) (u i), wedge (x i-y) (v i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma proportional (p : AtPivot x z y s) (a : admissible x z u) (b : admissible x z v)
    (i j h : ι) :
    (s j * wedge (ray x u v y i) (ray x u v y j)) * wedge (x i-y) (x h-y) =
    (s h * wedge (ray x u v y i) (ray x u v y h)) * wedge (x i-y) (x j-y) := by
  have du := derivative p a i j h
  have dv := derivative p b i j h
  unfold linearTerm at du dv
  rw [wedge_swap (x h-y) (x i-y)] at du dv
  change (s j * (wedge (x i-y) (u i)*wedge (x j-y) (v j) -
      wedge (x i-y) (v i)*wedge (x j-y) (u j))) * _ =
    (s h * (wedge (x i-y) (u i)*wedge (x h-y) (v h) -
      wedge (x i-y) (v i)*wedge (x h-y) (u h))) * _
  linear_combination wedge (x i-y) (v i)*du - wedge (x i-y) (u i)*dv
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open MvPolynomial
noncomputable section
variable {ι : Type}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def offset (a u : P) := aff (wedge a u) (-u.2) u.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma offset_eval (a u y : P) : value (offset a u) y = wedge (a-y) u := by
  rw [offset,aff_value]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def quad (x u v : ι → P) (i j : ι) : Curve :=
  offset (x i) (u i) * offset (x j) (v j) - offset (x i) (v i) * offset (x j) (u j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma quad_degree (x u v : ι → P) (i j : ι) :
    (quad x u v i j).totalDegree ≤ 2 := by
  have h (a b : P) : (offset a b).totalDegree ≤ 1 := aff_deg ..
  refine (totalDegree_sub ..).trans (max_le ?_ ?_) <;>
    exact (totalDegree_mul ..).trans (Nat.add_le_add (h ..) (h ..))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma quad_eval (x u v : ι → P) (i j : ι) (y : P) :
    value (quad x u v i j) y = wedge (ray x u v y i) (ray x u v y j) := by
  have r (a b : P) : eval (atPt y) (offset a b) = wedge (a-y) b := offset_eval ..
  unfold value quad
  simp only [map_sub,map_mul,r]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma quad_flip (x u v : ι → P) (i j : ι) : quad x u v j i = - quad x u v i j := by
  unfold quad
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma quad_zero_left (x u v : ι → P) (i j : ι) : value (quad x u v i j) (x i) = 0 := by
  rw [quad_eval]
  simp [ray,wedge]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma quad_zero_right (x u v : ι → P) (i j : ι) : value (quad x u v i j) (x j) = 0 := by
  rw [quad_eval]
  simp [ray,wedge]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma frozen {x u v : ι → P} {i j : ι} (h : x i ≠ x j)
    (du : u i = (1,0)) (dv : v i = (0,1)) (zero : quad x u v i j = 0) :
    u j = 0 ∧ v j = 0 := by
  let a := x j - x i
  have e (w : P) : w.1 * wedge (a+w) (u j) + w.2 * wedge (a+w) (v j) = 0 := by
    have g := quad_eval x u v i j (x i-w)
    rw [zero,show value 0 (x i-w) = 0 by simp [value]] at g
    unfold ray at g
    rw [du,dv,sub_sub_cancel,show x j - (x i-w) = a+w by unfold a; abel] at g
    simp only [wedge, mul_one, mul_zero, sub_zero, zero_sub] at g ⊢
    linear_combination g
  have e1 := e (1,0)
  have e2 := e (-1,0)
  have e3 := e (0,1)
  have e4 := e (0,-1)
  have e5 := e (1,1)
  simp only [wedge,Prod.fst_add,Prod.snd_add] at e1 e2 e3 e4 e5
  have h1 : (u j).2 = 0 := by linarith
  have h2 : (v j).1 = 0 := by linarith
  have h3 : (u j).1 = (v j).2 := by linarith
  rw [h1] at e1
  rw [h2] at e3
  have h4 : a.2*(u j).1 = 0 := by linarith
  have h5 : a.1*(v j).2 = 0 := by linarith
  have h6 : (u j).1 = 0 := by
    by_contra nz
    rw [← h3] at h5
    apply h
    exact (sub_eq_zero.mp (show x j - x i = 0 from Prod.ext
      ((mul_eq_zero.mp h5).resolve_right nz) ((mul_eq_zero.mp h4).resolve_right nz))).symm
  exact ⟨Prod.ext h6 h1,Prod.ext h2 (h3.symm.trans h6)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Cell (x z : ι → P) (y : P) (s : ι → ℝ) : Prop where
  on : AtPivot x z y s
  nz : ∀ i, s i ≠ 0
  nt : ∀ i, 1-s i ≠ 0
  sep : ∀ i j, i ≠ j → wedge (x i-y) (x j-y) ≠ 0
variable {x z u v : ι → P} {y : P} {s : ι → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Cell.distinct (o : Cell x z y s) : Function.Injective x := by
  intro i j h
  by_contra ne
  exact o.sep i j ne (by rw [h,self_wedge])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Cell.apart (o : Cell x z y s) {i j : ι} (h : i ≠ j) : x i ≠ y := by
  intro b
  exact o.sep i j h (by rw [b,sub_self]; simp [wedge])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma nontrivial_quad (o : Cell x z y s) (a : admissible x z u) (b : admissible x z v)
    (i j k : ι) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (du : u i = (1,0)) (dv : v i = (0,1)) :
    quad x u v i j ≠ 0 ∨ quad x u v i k ≠ 0 := by
  by_contra! e
  obtain ⟨ju,jv⟩ := frozen (o.distinct.ne ij) du dv e.1
  obtain ⟨ku,kv⟩ := frozen (o.distinct.ne ik) du dv e.2
  have g (d : ι → P) (ad : admissible x z d) (j0 : d j = 0) (k0 : d k = 0) :
      wedge (x i-y) (d i) = 0 := by
    have r := derivative o.on ad i j k
    have e0 (w : P) : wedge w 0 = 0 := by simp [wedge]
    simp only [linearTerm,j0,k0,e0,mul_zero,zero_mul,add_zero] at r
    exact (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (o.sep j k jk))).resolve_left (o.nz i)
  have e1 := g u a ju ku
  have e2 := g v b jv kv
  rw [du] at e1
  rw [dv] at e2
  simp only [wedge,mul_zero,mul_one,sub_zero,zero_sub,neg_eq_zero] at e1 e2
  exact o.apart ij (sub_eq_zero.mp (Prod.ext e2 e1))
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma const_prop {p q : Curve} (pn : p ≠ 0) (qn : q ≠ 0)
    (pd : p.totalDegree = 0) (qd : q.totalDegree = 0) : propTo q p := by
  have hp := (totalDegree_eq_zero_iff_eq_C (p := p)).mp pd
  have hq := (totalDegree_eq_zero_iff_eq_C (p := q)).mp qd
  have u : p.coeff 0 ≠ 0 := fun e => pn (by rw [hp,e,map_zero])
  have v : q.coeff 0 ≠ 0 := fun e => qn (by rw [hq,e,map_zero])
  exact ⟨q.coeff 0 / p.coeff 0,div_ne_zero v u, by
    calc
      q = C (q.coeff 0) := hq
      _ = C (q.coeff 0 / p.coeff 0) * C (p.coeff 0) := by rw [← map_mul,div_mul_cancel₀ _ u]
      _ = _ := by rw [← hp]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma affine_square {a b c d : Curve} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0)
    (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1)
    (hc : c.totalDegree ≤ 1) (hd : d.totalDegree ≤ 1) (eq : a*c = b*d) :
    propTo b a ∨ propTo d a := by
  by_cases u : a.totalDegree = 1
  · rcases (prime_linear u).dvd_or_dvd (show a ∣ b*d from ⟨c,eq.symm⟩) with h|h
    · exact Or.inl (prop_dvd u hb bn h)
    exact Or.inr (prop_dvd u hd dn h)
  have e := congrArg totalDegree eq
  rw [totalDegree_mul_of_isDomain an cn,totalDegree_mul_of_isDomain bn dn] at e
  by_cases q : b.totalDegree = 0
  · exact Or.inl (const_prop an bn (by omega) q)
  exact Or.inr (const_prop an dn (by omega) (by omega))
variable {ι : Type}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sec (x : ι → P) (i j : ι) := edge (x i) (x j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def box (x u v : ι → P) (i j k h : ι) :=
  quad x u v i j * quad x u v k h * sec x i h * sec x k j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ratio (x u v : ι → P) : Prop :=
  ∃ i j h, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧
    propTo (quad x u v i j * sec x i h) (quad x u v i h * sec x i j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Room (x : ι → P) : Prop where
  four : ∃ i j k h : ι, i ≠ j ∧ i ≠ k ∧ i ≠ h ∧ j ≠ k ∧ j ≠ h ∧ k ≠ h
  off : ∀ i j, i ≠ j → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    value (sec x i j) (x a) ≠ 0 ∧ value (sec x i j) (x b) ≠ 0 ∧
      value (sec x i j) (x c) ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Pattern (x u v : ι → P) : Prop where
  inj : Function.Injective x
  nz : ∀ i j, i ≠ j → quad x u v i j ≠ 0
  swap : ∀ i j k h, box x u v i j k h = box x u v i h k j
variable {x u v : ι → P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma prime_box {p q r t f g h l : Curve} (ep : Prime p) (bad : ¬ p ∣ q)
    (da : ¬ p ∣ r) (db : ¬ p ∣ t) (e : q*f*t*r=g*h*p*l) : p ∣ f := by
  have d : p ∣ q*f*t*r := e.symm ▸ (dvd_mul_of_dvd_left (dvd_mul_left p (g*h)) l)
  have a := (ep.dvd_or_dvd d).resolve_right da
  have b := (ep.dvd_or_dvd a).resolve_right db
  exact (ep.dvd_or_dvd b).resolve_left bad
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Pattern.divide (A : Pattern x u v) {i j a b : ι} (ij : i ≠ j)
    (bad : ¬ sec x i j ∣ quad x u v i j) (ab : a ≠ b)
    (ha : value (sec x i j) (x a) ≠ 0) (hb : value (sec x i j) (x b) ≠ 0) :
    propTo (quad x u v a b) (sec x i j * sec x a b) := by
  have ep : Prime (sec x i j) := edge_prime (A.inj.ne ij)
  have da : ¬ sec x i j ∣ sec x a j := by
    intro d
    have e := value_of_dvd (p := x i) d (edge_at_left (x i) (x j))
    rw [sec,edge_value] at e
    apply ha
    rw [sec,edge_value]
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination -e
  have db : ¬ sec x i j ∣ sec x i b := by
    intro d
    have e := value_of_dvd (p := x j) d (edge_at_right (x i) (x j))
    rw [sec,edge_value] at e
    apply hb
    rw [sec,edge_value]
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination -e
  have q := prime_box (p := sec x i j) (q := quad x u v i j) (f := quad x u v a b)
    (g := quad x u v i b) (h := quad x u v a j) (l := sec x a b)
    ep bad da db (A.swap i j a b)
  exact split_quadratic (x := x a) (z := x b) (p := sec x i j) (q := quad x u v a b)
    (edge_degree (A.inj.ne ij)) (A.nz a b ab) (quad_degree x u v a b) q
    (A.inj.ne ab) ha hb (quad_zero_left x u v a b) (quad_zero_right x u v a b)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Pattern.bad_line (A : Pattern x u v) (R : Room x)
    {i j : ι} (ij : i ≠ j) (bad : ¬ sec x i j ∣ quad x u v i j) :
    ratio x u v := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := R.off i j ij
  obtain ⟨t,nt,e⟩ := A.divide ij bad ab ha hb
  obtain ⟨w,nw,f⟩ := A.divide ij bad ac ha hc
  refine ⟨a,b,c,ab,ac,bc,t/w,div_ne_zero nt nw,?_⟩
  rw [e,f]
  have key : (C (t/w) : Curve) * C w = C t := by rw [← map_mul,div_mul_cancel₀ _ nw]
  calc
    _ = C t * (sec x i j * sec x a b * sec x a c) := by ring
    _ = _ := by rw [← key]; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Pattern.factor (A : Pattern x u v) {i j : ι} (ij : i ≠ j)
    (d : sec x i j ∣ quad x u v i j) :
    ∃ b : Curve, b ≠ 0 ∧ b.totalDegree ≤ 1 ∧ quad x u v i j = sec x i j * b := by
  obtain ⟨b,e⟩ := d
  have n := A.nz i j ij
  have q := quad_degree x u v i j
  rw [e] at n q
  have s : (sec x i j).totalDegree = 1 := edge_degree (A.inj.ne ij)
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),s] at q
  exact ⟨b,right_ne_zero_of_mul n,by omega,e⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Pattern.constant_ratio (A : Pattern x u v) (R : Room x) : ratio x u v := by
  by_cases all_d : ∀ i j, i ≠ j → sec x i j ∣ quad x u v i j
  · obtain ⟨i,j,k,h,ij,ik,ih,jk,jh,kh⟩ := R.four
    obtain ⟨a,an,ad,ea⟩ := A.factor ij (all_d i j ij)
    obtain ⟨b,bn,bd,eb⟩ := A.factor ih (all_d i h ih)
    obtain ⟨c,cn,cd,ec⟩ := A.factor kh (all_d k h kh)
    obtain ⟨d,dn,dd,ed⟩ := A.factor jk.symm (all_d k j jk.symm)
    have sn (p q : ι) (pq : p ≠ q) : sec x p q ≠ 0 :=
      (edge_prime (A.inj.ne pq)).ne_zero
    have e : a*c = b*d := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sn _ _ ij) (sn _ _ kh))
        (mul_ne_zero (sn _ _ ih) (sn _ _ jk.symm)))
      have eq := A.swap i j k h
      unfold box at eq
      rw [ea,eb,ec,ed] at eq
      linear_combination eq
    rcases affine_square an bn cn dn ad bd cd dd e with ⟨t,h₁,tb⟩ | ⟨t,h₁,td⟩
    · refine ⟨i,h,j,ih,ij,jh.symm,t,h₁,?_⟩
      rw [ea,eb,tb]
      ring
    refine ⟨j,k,i,jk,ij.symm,ik.symm,t,h₁,?_⟩
    rw [quad_flip _ _ _ k j,quad_flip _ _ _ i j,ed,ea,td]
    unfold sec
    rw [edge_flip (x k) (x j),edge_flip (x i) (x j)]
    ring
  push Not at all_d
  obtain ⟨i,j,ij,bad⟩ := all_d
  exact A.bad_line R ij bad
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Products
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma overlap_sq {I X : Type*} [DecidableEq X] (S : Finset I) (U : Finset X)
    (p : I → Finset X) (h : ∀ i ∈ S, p i ⊆ U) :
    (∑ i ∈ S, (p i).card)^2 ≤ U.card *
      ∑ i ∈ S, ∑ j ∈ S, (p i ∩ p j).card := by
  let c := fun x => (S.filter fun i => x ∈ p i).card
  have fst : (∑ i ∈ S, (p i).card) = ∑ x ∈ U, c x := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := U) (fun i x => x ∈ p i))
    refine sum_congr rfl fun i hi => congrArg card ?_
    ext x
    change x ∈ p i ↔ x ∈ U.filter (fun y => y ∈ p i)
    rw [mem_filter]
    exact ⟨fun hx => ⟨h i hi hx,hx⟩, And.right⟩
  have snd : (∑ i ∈ S, ∑ j ∈ S, (p i ∩ p j).card) = ∑ x ∈ U, c x ^ 2 := by
    rw [← sum_product']
    refine Eq.trans ?_ ((sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S ×ˢ S) (t := U) (fun z x => x ∈ p z.1 ∧ x ∈ p z.2)).trans ?_)
    · refine sum_congr rfl fun z hz => congrArg card ?_
      ext x
      change x ∈ p z.1 ∩ p z.2 ↔ x ∈ U.filter (fun y => y ∈ p z.1 ∧ y ∈ p z.2)
      rw [mem_inter,mem_filter]
      exact ⟨fun hx => ⟨h z.1 (mem_product.mp hz).1 hx.1,hx⟩, And.right⟩
    · refine sum_congr rfl fun x _ => ?_
      dsimp [c]
      rw [sq, ← card_product]
      congr 1
      ext z
      simp [bipartiteBelow, and_and_and_comm]
  rw [fst,snd]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) U 1 c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shifts (A : Finset G) (d : G) := A.filter fun a => a*d ∈ A
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def frequent (A : Finset G) (c : ℕ) :=
  (A⁻¹ * A).filter fun d => A.card ≤ c * (shifts A d).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma shifts_inv (A : Finset G) (d : G) : (shifts A d).card ≤ (shifts A d⁻¹).card := by
  refine card_le_card_of_injOn (fun a => a*d) ?_ (fun _ _ _ _ h => mul_right_cancel h)
  intro a ha
  obtain ⟨am,ad⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ad,by simpa using am⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma inv_mem_frequent {A : Finset G} {c : ℕ} {d : G} (h : d ∈ frequent A c) :
    d⁻¹ ∈ frequent A c := by
  obtain ⟨hm,hc⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨?_,hc.trans (Nat.mul_le_mul_left _ (shifts_inv ..))⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hm
  obtain ⟨y,hy,rfl⟩ := mem_inv.mp ha
  exact mem_mul.mpr ⟨b⁻¹,mem_inv.mpr ⟨b,hb,rfl⟩,y,hy,by simp⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma one_mem_frequent {A : Finset G} (ha : A.Nonempty) {c : ℕ} (hc : 0 < c) :
    1 ∈ frequent A c := by
  obtain ⟨a,am⟩ := ha
  refine mem_filter.mpr ⟨mem_mul.mpr ⟨a⁻¹,mem_inv.mpr ⟨a,am,rfl⟩,a,am,inv_mul_cancel a⟩,?_⟩
  simpa [shifts] using Nat.le_mul_of_pos_left A.card hc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma overlap_into_shifts (A : Finset G) (a b : G) :
    ((A.image fun x => a*x⁻¹) ∩ (A.image fun x => b*x⁻¹)).card ≤
      (shifts A (a⁻¹*b)).card := by
  refine card_le_card_of_injOn (fun z => z⁻¹*a) ?_ (fun _ _ _ _ h =>
    inv_injective (mul_right_cancel h))
  intro z hz
  obtain ⟨u,v⟩ := mem_inter.mp hz
  refine mem_filter.mpr ⟨?_,?_⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    simpa [mul_assoc] using hx
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp v
    simpa [mul_assoc] using hx
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem card_frequent (A : Finset G) (ha : A.Nonempty) {K : ℕ}
    (small : (A*A⁻¹).card ≤ K*A.card) : A.card ≤ 2*K*(frequent A (2*K)).card := by
  let B := fun a => A.image (fun x => a*x⁻¹)
  have cb (a : G) : (B a).card = A.card :=
    card_image_of_injective _ (fun _ _ h => inv_injective (mul_left_cancel h))
  have sub : ∀ a ∈ A, B a ⊆ A*A⁻¹ := by
    rintro a aa z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mul_mem_mul aa (mem_inv.mpr ⟨x,hx,rfl⟩)
  have cs := (overlap_sq A _ B sub).trans (Nat.mul_le_mul_right _ small)
  simp only [cb,sum_const,Nat.nsmul_eq_mul] at cs
  let D := frequent A (2*K)
  have row (a : G) (aa : a ∈ A) :
      2*K * ∑ b ∈ A, (B a ∩ B b).card ≤ (A.card + 2*K*D.card)*A.card := by
    have bd : (A.filter fun b => a⁻¹*b ∈ D).card ≤ D.card :=
      card_le_card_of_injOn (fun b => a⁻¹*b) (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ _ h => mul_left_cancel h)
    rw [mul_sum]
    calc
      _ ≤ ∑ b ∈ A, (A.card + if a⁻¹*b ∈ D then 2*K*A.card else 0) := by
        apply sum_le_sum
        intro b bb
        split
        · have le := (card_le_card (inter_subset_left (s₁ := B a) (s₂ := B b))).trans_eq (cb a)
          exact le_add_left (Nat.mul_le_mul_left _ le)
        · rename_i h
          have hh : 2*K*(shifts A (a⁻¹*b)).card < A.card :=
            lt_of_not_ge (fun e => h (mem_filter.mpr
              ⟨mul_mem_mul (mem_inv.mpr ⟨a,aa,rfl⟩) bb,e⟩))
          rw [add_zero]
          exact (Nat.mul_le_mul_left _ (overlap_into_shifts ..)).trans hh.le
      _ = A.card*A.card + (A.filter fun b => a⁻¹*b ∈ D).card * (2*K*A.card) := by
        rw [sum_add_distrib, ← sum_filter]
        simp
      _ ≤ A.card*A.card + D.card*(2*K*A.card) := Nat.add_le_add_left (Nat.mul_le_mul_right _ bd) _
      _ = _ := by ring
  have allrows : 2*K*(∑ a ∈ A, ∑ b ∈ A, (B a ∩ B b).card) ≤
      A.card*((A.card+2*K*D.card)*A.card) := by
    rw [mul_sum]
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum row
  have hn := ha.card_pos
  have key : A.card + A.card ≤ A.card + 2*K*D.card := by
    apply Nat.le_of_mul_le_mul_left (c := A.card^3) _ (by positivity)
    calc
      _ = 2*((A.card*A.card)^2) := by ring
      _ ≤ 2*(K*A.card*(∑ a ∈ A, ∑ b ∈ A, (B a ∩ B b).card)) := Nat.mul_le_mul_left _ cs
      _ = A.card*(2*K*(∑ a ∈ A, ∑ b ∈ A, (B a ∩ B b).card)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ allrows).trans_eq (by ring)
  exact Nat.le_of_add_le_add_left key
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pairs_bound (L T R : Finset G) (n c : ℕ)
    (rep : ∀ y ∈ R, n ≤ c * ((L ×ˢ T).filter fun ab => ab.1 * ab.2 = y).card) :
    n*R.card ≤ c*(L.card*T.card) := by
  calc
    _ = ∑ _ ∈ R, n := by simp [mul_comm]
    _ ≤ _ := sum_le_sum rep
    _ = c*((L ×ˢ T).filter fun ab => ab.1 * ab.2 ∈ R).card := by
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter (L ×ˢ T) R (fun ab => ab.1*ab.2)]
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_filter_le ..).trans_eq (card_product ..))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grow_once (B A : Finset G) (c : ℕ) :
    A.card*(B*frequent A c*A⁻¹).card ≤ c*((B*A⁻¹).card*(A*A⁻¹).card) := by
  apply pairs_bound
  intro y hy
  obtain ⟨z,hz,t,ht,rfl⟩ := mem_mul.mp hy
  obtain ⟨b,hb,d,hd,rfl⟩ := mem_mul.mp hz
  refine (mem_filter.mp hd).2.trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card_of_injOn (fun a => (b*a⁻¹,a*d*t)) ?_ (fun _ _ _ _ e =>
    inv_injective (mul_left_cancel (congrArg Prod.fst e)))
  intro a ha
  obtain ⟨am,ad⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul hb (mem_inv.mpr ⟨a,am,rfl⟩),
    mul_mem_mul ad ht⟩, by dsimp; group⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bound (K m : ℕ) := K * (2*K*K)^m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem growth (A : Finset G) (ha : A.Nonempty) {K : ℕ}
    (small : (A*A⁻¹).card ≤ K*A.card) (m : ℕ) :
    (A*frequent A (2*K)^m*A⁻¹).card ≤ bound K m*A.card := by
  induction m with
  | zero => simpa [bound] using small
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    apply Nat.le_of_mul_le_mul_left _ ha.card_pos
    refine (grow_once ..).trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul ih small)).trans_eq (by
      unfold bound
      rw [pow_succ]
      ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem right_growth (A : Finset G) (ha : A.Nonempty) {K : ℕ}
    (small : (A*A⁻¹).card ≤ K*A.card) (m : ℕ) :
    (A*frequent A (2*K)^m).card ≤ bound K m*A.card :=
  (card_le_card_mul_right (by simpa using ha : (A⁻¹).Nonempty)).trans (growth A ha small m)
end OrchardRoots.Products
end
section
namespace OrchardRoots
open Finset Products
open scoped Pointwise Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Capped {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset V) (k : ℕ) : Prop :=
  ∀ T ⊆ S, ∀ p v : V, (∀ x ∈ T, ∃ t : ℝ, x = p + t • v) → T.card ≤ k
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Homot (V : Type*) where
  scale : ℝ
  offset : V
  nz : scale ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Homot.ext {V : Type*} {g h : Homot V} (a : g.scale = h.scale)
    (b : g.offset = h.offset) : g = h := by
  cases g
  cases h
  simp only [Homot.mk.injEq]
  exact ⟨a,b⟩
namespace Homot
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
instance : One (Homot V) where
  one := ⟨1,0,one_ne_zero⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
instance : Mul (Homot V) where
  mul g h := ⟨g.scale*h.scale,g.offset + g.scale • h.offset,mul_ne_zero g.nz h.nz⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
instance : Inv (Homot V) where
  inv g := ⟨g.scale⁻¹,-(g.scale⁻¹ • g.offset),inv_ne_zero g.nz⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma mul_scale (g h : Homot V) : (g*h).scale = g.scale*h.scale := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma mul_offset (g h : Homot V) :
    (g*h).offset = g.offset + g.scale • h.offset := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma inv_scale (g : Homot V) : g⁻¹.scale = g.scale⁻¹ := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma inv_offset (g : Homot V) : g⁻¹.offset = -(g.scale⁻¹ • g.offset) := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Module ℝ V] in
@[simp] lemma one_scale : (1 : Homot V).scale = 1 := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Module ℝ V] in
@[simp] lemma one_offset : (1 : Homot V).offset = 0 := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
instance : Group (Homot V) where
  one_mul g := by apply Homot.ext <;> simp
  mul_one g := by apply Homot.ext <;> simp
  mul_assoc g h i := by apply Homot.ext <;> simp [mul_assoc,mul_smul,smul_add,add_assoc]
  inv_mul_cancel g := by apply Homot.ext <;> simp [g.nz]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def atPoint (g : Homot V) (x : V) := g.offset + g.scale • x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma one_at (x : V) : (1 : Homot V).atPoint x = x := by simp [atPoint]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mul_at (g h : Homot V) (x : V) : (g*h).atPoint x = g.atPoint (h.atPoint x) := by
  simp [atPoint,add_assoc,mul_smul,smul_add]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma inv_at (g : Homot V) (x : V) : g⁻¹.atPoint (g.atPoint x) = x := by
  rw [← mul_at,inv_mul_cancel,one_at]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma at_inv (g : Homot V) (x : V) : g.atPoint (g⁻¹.atPoint x) = x := by
  rw [← mul_at,mul_inv_cancel,one_at]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma at_injective (g : Homot V) : Function.Injective g.atPoint :=
  Function.LeftInverse.injective (g := g⁻¹.atPoint) (inv_at g)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma eq_of_two {g h : Homot V} {x y : V} (xy : x ≠ y)
    (hx : g.atPoint x = h.atPoint x) (hy : g.atPoint y = h.atPoint y) : g = h := by
  have e : (g.scale - h.scale) • (x-y) = 0 := by
    unfold atPoint at hx hy
    rw [sub_smul,smul_sub,smul_sub]
    apply sub_eq_zero.mpr
    have hh := congrArg₂ (fun a b : V => a - b) hx hy
    simpa only [add_sub_add_left_eq_sub] using hh
  have s := sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr xy))
  unfold atPoint at hx
  rw [s] at hx
  exact Homot.ext s (add_right_cancel hx)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def trans (v : V) : Homot V := ⟨1,v,one_ne_zero⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [AddCommGroup V] [Module ℝ V] in
@[simp] lemma trans_offset (v : V) : (trans v).offset = v := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [AddCommGroup V] [Module ℝ V] in
@[simp] lemma trans_scale (v : V) : (trans v).scale = 1 := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Module ℝ V] in
@[simp] lemma trans_zero : trans (0 : V) = 1 := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma trans_mul (v w : V) : trans v * trans w = trans (v+w) := by apply Homot.ext <;> simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma trans_inv (v : V) : (trans v)⁻¹ = trans (-v) := by apply Homot.ext <;> simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma trans_pow (v : V) (n : ℕ) : (trans v)^n = trans ((n : ℝ) • v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,trans_mul,Nat.cast_succ,add_smul,one_smul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma conjugate (g : Homot V) (v : V) : g * trans v * g⁻¹ = trans (g.scale • v) := by
  apply Homot.ext <;> simp [← mul_smul,g.nz,add_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def OnLine (S : Finset (Homot V)) : Prop :=
  ∃ (a b : ℝ) (p v : V), ∀ g ∈ S, ∃ t : ℝ, g.scale = a+t*b ∧ g.offset = p+t • v
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Thin (S : Finset (Homot V)) (k : ℕ) : Prop :=
  ∀ T ⊆ S, OnLine T → T.card ≤ k
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma onLine_right {T S : Finset (Homot V)} (h : OnLine T) (w : Homot V)
    (m : ∀ g ∈ S, ∃ t ∈ T, g = t*w) : OnLine S := by
  obtain ⟨a,b,p,v,l⟩ := h
  refine ⟨a*w.scale,b*w.scale,p+a • w.offset,v+b • w.offset,?_⟩
  intro g hg
  obtain ⟨d,hd,rfl⟩ := m g hg
  obtain ⟨t,hs,ho⟩ := l d hd
  refine ⟨t,by rw [mul_scale,hs]; ring,?_⟩
  rw [mul_offset,ho,hs,add_smul,mul_smul,smul_add]
  ac_rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem thin_of_small {A B : Finset (Homot V)} {k K : ℕ} (ha : A.Nonempty)
    (cap : Thin A⁻¹ k) (small : (A*B).card ≤ K*A.card) : Thin B (k*K) := by
  intro T sub col
  let f := fun z : Homot V × Homot V => z.1*z.2
  have bound : (A ×ˢ T).card ≤ k*((A ×ˢ T).image f).card := by
    apply card_le_mul_card_image
    intro w _
    let F := (A ×ˢ T).filter fun z => f z = w
    let U := F.image fun z => z.1⁻¹
    have inj : Set.InjOn (fun z : Homot V × Homot V => z.1⁻¹) (↑F) := by
      rintro ⟨a,t⟩ h ⟨x,y⟩ h' e
      obtain rfl := (inv_injective (show a⁻¹ = x⁻¹ from e))
      have z : a*t = a*y := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
      rw [mul_left_cancel z]
    change F.card ≤ k
    rw [← card_image_of_injOn inj]
    refine cap U ?_ (onLine_right col w⁻¹ ?_)
    · intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact mem_inv.mpr ⟨z.1,(mem_product.mp (mem_filter.mp hz).1).1,rfl⟩
    · intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      obtain ⟨hm,e⟩ := mem_filter.mp hz
      exact ⟨z.2,(mem_product.mp hm).2,by rw [← e]; dsimp [f]; group⟩
  have incl : (A ×ˢ T).image f ⊆ A*B := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact mul_mem_mul (mem_product.mp hz).1 (sub (mem_product.mp hz).2)
  rw [card_product] at bound
  apply Nat.le_of_mul_le_mul_left _ ha.card_pos
  exact (bound.trans (Nat.mul_le_mul_left _ ((card_le_card incl).trans small))).trans_eq (by ring)
end
end Homot
end OrchardRoots
end
section
namespace OrchardRoots.Homot
open Finset Products
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def vectors (D : Finset (Homot V)) := ((D^2).filter fun g => g.scale = 1).image offset
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mem_vectors {D : Finset (Homot V)} {v : V} :
    v ∈ vectors D ↔ trans v ∈ D^2 := by
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    obtain ⟨u,s⟩ := mem_filter.mp hg
    rwa [show trans g.offset = g by apply Homot.ext <;> simp [s]]
  · intro h
    exact mem_image.mpr ⟨trans v,mem_filter.mpr ⟨h,rfl⟩,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma scale_fibers (D : Finset (Homot V)) (symm : ∀ d ∈ D, d⁻¹ ∈ D) :
    D.card ≤ (vectors D).card * (D.image scale).card := by
  apply card_le_mul_card_image
  intro a ha
  obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
  refine card_le_card_of_injOn (fun h => (h*g⁻¹).offset) ?_ ?_
  · intro h hh
    obtain ⟨hd,eq⟩ := mem_filter.mp hh
    exact mem_image.mpr ⟨h*g⁻¹,mem_filter.mpr ⟨by rw [sq]; exact mul_mem_mul hd (symm g hg),
      by simp [eq,g.nz]⟩,rfl⟩
  · intro u hu v hv h
    apply mul_right_cancel (b := g⁻¹)
    refine Homot.ext ?_ h
    rw [mul_scale,mul_scale,(mem_filter.mp hu).2,(mem_filter.mp hv).2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma commute_line {g : Homot V} (s : g.scale ≠ 1)
    {D : Finset (Homot V)} (comm : ∀ h ∈ D, g*h = h*g) : OnLine D := by
  refine ⟨1,1,0,(g.scale-1)⁻¹ • g.offset,?_⟩
  intro h hh
  have c := congrArg offset (comm h hh)
  rw [mul_offset,mul_offset] at c
  have e : (g.scale-1) • h.offset = (h.scale-1) • g.offset := by
    rw [sub_smul,sub_smul,one_smul,one_smul]
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm] using c
  refine ⟨h.scale-1,by ring,?_⟩
  rw [zero_add,← mul_smul,mul_comm, mul_smul,← e,← mul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr s),one_smul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma comm_shift {D : Finset (Homot V)} (symm : ∀ d ∈ D, d⁻¹ ∈ D)
    {g h : Homot V} (hg : g ∈ D) (hh : h ∈ D) (nc : g*h ≠ h*g) :
    ∃ v : V, v ≠ 0 ∧ trans v ∈ D^4 := by
  let t := g*h*(g⁻¹*h⁻¹)
  have s : t.scale = 1 := by
    simp only [t,mul_scale,inv_scale]
    rw [mul_mul_mul_comm,mul_inv_cancel₀ g.nz,mul_inv_cancel₀ h.nz,mul_one]
  have e : trans t.offset = t := Homot.ext s.symm rfl
  refine ⟨t.offset,?_,?_⟩
  · intro z
    rw [z,trans_zero] at e
    apply nc
    have w := congrArg (fun u => u*(h*g)) e.symm
    dsimp [t] at w
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using w
  · rw [e,show 4=2+2 by decide,pow_add,sq]
    exact mul_mem_mul (mul_mem_mul hg hh) (mul_mem_mul (symm g hg) (symm h hh))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma many_translations (D : Finset (Homot V)) (one : 1 ∈ D) (symm : ∀ d ∈ D, d⁻¹ ∈ D)
    {k : ℕ} (cap : Thin (D^6) k) :
    D.card ≤ (k+1)*(vectors D).card := by
  have vs : 1 ≤ (vectors D).card := card_pos.mpr ⟨0,mem_vectors.mpr (by
    rw [trans_zero,sq]
    simpa using mul_mem_mul one one)⟩
  by_cases ab : ∀ g ∈ D, ∀ h ∈ D, g*h = h*g
  · by_cases id : ∀ g ∈ D, g.scale = 1
    · have s : D.image scale ⊆ {1} := by
        intro t ht
        obtain ⟨h,hh,rfl⟩ := mem_image.mp ht
        exact mem_singleton.mpr (id h hh)
      have hs := (card_le_card s).trans_eq (card_singleton _)
      rw [mul_comm]
      exact (scale_fibers D symm).trans (Nat.mul_le_mul_left _ (hs.trans (by omega)))
    · push Not at id
      obtain ⟨g,hg,s⟩ := id
      have sub : D ⊆ D^6 := by
        simpa using pow_subset_pow (Subset.refl D) one (show 1 ≤ 6 by decide)
      exact (cap D sub (commute_line s (ab g hg))).trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ vs))
  push Not at ab
  obtain ⟨g,hg,h,hh,nc⟩ := ab
  obtain ⟨v,nz,vt⟩ := comm_shift symm hg hh nc
  let L := (D.image scale).image fun a => trans (a • v)
  have sub : L ⊆ D^6 := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rw [← conjugate,show 6=1+4+1 by decide,pow_add,pow_add,pow_one]
    exact mul_mem_mul (mul_mem_mul hx vt) (symm x hx)
  have col : OnLine L := by
    refine ⟨1,0,0,v,?_⟩
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact ⟨a,by simp,by simp⟩
  have inj : Function.Injective (fun a : ℝ => trans (a • v)) := by
    intro a b e
    have w : (a-b) • v = 0 := (sub_smul a b v).trans
      (sub_eq_zero.mpr (congrArg offset e))
    exact sub_eq_zero.mp ((smul_eq_zero.mp w).resolve_right nz)
  have sz : (D.image scale).card ≤ k :=
    (card_image_of_injective _ inj).symm.trans_le (cap L sub col)
  rw [mul_comm]
  exact (scale_fibers D symm).trans (Nat.mul_le_mul_left _ (sz.trans (Nat.le_succ _)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma forbid_progression {D : Finset (Homot V)} {k L : ℕ} (lt : k < L)
    (cap : Thin (D^4) k) {v : V}
    (prog : ∀ i : Fin L, trans ((i.val : ℝ) • v) ∈ D^4) : v = 0 := by
  by_contra nv
  let f := fun i : Fin L => trans ((i.val : ℝ) • v)
  have inj : Function.Injective f := by
    intro i j h
    have w : ((i.val : ℝ)-j.val) • v = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (congrArg offset h)
    have e := sub_eq_zero.mp ((smul_eq_zero.mp w).resolve_right nv)
    exact Fin.ext (Nat.cast_injective (R := ℝ) e)
  have card : (univ.image f).card ≤ k := by
    refine cap _ (image_subset_iff.mpr fun i _ => prog i) ⟨1,0,0,v,?_⟩
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact ⟨i.val,by simp [f],by simp [f]⟩
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at card
  exact (not_le.mpr lt) card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma inv_vector {D : Finset (Homot V)} (symm : ∀ d ∈ D, d⁻¹ ∈ D) {v : V}
    (hv : v ∈ vectors D) : (trans v)⁻¹ ∈ D^2 := by
  have h := mem_vectors.mp hv
  rw [sq] at h ⊢
  obtain ⟨g,hg,b,hb,e⟩ := mem_mul.mp h
  rw [← e,mul_inv_rev]
  exact mul_mem_mul (symm _ hb) (symm _ hg)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem vector_bound {D : Finset (Homot V)} (one : 1 ∈ D) (symm : ∀ d ∈ D, d⁻¹ ∈ D)
    {k L : ℕ} (lt : k < L) (cap : Thin (D^4) k) :
    (vectors D).card^(L+1) ≤ (D^(2*L)).card^L := by
  let Z := vectors D
  let U := Fintype.piFinset fun _ : Fin L => Z
  let W := Fintype.piFinset fun _ : Fin L => D^(2*L)
  let f := fun (a : V × (Fin L → V)) (i : Fin L) => (trans a.1)^i.val * trans (a.2 i)
  have maps : Set.MapsTo f (↑(Z ×ˢ U)) (↑W) := by
    intro a ha
    obtain ⟨ax,ay⟩ := mem_product.mp ha
    apply Fintype.mem_piFinset.mpr
    intro i
    have bound : D^(2*(i.val+1)) ⊆ D^(2*L) :=
      pow_subset_pow (Subset.refl _) one (Nat.mul_le_mul_left 2 i.isLt)
    apply bound
    rw [pow_mul,pow_succ]
    exact mul_mem_mul (pow_mem_pow (mem_vectors.mp ax))
      (mem_vectors.mp (Fintype.mem_piFinset.mp ay i))
  have inj : Set.InjOn f (↑(Z ×ˢ U)) := by
    rintro ⟨x,y⟩ hx ⟨u,w⟩ hu e
    have first : x = u := by
      apply sub_eq_zero.mp
      apply forbid_progression lt cap
      intro i
      have a := congrFun e i
      change (trans x)^i.val * trans (y i) = (trans u)^i.val * trans (w i) at a
      rw [trans_pow,trans_pow,trans_mul,trans_mul] at a
      have b : (i.val : ℝ) • x + y i = (i.val : ℝ) • u + w i := congrArg offset a
      have eq : (i.val : ℝ) • (x-u) = w i + -y i := by
        rw [smul_sub,← sub_eq_add_neg]
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [b,add_comm])
      have e' : trans ((i.val : ℝ) • (x-u)) = trans (w i) * (trans (y i))⁻¹ := by
        rw [trans_inv,trans_mul,eq]
      rw [e',show 4=2+2 by decide,pow_add]
      exact mul_mem_mul (mem_vectors.mp (Fintype.mem_piFinset.mp (mem_product.mp hu).2 i))
        (inv_vector symm (Fintype.mem_piFinset.mp (mem_product.mp hx).2 i))
    subst u
    have second : y = w := by
      funext i
      have a : (trans x)^i.val * trans (y i) = (trans x)^i.val * trans (w i) := congrFun e i
      exact congrArg offset (mul_left_cancel a)
    rw [second]
  have sz := card_le_card_of_injOn f maps inj
  rw [card_product,Fintype.card_piFinset_const,Fintype.card_piFinset_const] at sz
  rw [pow_succ,mul_comm]
  exact sz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def homotLimit (k K : ℕ) :=
  let L := k*bound K 4 + 1
  (2*K*(k*bound K 6+1))^(L+1) * (bound K (2*L))^L
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem small_quotient {A : Finset (Homot V)} {k K : ℕ} (hk : 0 < K)
    (cap : Thin A⁻¹ k) (small : (A*A⁻¹).card ≤ K*A.card) :
    A.card ≤ homotLimit k K := by
  rcases A.eq_empty_or_nonempty with e|ha
  · simp [e]
  let D := frequent A (2*K)
  have one : 1 ∈ D := one_mem_frequent ha (by positivity)
  have symm : ∀ d ∈ D, d⁻¹ ∈ D := fun _ h => inv_mem_frequent h
  have thin (m : ℕ) : Thin (D^m) (k*bound K m) :=
    thin_of_small ha cap (right_growth A ha small m)
  let L := k*bound K 4 + 1
  let M := 2*K*(k*bound K 6+1)
  have size : A.card ≤ M*(vectors D).card := by
    rw [show M = 2*K*(k*bound K 6+1) from rfl,mul_assoc]
    exact (card_frequent A ha small).trans
      (Nat.mul_le_mul_left _ (many_translations D one symm (thin 6)))
  have v := vector_bound one symm (show k*bound K 4 < L from Nat.lt_succ_self _) (thin 4)
  have g : (D^(2*L)).card ≤ bound K (2*L)*A.card :=
    (card_le_card_mul_left ha).trans (right_growth A ha small _)
  have pos := ha.card_pos
  apply Nat.le_of_mul_le_mul_right (c := A.card^L) _ (by positivity)
  calc
    _ = A.card^(L+1) := by rw [pow_succ A.card L,mul_comm]
    _ ≤ (M*(vectors D).card)^(L+1) := Nat.pow_le_pow_left size _
    _ = M^(L+1)*(vectors D).card^(L+1) := mul_pow ..
    _ ≤ M^(L+1)*(bound K (2*L)*A.card)^L :=
      Nat.mul_le_mul_left _ (v.trans (Nat.pow_le_pow_left g _))
    _ = _ := by
      change _ = (M^(L+1)*(bound K (2*L))^L)*A.card^L
      rw [mul_pow (bound ..),mul_assoc]
end
end OrchardRoots.Homot
end
section
namespace OrchardRoots.Overlap
open Finset
open scoped Classical Pointwise
variable {I X : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def linked (P : Finset X) (r : I → X → Prop) (B n : ℕ) (i j : I) :=
  n ≤ B * (P.filter fun x => r i x ∧ r j x).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma linked_symm {P : Finset X} {r : I → X → Prop} {B n : ℕ} {i j : I}
    (a : linked P r B n i j) : linked P r B n j i := by
  simpa only [linked,and_comm] using a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cutoff (C : ℕ) := 32*C^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def badPairs (U : Finset I) (good : I → I → Prop) :=
  ((U ×ˢ U).filter fun z => ¬ good z.1 z.2).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bad_rows (U : Finset I) (good : I → I → Prop) :
    badPairs U good = ∑ i ∈ U, (U.filter fun j => ¬ good i j).card := by
  simp only [badPairs,card_filter,sum_product]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sample (S : Finset I) (P : Finset X) (r : I → X → Prop) {n C : ℕ}
    (hP : P.Nonempty) (pn : P.card ≤ n)
    (degrees : ∀ i ∈ S, n ≤ C*(P.filter (r i)).card) :
    ∃ U ⊆ S, S.card^2 + cutoff C * badPairs U (linked P r (cutoff C) n) ≤
      2*C*S.card*U.card := by
  let U := fun x => S.filter fun i => r i x
  let good := linked P r (cutoff C) n
  let z := fun (p : I × I) x => r p.1 x ∧ r p.2 x ∧ ¬ good p.1 p.2
  have claim : (∑ x ∈ P, badPairs (U x) good) =
      ∑ p ∈ S ×ˢ S, (P.filter (z p)).card := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S ×ˢ S) (t := P) z).symm
    refine sum_congr rfl fun x _ => congrArg card ?_
    ext p
    simp only [U,mem_filter,mem_product,mem_bipartiteBelow,z]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.1.2.1⟩,h.1.1.2,h.1.2.2,h.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2.1⟩,h.2.2.2⟩⟩
  have upper : cutoff C * (∑ x ∈ P, badPairs (U x) good) ≤ S.card^2*n := by
    rw [claim,mul_sum]
    calc
      _ ≤ ∑ _ ∈ S ×ˢ S, n := by
        apply sum_le_sum
        intro p _
        by_cases g : good p.1 p.2
        · simp [z,g]
        have h : cutoff C * (P.filter fun x => r p.1 x ∧ r p.2 x).card < n := lt_of_not_ge g
        refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans h.le
        intro x hx
        obtain ⟨hx,h₁,h₂,_⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,h₁,h₂⟩
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_product,sq]
  have lower : S.card*n ≤ C*∑ x ∈ P, (U x).card := by
    have cnt : (∑ i ∈ S, (P.filter (r i)).card) = ∑ x ∈ P, (U x).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := P) r
    rw [← cnt,mul_sum]
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum degrees
  have total : (∑ x ∈ P, (S.card^2 + cutoff C * badPairs (U x) good)) ≤
      ∑ x ∈ P, 2*C*S.card*(U x).card := by
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum,← mul_sum]
    calc
      _ ≤ n*S.card^2 + S.card^2*n := Nat.add_le_add (Nat.mul_le_mul_right _ pn) upper
      _ = (2*S.card)*(S.card*n) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ lower).trans_eq (by ring)
  obtain ⟨x,_,e⟩ := exists_le_of_sum_le hP total
  exact ⟨U x,filter_subset ..,e⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma trim (S U : Finset I) (good : I → I → Prop) {C : ℕ} (hc : 0 < C)
    (hs : S.Nonempty) (sub : U ⊆ S)
    (h : S.card^2 + cutoff C * badPairs U good ≤ 2*C*S.card*U.card) :
    ∃ A ⊆ S, S.card ≤ 4*C*A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, S.card ≤ 4*C*(S.filter fun i => good a i ∧ good b i).card := by
  let m := S.card
  let d := fun i => (U.filter fun j => ¬ good i j).card
  let A := U.filter fun i => 8*C*d i ≤ m
  have hm : 0 < m := hs.card_pos
  have hu : m ≤ 2*C*U.card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    exact (show m*m = S.card^2 from (sq _).symm).trans_le
      (((Nat.le_add_right _ _).trans h).trans_eq (by dsimp [m]; ring))
  have hb : 16*C*badPairs U good ≤ m*U.card := by
    apply Nat.le_of_mul_le_mul_left (c := 2*C) _ (by positivity)
    calc
      _ = cutoff C*badPairs U good := by unfold cutoff; ring
      _ ≤ 2*C*S.card*U.card := (Nat.le_add_left _ _).trans h
      _ = _ := by rw [mul_assoc]
  have half : U.card ≤ 2*A.card := by
    let X := U.filter fun i => ¬ 8*C*d i ≤ m
    have xu : A.card+X.card = U.card := card_filter_add_card_filter_not ..
    have loss : 2*X.card ≤ U.card := by
      apply Nat.le_of_mul_le_mul_left _ hm
      have b : (∑ i ∈ X, m) ≤ ∑ i ∈ X, 8*C*d i := by
        exact sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at b
      have le : (∑ i ∈ X, d i) ≤ badPairs U good := by
        rw [bad_rows]
        exact sum_le_sum_of_subset (filter_subset ..)
      calc
        _ = 2*(X.card*m) := by ring
        _ ≤ 2*(8*C*badPairs U good) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ le))
        _ = 16*C*badPairs U good := by ring
        _ ≤ _ := hb
    omega
  refine ⟨A,Subset.trans (filter_subset ..) sub,
    (hu.trans (Nat.mul_le_mul_left _ half)).trans_eq (by ring),?_⟩
  intro a ha b hbb
  have da : 8*C*d a ≤ m := (mem_filter.mp ha).2
  have db : 8*C*d b ≤ m := (mem_filter.mp hbb).2
  let I' := S.filter fun i => good a i ∧ good b i
  have incl : U ⊆ I' ∪ (U.filter fun j => ¬good a j) ∪ (U.filter fun j => ¬good b j) := by
    intro i hi
    by_cases x : good b i
    · apply mem_union_left
      by_cases y : good a i
      · exact mem_union_left _ (mem_filter.mpr ⟨sub hi,y,x⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,y⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,x⟩)
  have up : U.card ≤ I'.card + d a + d b :=
    (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
  change m ≤ 4*C*I'.card
  have w := hu.trans (Nat.mul_le_mul_left _ up)
  nlinarith only [da,db,w]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem select (S : Finset I) (P : Finset X) (r : I → X → Prop) {n C : ℕ} (hc : 0 < C)
    (hs : S.Nonempty) (hP : P.Nonempty) (pn : P.card ≤ n)
    (degrees : ∀ i ∈ S, n ≤ C*(P.filter (r i)).card) :
    ∃ A ⊆ S, S.card ≤ 4*C*A.card ∧ ∀ a ∈ A, ∀ b ∈ A,
      S.card ≤ 4*C*(S.filter fun i =>
        linked P r (cutoff C) n a i ∧ linked P r (cutoff C) n b i).card := by
  obtain ⟨U,sub,h⟩ := sample S P r hP pn degrees
  exact trim S U _ hc hs sub h
end OrchardRoots.Overlap
end
section
namespace OrchardRoots.Homot
open Finset Products Overlap
open scoped Classical Pointwise
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma count_inc {I X : Type*} (S : Finset I) (T : Finset X) (r : I → X → Prop) [∀ i x, Decidable (r i x)]
    {n C k : ℕ} (many : ∀ a ∈ S, n ≤ C * (T.filter (r a)).card)
    (few : ∀ x ∈ T, (S.filter fun a => r a x).card ≤ k) :
    n*S.card ≤ C*(T.card*k) := by
  have cnt : (∑ a ∈ S, (T.filter (r a)).card) =
      ∑ x ∈ T, (S.filter fun a => r a x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) r
  calc
    _ = ∑ _ ∈ S, n := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum many
    _ = C * ∑ x ∈ T, (S.filter fun a => r a x).card := by rw [← mul_sum,cnt]
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum few)
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def hits (P Q : Finset V) (g : Homot V) := P.filter fun x => g.atPoint x ∈ Q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Rich (P Q : Finset V) (n C : ℕ) (g : Homot V) := n ≤ C*(hits P Q g).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rich_inv {P Q : Finset V} {n C : ℕ} {g : Homot V} (h : Rich P Q n C g) :
    Rich Q P n C g⁻¹ := by
  unfold Rich at *
  refine h.trans (Nat.mul_le_mul_left C (card_le_card_of_injOn g.atPoint ?_
    g.at_injective.injOn))
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨b,by simpa using a⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cap_image {P : Finset V} {k : ℕ} (cap : Capped P k) {I : Type*}
    (S : Finset I) (f : I → V) (inj : Set.InjOn f (↑S)) (sub : ∀ i ∈ S, f i ∈ P)
    (p v : V) (col : ∀ i ∈ S, ∃ t : ℝ, f i = p + t • v) :
    S.card ≤ k := by
  rw [← card_image_of_injOn inj]
  refine cap _ (image_subset_iff.mpr sub) p v ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact col i hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linear_bound {P Q : Finset V} {k n C : ℕ} (pn : P.card ≤ n)
    (qn : Q.card ≤ n) (cap : Capped Q k) (hn : 0 < n) (nc : 2*C ≤ n)
    {S : Finset (Homot V)} (many : ∀ g ∈ S, Rich P Q n C g) :
    S.card ≤ (2*C^2*k)*n := by
  let r := fun (g : Homot V) (z : (V × V) × V) =>
    z.1.1 ≠ z.1.2 ∧ g.atPoint z.1.1 = z.2 ∧ g.atPoint z.1.2 ∈ Q
  let T := (P ×ˢ P) ×ˢ Q
  have many' (g : Homot V) (hg : g ∈ S) : n^2 ≤ 2*C^2*(T.filter (r g)).card := by
    let H := hits P Q g
    have h : n ≤ C*H.card := many g hg
    have hc : 0 < C := Nat.pos_of_mul_pos_right (hn.trans_le h)
    have two : 2 ≤ H.card := Nat.le_of_mul_le_mul_left (by rw [mul_comm]; exact nc.trans h) hc
    have le : H.card^2 ≤ 2*H.offDiag.card := by
      rw [offDiag_card]
      have hd : 2*H.card ≤ H.card*H.card := Nat.mul_le_mul_right _ two
      rw [sq]
      omega
    have sub : H.offDiag.card ≤ (T.filter (r g)).card := by
      refine card_le_card_of_injOn (fun x => (x,g.atPoint x.1)) ?_
        (fun _ _ _ _ e => congrArg Prod.fst e)
      intro x hx
      obtain ⟨a,b,c⟩ := mem_offDiag.mp hx
      obtain ⟨ax,ay⟩ := mem_filter.mp a
      obtain ⟨bx,by'⟩ := mem_filter.mp b
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ax,bx⟩,ay⟩,c,rfl,by'⟩
    calc
      _ ≤ (C*H.card)^2 := Nat.pow_le_pow_left h _
      _ = C^2*H.card^2 := mul_pow ..
      _ ≤ C^2*(2*(T.filter (r g)).card) := Nat.mul_le_mul_left _
        (le.trans (Nat.mul_le_mul_left _ sub))
      _ = _ := by ring
  have few (z : (V × V) × V) (_ : z ∈ T) :
      (S.filter fun g => r g z).card ≤ k := by
    refine cap_image cap _ (fun g => g.atPoint z.1.2) ?_
      (fun _ h => (mem_filter.mp h).2.2.2) z.2 (z.1.2-z.1.1) ?_
    · intro g hg h hh e
      obtain ⟨_,ne,a,_⟩ := mem_filter.mp hg
      exact eq_of_two ne (a.trans (mem_filter.mp hh).2.2.1.symm) e
    · intro g hg
      obtain ⟨_,_,a,_⟩ := mem_filter.mp hg
      refine ⟨g.scale,?_⟩
      rw [← a]
      simp [atPoint,smul_sub,add_assoc]
  have t : T.card ≤ (n*n)*n := by
    dsimp [T]
    rw [card_product,card_product]
    exact Nat.mul_le_mul (Nat.mul_le_mul pn pn) qn
  apply Nat.le_of_mul_le_mul_left (c := n^2) _ (by positivity)
  exact ((count_inc S T r (n:=n^2) (C:=2*C^2) (k:=k) many' few).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t))).trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rich_thin {P Q : Finset V} {k n C : ℕ} (pn : P.card ≤ n)
    (cap : Capped Q k) (hn : 0 < n) (nc : 2*C ≤ n)
    {S : Finset (Homot V)} (many : ∀ g ∈ S, Rich P Q n C g) :
    Thin S (2*C*k+1) := by
  intro T ts col
  obtain ⟨a,b,p,v,l⟩ := col
  by_cases deg : b = 0 ∧ v = 0
  · obtain ⟨rfl,rfl⟩ := deg
    refine le_trans (b := 1) (card_le_one.mpr ?_) (by omega)
    intro g hg h hh
    obtain ⟨_,s,u⟩ := l g hg
    obtain ⟨_,t,w⟩ := l h hh
    simp only [mul_zero,smul_zero,add_zero] at s t u w
    exact Homot.ext (s.trans t.symm) (u.trans w.symm)
  let r := fun (g : Homot V) (x : V) => g.atPoint x ∈ Q ∧ v + b • x ≠ 0
  have distinct {x y : V} (ex : v+b • x = 0) (ey : v+b • y = 0) : x = y := by
    have nz : b ≠ 0 := by
      intro e
      exact deg ⟨e,by simpa [e] using ex⟩
    have s : b • (x-y) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr (add_left_cancel (ex.trans ey.symm))
    exact sub_eq_zero.mp ((smul_eq_zero.mp s).resolve_left nz)
  have many' (g : Homot V) (hg : g ∈ T) : n ≤ 2*C*(P.filter (r g)).card := by
    let Z := P.filter fun x => v+b • x = 0
    have sz : Z.card ≤ 1 :=
      card_le_one.mpr fun _ hx _ hy => distinct (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have incl : hits P Q g ⊆ (P.filter (r g)) ∪ Z := by
      intro x hx
      obtain ⟨xm,xq⟩ := mem_filter.mp hx
      by_cases e : v+b • x = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨xm,e⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨xm,xq,e⟩)
    have h := (show n ≤ C*(hits P Q g).card from many g (ts hg)).trans
      (Nat.mul_le_mul_left _ ((card_le_card incl).trans
        ((card_union_le ..).trans (Nat.add_le_add_left sz _))))
    nlinarith only [nc,h]
  have few (x : V) (_ : x ∈ P) : (T.filter fun g => r g x).card ≤ k := by
    have val {g : Homot V} {t : ℝ} (s : g.scale = a+t*b) (o : g.offset = p+t • v) :
        g.atPoint x = (p + a • x) + t • (v+b • x) := by
      rw [atPoint,s,o,add_smul,mul_smul,smul_add]
      ac_rfl
    refine cap_image cap _ (fun g => g.atPoint x) ?_
      (fun _ h => (mem_filter.mp h).2.1) (p+a • x) (v+b • x) ?_
    · intro g hg h hh e
      obtain ⟨gm,_,nz⟩ := mem_filter.mp hg
      obtain ⟨u,s,o⟩ := l g gm
      obtain ⟨w,t,d⟩ := l h (mem_filter.mp hh).1
      have eq : (u-w) • (v+b • x) = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel ((val s o).symm.trans (e.trans (val t d))))
      obtain rfl := sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right nz)
      exact Homot.ext (s.trans t.symm) (o.trans d.symm)
    · intro g hg
      obtain ⟨t,s,o⟩ := l g (mem_filter.mp hg).1
      exact ⟨t,val s o⟩
  refine le_trans ?_ (Nat.le_succ _)
  apply Nat.le_of_mul_le_mul_left _ hn
  exact ((count_inc T P r (n:=n) (C:=2*C) (k:=k) many' few).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pn))).trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rich_ratio {P Q : Finset V} {n C : ℕ} {a b : Homot V}
    (h : linked P (fun g x => g.atPoint x ∈ Q) C n a b) :
    Rich Q Q n C (a*b⁻¹) := by
  unfold Rich
  let r := fun g x => (g : Homot V).atPoint x ∈ Q
  have equate (p : V → Prop) (u v : DecidablePred p) : @filter _ p u P = @filter _ p v P :=
    congrArg (fun d => @filter _ p d P) (Subsingleton.elim _ _)
  have hh : n ≤ C * (P.filter fun x => r a x ∧ r b x).card := by
    exact le_trans h (Nat.mul_le_mul_left _ (congrArg card (equate (fun x =>
      r a x ∧ r b x) _ _)).le)
  refine hh.trans (Nat.mul_le_mul_left C (card_le_card_of_injOn b.atPoint ?_
    b.at_injective.injOn))
  intro x hx
  obtain ⟨_,am,bm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨bm,by rw [mul_at,inv_at]; exact am⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ratios {P Q : Finset V} {n C : ℕ} (S A : Finset (Homot V)) (sub : A ⊆ S)
    (paths : ∀ a ∈ A, ∀ b ∈ A, S.card ≤ 4*C*(S.filter fun i =>
      linked P (fun g x => g.atPoint x ∈ Q) (cutoff C) n a i ∧
      linked P (fun g x => g.atPoint x ∈ Q) (cutoff C) n b i).card) :
    S.card * (A*A⁻¹).card ≤ 4*C*((S*S⁻¹).filter (Rich Q Q n (cutoff C))).card^2 := by
  rw [sq]
  apply pairs_bound
  intro g hg
  obtain ⟨a,ha,u,hu,rfl⟩ := mem_mul.mp hg
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hu
  refine (paths a ha b hb).trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card_of_injOn (fun i => (a*i⁻¹,i*b⁻¹)) ?_
    (fun _ _ _ _ e => mul_right_cancel (congrArg Prod.snd e))
  intro i hi
  obtain ⟨im,ai,bi⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨?_,rich_ratio ai⟩,
    mem_filter.mpr ⟨?_,rich_ratio (linked_symm bi)⟩⟩,by dsimp; group⟩
  · exact mul_mem_mul (sub ha) (mem_inv.mpr ⟨i,im,rfl⟩)
  · exact mul_mem_mul im (mem_inv.mpr ⟨b,sub hb,rfl⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def quotientBound (k C : ℕ) := (4*C^2*(2*(cutoff C)^2*k))^2+1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma quotient_size {n m a b t k C : ℕ} (hn : 0 < n)
    (ns : n ≤ C*m) (size : m ≤ 4*C*a) (step : m*b ≤ 4*C*t^2)
    (lin : t ≤ 2*(cutoff C)^2*k*n) : b ≤ quotientBound k C*a := by
  have u : n ≤ 4*C^2*a := (ns.trans (Nat.mul_le_mul_left _ size)).trans_eq (by ring)
  let c := 2*(cutoff C)^2*k
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ C*m*b := Nat.mul_le_mul_right _ ns
    _ = C*(m*b) := by ring
    _ ≤ C*(4*C*(c*n)^2) := Nat.mul_le_mul_left _
      (step.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lin _)))
    _ = (n*(4*C^2*c^2))*n := by dsimp [c]; ring
    _ ≤ (n*(4*C^2*c^2))*(4*C^2*a) := Nat.mul_le_mul_left _ u
    _ = n*((4*C^2*c)^2*a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def threshold (k C : ℕ) :=
  2*cutoff C + 4*C^2*homotLimit (2*C*k+1) (quotientBound k C)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_rich {P Q : Finset V} {k n C : ℕ} (pn : P.card ≤ n) (qn : Q.card ≤ n)
    (cp : Capped P k) (cq : Capped Q k) (hc : 0 < C)
    {S : Finset (Homot V)} (ns : n ≤ C*S.card)
    (many : ∀ g ∈ S, Rich P Q n C g) : n ≤ threshold k C := by
  by_cases small : n ≤ 2*cutoff C
  · exact small.trans (Nat.le_add_right ..)
  have hn : 0 < n := by omega
  have hs : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le ns))
  have hP : P.Nonempty := by
    obtain ⟨g,hg⟩ := hs
    have s : 0 < C*(hits P Q g).card := hn.trans_le (many g hg)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left s).trans_le (card_filter_le ..))
  let r := fun (g : Homot V) x => g.atPoint x ∈ Q
  have d : ∀ i ∈ S, n ≤ C*(@filter _ (r i) (fun x => Classical.propDecidable _) P).card := by
    intro i hi
    have eq : @filter _ (r i) (fun x => Classical.propDecidable _) P = hits P Q i := by
      unfold hits
      exact congrArg (fun inst => @filter _ (r i) inst P) (Subsingleton.elim _ _)
    rw [eq]
    exact many i hi
  obtain ⟨A,sub,size,paths⟩ := select S P r hc hs hP pn d
  have step := ratios (P:=P) (Q:=Q) (n:=n) (C:=C) S A sub paths
  have lin := linear_bound qn qn cq hn (not_le.mp small).le
    (S := (S*S⁻¹).filter (Rich Q Q n (cutoff C))) (fun _ h => (mem_filter.mp h).2)
  have upper := quotient_size hn ns size step lin
  have le : 2*C ≤ n := by
    have h : C ≤ C^2 := by nlinarith
    unfold cutoff at small
    omega
  have thin : Thin A⁻¹ (2*C*k+1) := by
    apply rich_thin qn cp hn le
    intro g hg
    obtain ⟨a,ha,rfl⟩ := mem_inv.mp hg
    exact rich_inv (many a (sub ha))
  have bound := small_quotient (Nat.succ_pos _) thin upper
  unfold threshold
  calc
    _ ≤ C*(4*C*A.card) := ns.trans (Nat.mul_le_mul_left _ size)
    _ = 4*C^2*A.card := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ bound).trans (Nat.le_add_left ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rich_sparse (k C R : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P Q : Finset V, P.card ≤ n → Q.card ≤ n →
      Capped P k → Capped Q k → ∀ S : Finset (Homot V),
      (∀ g ∈ S, Rich P Q n C g) → R*S.card < n := by
  refine ⟨threshold k (max C R)+1,?_⟩
  intro n hn P Q pn qn cp cq S m
  by_contra! h
  have s : n ≤ max C R*S.card := h.trans (Nat.mul_le_mul_right _ (le_max_right ..))
  have t := finite_rich pn qn cp cq (lt_max_of_lt_left hc) s
    (fun g hg => (show n ≤ C*(hits P Q g).card from m g hg).trans
      (Nat.mul_le_mul_right _ (le_max_left ..)))
  omega
end
end OrchardRoots.Homot
end
section
namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma det_line {a b p : P} (ne : a ≠ b) (h : wedge (a-p) (b-p) = 0) :
    ∃ t : ℝ, p = a + t • (b-a) := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at h
  by_cases e : b.1-a.1 = 0
  · have d : b.2-a.2 ≠ 0 := sub_ne_zero.mpr fun q => ne (Prod.ext (sub_eq_zero.mp e).symm q.symm)
    refine ⟨(p.2-a.2)/(b.2-a.2),Prod.ext ?_ ?_⟩
    · change p.1 = a.1 + (p.2-a.2)/(b.2-a.2)*(b.1-a.1)
      field_simp
      linear_combination -h
    change p.2 = a.2 + (p.2-a.2)/(b.2-a.2)*(b.2-a.2)
    rw [div_mul_cancel₀ _ d]
    ring
  refine ⟨(p.1-a.1)/(b.1-a.1),Prod.ext ?_ ?_⟩
  · change p.1 = a.1 + (p.1-a.1)/(b.1-a.1)*(b.1-a.1)
    rw [div_mul_cancel₀ _ e]
    ring
  change p.2 = a.2 + (p.1-a.1)/(b.1-a.1)*(b.2-a.2)
  field_simp
  linear_combination h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem off_three {ι : Type} [Fintype ι] {A : Finset P} {k : ℕ} (cap : Capped A k)
    {x : ι → P} (m : k+3 ≤ Fintype.card ι) (inj : Function.Injective x) (mem : ∀ i, x i ∈ A)
    {a b : P} (ne : a ≠ b) :
    ∃ i j h, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧ value (edge a b) (x i) ≠ 0 ∧
      value (edge a b) (x j) ≠ 0 ∧ value (edge a b) (x h) ≠ 0 := by
  let onLine (i : ι) := value (edge a b) (x i) = 0
  have count : (univ.filter onLine).card ≤ k := by
    refine Homot.cap_image cap _ x inj.injOn (fun i _ => mem i) a (b-a) ?_
    intro i hi
    apply det_line ne
    rw [← edge_value]
    exact (mem_filter.mp hi).2
  have h := card_filter_add_card_filter_not (s := univ) onLine
  rw [card_univ] at h
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ :=
    two_lt_card.mp (show 2 < (univ.filter fun i => ¬ onLine i).card by omega)
  exact ⟨i,j,l,ij,il,jl,(mem_filter.mp hi).2,(mem_filter.mp hj).2,(mem_filter.mp hl).2⟩
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open Submodule
open scoped Classical
noncomputable section
variable {A B ι : Type}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def limited (F : A → B → D) : Prop :=
  ∃ W : Submodule ℝ (B → D), W.FG ∧ ∀ a, F a ∈ W
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma limited.const (F : B → D) : limited (fun _ : A => F) :=
  ⟨_,fg_span_singleton _, fun _ => mem_span_singleton_self F⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma limited.sel [Finite ι] (p : B → ι) (u : A → ι → ℝ) :
    limited fun a b => TrivSqZeroExt.inl (R := ℝ) (M := ℝ) (u a (p b)) := by
  let h := (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ).toLinearMap
  let f : (ι → ℝ) →ₗ[ℝ] (B → D) :=
    { toFun := fun v b => h (v (p b))
      map_add' := by intro x y; funext b; exact h.map_add _ _
      map_smul' := by intro c x; funext b; exact h.map_smul _ _ }
  exact ⟨_,fg_range f, fun a => ⟨u a,rfl⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma limited.add {F G : A → B → D} (f : limited F) (g : limited G) :
    limited (fun a b => F a b + G a b) := by
  obtain ⟨U,hu,fu⟩ := f
  obtain ⟨V,hv,gv⟩ := g
  exact ⟨_,hu.sup hv, fun a => add_mem_sup (fu a) (gv a)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma limited.sub {F G : A → B → D} (f : limited F) (g : limited G) :
    limited (fun a b => F a b - G a b) := by
  obtain ⟨U,hu,fu⟩ := f
  obtain ⟨V,hv,gv⟩ := g
  exact ⟨_,hu.sup hv, fun a => (U ⊔ V).sub_mem (mem_sup_left (fu a)) (mem_sup_right (gv a))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma limited.mul {F G : A → B → D} (f : limited F) (g : limited G) :
    limited (fun a b => F a b * G a b) := by
  obtain ⟨U,hu,fu⟩ := f
  obtain ⟨V,hv,gv⟩ := g
  letI : IsScalarTower ℝ (B → D) (B → D) := ⟨fun x y z => funext fun b => by
    change (x • y b) * z b = x • (y b * z b)
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_smul, smul_eq_mul]
      ring
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, smul_eq_mul]
      ring⟩
  exact ⟨_,hu.mul hv, fun a => mul_mem_mul (fu a) (gv a)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def two (F : A → B → Pt D) : Prop :=
  (limited fun a b => (F a b).1) ∧ limited fun a b => (F a b).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma two.const (F : B → Pt D) : two (fun _ : A => F) :=
  ⟨limited.const _,limited.const _⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma two.fixed [Finite ι] (p : B → ι) :
    two (fun z : ι → P => fun b => moving z 0 (p b)) :=
  ⟨limited.sel p (fun z : ι → P => fun i => (z i).1),
    limited.sel p (fun z : ι → P => fun i => (z i).2)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma two.sub {F G : A → B → Pt D} (f : two F) (g : two G) :
    two fun a b => F a b - G a b :=
  ⟨f.1.sub g.1, f.2.sub g.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma two.det {F G : A → B → Pt D} (f : two F) (g : two G) :
    limited fun a b => wedge (F a b) (G a b) :=
  (f.1.mul g.2).sub (f.2.mul g.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Probe (ι : Type) := (ι → Pt D) × ι × ι × ι
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tests (z : ι → P) (a : Probe ι) : D :=
  trio a.1 (moving z 0) a.2.1 a.2.2.1 a.2.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem limited_tests (ι : Type) [Finite ι] : limited (tests (ι := ι)) := by
  have one (i j h : Probe ι → ι) :
      limited fun z : ι → P => fun a : Probe ι =>
        wedge (a.1 (i a)) (moving z 0 (i a)) *
          wedge (a.1 (j a) - moving z 0 (j a)) (a.1 (h a) - moving z 0 (h a)) :=
    ((two.const _).det (two.fixed i)).mul
      (((two.const _).sub (two.fixed j)).det ((two.const _).sub (two.fixed h)))
  exact ((one (·.2.1) (·.2.2.1) (·.2.2.2)).add
    (one (·.2.2.1) (·.2.2.2) (·.2.1))).add (one (·.2.2.2) (·.2.1) (·.2.2.1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma test_span {T : Set (ι → P)} {x z u : ι → P}
    (hz : tests z ∈ span ℝ (tests '' T)) (h : ∀ w ∈ T, admissible x w u) :
    admissible x z u := by
  intro i j k
  let a : Probe ι := (moving x u,i,j,k)
  change tests z a = 0
  generalize tests z = v at hz ⊢
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v,hv,rfl⟩ := hw
    exact h v hv i j k
  | zero => rfl
  | add b c _ _ b0 c0 => simp [b0,c0]
  | smul r b _ b0 => simp [b0]
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open Finset Submodule
open scoped Classical
noncomputable section
variable {I X Z V : Type} [AddCommGroup V] [Module ℝ V]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem many_neighbors {S : Finset I} {n : ℕ} (x : I → X) (z : I → Z)
    (ne : S.Nonempty) (xn : (S.image x).card ≤ n) (zn : (S.image z).card ≤ n)
    (pair : ∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) :
    ∃ b ∈ S.image z, ∃ T ⊆ S, S.card^2 ≤ n^2 * T.card ∧
      ∀ u ∈ T, ∃ v ∈ S, x v = x u ∧ z v = b := by
  let fiber := fun a => S.filter (fun u => x u = a)
  let hits := fun b => S.filter fun u => b ∈ (fiber (x u)).image z
  have hm : Set.MapsTo x (↑S) (↑(S.image x)) := fun _ hu => mem_image_of_mem _ hu
  have hf (a : X) : ((fiber a).image z).card = (fiber a).card := by
    apply card_image_of_injOn
    intro u hu v hv e
    obtain ⟨us,ue⟩ := mem_filter.mp hu
    obtain ⟨vs,ve⟩ := mem_filter.mp hv
    exact pair u us v vs (ue.trans ve.symm) e
  have hh : ∑ b ∈ S.image z, (hits b).card =
      ∑ a ∈ S.image x, (fiber a).card^2 := by
    calc
      _ = ∑ u ∈ S, ((S.image z).filter fun b => b ∈ (fiber (x u)).image z).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun b u => b ∈ (fiber (x u)).image z)
      _ = ∑ u ∈ S, (fiber (x u)).card := by
        refine sum_congr rfl fun u _ => ?_
        rw [← hf]
        congr 1
        ext b
        rw [mem_filter,and_iff_right_iff_imp]
        exact fun h => Finset.image_mono z (filter_subset ..) h
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' hm (fun a => (fiber a).card)]
        exact sum_congr rfl fun a _ => by rw [sum_const, smul_eq_mul, sq]
  obtain ⟨b,hb,hmax⟩ := (S.image z).exists_max_image (fun b => (hits b).card) (ne.image _)
  refine ⟨b,hb,hits b,filter_subset ..,?_,?_⟩
  · have cs := sum_mul_sq_le_sq_mul_sq (S.image x) (fun _ => (1:ℕ))
      (fun a => (fiber a).card)
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
    calc
      _ = (∑ a ∈ S.image x, (fiber a).card)^2 := congrArg (· ^ 2) (card_eq_sum_card_fiberwise hm)
      _ ≤ _ := cs
      _ ≤ n * (n * (hits b).card) := by
        rw [← hh]
        exact Nat.mul_le_mul xn ((sum_le_sum hmax).trans
          (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ zn))
      _ = _ := by ring
  intro u hu
  obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_filter.mp hu).2
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,eq⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def generated (f : Z → V) (B : Finset Z) := span ℝ (f '' (B : Set Z))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma gen_finite (f : Z → V) (B : Finset Z) : Module.Finite ℝ (generated f B) :=
  Module.Finite.of_fg (fg_span ((finite_toSet B).image f))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma gen_step (f : Z → V) (B : Finset Z) {b : Z} (h : f b ∉ generated f B) :
    Module.finrank ℝ (generated f B) < Module.finrank ℝ (generated f (insert b B)) := by
  have := gen_finite f (insert b B)
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (span_mono (Set.image_mono (coe_subset.mpr (subset_insert ..)))) ?_
  exact fun e => h (e (subset_span ⟨b,mem_insert_self ..,rfl⟩))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma gen_max (f : Z → V) (B : Finset Z)
    (W : Submodule ℝ V) [Module.Finite ℝ W] (h : ∀ b, f b ∈ W) :
    Module.finrank ℝ (generated f B) ≤ Module.finrank ℝ W := by
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨b,_,rfl⟩
  exact h b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def budget : ℕ → ℕ → ℕ
  | 0, C => 2*C
  | m+1, C => max (2*C) (budget m ((2*C)^2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem budget_pos (m C : ℕ) (h : 0 < C) : 0 < budget m C := by
  cases m <;> rw [budget]
  · omega
  · exact lt_max_of_lt_left (by omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma kept_size {n C s t : ℕ} (hn : 0 < n) (d : n^2 ≤ 2*C*s) (h : s^2 ≤ n^2*t) :
    n^2 ≤ (2*C)^2*t := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  calc
    _ = (n^2)^2 := by ring
    _ ≤ (2*C*s)^2 := Nat.pow_le_pow_left d _
    _ = (2*C)^2*s^2 := by ring
    _ ≤ (2*C)^2 * (n^2*t) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem select_aux (x : I → X) (z : I → Z) (f : Z → V) (W : Submodule ℝ V)
    [Module.Finite ℝ W] (hw : ∀ b, f b ∈ W) (good : I → Z → Prop)
    (respect : ∀ u v, x u = x v → good v (z v) → good u (z v))
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∀ (B : Finset Z) (S : Finset I) (C : ℕ),
      Module.finrank ℝ W ≤ Module.finrank ℝ (generated f B) + m →
      n^2 ≤ C * S.card → (S.image x).card ≤ n → (S.image z).card ≤ n →
      (∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) →
      (∀ u ∈ S, good u (z u)) → (∀ u ∈ S, ∀ b ∈ B, good u b) →
      ∃ H : Finset Z, H.card ≤ B.card + m ∧ ∃ T ⊆ S, n^2 ≤ budget m C * T.card ∧
        ∀ u ∈ T, f (z u) ∈ generated f H ∧ ∀ b ∈ H, good u b := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B S C dim dense xn zn pair hs hb
    let cover := fun u => f (z u) ∈ generated f B
    by_cases many : n^2 ≤ 2*C * (S.filter cover).card
    · refine ⟨B,Nat.le_add_right .., S.filter cover, filter_subset .., ?_, ?_⟩
      · refine many.trans (Nat.mul_le_mul_right _ ?_)
        cases m <;> simp [budget]
      intro u hu
      exact ⟨(mem_filter.mp hu).2, hb u (mem_filter.mp hu).1⟩
    let R := S.filter fun u => ¬ cover u
    have sub : R ⊆ S := filter_subset ..
    have dr : n^2 ≤ 2*C * R.card := by
      have count : (S.filter cover).card + R.card = S.card := card_filter_add_card_filter_not _
      have e := Nat.mul_le_mul_left 2 dense
      rw [← count,Nat.mul_add] at e
      rw [mul_assoc] at many ⊢
      omega
    have ne : R.Nonempty := by
      by_contra! he
      rw [he,card_empty,mul_zero] at dr
      exact (by positivity : 0 < n^2).not_ge dr
    have xb := (card_le_card (image_mono x sub)).trans xn
    have zb := (card_le_card (image_mono z sub)).trans zn
    obtain ⟨b,bb,T,st,mass,adj⟩ := many_neighbors x z ne xb zb
      (fun u hu v hv => pair u (sub hu) v (sub hv))
    have step : f b ∉ generated f B := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp bb
      exact (mem_filter.mp hu).2
    have inc := gen_step f B step
    have mx := gen_max f (insert b B) W hw
    cases m with
    | zero => omega
    | succ m =>
      have ts := st.trans sub
      have more : ∀ u ∈ T, ∀ a ∈ insert b B, good u a := by
        intro u hu a ha
        rcases mem_insert.mp ha with rfl | old
        · obtain ⟨v,hv,e,rfl⟩ := adj u hu
          exact respect u v e.symm (hs v (sub hv))
        exact hb u (ts hu) _ old
      obtain ⟨H,hH,U,su,dm,ok⟩ := ih m (Nat.lt_succ_self _) (insert b B) T ((2*C)^2)
        (by omega) (kept_size hn dr mass) ((card_le_card (image_mono x ts)).trans xn)
        ((card_le_card (image_mono z ts)).trans zn)
        (fun u hu v hv => pair u (ts hu) v (ts hv)) (fun u hu => hs u (ts hu)) more
      refine ⟨H,?_,U,su.trans ts,dm.trans (Nat.mul_le_mul_right _ ?_),ok⟩
      · have := card_insert_le b B
        omega
      rw [budget]
      exact le_max_right ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem select_generators {S : Finset I} {n C : ℕ} (hn : 0 < n)
    (x : I → X) (z : I → Z) (f : Z → V) (W : Submodule ℝ V) [Module.Finite ℝ W]
    (hw : ∀ b, f b ∈ W) (rel : X → Z → Prop)
    (dense : n^2 ≤ C * S.card) (xn : (S.image x).card ≤ n) (zn : (S.image z).card ≤ n)
    (pair : ∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v)
    (hs : ∀ u ∈ S, rel (x u) (z u)) :
    ∃ H : Finset Z, H.card ≤ Module.finrank ℝ W ∧
      ∃ T ⊆ S, n^2 ≤ budget (Module.finrank ℝ W) C * T.card ∧
        ∀ u ∈ T, f (z u) ∈ generated f H ∧ ∀ b ∈ H, rel (x u) b := by
  simpa only [card_empty,zero_add] using
    select_aux x z f W hw (fun u => rel (x u)) (fun u v e h => e.symm ▸ h)
      hn (Module.finrank ℝ W) ∅ S C (Nat.le_add_left _ _) dense xn zn pair hs (by simp)
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section
variable {I ι J : Type}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def prepared (x z : I → ι → P) (anchors : J → ι → P) (a : I) : Prop :=
  (∀ b, perspective (x a) (anchors b)) ∧
  ∀ u, (∀ b, admissible (x a) (anchors b) u) → admissible (x a) (z a) u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pad {X : Type} [Zero X] {m : ℕ} (B : Finset X) (le : B.card ≤ m) :
    ∃ g : Fin m → X, (∀ b ∈ B, ∃ i, g i = b) ∧ ∀ i, g i ∈ B ∨ g i = 0 := by
  obtain ⟨e⟩ : Nonempty (↥B ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using le)
  let g := Function.extend e (fun a : ↥B => a.val) (fun _ => (0:X))
  have h (v : ↥B) : g (e v) = v.val := e.injective.extend_apply _ _ _
  refine ⟨g,fun b hb => ⟨e ⟨b,hb⟩,h ⟨b,hb⟩⟩,?_⟩
  intro i
  by_cases v : ∃ a, e a = i
  · obtain ⟨a,rfl⟩ := v
    exact Or.inl ((h a).symm ▸ a.property)
  exact Or.inr (Function.extend_apply' _ _ _ v)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma zero_column (x : ι → P) : perspective x 0 := by
  intro i j h
  simp [trio,wedge]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prepare (ι : Type) [Finite ι] :
    ∃ m : ℕ, ∀ {I : Type} {S : Finset I} {n C : ℕ}, 0 < n →
      ∀ (x z : I → ι → P), n^2 ≤ C*S.card →
        (S.image x).card ≤ n → (S.image z).card ≤ n →
        (∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) →
        (∀ u ∈ S, perspective (x u) (z u)) →
        ∃ T ⊆ S, n^2 ≤ budget m C * T.card ∧
          ∃ anchors : Fin m → ι → P, ∀ a ∈ T, prepared x z anchors a := by
  obtain ⟨W,hW,hw⟩ := limited_tests ι
  have := Module.Finite.of_fg hW
  refine ⟨Module.finrank ℝ W,?_⟩
  intro I S n C hn x z dense xn zn pair persp
  obtain ⟨B,bm,T,ts,dT,prop⟩ :=
    select_generators hn x z tests W hw perspective dense xn zn pair persp
  obtain ⟨g,hg,hg'⟩ := pad B bm
  refine ⟨T,ts,dT,g,?_⟩
  intro a ha
  obtain ⟨sp,adj⟩ := prop a ha
  constructor
  · intro b
    rcases hg' b with h|h
    · exact adj _ h
    rw [h]
    exact zero_column _
  intro u good
  apply test_span (T := (B : Set (ι → P))) sp
  intro b hb
  obtain ⟨i,rfl⟩ := hg b hb
  exact good i
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {ι I : Type} {x z u v : ι → P} {y : P} {s : ι → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma room_of_cap [Fintype ι] {A : Finset P} {k : ℕ} (cap : Capped A k)
    (m : k+3 ≤ Fintype.card ι) (hk : 0 < k) (inj : Function.Injective x)
    (mem : ∀ i, x i ∈ A) : Room x := by
  constructor
  · obtain ⟨i,j,a,b,_,_,_,_,ij,ia,ib,ja,jb,ab⟩ := three_lt_card_iff.mp
      (show 3 < (univ : Finset ι).card by rw [card_univ];omega)
    exact ⟨i,j,a,b,ij,ia,ib,ja,jb,ab⟩
  intro i j ij
  exact off_three cap m inj mem (inj.ne ij)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Active (x z u v : ι → P) (y : P) (s : ι → ℝ) : Prop where
  cell : Cell x z y s
  first : admissible x z u
  second : admissible x z v
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Active.eqn (a : Active x z u v y s) (i j h : ι) :
    s j * value (quad x u v i j) y * value (sec x i h) y =
      s h * value (quad x u v i h) y * value (sec x i j) y := by
  simp only [sec,quad_eval,edge_value]
  exact proportional a.cell.on a.first a.second i j h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Active.val_flip {i j : ι} (e : value (quad x u v i j) y ≠ 0) :
    value (quad x u v j i) y ≠ 0 := by
  rw [quad_flip _ _ _ i j]
  unfold value at *
  rwa [map_neg,neg_ne_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Active.incident (a : Active x z u v y s) {i j : ι}
    (n : value (quad x u v i j) y ≠ 0) {h : ι} (ih : i ≠ h) :
    value (quad x u v i h) y ≠ 0 := by
  intro e
  have r := a.eqn i j h
  rw [e,mul_zero,zero_mul,sec,edge_value] at r
  exact mul_ne_zero (mul_ne_zero (a.cell.nz j) n) (a.cell.sep i h ih) r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Active.spread (a : Active x z u v y s) {i j : ι}
    (n : value (quad x u v i j) y ≠ 0) (k h : ι) (e : k ≠ h) :
    value (quad x u v k h) y ≠ 0 := by
  by_cases b : i = k
  · subst k
    exact a.incident n e
  exact a.incident (Active.val_flip (a.incident n b)) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Active.swap (a : Active x z u v y s) (i j k h : ι) :
    value (box x u v i j k h) y = value (box x u v i h k j) y := by
  have f := congrArg₂ (· * ·) (a.eqn i j h) (a.eqn k h j)
  apply mul_left_cancel₀ (mul_ne_zero (a.cell.nz j) (a.cell.nz h))
  unfold box
  unfold value at *
  simp only [map_mul]
  linear_combination f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Active.compare (a : Active x z u v y s) {i j h : ι} {t : ℝ}
    (ij : i ≠ j) (e : quad x u v i j * sec x i h = C t * (quad x u v i h * sec x i j))
    (nz : value (quad x u v i h) y ≠ 0) :
    s h = t * s j := by
  have d : value (sec x i j) y ≠ 0 := by rw [sec,edge_value]; exact a.cell.sep i j ij
  apply mul_right_cancel₀ (mul_ne_zero nz d)
  have r := a.eqn i j h
  have g := congrArg (eval (atPt y)) e
  simp only [map_mul,eval_C] at g
  unfold value at *
  linear_combination s j * g - r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma box_degree (x u v : ι → P) (i j k h : ι) :
    (box x u v i j k h).totalDegree ≤ 6 := by
  have d (r s : ι) : (sec x r s).totalDegree ≤ 1 := aff_deg ..
  have q := (totalDegree_mul ..).trans
    (Nat.add_le_add (quad_degree x u v i j) (quad_degree x u v k h))
  have t := (totalDegree_mul ..).trans (Nat.add_le_add q (d i h))
  exact (totalDegree_mul ..).trans (Nat.add_le_add t (d k j))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def determines (T : Finset I) (p : I → P) :=
  ∀ F : Curve, F.totalDegree ≤ 6 → (∀ a ∈ T, value F (p a) = 0) → F = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rowResult (T : Finset I) (p : I → P) (w : I → ι → ℝ) :=
  ∃ h j : ι, h ≠ j ∧ ∃ t : ℝ, t ≠ 0 ∧ ∃ Q : Curve, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
    ∀ a ∈ T, value Q (p a) ≠ 0 → w a h = t * w a j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma along_row {T : Finset I} {p : I → P} {Z : I → ι → P} {w : I → ι → ℝ}
    (ne : T.Nonempty) (room : Room x) (det : determines T p)
    (act : ∀ a ∈ T, Active x (Z a) u v (p a) (w a)) (i j k : ι)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (du : u i = (1,0)) (dv : v i = (0,1)) :
    rowResult T p w := by
  obtain ⟨a,ha⟩ := ne
  have ac := act a ha
  obtain ⟨l,nq⟩ : ∃ l, quad x u v i l ≠ 0 := by
    rcases nontrivial_quad ac.cell ac.first ac.second i j k ij ik jk du dv with h|h
    · exact ⟨j,h⟩
    exact ⟨k,h⟩
  have qd := quad_degree x u v i l
  have some_pivot : ∃ b ∈ T, value (quad x u v i l) (p b) ≠ 0 := by
    by_contra! h
    exact nq (det _ (by omega) h)
  obtain ⟨b,hb,gb⟩ := some_pivot
  have pat : Pattern x u v := by
    refine ⟨ac.cell.distinct,?_,?_⟩
    · intro j h e he
      have nz := (act b hb).spread gb j h e
      rw [he] at nz
      exact nz (by simp [value])
    intro r s t d
    apply sub_eq_zero.mp
    apply det
    · exact (totalDegree_sub ..).trans (max_le (box_degree ..) (box_degree ..))
    intro c hc
    have h := (act c hc).swap r s t d
    unfold value at h ⊢
    rw [map_sub,sub_eq_zero]
    exact h
  obtain ⟨r,s,h,rs,rh,sh,t,nt,e⟩ := pat.constant_ratio room
  refine ⟨h,s,sh.symm,t,nt,_,nq,qd,?_⟩
  intro c hc alive
  exact (act c hc).compare rs e ((act c hc).spread alive r h rh)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem row_theorem {T : Finset I} {p : I → P} {Z X : I → ι → P} {w : I → ι → ℝ}
    {J : Type} {anchors : J → ι → P}
    (ne : T.Nonempty) (room : Room x) (det : determines T p)
    (same : ∀ a ∈ T, X a = x)
    (pre : ∀ a ∈ T, prepared X Z anchors a)
    (cell : ∀ a ∈ T, Cell (X a) (Z a) (p a) (w a))
    (i j k : ι) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ok : ¬ stuck anchors i x) :
    rowResult T p w := by
  obtain ⟨a,ha⟩ := ne
  have adj : ∀ b, perspective x (anchors b) := by
    rw [← same a ha]
    exact (pre a ha).1
  have free (d : P) : ∃ u, u i = d ∧ ∀ b, admissible x (anchors b) u := by
    by_contra! bad
    exact ok ⟨adj, d, fun u hu g => by obtain ⟨b,hb⟩ := bad u hu; exact hb (g b)⟩
  obtain ⟨u,du,hu⟩ := free (1,0)
  obtain ⟨v,dv,hv⟩ := free (0,1)
  apply along_row (Z := Z) ⟨a,ha⟩ room det _ i j k ij ik jk du dv
  intro b hb
  rw [← same b hb]
  exact ⟨cell b hb,(pre b hb).2 _ (by rw [same b hb]; exact hu),
    (pre b hb).2 _ (by rw [same b hb]; exact hv)⟩
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section
variable {ι I X : Type} {A : Finset P} {S : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {n K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Table (A : Finset P) (S : Finset I) (x z : I → ι → P)
    (y : I → P) (s : I → ι → ℝ) : Prop where
  mx : ∀ a ∈ S, ∀ i, x a i ∈ A
  mz : ∀ a ∈ S, ∀ i, z a i ∈ A
  my : ∀ a ∈ S, y a ∈ A
  cell : ∀ a ∈ S, Cell (x a) (z a) (y a) (s a)
  sameX : ∀ a ∈ S, ∀ b ∈ S, ∀ i, x a i = x b i → x a = x b
  sameZ : ∀ a ∈ S, ∀ b ∈ S, ∀ i, z a i = z b i → z a = z b
  pair : ∀ a ∈ S, ∀ b ∈ S, x a = x b → z a = z b → a = b
  pivot : ∀ a ∈ S, ∀ b ∈ S, x a = x b → y a = y b → a = b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Table.sub (o : Table A S x z y s) {T : Finset I} (ts : T ⊆ S) : Table A T x z y s :=
  ⟨fun _ h => o.mx _ (ts h),fun _ h => o.mz _ (ts h),fun _ h => o.my _ (ts h),
    fun _ h => o.cell _ (ts h),fun _ h _ g => o.sameX _ (ts h) _ (ts g),
    fun _ h _ g => o.sameZ _ (ts h) _ (ts g),fun _ h _ g => o.pair _ (ts h) _ (ts g),
    fun _ h _ g => o.pivot _ (ts h) _ (ts g)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma label_count (f : I → ι → P) (i : ι) (mem : ∀ a ∈ S, ∀ l, f a l ∈ A)
    (same : ∀ a ∈ S, ∀ b ∈ S, ∀ l, f a l = f b l → f a = f b) :
    (S.image f).card ≤ A.card := by
  refine card_le_card_of_injOn (fun w => w i) ?_ ?_
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact mem a ha i
  intro u hu v hv e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  exact same a ha b hb i e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Table.xn (o : Table A S x z y s) (i : ι) : (S.image x).card ≤ A.card :=
  label_count x i o.mx o.sameX
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Table.zn (o : Table A S x z y s) (i : ι) : (S.image z).card ≤ A.card :=
  label_count z i o.mz o.sameZ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sectionAt (S : Finset I) (f : I → X) (b : X) :=
  S.filter fun a => f a = b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma survive (f : I → X) (keep : I → Prop) [DecidablePred keep] (size : (S.image f).card ≤ n)
    (dense : n^2 ≤ K * S.card)
    (loss : ∀ b ∈ S.image f, 2*K * ((sectionAt S f b).filter fun a => ¬ keep a).card ≤ n) :
    n^2 ≤ (2*K) * (S.filter keep).card := by
  let bad := S.filter fun a => ¬ keep a
  have hf : Set.MapsTo f (↑bad) (↑(S.image f)) :=
    fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
  have low : (2*K) * bad.card ≤ n^2 := by
    rw [card_eq_sum_card_fiberwise hf,mul_sum]
    calc
      _ ≤ ∑ _ ∈ S.image f, n := by
        refine sum_le_sum fun b hb => ?_
        have eq : bad.filter (fun a => f a = b) =
            (sectionAt S f b).filter (fun a => ¬ keep a) := by
          ext a
          simp only [bad,sectionAt,mem_filter]
          tauto
        rw [eq]
        exact loss b hb
      _ ≤ _ := by rw [sum_const,smul_eq_mul,sq]; exact Nat.mul_le_mul_right _ size
  have split : (S.filter keep).card + bad.card = S.card := card_filter_add_card_filter_not _
  rw [← split,Nat.mul_add] at dense
  rw [mul_assoc] at low ⊢
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma dense_nonempty (hn : 0 < n) (d : n^2 ≤ K * S.card) : S.Nonempty := by
  by_contra! e
  rw [e,card_empty,mul_zero] at d
  exact (show 0 < n^2 by positivity).not_ge d
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma color {B : Type} [Fintype B] (c : I → B) (hn : 0 < n) (d : n^2 ≤ K * S.card) :
    ∃ b, ∃ T ⊆ S, n^2 ≤ K * Fintype.card B * T.card ∧ ∀ u ∈ T, c u = b := by
  obtain ⟨b,_,maxb⟩ := (S.image c).exists_max_image (fun b => (sectionAt S c b).card)
    ((dense_nonempty hn d).image _)
  have hw : Set.MapsTo c (↑S) (↑(S.image c)) := fun _ h => mem_image_of_mem _ h
  refine ⟨b,sectionAt S c b,filter_subset ..,?_,fun u hu => (mem_filter.mp hu).2⟩
  apply d.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [card_eq_sum_card_fiberwise hw]
  exact (sum_le_sum maxb).trans (by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def avoids (A : Finset P) (n K d : ℕ) : Prop :=
  ∀ f : Curve, f ≠ 0 → f.totalDegree ≤ d → K*(A.filter fun p => value f p = 0).card ≤ n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma avoids.few {d L : ℕ} (av : avoids A n K d) (lk : L ≤ K)
    (f : Curve) (nz : f ≠ 0) (small : f.totalDegree ≤ d)
    (p : I → P) (inj : Set.InjOn p (↑S))
    (mem : ∀ a ∈ S, p a ∈ A) (van : ∀ a ∈ S, value f (p a) = 0) :
    L*S.card ≤ n := by
  apply le_trans _ (av f nz small)
  exact Nat.mul_le_mul lk (card_le_card_of_injOn p (fun a ha =>
    mem_filter.mpr ⟨mem a ha,van a ha⟩) inj)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma section_inj (o : Table A S x z y s) (w : ι → P) :
    Set.InjOn y (↑(sectionAt S x w)) := by
  intro a ha b hb e
  obtain ⟨aa,ae⟩ := mem_filter.mp ha
  obtain ⟨bb,be⟩ := mem_filter.mp hb
  exact o.pivot a aa b bb (ae.trans be.symm) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma remove_stuck {J : Type} {d : ℕ} {anchors : J → ι → P}
    (o : Table A S x z y s) (an : A.card ≤ n) (i : ι)
    (dS : n^2 ≤ K*S.card) (av : avoids A n (4*K) d)
    (F : Curve) (nf : F ≠ 0) (sf : F.totalDegree ≤ d)
    (ch : ∀ w, stuck anchors i w → value F (w i) = 0) :
    ∃ T ⊆ S, n^2 ≤ (2*K)*T.card ∧ ∀ a ∈ T, ¬ stuck anchors i (x a) := by
  let keep := fun a => ¬ stuck anchors i (x a)
  refine ⟨S.filter keep,filter_subset ..,?_,fun a ha => (mem_filter.mp ha).2⟩
  apply survive z keep ((o.zn i).trans an) dS
  intro w _
  have h (a : I) (ha : a ∈ (sectionAt S z w).filter (fun a => ¬ keep a)) :
      a ∈ S ∧ z a = w ∧ stuck anchors i (x a) := by
    obtain ⟨h,g⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,not_not.mp g⟩
  refine av.few (by omega) F nf sf (fun a => x a i) ?_
    (fun a ha => o.mx a (h a ha).1 i) (fun a ha => ch _ (h a ha).2.2)
  intro a ha b hb e
  obtain ⟨as',az,_⟩ := h a ha
  obtain ⟨bs,bz,_⟩ := h b hb
  exact o.pair a as' b bs (o.sameX a as' b bs i e) (az.trans bz.symm)
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section
variable {ι I J : Type} [Fintype ι] {A : Finset P} {S : Finset I} {anchors : J → ι → P}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {n K k d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Fintype ι] in
lemma row_mem {b : ι → P} {a : I} : a ∈ sectionAt S x b ↔ a ∈ S ∧ x a = b := by
  unfold sectionAt
  exact @Finset.mem_filter _ (fun a => x a = b) (fun _ => Classical.propDecidable _) _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma one_row (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι)
    (av : avoids A n (2*K) d) (hd : 6 ≤ d)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) (w : ι → P) :
    ∃ r t : ι, r ≠ t ∧ ∃ f : ℝ, f ≠ 0 ∧
      2*K * ((sectionAt S x w).filter fun a => ¬ s a r = f * s a t).card ≤ n := by
  let T := sectionAt S x w
  have sub : T ⊆ S := fun _ h => (row_mem.mp h).1
  have same : ∀ a ∈ T, x a = w := fun _ h => (row_mem.mp h).2
  by_cases tiny : 2*K*T.card ≤ n
  · exact ⟨i,j,ij,1,one_ne_zero,(Nat.mul_le_mul_left _ (card_filter_le ..)).trans tiny⟩
  have piv : determines T y := by
    intro F hF vant
    by_contra nz
    exact tiny (av.few le_rfl F nz (hF.trans hd) y (section_inj o w)
      (fun _ ha => o.my _ (sub ha)) vant)
  have ne : T.Nonempty := by
    by_contra! e
    simp [e] at tiny
  obtain ⟨a,ha⟩ := ne
  have hwa := same a ha
  have room : Room w := by
    rw [← hwa]
    exact room_of_cap cap m hk (o.cell a (sub ha)).distinct (o.mx a (sub ha))
  obtain ⟨r,t,rt,f,nf,Q,nq,qd,holds⟩ :=
    row_theorem ⟨a,ha⟩ room piv same (fun b hb => pre b (sub hb))
      (fun b hb => o.cell b (sub hb)) i j l ij il jl (hwa ▸ ok a (sub ha))
  refine ⟨r,t,rt,f,nf,?_⟩
  apply av.few le_rfl Q nq (qd.trans (by omega)) y
    ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
  · exact fun a ha => o.my a (sub (mem_filter.mp ha).1)
  intro b hb
  exact not_ne_iff.mp fun e => (mem_filter.mp hb).2 (holds b (mem_filter.mp hb).1 e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rowCost (ι : Type) [Fintype ι] (M C : ℕ) := 4 * budget M C * Fintype.card (ι × ι)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma many_rows (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι) (hn : 0 < n) (an : A.card ≤ n)
    (dense : n^2 ≤ K * S.card) (av : avoids A n (2*K) d) (hd : 6 ≤ d)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) :
    ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ (2*K) * Fintype.card (ι × ι) * T.card ∧
      ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  choose r t rt f nf hit using one_row o cap hk m av hd pre i j l ij il jl ok
  let keep := fun a => s a (r (x a)) = f (x a) * s a (t (x a))
  have ds : n^2 ≤ 2*K * (S.filter keep).card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    apply le_trans _ (hit w)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro a ha
    obtain ⟨h,fail⟩ := mem_filter.mp ha
    have e : x a = w := (row_mem.mp h).2
    exact mem_filter.mpr ⟨h,by simpa only [keep,e] using fail⟩
  obtain ⟨⟨u,v⟩,T,ts,mass,h⟩ :=
    color (fun a => (r (x a),t (x a))) hn ds
  obtain ⟨a,ha⟩ := dense_nonempty hn mass
  have diff : u ≠ v := by
    have e := h a ha
    rw [← show r (x a) = u from congrArg Prod.fst e,← show t (x a) = v from congrArg Prod.snd e]
    exact rt _
  refine ⟨u,v,diff,T,ts.trans (filter_subset ..),mass,f,nf,?_⟩
  intro b hb
  obtain ⟨eu,ev⟩ := Prod.mk.inj (h b hb)
  rw [← eu,← ev]
  exact (mem_filter.mp (ts hb)).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dense_ratio (ι : Type) [Fintype ι] (hk : 0 < k) (m : k+3 ≤ Fintype.card ι)
    (C : ℕ) (hc : 0 < C) :
    ∃ D L B : ℕ, 0 < L ∧ 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      0 < n → A.card ≤ n → Capped A k → avoids A n L D →
      Table A S x z y s → n^2 ≤ C * S.card →
      ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ B*T.card ∧
        ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  obtain ⟨M,select⟩ := prepare ι
  have card : 2 < (univ : Finset ι).card := by rw [card_univ]; omega
  obtain ⟨i,j,l,_,_,_,ij,il,jl⟩ := two_lt_card_iff.mp card
  obtain ⟨d,exception⟩ := exceptional_curve (Fin M) i
  have pos := budget_pos M C hc
  have pc : 0 < Fintype.card ι := by omega
  refine ⟨max 6 d,4*budget M C,rowCost ι M C,by positivity,?_,?_⟩
  · rw [rowCost,Fintype.card_prod]
    positivity
  intro I n A S x z y s hn an cap av o ds
  obtain ⟨R,rs,dr,g,pre⟩ := select hn x z ds ((o.xn i).trans an) ((o.zn i).trans an)
    o.pair (fun a ha => (o.cell a ha).on.perspective)
  obtain ⟨F,nf,sf,van⟩ := exception g
  obtain ⟨T,tr,dt,ok⟩ := remove_stuck (anchors := g) (o.sub rs) an i dr av F nf
    (sf.trans (le_max_right ..)) van
  have dbl : 2 * (2 * budget M C) = 4 * budget M C := by ring
  obtain ⟨r,t,rt,U,ut,du,f,nf',eq⟩ :=
    many_rows (o.sub (tr.trans rs)) cap hk m hn an dt
      (by rw [dbl]; exact av : avoids A n (2*(2*budget M C)) (max 6 d)) (le_max_left ..)
      (fun _ h => pre _ (tr h)) i j l ij il jl ok
  rw [dbl] at du
  exact ⟨r,t,rt,U,ut.trans (tr.trans rs),du,f,nf',eq⟩
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section
variable {ι I : Type} {x z : ι → P} {y : P} {s : ι → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def mixes (φ : P → ℝ) : Prop :=
  ∀ a b p : P, ∀ t : ℝ, p = t • a + (1-t) • b → φ p = t * φ a + (1-t) * φ b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Cell.interpolate (o : Cell x z y s) (i : ι) : y = s i • x i + (1-s i) • z i := by
  linear_combination (norm := module) -(o.on i).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Cell.distinctZ (o : Cell x z y s) : Function.Injective z := by
  intro i j e
  by_contra ne
  have a : wedge (x i-y) (z i-y) = 0 := o.on.col i
  rw [e,(o.on j).2,wedge_smul'] at a
  have b := (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr (o.nz j))
  exact o.sep i j ne (by rw [(o.on j).1,wedge_smul',b,mul_zero])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Cell.separated (o : Cell x z y s) {i j : ι} (ne : i ≠ j) : x i ≠ z i := by
  intro e
  have h := (o.on i).1
  rw [e,sub_self,smul_zero] at h
  exact o.apart ne (e.trans (sub_eq_zero.mp h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Cell.equation (o : Cell x z y s) {i j : ι} {t : ℝ}
    (e : s i = t*s j) {φ : P → ℝ} (hf : mixes φ) :
    s j * (t * φ (x i) - φ (x j)) =
      (1-s j) * φ (z j) - (1-s i) * φ (z i) := by
  have a := hf _ _ _ _ (o.interpolate i)
  have b := hf _ _ _ _ (o.interpolate j)
  linear_combination b - a - φ (x i) * e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def axis (a b : P) (p : P) := wedge (a-p) (b-p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma axis_mixes (a b : P) : mixes (axis a b) := by
  rintro u v _ t rfl
  simp only [axis,wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma axis_left (a b : P) : axis a b a = 0 := by simp [axis,wedge]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma axis_right (a b : P) : axis a b b = 0 := by simp [axis,wedge]
variable {A : Finset P} {S : Finset I} {X Z : I → ι → P}
  {Y : I → P} {W : I → ι → ℝ} {n K k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma complement {i j : ι} (o : Table A S X Z Y W) (f : (ι → P) → ℝ)
    (e : ∀ a ∈ S, W a i = f (X a) * W a j)
    (b : ι → P) {a : I} (ha : a ∈ S)
    (other : ∃ t ∈ S, X t = X a ∧ Z t = b)
    (off : axis (b i) (b j) (Z a i) ≠ 0) :
    (1-W a i) = axis (b i) (b j) (Z a j) / axis (b i) (b j) (Z a i) * (1-W a j) := by
  obtain ⟨t,ht,xt,zt⟩ := other
  have h := (o.cell t ht).equation (e t ht) (axis_mixes (b i) (b j))
  rw [xt,zt,axis_left,axis_right,mul_zero,mul_zero,sub_zero] at h
  have d := (mul_eq_zero.mp h).resolve_left ((o.cell t ht).nz j)
  have r := (o.cell a ha).equation (e a ha) (axis_mixes (b i) (b j))
  rw [d,mul_zero] at r
  field_simp
  linear_combination r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def colCost (K : ℕ) := 2*(2*K)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma paired_ratios (o : Table A S X Z Y W) (hn : 0 < n) (an : A.card ≤ n)
    (cap : Capped A k) (big : colCost K * k ≤ n)
    (mass : n^2 ≤ K*S.card) (i j : ι) (ij : i ≠ j)
    (f : (ι → P) → ℝ) (e : ∀ a ∈ S, W a i = f (X a) * W a j) :
    ∃ T ⊆ S, n^2 ≤ colCost K * T.card ∧
      ∃ g : (ι → P) → ℝ, ∀ a ∈ T, 1-W a i = g (Z a) * (1-W a j) := by
  obtain ⟨b,hb,R,rs,rd,other⟩ := many_neighbors X Z (dense_nonempty hn mass)
    ((o.xn i).trans an) ((o.zn i).trans an) o.pair
  have dense := kept_size (C := K) hn (mass.trans (Nat.mul_le_mul_right _ (by omega))) rd
  have sep : b i ≠ b j := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact (o.cell t ht).distinctZ.ne ij
  let off := fun a => axis (b i) (b j) (Z a i) ≠ 0
  refine ⟨R.filter off,(filter_subset ..).trans rs,?_,
    fun w => axis (b i) (b j) (w j) / axis (b i) (b j) (w i),?_⟩
  · apply survive X off (((o.sub rs).xn i).trans an) dense
    intro w _
    apply le_trans _ big
    apply Nat.mul_le_mul_left
    let U := (sectionAt R X w).filter fun a => ¬ off a
    have h (a : I) (ha : a ∈ U) :
        a ∈ S ∧ X a = w ∧ wedge (b i-Z a i) (b j-Z a i) = 0 := by
      obtain ⟨hu,hv⟩ := mem_filter.mp ha
      exact ⟨rs (mem_filter.mp hu).1,(mem_filter.mp hu).2,not_ne_iff.mp hv⟩
    refine Homot.cap_image cap U (fun a => Z a i) ?_ (fun a ha => o.mz a (h a ha).1 i)
      (b i) (b j-b i) (fun a ha => det_line sep (h a ha).2.2)
    intro a ha c hc ez
    obtain ⟨as',ax,_⟩ := h a ha
    obtain ⟨cs,cx,_⟩ := h c hc
    exact o.pair a as' c cs (ax.trans cx.symm) (o.sameZ a as' c cs i ez)
  intro a ha
  obtain ⟨ar,axisNe⟩ := mem_filter.mp ha
  exact complement o f e b (rs ar) (other a ar) axisNe
end
end OrchardRoots.Motion
end
section
namespace OrchardRoots.Homot
open Finset Products
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mem_hits {P Q : Finset V} {g : Homot V} {x : V} :
    x ∈ hits P Q g ↔ x ∈ P ∧ g.atPoint x ∈ Q := mem_filter

end OrchardRoots.Homot
end
end
