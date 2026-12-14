import Conjectures.Goldbach.Ogp14SixEnergy.Part5Image

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines FiniteLevel
open Local
open scoped Classical
noncomputable section
namespace SixFields.Kummer
namespace Axes

variable {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l)

lemma scalar (σ : GQ) (a : ZMod l.val) (x : V l.val) :
    L.g σ (a • x) = a • L.g σ x := map_smul (linearPart L σ) a x

omit [Fact l.val.Prime] in
lemma inverse (σ : GQ) (x : V l.val) : L.g σ⁻¹ (L.g σ x) = x := by
  rw [← L.lin,inv_mul_cancel]
  exact one_linear L x

omit [Fact l.val.Prime] in
lemma inverse' (σ : GQ) (x : V l.val) : L.g σ (L.g σ⁻¹ x) = x := by
  rw [← L.lin,mul_inv_cancel]
  exact one_linear L x

lemma cov_scalar (f : Cov l.val) (a : ZMod l.val) (x : V l.val) :
    f.val (a • x) = a * f.val x := map_smul (f.val.toZModLinearMap l.val) a x

variable {q : ℕ} [Fact q.Prime]
def det (x y : V q) : ZMod q := x 0 * y 1 - x 1 * y 0

lemma flip {x y : V q} (h : det x y ≠ 0) : det y x ≠ 0 := by
  exact fun e => h (by unfold det at *; linear_combination -e)

lemma left_nonzero {x y : V q} (h : det x y ≠ 0) : x ≠ 0 := by
  rintro rfl
  simp [det] at h

lemma det_smul (x : V q) (a : ZMod q) : det x (a • x) = 0 := by
  simp [det]; ring

-- Elementary two-dimensional coordinates, as in the FirstUnion shear calculation.
lemma collinear {x y : V q} (hx : x ≠ 0) (hd : det x y = 0) :
    ∃ a : ZMod q, y = a • x := by
  unfold det at hd
  by_cases h : x 0 = 0
  · have h' : x 1 ≠ 0 := fun h1 => hx (by funext i; fin_cases i <;> simp [h,h1])
    have hy : y 0 = 0 := by
      apply (mul_eq_zero.mp (show x 1 * y 0 = 0 by rw [h] at hd; linear_combination -hd)).resolve_left h'
    refine ⟨y 1 / x 1, ?_⟩
    funext i
    fin_cases i <;> simp [h,hy,h']
  refine ⟨y 0 / x 0, ?_⟩
  funext i
  fin_cases i <;> simp [h]
  field_simp
  linear_combination hd

lemma decompose {x y : V q} (h : det x y ≠ 0) (z : V q) :
    ∃ a b : ZMod q, z = a • x + b • y := by
  refine ⟨det z y / det x y, det x z / det x y, ?_⟩
  funext i
  fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp <;> unfold det <;> ring!

lemma move (hi : NoLine L) {x y : V l.val} (h : det x y ≠ 0) :
    ∃ σ : GQ, det x (L.g σ x) ≠ 0 := by
  by_contra! H
  let U := Submodule.span (ZMod l.val) {x}
  have hU : ∀ σ : GQ, ∀ v ∈ U, L.g σ v ∈ U := by
    intro σ v hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨a,ha⟩ := collinear (left_nonzero h) (H σ)
    rw [scalar,ha,smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  rcases hi U hU with hu|hu
  · exact left_nonzero h (Submodule.span_singleton_eq_bot.mp hu)
  · have hy : y ∈ U := by rw [hu]; trivial
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact h (det_smul _ _)

def Scaling (x y : V l.val) : Prop :=
  ∀ c : ZMod l.val, c ≠ 0 → ∃ σ : GQ, L.g σ x = c • x ∧ L.g σ y = y

-- Inertia scales its exceptional direction by the entire unit group.
-- A lift of a generator fixes a complementary vector, as do all its powers.
set_option maxHeartbeats 600000 in
lemma coordinate (hl : 2 < l.val) (ι : EmbP l) (hs : Shape L ι) :
    VectorOrbit L ∨ ∃ x y : V l.val, det x y ≠ 0 ∧ Scaling L x y := by
  obtain ⟨J,hJ,hδ,horb⟩ := hs
  by_cases h : J = ⊤
  · left
    subst J
    intro x y hx hy
    obtain ⟨s,_,he⟩ := horb x (by trivial) y (by trivial) hx hy
    exact ⟨_,he⟩
  right
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨w,_,hw⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
  obtain ⟨u,hu⟩ := IsCyclic.exists_monoid_generator (α := (ZMod l.val)ˣ)
  have hu1 : u.val ≠ 1 := by
    intro he
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hu (-1))
    have he' : (1 : ZMod l.val) = -1 := by
      simpa [Units.val_pow_eq_pow_val,he] using congrArg Units.val hn
    exact two_ne hl (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp he')
  obtain ⟨s,hs,he⟩ := horb x hx _ (J.smul_mem u.val hx) hx0 (smul_ne_zero u.ne_zero hx0)
  let σ := resQ ι s
  let z := L.g σ w - w
  have hz : z ∈ J := hδ s hs w
  have hzx : det x z = 0 := by
    by_contra heq
    apply h
    apply top_unique
    intro v _
    obtain ⟨a,b,rfl⟩ := decompose heq v
    exact J.add_mem (J.smul_mem a hx) (J.smul_mem b hz)
  have he' : L.g σ z = u.val • z := by
    obtain ⟨c,hc⟩ := collinear hx0 hzx
    rw [hc,scalar,show L.g σ x = u.val • x from he,smul_comm]
  let y := (u.val - 1) • w - z
  have hxy : det x y ≠ 0 := by
    intro hh
    obtain ⟨a,ha⟩ := collinear hx0 hh
    have hy : y ∈ J := ha.symm ▸ J.smul_mem a hx
    apply hw
    apply (J.smul_mem_iff (sub_ne_zero.mpr hu1)).mp
    simpa only [y,sub_add_cancel] using J.add_mem hy hz
  have hfix : L.g σ y = y := by
    unfold y
    rw [map_sub, scalar,he',sub_smul,sub_smul,one_smul,one_smul]
    unfold z
    rw [smul_sub]
    abel
  refine ⟨x,y,hxy,fun c hc => ?_⟩
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hu (Units.mk0 c hc))
  have hp (k : ℕ) : L.g (σ^k) x = u.val^k • x ∧ L.g (σ^k) y = y := by
    induction k with
    | zero =>
      rw [pow_zero,pow_zero,one_smul]
      exact ⟨one_linear L _,one_linear L _⟩
    | succ k ih =>
      rw [pow_succ',L.lin,L.lin,ih.1,ih.2,scalar,hfix,show L.g σ x = _ from he,smul_smul,pow_succ]
      exact ⟨rfl,rfl⟩
  refine ⟨σ^n,?_,(hp n).2⟩
  rw [(hp n).1,← Units.val_pow_eq_pow_val,hn]
  rfl

variable {x y : V l.val}

-- Once the first axis can be moved off the two axes, all vectors with
-- nonzero first coordinate lie in the same orbit. The second axis can
-- also be moved into this orbit by irreducibility.
lemma mixed (hi : NoLine L) (h : det x y ≠ 0) (hs : Scaling L x y)
    {a b : ZMod l.val} (ha : a ≠ 0) (hb : b ≠ 0)
    (τ : GQ) (ht : L.g τ x = a • x + b • y) : VectorOrbit L := by
  have first (c d : ZMod l.val) (hc : c ≠ 0) :
      ∃ σ : GQ, L.g σ x = c • x + d • y := by
    by_cases hd : d = 0
    · obtain ⟨σ,hσ,_⟩ := hs c hc
      exact ⟨σ,by rw [hσ,hd,zero_smul,add_zero]⟩
    obtain ⟨σ,hσ,_⟩ := hs (d / b) (div_ne_zero hd hb)
    have he : (d/b)*a ≠ 0 := mul_ne_zero (div_ne_zero hd hb) ha
    obtain ⟨γ,hγ,hy⟩ := hs (c / (d/b*a)) (div_ne_zero hc he)
    refine ⟨γ * (τ * σ),?_⟩
    rw [L.lin,L.lin,hσ,scalar,ht,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hb,
      map_add,scalar,scalar,hγ,hy,smul_smul,mul_div_cancel₀ _ he]
  obtain ⟨δ,hδ⟩ := move L hi (flip h)
  obtain ⟨u,v,he⟩ := decompose h (L.g δ y)
  have hu : u ≠ 0 := by
    intro hz
    rw [he,hz,zero_smul,zero_add,det_smul] at hδ
    exact hδ rfl
  have reach (z : V l.val) (hz : z ≠ 0) : ∃ σ : GQ, L.g σ x = z := by
    obtain ⟨c,d,rfl⟩ := decompose h z
    by_cases hc : c = 0
    · rw [hc,zero_smul,zero_add] at hz ⊢
      have hd : d ≠ 0 := fun e => hz (by rw [e,zero_smul])
      obtain ⟨σ,hσ⟩ := first (d*u) (d*v) (mul_ne_zero hd hu)
      refine ⟨δ⁻¹ * σ,?_⟩
      rw [L.lin,hσ,← smul_smul,← smul_smul,← smul_add,← he,scalar,inverse]
    exact first c d hc
  intro z w hz hw
  obtain ⟨σ,rfl⟩ := reach z hz
  obtain ⟨τ,rfl⟩ := reach w hw
  exact ⟨τ * σ⁻¹,by rw [L.lin,inverse]⟩

-- Otherwise the two axes must be interchanged by some element. Correct
-- its two nonzero entries by diagonal scalings to obtain an exact swap.
set_option maxHeartbeats 400000 in
lemma swap (hi : NoLine L) (h : det x y ≠ 0) (hs : Scaling L x y)
    (hn : ¬VectorOrbit L) : ∃ σ : GQ, L.g σ x = y ∧ L.g σ y = x := by
  have off (σ : GQ) (he : det x (L.g σ x) ≠ 0) :
      ∃ b : ZMod l.val, b ≠ 0 ∧ L.g σ x = b • y := by
    obtain ⟨a,b,heq⟩ := decompose h (L.g σ x)
    have hb : b ≠ 0 := by
      intro hz
      rw [heq,hz,zero_smul,add_zero,det_smul] at he
      exact he rfl
    have ha : a = 0 := by
      by_contra ha'
      exact hn (mixed L hi h hs ha' hb σ heq)
    exact ⟨b,hb,by rw [heq,ha,zero_smul,zero_add]⟩
  obtain ⟨σ,hσ⟩ := move L hi h
  obtain ⟨b,hb,he⟩ := off σ hσ
  have hi' : det x (L.g σ⁻¹ x) ≠ 0 := by
    intro hz
    obtain ⟨a,ha⟩ := collinear (left_nonzero h) hz
    have eq := inverse' L σ x
    rw [ha,scalar,he,smul_smul] at eq
    exact flip h (by rw [← eq,det_smul])
  obtain ⟨c,hc,hc'⟩ := off σ⁻¹ hi'
  obtain ⟨τ,hτ,ht⟩ := hs b⁻¹ (inv_ne_zero hb)
  obtain ⟨γ,hγ,hg⟩ := hs c hc
  have hy : c • L.g σ y = x := by rw [← scalar,← hc',inverse']
  refine ⟨γ * (σ * τ),?_,?_⟩
  · rw [L.lin,L.lin,hτ,scalar,he,inv_smul_smul₀ hb,hg]
  · rw [L.lin,L.lin,ht]
    apply smul_right_injective (V l.val) hc
    dsimp only
    rw [← scalar,hy,hγ]

def Diagonal (x y : V l.val) :=
  ∀ a b : ZMod l.val, a ≠ 0 → b ≠ 0 → ∃ σ : GQ, L.g σ x = a • x ∧ L.g σ y = b • y

lemma diagonal (hs : Scaling L x y) {σ : GQ} (hx : L.g σ x = y) (hy : L.g σ y = x) :
    Diagonal L x y := by
  intro a b ha hb
  obtain ⟨τ,hτ,ht⟩ := hs a ha
  obtain ⟨γ,hγ,hg⟩ := hs b hb
  refine ⟨τ * (σ * (γ * σ)),?_,?_⟩
  · rw [L.lin,L.lin,L.lin,hx,hg,hy,hτ]
  · rw [L.lin,L.lin,L.lin,hy,hγ,scalar,hx,scalar,ht]

lemma negative (h : det x y ≠ 0) (hd : Diagonal L x y) :
    ∃ σ : GQ, ∀ z, L.g σ z = -z := by
  obtain ⟨σ,hσ,hs⟩ := hd (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  refine ⟨σ,fun z => ?_⟩
  obtain ⟨a,b,rfl⟩ := decompose h z
  rw [map_add,scalar,scalar,hσ,hs,neg_one_smul,neg_one_smul,smul_neg,smul_neg,neg_add]

def test (x : V q) : V q →+ ZMod q where
  toFun z := det x z
  map_zero' := by simp [det]
  map_add' := by intro a b; simp [det]; ring

lemma test_self (x : V q) : test x x = 0 := by
  change det x x = 0
  unfold det
  ring

lemma nonzero_coord (h : det x y ≠ 0) (f : Cov l.val) (hx : f.val x = 0) : f.val y ≠ 0 := by
  intro hy
  apply f.property
  apply AddMonoidHom.ext
  intro z
  obtain ⟨a,b,rfl⟩ := decompose h z
  rw [map_add,cov_scalar,cov_scalar,hx,hy,mul_zero,mul_zero,zero_add]
  rfl

lemma map_cov (h : det x y ≠ 0) (hd : Diagonal L x y) (f g : Cov l.val)
    (hx : f.val x = 0 ↔ g.val x = 0) (hy : f.val y = 0 ↔ g.val y = 0) :
    ∃ σ : GQ, ∀ z, f.val (L.g σ z) = g.val z := by
  have change_coeff (a b : ZMod l.val) (he : a = 0 ↔ b = 0) :
      ∃ c : ZMod l.val, c ≠ 0 ∧ c * a = b := by
    by_cases ha : a = 0
    · exact ⟨1,one_ne_zero,by rw [ha,he.mp ha,one_mul]⟩
    exact ⟨b/a,div_ne_zero (mt he.mpr ha) ha,div_mul_cancel₀ _ ha⟩
  obtain ⟨a,ha,ha'⟩ := change_coeff _ _ hx
  obtain ⟨b,hb,hb'⟩ := change_coeff _ _ hy
  obtain ⟨σ,hσ,ht⟩ := hd a b ha hb
  refine ⟨σ,fun z => ?_⟩
  obtain ⟨u,v,rfl⟩ := decompose h z
  rw [map_add,scalar,scalar,hσ,ht,map_add,map_add,cov_scalar,cov_scalar,cov_scalar,
    cov_scalar,cov_scalar,cov_scalar,ha',hb']

lemma two_orbits (h : det x y ≠ 0) (hd : Diagonal L x y) {σ : GQ}
    (hx : L.g σ x = y) (hy : L.g σ y = x) :
    ∃ f k : Cov l.val, ∀ g : Cov l.val, ∃ τ : GQ,
      (∀ z, f.val (L.g τ z) = g.val z) ∨ (∀ z, k.val (L.g τ z) = g.val z) := by
  have hn : test y x ≠ 0 := flip h
  have hp : test x y ≠ 0 := h
  let f : Cov l.val := ⟨test y,fun e => hn (DFunLike.congr_fun e x)⟩
  have hfx : f.val x ≠ 0 := hn
  have hfy : f.val y = 0 := test_self y
  have hk₁ : (test y + test x) x ≠ 0 := by rw [AddMonoidHom.add_apply,test_self,add_zero]; exact hn
  have hk₂ : (test y + test x) y ≠ 0 := by rw [AddMonoidHom.add_apply,test_self,zero_add]; exact hp
  let k : Cov l.val := ⟨test y + test x,fun e => hk₁ (DFunLike.congr_fun e x)⟩
  have hkx : k.val x ≠ 0 := hk₁
  have hky : k.val y ≠ 0 := hk₂
  refine ⟨f,k,fun g => ?_⟩
  by_cases hgx : g.val x = 0
  · let p := f.val.comp (L.g σ).toAddMonoidHom
    have hpx : p x = 0 := by change f.val (L.g σ x) = 0; rw [hx,hfy]
    have hpy : p y ≠ 0 := by change f.val (L.g σ y) ≠ 0; rw [hy]; exact hfx
    let u : Cov l.val := ⟨p,fun e => hpy (DFunLike.congr_fun e y)⟩
    obtain ⟨τ,hτ⟩ := map_cov L h hd u g (iff_of_true hpx hgx)
      (iff_of_false hpy (nonzero_coord h g hgx))
    exact ⟨σ * τ,.inl fun z => by rw [L.lin]; exact hτ z⟩
  by_cases hgy : g.val y = 0
  · obtain ⟨τ,hτ⟩ := map_cov L h hd f g (iff_of_false hfx hgx) (iff_of_true hfy hgy)
    exact ⟨τ,.inl hτ⟩
  · obtain ⟨τ,hτ⟩ := map_cov L h hd k g (iff_of_false hkx hgx) (iff_of_false hky hgy)
    exact ⟨τ,.inr hτ⟩

end Axes

-- Either the image acts transitively, or it contains all diagonal
-- matrices and the permutation of the two coordinates in some basis.
theorem group_result {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l)
    (hl : 10 < l.val) (hi : NoLine L) (ι : EmbP l) (hs : Shape L ι) :
    (∃ z : GQ, ∀ x, L.g z x = -x) ∧
    (∃ f k : Cov l.val, ∀ h : Cov l.val, ∃ σ : GQ,
      (∀ x, f.val (L.g σ x) = h.val x) ∨ (∀ x, k.val (L.g σ x) = h.val x)) := by
  by_cases ho : VectorOrbit L
  · have hd := dual_of_vector L ho
    let f := marked (n := l.val) (none,1)
    refine ⟨minus_identity L (by omega) hd,f,f,fun h => ?_⟩
    obtain ⟨σ,hσ⟩ := hd f h
    exact ⟨σ,.inl hσ⟩
  obtain ⟨x,y,h,hsc⟩ := (Axes.coordinate L (by omega) ι hs).resolve_left ho
  obtain ⟨σ,hx,hy⟩ := Axes.swap L hi h hsc ho
  have hd := Axes.diagonal L hsc hx hy
  exact ⟨Axes.negative L h hd,Axes.two_orbits L h hd hx hy⟩

end SixFields.Kummer
