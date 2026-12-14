import Mathlib
import Conjectures.Erdos.MerelEndomorphismInvariance.Compact
import Conjectures.Erdos.MerelEndomorphismInvariance.Tangent

namespace EIDLocalCompact

open Filter AlgebraicGeometry CategoryTheory
open scoped Topology

noncomputable section

variable {I : Type} (U : Ultrafilter I) {K R T B : CommRingCat.{0}}
  (κ : K ⟶ C) (X : Over (Spec K))

def Supported (j : Spec B ⟶ X.left) (E : Finset B) : Prop :=
  ∀ {R : CommRingCat.{0}} (a b : B ⟶ R),
    Spec.map a ≫ j ≫ X.hom = Spec.map b ≫ j ≫ X.hom →
    (∀ z ∈ E, a z = b z) → a = b

def Spanning (j : Spec B ⟶ X.left) (E : Finset B) : Prop :=
  ∃ s : K ⟶ B, Spec.map s = j ≫ X.hom ∧
    (let _ := s.hom.toAlgebra; Algebra.adjoin K (E : Set B) = ⊤)

set_option maxHeartbeats 1500000 in
lemma spanning [LocallyOfFiniteType X.hom] (j : Spec B ⟶ X.left) [IsOpenImmersion j] :
    ∃ E : Finset B, Spanning X j E := by
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (j ≫ X.hom)
  have ht : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have h : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp ht
  let _ := φ.hom.toAlgebra
  have h' : Algebra.FiniteType K B := h
  obtain ⟨E,hE⟩ := h'.out
  exact ⟨E,φ,hφ,hE⟩

set_option maxHeartbeats 1500000 in
lemma Spanning.supported {j : Spec B ⟶ X.left} {E : Finset B}
    (h : Spanning X j E) : Supported X j E := by
  obtain ⟨φ,hφ,hE⟩ := h
  let _ := φ.hom.toAlgebra
  intro A a b hab he
  have hφ' : φ ≫ a = φ ≫ b := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp,Spec.map_comp,hφ]
    exact hab
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  have hz : z ∈ Algebra.adjoin K (E : Set B) := by rw [hE]; exact Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun z _ => a z = b z) he ?_ ?_ ?_ hz
  · exact fun r => congrArg (fun u : K ⟶ A => u r) hφ'
  · intro x y _ _ hx hy
    rw [map_add,map_add,hx,hy]
  · intro x y _ _ hx hy
    rw [map_mul,map_mul,hx,hy]

set_option maxHeartbeats 1500000 in
lemma coords_ext (j : Spec B ⟶ X.left) [IsOpenImmersion j] {a b : B ⟶ R}
    (h : Spec.map a ≫ j = Spec.map b ≫ j) : a = b :=
  Spec.map_inj.mp ((cancel_mono j).mp h)

def mkIdeal (J : Ideal R) : R ⟶ CommRingCat.of (R ⧸ J) :=
  CommRingCat.ofHom (Ideal.Quotient.mk J)

set_option maxHeartbeats 1500000 in
lemma mkIdeal_eq (J : Ideal R) (u v : R) :
    mkIdeal J u = mkIdeal J v ↔ u - v ∈ J := Ideal.Quotient.eq

set_option maxHeartbeats 1500000 in
lemma mkIdeal_ker (J : Ideal R) :
    RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (I := J) (by decide : 2 ≠ 0))) ^ 2 = ⊥ := by
  rw [Ideal.Quotient.factor_ker,← Ideal.map_pow]
  apply bot_unique
  rw [Ideal.map_le_iff_le_comap]
  intro z hz
  exact (Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hz))

set_option maxHeartbeats 1500000 in
lemma affine_restrict (φ : R ⟶ T) (r : K ⟶ R)
    (j : Spec B ⟶ X.left) (u : test r ⟶ X)
    (a : B ⟶ R) (ha : Spec.map a ≫ j = u.left) :
    Spec.map (a ≫ φ) ≫ j = (link r (r ≫ φ) φ rfl ≫ u).left := by
  rw [Spec.map_comp,Category.assoc,ha]
  rfl

set_option maxHeartbeats 1500000 in
lemma affine_congr (J : Ideal R) (r : K ⟶ R)
    (j : Spec B ⟶ X.left) [IsOpenImmersion j] {E : Finset B} (hE : Supported X j E)
    (u v : test r ⟶ X) (a b : B ⟶ R)
    (ha : Spec.map a ≫ j = u.left) (hb : Spec.map b ≫ j = v.left) :
    link r (r ≫ mkIdeal J) (mkIdeal J) rfl ≫ u =
      link r (r ≫ mkIdeal J) (mkIdeal J) rfl ≫ v ↔
      ∀ z ∈ E, a z - b z ∈ J := by
  have hu := affine_restrict X (mkIdeal J) r j u a ha
  have hv := affine_restrict X (mkIdeal J) r j v b hb
  constructor
  · intro h z _
    rw [h] at hu
    exact (mkIdeal_eq J _ _).mp (congrArg (fun g : B ⟶ CommRingCat.of (R ⧸ J) => g z)
      (coords_ext X j (hu.trans hv.symm)))
  · intro h
    have h' : a ≫ mkIdeal J = b ≫ mkIdeal J := by
      apply hE
      · rw [← Category.assoc,← Category.assoc,hu,hv,Over.w,Over.w]
      · exact fun z hz => (mkIdeal_eq J _ _).mpr (h z hz)
    rw [h'] at hu
    exact Over.OverMorphism.ext (hu.symm.trans hv)

variable (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
  (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
    f ≫ (@Add.add _ (G Z).toAdd u v) =
    @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))

def pull {Y Z : Over (Spec K)} (f : Y ⟶ Z) :
    let _ := G Z
    let _ := G Y
    (Z ⟶ X) →+ (Y ⟶ X) :=
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  { toFun := fun u => f ≫ u
    map_add' := hG Y Z f
    map_zero' := by
      have h : f ≫ ((0 : Z ⟶ X) + 0) = f ≫ (0 : Z ⟶ X) + f ≫ (0 : Z ⟶ X) :=
        hG Y Z f _ _
      rw [add_zero] at h
      exact add_eq_left.mp h.symm }

set_option maxHeartbeats 1500000 in
lemma affine_first_order
    (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
      f ≫ (@Add.add _ (G Z).toAdd u v) =
      @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))
    (J : Ideal R) (r : K ⟶ R)
    (j : Spec B ⟶ X.left) [IsOpenImmersion j]
    (u : test r ⟶ X) (e a b : B ⟶ R) (n : ℕ)
    (he : Spec.map e ≫ j = (let _ := G (test r); (0 : test r ⟶ X).left))
    (ha : Spec.map a ≫ j = u.left)
    (hb : Spec.map b ≫ j = (let _ := G (test r); (n • u).left))
    (hJ : a ≫ mkIdeal J = e ≫ mkIdeal J) :
    ∀ z : B, b z - e z - n • (a z - e z) ∈ J^2 := by
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  let r' := r ≫ mkIdeal (J^2)
  let t := link r r' (mkIdeal (J^2)) rfl
  let φ : CommRingCat.of (R ⧸ J^2) ⟶ CommRingCat.of (R ⧸ J) :=
    CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_self (by decide : 2 ≠ 0)))
  have he' : Spec.map (e ≫ mkIdeal (J^2)) ≫ j = (0 : test r' ⟶ X).left := by
    have hs := affine_restrict X (mkIdeal (J^2)) r j 0 e he
    exact hs.trans (congrArg asSchemeHom
      (map_zero (pull X G hG t)))
  have ha' := affine_restrict X (mkIdeal (J^2)) r j u a ha
  have hb' : Spec.map (b ≫ mkIdeal (J^2)) ≫ j = (n • (t ≫ u)).left := by
    have hs := affine_restrict X (mkIdeal (J^2)) r j (n • u) b hb
    exact hs.trans (congrArg asSchemeHom
      (map_nsmul (pull X G hG t) n u))
  have hm : (a ≫ mkIdeal (J^2)) ≫ φ = (e ≫ mkIdeal (J^2)) ≫ φ :=
    hJ
  obtain ⟨w,hw,_,hw'⟩ := EIDLocalTangent.nsmul_coordinates φ (mkIdeal_ker J)
    r' X G hG j (t ≫ u) _ _ he' ha' hm
    (Ideal.Quotient.factor_surjective (show J^2 ≤ J from Ideal.pow_le_self (by decide : 2 ≠ 0))) n
  have hw'' : w = b ≫ mkIdeal (J^2) := coords_ext X j (hw.trans hb'.symm)
  intro z
  rw [hw''] at hw'
  apply (mkIdeal_eq (J^2) _ _).mp
  rw [map_sub,map_nsmul,map_sub]
  exact hw' z

end
end EIDLocalCompact

namespace EIDLocalCompact

open Filter AlgebraicGeometry CategoryTheory
open scoped Topology

noncomputable section

variable {I : Type} (U : Ultrafilter I)

def Tracks (x : bounded U) (f : I → ℂ) : Prop := quot U f = x.val

set_option maxHeartbeats 1500000 in
lemma track_sub {x y : bounded U} {f g : I → ℂ} (hx : Tracks U x f)
    (hy : Tracks U y g) : Tracks U (x-y) (fun i => f i - g i) := by
  change quot U (f-g) = _
  rw [map_sub,show quot U f = x.val from hx,show quot U g = y.val from hy]
  rfl

set_option maxHeartbeats 1500000 in
lemma track_nsmul {x : bounded U} {f : I → ℂ} (n : ℕ) (hx : Tracks U x f) :
    Tracks U (n • x) (fun i => n • f i) := by
  change quot U (n • f) = _
  rw [map_nsmul,show quot U f = x.val from hx]
  exact (map_nsmul (algebraMap (bounded U) (Ultra U)) n x).symm

structure Scale (r : I → ℝ) where
  pos : ∀ᶠ i in U, 0 < r i
  small : Tendsto r U (𝓝 0)

variable {U} {r : I → ℝ}

def Scale.elem (s : Scale U r) : bounded U :=
  ⟨quot U (fun i => (r i : ℂ)), (ub_mk U _).mpr ⟨1, by
    filter_upwards [s.pos,s.small.eventually (gt_mem_nhds zero_lt_one)] with i hi ht
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi] using ht.le⟩⟩

def Scale.ideal (s : Scale U r) : Ideal (bounded U) := Ideal.span {s.elem}

set_option maxHeartbeats 1500000 in
lemma Scale.mem_iff (s : Scale U r) {x : bounded U} {f : I → ℂ} (hx : Tracks U x f) :
    x ∈ s.ideal ↔ ∃ W : ℝ, 0 < W ∧ ∀ᶠ i in U, ‖f i‖ ≤ W * r i := by
  rw [ideal,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨g,hg⟩ := represent U y
    obtain ⟨C,hC⟩ := (ub_mk U g).mp (by
      change ub U (quot U g)
      rw [hg]
      exact y.property)
    have he : ∀ᶠ i in U, f i = (r i : ℂ) * g i := by
      apply Germ.coe_eq.mp
      change quot U f = quot U ((fun i => (r i : ℂ)) * g)
      rw [map_mul,hg]
      exact hx
    refine ⟨|C|+1,by positivity,?_⟩
    filter_upwards [he,hC,s.pos] with i hi hb hp
    rw [hi,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hb.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))) hp.le
  · rintro ⟨C,_,hc⟩
    let g : I → ℂ := fun i => f i / (r i : ℂ)
    have hb : ub U (quot U g) := by
      apply (ub_mk U g).mpr
      refine ⟨C,?_⟩
      filter_upwards [hc,s.pos] with i hi hp
      dsimp only [g]
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      exact (div_le_iff₀ hp).mpr hi
    refine ⟨⟨quot U g,hb⟩,Subtype.ext ?_⟩
    change x.val = quot U (fun i => (r i : ℂ)) * quot U g
    rw [← map_mul,← show quot U f = x.val from hx]
    apply Germ.coe_eq.mpr
    filter_upwards [s.pos] with i hi
    change f i = (r i : ℂ) * (f i / (r i : ℂ))
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hi.ne')).symm

set_option maxHeartbeats 1500000 in
lemma Scale.square (s : Scale U r) {x : bounded U} {f : I → ℂ}
    (hx : Tracks U x f) (h : x ∈ s.ideal ^ 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U, ‖f i‖ < ε * r i := by
  have hh : Scale U (fun i => r i ^ 2) :=
    ⟨s.pos.mono fun _ hi => pow_pos hi 2,by simpa using s.small.pow 2⟩
  have h' : x ∈ hh.ideal := by
    have ee : hh.elem = s.elem ^ 2 := by
      apply Subtype.ext
      change quot U (fun i => ((r i ^ 2 : ℝ) : ℂ)) = (quot U (fun i => (r i : ℂ))) ^ 2
      rw [← map_pow]
      exact congrArg (quot U) (funext fun i => Complex.ofReal_pow _ _)
    rw [Scale.ideal,ee,← Ideal.span_singleton_pow]
    exact h
  obtain ⟨C,hC,hb⟩ := (hh.mem_iff hx).mp h'
  filter_upwards [s.pos,hb,s.small.eventually (gt_mem_nhds (div_pos he hC))] with i hi hu ht
  have hw : C * r i < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp ht
  apply hu.trans_lt
  rw [sq,← mul_assoc]
  exact mul_lt_mul_of_pos_right hw hi

end
end EIDLocalCompact

namespace EIDLocalCompact

open Filter AlgebraicGeometry CategoryTheory
open scoped Topology

noncomputable section

variable {I : Type} (U : Ultrafilter I) {K R T B : CommRingCat.{0}}
  (κ : K ⟶ C) (X : Over (Spec K)) [IsProper X.hom]

set_option maxHeartbeats 1500000 in
lemma realize_const (x : Pt κ X) :
    realize U κ X (fun _ => x) = link κ (κ ≫ embed U) (embed U) rfl ≫ x := by
  let a := link κ (κ ≫ diag I) (diag I) rfl
  let b := link κ (κ ≫ embed U) (embed U) rfl
  have h : fromIntegral U κ ≫ b = generic U κ ≫ a := by
    apply Over.OverMorphism.ext
    change Spec.map (inclusion U) ≫ Spec.map (embed U) = Spec.map (quot U) ≫ Spec.map (diag I)
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  apply realize_unique U κ X _ _ (a ≫ x)
  · exact (Category.assoc (fromIntegral U κ) b x).symm.trans
      ((congrArg (fun f => f ≫ x) h).trans (Category.assoc (generic U κ) a x))
  · apply Eventually.of_forall
    intro i
    have hi : obs κ i ≫ a = 𝟙 (test κ) := by
      apply Over.OverMorphism.ext
      change Spec.map (ev i) ≫ Spec.map (diag I) = 𝟙 _
      rw [← Spec.map_comp, show diag I ≫ ev i = 𝟙 _ from
        CommRingCat.hom_ext (RingHom.ext fun _ => rfl), Spec.map_id]
    rw [← Category.assoc,hi,Category.id_comp]

set_option maxHeartbeats 1500000 in
lemma lim_const (x : Pt κ X) : limPt U κ X (fun _ => x) = x := by
  have h : residue U κ ≫ link κ (κ ≫ embed U) (embed U) rfl = 𝟙 (test κ) := by
    apply Over.OverMorphism.ext
    change Spec.map (standard U) ≫ Spec.map (embed U) = 𝟙 _
    rw [← Spec.map_comp, show embed U ≫ standard U = 𝟙 _ from
      CommRingCat.hom_ext (RingHom.ext fun z => std_const U z), Spec.map_id]
  rw [limPt,realize_const,← Category.assoc,h,Category.id_comp]

set_option maxHeartbeats 1500000 in
lemma realize_ext (x y : I → Pt κ X) (h : ∀ᶠ i in U, x i = y i) :
    realize U κ X x = realize U κ X y := by
  obtain ⟨s,hs,hs'⟩ := realize_spec U κ X y
  exact realize_unique U κ X x _ s hs ((hs'.and h).mono fun _ e => e.1.trans e.2.symm)

variable (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
  (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
    f ≫ (@Add.add _ (G Z).toAdd u v) =
    @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))

def familyHom :
    let _ := G (test κ)
    let _ := G (test (κ ≫ embed U))
    (I → Pt κ X) →+ (test (κ ≫ embed U) ⟶ X) :=
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  { toFun := realize U κ X
    map_add' := realize_add U κ X G hG
    map_zero' := by
      exact (realize_const U κ X 0).trans
        (map_zero (pull X G hG (link κ (κ ≫ embed U) (embed U) rfl))) }

def limHom :
    let _ := G (test κ)
    (I → Pt κ X) →+ Pt κ X :=
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  (pull X G hG (residue U κ)).comp (familyHom U κ X G hG)

set_option maxHeartbeats 1500000 in
lemma bounded_range (j : Spec B ⟶ X.left) (s : K ⟶ B) (hs : Spec.map s = j ≫ X.hom)
    (x : I → Pt κ X) (c : I → (B ⟶ C)) (hc : ∀ i, s ≫ c i = κ)
    (hc' : ∀ᶠ i in U, Spec.map (c i) ≫ j = (x i).left)
    (ht : ∀ z : B, ub U (quot U (fun i => c i z))) :
    ∃ a : B ⟶ CommRingCat.of (bounded U),
      Spec.map a ≫ j = (realize U κ X x).left ∧
      (∀ z : B, Tracks U (a z) (fun i => c i z)) ∧
      Spec.map (a ≫ standard U) ≫ j = (limPt U κ X x).left := by
  let b : B ⟶ S I := CommRingCat.ofHom (RingHom.pi fun i => (c i).hom)
  let a : B ⟶ CommRingCat.of (bounded U) :=
    CommRingCat.ofHom ((b ≫ quot U).hom.codRestrict (bounded U).toSubring ht)
  have hab : a ≫ inclusion U = b ≫ quot U :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  have hb : s ≫ b = κ ≫ diag I :=
    CommRingCat.hom_ext (RingHom.ext fun z => funext fun i =>
      congrArg (fun f : K ⟶ C => f z) (hc i))
  have ha : s ≫ a = κ ≫ embed U := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => Subtype.ext ?_)
    have h : (s ≫ a) ≫ inclusion U = (κ ≫ embed U) ≫ inclusion U := by
      rw [Category.assoc,hab,← Category.assoc,hb]
      exact CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
    exact congrArg (fun f : K ⟶ CommRingCat.of (Ultra U) => f z) h
  let A : test (κ ≫ embed U) ⟶ X := Over.homMk (Spec.map a ≫ j) (by
    change (Spec.map a ≫ j) ≫ X.hom = Spec.map (κ ≫ embed U)
    rw [Category.assoc,← hs,← Spec.map_comp,ha])
  let Y : test (κ ≫ diag I) ⟶ X := Over.homMk (Spec.map b ≫ j) (by
    change (Spec.map b ≫ j) ≫ X.hom = Spec.map (κ ≫ diag I)
    rw [Category.assoc,← hs,← Spec.map_comp,hb])
  have h : realize U κ X x = A := by
    apply realize_unique U κ X _ A Y
    · apply Over.OverMorphism.ext
      change Spec.map (inclusion U) ≫ Spec.map a ≫ j = Spec.map (quot U) ≫ Spec.map b ≫ j
      rw [← Spec.map_comp_assoc,← Spec.map_comp_assoc,hab]
    · filter_upwards [hc'] with i hi
      apply Over.OverMorphism.ext
      change Spec.map (ev i) ≫ Spec.map b ≫ j = _
      have hbi : b ≫ ev i = c i := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
      rw [← Spec.map_comp_assoc,hbi,hi]
  refine ⟨a,by rw [h]; rfl,fun _ => rfl,?_⟩
  rw [limPt,h,Spec.map_comp,Category.assoc]
  rfl

set_option maxHeartbeats 1500000 in
lemma bounded_generators (s : K ⟶ B) {E : Finset B}
    (hE : let _ := s.hom.toAlgebra; Algebra.adjoin K (E : Set B) = ⊤)
    (c : I → (B ⟶ C)) (hc : ∀ i, s ≫ c i = κ)
    (h : ∀ z ∈ E, ub U (quot U (fun i => c i z))) :
    ∀ z, ub U (quot U (fun i => c i z)) := by
  let _ := s.hom.toAlgebra
  intro z
  have hz : z ∈ Algebra.adjoin K (E : Set B) := by rw [hE]; exact Algebra.mem_top
  let b : B ⟶ S I := CommRingCat.ofHom (RingHom.pi fun i => (c i).hom)
  change (b ≫ quot U) z ∈ bounded U
  refine Algebra.adjoin_induction (p := fun z _ => (b ≫ quot U) z ∈ bounded U) h ?_ ?_ ?_ hz
  · intro r
    have hbr : (b ≫ quot U) (s r) = (embed U (κ r)).val := by
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun i => congrArg (fun g : K ⟶ C => g r) (hc i)
    exact hbr.symm ▸ (embed U (κ r)).property
  · intro x y _ _ hx hy
    rw [map_add]
    exact (bounded U).add_mem _ _ hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact (bounded U).mul_mem _ _ hx hy

end
end EIDLocalCompact

namespace EIDLocalCompact

open Filter AlgebraicGeometry CategoryTheory
open scoped Topology

noncomputable section

/-- A vanishing-scale test for a uniform local implication. -/
lemma at_small {A : Type*} (P : ℝ → A → Prop) (Q : ℝ → ℝ → A → Prop)
    (mon : ∀ {r b c z}, b ≤ c → Q b r z → Q c r z)
    (h : ∀ (U : Ultrafilter ℕ) {r : ℕ → ℝ}, Scale U r →
      ∀ x : ℕ → A, (∀ i, P (r i) (x i)) →
      ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, Q b (r i) (x i)) :
    ∃ r b : ℝ, 0 < r ∧ 0 < b ∧ ∀ t : ℝ, 0 < t → t ≤ r → ∀ x, P t x → Q b t x := by
  classical
  by_contra! hn
  have hs (i : ℕ) := hn (1/((i:ℝ)+1)) ((i:ℝ)+1) (by positivity) (by positivity)
  choose r hpos hle x hx hq using hs
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hr : Scale U r := by
    refine ⟨Eventually.of_forall hpos,?_⟩
    exact (squeeze_zero (fun i => (hpos i).le) hle
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left (Ultrafilter.of_le _)
  obtain ⟨b,_,hb⟩ := h U hr x hx
  have ha : ∀ᶠ i in U, b ≤ ((i : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)).filter_mono
      (Ultrafilter.of_le _)
  obtain ⟨i,hi,hj⟩ := (hb.and ha).exists
  exact hq i (mon (hj.trans (le_add_of_nonneg_right zero_le_one)) hi)

/-- Exact-scale form, without a multiplicative loss. -/
lemma at_small_exact {A : Type*} (P Q : ℝ → A → Prop)
    (h : ∀ (U : Ultrafilter ℕ) {r : ℕ → ℝ}, Scale U r →
      ∀ x : ℕ → A, (∀ i, P (r i) (x i)) → ∀ᶠ i in U, Q (r i) (x i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r → ∀ x, P t x → Q t x := by
  obtain ⟨r,_,hr,_,he⟩ := at_small P (fun _ => Q) (fun _ h => h)
    (fun U _ s x hx => ⟨1,zero_lt_one,h U s x hx⟩)
  exact ⟨r,hr,he⟩

set_option maxHeartbeats 1500000 in
lemma finite_control {I D : Type} {U : Ultrafilter I} {r : I → ℝ} (s : Scale U r)
    (E : Finset D) (f : D → I → ℂ)
    (hf : ∀ z ∈ E, ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, ‖f z i‖ ≤ b * r i) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, ∀ z ∈ E, ‖f z i‖ < b * r i := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,Eventually.of_forall (by simp)⟩
  | @insert a E _ ih =>
    obtain ⟨c,hc,he⟩ := ih (fun z hz => hf z (Finset.mem_insert_of_mem hz))
    obtain ⟨b,hb,hf'⟩ := hf a (Finset.mem_insert_self _ _)
    refine ⟨b+c,add_pos hb hc,?_⟩
    filter_upwards [he,hf',s.pos] with i hi hia hp z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hia.trans_lt (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hc) hp)
    · exact (hi z hz).trans (mul_lt_mul_of_pos_right (lt_add_of_pos_left _ hb) hp)

variable {I : Type} (U : Ultrafilter I) {K B : CommRingCat.{0}}
  (κ : K ⟶ C) (X : Over (Spec K)) [IsProper X.hom]
  (j : Spec B ⟶ X.left) [IsOpenImmersion j] (E : Finset B)

def Near (e : B ⟶ C) (t : ℝ) (x : Pt κ X) : Prop :=
  ∃ a : B ⟶ C, Spec.map a ≫ j = x.left ∧ ∀ z ∈ E, ‖a z - e z‖ < t

omit [IsProper X.hom] [IsOpenImmersion j] in
set_option maxHeartbeats 1500000 in
lemma near_mono (e : B ⟶ C) : Monotone (fun t => {x | Near κ X j E e t x}) := by
  intro t u h x hx
  obtain ⟨a,ha,hb⟩ := hx
  exact ⟨a,ha,fun z hz => (hb z hz).trans_le h⟩

set_option maxHeartbeats 1500000 in
lemma near_limit (x : I → Pt κ X) (e : B ⟶ C)
    (he : Spec.map e ≫ j = (limPt U κ X x).left) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in U, Near κ X j E e t (x i) := by
  obtain ⟨_,b,_,_,_,hb,htend⟩ := coordinates U κ X x j e he
  have hf : ∀ᶠ i in U, ∀ z ∈ E, ‖b z i - e z‖ < t := by
    apply (eventually_all_finset E).mpr
    intro z _
    exact ((htend z).eventually (Metric.ball_mem_nhds _ ht)).mono fun i hi => by
      simpa only [Metric.mem_ball,dist_eq_norm] using hi
  exact (hb.and hf).mono fun i hi => ⟨b ≫ ev i,hi.1,hi.2⟩

set_option maxHeartbeats 1500000 in
lemma finite_translates {A : Type} [AddCommGroup A] (W : Set A)
    (h : ∀ {I : Type} (U : Ultrafilter I) (x : I → A),
      ∃ a : A, ∀ᶠ i in U, x i - a ∈ W) :
    ∃ F : Finset A, ∀ x : A, ∃ a ∈ F, x - a ∈ W := by
  classical
  by_contra! hn
  choose x hx using hn
  let U := Ultrafilter.of (atTop : Filter (Finset A))
  obtain ⟨a,ha⟩ := h U x
  have h' : ∀ᶠ i in U, ({a} : Finset A) ≤ i :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i,hi,hj⟩ := (ha.and h').exists
  exact hx i a (hj (Finset.mem_singleton_self a)) hi

variable (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
  (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
    f ≫ (@Add.add _ (G Z).toAdd u v) =
    @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))

include hG in
set_option maxHeartbeats 1500000 in
lemma near_cover (x : Pt κ X) (e : B ⟶ C)
    (he : Spec.map e ≫ j = x.left) {t : ℝ} (ht : 0 < t) :
    let _ := G (test κ)
    ∃ F : Finset (Pt κ X), ∀ y : Pt κ X, ∃ a ∈ F, Near κ X j E e t (y-a) := by
  let _ := G (test κ)
  apply finite_translates {z | Near κ X j E e t z}
  intro I U y
  let a := limPt U κ X y - x
  refine ⟨a,near_limit U κ X j E (fun i => y i - a) e ?_ ht⟩
  have hv : limPt U κ X (fun i => y i - a) = x := by
    have hu : limPt U κ X (fun i => y i - a) =
        limPt U κ X y - limPt U κ X (fun _ => a) :=
      map_sub (limHom U κ X G hG) y (fun _ => a)
    rw [hu,lim_const]
    exact sub_sub_cancel _ _
  rw [hv]
  exact he

end
end EIDLocalCompact

namespace EIDLocalCompact

open Filter AlgebraicGeometry CategoryTheory
open scoped Topology

noncomputable section

variable {I : Type} {U : Ultrafilter I} {r : I → ℝ} (s : Scale U r)
    {K B : CommRingCat.{0}} (κ : K ⟶ C) (X : Over (Spec K)) [IsProper X.hom]

set_option maxHeartbeats 1500000 in
lemma Scale.standard_zero (x : bounded U) (hx : x ∈ s.ideal) :
    standard U x = 0 := by
  have hs : standard U s.elem = 0 := by
    have ht : Tendsto (fun i => (r i : ℂ)) U (𝓝 0) := by
      simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp s.small
    exact tendsto_nhds_unique (st_limit U s.elem (fun i => (r i : ℂ)) rfl) ht
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
  rw [hy,map_mul,hs,zero_mul]

set_option maxHeartbeats 1500000 in
def scaleLink : test ((κ ≫ embed U) ≫ mkIdeal (R := CommRingCat.of (bounded U)) s.ideal) ⟶ test (κ ≫ embed U) :=
  link (κ ≫ embed U) ((κ ≫ embed U) ≫ mkIdeal (R := CommRingCat.of (bounded U)) s.ideal) (mkIdeal (R := CommRingCat.of (bounded U)) s.ideal) rfl

set_option maxHeartbeats 1500000 in
lemma scale_same (x y : I → Pt κ X)
    (h : scaleLink s κ ≫ realize U κ X x = scaleLink s κ ≫ realize U κ X y) :
    limPt U κ X x = limPt U κ X y := by
  let q : CommRingCat.of (bounded U ⧸ s.ideal) ⟶ C :=
    CommRingCat.ofHom (Ideal.Quotient.lift s.ideal (standard U).hom s.standard_zero)
  have hq : mkIdeal (R := CommRingCat.of (bounded U)) s.ideal ≫ q = standard U :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  let j := link ((κ ≫ embed U) ≫ mkIdeal (R := CommRingCat.of (bounded U)) s.ideal) κ q
    (by
      rw [Category.assoc,hq]
      exact CommRingCat.hom_ext (RingHom.ext fun z => std_const U (κ z)))
  have hu : j ≫ scaleLink s κ = residue U κ := by
    apply Over.OverMorphism.ext
    change Spec.map q ≫ Spec.map (mkIdeal (R := CommRingCat.of (bounded U)) s.ideal) = Spec.map (standard U)
    rw [← Spec.map_comp,hq]
  rw [limPt,limPt,← hu]
  exact (Category.assoc j (scaleLink s κ) (realize U κ X x)).trans
    ((congrArg (fun a => j ≫ a) h).trans
      (Category.assoc j (scaleLink s κ) (realize U κ X y)).symm)

variable (j : Spec B ⟶ X.left) [IsOpenImmersion j] {E : Finset B}

omit [IsOpenImmersion j] in
set_option maxHeartbeats 1500000 in
lemma lift_bounded (hE : Spanning X j E) (x : I → Pt κ X) (f : I → (B ⟶ C))
    (hf : ∀ i, Spec.map (f i) ≫ j = (x i).left)
    (hb : ∀ z ∈ E, ∃ C : ℝ, ∀ᶠ i in U, ‖f i z‖ ≤ C) :
    ∃ a : B ⟶ CommRingCat.of (bounded U),
      Spec.map a ≫ j = (realize U κ X x).left ∧ ∀ z, Tracks U (a z) (fun i => f i z) := by
  obtain ⟨w,hw,hgen⟩ := hE
  have hc (i : I) : w ≫ f i = κ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp,hw,← Category.assoc,hf]
    exact Over.w (x i)
  have ht := bounded_generators U κ w hgen f hc
    (fun z hz => (ub_mk U _).mpr (hb z hz))
  obtain ⟨a,ha,hz,_⟩ := bounded_range U κ X j w hw x f hc (Eventually.of_forall hf) ht
  exact ⟨a,ha,hz⟩

set_option maxHeartbeats 1500000 in
lemma lift_small (hE : Spanning X j E) (y : Pt κ X)
    (e : B ⟶ C) (he : Spec.map e ≫ j = y.left)
    (x : I → Pt κ X) (f : I → (B ⟶ C)) (hf : ∀ i, Spec.map (f i) ≫ j = (x i).left)
    (hc : ∀ i, ∀ z ∈ E, ‖f i z - e z‖ ≤ r i) :
    (∃ a : B ⟶ CommRingCat.of (bounded U),
      Spec.map a ≫ j = (realize U κ X x).left ∧
      (∀ z, Tracks U (a z) (fun i => f i z)) ∧
      a ≫ mkIdeal (R := CommRingCat.of (bounded U)) s.ideal = (e ≫ embed U) ≫ mkIdeal (R := CommRingCat.of (bounded U)) s.ideal) ∧
    scaleLink s κ ≫ realize U κ X x = scaleLink s κ ≫ realize U κ X (fun _ => y) ∧
    limPt U κ X x = y := by
  have hb (z) (hz : z ∈ E) : ∃ C : ℝ, ∀ᶠ i in U, ‖f i z‖ ≤ C := by
    refine ⟨1+‖e z‖,?_⟩
    filter_upwards [s.small.eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact (norm_le_norm_sub_add (f i z) (e z)).trans
      (add_le_add_left ((hc i z hz).trans hi.le) _)
  obtain ⟨a,ha,ht⟩ := lift_bounded κ X j hE x f hf hb
  have he' : Spec.map (e ≫ embed U) ≫ j = (realize U κ X (fun _ => y)).left := by
    rw [realize_const,Spec.map_comp,Category.assoc,he]
    rfl
  have hz : scaleLink s κ ≫ realize U κ X x = scaleLink s κ ≫ realize U κ X (fun _ => y) := by
    apply (affine_congr (R := CommRingCat.of (bounded U)) X s.ideal (κ ≫ embed U) j (Spanning.supported X hE) _ _ a (e ≫ embed U) ha he').mpr
    intro z h
    have ht' : Tracks U ((e ≫ embed U) z) (fun _ => e z) := rfl
    refine (s.mem_iff (track_sub U (ht z) ht')).mpr ⟨1,zero_lt_one,?_⟩
    exact Eventually.of_forall fun i => by rw [one_mul]; exact hc i z h
  have ha' := affine_restrict X (mkIdeal (R := CommRingCat.of (bounded U)) s.ideal) (κ ≫ embed U) j _ a ha
  have he'' := affine_restrict X (mkIdeal (R := CommRingCat.of (bounded U)) s.ideal) (κ ≫ embed U) j _ _ he'
  have heq : a ≫ mkIdeal (R := CommRingCat.of (bounded U)) s.ideal = (e ≫ embed U) ≫ mkIdeal (R := CommRingCat.of (bounded U)) s.ideal := by
    apply coords_ext X j
    exact ha'.trans ((congrArg asSchemeHom hz).trans he''.symm)
  exact ⟨⟨a,ha,ht,heq⟩,hz,(scale_same s κ X _ _ hz).trans (lim_const U κ X y)⟩

set_option maxHeartbeats 1500000 in
lemma recover_small (hE : Spanning X j E) (y : Pt κ X)
    (e : B ⟶ C) (he : Spec.map e ≫ j = y.left)
    (x : I → Pt κ X)
    (hs : scaleLink s κ ≫ realize U κ X x = scaleLink s κ ≫ realize U κ X (fun _ => y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in U, Near κ X j E e (C * r i) (x i) := by
  have h : limPt U κ X x = y := (scale_same s κ X _ _ hs).trans (lim_const U κ X y)
  obtain ⟨a,b,ha,_,hab,hb,_⟩ := coordinates U κ X x j e (by rw [h,he])
  have he' : Spec.map (e ≫ embed U) ≫ j = (realize U κ X (fun _ => y)).left := by
    rw [realize_const,Spec.map_comp,Category.assoc,he]
    rfl
  have hm := (affine_congr (R := CommRingCat.of (bounded U)) X s.ideal (κ ≫ embed U) j (Spanning.supported X hE) _ _ a (e ≫ embed U) ha he').mp hs
  have hw (z : B) (hz : z ∈ E) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in U, ‖b z i - e z‖ ≤ C * r i := by
    have ht : Tracks U (a z) (b z) := congrArg (fun g : B ⟶ CommRingCat.of (Ultra U) => g z) hab
    have ht' : Tracks U ((e ≫ embed U) z) (fun _ => e z) := rfl
    exact (s.mem_iff (track_sub U ht ht')).mp (hm z hz)
  obtain ⟨c,hc,hc'⟩ := finite_control s E (fun z i => b z i - e z) hw
  exact ⟨c,hc,(hb.and hc').mono fun i hi => ⟨b ≫ ev i,hi.1,hi.2⟩⟩

end
end EIDLocalCompact

namespace EIDLocalCompact

open Filter AlgebraicGeometry CategoryTheory
open scoped Topology

noncomputable section

variable {I : Type} {U : Ultrafilter I} {r : I → ℝ} (s : Scale U r)
    {K B : CommRingCat.{0}} (κ : K ⟶ C) (X : Over (Spec K)) [IsProper X.hom]
    (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
    (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
      f ≫ (@Add.add _ (G Z).toAdd u v) =
      @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))
    (j : Spec B ⟶ X.left) [IsOpenImmersion j] {E : Finset B}
    (hE : Spanning X j E) (e : B ⟶ C)
    (he : Spec.map e ≫ j = (let _ := G (test κ); (0 : Pt κ X).left))

def reduceHom :
    let _ := G (test κ)
    let _ := G (test ((κ ≫ embed U) ≫ mkIdeal (R := CommRingCat.of (bounded U)) s.ideal))
    (I → Pt κ X) →+ (test ((κ ≫ embed U) ≫ mkIdeal (R := CommRingCat.of (bounded U)) s.ideal) ⟶ X) :=
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  (pull X G hG (scaleLink s κ)).comp (familyHom U κ X G hG)

include hE he hG in
set_option maxHeartbeats 1500000 in
lemma vanishes (x : I → Pt κ X) (h : ∀ i, Near κ X j E e (r i) (x i)) :
    let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
    reduceHom s κ X G hG x = 0 ∧ limPt U κ X x = 0 := by
  classical
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  choose f hf ht using h
  obtain ⟨_,hc,hl⟩ := lift_small s κ X j hE 0 e he x f hf
    (fun i z hz => (ht i z hz).le)
  exact ⟨hc.trans (map_zero (reduceHom s κ X G hG)),hl⟩

include hE he hG in
set_option maxHeartbeats 1500000 in
lemma recover (x : I → Pt κ X)
    (h : let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
         reduceHom s κ X G hG x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in U, Near κ X j E e (C*r i) (x i) := by
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  exact recover_small s κ X j hE 0 e he x (h.trans (map_zero (reduceHom s κ X G hG)).symm)

include hE he hG in
set_option maxHeartbeats 1500000 in
lemma sub_control :
    let _ := G (test κ)
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → t ≤ r → ∀ x, Near κ X j E e t x →
      ∀ y, Near κ X j E e t y → Near κ X j E e (C*t) (x-y) := by
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  let P := fun t (z : Pt κ X × Pt κ X) =>
    Near κ X j E e t z.1 ∧ Near κ X j E e t z.2
  let Q := fun C t (z : Pt κ X × Pt κ X) => 0 < t → Near κ X j E e (C*t) (z.1-z.2)
  have hp : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      ∀ z, P t z → Q C t z := by
    apply at_small
    · intro t b c z h h' ht
      exact near_mono κ X j E e (mul_le_mul_of_nonneg_right h ht.le) (h' ht)
    · intro V ρ v f hf
      have hx := (vanishes v κ X G hG j hE e he (fun i => (f i).1) (fun i => (hf i).1)).1
      have hy := (vanishes v κ X G hG j hE e he (fun i => (f i).2) (fun i => (hf i).2)).1
      have ht : reduceHom v κ X G hG ((fun i => (f i).1) - (fun i => (f i).2)) = 0 := by
        rw [map_sub,hx,hy,sub_zero]
      obtain ⟨C,hC,hv⟩ := recover v κ X G hG j hE e he _ ht
      exact ⟨C,hC,hv.mono fun i hi _ => hi⟩
  obtain ⟨r,C,hr,hC,hh⟩ := hp
  exact ⟨r,C,hr,hC,fun t ht hl x hx y hy => hh t ht hl (x,y) ⟨hx,hy⟩ ht⟩

include hE he hG in
set_option maxHeartbeats 1500000 in
lemma tangent (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let _ := G (test κ)
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    ∀ (x : Pt κ X) (a : B ⟶ C), Spec.map a ≫ j = x.left →
    (∀ z ∈ E, ‖a z - e z‖ ≤ t) → ∃ b : B ⟶ C,
      Spec.map b ≫ j = (p • x).left ∧
      ∀ z ∈ E, |‖b z - e z‖ - (p:ℝ)*‖a z - e z‖| < ε*t := by
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  let P := fun t (d : Pt κ X × (B ⟶ C)) =>
    Spec.map d.2 ≫ j = d.1.left ∧ ∀ z ∈ E, ‖d.2 z - e z‖ ≤ t
  let Q := fun t (d : Pt κ X × (B ⟶ C)) =>
    ∃ b : B ⟶ C, Spec.map b ≫ j = (p • d.1).left ∧
      ∀ z ∈ E, |‖b z - e z‖ - (p:ℝ)*‖d.2 z - e z‖| < ε*t
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → ∀ z, P t z → Q t z := by
    apply at_small_exact
    intro V t v d hd
    let x : ℕ → Pt κ X := fun i => (d i).1
    let f : ℕ → (B ⟶ C) := fun i => (d i).2
    obtain ⟨⟨a,ha,hta,hq⟩,_,hl⟩ := lift_small v κ X j hE 0 e he x f
      (fun i => (hd i).1) (fun i => (hd i).2)
    have h₀ : limPt V κ X (p • x) = 0 := by
      have hm : limPt V κ X (p • x) = p • limPt V κ X x :=
        map_nsmul (limHom V κ X G hG) p x
      rw [hm,hl,smul_zero]
    obtain ⟨b,c,hb,_,hc,hc',_⟩ := coordinates V κ X (p • x) j e (by rw [h₀]; exact he)
    have h₁ : Spec.map (e ≫ embed V) ≫ j =
        (0 : test (κ ≫ embed V) ⟶ X).left := by
      have hm := affine_restrict X (embed V) κ j 0 e he
      exact hm.trans (congrArg asSchemeHom
        (map_zero (pull X G hG (link κ (κ ≫ embed V) (embed V) rfl))))
    have h₂ : Spec.map b ≫ j = (p • realize V κ X x).left :=
      hb.trans (congrArg asSchemeHom
        (map_nsmul (familyHom V κ X G hG) p x))
    have h₃ := affine_first_order (R := CommRingCat.of (bounded V)) X G hG v.ideal (κ ≫ embed V) j (realize V κ X x)
      _ a b p h₁ ha h₂ hq
    have h₄ : ∀ᶠ i in V, ∀ z ∈ E,
        |‖c z i - e z‖ - (p:ℝ)*‖f i z - e z‖| < ε*t i := by
      apply (eventually_all_finset E).mpr
      intro z _
      have htc : Tracks V (b z) (c z) :=
        congrArg (fun l : B ⟶ CommRingCat.of (Ultra V) => l z) hc
      have hte : Tracks V ((e ≫ embed V) z) (fun _ => e z) := rfl
      have hte' := v.square (track_sub V (track_sub V htc hte)
        (track_nsmul V p (track_sub V (hta z) hte))) (h₃ z) hε
      filter_upwards [hte'] with i hi
      have hu := (abs_norm_sub_norm_le (c z i-e z) (p • (f i z-e z))).trans_lt hi
      rw [nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hu
      exact hu
    exact (hc'.and h₄).mono fun i hi => ⟨c ≫ ev i,hi.1,hi.2⟩
  obtain ⟨δ,hδ,hq⟩ := h
  exact ⟨δ,hδ,fun t ht hδ' x a ha hb => hq t ht hδ' (x,a) ⟨ha,hb⟩⟩

end
end EIDLocalCompact
