import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part014

section
open Finset

variable {Γ F J : Type*} [AddCommGroup Γ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype J] {L : F →ₗ[ℝ] (Γ →+ ℝ)} {κ : J → Γ} {B : ℝ} {P : ℕ}

noncomputable def SqTrKernelEval (L : F →ₗ[ℝ] (Γ →+ ℝ)) (κ : J → Γ) :
    F →ₗ[ℝ] (J → ℝ) where
  toFun x j := L x (κ j)
  map_add' x y := by ext; simp
  map_smul' t x := by ext; simp

def SqTrInverse (L : F →ₗ[ℝ] (Γ →+ ℝ)) (κ : J → Γ) (B : ℝ) : Prop :=
  ∀ x, ‖x‖^2 ≤ B^2 * ∑ j, (L x (κ j))^2

lemma SqTrInverse.injective (h : SqTrInverse L κ B) :
    Function.Injective (SqTrKernelEval L κ) := by
  intro x y he
  have hh (j : J) : L (x-y) (κ j) = 0 := by
    rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero]
    exact congrFun he j
  have hz := h (x-y)
  simp only [hh, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero, mul_zero] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))

lemma SqTrInverse.solve [FiniteDimensional ℝ F] (h : SqTrInverse L κ B)
    (hd : Module.finrank ℝ F = Fintype.card J) (a : J → ℝ) :
    ∃ φ : F, (∀ j, L φ (κ j) = a j) ∧ ‖φ‖^2 ≤ B^2 * ∑ j, (a j)^2 := by
  have hd' : Module.finrank ℝ F = Module.finrank ℝ (J → ℝ) := by
    rw [Module.finrank_pi,hd]
  obtain ⟨φ,hφ⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').mp h.injective a
  have he (j : J) : L φ (κ j) = a j := congrFun hφ j
  exact ⟨φ,he, by simpa only [he] using h φ⟩

def SqTrSmall (J : Type*) [Fintype J] (P : ℕ) (B : ℝ) (φ : F) : Prop :=
  (P:ℝ)^4 * ‖φ‖^2 ≤ B^2 * (2*(P:ℝ)^2 + 2*Fintype.card J)

omit [NormedSpace ℝ F] in
lemma SqTrSmall.bound {φ : F} {D : ℝ} (h : SqTrSmall J P B φ) (hp : 0 < P)
    (hD : 0 ≤ D)
    (he : B^2 * (2*(P:ℝ)^2 + 2*Fintype.card J) ≤ (P:ℝ)^4 * D^2) : ‖φ‖ ≤ D := by
  exact (sq_le_sq₀ (norm_nonneg _) hD).mp
    (le_of_mul_le_mul_left (le_trans h he) (by positivity))

theorem SqTr_remove [FiniteDimensional ℝ F] (h : SqTrInverse L κ B)
    (hd : Module.finrank ℝ F = Fintype.card J) (hP : 2 ≤ P)
    (b : Γ →+ UnitAddCircle)
    (ht : ∀ n : J → ℤ, SqTrIntSq n ≤ (P:ℝ)^2 → ‖∑ j, n j • b (κ j)‖ ≤ 1/50) :
    ∃ (φ : F) (Y : Γ →+ UnitAddCircle), SqTrSmall J P B φ ∧ (∀ j, Y (κ j) = 0) ∧
      ∀ g, b g = Y g + (L φ g : UnitAddCircle) := by
  obtain ⟨a, ha, hc⟩ := SqTr_defect hP (fun i => b (κ i)) ht
  obtain ⟨φ,hφ,hb⟩ := h.solve hd a
  refine ⟨φ, b - SqTrMod.comp (L φ), ?_, fun j => ?_, fun g => ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg ((P:ℝ)^2))
    unfold SqTrSmall
    linarith only [hh, mul_le_mul_of_nonneg_left hc (sq_nonneg B)]
  · rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, SqTrMod_apply, hφ, ha, sub_self]
  · rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, SqTrMod_apply, sub_add_cancel]

end






section
open Finset

structure SqTrParts (Γ F : Type*) [AddCommGroup Γ] (r : ℕ) where
  Y : Γ →+ UnitAddCircle
  phi : F
  tau : ℝ
  eta : Fin r → ℝ

variable {Γ F E I J : Type*} [AddCommGroup Γ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]
    {A : E →ₗ[ℝ] (Γ →+ ℝ)} {r P H : ℕ} {v : Fin r → E} {κ : J → Γ}
    {L : F →ₗ[ℝ] (Γ →+ ℝ)} {B : ℝ} {grade : Γ →+ ℤ} {g : Γ}
    {θ : SqTgGroup Γ r →+ UnitAddCircle} {d : SqTrParts Γ F r}

structure SqTrParts.Valid (d : SqTrParts Γ F r) (θ : SqTgGroup Γ r →+ UnitAddCircle)
    (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (L : F →ₗ[ℝ] (Γ →+ ℝ))
    (grade : Γ →+ ℤ) (g : Γ) (κ : J → Γ) (P H : ℕ) (B : ℝ) : Prop where
  small : SqTrSmall J P B d.phi
  tags : ∀ j, |d.eta j| ≤ 1 / (1000*H)
  vanishes : ∀ j, d.Y (κ j) = 0
  axis : d.Y g = 0
  eq : ∀ y : SqTgGroup Γ r, θ y =
    d.Y y.1 + grade y.1 • (d.tau : UnitAddCircle) + (L d.phi y.1 : UnitAddCircle) +
      (SqTrResid A v d.eta y : UnitAddCircle)

theorem SqTr_parts [FiniteDimensional ℝ F] (hκ : SqTrInverse L κ B)
    (hd : Module.finrank ℝ F = Fintype.card J)
    (hk : ∀ j, grade (κ j) = 0) (hg : grade g = 1)
    (hP : 2 ≤ P) (hH : 1 ≤ H) (hr : r ≤ H)
    (ht : ∀ y ∈ SqTrSeeds A v κ P H, ‖θ y‖ ≤ 1/1000) :
    ∃ d : SqTrParts Γ F r, d.Valid θ A v L grade g κ P H B := by
  obtain ⟨η, b, hη, hb, he⟩ := SqTr_strip hH hr ht
  obtain ⟨φ, Y, hφ, hY, hy⟩ := SqTr_remove hκ hd hP b he
  obtain ⟨τ,hτ,_⟩ := SqTr_center (Y g)
  let Y' := Y - (zmultiplesHom UnitAddCircle (Y g)).comp grade
  have heq (x : Γ) : Y' x = Y x - grade x • Y g := rfl
  refine ⟨⟨Y', φ, τ, η⟩, hφ, hη, ?_, ?_, ?_⟩
  · intro j
    change Y' (κ j) = 0
    rw [heq,hY,hk,zero_smul,sub_zero]
  · change Y' g = 0
    rw [heq,hg,one_zsmul,sub_self]
  · intro y
    change θ y = Y' y.1 + grade y.1 • (τ:UnitAddCircle) + (L φ y.1 : UnitAddCircle) +
      (SqTrResid A v η y : UnitAddCircle)
    rw [hb,hy,heq,hτ,sub_add_cancel]

lemma SqTrParts.Valid.grade_eq (h : d.Valid θ A v L grade g κ P H B)
    (hg : grade g = 1) (hl : ∀ x, L x g = 0) :
    θ (SqTgRounded A v g) =
      (d.tau : UnitAddCircle) + (SqTrResid A v d.eta (SqTgRounded A v g) : UnitAddCircle) := by
  rw [h.eq]
  simp [SqTgRounded,hg,h.axis,hl]

lemma SqTrParts.Valid.grade_bound (h : d.Valid θ A v L grade g κ P H B)
    (hg : grade g = 1) (hl : ∀ x, L x g = 0) :
    ‖θ (SqTgRounded A v g) - (d.tau : UnitAddCircle)‖ ≤ (r:ℝ)*(1/(1000*H)/2) := by
  rw [h.grade_eq hg hl,add_sub_cancel_left]
  exact (SqTr_mod_le _).trans (SqTrResid_round h.tags _)

theorem SqTr_parts_family [FiniteDimensional ℝ F] (hκ : SqTrInverse L κ B)
    (hd : Module.finrank ℝ F = Fintype.card J)
    (hk : ∀ j, grade (κ j) = 0) (hg : grade g = 1)
    (hP : 2 ≤ P) (hH : 1 ≤ H) (hr : r ≤ H)
    (s : SqTrSpectrum (SqTgGroup Γ r) I)
    (ht : ∀ a ∈ s.law.good, ∀ y ∈ SqTrSeeds A v κ P H, ‖s.theta a y‖ ≤ 1/1000) :
    ∃ d : s.law.ι → SqTrParts Γ F r,
      ∀ a ∈ s.law.good, (d a).Valid (s.theta a) A v L grade g κ P H B := by
  classical
  have hex (a : s.law.ι) :
      ∃ d : SqTrParts Γ F r, a ∈ s.law.good → d.Valid (s.theta a) A v L grade g κ P H B := by
    by_cases ha : a ∈ s.law.good
    · obtain ⟨d,h⟩ := SqTr_parts hκ hd hk hg hP hH hr (ht a ha)
      exact ⟨d,fun _ => h⟩
    · exact ⟨⟨0,0,0,0⟩,fun h => False.elim (ha h)⟩
  exact Classical.skolem.mp hex

end





section

variable {Γ J : Type*} [AddCommGroup Γ] {κ : J → Γ} {e g : Γ}
    {s : Γ →+ ℝ} {Y : Γ →+ UnitAddCircle}

def SqTrRel (κ : J → Γ) (g : Γ) : AddSubgroup Γ :=
  AddSubgroup.closure (insert g (Set.range κ))

def SqTrMainRel (κ : J → Γ) (g e : Γ) : AddSubgroup Γ :=
  AddSubgroup.closure (insert e (insert g (Set.range κ)))

abbrev SqTrWords (κ : J → Γ) (g : Γ) := Γ ⧸ SqTrRel κ g

abbrev SqTrMain (κ : J → Γ) (g e : Γ) := Γ ⧸ SqTrMainRel κ g e

def SqTrWordMap (κ : J → Γ) (g : Γ) : Γ →+ SqTrWords κ g :=
  QuotientAddGroup.mk' _

def SqTrMainMap (κ : J → Γ) (g e : Γ) : Γ →+ SqTrMain κ g e :=
  QuotientAddGroup.mk' _

lemma SqTrRel_subset {D : Type*} [AddCommGroup D] {f : Γ →+ D}
    (hk : ∀ j, f (κ j) = 0) (hg : f g = 0) : SqTrRel κ g ≤ f.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x (rfl | ⟨j,rfl⟩)
  · exact hg
  · exact hk j

lemma SqTrDescent {D : Type*} [AddCommGroup D] {f : Γ →+ D}
    (hk : ∀ j, f (κ j) = 0) (hg : f g = 0) :
    ∃ b : SqTrWords κ g →+ D, ∀ x, b (SqTrWordMap κ g x) = f x :=
  ⟨QuotientAddGroup.lift _ f (SqTrRel_subset hk hg), fun _ => rfl⟩

lemma SqTrDescent_main (hk : ∀ j, Y (κ j) = 0) (hg : Y g = 0) (he : Y e = 0) :
    ∃ b : SqTrMain κ g e →+ UnitAddCircle, ∀ x, b (SqTrMainMap κ g e x) = Y x := by
  have hs : SqTrMainRel κ g e ≤ Y.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro x (rfl | rfl | ⟨j,rfl⟩)
    · exact he
    · exact hg
    · exact hk j
  exact ⟨QuotientAddGroup.lift _ Y hs, fun _ => rfl⟩

noncomputable def SqTrScalar (s : Γ →+ ℝ) (a : ℝ) : Γ →+ UnitAddCircle :=
  SqTrMod.comp (a • s)

lemma SqTrScalar_apply (s : Γ →+ ℝ) (a : ℝ) (x : Γ) :
    SqTrScalar s a x = (↑(a * s x) : UnitAddCircle) := rfl

theorem SqTr_split (hk : ∀ j, Y (κ j) = 0) (hg : Y g = 0)
    (hsk : ∀ j, s (κ j) = 0) (hsg : s g = 0) (hse : s e = 1) :
    ∃ (ξ : SqTrMain κ g e →+ UnitAddCircle) (a : ℝ),
      |a| = ‖Y e‖ ∧ ∀ x, Y x = ξ (SqTrMainMap κ g e x) + (↑(a * s x) : UnitAddCircle) := by
  obtain ⟨a,ha,ha'⟩ := SqTr_center (Y e)
  let Z := Y - SqTrScalar s a
  have hz (x : Γ) : Z x = Y x - (↑(a*s x) : UnitAddCircle) := rfl
  obtain ⟨ξ,he⟩ := SqTrDescent_main (κ := κ) (g := g) (e := e) (Y := Z)
    (by intro j; rw [hz,hk,hsk,mul_zero,AddCircle.coe_zero,sub_zero])
    (by rw [hz,hg,hsg,mul_zero,AddCircle.coe_zero,sub_zero])
    (by rw [hz,hse,mul_one,ha,sub_self])
  exact ⟨ξ,a,ha',fun x => by rw [he,hz,sub_add_cancel]⟩

structure SqTrGridChar (κ : J → Γ) (g : Γ) where
  b : SqTrWords κ g →+ UnitAddCircle
  err : ℝ

variable {T : ℕ} {c : SqTrGridChar κ g}

structure SqTrGridChar.Valid (c : SqTrGridChar κ g) (Y : Γ →+ UnitAddCircle)
    (s : Γ →+ ℝ) (e : Γ) (T : ℕ) : Prop where
  round : T • c.b (SqTrWordMap κ g e) = 0
  small : |c.err| ≤ 1 / (2*T)
  eq : ∀ x, Y x = c.b (SqTrWordMap κ g x) + (↑(c.err*s x) : UnitAddCircle)

theorem SqTr_scalar_round (hk : ∀ j, Y (κ j) = 0) (hg : Y g = 0)
    (hsk : ∀ j, s (κ j) = 0) (hsg : s g = 0) (hse : s e = 1)
    (ht : 0 < T) : ∃ c : SqTrGridChar κ g, c.Valid Y s e T := by
  obtain ⟨a,ha,_⟩ := SqTr_center (Y e)
  let z := round ((T:ℝ)*a)
  let d := a - (z:ℝ)/T
  have ht' : (0:ℝ) < T := Nat.cast_pos.mpr ht
  have hd : |d| ≤ 1 / (2*T) := by
    have hh := abs_sub_round ((T:ℝ)*a)
    have he : (T:ℝ)*a - z = (T:ℝ)*d := by
      unfold d
      field_simp
    change |(T:ℝ)*a - z| ≤ 1/2 at hh
    rw [he,abs_mul,abs_of_pos ht'] at hh
    rw [le_div_iff₀ (by positivity)]
    linarith only [hh]
  let Z := Y - SqTrScalar s d
  have hz (x : Γ) : Z x = Y x - (↑(d*s x) : UnitAddCircle) := rfl
  obtain ⟨b,hb⟩ := SqTrDescent (κ := κ) (g := g) (f := Z)
    (by intro j; rw [hz,hk,hsk,mul_zero,AddCircle.coe_zero,sub_zero])
    (by rw [hz,hg,hsg,mul_zero,AddCircle.coe_zero,sub_zero])
  refine ⟨⟨b,d⟩, ?_, hd, fun x => ?_⟩
  · change T • b (SqTrWordMap κ g e) = 0
    rw [hb,hz,hse,mul_one,← ha,← AddCircle.coe_sub,← AddCircle.coe_nsmul,nsmul_eq_mul]
    refine (AddCircle.coe_eq_zero_iff 1).mpr ⟨z,?_⟩
    rw [zsmul_eq_mul,mul_one]
    unfold d
    field_simp
    ring
  · change Y x = b (SqTrWordMap κ g x) + (↑(d*s x) : UnitAddCircle)
    rw [hb,hz,sub_add_cancel]

lemma SqTrGridChar.Valid.close (h : c.Valid Y s e T) (x : Γ) :
    ‖Y x - c.b (SqTrWordMap κ g x)‖ ≤ 1/(2*T) * |s x| := by
  rw [h.eq,add_sub_cancel_left]
  refine (SqTr_mod_le _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right h.small (abs_nonneg _)

end





section
open Finset

structure SqTrBounds (t d C k N P H r : ℕ) (U V D ρ ε : ℝ) : Prop where
  ball : 2 ≤ P
  axes : 1 ≤ H
  tags : r ≤ H
  pos : 0 ≤ V
  kernel : (P:ℝ)^2*U^2 + (r:ℝ)/4 ≤ V^2
  progressions : (r:ℝ)*(H:ℝ)^2 ≤ V^2
  packet : N*V ≤ (t:ℝ)^2
  test : D + 2*N*V ≤ 1/(4*ρ)
  price : SqTrPriceOK t d C k N ε

structure SqTrFamily (Γ F I : Type*) [AddCommGroup Γ] (r : ℕ) where
  sample : SqTrSpectrum (SqTgGroup Γ r) I
  part : sample.law.ι → SqTrParts Γ F r

variable {ι Γ F E J : Type*} [AddCommGroup Γ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]
    {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S R : Finset ι} {u : ι → Γ}
    {r t l d C m a h k N P H : ℕ} {n : Fin r → ι → ℤ} {v : Fin r → E} {p : SqTgParams}
    {ρ D U V B ε : ℝ} {ν : Fin m → SqTgDual E r} {Z : Finset (SqTgGroup Γ r)}
    {b : ι → ℤ} {π grade : Γ →+ ℤ} {g : Γ} {κ : J → Γ} {L : F →ₗ[ℝ] (Γ →+ ℝ)}

structure SqTrKernels (A : E →ₗ[ℝ] (Γ →+ ℝ)) (L : F →ₗ[ℝ] (Γ →+ ℝ))
    (π grade : Γ →+ ℤ) (κ : J → Γ) (U B : ℝ) : Prop where
  physical : ∀ i, π (κ i) = 0
  grade : ∀ i, grade (κ i) = 0
  upper : ∀ x, ∑ j, (A x (κ j))^2 ≤ U^2 * ‖x‖^2
  inverse : SqTrInverse L κ B
  square : Module.finrank ℝ F = Fintype.card J

structure SqTrFamily.Valid (q : SqTrFamily Γ F S r)
    (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (v : Fin r → E) (n : Fin r → ι → ℤ)
    (L : F →ₗ[ℝ] (Γ →+ ℝ)) (b : ι → ℤ) (π grade : Γ →+ ℤ) (g : Γ) (κ : J → Γ)
    (a h k N P H : ℕ) (B D ε : ℝ) (Z : Finset (SqTgGroup Γ r)) : Prop where
  accurate : q.sample.Accurate (fun i : S => SqTgRows u n i) ε (SqTrCost k N)
  support : SqTrSupport q.sample (SqTgRows u n) (SqTgAdj A v) b
    (SqTrForget r π) (SqTrForget r grade) a h D Z
  parts : ∀ i ∈ q.sample.law.good, (q.part i).Valid (q.sample.theta i) A v L grade g κ P H B

theorem SqTr_transfer [Module.Finite ℤ Γ] [IsAddTorsionFree Γ] [FiniteDimensional ℝ F]
    (hs : SqTgScaleInput p t l d C) (hi : SqTgInputs p A u R)
    (q : SqTgChosen p (SqTgSchedule p t l d C) A u R S n v)
    (hp : SqCvFiniteTests (fun i : S => SqTgRows u n i) (SqTgAdj A v) a k ρ ν) (hm : m ≤ k)
    (ha : 0 < a) (hh : 2*a ≤ h)
    (hπ : ∀ i ∈ S, π (u i) = b i) (hg : ∀ i ∈ S, grade (u i) = 1) (hg1 : grade g = 1)
    (hk : SqTrKernels A L π grade κ U B)
    (hc : SqTrBounds t d C k N P H r U V D ρ ε) (Z : Finset (SqTgGroup Γ r)) :
    ∃ f : SqTrFamily Γ F S r, f.Valid A u v n L b π grade g κ a h k N P H B D ε Z := by
  let K := SqTrSeeds A v κ P H
  have hshort : ∀ y ∈ K, SqTrShort (SqTgAdj A v) V y :=
    fun _ hy => SqTrSeeds_short hk.upper hc.pos hc.kernel hc.progressions hy
  have hcard := SqTr_quotient_card hs hi q hshort hc.packet
  have hnorm := SqTr_polar_values hs q hp ha hshort hc.packet
  obtain ⟨s,hacc,hseed,hsupp⟩ := SqTr_supported (π := SqTrForget r π)
    (grade := SqTrForget r grade) (b := b) hp hm ha hh hπ hg
    (fun _ hy => SqTrSeeds_zero_value hk.physical hy)
    (fun _ hy => SqTrSeeds_zero_value hk.grade hy)
    hshort hc.test (SqTrSeeds_zero A v κ P H) hcard hnorm hc.price Z
  obtain ⟨f,hf⟩ := SqTr_parts_family hk.inverse hk.square hk.grade hg1
    hc.ball hc.axes hc.tags s hseed
  exact ⟨⟨s,f⟩,hacc,hsupp,hf⟩

end




section
open Finset
open scoped Classical

variable {ι Γ E F J : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] {I : Type*}
    {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S T W : Finset ι} {u : ι → Γ}
    {r a h k N P H K : ℕ} {n : Fin r → ι → ℤ} {v : Fin r → E}
    {B D ε : ℝ} {Z : Finset Γ} {b : ι → ℤ} {π grade : Γ →+ ℤ} {g : Γ}
    {κ : J → Γ} {L : F →ₗ[ℝ] (Γ →+ ℝ)} {f : SqTrFamily Γ F S r}

noncomputable def SqTrTargets (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (g : Γ) (K : ℕ) (Z : Finset Γ) : Finset (SqTgGroup Γ r) :=
  ((Icc (-(K:ℤ)) K).image (fun j => j • SqTgRounded A v g)) ∪ Z.image (SqTgRounded A v)

lemma SqTrTargets_mult {j : ℤ} (hj : |j| ≤ (K:ℤ)) :
    j • SqTgRounded A v g ∈ SqTrTargets A v g K Z :=
  mem_union.mpr (.inl (mem_image.mpr ⟨j,mem_Icc.mpr (abs_le.mp hj),rfl⟩))

lemma SqTrTargets_round {z : Γ} (hz : z ∈ Z) : SqTgRounded A v z ∈ SqTrTargets A v g K Z :=
  mem_union.mpr (.inr (mem_image.mpr ⟨z,hz,rfl⟩))

def SqTrNoCharge (b : ι → ℤ) (S : Finset ι) (h : ℕ) : Prop :=
  ∀ j : ℤ, SqAmRep (SqAmCharged b) S h (0,j) → j = 0

lemma SqTr_no_charge (ht : SqAmCovers (SqAmCharged b) T W h)
    (hi : Set.InjOn b (↑T)) (hp : ∀ i ∈ T, 0 < b i)
    (hs : SqAmAdmissible (T.image b)) (hw : S ⊆ W) : SqTrNoCharge b S h :=
  fun _ => SqAm_zero_charge ht hi hp hs hw

lemma SqTr_round_short {z : Γ} {U : ℝ} (hz : ∀ x : E, (A x z)^2 ≤ U*‖x‖^2)
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hc : U + (r:ℝ)/4 ≤ D^2) :
    SqTrShort (SqTgAdj A v) D (SqTgRounded A v z) :=
  SqTgAdj_primal A v _ hU hz hD ((add_le_add le_rfl (SqTgRounded_size A v z)).trans hc)

lemma SqTr_grade_short (hbase : ∀ x : E, |A x g| ≤ ‖x‖) {j : ℤ}
    (hj : |j| ≤ (K:ℤ)) (hd : (K:ℝ)*(r+1:ℝ) ≤ D) :
    SqTrShort (SqTgAdj A v) D (j • SqTgRounded A v g) := by
  have hh : SqTrShort (SqTgAdj A v) ((r:ℝ)+1) (SqTgRounded A v g) := by
    refine SqTr_round_short (U := 1) (fun x => ?_) zero_le_one (by positivity) ?_
    · simpa only [one_mul,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbase x) 2
    · nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  apply (hh.zsmul j).mono
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : |(j:ℝ)| ≤ K) (by positivity)).trans hd

noncomputable def SqTrFamily.gradePhase (f : SqTrFamily Γ F I r) (A : E →ₗ[ℝ] (Γ →+ ℝ))
    (v : Fin r → E) (g : Γ) (i : f.sample.law.ι) : UnitAddCircle :=
  f.sample.theta i (SqTgRounded A v g)


theorem SqTrFamily.Valid.flat
    (hf : f.Valid A u v n L b π grade g κ a h k N P H B D ε (SqTrTargets A v g K Z))
    (hzero : SqTrNoCharge b S h) (hπ : π g = 0) (hg : grade g = 1)
    (hbase : ∀ x : E, |A x g| ≤ ‖x‖) (hd : (K:ℝ)*(r+1:ℝ) ≤ D) :
    ∀ j : ℤ, j ≠ 0 → |j| ≤ (K:ℤ) →
      f.sample.law.moment (fun i => j • f.gradePhase A v g i) = 0 := by
  intro j hj hJ
  have he := hf.support.moment (SqTrTargets_mult hJ) (by
    simp only [map_zsmul,SqTrForget_apply,SqTgRounded,hπ,hg,smul_zero,zsmul_eq_mul,mul_one]
    exact fun h => hj (hzero j h)) (SqTr_grade_short hbase hJ hd)
  simpa only [map_zsmul,SqTrFamily.gradePhase] using he

theorem SqTrFamily.Valid.target
    (hf : f.Valid A u v n L b π grade g κ a h k N P H B D ε (SqTrTargets A v g K Z))
    {z : Γ} (hz : z ∈ Z) (hn : ¬ SqAmRep (SqAmCharged b) S h (π z,grade z))
    (hd : SqTrShort (SqTgAdj A v) D (SqTgRounded A v z)) :
    f.sample.law.moment (fun i => f.sample.theta i (SqTgRounded A v z)) = 0 :=
  hf.support.moment (SqTrTargets_round hz) hn hd

end




section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S : Finset ι}
    {v : Fin r → E} {n : Fin r → ι → ℤ} {D X U L H : ℝ} {x : S → ℝ}

lemma SqTgWeighted_norm (hx : ∀ i, |x i| ≤ X) :
    (∑ i, (x i)^2) ≤ (S.card:ℝ)*X^2 := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) (hx i) 2)
  simpa only [sq_abs,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using h


theorem SqTgWeighted_residual (hr : SqTgResidual A u S n v D)
    (hx : ∀ i, |x i| ≤ X) :
    (∑ j, (∑ i : S, x i * SqTgResid A u n v j i)^2) ≤
      r*((S.card:ℝ)*X^2*D) := by
  have h (j : Fin r) : (∑ i : S, x i * SqTgResid A u n v j i)^2 ≤
      (S.card:ℝ)*X^2*D := by
    have hc := hr j
    rw [← SqTgEnergy_attach] at hc
    exact (sum_mul_sq_le_sq_mul_sq univ x (fun i : S => SqTgResid A u n v j i)).trans
      (mul_le_mul (SqTgWeighted_norm hx) hc (SqTgEnergy_nonneg _ _) (by positivity))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun j _ => h j)

lemma SqTgWeighted_swap (x : S → ℝ) (η : Fin r → ℝ) (δ : Fin r → ι → ℝ) :
    (∑ i : S, x i * ∑ j, η j * δ j i) =
      ∑ j, η j * ∑ i : S, x i * δ j i := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem SqTgWeighted_dot (hr : SqTgResidual A u S n v D) (hx : ∀ i, |x i| ≤ X)
    (η : Fin r → ℝ) (hη : ∀ j, |η j| ≤ H) :
    (∑ i : S, x i * ∑ j, η j * SqTgResid A u n v j i)^2 ≤
      (r:ℝ)^2*H^2*((S.card:ℝ)*X^2*D) := by
  have he : (∑ j, (η j)^2) ≤ r*H^2 := by
    simpa only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hη j) 2)
  rw [SqTgWeighted_swap]
  refine (sum_mul_sq_le_sq_mul_sq univ η
    (fun j => ∑ i : S, x i * SqTgResid A u n v j i)).trans ?_
  exact (mul_le_mul he (SqTgWeighted_residual hr hx) (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq (by ring)

lemma SqTgWeighted_sub (g : Γ) (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (x : S → ℝ)
    (v : Fin r → E) (n : Fin r → ι → ℤ) (p : SqTgDual E r) :
    SqTgAdj A v p (SqTgRounded A v g) - ∑ i : S, x i*SqTgAdj A v p (SqTgRows u n i) =
      (A p.fst g - ∑ i : S, x i*A p.fst (u i)) +
      ∑ j, p.snd j * (((SqTgRounded A v g).2 j:ℝ) - A (v j) g -
        ∑ i : S, x i * SqTgResid A u n v j i) := by
  simp only [SqTgAdj_row, mul_add, sum_add_distrib, SqTgWeighted_swap]
  rw [SqTgAdj_apply]
  simp only [mul_sub,sum_sub_distrib,SqTgRounded]
  ring



theorem SqTgWeighted_short (hr : SqTgResidual A u S n v D) (hx : ∀ i, |x i| ≤ X)
    (g : Γ) (hU : 0 ≤ U) (hg : ∀ p : E,
      (A p g - ∑ i : S, x i*A p (u i))^2 ≤ U*‖p‖^2)
    (hL : 0 ≤ L) (hsize : U+(2*((r:ℝ)/4)+2*(r*((S.card:ℝ)*X^2*D))) ≤ L^2)
    (p : SqTgDual E r) :
    |SqTgAdj A v p (SqTgRounded A v g) - ∑ i : S, x i*SqTgAdj A v p (SqTgRows u n i)|
      ≤ L*‖p‖ := by
  let δ (j : Fin r) := ((SqTgRounded A v g).2 j:ℝ) - A (v j) g
  let z (j : Fin r) := ∑ i : S, x i * SqTgResid A u n v j i
  have hz : U + SqTgEnergy univ (fun j => δ j - z j) ≤ L^2 := by
    refine le_trans (add_le_add_right ((SqTgEnergy_sub univ δ z).trans ?_) _) hsize
    exact add_le_add (mul_le_mul_of_nonneg_left (SqTgRounded_size A v g) (by norm_num))
      (mul_le_mul_of_nonneg_left (SqTgWeighted_residual hr hx) (by norm_num))
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,SqTgWeighted_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
  rw [SqTgDual_norm]
  exact SqTgCauchy_add hU (sq_nonneg _) (SqTgEnergy_nonneg _ _)
    (sum_nonneg fun _ _ => sq_nonneg _) (hg p.fst)
    ((sum_mul_sq_le_sq_mul_sq univ (fun j => p.snd j) (fun j => δ j - z j)).trans_eq
      (mul_comm _ _))

end




section
open Finset
open scoped Classical BigOperators

section

variable {J : Type*} [Fintype J]

noncomputable def SqPrSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def SqPrRand (v : J → ℝ) (g : J → Bool) : ℝ :=
  ∑ j, v j * SqPrSign (g j)

lemma SqPrSign_mean : (𝔼 b, SqPrSign b) = 0 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  norm_num [SqPrSign, Fintype.expect_eq_sum_div_card,Fintype.sum_bool]

lemma SqPrSign_sq (b : Bool) : SqPrSign b * SqPrSign b = 1 := by
  cases b <;> norm_num [SqPrSign]

lemma SqPrSign_exp (z : ℝ) :
    (𝔼 b, Real.exp (z * SqPrSign b)) ≤ Real.exp (z^2/2) := by
  have he : (𝔼 b, Real.exp (z * SqPrSign b)) = Real.cosh z := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    norm_num [SqPrSign,Real.cosh_eq, add_comm]
  exact he.le.trans (Real.cosh_le_exp_half_sq _)

variable [DecidableEq J]

lemma SqPrSign_cov (j l : J) :
    (𝔼 g : J → Bool, SqPrSign (g j) * SqPrSign (g l)) = if j = l then 1 else 0 := by
  by_cases h : j = l
  · subst l
    simp [SqPrSign_sq]
  · rw [ite_eq_right h,SqPrExpect_two h SqPrSign SqPrSign,SqPrSign_mean,zero_mul]

lemma SqPrRand_sq (v : J → ℝ) :
    (𝔼 g, (SqPrRand v g)^2) = SqPrSq v := by
  unfold SqPrRand
  simp only [pow_two,sum_mul_sum,expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (l : J) : (𝔼 g : J → Bool, v j * SqPrSign (g j) * (v l * SqPrSign (g l))) =
      (v j * v l) * (if j = l then 1 else 0) := by
    rw [← SqPrSign_cov, mul_expect]
    exact expect_congr rfl fun g _ => by ring
  simp [he, pow_two]

lemma SqPrRand_exp (v : J → ℝ) (t : ℝ) :
    (𝔼 g, Real.exp (t * SqPrRand v g)) ≤ Real.exp (t^2 * SqPrSq v / 2) := by
  have he (g : J → Bool) : Real.exp (t * SqPrRand v g) =
      ∏ j, Real.exp (t * v j * SqPrSign (g j)) := by
    simp only [SqPrRand,mul_sum,Real.exp_sum,mul_assoc]
  simp_rw [he]
  rw [SqPrExpect_pi (fun j b => Real.exp (t * v j * SqPrSign b))]
  refine (prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => (Real.exp_pos _).le)
    (fun j _ => SqPrSign_exp (t * v j))).trans ?_
  simp only [← Real.exp_sum, mul_pow, ← sum_div, ← mul_sum,SqPrSq,le_refl]

lemma SqPrRand_upper (v : J → ℝ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    SqPrProb (fun g => r ≤ SqPrRand v g) ≤ Real.exp (t^2 * SqPrSq v / 2 - t*r) := by
  have h := SqPrProb_markov (P := fun g => r ≤ SqPrRand v g)
    (fun g => Real.exp (t * SqPrRand v g)) (fun _ => (Real.exp_pos _).le)
    (r := Real.exp (t*r)) (fun _ hh => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ht))
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (h.trans (SqPrRand_exp v t))

lemma SqPrRand_lower (v : J → ℝ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    SqPrProb (fun g => SqPrRand v g ≤ -r) ≤ Real.exp (t^2 * SqPrSq v / 2 - t*r) := by
  have h := SqPrProb_markov (P := fun g => SqPrRand v g ≤ -r)
    (fun g => Real.exp (-t * SqPrRand v g)) (fun _ => (Real.exp_pos _).le)
    (r := Real.exp (t*r)) (fun g hh => Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left hh ht]))
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr
    (h.trans (by simpa only [neg_sq] using SqPrRand_exp v (-t)))

lemma SqPrRand_abs (v : J → ℝ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    SqPrProb (fun g => r < |SqPrRand v g|) ≤ 2 * Real.exp (t^2 * SqPrSq v / 2 - t*r) := by
  rw [two_mul]
  refine le_trans (SqPrProb_mono ?_) ((SqPrProb_or _ _).trans
    (add_le_add (SqPrRand_upper v ht r) (SqPrRand_lower v ht r)))
  intro g h
  rcases lt_or_ge (SqPrRand v g) 0 with hg|hg
  · rw [abs_of_neg hg] at h
    exact Or.inr (by linarith)
  · rw [abs_of_nonneg hg] at h
    exact Or.inl h.le

lemma SqPr_x_fourth (t : ℝ) :
    t^4 ≤ 24 * (Real.exp t + Real.exp (-t)) := by
  have h := Real.pow_div_factorial_le_exp |t| (abs_nonneg _) 4
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at h
    norm_num [Nat.factorial] at h
    linarith [Real.exp_pos (-t)]
  · rw [abs_of_nonpos ht] at h
    norm_num [Nat.factorial] at h
    linarith [Real.exp_pos t]

lemma SqPrRand_fourth (v : J → ℝ) :
    (𝔼 g, (SqPrRand v g)^4) ≤ 144 * (SqPrSq v)^2 := by
  rcases (SqPrSq_nonneg v).eq_or_lt with h|h
  · have hh (j : J) : v j = 0 := by nlinarith [SqPrSq_coord v j]
    simp [SqPrRand,hh,← h]
  let t := (Real.sqrt (SqPrSq v))⁻¹
  have ht : t^2 * SqPrSq v = 1 := by
    rw [show t = (Real.sqrt (SqPrSq v))⁻¹ from rfl,inv_pow,Real.sq_sqrt h.le,
      inv_mul_cancel₀ h.ne']
  have he : Real.exp (t^2 * SqPrSq v / 2) ≤ 3 := by
    rw [ht]
    exact (Real.exp_le_exp.mpr (by norm_num : (1:ℝ)/2 ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9])
  have he1 := (SqPrRand_exp v t).trans he
  have he2 := SqPrRand_exp v (-t)
  rw [neg_sq] at he2
  have h4 : t^4 * (𝔼 g, (SqPrRand v g)^4) ≤ 144 := by
    rw [mul_expect]
    refine le_trans (expect_le_expect (g := fun g => 24 * (Real.exp (t*SqPrRand v g) + Real.exp (-(t*SqPrRand v g)))) ?_) ?_
    · intro g _
      rw [← mul_pow]
      exact SqPr_x_fourth _
    · simp only [← neg_mul,← mul_expect,expect_add_distrib]
      linarith
  have ht' : (0:ℝ) < t := by unfold t; positivity
  apply le_of_mul_le_mul_left _ (pow_pos ht' 4)
  convert h4 using 1
  have hsq := congrArg (fun x : ℝ => x^2) ht
  linarith only [hsq]

end
end





section
open Finset
open scoped Classical BigOperators

section

variable {J A W : Type*} [Fintype J] [DecidableEq J]

lemma SqPrRand_loss (v : J → ℝ) (P : (J → Bool) → Prop) (hp : SqPrProb P ≤ 1/576) :
    (𝔼 g, if P g then (SqPrRand v g)^2 else 0) ≤ SqPrSq v / 2 := by
  let f (g : J → Bool) := if P g then (1:ℝ) else 0
  have he (g : J → Bool) : f g ^ 2 = f g := by unfold f; split <;> norm_num
  have hf : (𝔼 g, f g ^ 2) ≤ 1/576 := by simp_rw [he]; exact hp
  have hg (g : J → Bool) : ((SqPrRand v g)^2)^2 = (SqPrRand v g)^4 := by ring
  have hh : (𝔼 g, ((SqPrRand v g)^2)^2) ≤ 144 * (SqPrSq v)^2 := by
    simp_rw [hg]; exact SqPrRand_fourth _
  have hx := (expect_mul_sq_le_sq_mul_sq univ f (fun g => (SqPrRand v g)^2)).trans
    (mul_le_mul hf hh (expect_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  simp only [f,ite_mul,one_mul,zero_mul] at hx
  exact le_of_sq_le_sq (by linarith only [hx]) (div_nonneg (SqPrSq_nonneg _) (by norm_num))

noncomputable def SqPrTrace (G : Finset A) (V : A → J → ℝ) : ℝ :=
  ∑ a ∈ G, SqPrSq (V a)

noncomputable def SqPrSampleSq (G : Finset A) (V : A → J → ℝ) (g : J → Bool) : ℝ :=
  ∑ a ∈ G, (SqPrRand (V a) g)^2

omit [DecidableEq J] in
lemma SqPrSampleSq_nonneg (G : Finset A) (V : A → J → ℝ) (g : J → Bool) :
    0 ≤ SqPrSampleSq G V g := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq J] in
lemma SqPrTrace_nonneg (G : Finset A) (V : A → J → ℝ) :
    0 ≤ SqPrTrace G V := sum_nonneg fun _ _ => SqPrSq_nonneg _

lemma SqPrSampleSq_mean (G : Finset A) (V : A → J → ℝ) :
    (𝔼 g, SqPrSampleSq G V g) = SqPrTrace G V := by
  simp only [SqPrSampleSq,expect_sum_comm,SqPrRand_sq,SqPrTrace]

lemma SqPrSampleSq_loss (G : Finset A) (V : A → J → ℝ) (P : (J → Bool) → Prop)
    (hp : SqPrProb P ≤ 1/576) :
    (𝔼 g, if P g then SqPrSampleSq G V g else 0) ≤ SqPrTrace G V / 2 := by
  have he (g : J → Bool) : (if P g then SqPrSampleSq G V g else 0) =
      ∑ a ∈ G, if P g then (SqPrRand (V a) g)^2 else 0 := by
    by_cases h : P g <;> simp [h,SqPrSampleSq]
  simp_rw [he]
  rw [expect_sum_comm,SqPrTrace,sum_div]
  exact sum_le_sum fun a _ => SqPrRand_loss _ _ hp

variable [Fintype A]

lemma SqPrSign_choice {V : A → J → ℝ} {Y : W → J → ℝ}
    {G : Finset A} {T : Finset W} {H F K : ℝ}
    (hH : 0 < H) (hF : 0 < F) (hK : 0 < K)
    (hv : SqPrTrace univ V ≤ H/2) (hy : SqPrTrace T Y ≤ F/4)
    (hg : 4*K < SqPrTrace G V)
    (P : (J → Bool) → Prop) (hp : SqPrProb P ≤ 1/576) :
    ∃ (g : J → Bool) (a : ℝ), ¬P g ∧ 0 < a ∧ a ≤ 1 ∧
      a^2 * SqPrSampleSq G V g = K ∧
      a^2 * SqPrSampleSq univ V g ≤ H ∧ a^2 * SqPrSampleSq T Y g ≤ F := by
  let X := SqPrSampleSq G V
  let L := SqPrSampleSq univ V
  let E := SqPrSampleSq T Y
  let cost (g : J → Bool) := K * (1 + L g / H + E g / F)
  have hc : (𝔼 g, cost g) ≤ K * (1+1/2+1/4) := by
    dsimp only [cost,L,E]
    rw [← mul_expect,expect_add_distrib,expect_add_distrib,Fintype.expect_const,
      ← expect_div,← expect_div,SqPrSampleSq_mean,SqPrSampleSq_mean]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) hK.le
    · exact (div_le_iff₀ hH).mpr (by linarith)
    · exact (div_le_iff₀ hF).mpr (by linarith)
  have hex : ∃ g, ¬ P g ∧ cost g < X g := by
    by_contra! h
    have hu : ∀ g, X g ≤ (if P g then X g else 0) + cost g := by
      intro g
      split
      · have hl := SqPrSampleSq_nonneg univ V g
        have he := SqPrSampleSq_nonneg T Y g
        exact le_add_of_nonneg_right (by dsimp only [cost,L,E]; positivity)
      · rw [zero_add]
        exact h g ‹_›
    have hm := expect_le_expect (s := univ) (fun g _ => hu g)
    have hX : (𝔼 g, X g) = SqPrTrace G V := SqPrSampleSq_mean _ _
    have hb : (𝔼 g, if P g then X g else 0) ≤ SqPrTrace G V / 2 :=
      SqPrSampleSq_loss G V P hp
    rw [expect_add_distrib,hX] at hm
    linarith
  obtain ⟨g,hg',hg''⟩ := hex
  have hL : 0 ≤ L g / H := div_nonneg (SqPrSampleSq_nonneg _ _ _) hH.le
  have hE : 0 ≤ E g / F := div_nonneg (SqPrSampleSq_nonneg _ _ _) hF.le
  dsimp only [cost] at hg''
  have hkg : K < X g := (le_mul_of_one_le_right hK.le (by linarith)).trans_lt hg''
  have hx := hK.trans hkg
  let a := Real.sqrt (K / X g)
  have ha : a^2 = K / X g := Real.sq_sqrt (by positivity)
  have hap : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hau : a ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hx).mpr hkg.le)
  refine ⟨g,a,hg',hap,hau,?_,?_,?_⟩
  · rw [ha]
    exact div_mul_cancel₀ _ hx.ne'
  · change a^2 * L g ≤ H
    rw [ha,div_mul_eq_mul_div,div_le_iff₀ hx, mul_comm H]
    rw [← div_le_iff₀ hH, mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hK.le) hg''.le
  · change a^2 * E g ≤ F
    rw [ha,div_mul_eq_mul_div,div_le_iff₀ hx, mul_comm F]
    rw [← div_le_iff₀ hF, mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hK.le) hg''.le

lemma SqPrSign_bad {V : A → J → ℝ} {G : Finset A} {u t B : ℝ} (ht : 0 ≤ t)
    (hV : ∀ a ∈ G, SqPrSq (V a) ≤ B)
    (htail : Fintype.card A * (2 * Real.exp (t^2 * B / 2 - t*u)) ≤ 1/576) :
    SqPrProb (fun g => ∃ a ∈ G, u < |SqPrRand (V a) g|) ≤ 1/576 := by
  refine le_trans (SqPrProb_union_le G (fun a g => u < |SqPrRand (V a) g|)
    (r := 2 * Real.exp (t^2 * B / 2 - t*u)) (fun _ h => h) ?_) ?_
  · intro a ha
    refine (SqPrRand_abs _ ht _).trans ?_
    have h := hV a ha
    gcongr
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
      (by positivity)).trans htail

end
end





section
open Finset
open scoped Classical BigOperators

section

variable {J A W D B : Type*} [Fintype J]

noncomputable def SqPrUnit (x : J → ℝ) : J → ℝ :=
  fun j => (Real.sqrt (SqPrSq x))⁻¹ * x j

noncomputable def SqPrRemove (x e : J → ℝ) : J → ℝ :=
  fun j => x j - SqPrDot x e * e j

noncomputable def SqPrElim (V : A → J → ℝ) (e : J → ℝ) : A → J → ℝ :=
  fun a => SqPrRemove (V a) e

lemma SqPrUnit_sq (x : J → ℝ) : SqPrSq (SqPrUnit x) ≤ 1 := by
  unfold SqPrUnit
  rw [SqPrSq_scale,inv_pow,Real.sq_sqrt (SqPrSq_nonneg x)]
  rcases eq_or_ne (SqPrSq x) 0 with h|h
  · simp [h]
  · exact (inv_mul_cancel₀ h).le

lemma SqPrRemove_self (x : J → ℝ) : SqPrRemove x (SqPrUnit x) = 0 := by
  rcases (SqPrSq_nonneg x).eq_or_lt with h|h
  · have hh (j : J) : x j = 0 := by nlinarith [SqPrSq_coord x j]
    ext j
    simp [SqPrRemove,SqPrUnit,hh]
  ext j
  rw [SqPrRemove,SqPrDot_comm]
  unfold SqPrUnit
  rw [SqPrDot_scale,SqPrDot_self]
  have hs : (Real.sqrt (SqPrSq x))^2 = SqPrSq x := Real.sq_sqrt h.le
  have hp := Real.sqrt_pos.mpr h
  simp only [Pi.zero_apply]
  field_simp
  rw [hs]
  ring

lemma SqPrRemove_zero (e : J → ℝ) : SqPrRemove 0 e = 0 := by
  ext j
  simp [SqPrRemove,SqPrDot]

lemma SqPrRemove_pythagoras (x e : J → ℝ) :
    SqPrSq (SqPrRemove x e) =
      SqPrSq x - 2*SqPrDot x e*SqPrDot x e + SqPrDot x e ^ 2 * SqPrSq e := by
  let t := SqPrDot x e
  have hm : t = ∑ j, x j * e j := rfl
  change (∑ j, (x j - t * e j)^2) = SqPrSq x - 2*t*t + t^2 * SqPrSq e
  rw [show 2*t*t = 2*t*(∑ j, x j * e j) from congrArg (fun z => 2*t*z) hm]
  simp only [SqPrSq,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma SqPrRemove_contract (x : J → ℝ) {e : J → ℝ} (he : SqPrSq e ≤ 1) :
    SqPrSq (SqPrRemove x e) + (SqPrDot x e)^2 ≤ SqPrSq x := by
  rw [SqPrRemove_pythagoras]
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (SqPrDot x e))]

lemma SqPrElim_contract (V : A → J → ℝ) {e : J → ℝ} (he : SqPrSq e ≤ 1) (a : A) :
    SqPrSq (SqPrElim V e a) ≤ SqPrSq (V a) :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (SqPrRemove_contract _ he)

lemma SqPrElim_trace (G : Finset A) (V : A → J → ℝ) {e : J → ℝ} (he : SqPrSq e ≤ 1) :
    SqPrTrace G (SqPrElim V e) ≤ SqPrTrace G V :=
  sum_le_sum fun a _ => SqPrElim_contract V he a

lemma SqPrElim_dot (V : A → J → ℝ) {e : J → ℝ} (he : SqPrSq e ≤ 1) (a : A) :
    (SqPrDot (V a) e)^2 ≤ SqPrSq (V a) :=
  (SqPrDot_cs _ _).trans (mul_le_of_le_one_right (SqPrSq_nonneg _) he)

lemma SqPrRemove_add (x y e : J → ℝ) :
    SqPrRemove (fun j => x j + y j) e =
      fun j => SqPrRemove x e j + SqPrRemove y e j := by
  ext j
  simp only [SqPrRemove,SqPrDot,add_mul,sum_add_distrib]
  ring

lemma SqPrRemove_scale (x e : J → ℝ) (r : ℝ) :
    SqPrRemove (fun j => r*x j) e = fun j => r*SqPrRemove x e j := by
  ext j
  simp only [SqPrRemove,SqPrDot_scale]
  ring

lemma SqPrRemove_sum (S : Finset A) (V : A → J → ℝ) (e : J → ℝ) :
    SqPrRemove (fun j => ∑ a ∈ S, V a j) e = fun j => ∑ a ∈ S, SqPrElim V e a j := by
  ext j
  simp only [SqPrElim,SqPrRemove,SqPrDot,sum_mul, sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset J)) (t := S)]

lemma SqPrRemove_lin (S : Finset A) (V : A → J → ℝ) (e : J → ℝ) (u : A → ℝ) :
    SqPrRemove (fun j => ∑ a ∈ S, u a * V a j) e =
      fun j => ∑ a ∈ S, u a * SqPrElim V e a j := by
  rw [SqPrRemove_sum S (fun a j => u a * V a j)]
  simp only [SqPrElim,SqPrRemove_scale]

noncomputable def SqPrAdj (G : Finset A) (V : A → J → ℝ) (v : A → ℝ) : J → ℝ :=
  fun j => ∑ a ∈ G, v a * V a j

lemma SqPrAdj_step (G : Finset A) (V : A → J → ℝ) (v : A → ℝ) :
    SqPrAdj G (SqPrElim V (SqPrUnit (SqPrAdj G V v))) v = 0 := by
  unfold SqPrAdj
  rw [← SqPrRemove_lin]
  exact SqPrRemove_self _

lemma SqPrAdj_preserve {G : Finset A} {V : A → J → ℝ} {v : A → ℝ}
    (h : SqPrAdj G V v = 0) (e : J → ℝ) : SqPrAdj G (SqPrElim V e) v = 0 := by
  unfold SqPrAdj at h ⊢
  rw [← SqPrRemove_lin,h,SqPrRemove_zero]

lemma SqPrAdj_orthogonal {G : Finset A} {V : A → J → ℝ} {v : A → ℝ}
    (h : SqPrAdj G V v = 0) (g : J → Bool) (a : ℝ) :
    ∑ i ∈ G, v i * (a * SqPrRand (V i) g) = 0 := by
  simp only [SqPrRand,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have he : ∑ i ∈ G, v i * V i j = 0 := congrFun h j
  calc
    _ = a * (∑ i ∈ G, v i * V i j) * SqPrSign (g j) := by
      simp only [mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [he]; ring

end
end





section
open Finset
open scoped Classical

section

variable {A J D W B : Type*} [Fintype J]

def SqPrPeel (V U : A → J → ℝ) (n : ℕ) : Prop :=
  (∀ a, SqPrSq (U a) ≤ SqPrSq (V a)) ∧
  ∃ (e : Fin n → J → ℝ) (u : Fin n → A → ℝ),
    (∀ k, SqPrSq (e k) ≤ 1) ∧ (∀ k a, (u k a)^2 ≤ SqPrSq (V a)) ∧
    ∀ a j, V a j = U a j + ∑ k, e k j * u k a

lemma SqPrPeel_init (V : A → J → ℝ) : SqPrPeel V V 0 := by
  refine ⟨fun _ => le_rfl, (fun _ _ => 0), (fun _ _ => 0), Fin.elim0, Fin.elim0, ?_⟩
  simp

lemma SqPrPeel_trace {V U : A → J → ℝ} {n : ℕ} (h : SqPrPeel V U n) (S : Finset A) :
    SqPrTrace S U ≤ SqPrTrace S V := sum_le_sum fun a _ => h.1 a

lemma SqPrPeel_step {V U : A → J → ℝ} {n : ℕ} (h : SqPrPeel V U n)
    {e : J → ℝ} (he : SqPrSq e ≤ 1) : SqPrPeel V (SqPrElim U e) (n+1) := by
  obtain ⟨hc,es,us,h1,h2,h3⟩ := h
  refine ⟨fun a => (SqPrElim_contract U he a).trans (hc a),Fin.cons e es,
    Fin.cons (fun a => SqPrDot (U a) e) us,?_,?_,?_⟩
  · intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa only [Fin.cons_zero]
    · simpa only [Fin.cons_succ] using h1 j
  · intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero]
      exact fun a => (SqPrElim_dot U he a).trans (hc a)
    · simpa only [Fin.cons_succ] using h2 j
  · intro a j
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,SqPrElim,SqPrRemove]
    rw [h3]
    ring

variable [Fintype D]

noncomputable def SqPrRows (i : W → D → A) (c : W → D → ℝ) (s : ℝ)
    (V : A → J → ℝ) : W → J → ℝ :=
  fun w j => s * SqPrEval (i w) (c w) (fun a => V a j)

lemma SqPrRows_elim (i : W → D → A) (c : W → D → ℝ) (s : ℝ)
    (V : A → J → ℝ) (e : J → ℝ) :
    SqPrRows i c s (SqPrElim V e) = SqPrElim (SqPrRows i c s V) e := by
  funext w
  unfold SqPrRows SqPrElim SqPrEval
  rw [SqPrRemove_scale, SqPrRemove_lin univ (fun z => V (i w z))]
  rfl

lemma SqPrRows_rand (i : W → D → A) (c : W → D → ℝ) (s : ℝ)
    (V : A → J → ℝ) (g : J → Bool) (a : ℝ) (w : W) :
    s * SqPrEval (i w) (c w) (fun l => a * SqPrRand (V l) g) =
      a * SqPrRand (SqPrRows i c s V w) g := by
  simp only [SqPrRand,SqPrRows,SqPrEval,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [Fintype B]

noncomputable def SqPrOffset (O : W → B → ℝ) (v : B → ℝ) (w : W) : ℝ :=
  ∑ b, O w b * v b

noncomputable def SqPrWith (i : W → D → A) (c : W → D → ℝ) (s : ℝ)
    (O : W → B → ℝ) (V : A → J → ℝ) (P : B → J → ℝ) : W → J → ℝ :=
  fun w j => SqPrRows i c s V w j + SqPrOffset O (fun b => P b j) w

lemma SqPrWith_elim (i : W → D → A) (c : W → D → ℝ) (s : ℝ)
    (O : W → B → ℝ) (V : A → J → ℝ) (P : B → J → ℝ) (e : J → ℝ) :
    SqPrWith i c s O (SqPrElim V e) (SqPrElim P e) = SqPrElim (SqPrWith i c s O V P) e := by
  funext w
  unfold SqPrWith SqPrOffset
  rw [SqPrRows_elim]
  change (fun j => SqPrElim (SqPrRows i c s V) e w j +
      ∑ b, O w b * SqPrElim P e b j) = SqPrRemove _ e
  rw [SqPrRemove_add,SqPrRemove_lin]
  rfl

lemma SqPr_eliminate_aux (i : W → D → A) (c : W → D → ℝ) (s : ℝ)
    (O : W → B → ℝ) (V : A → J → ℝ) (P : B → J → ℝ) (T : Finset W)
    (S : Finset B) :
    ∃ U Q, SqPrPeel V U S.card ∧ (∀ b ∈ S, Q b = 0) ∧
      SqPrTrace T (SqPrWith i c s O U Q) ≤ SqPrTrace T (SqPrWith i c s O V P) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨V,P,SqPrPeel_init V,by simp,le_rfl⟩
  | @insert b S hb ih =>
    obtain ⟨U,Q,hU,hQ,ht⟩ := ih
    let e := SqPrUnit (Q b)
    have he : SqPrSq e ≤ 1 := SqPrUnit_sq _
    rw [card_insert_of_notMem hb]
    refine ⟨SqPrElim U e,SqPrElim Q e,SqPrPeel_step hU he,?_,?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact SqPrRemove_self _
      · rw [SqPrElim,hQ _ hl,SqPrRemove_zero]
    · rw [SqPrWith_elim]
      exact (SqPrElim_trace T _ he).trans ht



theorem SqPr_eliminate (i : W → D → A) (c : W → D → ℝ) (s : ℝ)
    (O : W → B → ℝ) (V : A → J → ℝ) (P : B → J → ℝ) (T : Finset W) :
    ∃ U, SqPrPeel V U (Fintype.card B) ∧
      SqPrTrace T (SqPrRows i c s U) ≤ SqPrTrace T (SqPrWith i c s O V P) := by
  obtain ⟨U,Q,hU,hQ,ht⟩ := SqPr_eliminate_aux i c s O V P T univ
  have he : SqPrWith i c s O U Q = SqPrRows i c s U := by
    funext w j
    simp [SqPrWith,SqPrOffset,hQ]
  rw [he] at ht
  exact ⟨U,by simpa only [card_univ] using hU,ht⟩

end
end





section
open Finset
open scoped Classical

section

variable {A J D W : Type*}

lemma SqPrGram_insert {G : Finset A} {l : ℕ} {v : Fin l → A → ℝ} {K : ℝ}
    (hv : SqPrGram G v K) {x : A → ℝ} (hx : ∑ a ∈ G, x a ^ 2 = K)
    (ho : ∀ j, ∑ a ∈ G, v j a * x a = 0) :
    SqPrGram G (Fin.cons x v : Fin (l+1) → A → ℝ) K := by
  intro u
  let y (a : A) := ∑ j : Fin l, u j.succ * v j a
  have he : ∑ a ∈ G, y a * x a = 0 := by
    simp only [y,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,ho,mul_zero,sum_const_zero]
  have h := hv (fun j => u j.succ)
  have he' : (∑ a ∈ G, (u 0 * x a + y a)^2) =
      (u 0)^2 * K + ∑ a ∈ G, y a^2 := by
    calc
      _ = ∑ a ∈ G, ((u 0)^2 * (x a)^2 + (2*u 0)*(y a*x a) + y a^2) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,he,hx]; ring
  simp only [Fin.sum_univ_succ (n := l),Fin.cons_zero,Fin.cons_succ,SqPrSq]
  change K * ((u 0)^2 + SqPrSq (fun j : Fin l => u j.succ)) ≤
    ∑ a ∈ G, (u 0 * x a + y a)^2
  rw [he',mul_add,mul_comm K]
  exact add_le_add le_rfl h

variable [Fintype A] [Fintype J] [DecidableEq J] [Fintype D]



def SqPrSignBudget (d : ℕ) (s r K H t B : ℝ) : Prop :=
  0 < s ∧ 0 < r ∧ 0 < H ∧ 0 < K ∧ 0 ≤ t ∧
  d * (2 * Real.exp (t^2 * B / 2 - t*(r/s))) ≤ 1/576

def SqPrPivot (i : W → D → A) (c : W → D → ℝ) (s r K H : ℝ)
    (G : Finset A) (T : Finset W) (x : A → ℝ) : Prop :=
  (∑ a ∈ G, x a^2) = K ∧ SqPrSq x ≤ H ∧ (∀ a ∈ G, |s*x a| ≤ r) ∧
    ∑ w ∈ T, (s * SqPrEval (i w) (c w) x)^2 ≤ 10*T.card

theorem SqPr_pivot {i : W → D → A} {c : W → D → ℝ}
    {s r K H t B : ℝ} (hb : SqPrSignBudget (Fintype.card A) s r K H t B)
    {G : Finset A} {T : Finset W} (hne : T.Nonempty)
    {V : A → J → ℝ} (hV : ∀ a ∈ G, SqPrSq (V a) ≤ B)
    (hv : SqPrTrace univ V ≤ H/2) (hy : SqPrTrace T (SqPrRows i c s V) ≤ 2*T.card)
    (hg : 4*K < SqPrTrace G V) :
    ∃ x, SqPrPivot i c s r K H G T x ∧
      ∀ v, SqPrAdj G V v = 0 → ∑ a ∈ G, v a * x a = 0 := by
  obtain ⟨hs,hr,hH,hK,ht,hb⟩ := hb
  have htail := SqPrSign_bad ht hV hb
  have hn : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr hne
  obtain ⟨g,a,hg',ha,ha',h1,h2,h3⟩ := SqPrSign_choice hH (F := 10*T.card) (by positivity)
    hK hv (hy.trans (by linarith)) hg _ htail
  let x (b : A) := a * SqPrRand (V b) g
  refine ⟨x, ⟨?_,?_,?_,?_⟩,fun v ho => SqPrAdj_orthogonal ho g a⟩
  · simp only [x,mul_pow,← mul_sum]
    exact h1
  · rw [show x = (fun b => a * SqPrRand (V b) g) from rfl,SqPrSq_scale]
    exact h2
  · intro l hl
    have hu : |SqPrRand (V l) g| ≤ r/s := le_of_not_gt (fun h => hg' ⟨l,hl,h⟩)
    rw [show x l = a * SqPrRand (V l) g from rfl,abs_mul,abs_mul,
      abs_of_pos hs,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ha') hs.le).trans
      ((le_div_iff₀' hs).mp hu)
  · simp only [x,SqPrRows_rand,mul_pow,← mul_sum]
    exact h3

omit [DecidableEq J] in
lemma SqPrPivots_impossible {i : W → D → A} {c : W → D → ℝ}
    {s r K H : ℝ} {n L : ℕ} (hU : SqPrU i c s r K H n L)
    {G : Finset A} {T : Finset W} (hn : n ≤ T.card)
    {v : Fin L → A → ℝ} (hv : SqPrGram G v K)
    (hp : ∀ j, SqPrPivot i c s r K H G T (v j)) : False :=
  hU T hn G v hv (fun a ha j => (hp j).2.2.1 a ha)
    (fun j => (hp j).2.1) (fun j => (hp j).2.2.2)

end
end





section
open Finset
open scoped Classical

section

variable {A J D W Z : Type*} [Fintype A] [Fintype J] [DecidableEq J] [Fintype D]

def SqPrStage (i : W → D → A) (c : W → D → ℝ) (s r K H : ℝ)
    (G : Finset A) (T : Finset W) (V : A → J → ℝ) (m l : ℕ) : Prop :=
  ∃ (U : A → J → ℝ) (v : Fin l → A → ℝ), SqPrPeel V U (m+l) ∧
    SqPrTrace T (SqPrRows i c s U) ≤ 2*T.card ∧
    SqPrGram G v K ∧ (∀ j, SqPrPivot i c s r K H G T (v j)) ∧
    ∀ j, SqPrAdj G U (v j) = 0

omit [DecidableEq J] in
lemma SqPrStage_zero {i : W → D → A} {c : W → D → ℝ}
    {s : ℝ} (r K H : ℝ) (G : Finset A) {T : Finset W}
    {V U : A → J → ℝ} {m : ℕ} (h : SqPrPeel V U m)
    (hy : SqPrTrace T (SqPrRows i c s U) ≤ 2*T.card) :
    SqPrStage i c s r K H G T V m 0 := by
  refine ⟨U,fun _ _ => 0,h,hy,?_,Fin.elim0,Fin.elim0⟩
  intro u
  simp [SqPrSq]

lemma SqPrStage_succ {i : W → D → A} {c : W → D → ℝ}
    {s r K H t B : ℝ} (hb : SqPrSignBudget (Fintype.card A) s r K H t B)
    {G : Finset A} {T : Finset W} (hne : T.Nonempty)
    {V : A → J → ℝ} (hV : ∀ a ∈ G, SqPrSq (V a) ≤ B)
    (hv : SqPrTrace univ V ≤ H/2) {m l : ℕ}
    (hbad : ∀ U, SqPrPeel V U (m+l) → 4*K < SqPrTrace G U)
    (hst : SqPrStage i c s r K H G T V m l) :
    SqPrStage i c s r K H G T V m (l+1) := by
  obtain ⟨U,v,hU,hy,hgram,hp,ho⟩ := hst
  obtain ⟨x,hx,horth⟩ := SqPr_pivot hb hne
    (fun a ha => (hU.1 a).trans (hV a ha)) ((SqPrPeel_trace hU univ).trans hv)
    hy (hbad U hU)
  let e := SqPrUnit (SqPrAdj G U x)
  have he : SqPrSq e ≤ 1 := SqPrUnit_sq _
  refine ⟨SqPrElim U e,Fin.cons x v,SqPrPeel_step hU he,?_,
    SqPrGram_insert hgram hx.1 (fun j => horth _ (ho j)),?_,?_⟩
  · rw [SqPrRows_elim]
    exact (SqPrElim_trace T _ he).trans hy
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa only [Fin.cons_zero]
    · simpa only [Fin.cons_succ] using hp k
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Fin.cons_zero]
      exact SqPrAdj_step _ _ _
    · rw [Fin.cons_succ]
      exact SqPrAdj_preserve (ho k) _



theorem SqPr_low_trace {i : W → D → A} {c : W → D → ℝ}
    {s r K H t B : ℝ} (hb : SqPrSignBudget (Fintype.card A) s r K H t B)
    {n L : ℕ} (hu : SqPrU i c s r K H n L)
    {G : Finset A} {T : Finset W} (hne : T.Nonempty) (hn : n ≤ T.card)
    {V : A → J → ℝ} (hV : ∀ a ∈ G, SqPrSq (V a) ≤ B)
    (hv : SqPrTrace univ V ≤ H/2) {m : ℕ} {Y : A → J → ℝ}
    (hY : SqPrPeel V Y m) (hy : SqPrTrace T (SqPrRows i c s Y) ≤ 2*T.card) :
    ∃ (l : ℕ) (U : A → J → ℝ), l ≤ m+L ∧ SqPrPeel V U l ∧ SqPrTrace G U ≤ 4*K := by
  by_contra! h
  have aux : ∀ l ≤ L, SqPrStage i c s r K H G T V m l := by
    intro l
    induction l with
    | zero => exact fun _ => SqPrStage_zero _ _ _ _ hY hy
    | succ l ih =>
      intro hl
      exact SqPrStage_succ hb hne hV hv
        (fun U hU => h (m+l) U (by omega) hU) (ih (by omega))
  obtain ⟨_,v,_,_,hg,hp,_⟩ := aux L le_rfl
  exact SqPrPivots_impossible hu hn hg hp

variable [Fintype Z]

theorem SqPr_offset_trace {i : W → D → A} {c : W → D → ℝ}
    {s r K H t B : ℝ} (hb : SqPrSignBudget (Fintype.card A) s r K H t B)
    {n L : ℕ} (hu : SqPrU i c s r K H n L)
    {G : Finset A} {T : Finset W} (hne : T.Nonempty) (hn : n ≤ T.card)
    {V : A → J → ℝ} (hV : ∀ a ∈ G, SqPrSq (V a) ≤ B)
    (hv : SqPrTrace univ V ≤ H/2) {O : W → Z → ℝ} {P : Z → J → ℝ}
    (hy : SqPrTrace T (SqPrWith i c s O V P) ≤ 2*T.card) :
    ∃ (l : ℕ) (U : A → J → ℝ), l ≤ Fintype.card Z+L ∧ SqPrPeel V U l ∧
      SqPrTrace G U ≤ 4*K := by
  obtain ⟨Y,hY,hey⟩ := SqPr_eliminate i c s O V P T
  exact SqPr_low_trace hb hu hne hn hV hv hY (hey.trans hy)

end
end





section
open Finset
open scoped Classical

section

variable {J A D W Z : Type*} [Fintype J]

def SqPrDistribution (p : J → ℝ) : Prop := (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

noncomputable def SqPrWeighted (p : J → ℝ) (v : J → A → ℝ) : A → J → ℝ :=
  fun a j => Real.sqrt (p j) * v j a

noncomputable def SqPrSubSq (G : Finset A) (v : A → ℝ) : ℝ := ∑ a ∈ G, v a ^ 2

lemma SqPrSubSq_nonneg (G : Finset A) (v : A → ℝ) : 0 ≤ SqPrSubSq G v :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma SqPr_weighted_sum {p : J → ℝ} (hp : SqPrDistribution p) (S : Finset A)
    (v : J → A → ℝ) :
    SqPrTrace S (SqPrWeighted p v) = ∑ j, p j * SqPrSubSq S (v j) := by
  simp only [SqPrTrace,SqPrWeighted,SqPrSq,SqPrSubSq,mul_pow,Real.sq_sqrt (hp.1 _),mul_sum]
  exact sum_comm

lemma SqPr_weighted_cap {p : J → ℝ} (hp : SqPrDistribution p) {S : Finset A}
    {v : J → A → ℝ} {M : ℝ} (hv : ∀ j, SqPrSubSq S (v j) ≤ M) :
    SqPrTrace S (SqPrWeighted p v) ≤ M := by
  rw [SqPr_weighted_sum hp]
  exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j) (hp.1 j))).trans
    (by rw [← sum_mul,hp.2,one_mul])

variable [Fintype D] [Fintype Z]

noncomputable def SqPrTestEval (i : W → D → A) (c : W → D → ℝ) (s : ℝ)
    (O : W → Z → ℝ) (v : A → ℝ) (b : Z → ℝ) (w : W) : ℝ :=
  s * SqPrEval (i w) (c w) v + SqPrOffset O b w

omit [Fintype J] in
lemma SqPr_weighted_eval (i : W → D → A) (c : W → D → ℝ) (s : ℝ)
    (O : W → Z → ℝ) (p : J → ℝ) (v : J → A → ℝ) (b : J → Z → ℝ) :
    SqPrWith i c s O (SqPrWeighted p v) (SqPrWeighted p b) =
      SqPrWeighted p (fun j => SqPrTestEval i c s O (v j) (b j)) := by
  funext w j
  simp only [SqPrWith,SqPrRows,SqPrWeighted,SqPrEval_scale,SqPrOffset,SqPrTestEval]
  simp_rw [mul_left_comm (O w _) (Real.sqrt (p j))]
  rw [← mul_sum]
  ring

variable [Fintype A]

lemma SqPr_cut_rows {V : A → J → ℝ} {B M : ℝ} (hV : SqPrTrace univ V ≤ M) :
    ∃ G : Finset A, ((univ \ G).card:ℝ) * B ≤ M ∧ ∀ a ∈ G, SqPrSq (V a) ≤ B := by
  let G := univ.filter fun a => SqPrSq (V a) ≤ B
  refine ⟨G,?_,fun a ha => (mem_filter.mp ha).2⟩
  have he (a : A) (ha : a ∈ univ \ G) : B ≤ SqPrSq (V a) :=
    le_of_not_ge (fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact (SqPr_lower he).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => SqPrSq_nonneg _)).trans hV)

noncomputable def SqPrLinear {l : ℕ} (u : Fin l → A → ℝ) (b : Fin l → ℝ) (a : A) : ℝ :=
  ∑ k, b k * u k a

noncomputable def SqPrError {l : ℕ} (G : Finset A) (v : A → ℝ)
    (u : Fin l → A → ℝ) (b : Fin l → ℝ) : ℝ :=
  SqPrSubSq G (fun a => v a - SqPrLinear u b a)

omit [Fintype A] in
lemma SqPrError_nonneg {l : ℕ} (G : Finset A) (v : A → ℝ)
    (u : Fin l → A → ℝ) (b : Fin l → ℝ) : 0 ≤ SqPrError G v u b :=
  SqPrSubSq_nonneg _ _

omit [Fintype A] in
lemma SqPr_unweight {p : J → ℝ} (hp : SqPrDistribution p)
    {v : J → A → ℝ} {V : A → J → ℝ} {l : ℕ} (G : Finset A) (e : Fin l → J → ℝ)
    (u : Fin l → A → ℝ) (he : ∀ k, SqPrSq (e k) ≤ 1)
    (hv : ∀ a j, SqPrWeighted p v a j = V a j + ∑ k, e k j * u k a) :
    ∃ b : J → Fin l → ℝ,
      (∑ j, p j * SqPrSq (b j)) ≤ l ∧
      (∑ j, p j * SqPrError G (v j) u (b j)) ≤ SqPrTrace G V := by
  let b (j : J) (k : Fin l) := e k j / Real.sqrt (p j)
  refine ⟨b,?_,?_⟩
  · have hb (j : J) (k : Fin l) : p j * (b j k)^2 ≤ (e k j)^2 := by
      rcases (hp.1 j).eq_or_lt with h|h
      · rw [← h,zero_mul]
        exact sq_nonneg _
      · dsimp [b]
        rw [div_pow,Real.sq_sqrt h.le,mul_div_cancel₀ _ h.ne']
    simp only [SqPrSq,mul_sum]
    rw [sum_comm]
    have hu (k : Fin l) : ∑ j, p j * (b j k)^2 ≤ 1 :=
      (sum_le_sum fun j _ => hb j k).trans (he k)
    simpa only [card_univ,Fintype.card_fin,mul_one] using (SqPr_upper (T := univ) fun k _ => hu k)
  · simp only [SqPrError,SqPrSubSq,mul_sum,SqPrTrace,SqPrSq]
    rw [sum_comm]
    refine sum_le_sum fun a _ => sum_le_sum fun j _ => ?_
    rcases (hp.1 j).eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact sq_nonneg _
    · have hq : Real.sqrt (p j) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      have hl : Real.sqrt (p j) * SqPrLinear u (b j) a = ∑ k, e k j * u k a := by
        rw [SqPrLinear,mul_sum]
        exact sum_congr rfl fun k _ => by
          dsimp only [b]
          rw [← mul_assoc,mul_div_cancel₀ _ hq]
      have hv' : Real.sqrt (p j) * v j a = _ := hv a j
      have hd : Real.sqrt (p j) * (v j a - SqPrLinear u (b j) a) = V a j := by
        rw [mul_sub,hv',hl,add_sub_cancel_right]
      have hs := congrArg (fun x : ℝ => x^2) hd
      simp only [mul_pow,Real.sq_sqrt h.le] at hs
      exact hs.le

end
end





section
open Finset
open scoped Classical

section

variable {A J : Type*} [Fintype A] [Fintype J]

noncomputable def SqPrApply (V : A → J → ℝ) (x : J → ℝ) : A → ℝ :=
  fun a => SqPrDot (V a) x

lemma SqPr_drop_norm (v x : J → ℝ) {P : ℝ} (hx : SqPrSq x ≤ P) :
    (SqPrDot v x)^2 ≤ P * (SqPrDot v (SqPrUnit x))^2 := by
  rcases (SqPrSq_nonneg x).eq_or_lt with h|h
  · have hh := SqPrDot_cs v x
    rw [← h,mul_zero] at hh
    exact hh.trans (mul_nonneg (h.le.trans hx) (sq_nonneg _))
  · rw [SqPrDot_comm v x,SqPrDot_comm v (SqPrUnit x)]
    unfold SqPrUnit
    rw [SqPrDot_scale,mul_pow,inv_pow,Real.sq_sqrt h.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx
      (show 0 ≤ (SqPrSq x)⁻¹ * SqPrDot x v ^ 2 by positivity))
    rw [← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

lemma SqPr_drop_trace (U : A → J → ℝ) (x : J → ℝ) {P : ℝ} (hx : SqPrSq x ≤ P) :
    P * SqPrTrace univ (SqPrElim U (SqPrUnit x)) + SqPrSq (SqPrApply U x) ≤
      P * SqPrTrace univ U := by
  have hp := (SqPrSq_nonneg x).trans hx
  unfold SqPrTrace
  rw [mul_sum,SqPrSq,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := mul_le_mul_of_nonneg_left (SqPrRemove_contract (U a) (SqPrUnit_sq x)) hp
  rw [mul_add] at h
  exact (add_le_add le_rfl (SqPr_drop_norm (U a) _ hx)).trans h

theorem SqPr_compress (V : A → J → ℝ) {P : ℝ} (hp : 0 ≤ P)
    {N : ℕ} (hn : P * SqPrTrace univ V < N) :
    ∃ (l : ℕ) (U : A → J → ℝ), l ≤ N ∧ SqPrPeel V U l ∧
      ∀ x : J → ℝ, SqPrSq x ≤ P → SqPrSq (SqPrApply U x) ≤ 1 := by
  by_contra! h
  have aux : ∀ l ≤ N, ∃ U, SqPrPeel V U l ∧
      P * SqPrTrace univ U + l ≤ P * SqPrTrace univ V := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨V,SqPrPeel_init _,by simp⟩
    | succ l ih =>
      intro hl
      obtain ⟨U,hU,htrace⟩ := ih (by omega)
      obtain ⟨x,hx,hbad⟩ := h l U (by omega) hU
      refine ⟨SqPrElim U (SqPrUnit x),SqPrPeel_step hU (SqPrUnit_sq _),?_⟩
      rw [Nat.cast_succ]
      linarith [SqPr_drop_trace U x hx]
  obtain ⟨U,hU,htrace⟩ := aux N le_rfl
  linarith [mul_nonneg hp (SqPrTrace_nonneg univ U)]

omit [Fintype A] in
lemma SqPrApply_expand {V U : A → J → ℝ} {l : ℕ} (e : Fin l → J → ℝ)
    (u : Fin l → A → ℝ) (h : ∀ a j, V a j = U a j + ∑ k, e k j * u k a)
    (x : J → ℝ) (a : A) :
    SqPrApply V x a = SqPrApply U x a + SqPrLinear u (fun k => SqPrDot (e k) x) a := by
  simp only [SqPrApply,SqPrDot,SqPrLinear,h,add_mul,sum_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma SqPr_compress_family {I : Type*} (V : A → J → ℝ) {P : ℝ} (hp : 0 ≤ P)
    {N : ℕ} (hn : P * SqPrTrace univ V < N) (x : I → J → ℝ)
    (hx : ∀ i, SqPrSq (x i) ≤ P) :
    ∃ (l : ℕ) (u : Fin l → A → ℝ) (b : I → Fin l → ℝ), l ≤ N ∧
      (∀ k a, u k a ^ 2 ≤ SqPrSq (V a)) ∧ (∀ i k, b i k ^ 2 ≤ P) ∧
      ∀ i, SqPrError univ (SqPrApply V (x i)) u (b i) ≤ 1 := by
  obtain ⟨l,U,hl,⟨_,e,u,he,hu,hex⟩,hU⟩ := SqPr_compress V hp hn
  refine ⟨l,u,fun i k => SqPrDot (e k) (x i),hl,hu,?_,?_⟩
  · intro i k
    exact (SqPrDot_cs _ _).trans ((mul_le_of_le_one_left
      (SqPrSq_nonneg _) (he k)).trans (hx i))
  · intro i
    simp only [SqPrError,SqPrSubSq,SqPrApply_expand e u hex,add_sub_cancel_right]
    exact hU _ (hx i)

end
end





section
open Finset
open scoped Classical

section

variable {A I : Type*}

noncomputable def SqPrMask (G : Finset A) (v : A → ℝ) : A → ℝ :=
  fun a => if a ∈ G then v a else 0

lemma SqPrMask_le (G : Finset A) (v : A → ℝ) (a : A) :
    |SqPrMask G v a| ≤ |v a| := by
  unfold SqPrMask
  split
  · exact le_rfl
  · simp

lemma SqPrMask_sq [Fintype A] (G : Finset A) (v : A → ℝ) :
    SqPrSq (SqPrMask G v) = SqPrSubSq G v := by
  simp only [SqPrMask,SqPrSq,ite_pow,show (0:ℝ)^2=0 by norm_num,sum_ite_mem_eq,SqPrSubSq]

lemma SqPrSubSq_le [Fintype A] (G : Finset A) (v : A → ℝ) :
    SqPrSubSq G v ≤ SqPrSq v :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

noncomputable def SqPrStack (p : I → ℝ) {l : I → ℕ} (u : ∀ i, Fin (l i) → ℝ) :
    (Σ i, Fin (l i)) → ℝ := fun k => Real.sqrt (p k.1) * u k.1 k.2

noncomputable def SqPrMixMat (p : I → ℝ) (G : I → Finset A) {l : I → ℕ}
    (u : ∀ i, Fin (l i) → A → ℝ) (a : A) : (Σ i, Fin (l i)) → ℝ :=
  SqPrStack p (fun i k => SqPrMask (G i) (u i k) a)

variable [Fintype I]

lemma SqPrStack_inner {p : I → ℝ} (hp : SqPrDistribution p) {l : I → ℕ}
    (u v : ∀ i, Fin (l i) → ℝ) :
    SqPrDot (SqPrStack p u) (SqPrStack p v) = ∑ i, p i * SqPrDot (u i) (v i) := by
  rw [SqPrDot,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [SqPrDot,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [SqPrStack]
  calc
    _ = Real.sqrt (p i)^2 * (u i j * v i j) := by ring
    _ = _ := by rw [Real.sq_sqrt (hp.1 _)]

lemma SqPrStack_sq {p : I → ℝ} (hp : SqPrDistribution p) {l : I → ℕ}
    (u : ∀ i, Fin (l i) → ℝ) :
    SqPrSq (SqPrStack p u) = ∑ i, p i * SqPrSq (u i) := by
  simpa only [SqPrDot_self] using SqPrStack_inner hp u u

lemma SqPrMixMat_apply {p : I → ℝ} (hp : SqPrDistribution p) (G : I → Finset A)
    {l : I → ℕ} (u : ∀ i, Fin (l i) → A → ℝ) (b : ∀ i, Fin (l i) → ℝ) (a : A) :
    SqPrApply (SqPrMixMat p G u) (SqPrStack p b) a =
      ∑ i, p i * SqPrMask (G i) (SqPrLinear (u i) (b i)) a := by
  rw [SqPrApply,SqPrDot_comm,SqPrMixMat,SqPrStack_inner hp]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a ∈ G i <;> simp [SqPrMask,ha,SqPrDot,SqPrLinear]

lemma SqPrMixMat_row {p : I → ℝ} (hp : SqPrDistribution p) {G : I → Finset A}
    {l : I → ℕ} {u : ∀ i, Fin (l i) → A → ℝ} {B : ℝ} (hB : 0 ≤ B)
    {R : ℕ} (hl : ∀ i, l i ≤ R) (hu : ∀ i k a, a ∈ G i → u i k a ^ 2 ≤ B) (a : A) :
    SqPrSq (SqPrMixMat p G u a) ≤ R * B := by
  rw [SqPrMixMat,SqPrStack_sq hp]
  have h (i : I) : SqPrSq (fun k => SqPrMask (G i) (u i k) a) ≤ R * B := by
    refine le_trans (SqPr_upper (r := B) ?_) ?_
    · intro k _
      by_cases ha : a ∈ G i
      · simpa only [SqPrMask,ite_eq_left ha] using hu i k a ha
      · simp [SqPrMask,ha,hB]
    · rw [card_univ,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl i)) hB
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)).trans ?_
  rw [← sum_mul,hp.2,one_mul]

lemma SqPrMixMat_trace [Fintype A] {p : I → ℝ} (hp : SqPrDistribution p) (G : I → Finset A)
    {l : I → ℕ} {u : ∀ i, Fin (l i) → A → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {R : ℕ} (hl : ∀ i, l i ≤ R) (hu : ∀ i k, SqPrSq (u i k) ≤ M) :
    SqPrTrace univ (SqPrMixMat p G u) ≤ R * M := by
  simp only [SqPrTrace,SqPrMixMat,SqPrStack_sq hp]
  rw [sum_comm]
  have h (i : I) :
      ∑ a, p i * SqPrSq (fun k => SqPrMask (G i) (u i k) a) ≤ p i * (R * M) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hp.1 i)
    simp only [SqPrSq]
    rw [sum_comm]
    refine le_trans (SqPr_upper (r := M) ?_) ?_
    · intro k _
      change SqPrSq (SqPrMask (G i) (u i k)) ≤ M
      rw [SqPrMask_sq]
      exact (SqPrSubSq_le _ _).trans (hu i k)
    · rw [card_univ,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl i)) hM
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← sum_mul,hp.2,one_mul]

lemma SqPr_average_square {p : I → ℝ} (hp : SqPrDistribution p) (x : I → ℝ) :
    (∑ i, p i * x i)^2 ≤ ∑ i, p i * (x i)^2 := by
  have he := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun i => p i * x i)
    (f := p) (g := fun i => p i * (x i)^2) (fun i _ => hp.1 i)
    (fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)) (fun i _ => by exact le_of_eq (by ring))
  rwa [hp.2,one_mul] at he

end
end





section
open Finset
open scoped Classical

section

variable {A I : Type*} [Fintype I]

noncomputable def SqPrMissing (p : I → ℝ) (G : I → Finset A) (a : A) : ℝ :=
  ∑ i, if a ∉ G i then p i else 0

lemma SqPrMissing_nonneg {p : I → ℝ} (hp : SqPrDistribution p) (G : I → Finset A) (a : A) :
    0 ≤ SqPrMissing p G a := sum_nonneg fun _ _ => ite_nonneg (hp.1 _) le_rfl

variable [Fintype A]

lemma SqPrMissing_total {p : I → ℝ} (hp : SqPrDistribution p) {G : I → Finset A}
    {B M : ℝ} (hg : ∀ i, ((univ \ G i).card:ℝ) * B ≤ M) :
    (∑ a, SqPrMissing p G a) * B ≤ M := by
  unfold SqPrMissing
  rw [sum_comm,sum_mul]
  have h (i : I) : (∑ a, if a ∉ G i then p i else 0) * B ≤ p i * M := by
    rw [← sum_filter,← sdiff_eq_filter,sum_const,nsmul_eq_mul,mul_comm _ (p i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg i) (hp.1 _)
  exact (sum_le_sum fun i _ => h i).trans (by rw [← sum_mul,hp.2,one_mul])

lemma SqPrMissing_cut {p : I → ℝ} (hp : SqPrDistribution p) {G : I → Finset A}
    {B M : ℝ} (hB : 0 ≤ B) (hg : ∀ i, ((univ \ G i).card:ℝ) * B ≤ M) (η : ℝ) :
    ∃ S : Finset A, ((univ \ S).card:ℝ) * η * B ≤ M ∧ ∀ a ∈ S, SqPrMissing p G a ≤ η := by
  let S := univ.filter fun a => SqPrMissing p G a ≤ η
  refine ⟨S,?_,fun a ha => (mem_filter.mp ha).2⟩
  have he (a : A) (ha : a ∈ univ \ S) : η ≤ SqPrMissing p G a :=
    le_of_not_ge (fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact (mul_le_mul_of_nonneg_right ((SqPr_lower he).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => SqPrMissing_nonneg hp G a)))
    hB).trans (SqPrMissing_total hp hg)

omit [Fintype A] in
lemma SqPrMissing_identity {p : I → ℝ} (hp : SqPrDistribution p) (G : I → Finset A)
    (v : A → ℝ) (y : I → A → ℝ) (a : A) :
    v a - (∑ i, p i * SqPrMask (G i) (y i) a) =
      SqPrMissing p G a * v a + ∑ i, p i * SqPrMask (G i) (fun d => v d - y i d) a := by
  have he : v a = ∑ i, p i * v a := by rw [← sum_mul,hp.2,one_mul]
  conv_lhs => lhs; rw [he]
  rw [SqPrMissing,sum_mul,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a ∈ G i <;> simp [SqPrMask,ha,mul_sub]

lemma SqPrMissing_error {p : I → ℝ} (hp : SqPrDistribution p) {G : I → Finset A}
    {S : Finset A} {η : ℝ} (hs : ∀ a ∈ S, SqPrMissing p G a ≤ η)
    (v : A → ℝ) (y : I → A → ℝ) :
    SqPrSubSq S (fun a => v a - ∑ i, p i * SqPrMask (G i) (y i) a) ≤
      2 * (η^2 * SqPrSq v + ∑ i, p i * SqPrSubSq (G i) (fun a => v a - y i a)) := by
  let r (i : I) := SqPrMask (G i) (fun a => v a - y i a)
  have he (a : A) (ha : a ∈ S) :
      (v a - ∑ i, p i * SqPrMask (G i) (y i) a)^2 ≤
        2 * (η^2 * v a^2 + ∑ i, p i * (r i a)^2) := by
    rw [SqPrMissing_identity hp]
    have hm := pow_le_pow_left₀ (SqPrMissing_nonneg hp G a) (hs a ha) 2
    have hu := mul_le_mul_of_nonneg_right hm (sq_nonneg (v a))
    have hj := SqPr_average_square hp (fun i => r i a)
    change (SqPrMissing p G a * v a + ∑ i, p i * r i a)^2 ≤ _
    nlinarith only [hu,hj,sq_nonneg (SqPrMissing p G a * v a - ∑ i, p i * r i a)]
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_comm (s := S) (t := (univ : Finset I))]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (SqPrSubSq_le S v) (sq_nonneg η)) ?_) (by norm_num)
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,← SqPrMask_sq]
  exact mul_le_mul_of_nonneg_left (SqPrSubSq_le S (r i)) (hp.1 _)

lemma SqPrSubSq_triangle {S : Finset A} {v y z : A → ℝ} :
    SqPrSubSq S (fun a => v a - z a) ≤
      2 * (SqPrSubSq S (fun a => v a - y a) + SqPrSq (fun a => y a - z a)) := by
  refine le_trans (b := 2 * (SqPrSubSq S (fun a => v a - y a) +
    SqPrSubSq S (fun a => y a - z a))) ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (SqPrSubSq_le _ _)) (by norm_num))
  simp only [SqPrSubSq,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun a _ => by nlinarith [sq_nonneg (v a - 2*y a + z a)]

end
end





section
open Finset
open scoped Classical

section

variable {J A D W Z : Type*} [Fintype A]

def SqPrLossSet (v : J → A → ℝ) (M B : ℝ) (R : ℕ) : Set (J → ℝ) :=
  { w | ∃ (G : Finset A) (l : ℕ) (u : Fin l → A → ℝ) (b : J → Fin l → ℝ),
    ((univ \ G).card : ℝ) * B ≤ M ∧ l ≤ R ∧
    (∀ k, SqPrSq (u k) ≤ M) ∧ (∀ k a, a ∈ G → (u k a)^2 ≤ B) ∧
    ∀ j, w j = SqPrError G (v j) u (b j) + SqPrSq (b j) / R }

variable [Fintype J] [DecidableEq J] [Fintype D] [Fintype Z]

theorem SqPr_weighted_localize {i : W → D → A} {c : W → D → ℝ}
    {s r K H t B M : ℝ} (hb : SqPrSignBudget (Fintype.card A) s r K H t B)
    {n L : ℕ} (hu : SqPrU i c s r K H n L)
    {T : Finset W} (hne : T.Nonempty) (hn : n ≤ T.card) (hm : M ≤ H/2)
    {v : J → A → ℝ} (hv : ∀ j, SqPrSq (v j) ≤ M) {O : W → Z → ℝ} {a : J → Z → ℝ}
    (hy : ∀ j, SqPrSubSq T (SqPrTestEval i c s O (v j) (a j)) ≤ 2*T.card)
    {p : J → ℝ} (hp : SqPrDistribution p) :
    ∃ (G : Finset A) (l : ℕ) (u : Fin l → A → ℝ) (b : J → Fin l → ℝ),
      ((univ \ G).card : ℝ) * B ≤ M ∧ l ≤ Fintype.card Z + L ∧
      (∀ k, SqPrSq (u k) ≤ M) ∧ (∀ k x, x ∈ G → (u k x)^2 ≤ B) ∧
      (∑ j, p j * SqPrSq (b j)) ≤ l ∧
      (∑ j, p j * SqPrError G (v j) u (b j)) ≤ 4*K := by
  let V := SqPrWeighted p v
  let P := SqPrWeighted p a
  have hV : SqPrTrace univ V ≤ M := SqPr_weighted_cap (S := univ) (v := v) hp hv
  have hY : SqPrTrace T (SqPrWith i c s O V P) ≤ 2*T.card := by
    dsimp only [V,P]
    rw [SqPr_weighted_eval]
    exact SqPr_weighted_cap hp hy
  obtain ⟨G,hG,hg⟩ := SqPr_cut_rows (B := B) hV
  obtain ⟨l,U,hl,hU,htr⟩ := SqPr_offset_trace hb hu hne hn hg (hV.trans hm) hY
  obtain ⟨_,e,u,he,hb',hu'⟩ := hU
  obtain ⟨b,hb1,hb2⟩ := SqPr_unweight (v := v) (V := U) hp G e u he hu'
  refine ⟨G,l,u,b,hG,hl,?_,fun k x hx => (hb' k x).trans (hg x hx),hb1,hb2.trans htr⟩
  exact fun k => (sum_le_sum (s := univ) fun x _ => hb' k x).trans hV

theorem SqPr_distributed_cost {i : W → D → A} {c : W → D → ℝ}
    {s r K H t B M : ℝ} (hb : SqPrSignBudget (Fintype.card A) s r K H t B)
    {n L : ℕ} (hu : SqPrU i c s r K H n L)
    {T : Finset W} (hne : T.Nonempty) (hn : n ≤ T.card) (hm : M ≤ H/2)
    {v : J → A → ℝ} (hv : ∀ j, SqPrSq (v j) ≤ M) {O : W → Z → ℝ} {a : J → Z → ℝ}
    (hy : ∀ j, SqPrSubSq T (SqPrTestEval i c s O (v j) (a j)) ≤ 2*T.card)
    {R : ℕ} (hR : 0 < R) (hL : Fintype.card Z + L ≤ R)
    {p : J → ℝ} (hp : SqPrDistribution p) :
    ∃ w ∈ SqPrLossSet v M B R, SqPrDot p w ≤ 4*K+1 := by
  obtain ⟨G,l,u,b,hG,hl,hu',hb',hb1,hb2⟩ := SqPr_weighted_localize hb hu hne hn hm hv hy hp
  let w (j : J) := SqPrError G (v j) u (b j) + SqPrSq (b j) / R
  refine ⟨w,⟨G,l,u,b,hG,hl.trans hL,hu',hb',fun _ => rfl⟩,?_⟩
  simp only [SqPrDot,w,mul_add,sum_add_distrib,← mul_div_assoc,← sum_div]
  exact add_le_add hb2 ((div_le_one (by positivity : 0 < (R:ℝ))).mpr
    (hb1.trans (Nat.cast_le.mpr (hl.trans hL))))

end
end





section
open Finset
open scoped Classical

section

variable {J : Type*} [Fintype J]

def SqPrBelow (J : Type*) (c : ℝ) : Set (J → ℝ) := {x | ∀ j, x j < c}

lemma SqPrBelow_open (c : ℝ) : IsOpen (SqPrBelow J c) := by
  rw [SqPrBelow, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const

omit [Fintype J] in
lemma SqPrBelow_convex (c : ℝ) : Convex ℝ (SqPrBelow J c) := by
  intro x hx y hy a b ha hb he j
  change a * x j + b * y j < c
  have ha' := mul_le_mul_of_nonneg_left (hx j).le ha
  have hb' := mul_le_mul_of_nonneg_left (hy j).le hb
  have hh : a*c+b*c = c := by rw [← add_mul,he,one_mul]
  rcases ha.eq_or_lt with h|h
  · have hb'' : 0 < b := by linarith
    linarith [mul_lt_mul_of_pos_left (hy j) hb'']
  · linarith [mul_lt_mul_of_pos_left (hx j) h]

variable [DecidableEq J]

noncomputable def SqPrDir (j : J) : J → ℝ := fun k => if j = k then 1 else 0

lemma SqPr_dual_expand (f : StrongDual ℝ (J → ℝ)) (x : J → ℝ) :
    f x = ∑ j, f (SqPrDir j) * x j := by
  have he : x = ∑ j, x j • SqPrDir j := by
    funext j
    simp [Finset.sum_apply,SqPrDir]
  calc
    _ = f (∑ j, x j • SqPrDir j) := congrArg f he
    _ = _ := by
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

omit [Fintype J] in
lemma SqPr_dual_nonneg {f : StrongDual ℝ (J → ℝ)} {u c : ℝ}
    (hu : ∀ a ∈ SqPrBelow J (c+1), f a < u) (j : J) : 0 ≤ f (SqPrDir j) := by
  let y : J → ℝ := fun _ => c
  have hy : f y < u := hu y (fun _ => by dsimp [y]; linarith)
  by_contra! h
  let r := (u - f y)/(-f (SqPrDir j))
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have he : r * (-f (SqPrDir j)) = u - f y := div_mul_cancel₀ _ (by linarith)
  have hb : y - r • SqPrDir j ∈ SqPrBelow J (c+1) := by
    intro k
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,y,SqPrDir]
    split <;> linarith
  have hf := hu _ hb
  rw [map_sub,map_smul,smul_eq_mul] at hf
  linarith

variable [Nonempty J]

lemma SqPr_minimax_point {S : Set (J → ℝ)} {c : ℝ}
    (h : ∀ p : J → ℝ, SqPrDistribution p → ∃ w ∈ S, SqPrDot p w ≤ c) :
    ∃ x ∈ convexHull ℝ S, ∀ j, x j < c+1 := by
  by_contra he
  have hd : Disjoint (SqPrBelow J (c+1)) (convexHull ℝ S) :=
    Set.disjoint_left.mpr fun x hx hx' => he ⟨x,hx',hx⟩
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_open (SqPrBelow_convex _)
    (SqPrBelow_open _) (convex_convexHull ℝ S) hd
  let p (j : J) := f (SqPrDir j)
  let m := ∑ j, p j
  have hp : ∀ j, 0 ≤ p j := SqPr_dual_nonneg hu
  have hc : m*c < u := by
    have := hu (fun _ => c) (fun _ => by dsimp; linarith)
    rw [SqPr_dual_expand,← sum_mul] at this
    exact this
  have hm : 0 < m := by
    by_contra! hm
    have hz : ∀ j, p j = 0 := fun j =>
      le_antisymm ((single_le_sum (fun j _ => hp j) (mem_univ j)).trans hm) (hp j)
    let j := Classical.choice (inferInstance : Nonempty J)
    obtain ⟨w,hw,_⟩ := h (SqPrDir j) ⟨by intro k; unfold SqPrDir; split <;> norm_num,
      by simp [SqPrDir]⟩
    have h' := hf w (subset_convexHull ℝ S hw)
    rw [SqPr_dual_expand] at h'
    change u ≤ ∑ j, p j * w j at h'
    simp [hz] at h'
    have hm' : m = 0 := by simp [m,hz]
    rw [hm',zero_mul] at hc
    exact hc.not_ge h'
  have hn : SqPrDistribution (fun j => p j / m) := by
    refine ⟨fun j => div_nonneg (hp j) hm.le,?_⟩
    rw [← sum_div]
    exact div_self hm.ne'
  obtain ⟨w,hw,hpw⟩ := h _ hn
  have h' := hf w (subset_convexHull ℝ S hw)
  rw [SqPr_dual_expand] at h'
  simp only [SqPrDot,div_mul_eq_mul_div,← sum_div] at hpw
  have hr := (div_le_iff₀ hm).mp hpw
  rw [mul_comm] at hr
  exact hc.not_ge (h'.trans hr)

theorem SqPr_minimax {S : Set (J → ℝ)} {c : ℝ}
    (h : ∀ p : J → ℝ, SqPrDistribution p → ∃ w ∈ S, SqPrDot p w ≤ c) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (w : I → J → ℝ),
      SqPrDistribution p ∧ (∀ i, w i ∈ S) ∧ ∀ j, (∑ i, p i * w i j) ≤ c+1 := by
  obtain ⟨x,hx,hx'⟩ := SqPr_minimax_point h
  obtain ⟨I,hi,p,w,hp,hp',hw,he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  refine ⟨I,hi,p,w,⟨hp,hp'⟩,hw,?_⟩
  intro j
  rw [← he] at hx'
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (hx' j).le

end
end






section
open Finset
open scoped Classical

section

variable {I A J D W Z : Type*} [Fintype I] [Fintype A]

omit [Fintype A] in
lemma SqPr_cost_split {p : I → ℝ} (hp : SqPrDistribution p) {R : ℕ} (hR : 0 < R)
    {G : I → Finset A} {l : I → ℕ} {u : ∀ i, Fin (l i) → A → ℝ}
    {v : A → ℝ} {b : ∀ i, Fin (l i) → ℝ} {P : ℝ}
    (h : (∑ i, p i * (SqPrError (G i) v (u i) (b i) + SqPrSq (b i) / R)) ≤ P) :
    (∑ i, p i * SqPrError (G i) v (u i) (b i)) ≤ P ∧ SqPrSq (SqPrStack p b) ≤ P*R := by
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div,← SqPrStack_sq hp] at h
  have he : 0 ≤ ∑ i, p i * SqPrError (G i) v (u i) (b i) :=
    sum_nonneg fun i _ => mul_nonneg (hp.1 _) (SqPrError_nonneg _ _ _ _)
  have hc := div_nonneg (SqPrSq_nonneg (SqPrStack p b)) hr.le
  exact ⟨by linarith,(div_le_iff₀ hr).mp (by linarith)⟩



def SqPrLocalized (v : J → A → ℝ) (M B η P E : ℝ) (R N : ℕ) : Prop :=
  ∃ (S : Finset A) (l : ℕ) (u : Fin l → A → ℝ) (a : J → Fin l → ℝ),
    ((univ \ S).card:ℝ) * η * B ≤ M ∧ l ≤ N ∧
    (∀ k, SqPrSq (u k) ≤ R * M) ∧ (∀ k x, (u k x)^2 ≤ R * B) ∧
    (∀ j k, a j k ^ 2 ≤ P * R) ∧ (∀ j, SqPrError S (v j) u (a j) ≤ E)

theorem SqPr_round_mixture {p : I → ℝ} (hp : SqPrDistribution p) {R N : ℕ} (hR : 0 < R)
    {M B η P : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hP : 0 ≤ P) (hη : η^2*M ≤ 1)
    (hN : P * R * (R*M) < N)
    {v : J → A → ℝ} (hv : ∀ j, SqPrSq (v j) ≤ M)
    {w : I → J → ℝ} (hw : ∀ i, w i ∈ SqPrLossSet v M B R)
    (hc : ∀ j, (∑ i, p i * w i j) ≤ P) :
    SqPrLocalized v M B η P (4*P+6) R N := by
  unfold SqPrLossSet at hw
  simp only [Set.mem_ofPred_eq] at hw
  choose G l u b hG hl hu hu' he using hw
  let V := SqPrMixMat p G u
  let x (j : J) := SqPrStack p (fun i => b i j)
  have hex (j : J) :
      (∑ i, p i * SqPrError (G i) (v j) (u i) (b i j)) ≤ P ∧ SqPrSq (x j) ≤ P*R := by
    refine SqPr_cost_split hp hR (b := fun i => b i j) ?_
    simpa only [he] using hc j
  have htrace : SqPrTrace univ V ≤ R*M := SqPrMixMat_trace hp G hM hl hu
  have hp' : 0 ≤ P * R := by positivity
  have hn := lt_of_le_of_lt (mul_le_mul_of_nonneg_left htrace hp') hN
  obtain ⟨n,U,a,hn',hU,ha,hr⟩ := SqPr_compress_family V hp' hn x (fun j => (hex j).2)
  obtain ⟨S,hS,hs⟩ := SqPrMissing_cut hp hB hG η
  refine ⟨S,n,U,a,hS,hn',?_,?_,ha,?_⟩
  · intro k
    exact (sum_le_sum (s := univ) fun z _ => hU k z).trans htrace
  · intro k z
    exact (hU k z).trans (SqPrMixMat_row hp hB hl hu' z)
  · intro j
    have hy : SqPrSubSq S (fun z => v j z - SqPrApply V (x j) z) ≤ 2*(1+P) := by
      have hh := SqPrMissing_error hp hs (v j) (fun i => SqPrLinear (u i) (b i j))
      simp only [V,x,SqPrMixMat_apply hp]
      exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add
        ((mul_le_mul_of_nonneg_left (hv j) (sq_nonneg _)).trans hη) (hex j).1) (by norm_num))
    have hz : SqPrSq (fun z => SqPrApply V (x j) z - SqPrLinear U (a j) z) ≤ 1 := hr j
    refine (SqPrSubSq_triangle (y := SqPrApply V (x j))).trans ?_
    linarith

variable [Fintype J] [Nonempty J] [DecidableEq J] [Fintype D] [Fintype Z]



theorem SqPr_localize {i : W → D → A} {c : W → D → ℝ}
    {s r K H t B M η : ℝ} (hb : SqPrSignBudget (Fintype.card A) s r K H t B)
    {n L : ℕ} (hu : SqPrU i c s r K H n L)
    {T : Finset W} (hne : T.Nonempty) (hn : n ≤ T.card) (hm : M ≤ H/2)
    {v : J → A → ℝ} (hv : ∀ j, SqPrSq (v j) ≤ M) {O : W → Z → ℝ} {a : J → Z → ℝ}
    (hy : ∀ j, SqPrSubSq T (SqPrTestEval i c s O (v j) (a j)) ≤ 2*T.card)
    {R N : ℕ} (hR : 0 < R) (hL : Fintype.card Z + L ≤ R)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hη : η^2*M ≤ 1)
    (hN : (4*K+2) * R * (R*M) < N) :
    SqPrLocalized v M B η (4*K+2) (4*(4*K+2)+6) R N := by
  have hK := hb.2.2.2.1
  obtain ⟨I,hi,p,w,hp,hw,hc⟩ := SqPr_minimax
    (fun p hp => SqPr_distributed_cost hb hu hne hn hm hv hy hR hL hp)
  exact SqPr_round_mixture hp hR hM hB (by positivity) hη hN hv hw
    (by simpa only [show 4*K+1+1 = 4*K+2 by ring] using hc)

end
end





section
open Finset
open scoped Classical

section

noncomputable def SqPrDya (a : ℝ) (j : ℕ) : ℝ := a * 2^j

lemma SqPrDya_succ (a : ℝ) (j : ℕ) : SqPrDya a (j+1) = 2 * SqPrDya a j := by
  simp only [SqPrDya, pow_succ]
  ring

lemma SqPrDya_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (SqPrDya a) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) ha

lemma SqPrDya_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < SqPrDya a j := by
  unfold SqPrDya
  positivity

lemma SqPrDya_le {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : a ≤ SqPrDya a j := by
  simpa [SqPrDya] using (SqPrDya_mono ha (Nat.zero_le j))

lemma SqPrDya_unique {a x : ℝ} (ha : 0 ≤ a) {j l : ℕ}
    (hj : SqPrDya a j ≤ x ∧ x < 2 * SqPrDya a j)
    (hl : SqPrDya a l ≤ x ∧ x < 2 * SqPrDya a l) : j = l := by
  rw [← SqPrDya_succ] at hj hl
  rcases lt_trichotomy j l with h|h|h
  · exact False.elim (hj.2.not_ge ((SqPrDya_mono ha h).trans hl.1))
  · exact h
  · exact False.elim (hl.2.not_ge ((SqPrDya_mono ha h).trans hj.1))

lemma SqPrDya_cover {a x : ℝ} {n : ℕ} (h : a ≤ x) (h' : x < SqPrDya a n) :
    ∃ j ∈ range n, SqPrDya a j ≤ x ∧ x < 2 * SqPrDya a j := by
  induction n with
  | zero => simp [SqPrDya, not_lt_of_ge h] at h'
  | succ n ih =>
    by_cases hn : SqPrDya a n ≤ x
    · exact ⟨n, mem_range.mpr n.lt_succ_self, hn, by rwa [← SqPrDya_succ]⟩
    · obtain ⟨j,hj,hjl⟩ := ih (lt_of_not_ge hn)
      exact ⟨j, mem_range.mpr ((mem_range.mp hj).trans n.lt_succ_self), hjl⟩

lemma SqPrDya_cap {a x r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j, SqPrDya a j ≤ x → f j ≤ r) :
    (∑ j ∈ range n, if SqPrDya a j ≤ x ∧ x < 2 * SqPrDya a j then f j else 0) ≤ r := by
  by_cases he : ∃ j ∈ range n, SqPrDya a j ≤ x ∧ x < 2 * SqPrDya a j
  · obtain ⟨j,hj,h⟩ := he
    rw [sum_eq_single_of_mem j hj, ite_eq_left h]
    · exact hf j h.1
    · intro l _ hlj
      exact ite_eq_right fun hl => hlj (SqPrDya_unique ha hl h)
  · rw [sum_eq_zero]
    · exact hr
    · exact fun j hj => ite_eq_right fun h => he ⟨j,hj,h⟩

lemma SqPrDya_floor {a x : ℝ} (ha : 0 ≤ a) {n : ℕ} (h : x < SqPrDya a n) :
    x ≤ a + ∑ j ∈ range n,
      if SqPrDya a j ≤ x ∧ x < 2 * SqPrDya a j then 2 * SqPrDya a j else 0 := by
  have hn : ∀ j : ℕ, 0 ≤ (if SqPrDya a j ≤ x ∧ x < 2 * SqPrDya a j
      then 2 * SqPrDya a j else 0) :=
    fun j => ite_nonneg (mul_nonneg (by norm_num) (ha.trans (SqPrDya_le ha j))) le_rfl
  by_cases hx : a ≤ x
  · obtain ⟨j,hj,hp⟩ := SqPrDya_cover hx h
    apply le_add_of_nonneg_of_le ha
    refine le_trans ?_ (single_le_sum (fun j _ => hn j) hj)
    rw [ite_eq_left hp]
    exact hp.2.le
  · exact le_add_of_le_of_nonneg (le_of_not_ge hx) (sum_nonneg fun j _ => hn j)

variable {A D W : Type*}

noncomputable def SqPrBin [Fintype A] (x : A → ℝ) (a : ℝ) (j : ℕ) : Finset A :=
  univ.filter fun i => SqPrDya a j ≤ |x i| ∧ |x i| < 2 * SqPrDya a j

lemma SqPrBin_mem [Fintype A] {x : A → ℝ} {a : ℝ} {j : ℕ} {i : A} :
    i ∈ SqPrBin x a j ↔ SqPrDya a j ≤ |x i| ∧ |x i| < 2 * SqPrDya a j := by
  simp only [SqPrBin, mem_filter, mem_univ, true_and]

variable [Fintype A]

lemma SqPrBin_mass (x : A → ℝ) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∑ j ∈ range n, (SqPrBin x a j).card * (SqPrDya a j)^2 ≤ SqPrSq x := by
  unfold SqPrSq
  calc
    _ = ∑ j ∈ range n, ∑ i : A, if SqPrDya a j ≤ |x i| ∧ |x i| < 2 * SqPrDya a j
          then (SqPrDya a j)^2 else 0 := by
      simp only [SqPrBin, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => SqPrDya_cap ha (sq_nonneg _) n (fun j => (SqPrDya a j)^2) ?_
      intro j hj
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (ha.trans (SqPrDya_le ha j))]; exact hj)

lemma SqPrBin_one (x : A → ℝ) {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    (SqPrBin x a j).card * (SqPrDya a j)^2 ≤ SqPrSq x := by
  refine (single_le_sum (f := fun l => (SqPrBin x a l).card * (SqPrDya a l)^2)
    (fun l _ => by positivity) (self_mem_range_succ j)).trans (SqPrBin_mass x ha (j+1))

variable [Fintype D]

lemma SqPrBin_hits (i : D → A) (x : A → ℝ) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∑ j ∈ range n, (SqPrHits i (SqPrBin x a j) : ℝ) ≤ Fintype.card D := by
  calc
    _ = ∑ j ∈ range n, ∑ z : D, if SqPrDya a j ≤ |x (i z)| ∧ |x (i z)| < 2 * SqPrDya a j
          then (1:ℝ) else 0 := by
      simp only [← SqPrBin_mem, SqPrHits, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [card_univ, mul_one] using
        (SqPr_upper (T := (univ : Finset D)) fun z _ =>
          SqPrDya_cap (x := |x (i z)|) ha zero_le_one n (fun _ => 1) (fun _ _ => le_rfl))

lemma SqPrBin_eval (i : D → A) {c : D → ℝ} (hc : ∀ z, |c z| ≤ 1) (x : A → ℝ)
    {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hx : ∀ l, |x l| < SqPrDya a n) :
    |SqPrEval i c x| ≤ Fintype.card D * a +
      ∑ j ∈ range n, (SqPrHits i (SqPrBin x a j) : ℝ) * (2 * SqPrDya a j) := by
  refine (SqPrEval_abs i hc x).trans ((sum_le_sum (s := univ) (fun z _ =>
    SqPrDya_floor ha (hx (i z)))).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sum_comm]
  simp only [← SqPrBin_mem, SqPrHits, ← sum_filter, sum_const, nsmul_eq_mul, le_refl]

end
end
