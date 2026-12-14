import Mathlib

open Module Submodule
set_option maxHeartbeats 4900000 in
theorem Conjectures.Erdos.BealHyperbolicSubquotientLifting : ((∀ (K Z : Type) [Field K] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (ω : LinearMap.BilinForm K Z) (N : Z ≃ₗ[K] Z),
  (2 : K) ≠ 0 → (∀ z, ω z z = 0) → ω.Nondegenerate →
  (∀ z y, ω (N z) (N y) = -ω z y) →
  let P := (LinearMap.id : Z →ₗ[K] Z).prod N.toLinearMap
  let Q := (LinearMap.id : Z →ₗ[K] Z).prod (-N.toLinearMap)
  let Ω := fun v w : Z × Z => ω v.1 w.1 + ω v.2 w.2
  IsCompl (LinearMap.range P) (LinearMap.range Q) ∧
  (∀ z y, Ω (P z) (P y) = 0 ∧ Ω (Q z) (Q y) = 0 ∧ Ω (P z) (Q y) = 2 * ω z y) ∧
  ∃ F : (Z × Z) ≃ₗ[K] (Z × Module.Dual K Z),
    (∀ z y, (F (P z + Q y)).1 = z ∧ ∀ x, (F (P z + Q y)).2 x = 2 * ω x y) ∧
    ∀ v w, Ω v w = (F w).2 (F v).1 - (F v).2 (F w).1) ∧
(∀ (K G Z₁ Z₂ M : Type) [Field K] [Group G]
    [AddCommGroup Z₁] [Module K Z₁] [FiniteDimensional K Z₁]
    [AddCommGroup Z₂] [Module K Z₂] [FiniteDimensional K Z₂]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (χ : G →* Kˣ) (ρ : G →* (M ≃ₗ[K] M))
    (ρ₁ : G →* (Z₁ ≃ₗ[K] Z₁)) (U₁ T₁ : Submodule K Z₁) (π₁ : T₁ →ₗ[K] M)
    (ρ₂ : G →* (Z₂ ≃ₗ[K] Z₂)) (U₂ T₂ : Submodule K Z₂) (π₂ : T₂ →ₗ[K] M),
  0 < Module.finrank K M →
  U₁ ≤ T₁ → (∀ g, ∀ x ∈ U₁, ρ₁ g x ∈ U₁) →
  ∀ h₁ : ∀ g, ∀ x ∈ T₁, ρ₁ g x ∈ T₁,
  Function.Surjective π₁ → (∀ x : T₁, π₁ x = 0 ↔ x.val ∈ U₁) →
  (∀ g (x : T₁), π₁ ⟨ρ₁ g x.val, h₁ g x.val x.property⟩ = ρ g (π₁ x)) →
  U₂ ≤ T₂ → (∀ g, ∀ x ∈ U₂, ρ₂ g x ∈ U₂) →
  ∀ h₂ : ∀ g, ∀ x ∈ T₂, ρ₂ g x ∈ T₂,
  Function.Surjective π₂ → (∀ x : T₂, π₂ x = 0 ↔ x.val ∈ U₂) →
  (∀ g (x : T₂), π₂ ⟨ρ₂ g x.val, h₂ g x.val x.property⟩ = ρ g (π₂ x)) →
  let B := fun v w : M × Module.Dual K M => w.2 v.1 - v.2 w.1
  let act := fun (g : G) (v : M × Module.Dual K M) =>
    (ρ g v.1, (χ g : K) • v.2.comp (ρ g⁻¹).toLinearMap)
  let B₁ := fun v w : Z₁ × Module.Dual K Z₁ => w.2 v.1 - v.2 w.1
  let A₁ := fun (g : G) (v : Z₁ × Module.Dual K Z₁) =>
    (ρ₁ g v.1, (χ g : K) • v.2.comp (ρ₁ g⁻¹).toLinearMap)
  let B₂ := fun v w : Z₂ × Module.Dual K Z₂ => w.2 v.1 - v.2 w.1
  let A₂ := fun (g : G) (v : Z₂ × Module.Dual K Z₂) =>
    (ρ₂ g v.1, (χ g : K) • v.2.comp (ρ₂ g⁻¹).toLinearMap)
  let S := fun (t : Kˣ) (v : M × Module.Dual K M) =>
    ((t : K) • v.1, -((t⁻¹ : Kˣ) : K) • v.2)
  (∀ t v w, B (S t v) (S t w) = -B v w) ∧
  ∃ D₁ E₁ : Submodule K (Z₁ × Module.Dual K Z₁),
  ∃ Φ₁ : E₁ →ₗ[K] (M × Module.Dual K M),
  ∃ D₂ E₂ : Submodule K (Z₂ × Module.Dual K Z₂),
  ∃ Φ₂ : E₂ →ₗ[K] (M × Module.Dual K M),
  (∀ v, v ∈ D₁ ↔ v.1 ∈ U₁ ∧ ∀ x ∈ T₁, v.2 x = 0) ∧
  (∀ g, ∀ v ∈ D₁, A₁ g v ∈ D₁) ∧ D₁ ≤ E₁ ∧
  (∀ v, v ∈ E₁ ↔ ∀ w ∈ D₁, B₁ v w = 0) ∧
  (∀ v, v ∈ E₁ ↔ v.1 ∈ T₁ ∧ ∀ x ∈ U₁, v.2 x = 0) ∧
  (∀ v : E₁, (∃ h : v.val.1 ∈ T₁, (Φ₁ v).1 = π₁ ⟨v.val.1, h⟩) ∧
    ∀ x : T₁, (Φ₁ v).2 (π₁ x) = v.val.2 x.val) ∧
  Function.Surjective Φ₁ ∧ (∀ v : E₁, Φ₁ v = 0 ↔ v.val ∈ D₁) ∧
  (∀ g (v : E₁), ∃ h : A₁ g v.val ∈ E₁, Φ₁ ⟨A₁ g v.val, h⟩ = act g (Φ₁ v)) ∧
  (∀ v w : E₁, B (Φ₁ v) (Φ₁ w) = B₁ v.val w.val) ∧
  (∀ v, v ∈ D₂ ↔ v.1 ∈ U₂ ∧ ∀ x ∈ T₂, v.2 x = 0) ∧
  (∀ g, ∀ v ∈ D₂, A₂ g v ∈ D₂) ∧ D₂ ≤ E₂ ∧
  (∀ v, v ∈ E₂ ↔ ∀ w ∈ D₂, B₂ v w = 0) ∧
  (∀ v, v ∈ E₂ ↔ v.1 ∈ T₂ ∧ ∀ x ∈ U₂, v.2 x = 0) ∧
  (∀ v : E₂, (∃ h : v.val.1 ∈ T₂, (Φ₂ v).1 = π₂ ⟨v.val.1, h⟩) ∧
    ∀ x : T₂, (Φ₂ v).2 (π₂ x) = v.val.2 x.val) ∧
  Function.Surjective Φ₂ ∧ (∀ v : E₂, Φ₂ v = 0 ↔ v.val ∈ D₂) ∧
  (∀ g (v : E₂), ∃ h : A₂ g v.val ∈ E₂, Φ₂ ⟨A₂ g v.val, h⟩ = act g (Φ₂ v)) ∧
  (∀ v w : E₂, B (Φ₂ v) (Φ₂ w) = B₂ v.val w.val) ∧
  ∃ H : Kˣ → Submodule K ((Z₁ × Module.Dual K Z₁) × (Z₂ × Module.Dual K Z₂)),
    Function.Injective H ∧ ∀ t,
    (∀ v, v ∈ H t ↔ ∃ (h : v.1 ∈ E₁) (k : v.2 ∈ E₂),
      Φ₂ ⟨v.2, k⟩ = S t (Φ₁ ⟨v.1, h⟩)) ∧
    (∀ g, ∀ v ∈ H t, (A₁ g v.1, A₂ g v.2) ∈ H t) ∧
    (∀ v, v ∈ H t ↔ ∀ w ∈ H t, B₁ v.1 w.1 + B₂ v.2 w.2 = 0) ∧
    Module.finrank K (H t) = Module.finrank K Z₁ + Module.finrank K Z₂ ∧
    Prod.fst '' (H t).carrier = (E₁.carrier) ∧ Prod.snd '' (H t).carrier = (E₂.carrier))) := by
  classical
  constructor
  · intro K Z _ _ _ _ ω N htwo halt hnd hN P Q Ω
    have skew (x y : Z) : ω y x = -ω x y := by
      have h := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
      linear_combination h
    have pair (x y : Z) : Ω (P x) (P y) = 0 ∧ Ω (Q x) (Q y) = 0 ∧
        Ω (P x) (Q y) = 2 * ω x y := by
      change ω x y + ω (N x) (N y) = 0 ∧ ω x y + ω (-N x) (-N y) = 0 ∧
        ω x y + ω (N x) (-N y) = 2 * ω x y
      simp only [map_neg, LinearMap.neg_apply, neg_neg, hN]
      exact ⟨by ring, by ring, by ring⟩
    let L := (P.comp (LinearMap.fst K Z Z)) + (Q.comp (LinearMap.snd K Z Z))
    have onto : Function.Surjective L := by
      rintro ⟨x,y⟩
      refine ⟨((2 : K)⁻¹ • (x + N.symm y), (2 : K)⁻¹ • (x - N.symm y)), ?_⟩
      apply Prod.ext
      · change (2 : K)⁻¹ • (x + N.symm y) + (2 : K)⁻¹ • (x - N.symm y) = x
        rw [← smul_add, show x + N.symm y + (x - N.symm y) = (2 : K) • x by
          rw [two_smul]; abel, inv_smul_smul₀ htwo]
      · change N ((2 : K)⁻¹ • (x + N.symm y)) + -N ((2 : K)⁻¹ • (x - N.symm y)) = y
        rw [← sub_eq_add_neg, ← map_sub, ← smul_sub,
          show x + N.symm y - (x - N.symm y) = (2 : K) • N.symm y by
            rw [two_smul]; abel, inv_smul_smul₀ htwo, N.apply_symm_apply]
    have hin : Function.Injective L := LinearMap.injective_iff_surjective.mpr onto
    refine ⟨⟨?_, ?_⟩, pair, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨x,rfl⟩ ⟨y,h⟩
      have he : L (x,0) = L (0,y) := by
        change P x + Q 0 = P 0 + Q y
        rw [map_zero, map_zero, add_zero, zero_add, h]
      have hz : x = 0 := congrArg Prod.fst (hin he)
      rw [hz, map_zero]
    · rw [codisjoint_iff]
      apply top_unique
      intro v _
      obtain ⟨⟨x,y⟩,rfl⟩ := onto v
      exact Submodule.mem_sup.mpr ⟨P x, ⟨x,rfl⟩, Q y, ⟨y,rfl⟩, rfl⟩
    · let J : Z →ₗ[K] Module.Dual K Z := (2 : K) • ω.flip
      have hj : Function.Injective J := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro y hy
        apply hnd.2 y
        intro x
        have h : 2 * ω x y = 0 := DFunLike.congr_fun hy x
        exact (mul_eq_zero.mp h).resolve_left htwo
      have sj : Function.Surjective J := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hj, Subspace.dual_finrank_eq]
      let e := LinearEquiv.ofBijective L ⟨hin, onto⟩
      let j := LinearEquiv.ofBijective J ⟨hj, sj⟩
      let F := e.symm.trans ((LinearEquiv.refl K Z).prodCongr j)
      have hf (x y : Z) : F (P x + Q y) = (x, J y) := by
        change ((LinearEquiv.refl K Z).prodCongr j) (e.symm (e (x,y))) = (x, J y)
        rw [e.symm_apply_apply]
        rfl
      refine ⟨F, ?_, ?_⟩
      · intro z y
        rw [hf]
        exact ⟨rfl, fun _ => rfl⟩
      · intro v w
        obtain ⟨⟨x,y⟩,rfl⟩ := onto v
        obtain ⟨⟨z,t⟩,rfl⟩ := onto w
        change Ω (P x + Q y) (P z + Q t) =
          (F (P z + Q t)).2 (F (P x + Q y)).1 - (F (P x + Q y)).2 (F (P z + Q t)).1
        rw [hf, hf]
        change ω (x + y) (z + t) + ω (N x + -N y) (N z + -N t) = 2 * ω x t - 2 * ω z y
        simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hN]
        rw [skew y z]
        ring
  · intro K G Z₁ Z₂ M _ _ _ _ _ _ _ _ _ _ _ χ ρ ρ₁ U₁ T₁ π₁ ρ₂ U₂ T₂ π₂
      hpos l₁ u₁ h₁ s₁ k₁ c₁ l₂ u₂ h₂ s₂ k₂ c₂ B act B₁ A₁ B₂ A₂ S
    have scale (t : Kˣ) (v w : M × Module.Dual K M) : B (S t v) (S t w) = -B v w := by
      change (-((t⁻¹ : Kˣ) : K) • w.2) ((t : K) • v.1) -
        (-((t⁻¹ : Kˣ) : K) • v.2) ((t : K) • w.1) = -(w.2 v.1 - v.2 w.1)
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, neg_mul]
      linear_combination (v.2 w.1 - w.2 v.1) * Units.mul_inv t
    have step (Z : Type) [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
        (σ : G →* (Z ≃ₗ[K] Z)) (U T : Submodule K Z) (π : T →ₗ[K] M)
        (le : U ≤ T) (iu : ∀ g, ∀ x ∈ U, σ g x ∈ U)
        (it : ∀ g, ∀ x ∈ T, σ g x ∈ T)
        (sur : Function.Surjective π) (ker : ∀ x : T, π x = 0 ↔ x.val ∈ U)
        (eqv : ∀ g (x : T), π ⟨σ g x.val, it g x.val x.property⟩ = ρ g (π x)) :
        let β := fun v w : Z × Module.Dual K Z => w.2 v.1 - v.2 w.1
        let α := fun (g : G) (v : Z × Module.Dual K Z) =>
          (σ g v.1, (χ g : K) • v.2.comp (σ g⁻¹).toLinearMap)
        ∃ D E : Submodule K (Z × Module.Dual K Z),
        ∃ Φ : E →ₗ[K] (M × Module.Dual K M),
        (∀ v, v ∈ D ↔ v.1 ∈ U ∧ ∀ x ∈ T, v.2 x = 0) ∧
        (∀ g, ∀ v ∈ D, α g v ∈ D) ∧ D ≤ E ∧
        (∀ v, v ∈ E ↔ ∀ w ∈ D, β v w = 0) ∧
        (∀ v, v ∈ E ↔ v.1 ∈ T ∧ ∀ x ∈ U, v.2 x = 0) ∧
        (∀ v : E, (∃ h : v.val.1 ∈ T, (Φ v).1 = π ⟨v.val.1, h⟩) ∧
          ∀ x : T, (Φ v).2 (π x) = v.val.2 x.val) ∧
        Function.Surjective Φ ∧ (∀ v : E, Φ v = 0 ↔ v.val ∈ D) ∧
        (∀ g (v : E), ∃ h : α g v.val ∈ E, Φ ⟨α g v.val, h⟩ = act g (Φ v)) ∧
        (∀ v w : E, B (Φ v) (Φ w) = β v.val w.val) := by
      intro β α
      let D := U.prod T.dualAnnihilator
      let E := T.prod U.dualAnnihilator
      have md (v : Z × Module.Dual K Z) :
          v ∈ D ↔ v.1 ∈ U ∧ ∀ x ∈ T, v.2 x = 0 :=
        and_congr_right fun _ => T.mem_dualAnnihilator _
      have me (v : Z × Module.Dual K Z) :
          v ∈ E ↔ v.1 ∈ T ∧ ∀ x ∈ U, v.2 x = 0 :=
        and_congr_right fun _ => U.mem_dualAnnihilator _
      let fst := fun v : E => (⟨v.val.1, ((me _).mp v.property).1⟩ : T)
      have lift (v : E) : ∃ l : Module.Dual K M, ∀ x : T, l (π x) = v.val.2 x.val := by
        have h : T.dualRestrict v.val.2 ∈ LinearMap.range π.dualMap := by
          rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
          exact fun x hx => ((me _).mp v.property).2 x.val ((ker x).mp hx)
        obtain ⟨l,hl⟩ := h
        exact ⟨l, fun x => DFunLike.congr_fun hl x⟩
      choose psi ev using lift
      let Φ : E →ₗ[K] (M × Module.Dual K M) :=
        { toFun := fun v => (π (fst v),psi v)
          map_add' := by
            intro v w
            apply Prod.ext
            · exact map_add π (fst v) (fst w)
            · apply LinearMap.ext
              intro m
              obtain ⟨x,rfl⟩ := sur m
              change psi (v+w) (π x) = psi v (π x) + psi w (π x)
              rw [ev,ev,ev]
              rfl
          map_smul' := by
            intro a v
            apply Prod.ext
            · exact map_smul π a (fst v)
            · apply LinearMap.ext
              intro m
              obtain ⟨x,rfl⟩ := sur m
              change psi (a • v) (π x) = a • psi v (π x)
              rw [ev,ev]
              rfl }
      refine ⟨D,E,Φ,md,?_,?_,?_,me,fun v => ⟨⟨(fst v).property,rfl⟩,ev v⟩,?_,?_,?_,?_⟩
      · intro g v hv
        obtain ⟨h,j⟩ := (md v).mp hv
        refine (md _).mpr ⟨iu g _ h, ?_⟩
        intro x hx
        change (χ g : K) * v.2 (σ g⁻¹ x) = 0
        rw [j _ (it _ _ hx), mul_zero]
      · intro v hv
        obtain ⟨h,j⟩ := (md v).mp hv
        exact (me _).mpr ⟨le h, fun x hx => j x (le hx)⟩
      · intro v
        rw [me]
        constructor
        · rintro ⟨h,j⟩ w hw
          obtain ⟨r,s⟩ := (md w).mp hw
          change w.2 v.1 - v.2 w.1 = 0
          rw [s _ h, j _ r, sub_zero]
        · intro h
          constructor
          · apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff T v.1).mp
            intro l hl
            have hv := h (0,l) (show (0,l) ∈ D from ⟨U.zero_mem,hl⟩)
            change l v.1 - v.2 0 = 0 at hv
            rwa [map_zero, sub_zero] at hv
          · intro x hx
            have hv := h (x,0) (show (x,0) ∈ D from ⟨hx,T.dualAnnihilator.zero_mem⟩)
            exact (sub_eq_zero.mp hv).symm
      · rintro ⟨m,l⟩
        obtain ⟨x,rfl⟩ := sur m
        let f := Subspace.dualLift T (l.comp π)
        have hf (y : T) : f y.val = l (π y) :=
          DFunLike.congr_fun (Subspace.dualLift_rightInverse T (l.comp π)) y
        have hm : (x.val,f) ∈ E := by
          refine (me _).mpr ⟨x.property, ?_⟩
          intro y hy
          let z : T := ⟨y,le hy⟩
          change f z.val = 0
          rw [hf, (ker z).mpr hy, map_zero]
        let v : E := ⟨(x.val,f),hm⟩
        refine ⟨v, Prod.ext rfl ?_⟩
        apply LinearMap.ext
        intro y
        obtain ⟨z,rfl⟩ := sur y
        exact (ev v z).trans (hf z)
      · intro v
        rw [md]
        constructor
        · intro he
          refine ⟨(ker (fst v)).mp (congrArg Prod.fst he), ?_⟩
          intro x hx
          let z : T := ⟨x,hx⟩
          exact (ev v z).symm.trans (DFunLike.congr_fun (congrArg Prod.snd he) (π z))
        · rintro ⟨h,j⟩
          refine Prod.ext ((ker (fst v)).mpr h) ?_
          apply LinearMap.ext
          intro y
          obtain ⟨z,rfl⟩ := sur y
          exact (ev v z).trans (j _ z.property)
      · intro g v
        have hm : α g v.val ∈ E := by
          obtain ⟨h,j⟩ := (me _).mp v.property
          refine (me _).mpr ⟨it g _ h, ?_⟩
          intro x hx
          change (χ g : K) * v.val.2 (σ g⁻¹ x) = 0
          rw [j _ (iu _ _ hx), mul_zero]
        let w : E := ⟨α g v.val, hm⟩
        refine ⟨hm, Prod.ext (eqv g (fst v)) ?_⟩
        apply LinearMap.ext
        intro y
        obtain ⟨x,rfl⟩ := sur y
        change psi w (π x) = (χ g : K) * psi v (ρ g⁻¹ (π x))
        rw [ev, ← eqv, ev]
        rfl
      · intro v w
        change psi w (π (fst v)) - psi v (π (fst w)) = _
        rw [ev,ev]
    obtain ⟨D₁,E₁,Φ₁,md₁,id₁,de₁,per₁,me₁,ev₁,onto₁,kΦ₁,ac₁,is₁⟩ :=
      step Z₁ ρ₁ U₁ T₁ π₁ l₁ u₁ h₁ s₁ k₁ c₁
    obtain ⟨D₂,E₂,Φ₂,md₂,id₂,de₂,per₂,me₂,ev₂,onto₂,kΦ₂,ac₂,is₂⟩ :=
      step Z₂ ρ₂ U₂ T₂ π₂ l₂ u₂ h₂ s₂ k₂ c₂
    have sadd (t : Kˣ) (x y : M × Module.Dual K M) : S t (x + y) = S t x + S t y := by
      apply Prod.ext
      · exact smul_add (t : K) x.1 y.1
      · exact smul_add (-((t⁻¹ : Kˣ) : K)) x.2 y.2
    have ssm (t : Kˣ) (a : K) (x : M × Module.Dual K M) : S t (a • x) = a • S t x := by
      exact Prod.ext (smul_comm (t : K) a x.1) (smul_comm (-((t⁻¹ : Kˣ) : K)) a x.2)
    have sz (t : Kˣ) : S t 0 = 0 := by
      exact Prod.ext (smul_zero _ : (t : K) • (0 : M) = 0)
        (smul_zero _ : (-((t⁻¹ : Kˣ) : K)) • (0 : Module.Dual K M) = 0)
    have son (t : Kˣ) : Function.Surjective (S t) := by
      intro x
      refine ⟨S t⁻¹ x, ?_⟩
      apply Prod.ext
      · change (t : K) • ((t⁻¹ : Kˣ) : K) • x.1 = x.1
        rw [smul_smul, Units.mul_inv, one_smul]
      · change -((t⁻¹ : Kˣ) : K) • -(((t⁻¹)⁻¹ : Kˣ) : K) • x.2 = x.2
        rw [inv_inv, smul_smul, neg_mul_neg, Units.inv_mul, one_smul]
    have commute (t : Kˣ) (g : G) (x : M × Module.Dual K M) :
        act g (S t x) = S t (act g x) := by
      apply Prod.ext
      · exact map_smul (ρ g) (t : K) x.1
      · apply LinearMap.ext
        intro y
        change (χ g : K) * (-((t⁻¹ : Kˣ) : K) * x.2 (ρ g⁻¹ y)) =
          -((t⁻¹ : Kˣ) : K) * ((χ g : K) * x.2 (ρ g⁻¹ y))
        ring
    let H : Kˣ → Submodule K ((Z₁ × Module.Dual K Z₁) × (Z₂ × Module.Dual K Z₂)) :=
      fun t => by
        refine { carrier := {v | ∃ (h : v.1 ∈ E₁) (k : v.2 ∈ E₂),
                    Φ₂ ⟨v.2,k⟩ = S t (Φ₁ ⟨v.1,h⟩)},
                 zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
        ·
            intro v w hv hw
            obtain ⟨h,k,l⟩ := hv
            obtain ⟨u,r,j⟩ := hw
            refine ⟨E₁.add_mem h u,E₂.add_mem k r,?_⟩
            change Φ₂ (⟨v.2,k⟩ + ⟨w.2,r⟩) = S t (Φ₁ (⟨v.1,h⟩ + ⟨w.1,u⟩))
            rw [map_add,map_add,sadd,l,j]
        ·
            refine ⟨E₁.zero_mem, E₂.zero_mem, ?_⟩
            change Φ₂ 0 = S t (Φ₁ 0)
            rw [map_zero,map_zero,sz]
        ·
            intro a v hv
            obtain ⟨h,k,l⟩ := hv
            refine ⟨E₁.smul_mem a h,E₂.smul_mem a k,?_⟩
            change Φ₂ (a • ⟨v.2,k⟩) = S t (Φ₁ (a • ⟨v.1,h⟩))
            rw [map_smul,map_smul,ssm,l]
    have inj : Function.Injective H := by
      intro t u he
      have hn : Nontrivial M := Module.finrank_pos_iff.mp hpos
      obtain ⟨m,hm⟩ := exists_ne (0 : M)
      obtain ⟨v,hv⟩ := onto₁ (m,0)
      obtain ⟨w,hw⟩ := onto₂ (S t (Φ₁ v))
      have hh : (v.val,w.val) ∈ H t := ⟨v.property,w.property,hw⟩
      rw [he] at hh
      obtain ⟨_,_,hu⟩ := hh
      change Φ₂ w = S u (Φ₁ v) at hu
      rw [hw,hv] at hu
      have hs : (t : K) • m = (u : K) • m := congrArg Prod.fst hu
      apply Units.ext
      have hz : ((t : K) - (u : K)) • m = 0 := by rw [sub_smul, hs, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hm)
    refine ⟨scale,D₁,E₁,Φ₁,D₂,E₂,Φ₂,md₁,id₁,de₁,per₁,me₁,ev₁,onto₁,kΦ₁,ac₁,is₁,
      md₂,id₂,de₂,per₂,me₂,ev₂,onto₂,kΦ₂,ac₂,is₂,H,inj,?_⟩
    intro t
    have co₁ (v : E₁) : ∃ w : E₂, (v.val,w.val) ∈ H t := by
      obtain ⟨w,hw⟩ := onto₂ (S t (Φ₁ v))
      exact ⟨w,v.property,w.property,hw⟩
    have co₂ (w : E₂) : ∃ v : E₁, (v.val,w.val) ∈ H t := by
      obtain ⟨m,hm⟩ := son t (Φ₂ w)
      obtain ⟨v,rfl⟩ := onto₁ m
      exact ⟨v,v.property,w.property,hm.symm⟩
    have sep (Z : Type) [AddCommGroup Z] [Module K Z]
        (v : Z × Module.Dual K Z)
        (h : ∀ w : Z × Module.Dual K Z, w.2 v.1 - v.2 w.1 = 0) : v = 0 := by
      apply Prod.ext
      · change v.1 = 0
        rw [← Submodule.mem_bot (R := K)]
        apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
        intro l _
        have hv := h (0,l)
        change l v.1 - v.2 0 = 0 at hv
        rwa [map_zero,sub_zero] at hv
      · apply LinearMap.ext
        intro x
        exact (sub_eq_zero.mp (h (x,0))).symm
    have ortho (v : (Z₁ × Module.Dual K Z₁) × (Z₂ × Module.Dual K Z₂)) :
        v ∈ H t ↔ ∀ w ∈ H t, B₁ v.1 w.1 + B₂ v.2 w.2 = 0 := by
      constructor
      · rintro ⟨h,k,l⟩ w ⟨u,r,j⟩
        have he : B (Φ₁ ⟨v.1,h⟩) (Φ₁ ⟨w.1,u⟩) + B (Φ₂ ⟨v.2,k⟩) (Φ₂ ⟨w.2,r⟩) = 0 := by
          rw [l,j,scale,add_neg_cancel]
        rw [is₁,is₂] at he
        exact he
      · intro hv
        have h : v.1 ∈ E₁ := by
          apply (per₁ _).mpr
          intro x hx
          have hh : (x,0) ∈ H t := by
            refine ⟨de₁ hx,E₂.zero_mem,?_⟩
            change Φ₂ 0 = S t (Φ₁ ⟨x,de₁ hx⟩)
            rw [map_zero,(kΦ₁ _).mpr hx,sz]
          have hh' := hv _ hh
          change B₁ v.1 x + B₂ v.2 0 = 0 at hh'
          simpa [B₂] using hh'
        have k : v.2 ∈ E₂ := by
          apply (per₂ _).mpr
          intro y hy
          have hh : (0,y) ∈ H t := by
            refine ⟨E₁.zero_mem,de₂ hy,?_⟩
            change Φ₂ ⟨y,de₂ hy⟩ = S t (Φ₁ 0)
            rw [map_zero,(kΦ₂ _).mpr hy,sz]
          have hh' := hv _ hh
          change B₁ v.1 0 + B₂ v.2 y = 0 at hh'
          simpa [B₁] using hh'
        refine ⟨h,k,?_⟩
        let a : E₁ := ⟨v.1,h⟩
        let b : E₂ := ⟨v.2,k⟩
        change Φ₂ b = S t (Φ₁ a)
        rw [← sub_eq_zero]
        apply sep M
        intro y
        obtain ⟨w,rfl⟩ := onto₂ y
        obtain ⟨z,hh⟩ := co₂ w
        have he := hv _ hh
        obtain ⟨_,_,hw⟩ := hh
        change Φ₂ w = S t (Φ₁ z) at hw
        change B₁ a.val z.val + B₂ b.val w.val = 0 at he
        have he' : B (Φ₁ a) (Φ₁ z) + B (Φ₂ b) (Φ₂ w) = 0 := by
          rw [is₁,is₂]
          exact he
        have splitB (x r y : M × Module.Dual K M) : B (x-r) y = B x y - B r y := by
          change y.2 (x.1 - r.1) - (x.2 - r.2) y.1 =
            y.2 x.1 - x.2 y.1 - (y.2 r.1 - r.2 y.1)
          rw [map_sub,LinearMap.sub_apply]
          ring
        change B (Φ₂ b - S t (Φ₁ a)) (Φ₂ w) = 0
        rw [splitB,hw,scale,sub_neg_eq_add,add_comm]
        rwa [hw] at he'
    refine ⟨fun _ => Iff.rfl, ?_, ortho, ?_, ?_, ?_⟩
    · rintro g v ⟨h,k,l⟩
      obtain ⟨p,hp⟩ := ac₁ g ⟨v.1,h⟩
      obtain ⟨q,hq⟩ := ac₂ g ⟨v.2,k⟩
      refine ⟨p,q,?_⟩
      exact hq.trans ((congrArg (act g) l).trans
        ((commute t g _).trans (congrArg (S t) hp.symm)))
    · let form : LinearMap.BilinForm K ((Z₁ × Module.Dual K Z₁) × (Z₂ × Module.Dual K Z₂)) :=
        LinearMap.mk₂ K (fun x y => B₁ x.1 y.1 + B₂ x.2 y.2)
          (by
            intro a b c
            simp only [B₁,B₂,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
            ring)
          (by
            intro r x y
            change y.1.2 (r • x.1.1) - (r • x.1.2) y.1.1 +
              (y.2.2 (r • x.2.1) - (r • x.2.2) y.2.1) =
              r • (B₁ x.1 y.1 + B₂ x.2 y.2)
            simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,B₁,B₂]
            ring)
          (by
            intro a b c
            simp only [B₁,B₂,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
            ring)
          (by
            intro r x y
            change (r • y.1.2) x.1.1 - x.1.2 (r • y.1.1) +
              ((r • y.2.2) x.2.1 - x.2.2 (r • y.2.1)) =
              r • (B₁ x.1 y.1 + B₂ x.2 y.2)
            simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,B₁,B₂]
            ring)
      have hk : LinearMap.ker form = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro v hv
        apply Prod.ext
        · apply sep Z₁
          intro w
          have hw := DFunLike.congr_fun hv (w,0)
          change B₁ v.1 w + B₂ v.2 0 = 0 at hw
          simpa [B₂,B₁] using hw
        · apply sep Z₂
          intro w
          have hw := DFunLike.congr_fun hv (0,w)
          change B₁ v.1 0 + B₂ v.2 w = 0 at hw
          simpa [B₁,B₂] using hw
      have ho : form.orthogonal (H t) = H t := by
        apply Submodule.ext
        intro v
        rw [ortho]
        change (∀ w ∈ H t, B₁ w.1 v.1 + B₂ w.2 v.2 = 0) ↔ _
        have neg (w : (Z₁ × Module.Dual K Z₁) × (Z₂ × Module.Dual K Z₂)) :
            B₁ w.1 v.1 + B₂ w.2 v.2 = -(B₁ v.1 w.1 + B₂ v.2 w.2) := by
          dsimp only [B₁,B₂]
          ring
        simp only [neg, neg_eq_zero]
      have dim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := form) (H t)
      rw [ho, hk, inf_bot_eq, finrank_bot, add_zero, Module.finrank_prod,
        Module.finrank_prod, Module.finrank_prod, Subspace.dual_finrank_eq,
        Subspace.dual_finrank_eq] at dim
      omega
    · apply Set.ext
      intro v
      constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨h,_,_⟩ := hw
        exact h
      · intro hv
        obtain ⟨w,hw⟩ := co₁ ⟨v,hv⟩
        exact ⟨(v,w.val),hw,rfl⟩
    · apply Set.ext
      intro w
      constructor
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨_,h,_⟩ := hv
        exact h
      · intro hw
        obtain ⟨v,hv⟩ := co₂ ⟨w,hw⟩
        exact ⟨(v.val,w),hv,rfl⟩
