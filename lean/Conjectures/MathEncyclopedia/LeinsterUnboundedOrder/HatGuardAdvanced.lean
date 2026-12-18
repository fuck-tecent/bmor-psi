import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.HatGuard

open scoped Matrix Classical

namespace LeinsterGuard

set_option maxHeartbeats 4000000 in
theorem rightFamily_mem {P κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : P → Matrix κ κ F) (v : κ → F) :
    v ∈ LeinsterGamma.rightFamily D ↔ ∀ p, D p *ᵥ v=0 := by
  simp only [LeinsterGamma.rightFamily, Submodule.mem_iInf,
    LinearMap.mem_ker, Matrix.coe_mulVecLin]

set_option maxHeartbeats 4000000 in
theorem rLinear_injective_at {Z V : Type*} [Fintype Z] (a : ℕ)
    (y : LeinsterActual.Parameter Z V) (hy : LeinsterActual.zPart y ≠ 0) :
    Function.Injective (Matrix.mulVecLin (rLinear a y)) := by
  rw [rLinear_mulVecLin]
  apply LeinsterMatrix.polynomialEncoding_injective
  intro h
  apply hy
  apply (projectionEquiv Z).injective
  exact h.trans (map_zero _).symm

set_option maxHeartbeats 4000000 in
theorem rLinear_sum_injective_at {Z V : Type*} [Fintype Z] (a : ℕ)
    (y y' : LeinsterActual.Parameter Z V)
    (hy : LeinsterActual.zPart y ≠ LeinsterActual.zPart y') :
    Function.Injective (Matrix.mulVecLin (rLinear a y + rLinear a y')) := by
  rw [Matrix.mulVecLin_add, rLinear_mulVecLin, rLinear_mulVecLin]
  apply LeinsterMatrix.polynomialEncoding_sum_injective
  intro h
  exact hy ((projectionEquiv Z).injective h)

set_option maxHeartbeats 4000000 in
theorem hat_family_mixed_right {P κ ω : Type*}
    [Fintype κ] [Fintype ω] [DecidableEq κ] [DecidableEq ω]
    (ξ : P → F) (D : P → Matrix κ κ F) (R : P → Matrix ω κ F)
    (p q : P) (hp : ξ p=1) (hq : ξ q=1)
    (hinj : Function.Injective (Matrix.mulVecLin (R p+R q))) :
    LeinsterGamma.rightFamily (fun t => hatMatrix (ξ t) (D t) (R t))=⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  have hvp := (rightFamily_mem _ v).mp hv p
  have hvq := (rightFamily_mem _ v).mp hv q
  rw [hp] at hvp
  rw [hq] at hvq
  have h1 := (hat_right_kernel_vector (D p) (R p) v).mp hvp
  have h2 := (hat_right_kernel_vector (D q) (R q) v).mp hvq
  have hx : (splitVector v).1=0 := by
    apply hinj
    change (R p+R q) *ᵥ (splitVector v).1 = (R p+R q) *ᵥ 0
    rw [Matrix.add_mulVec, ← h1.2.1, ← h2.2.1]
    simp only [Matrix.mulVec_zero]
    ext i
    exact CharTwo.add_self_eq_zero _
  have hy : (splitVector v).2.1=0 := by rw [h1.2.1,hx]; simp
  rw [← splitVector_elim v,hx,hy,h1.2.2]
  ext i
  rcases i with i | i | i <;> rfl

set_option maxHeartbeats 4000000 in
theorem hat_family_mixed_left {P κ ω : Type*}
    [Fintype κ] [Fintype ω] [DecidableEq κ] [DecidableEq ω]
    (ξ : P → F) (D : P → Matrix κ κ F) (R : P → Matrix ω κ F)
    (p q : P) (hp : ξ p=1) (hq : ξ q=1)
    (hinj : Function.Injective (Matrix.mulVecLin (R p+R q))) :
    LeinsterGamma.rightFamily (fun t => (hatMatrix (ξ t) (D t) (R t))ᵀ)=⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  have hvp := (rightFamily_mem _ v).mp hv p
  have hvq := (rightFamily_mem _ v).mp hv q
  rw [hp] at hvp
  rw [hq] at hvq
  have h1 := (hat_left_kernel_vector (D p) (R p) v).mp hvp
  have h2 := (hat_left_kernel_vector (D q) (R q) v).mp hvq
  have hx : (splitVector v).1=0 := by
    apply hinj
    change (R p+R q) *ᵥ (splitVector v).1 = (R p+R q) *ᵥ 0
    rw [Matrix.add_mulVec, ← h1.2.2, ← h2.2.2]
    simp only [Matrix.mulVec_zero]
    ext i
    exact CharTwo.add_self_eq_zero _
  have hz : (splitVector v).2.2=0 := by rw [h1.2.2,hx]; simp
  rw [← splitVector_elim v,hx,h1.2.1,hz]
  ext i
  rcases i with i | i | i <;> rfl

set_option maxHeartbeats 4000000 in
theorem hatLinear_mixed_right {P Z V : Type*} [Fintype Z] {a : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (u : P → LeinsterActual.Parameter Z V) (p q : P)
    (hp : u p (Sum.inl ())=1) (hq : u q (Sum.inl ())=1)
    (hne : LeinsterActual.zPart (u p) ≠ LeinsterActual.zPart (u q)) :
    LeinsterGamma.rightFamily (fun t => hatLinear D (u t))=⊥ :=
  hat_family_mixed_right (fun t => u t (Sum.inl ()))
    (fun t => D (LeinsterActual.zPart (u t))) (fun t => rLinear a (u t))
    p q hp hq (rLinear_sum_injective_at a (u p) (u q) hne)

set_option maxHeartbeats 4000000 in
theorem hatLinear_mixed_left {P Z V : Type*} [Fintype Z] {a : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (u : P → LeinsterActual.Parameter Z V) (p q : P)
    (hp : u p (Sum.inl ())=1) (hq : u q (Sum.inl ())=1)
    (hne : LeinsterActual.zPart (u p) ≠ LeinsterActual.zPart (u q)) :
    LeinsterGamma.rightFamily (fun t => (hatLinear D (u t))ᵀ)=⊥ :=
  hat_family_mixed_left (fun t => u t (Sum.inl ()))
    (fun t => D (LeinsterActual.zPart (u t))) (fun t => rLinear a (u t))
    p q hp hq (rLinear_sum_injective_at a (u p) (u q) hne)

set_option maxHeartbeats 4000000 in
theorem adjoin_mem_rightFamily_general {P κ σ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (G : P → Matrix σ σ F) (v : κ ⊕ σ → F) :
    v ∈ LeinsterGamma.rightFamily (fun p => Matrix.fromBlocks (D p) 0 0 (G p)) ↔
      (v ∘ Sum.inl) ∈ LeinsterGamma.rightFamily D ∧
      (v ∘ Sum.inr) ∈ LeinsterGamma.rightFamily G := by
  simp only [rightFamily_mem]
  constructor
  · intro hv
    exact ⟨fun p => by
      simpa [Matrix.fromBlocks_mulVec] using congrArg (fun w => w ∘ Sum.inl) (hv p),
      fun p => by
      simpa [Matrix.fromBlocks_mulVec] using congrArg (fun w => w ∘ Sum.inr) (hv p)⟩
  · rintro ⟨hD,hG⟩ p
    rw [Matrix.fromBlocks_mulVec, hD p, hG p]
    simp

set_option maxHeartbeats 4000000 in
theorem adjoin_rightFamily_congr {P κ σ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D E : P → Matrix κ κ F) (G : P → Matrix σ σ F)
    (h : LeinsterGamma.rightFamily D=LeinsterGamma.rightFamily E) :
    LeinsterGamma.rightFamily (fun p => Matrix.fromBlocks (D p) 0 0 (G p))=
      LeinsterGamma.rightFamily (fun p => Matrix.fromBlocks (E p) 0 0 (G p)) := by
  ext v
  simp only [adjoin_mem_rightFamily_general,h]

set_option maxHeartbeats 4000000 in
theorem hat_zero_family_right {P κ ω : Type*}
    [Fintype κ] [Fintype ω] [DecidableEq κ] [DecidableEq ω]
    (D E : P → Matrix κ κ F) (R : P → Matrix ω κ F)
    (p : P) (hinj : Function.Injective (Matrix.mulVecLin (R p))) :
    LeinsterGamma.rightFamily (fun t => hatMatrix 0 (D t) (R t))=
      LeinsterGamma.rightFamily (fun t => hatMatrix 0 (E t) (R t)) := by
  have hle (D E : P → Matrix κ κ F) :
      LeinsterGamma.rightFamily (fun t => hatMatrix 0 (D t) (R t)) ≤
        LeinsterGamma.rightFamily (fun t => hatMatrix 0 (E t) (R t)) := by
    intro v hv
    have hvp := (rightFamily_mem _ v).mp hv p
    rw [← splitVector_elim v, hat_action, sumElim_zero_iff] at hvp
    have hx : (splitVector v).1=0 := by
      apply hinj
      change R p *ᵥ (splitVector v).1=R p *ᵥ 0
      simpa using hvp.2.1
    apply (rightFamily_mem _ v).mpr
    intro t
    have hvt := (rightFamily_mem _ v).mp hv t
    rw [← splitVector_elim v,hat_action,hx] at hvt ⊢
    simpa using hvt
  exact le_antisymm (hle D E) (hle E D)

set_option maxHeartbeats 4000000 in
theorem hat_zero_family_left {P κ ω : Type*}
    [Fintype κ] [Fintype ω] [DecidableEq κ] [DecidableEq ω]
    (D E : P → Matrix κ κ F) (R : P → Matrix ω κ F)
    (p : P) (hinj : Function.Injective (Matrix.mulVecLin (R p))) :
    LeinsterGamma.rightFamily (fun t => (hatMatrix 0 (D t) (R t))ᵀ)=
      LeinsterGamma.rightFamily (fun t => (hatMatrix 0 (E t) (R t))ᵀ) := by
  have hle (D E : P → Matrix κ κ F) :
      LeinsterGamma.rightFamily (fun t => (hatMatrix 0 (D t) (R t))ᵀ) ≤
        LeinsterGamma.rightFamily (fun t => (hatMatrix 0 (E t) (R t))ᵀ) := by
    intro v hv
    have hvp := (rightFamily_mem _ v).mp hv p
    rw [← splitVector_elim v,hat_transpose_action,sumElim_zero_iff] at hvp
    have hx : (splitVector v).1=0 := by
      apply hinj
      change R p *ᵥ (splitVector v).1=R p *ᵥ 0
      simpa using hvp.2.2
    apply (rightFamily_mem _ v).mpr
    intro t
    have hvt := (rightFamily_mem _ v).mp hv t
    rw [← splitVector_elim v,hat_transpose_action,hx] at hvt ⊢
    simpa using hvt
  exact le_antisymm (hle D E) (hle E D)

set_option maxHeartbeats 4000000 in
theorem parameter_eq_point {Z V : Type*} (y : LeinsterActual.Parameter Z V)
    (hy : y (Sum.inl ())=1) :
    y=LeinsterActual.point (fun z => y (Sum.inr (Sum.inl z)))
      (fun v => y (Sum.inr (Sum.inr v))) := by
  ext i
  rcases i with i | i | i
  · cases i
    exact hy
  · rfl
  · rfl

set_option maxHeartbeats 4000000 in
theorem gammaFactor_isUnit_at {Z V : Type*} [Fintype Z] [Fintype V] {g : ℕ}
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (y : LeinsterActual.Parameter Z V)
    (hy : y (Sum.inl ())=1) : IsUnit (LeinsterActual.gammaFactor e y) := by
  rw [parameter_eq_point y hy]
  exact LeinsterActual.gammaFactor_point_isUnit e _ _

set_option maxHeartbeats 4000000 in
theorem rightFamily_eq_bot_of_isUnit {P κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : P → Matrix κ κ F) (p : P) (hp : IsUnit (D p)) :
    LeinsterGamma.rightFamily D=⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  apply Matrix.mulVec_injective_iff_isUnit.mpr hp
  simpa using (rightFamily_mem D v).mp hv p

set_option maxHeartbeats 4000000 in
theorem adjoin_rightFamily_eq_bot {P κ σ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (G : P → Matrix σ σ F)
    (hD : LeinsterGamma.rightFamily D=⊥) (hG : LeinsterGamma.rightFamily G=⊥) :
    LeinsterGamma.rightFamily (fun p => Matrix.fromBlocks (D p) 0 0 (G p))=⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  have h := (adjoin_mem_rightFamily_general D G v).mp hv
  rw [hD,Submodule.mem_bot] at h
  have hg : v ∘ Sum.inr=0 := by simpa only [hG,Submodule.mem_bot] using h.2
  ext i
  rcases i with i | i
  · exact congrFun h.1 i
  · exact congrFun hg i

set_option maxHeartbeats 4000000 in
theorem selectorGuard_mixed_right {P Z V : Type*} [Fintype Z] [Fintype V] {a g : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (u : P → LeinsterActual.Parameter Z V)
    (p q : P) (hp : u p (Sum.inl ())=1) (hq : u q (Sum.inl ())=1)
    (hne : LeinsterActual.zPart (u p) ≠ LeinsterActual.zPart (u q)) :
    LeinsterGamma.rightFamily (fun t => selectorGuard D e (u t))=⊥ :=
  adjoin_rightFamily_eq_bot _ _ (hatLinear_mixed_right D u p q hp hq hne)
    (rightFamily_eq_bot_of_isUnit _ p (gammaFactor_isUnit_at e (u p) hp))

set_option maxHeartbeats 4000000 in
theorem selectorGuard_mixed_left {P Z V : Type*} [Fintype Z] [Fintype V] {a g : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (u : P → LeinsterActual.Parameter Z V)
    (p q : P) (hp : u p (Sum.inl ())=1) (hq : u q (Sum.inl ())=1)
    (hne : LeinsterActual.zPart (u p) ≠ LeinsterActual.zPart (u q)) :
    LeinsterGamma.rightFamily (fun t => (selectorGuard D e (u t))ᵀ)=⊥ := by
  have hG : IsUnit (LeinsterActual.gammaFactor e (u p))ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (gammaFactor_isUnit_at e (u p) hp)
  have heq : (fun t => (selectorGuard D e (u t))ᵀ)=
      (fun t => Matrix.fromBlocks (hatLinear D (u t))ᵀ 0 0
        (LeinsterActual.gammaFactor e (u t))ᵀ) := by
    funext t
    simp only [selectorGuard,LeinsterGamma.adjoinLinear,LinearMap.coe_mk,
      AddHom.coe_mk,Matrix.fromBlocks_transpose,Matrix.transpose_zero]
  rw [heq]
  exact adjoin_rightFamily_eq_bot _ _ (hatLinear_mixed_left D u p q hp hq hne)
    (rightFamily_eq_bot_of_isUnit _ p hG)

set_option maxHeartbeats 4000000 in
theorem rLinear_eq_zero_of_zPart {Z V : Type*} [Fintype Z] (a : ℕ)
    (y : LeinsterActual.Parameter Z V) (hy : LeinsterActual.zPart y=0) : rLinear a y=0 := by
  change LinearMap.toMatrix' ((polynomialLinear a _) ((projectionEquiv Z) (LeinsterActual.zPart y)))=0
  rw [hy,map_zero,map_zero,map_zero]

set_option maxHeartbeats 4000000 in
theorem hatLinear_zero_right_independent {P Z V : Type*} [Fintype Z] {a : ℕ}
    (D E : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (u : P → LeinsterActual.Parameter Z V) (hξ : ∀ p, u p (Sum.inl ())=0) :
    LeinsterGamma.rightFamily (fun p => hatLinear D (u p))=
      LeinsterGamma.rightFamily (fun p => hatLinear E (u p)) := by
  by_cases h : ∃ p, LeinsterActual.zPart (u p) ≠ 0
  · obtain ⟨p,hp⟩ := h
    have heq (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F) :
        (fun t => hatLinear D (u t))=
          (fun t => hatMatrix 0 (D (LeinsterActual.zPart (u t))) (rLinear a (u t))) := by
      funext t
      change hatMatrix _ _ _=hatMatrix _ _ _
      rw [hξ t]
    rw [heq D,heq E]
    exact hat_zero_family_right _ _ _ p (rLinear_injective_at a (u p) hp)
  · have hz : ∀ p, LeinsterActual.zPart (u p)=0 := by simpa only [not_exists,not_not] using h
    congr 1
    funext p
    change hatMatrix _ _ _=hatMatrix _ _ _
    rw [hz p,map_zero,map_zero]

set_option maxHeartbeats 4000000 in
theorem hatLinear_zero_left_independent {P Z V : Type*} [Fintype Z] {a : ℕ}
    (D E : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (u : P → LeinsterActual.Parameter Z V) (hξ : ∀ p, u p (Sum.inl ())=0) :
    LeinsterGamma.rightFamily (fun p => (hatLinear D (u p))ᵀ)=
      LeinsterGamma.rightFamily (fun p => (hatLinear E (u p))ᵀ) := by
  by_cases h : ∃ p, LeinsterActual.zPart (u p) ≠ 0
  · obtain ⟨p,hp⟩ := h
    have heq (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F) :
        (fun t => (hatLinear D (u t))ᵀ)=
          (fun t => (hatMatrix 0 (D (LeinsterActual.zPart (u t))) (rLinear a (u t)))ᵀ) := by
      funext t
      change (hatMatrix _ _ _)ᵀ=(hatMatrix _ _ _)ᵀ
      rw [hξ t]
    rw [heq D,heq E]
    exact hat_zero_family_left _ _ _ p (rLinear_injective_at a (u p) hp)
  · have hz : ∀ p, LeinsterActual.zPart (u p)=0 := by simpa only [not_exists,not_not] using h
    congr 1
    funext p
    change (hatMatrix _ _ _)ᵀ=(hatMatrix _ _ _)ᵀ
    rw [hz p,map_zero,map_zero]

set_option maxHeartbeats 4000000 in
theorem selectorGuard_zero_right_independent {P Z V : Type*}
    [Fintype Z] [Fintype V] {a g : ℕ}
    (D E : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (u : P → LeinsterActual.Parameter Z V)
    (hξ : ∀ p, u p (Sum.inl ())=0) :
    LeinsterGamma.rightFamily (fun p => selectorGuard D e (u p))=
      LeinsterGamma.rightFamily (fun p => selectorGuard E e (u p)) :=
  adjoin_rightFamily_congr _ _ _ (hatLinear_zero_right_independent D E u hξ)

set_option maxHeartbeats 4000000 in
theorem selectorGuard_zero_left_independent {P Z V : Type*}
    [Fintype Z] [Fintype V] {a g : ℕ}
    (D E : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (u : P → LeinsterActual.Parameter Z V)
    (hξ : ∀ p, u p (Sum.inl ())=0) :
    LeinsterGamma.rightFamily (fun p => (selectorGuard D e (u p))ᵀ)=
      LeinsterGamma.rightFamily (fun p => (selectorGuard E e (u p))ᵀ) := by
  have heq (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F) :
      (fun t => (selectorGuard D e (u t))ᵀ)=
        (fun t => Matrix.fromBlocks (hatLinear D (u t))ᵀ 0 0
          (LeinsterActual.gammaFactor e (u t))ᵀ) := by
    funext t
    simp only [selectorGuard,LeinsterGamma.adjoinLinear,LinearMap.coe_mk,
      AddHom.coe_mk,Matrix.fromBlocks_transpose,Matrix.transpose_zero]
  rw [heq D,heq E]
  exact adjoin_rightFamily_congr _ _ _ (hatLinear_zero_left_independent D E u hξ)


end LeinsterGuard
