import Mathlib
private theorem cobalt_factor {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : A →+ C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ k : B →+ C, Function.Surjective k := by
  classical
  obtain ⟨r, hr⟩ := hf.hasRightInverse
  let k : B →+ C := {
    toFun := fun b => g (r b)
    map_zero' := h _ (hr 0)
    map_add' := by
      intro x y
      apply sub_eq_zero.mp
      rw [← map_add, ← map_sub]
      apply h
      rw [map_sub, map_add, hr, hr, hr, sub_self] }
  refine ⟨k, fun c => ?_⟩
  obtain ⟨a, rfl⟩ := hg c
  refine ⟨f a, sub_eq_zero.mp ?_⟩
  change g (r (f a)) - g a = 0
  rw [← map_sub]
  apply h
  rw [map_sub, hr, sub_self]

private theorem cobalt_proj {V : Type} [AddCommGroup V] (A B : AddSubgroup V) (n : ℕ) :
    let S := A.map (nsmulAddMonoidHom n) ⊔ B
    ∃ f : A →+ (S ⧸ B.comap S.subtype), Function.Surjective f ∧
      ∀ x : A, f x = 0 ↔ n • (x : V) ∈ B := by
  intro S
  let d : A →+ S := ((nsmulAddMonoidHom n).comp A.subtype).codRestrict S
    (fun x => AddSubgroup.mem_sup_left ⟨x, x.property, rfl⟩)
  let q := QuotientAddGroup.mk' (B.comap S.subtype)
  refine ⟨q.comp d, ?_, fun x => QuotientAddGroup.eq_zero_iff _ |>.trans Iff.rfl⟩
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (B.comap S.subtype) y
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, he⟩ := AddSubgroup.mem_sup.mp x.property
  refine ⟨⟨a, ha⟩, Eq.symm (sub_eq_zero.mp ?_)⟩
  change q x - q (d ⟨a, ha⟩) = 0
  rw [← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change (x : V) - nsmulAddMonoidHom n a ∈ B
  rw [← he, add_sub_cancel_left]
  exact hb

private theorem cobalt_bound {A : Type} [AddCommGroup A] [IsAddCyclic A] {n : ℕ}
    (hn : 0 < n) (h : ∀ x : A, n • x = 0) : Nat.card A ≤ n := by
  rw [← IsAddCyclic.exponent_eq_card]
  exact Nat.le_of_dvd hn (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h)

theorem Conjectures.Erdos.Ms15MoritaColumnIntersectionAndCommonMultiplicityLattice : ((∀ (V : Type) [AddCommGroup V] (T T' T₁ T₂ : AddSubgroup V) (p c e m : ℕ),
  Nat.Prime p → 2 ≤ m →
  T ≤ T₁ →
  (∀ x ∈ T₁, (p ^ c) • x ∈ T) →
  T' ≤ T₂ →
  (∀ x ∈ T₂, (p ^ c) • x ∈ T') →
  IsAddCyclic (T' ⧸ T.comap T'.subtype) →
  Nat.card (T' ⧸ T.comap T'.subtype) = p ^ e →
  (¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
    ∃ f_w : ℕ, 1 ≤ f_w ∧
      ∃ φ : ↥(T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁) ⧸
              T₁.comap (T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁).subtype →+
            (Fin (m * f_w) → ZMod p),
        Function.Surjective φ) →
  (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) ∧
  (∀ x ∈ T', (p ^ (2 * c)) • x ∈ T) ∧
  e ≤ 2 * c) ∧
(∀ (α ιC : Type) (varDim baseDeg nD d0 : α → ℕ) (isKSimple : α → Prop)
   (validCyclic : α → ιC → Prop) (cyclicOrd : α → ιC → ℕ)
   (prodWithQuot : α → ιC → α) (orderControlled : α → ℕ → ℕ → Prop),
  (∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
    varDim (prodWithQuot A C) = 2 * varDim A ∧
    baseDeg (prodWithQuot A C) ≤ baseDeg A ∧
    1 ≤ cyclicOrd A C) →
  (∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
    ∀ p c : ℕ, Nat.Prime p → orderControlled (prodWithQuot A C) p c →
      ∃ (V : Type) (_ : AddCommGroup V) (T T' T₁ T₂ : AddSubgroup V),
        T ≤ T' ∧ T ≤ T₁ ∧ (∀ x ∈ T₁, (p ^ c) • x ∈ T) ∧
        T' ≤ T₂ ∧ (∀ x ∈ T₂, (p ^ c) • x ∈ T') ∧
        IsAddCyclic (T' ⧸ T.comap T'.subtype) ∧
        Nat.card (T' ⧸ T.comap T'.subtype) = p ^ ((cyclicOrd A C).factorization p) ∧
        (¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
          ∃ (W : Type) (_ : AddCommGroup W) (B₁ B₂ : AddSubgroup W)
            (r t f_w : ℕ) (π_w : V →+ (Fin (nD A * r) → W)),
            1 ≤ r ∧ 1 ≤ t ∧ 1 ≤ f_w ∧ r * t = d0 A ∧
            T₁.map π_w = AddSubgroup.pi Set.univ (fun _ => B₁) ∧
            T₂.map π_w = AddSubgroup.pi Set.univ (fun _ => B₂) ∧
            ∃ ψ : ↥(B₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ B₁) ⧸
                    B₁.comap (B₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ B₁).subtype →+
                  (Fin (t * f_w) → ZMod p),
              Function.Surjective ψ)) →
  ∀ A : α, ∀ C : ιC, isKSimple A → validCyclic A C →
    varDim (prodWithQuot A C) = 2 * varDim A ∧
    baseDeg (prodWithQuot A C) ≤ baseDeg A ∧
    1 ≤ cyclicOrd A C ∧
    ∀ p c : ℕ, Nat.Prime p → orderControlled (prodWithQuot A C) p c →
      ∃ (V : Type) (_ : AddCommGroup V) (T T' T₁ T₂ : AddSubgroup V),
        T ≤ T' ∧
        T ≤ T₁ ∧
        (∀ x ∈ T₁, (p ^ c) • x ∈ T) ∧
        T' ≤ T₂ ∧
        (∀ x ∈ T₂, (p ^ c) • x ∈ T') ∧
        IsAddCyclic (T' ⧸ T.comap T'.subtype) ∧
        Nat.card (T' ⧸ T.comap T'.subtype) = p ^ ((cyclicOrd A C).factorization p) ∧
        (¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
          ∃ f_w : ℕ, 1 ≤ f_w ∧
            ∃ φ : ↥(T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁) ⧸
                    T₁.comap (T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁).subtype →+
                  (Fin (nD A * d0 A * f_w) → ZMod p),
              Function.Surjective φ))) := by
  classical
  constructor
  · intro V _ T T' T₁ T₂ p c e m hp hm ht h1 ht' h2 cyc card obs
    have : NeZero p := ⟨hp.ne_zero⟩
    have hmain : ∀ x ∈ T₂, (p ^ c) • x ∈ T₁ := by
      by_contra h
      obtain ⟨w, hw, φ, hφ⟩ := obs h
      obtain ⟨q, hq, ker⟩ := cobalt_proj T₂ T₁ (p^c)
      let d : T₂ →+ T' := ((nsmulAddMonoidHom (p^c)).comp T₂.subtype).codRestrict T'
        (fun x => h2 x x.property)
      let f := (QuotientAddGroup.mk' (T.comap T'.subtype)).comp d
      obtain ⟨g, hg⟩ := cobalt_factor f.rangeRestrict (φ.comp q)
        (fun y => y.property.elim fun x hx => ⟨x, Subtype.ext hx⟩)
        (hφ.comp hq) (by
          intro x hx
          have hz : f x = 0 := congrArg Subtype.val hx
          have htmem : (p^c) • (x : V) ∈ T :=
            (QuotientAddGroup.eq_zero_iff (N := T.comap T'.subtype) (d x)).mp hz
          rw [AddMonoidHom.comp_apply, (ker x).mpr (ht htmem), map_zero])
      have := isAddCyclic_of_surjective g hg
      have bd := cobalt_bound (A := Fin (m*w) → ZMod p) hp.pos (by
        intro x
        ext i
        simp [nsmul_eq_mul])
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at bd
      have le := (Nat.pow_le_pow_iff_right (n := m*w) (m := 1) hp.one_lt).mp (by simpa using bd)
      nlinarith
    have hpow : ∀ x ∈ T', (p^(2*c)) • x ∈ T := by
      intro x hx
      rw [two_mul, pow_add, mul_smul]
      exact h1 _ (hmain x (ht' hx))
    refine ⟨hmain, hpow, (Nat.pow_le_pow_iff_right hp.one_lt).mp ?_⟩
    rw [← card]
    apply cobalt_bound (pow_pos hp.pos _)
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (T.comap T'.subtype) y
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hpow x x.property)
  · intro α ι dim deg nD d0 simple valid ord prod ctrl base loc A C ha hc
    obtain ⟨hd, hb, ho⟩ := base A C ha hc
    refine ⟨hd, hb, ho, ?_⟩
    intro p c hp hctrl
    obtain ⟨V, inst, T, T', T₁, T₂, h, h1, h2, h3, h4, h5, h6, obs⟩ :=
      loc A C ha hc p c hp hctrl
    refine ⟨V, inst, T, T', T₁, T₂, h, h1, h2, h3, h4, h5, h6, ?_⟩
    intro bad
    obtain ⟨W, ins, B₁, B₂, r, t, w, πw, _, _, hw, he, e1, e2, ψ, hψ⟩ := obs bad
    refine ⟨w, hw, ?_⟩
    have size : nD A * d0 A * w = nD A * r * (t*w) := by rw [← he]; ring
    rw [size]
    obtain ⟨q, hq, ker⟩ := cobalt_proj T₂ T₁ (p^c)
    obtain ⟨b, hbs, kb⟩ := cobalt_proj B₂ B₁ (p^c)
    let I := Fin (nD A * r)
    let J := Fin (t*w)
    let P (i : I) : T₂ →+ B₂ := ((Pi.evalAddMonoidHom (fun _ : I => W) i).comp
      (πw.comp T₂.subtype)).codRestrict B₂ (by
        intro x
        have hx : πw x ∈ T₂.map πw := ⟨x, x.property, rfl⟩
        rw [e2] at hx
        exact (AddSubgroup.mem_pi _).mp hx i (Set.mem_univ i))
    let E : I × J ≃ Fin (nD A * r * (t*w)) := finProdFinEquiv
    let g : T₂ →+ (Fin (nD A * r * (t*w)) → ZMod p) := {
      toFun := fun x k => ψ (b (P (E.symm k).1 x)) (E.symm k).2
      map_zero' := by funext k; rw [map_zero, map_zero b, map_zero ψ]; rfl
      map_add' := by intro x y; funext k; rw [map_add, map_add b, map_add ψ]; rfl }
    apply cobalt_factor q g hq
    · intro y
      choose u hu using fun i : I => (hψ.comp hbs) (fun j : J => y (E (i,j)))
      have hmem : (fun i => (u i : W)) ∈ T₂.map πw := by
        rw [e2]
        exact (AddSubgroup.mem_pi _).mpr (fun i _ => (u i).property)
      obtain ⟨x, hx, heq⟩ := hmem
      refine ⟨⟨x, hx⟩, ?_⟩
      funext k
      obtain ⟨⟨i,j⟩, rfl⟩ := E.surjective k
      have eq : P i ⟨x,hx⟩ = u i := Subtype.ext (congrFun heq i)
      change ψ (b (P (E.symm (E (i,j))).1 ⟨x,hx⟩)) (E.symm (E (i,j))).2 = _
      rw [E.symm_apply_apply, eq]
      exact congrFun (hu i) j
    · intro x hx
      have hm : πw ((p^c) • (x : V)) ∈ T₁.map πw := ⟨_, (ker x).mp hx, rfl⟩
      rw [e1, map_nsmul] at hm
      have hz (i : I) : b (P i x) = 0 :=
        (kb _).mpr ((AddSubgroup.mem_pi _).mp hm i (Set.mem_univ i))
      funext k
      change ψ (b (P (E.symm k).1 x)) (E.symm k).2 = 0
      rw [hz, map_zero]
      rfl
