import Mathlib

/-!
# Section 2: Right `𝔽_p[L]`-modules, Derivations on Cosets, and Explicit 2-Cocycle Tools

Original formalization of Section 2 of M. Yaşır Kızmaz,
*Berkovich's conjecture on noninner automorphisms of order p* (arXiv:2611.29482),
together with self-contained explicit 2-cocycle Shapiro formulas replacing outside
group cohomology dependencies.
-/

namespace BerkovichOuterOrder

open scoped BigOperators

section RightRep

/-- A right representation of a group `L` on an `𝔽_p`-vector space `M`. -/
structure RightRep (p : ℕ) (L : Type) [Group L] (M : Type)
    [AddCommGroup M] [Module (ZMod p) M] where
  act : L → (M →ₗ[ZMod p] M)
  act_one : act 1 = LinearMap.id
  act_mul : ∀ g h : L, act (g * h) = (act h).comp (act g)

namespace RightRep

variable {p : ℕ} {L : Type} [Group L] {M : Type} [AddCommGroup M] [Module (ZMod p) M]

@[simp]
lemma act_one_apply (ρ : RightRep p L M) (m : M) : ρ.act 1 m = m := by
  rw [ρ.act_one]; rfl

lemma act_mul_apply (ρ : RightRep p L M) (g h : L) (m : M) :
    ρ.act (g * h) m = ρ.act h (ρ.act g m) := by
  rw [ρ.act_mul]; rfl

@[simp]
lemma act_inv_act (ρ : RightRep p L M) (g : L) (m : M) :
    ρ.act g⁻¹ (ρ.act g m) = m := by
  rw [← ρ.act_mul_apply, mul_inv_cancel, ρ.act_one_apply]

@[simp]
lemma act_act_inv (ρ : RightRep p L M) (g : L) (m : M) :
    ρ.act g (ρ.act g⁻¹ m) = m := by
  rw [← ρ.act_mul_apply, inv_mul_cancel, ρ.act_one_apply]

lemma act_bijective (ρ : RightRep p L M) (g : L) : Function.Bijective (ρ.act g) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨ρ.act g⁻¹, fun m => ρ.act_inv_act g m, fun m => ρ.act_act_inv g m⟩

/-- The trivial right representation. -/
def trivial (p : ℕ) (L : Type) [Group L] (M : Type)
    [AddCommGroup M] [Module (ZMod p) M] : RightRep p L M where
  act _ := LinearMap.id
  act_one := rfl
  act_mul _ _ := rfl

/-- Restriction of a right representation to a subgroup. -/
def restrict (ρ : RightRep p L M) (H : Subgroup L) : RightRep p H M where
  act h := ρ.act h.1
  act_one := ρ.act_one
  act_mul g h := ρ.act_mul g.1 h.1

/-- Inflation of a right representation along a group homomorphism. -/
def inflate {R : Type} [Group R] (ρ : RightRep p L M) (φ : R →* L) : RightRep p R M where
  act r := ρ.act (φ r)
  act_one := by simp [ρ.act_one]
  act_mul g h := by simp [ρ.act_mul]

/-- The fixed-point subspace `M^L`. -/
def fixed (ρ : RightRep p L M) : Submodule (ZMod p) M :=
  { carrier := {m : M | ∀ g : L, ρ.act g m = m}
    zero_mem' := fun g => by rw [map_zero], add_mem' := fun ha hb g => by rw [map_add, ha g, hb g]
    smul_mem' := fun c m hm g => by rw [map_smul, hm g] }

@[simp]
lemma mem_fixed (ρ : RightRep p L M) (m : M) :
    m ∈ ρ.fixed ↔ ∀ g : L, ρ.act g m = m := Iff.rfl

/-- An `L`-invariant subspace of `M`. -/
def IsInv (ρ : RightRep p L M) (A : Submodule (ZMod p) M) : Prop :=
  ∀ g : L, ∀ m ∈ A, ρ.act g m ∈ A

/-- Subrepresentation on an invariant subspace. -/
def sub (ρ : RightRep p L M) (A : Submodule (ZMod p) M) (hA : ρ.IsInv A) :
    RightRep p L A where
  act g := (ρ.act g).restrict (fun x hx => hA g x hx)
  act_one := by ext ⟨x, hx⟩; exact ρ.act_one_apply x
  act_mul g h := by ext ⟨x, hx⟩; exact ρ.act_mul_apply g h x

/-- Quotient representation on `M ⧸ A`. -/
def quot (ρ : RightRep p L M) (A : Submodule (ZMod p) M) (hA : ρ.IsInv A) :
    RightRep p L (M ⧸ A) where
  act g := Submodule.mapQ A A (ρ.act g) (fun x hx => hA g x hx)
  act_one := by ext x; change Submodule.Quotient.mk (ρ.act 1 x) = Submodule.Quotient.mk x; rw [ρ.act_one_apply]
  act_mul g h := by
    ext x
    change Submodule.Quotient.mk (ρ.act (g * h) x) = Submodule.Quotient.mk (ρ.act h (ρ.act g x))
    rw [ρ.act_mul_apply]

@[simp]
lemma quot_act_mk (ρ : RightRep p L M) (A : Submodule (ZMod p) M) (hA : ρ.IsInv A)
    (g : L) (m : M) :
    (ρ.quot A hA).act g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρ.act g m) := rfl

/-- An equivariant isomorphism between two right representations. -/
structure Iso {N : Type} [AddCommGroup N] [Module (ZMod p) N]
    (ρ₁ : RightRep p L M) (ρ₂ : RightRep p L N) where
  equiv : M ≃ₗ[ZMod p] N
  map_act : ∀ g : L, ∀ m : M, equiv (ρ₁.act g m) = ρ₂.act g (equiv m)

def Iso.symm {N : Type} [AddCommGroup N] [Module (ZMod p) N]
    {ρ₁ : RightRep p L M} {ρ₂ : RightRep p L N} (e : Iso ρ₁ ρ₂) : Iso ρ₂ ρ₁ where
  equiv := e.equiv.symm
  map_act g n := by
    apply e.equiv.injective
    rw [e.equiv.apply_symm_apply, e.map_act, e.equiv.apply_symm_apply]

/-- The dual right representation on `M →ₗ[ZMod p] ZMod p`. -/
def dual (ρ : RightRep p L M) : RightRep p L (Module.Dual (ZMod p) M) where
  act g :=
    { toFun := fun φ => φ.comp (ρ.act g⁻¹)
      map_add' := fun φ ψ => by ext m; simp
      map_smul' := fun c φ => by ext m; simp }
  act_one := by ext φ m; simp
  act_mul g h := by ext φ m; simp [mul_inv_rev, ρ.act_mul_apply]

/-- The commutator (augmentation) submodule `[M, L] = span {m^g - m}`. -/
def commSub (ρ : RightRep p L M) : Submodule (ZMod p) M :=
  Submodule.span (ZMod p) {v : M | ∃ (m : M) (g : L), v = ρ.act g m - m}

lemma commSub_isInv (ρ : RightRep p L M) : ρ.IsInv ρ.commSub := by
  intro h v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨m, g, rfl⟩
    rw [map_sub]
    have h1 : ρ.act h (ρ.act g m) - ρ.act h m =
        (ρ.act (g * h) m - m) - (ρ.act h m - m) := by
      rw [ρ.act_mul_apply]; abel
    rw [h1]
    exact Submodule.sub_mem _
      (Submodule.subset_span ⟨m, g * h, rfl⟩)
      (Submodule.subset_span ⟨m, h, rfl⟩)
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Every nonzero `𝔽_p`-representation of a finite `p`-group has a nonzero fixed point. -/
lemma exists_ne_zero_fixed [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) [Nontrivial M] :
    ∃ m : M, m ≠ 0 ∧ m ∈ ρ.fixed := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  let _ : MulAction L M :=
    { smul := fun g m => ρ.act g⁻¹ m
      one_smul := fun m => by change ρ.act 1⁻¹ m = m; rw [inv_one, ρ.act_one_apply]
      mul_smul := fun g h m => by
        change ρ.act (g * h)⁻¹ m = ρ.act g⁻¹ (ρ.act h⁻¹ m)
        rw [mul_inv_rev, ρ.act_mul_apply] }
  have hmod : Nat.card M ≡ Nat.card (MulAction.fixedPoints L M) [MOD p] :=
    hL.card_modEq_card_fixedPoints M
  have hcardM : p ∣ Nat.card M := by
    have hdim : 0 < Module.finrank (ZMod p) M := Module.finrank_pos
    have hM : Fintype.card M = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) M :=
      Module.card_eq_pow_finrank (K := ZMod p) (V := M)
    rw [ZMod.card] at hM
    rw [Nat.card_eq_fintype_card, hM]
    exact dvd_pow_self p (by omega)
  have hcardFix : p ∣ Nat.card (MulAction.fixedPoints L M) :=
    (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hcardM
  have h0fix : (0 : M) ∈ MulAction.fixedPoints L M := by
    intro g; change ρ.act g⁻¹ 0 = 0; simp
  have hpos : 0 < Nat.card (MulAction.fixedPoints L M) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨0, h0fix⟩⟩, inferInstance⟩
  have hgt1 : 1 < Nat.card (MulAction.fixedPoints L M) := by
    have hle : p ≤ Nat.card (MulAction.fixedPoints L M) := Nat.le_of_dvd hpos hcardFix
    exact lt_of_lt_of_le (Fact.out : p.Prime).one_lt hle
  have : Nontrivial (MulAction.fixedPoints L M) :=
    (Finite.one_lt_card_iff_nontrivial).mp hgt1
  obtain ⟨⟨m, hm⟩, hne⟩ := exists_ne (⟨0, h0fix⟩ : MulAction.fixedPoints L M)
  refine ⟨m, fun h => hne (Subtype.ext h), fun g => ?_⟩
  have h1 : ρ.act g⁻¹⁻¹ m = m := hm g⁻¹
  simpa using h1

/-- Every nonzero `𝔽_p`-representation of a finite `p`-group admits a nonzero invariant functional. -/
lemma exists_ne_zero_inv_dual [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) [Nontrivial M] :
    ∃ φ : Module.Dual (ZMod p) M, φ ≠ 0 ∧ ∀ g : L, ∀ m : M, φ (ρ.act g m) = φ m := by
  classical
  have : Nontrivial (Module.Dual (ZMod p) M) := by
    have hpos : 0 < Module.finrank (ZMod p) M := Module.finrank_pos
    have hdual : Module.finrank (ZMod p) (Module.Dual (ZMod p) M) = Module.finrank (ZMod p) M :=
      Subspace.dual_finrank_eq
    exact Module.nontrivial_of_finrank_pos (hdual ▸ hpos)
  have : Finite (Module.Dual (ZMod p) M) :=
    Finite.of_injective (fun φ : Module.Dual (ZMod p) M => (φ : M → ZMod p)) DFunLike.coe_injective
  obtain ⟨φ, hφ0, hφfix⟩ := exists_ne_zero_fixed hL ρ.dual
  refine ⟨φ, hφ0, fun g m => ?_⟩
  have h := congrArg (fun ψ => ψ m) (hφfix g⁻¹)
  simpa [dual] using h

lemma commSub_lt_top [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) [Nontrivial M] :
    ρ.commSub < ⊤ := by
  obtain ⟨φ, hφ0, hφinv⟩ := exists_ne_zero_inv_dual hL ρ
  have hle : ρ.commSub ≤ LinearMap.ker φ := by
    rw [commSub, Submodule.span_le]
    rintro _ ⟨m, g, rfl⟩
    simp [LinearMap.mem_ker, hφinv g m]
  exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr (by
    intro htop
    apply hφ0
    ext m
    have hm : m ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hm))

end RightRep

end RightRep

section Derivations

variable {p : ℕ} {L : Type} [Group L] {M : Type} [AddCommGroup M] [Module (ZMod p) M]

/-- The `𝔽_p`-subspace of derivations `d : L → M` satisfying `d(gh) = d(g)^h + d(h)`. -/
def Der (ρ : RightRep p L M) : Submodule (ZMod p) (L → M) :=
  { carrier := {d : L → M | ∀ g h : L, d (g * h) = ρ.act h (d g) + d h}
    zero_mem' := fun g h => by simp, add_mem' := fun {a b} ha hb g h => by
      change a (g * h) + b (g * h) = ρ.act h (a g + b g) + (a h + b h)
      rw [ha g h, hb g h, map_add]
      abel
    smul_mem' := fun c {d} hd g h => by
      change c • d (g * h) = ρ.act h (c • d g) + c • d h
      rw [hd g h, map_smul, smul_add] }

@[simp]
lemma mem_der (ρ : RightRep p L M) (d : L → M) :
    d ∈ Der ρ ↔ ∀ g h : L, d (g * h) = ρ.act h (d g) + d h := Iff.rfl

lemma der_one (ρ : RightRep p L M) {d : L → M} (hd : d ∈ Der ρ) : d 1 = 0 := by
  have h := hd 1 1
  simp only [mul_one, ρ.act_one_apply] at h
  have h2 : d 1 + 0 = d 1 + d 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

/-- The principal derivation map `m ↦ (g ↦ m^g - m)`. -/
def princMap (ρ : RightRep p L M) : M →ₗ[ZMod p] Der ρ where
  toFun m := ⟨fun g => ρ.act g m - m, fun g h => by
    dsimp only; rw [ρ.act_mul_apply, map_sub]; abel⟩
  map_add' a b := by ext g; simp [map_add]; abel
  map_smul' c a := by ext g; simp [map_smul, smul_sub]

lemma ker_princMap (ρ : RightRep p L M) : LinearMap.ker (princMap ρ) = ρ.fixed := by
  ext m
  simp only [LinearMap.mem_ker, RightRep.mem_fixed, Subtype.ext_iff, funext_iff]
  change (∀ g : L, ρ.act g m - m = 0) ↔ ∀ g : L, ρ.act g m = m
  simp [sub_eq_zero]

/-- `b_L(M) = dim Der(L, M) - dim M`. -/
noncomputable def bVal (ρ : RightRep p L M) : ℤ :=
  (Module.finrank (ZMod p) (Der ρ) : ℤ) - (Module.finrank (ZMod p) M : ℤ)

/-- `h_L(M) = dim Der(L, M) + dim M^L - dim M = dim H^1(L, M)`. -/
noncomputable def hVal (ρ : RightRep p L M) : ℕ :=
  Module.finrank (ZMod p) (Der ρ) + Module.finrank (ZMod p) ρ.fixed - Module.finrank (ZMod p) M

lemma finrank_sub_fixed_le_der [Fact p.Prime] [Finite L] [Finite M] (ρ : RightRep p L M) :
    Module.finrank (ZMod p) M ≤
      Module.finrank (ZMod p) (Der ρ) + Module.finrank (ZMod p) ρ.fixed := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (princMap ρ)
  rw [ker_princMap] at h1
  have h2 : Module.finrank (ZMod p) (LinearMap.range (princMap ρ)) ≤
      Module.finrank (ZMod p) (Der ρ) := Submodule.finrank_le _
  omega

lemma hVal_coe [Fact p.Prime] [Finite L] [Finite M] (ρ : RightRep p L M) :
    (hVal ρ : ℤ) = bVal ρ + (Module.finrank (ZMod p) ρ.fixed : ℤ) := by
  have h := finrank_sub_fixed_le_der ρ
  unfold hVal bVal
  omega

lemma hVal_eq_zero_iff [Fact p.Prime] [Finite L] [Finite M] (ρ : RightRep p L M) :
    hVal ρ = 0 ↔ ∀ d ∈ Der ρ, ∃ m : M, ∀ g : L, d g = ρ.act g m - m := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (princMap ρ)
  rw [ker_princMap] at h1
  have hle : Module.finrank (ZMod p) (LinearMap.range (princMap ρ)) ≤
      Module.finrank (ZMod p) (Der ρ) := Submodule.finrank_le _
  have h0 : hVal ρ = 0 ↔ LinearMap.range (princMap ρ) = ⊤ := by
    rw [Submodule.eq_top_iff_finrank_eq]
    unfold hVal
    omega
  rw [h0, Submodule.eq_top_iff']
  constructor
  · intro h d hd
    obtain ⟨m, hm⟩ := h ⟨d, hd⟩
    exact ⟨m, fun g => (congrArg (fun x : Der ρ => x.1 g) hm).symm⟩
  · intro h ⟨d, hd⟩
    obtain ⟨m, hm⟩ := h d hd
    exact ⟨m, Subtype.ext (funext fun g => (hm g).symm)⟩

/-- Isomorphic right representations have isomorphic derivation spaces and equal `bVal`/`hVal`. -/
def derEquivOfIso {N : Type} [AddCommGroup N] [Module (ZMod p) N]
    {ρ₁ : RightRep p L M} {ρ₂ : RightRep p L N} (e : RightRep.Iso ρ₁ ρ₂) :
    Der ρ₁ ≃ₗ[ZMod p] Der ρ₂ where
  toFun d := ⟨fun g => e.equiv (d.1 g), fun g h => by
    dsimp only; rw [d.2 g h, map_add, e.map_act]⟩
  invFun d := ⟨fun g => e.equiv.symm (d.1 g), fun g h => by
    dsimp only
    rw [d.2 g h, map_add]
    exact congrArg (· + e.equiv.symm (d.1 h)) (e.symm.map_act h (d.1 g))⟩
  left_inv d := by ext g; simp
  right_inv d := by ext g; simp
  map_add' a b := by ext g; simp
  map_smul' c a := by ext g; simp

lemma bVal_of_iso {N : Type} [AddCommGroup N] [Module (ZMod p) N]
    {ρ₁ : RightRep p L M} {ρ₂ : RightRep p L N} (e : RightRep.Iso ρ₁ ρ₂) :
    bVal ρ₁ = bVal ρ₂ := by
  unfold bVal
  rw [(derEquivOfIso e).finrank_eq, e.equiv.finrank_eq]

lemma hVal_of_iso {N : Type} [AddCommGroup N] [Module (ZMod p) N]
    {ρ₁ : RightRep p L M} {ρ₂ : RightRep p L N} (e : RightRep.Iso ρ₁ ρ₂) :
    hVal ρ₁ = hVal ρ₂ := by
  unfold hVal
  have hfix : ρ₁.fixed ≃ₗ[ZMod p] ρ₂.fixed :=
    { toFun := fun m => ⟨e.equiv m.1, fun g => by rw [← e.map_act, m.2 g]⟩
      invFun := fun n => ⟨e.equiv.symm n.1, fun g => by
        exact (e.symm.map_act g n.1).symm.trans (congrArg e.equiv.symm (n.2 g))⟩
      left_inv := fun m => by ext; simp
      right_inv := fun n => by ext; simp
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  rw [(derEquivOfIso e).finrank_eq, hfix.finrank_eq, e.equiv.finrank_eq]

/-- Projection map `Der(L, M) → Der(L, M/A)` for an invariant submodule `A`. -/
def derQuotMap (ρ : RightRep p L M) (A : Submodule (ZMod p) M) (hA : ρ.IsInv A) :
    Der ρ →ₗ[ZMod p] Der (ρ.quot A hA) where
  toFun d := ⟨fun g => Submodule.Quotient.mk (d.1 g), fun g h => by
    dsimp only; rw [d.2 g h]; rfl⟩
  map_add' a b := by ext g; rfl
  map_smul' c a := by ext g; rfl

/-- Subadditivity of `b_L` on short exact sequences, with equality iff derivations lift. -/
lemma bVal_le_sub_add_quot [Fact p.Prime] [Finite L] [Finite M]
    (ρ : RightRep p L M) (A : Submodule (ZMod p) M) (hA : ρ.IsInv A) :
    bVal ρ ≤ bVal (ρ.sub A hA) + bVal (ρ.quot A hA) ∧
      (bVal ρ = bVal (ρ.sub A hA) + bVal (ρ.quot A hA) ↔
        Function.Surjective (derQuotMap ρ A hA)) := by
  have hker : LinearMap.ker (derQuotMap ρ A hA) ≃ₗ[ZMod p] Der (ρ.sub A hA) :=
    { toFun := fun d => ⟨fun g => ⟨d.1.1 g, by
        have h0 := congrArg (fun x : Der (ρ.quot A hA) => x.1 g) d.2
        exact (Submodule.Quotient.mk_eq_zero A).mp h0⟩, fun g h => by
        ext; exact d.1.2 g h⟩
      invFun := fun d => ⟨⟨fun g => (d.1 g).1, fun g h =>
        congrArg Subtype.val (d.2 g h)⟩, by
        ext g
        change Submodule.Quotient.mk ((d.1 g).1) = 0
        exact (Submodule.Quotient.mk_eq_zero A).mpr (d.1 g).2⟩
      left_inv := fun d => by ext g; rfl
      right_inv := fun d => by ext g; rfl
      map_add' := fun a b => by ext g; rfl
      map_smul' := fun c a => by ext g; rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker (derQuotMap ρ A hA)
  rw [hker.finrank_eq] at hrn
  have hM := Submodule.finrank_quotient_add_finrank A
  have hle : Module.finrank (ZMod p) (LinearMap.range (derQuotMap ρ A hA)) ≤
      Module.finrank (ZMod p) (Der (ρ.quot A hA)) := Submodule.finrank_le _
  unfold bVal
  constructor
  · omega
  · rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq]
    omega

end Derivations

/-! ### Induced Coset Module and Lemma 2.1 (`restriction`) -/

section Cosets

variable {p : ℕ} {L : Type} [Group L] {M : Type} [AddCommGroup M] [Module (ZMod p) M]

/-- The induced right representation on `T = (L ⧸ H) → M` with `f^g(x) = f(gx)^g`. -/
def cosetRep (ρ : RightRep p L M) (H : Subgroup L) : RightRep p L ((L ⧸ H) → M) where
  act g :=
    { toFun := fun f x => ρ.act g (f (g • x))
      map_add' := fun f₁ f₂ => by ext x; simp [map_add]
      map_smul' := fun c f => by ext x; simp [map_smul] }
  act_one := by ext f x; simp
  act_mul g h := by
    ext f x
    change ρ.act (g * h) (f ((g * h) • x)) = ρ.act h (ρ.act g (f (g • (h • x))))
    rw [ρ.act_mul_apply, mul_smul]

/-- Constant-function inclusion `η : M → T`. -/
def etaMap (p : ℕ) (L : Type) [Group L] (H : Subgroup L) (M : Type)
    [AddCommGroup M] [Module (ZMod p) M] : M →ₗ[ZMod p] ((L ⧸ H) → M) where
  toFun m _ := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma etaMap_equivariant (ρ : RightRep p L M) (H : Subgroup L) (g : L) (m : M) :
    (cosetRep ρ H).act g (etaMap p L H M m) = etaMap p L H M (ρ.act g m) := rfl

lemma etaRange_isInv (ρ : RightRep p L M) (H : Subgroup L) :
    (cosetRep ρ H).IsInv (LinearMap.range (etaMap p L H M)) := by
  rintro g _ ⟨m, rfl⟩
  exact ⟨ρ.act g m, rfl⟩

/-- Summation map `ε : T → M`. -/
def epsMap (p : ℕ) (L : Type) [Group L] (H : Subgroup L) [Fintype (L ⧸ H)]
    (M : Type) [AddCommGroup M] [Module (ZMod p) M] : ((L ⧸ H) → M) →ₗ[ZMod p] M where
  toFun f := ∑ x : L ⧸ H, f x
  map_add' f₁ f₂ := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

/-- The trivial left coset `1 * H ∈ L ⧸ H`. -/
def baseCoset (H : Subgroup L) : L ⧸ H := ((1 : L) : L ⧸ H)

lemma smul_baseCoset (H : Subgroup L) (g : L) : g • baseCoset H = (g : L ⧸ H) := by
  change ((g * 1 : L) : L ⧸ H) = (g : L ⧸ H)
  rw [mul_one]

lemma smul_baseCoset_of_mem (H : Subgroup L) {u : L} (hu : u ∈ H) :
    u • baseCoset H = baseCoset H := by
  rw [smul_baseCoset]
  exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hu)

lemma epsMap_equivariant (ρ : RightRep p L M) (H : Subgroup L) [Fintype (L ⧸ H)]
    (g : L) (f : (L ⧸ H) → M) :
    epsMap p L H M ((cosetRep ρ H).act g f) = ρ.act g (epsMap p L H M f) := by
  simp only [epsMap, LinearMap.coe_mk, AddHom.coe_mk, cosetRep, map_sum]
  exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)

/-- Choose left coset representatives `r_x ∈ x` with `r_{baseCoset} = 1`. -/
noncomputable def cosetRepElem (H : Subgroup L) (x : L ⧸ H) : L :=
  letI := Classical.decEq (L ⧸ H)
  if x = baseCoset H then 1 else Quotient.out x

lemma cosetRepElem_base (H : Subgroup L) : cosetRepElem H (baseCoset H) = 1 := by
  simp [cosetRepElem]

lemma cosetRepElem_mk (H : Subgroup L) (x : L ⧸ H) :
    QuotientGroup.mk (s := H) (cosetRepElem H x) = x := by
  unfold cosetRepElem
  split_ifs with hx
  · rw [hx]; rfl
  · exact Quotient.out_eq x

/-- The cocycle `n(g, x) = r_{gx}⁻¹ * g * r_x ∈ H`. -/
noncomputable def cosetFactor (H : Subgroup L) (g : L) (x : L ⧸ H) : H :=
  ⟨(cosetRepElem H (g • x))⁻¹ * g * cosetRepElem H x, by
    have h1 : QuotientGroup.mk (s := H) (g * cosetRepElem H x) = g • x := by
      change g • QuotientGroup.mk (s := H) (cosetRepElem H x) = g • x
      rw [cosetRepElem_mk]
    have h2 : QuotientGroup.mk (s := H) (cosetRepElem H (g • x)) = g • x := cosetRepElem_mk H (g • x)
    have h3 : QuotientGroup.mk (s := H) (cosetRepElem H (g • x)) =
        QuotientGroup.mk (s := H) (g * cosetRepElem H x) := h2.trans h1.symm
    rw [QuotientGroup.eq] at h3
    simpa [mul_assoc] using h3⟩

lemma cosetFactor_mul (H : Subgroup L) (g h : L) (x : L ⧸ H) :
    cosetFactor H (g * h) x = cosetFactor H g (h • x) * cosetFactor H h x := by
  ext
  simp [cosetFactor, mul_smul, mul_assoc]

lemma cosetFactor_mem (H : Subgroup L) (u : H) :
    cosetFactor H u.1 (baseCoset H) = u := by
  ext
  simp [cosetFactor, smul_baseCoset_of_mem H u.2, cosetRepElem_base]

/-- Formula (1): lifting a derivation `d : H → M` to `Δ : L → T`. -/
noncomputable def cosetLiftDer (ρ : RightRep p L M) (H : Subgroup L)
    (d : Der (ρ.restrict H)) : Der (cosetRep ρ H) where
  val g x := ρ.act (cosetRepElem H x)⁻¹ (d.1 (cosetFactor H g x))
  property g h := by
    ext x
    change ρ.act (cosetRepElem H x)⁻¹ (d.1 (cosetFactor H (g * h) x)) =
      ρ.act h (ρ.act (cosetRepElem H (h • x))⁻¹ (d.1 (cosetFactor H g (h • x)))) +
      ρ.act (cosetRepElem H x)⁻¹ (d.1 (cosetFactor H h x))
    rw [cosetFactor_mul, d.2, map_add]
    congr 1
    change ρ.act (cosetRepElem H x)⁻¹
        (ρ.act (cosetFactor H h x).1 (d.1 (cosetFactor H g (h • x)))) =
      ρ.act h (ρ.act (cosetRepElem H (h • x))⁻¹ (d.1 (cosetFactor H g (h • x))))
    rw [← ρ.act_mul_apply, ← ρ.act_mul_apply]
    congr 1
    simp [cosetFactor, mul_assoc]

/-- Evaluation map `Der(L, T) → Der(H, M)`, `Δ ↦ (u ↦ Δ(u)(baseCoset H))`. -/
def cosetEvalMap (ρ : RightRep p L M) (H : Subgroup L) :
    Der (cosetRep ρ H) →ₗ[ZMod p] Der (ρ.restrict H) where
  toFun Δ := ⟨fun u => Δ.1 u.1 (baseCoset H), fun u v => by
    dsimp only
    have hv : v.1 • baseCoset H = baseCoset H := smul_baseCoset_of_mem H v.2
    have h := congrFun (Δ.2 u.1 v.1) (baseCoset H)
    simpa [cosetRep, hv, RightRep.restrict] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Lemma 2.1(i): Evaluation is surjective and `b_L(T) = b_H(M)`. -/
lemma bVal_cosetRep [Fact p.Prime] [Finite L] [Finite M]
    (ρ : RightRep p L M) (H : Subgroup L) :
    Function.Surjective (cosetEvalMap ρ H) ∧
      bVal (cosetRep ρ H) = bVal (ρ.restrict H) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  have : Fintype (L ⧸ H) := Fintype.ofFinite (L ⧸ H)
  have hsurj : Function.Surjective (cosetEvalMap ρ H) := by
    intro d
    refine ⟨cosetLiftDer ρ H d, ?_⟩
    ext u
    simp [cosetEvalMap, cosetLiftDer, cosetRepElem_base, cosetFactor_mem]
  let Z0 : Submodule (ZMod p) ((L ⧸ H) → M) :=
    { carrier := {f | f (baseCoset H) = 0}
      zero_mem' := rfl, add_mem' := fun {a b} ha hb => by
        change a (baseCoset H) + b (baseCoset H) = 0; rw [ha, hb, add_zero]
      smul_mem' := fun c {f} hf => by
        change c • f (baseCoset H) = 0; rw [hf, smul_zero] }
  let φ : Z0 →ₗ[ZMod p] LinearMap.ker (cosetEvalMap ρ H) :=
    { toFun := fun f => ⟨princMap (cosetRep ρ H) f.1, by
        ext u
        have hu : u.1 • baseCoset H = baseCoset H := smul_baseCoset_of_mem H u.2
        change ρ.act u.1 (f.1 (u.1 • baseCoset H)) - f.1 (baseCoset H) = 0
        rw [hu, f.2, map_zero, sub_self]⟩
      map_add' := fun a b => by ext g x; simp [princMap]; abel
      map_smul' := fun c a => by ext g x; simp [princMap] }
  have hφ_inj : Function.Injective φ := by
    intro f₁ f₂ h
    have h0 : f₁.1 - f₂.1 ∈ (cosetRep ρ H).fixed := by
      rw [← ker_princMap, LinearMap.mem_ker]
      ext g x
      have hgx := congrArg (fun d : LinearMap.ker (cosetEvalMap ρ H) => d.1.1 g x) h
      change ρ.act g (f₁.1 (g • x)) - f₁.1 x = ρ.act g (f₂.1 (g • x)) - f₂.1 x at hgx
      change ρ.act g (f₁.1 (g • x) - f₂.1 (g • x)) - (f₁.1 x - f₂.1 x) = 0
      rw [map_sub]
      calc ρ.act g (f₁.1 (g • x)) - ρ.act g (f₂.1 (g • x)) - (f₁.1 x - f₂.1 x)
          = (ρ.act g (f₁.1 (g • x)) - f₁.1 x) - (ρ.act g (f₂.1 (g • x)) - f₂.1 x) := by abel
        _ = 0 := sub_eq_zero.mpr hgx
    ext x
    have h1 := congrFun (h0 (cosetRepElem H x)) (baseCoset H)
    have hx : cosetRepElem H x • baseCoset H = x := by
      rw [smul_baseCoset]; exact cosetRepElem_mk H x
    change ρ.act (cosetRepElem H x) (f₁.1 (cosetRepElem H x • baseCoset H) -
      f₂.1 (cosetRepElem H x • baseCoset H)) = f₁.1 (baseCoset H) - f₂.1 (baseCoset H) at h1
    rw [hx, f₁.2, f₂.2, sub_self] at h1
    have h2 := congrArg (ρ.act (cosetRepElem H x)⁻¹) h1
    rw [ρ.act_inv_act, map_zero] at h2
    exact sub_eq_zero.mp h2
  have hφ_surj : Function.Surjective φ := by
    intro ⟨Δ, hΔ⟩
    let f : (L ⧸ H) → M := fun x =>
      ρ.act (cosetRepElem H x)⁻¹ (Δ.1 (cosetRepElem H x) (baseCoset H))
    have hf1 : f (baseCoset H) = 0 := by
      simp only [f, cosetRepElem_base, inv_one, ρ.act_one_apply]
      exact congrFun (der_one (cosetRep ρ H) Δ.2) (baseCoset H)
    refine ⟨⟨f, hf1⟩, ?_⟩
    ext g x
    have heq : g * cosetRepElem H x = cosetRepElem H (g • x) * (cosetFactor H g x).1 := by
      simp [cosetFactor, mul_assoc]
    have hL1 := congrFun (Δ.2 g (cosetRepElem H x)) (baseCoset H)
    have hL2 := congrFun (Δ.2 (cosetRepElem H (g • x)) (cosetFactor H g x).1) (baseCoset H)
    rw [heq] at hL1
    have hrx : cosetRepElem H x • baseCoset H = x := by
      rw [smul_baseCoset, cosetRepElem_mk]
    have hn1 : (cosetFactor H g x).1 • baseCoset H = baseCoset H :=
      smul_baseCoset_of_mem H (cosetFactor H g x).2
    have hΔn : Δ.1 (cosetFactor H g x).1 (baseCoset H) = 0 :=
      congrArg (fun d : Der (ρ.restrict H) => d.1 (cosetFactor H g x)) hΔ
    change Δ.1 (cosetRepElem H (g • x) * (cosetFactor H g x).1) (baseCoset H) =
        ρ.act (cosetRepElem H x) (Δ.1 g (cosetRepElem H x • baseCoset H)) +
        Δ.1 (cosetRepElem H x) (baseCoset H) at hL1
    change Δ.1 (cosetRepElem H (g • x) * (cosetFactor H g x).1) (baseCoset H) =
        ρ.act (cosetFactor H g x).1
          (Δ.1 (cosetRepElem H (g • x)) ((cosetFactor H g x).1 • baseCoset H)) +
        Δ.1 (cosetFactor H g x).1 (baseCoset H) at hL2
    rw [hrx] at hL1
    rw [hn1, hΔn, add_zero] at hL2
    have hcomb := hL1.symm.trans hL2
    have h3 := congrArg (ρ.act (cosetRepElem H x)⁻¹) hcomb
    rw [map_add, ρ.act_inv_act, ← ρ.act_mul_apply] at h3
    have hfac : (cosetFactor H g x).1 * (cosetRepElem H x)⁻¹ = (cosetRepElem H (g • x))⁻¹ * g := by
      simp [cosetFactor, mul_assoc]
    rw [hfac, ρ.act_mul_apply] at h3
    change ρ.act g (f (g • x)) - f x = Δ.1 g x
    simp only [f]
    exact (eq_sub_of_add_eq h3).symm
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker (cosetEvalMap ρ H)) =
      Module.finrank (ZMod p) Z0 := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).finrank_eq.symm
  let ev1 : ((L ⧸ H) → M) →ₗ[ZMod p] M := LinearMap.proj (baseCoset H)
  have hev1_surj : Function.Surjective ev1 := fun m => ⟨fun _ => m, rfl⟩
  have hrn_ev := LinearMap.finrank_range_add_finrank_ker ev1
  rw [LinearMap.range_eq_top.mpr hev1_surj, finrank_top] at hrn_ev
  have hZ0_eq : LinearMap.ker ev1 = Z0 := rfl
  rw [hZ0_eq] at hrn_ev
  have hrn_eval := LinearMap.finrank_range_add_finrank_ker (cosetEvalMap ρ H)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker_dim] at hrn_eval
  refine ⟨hsurj, ?_⟩
  unfold bVal
  omega

/-- The subspace `T_U = span {φ · v | φ ∈ U, v ∈ M}` of `T = (L ⧸ H) → M`. -/
def tensSub (p : ℕ) {X : Type} (M : Type) [AddCommGroup M] [Module (ZMod p) M]
    (U : Submodule (ZMod p) (X → ZMod p)) : Submodule (ZMod p) (X → M) :=
  Submodule.span (ZMod p) {f : X → M | ∃ φ ∈ U, ∃ v : M, f = fun x => φ x • v}

/-- Scalar permutation representation of `L` on `X → ZMod p` for `X = L ⧸ H`. -/
def scalarCosetRep (p : ℕ) (L : Type) [Group L] (H : Subgroup L) :
    RightRep p L ((L ⧸ H) → ZMod p) :=
  cosetRep (RightRep.trivial p L (ZMod p)) H

lemma tensSub_isInv (ρ : RightRep p L M) (H : Subgroup L)
    (U : Submodule (ZMod p) ((L ⧸ H) → ZMod p))
    (hU : (scalarCosetRep p L H).IsInv U) :
    (cosetRep ρ H).IsInv (tensSub p M U) := by
  intro g f hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨φ, hφ, v, rfl⟩
    have hact : (cosetRep ρ H).act g (fun x => φ x • v) =
        fun x => ((scalarCosetRep p L H).act g φ) x • (ρ.act g v) := by
      ext x; simp [cosetRep, scalarCosetRep, RightRep.trivial, map_smul]
    rw [hact]
    exact Submodule.subset_span ⟨(scalarCosetRep p L H).act g φ, hU g φ hφ, ρ.act g v, rfl⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

lemma tensSub_mono {X : Type} {U₁ U₂ : Submodule (ZMod p) (X → ZMod p)} (h : U₁ ≤ U₂) :
    tensSub p M U₁ ≤ tensSub p M U₂ :=
  Submodule.span_mono (by rintro f ⟨φ, hφ, v, rfl⟩; exact ⟨φ, h hφ, v, rfl⟩)

lemma tensSub_bot {X : Type} : tensSub p M (⊥ : Submodule (ZMod p) (X → ZMod p)) = ⊥ := by
  rw [eq_bot_iff, tensSub, Submodule.span_le]
  rintro f ⟨φ, hφ, v, rfl⟩
  rw [Submodule.mem_bot] at hφ
  subst hφ
  have h0 : (fun x : X => (0 : X → ZMod p) x • v) = 0 := by ext; simp
  rw [h0]
  exact Submodule.zero_mem _

lemma tensSub_top {X : Type} [Fintype X] [DecidableEq X] :
    tensSub p M (⊤ : Submodule (ZMod p) (X → ZMod p)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ x : X, (fun y : X => (if y = x then (1 : ZMod p) else 0) • f x) := by
    ext y
    simp [Finset.sum_apply]
  rw [hf]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.subset_span ⟨fun y => if y = x then 1 else 0, Submodule.mem_top, f x, rfl⟩

/-- Key filtration bound: for `U₁ ≤ U₂` invariant subspaces of `(L ⧸ H) → ZMod p`,
    `b_L(T_{U₂} / T_{U₁}) ≤ (dim U₂ - dim U₁) * b_L(M)`. -/
lemma bVal_tensSub_quot_le [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) (H : Subgroup L) :
    ∀ k : ℕ, ∀ (U₁ U₂ : Submodule (ZMod p) ((L ⧸ H) → ZMod p))
      (hU₁ : (scalarCosetRep p L H).IsInv U₁) (hU₂ : (scalarCosetRep p L H).IsInv U₂)
      (_hle : U₁ ≤ U₂),
      Module.finrank (ZMod p) U₂ - Module.finrank (ZMod p) U₁ = k →
      let T₁ : Submodule (ZMod p) (tensSub p M U₂) :=
        (tensSub p M U₁).comap (tensSub p M U₂).subtype
      bVal (((cosetRep ρ H).sub (tensSub p M U₂) (tensSub_isInv ρ H U₂ hU₂)).quot T₁
        (fun g x hx => tensSub_isInv ρ H U₁ hU₁ g x.1 hx)) ≤
        (k : ℤ) * bVal ρ := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  have : Fintype (L ⧸ H) := Fintype.ofFinite (L ⧸ H)
  intro k
  induction k with
  | zero =>
    intro U₁ U₂ hU₁ hU₂ hle hk
    have hdim_eq : Module.finrank (ZMod p) U₁ = Module.finrank (ZMod p) U₂ := by
      have hle_dim : Module.finrank (ZMod p) U₁ ≤ Module.finrank (ZMod p) U₂ :=
        Submodule.finrank_mono hle
      omega
    have hUeq : U₁ = U₂ := Submodule.eq_of_le_of_finrank_eq hle hdim_eq
    subst hUeq
    -- Quotient is trivial (subsingleton), so bVal = 0
    let T₁ : Submodule (ZMod p) (tensSub p M U₁) :=
      (tensSub p M U₁).comap (tensSub p M U₁).subtype
    have hT1 : T₁ = ⊤ := by ext ⟨x, hx⟩; simp [T₁]
    have hsubQ : Subsingleton (tensSub p M U₁ ⧸ T₁) := by
      rw [hT1]; infer_instance
    have hsubDer : Subsingleton (Der (((cosetRep ρ H).sub (tensSub p M U₁)
        (tensSub_isInv ρ H U₁ hU₁)).quot T₁ (fun g x hx => tensSub_isInv ρ H U₁ hU₁ g x.1 hx))) :=
      ⟨fun a b => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
    have h1 : Module.finrank (ZMod p) (Der (((cosetRep ρ H).sub (tensSub p M U₁)
        (tensSub_isInv ρ H U₁ hU₁)).quot T₁ (fun g x hx => tensSub_isInv ρ H U₁ hU₁ g x.1 hx))) = 0 :=
      @Module.finrank_zero_of_subsingleton (ZMod p) _ _ _ _ _ hsubDer
    have h2 : Module.finrank (ZMod p) (tensSub p M U₁ ⧸ T₁) = 0 :=
      @Module.finrank_zero_of_subsingleton (ZMod p) _ _ _ _ _ hsubQ
    change bVal (((cosetRep ρ H).sub (tensSub p M U₁)
        (tensSub_isInv ρ H U₁ hU₁)).quot T₁ (fun g x hx => tensSub_isInv ρ H U₁ hU₁ g x.1 hx)) ≤ _
    simp [bVal, h1, h2]
  | succ k ih =>
    intro U₁ U₂ hU₁ hU₂ hle hk
    have hlt : U₁ < U₂ := lt_of_le_of_ne hle (by
      rintro rfl; simp at hk)
    -- Find a nonzero fixed point in U₂ / U₁
    let U₁sub : Submodule (ZMod p) U₂ := U₁.comap U₂.subtype
    have hU₁sub_inv : ((scalarCosetRep p L H).sub U₂ hU₂).IsInv U₁sub :=
      fun g x hx => hU₁ g x.1 hx
    have hU₁sub_lt : U₁sub < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hlt.ne
      apply le_antisymm hle
      intro x hx
      have : (⟨x, hx⟩ : U₂) ∈ U₁sub := htop ▸ Submodule.mem_top
      exact this
    have : Nontrivial (U₂ ⧸ U₁sub) := Submodule.Quotient.nontrivial_iff.mpr hU₁sub_lt.ne
    obtain ⟨qφ, hqφ0, hqφfix⟩ := RightRep.exists_ne_zero_fixed hL
      (((scalarCosetRep p L H).sub U₂ hU₂).quot U₁sub hU₁sub_inv)
    obtain ⟨⟨φ, hφU₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective U₁sub qφ
    have hφ_not_U₁ : φ ∉ U₁ := by
      intro hmem
      apply hqφ0
      exact (Submodule.Quotient.mk_eq_zero U₁sub).mpr hmem
    have hφ_inv : ∀ g : L, (scalarCosetRep p L H).act g φ - φ ∈ U₁ := by
      intro g
      have hg := hqφfix g
      change Submodule.Quotient.mk (⟨(scalarCosetRep p L H).act g φ, hU₂ g φ hφU₂⟩ : U₂) =
        Submodule.Quotient.mk ⟨φ, hφU₂⟩ at hg
      rw [Submodule.Quotient.eq] at hg
      exact hg
    -- Define U' = U₁ ⊔ span {φ}
    let U' : Submodule (ZMod p) ((L ⧸ H) → ZMod p) := U₁ ⊔ Submodule.span (ZMod p) {φ}
    have hU₁_le_U' : U₁ ≤ U' := le_sup_left
    have hU'_le_U₂ : U' ≤ U₂ := sup_le hle (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hφU₂)
    have hU'_inv : (scalarCosetRep p L H).IsInv U' := by
      intro g ψ hψ
      rcases Submodule.mem_sup.mp hψ with ⟨u, hu, w, hw, rfl⟩
      rw [map_add]
      refine Submodule.add_mem _ (hU₁_le_U' (hU₁ g u hu)) ?_
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      rw [map_smul]
      have hdecomp : (scalarCosetRep p L H).act g φ = ((scalarCosetRep p L H).act g φ - φ) + φ := by
        abel
      rw [hdecomp, smul_add]
      exact Submodule.add_mem _ (hU₁_le_U' (Submodule.smul_mem _ c (hφ_inv g)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton φ))))
    -- Compute finrank U' = finrank U₁ + 1
    have hinf_bot : U₁ ⊓ Submodule.span (ZMod p) {φ} = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      rcases Submodule.mem_span_singleton.mp hx2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hmem : φ ∈ U₁ := by
          have := Submodule.smul_mem U₁ c⁻¹ hx1
          simpa [smul_smul, inv_mul_cancel₀ hc] using this
        exact hφ_not_U₁ hmem
    have hspan_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) {φ}) = 1 :=
      finrank_span_singleton (fun h0 => hφ_not_U₁ (h0 ▸ U₁.zero_mem))
    have hU'_dim : Module.finrank (ZMod p) U' = Module.finrank (ZMod p) U₁ + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U₁ (Submodule.span (ZMod p) {φ})
      rw [hinf_bot, finrank_bot, add_zero, hspan_dim] at h
      exact h
    -- Now apply subadditivity on Q = T_{U₂}/T_{U₁} with submodule A = T_{U'}/T_{U₁}
    let ρ₂ := (cosetRep ρ H).sub (tensSub p M U₂) (tensSub_isInv ρ H U₂ hU₂)
    let T₁ : Submodule (ZMod p) (tensSub p M U₂) :=
      (tensSub p M U₁).comap (tensSub p M U₂).subtype
    let T' : Submodule (ZMod p) (tensSub p M U₂) :=
      (tensSub p M U').comap (tensSub p M U₂).subtype
    have hT₁_inv : ρ₂.IsInv T₁ := fun g x hx => tensSub_isInv ρ H U₁ hU₁ g x.1 hx
    have hT'_inv : ρ₂.IsInv T' := fun g x hx => tensSub_isInv ρ H U' hU'_inv g x.1 hx
    let Qrep := ρ₂.quot T₁ hT₁_inv
    let A : Submodule (ZMod p) (tensSub p M U₂ ⧸ T₁) := T'.map T₁.mkQ
    have hA_inv : Qrep.IsInv A := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨ρ₂.act g x, hT'_inv g x hx, rfl⟩
    have hsubadd := (bVal_le_sub_add_quot Qrep A hA_inv).1
    -- Step 1: A ≅ M as right L-modules!
    -- Pick linear functional lam : ((L ⧸ H) → ZMod p) →ₗ[ZMod p] ZMod p with lam(U₁) = 0, lam(φ) = 1
    have hlam_ex : ∃ lam : ((L ⧸ H) → ZMod p) →ₗ[ZMod p] ZMod p,
        (∀ u ∈ U₁, lam u = 0) ∧ lam φ = 1 := by
      let q_proj : ((L ⧸ H) → ZMod p) →ₗ[ZMod p] (((L ⧸ H) → ZMod p) ⧸ U₁) := U₁.mkQ
      have hqφ_ne : q_proj φ ≠ 0 := fun h => hφ_not_U₁ ((Submodule.Quotient.mk_eq_zero U₁).mp h)
      have hcoord : ∃ ψ : (((L ⧸ H) → ZMod p) ⧸ U₁) →ₗ[ZMod p] ZMod p, ψ (q_proj φ) = 1 := by
        let f1 : ZMod p →ₗ[ZMod p] (((L ⧸ H) → ZMod p) ⧸ U₁) :=
          LinearMap.toSpanSingleton (ZMod p) _ (q_proj φ)
        have hf1_inj : Function.Injective f1 := by
          intro c₁ c₂ heq
          have hsub : (c₁ - c₂) • q_proj φ = 0 := by
            rw [sub_smul, sub_eq_zero]; exact heq
          rcases smul_eq_zero.mp hsub with hc | h0
          · exact sub_eq_zero.mp hc
          · exact absurd h0 hqφ_ne
        obtain ⟨ψ, hψ⟩ := f1.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf1_inj)
        exact ⟨ψ, by simpa [f1] using congrArg (fun l => l 1) hψ⟩
      obtain ⟨ψ, hψ⟩ := hcoord
      refine ⟨ψ.comp q_proj, fun u hu => ?_, hψ⟩
      simp [q_proj, (Submodule.Quotient.mk_eq_zero U₁).mpr hu]
    obtain ⟨lam, hlamU₁, hlamφ⟩ := hlam_ex
    -- Represent lam as ∑ x, c_x * ψ(x)
    let c : (L ⧸ H) → ZMod p := fun x => lam (Pi.single x 1)
    have hlam_eq : ∀ ψ : (L ⧸ H) → ZMod p, lam ψ = ∑ x : L ⧸ H, c x * ψ x := by
      intro ψ
      have hψ : ψ = ∑ x : L ⧸ H, ψ x • Pi.single x (1 : ZMod p) := by
        ext y; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hψ]
      simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
    -- Define ι : M →ₗ[ZMod p] A and π : A →ₗ[ZMod p] M
    have hφv_mem_U' : ∀ v : M, (fun x => φ x • v) ∈ tensSub p M U' :=
      fun v => Submodule.subset_span ⟨φ, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton φ)), v, rfl⟩
    let ι : M →ₗ[ZMod p] A :=
      { toFun := fun v =>
          ⟨Submodule.Quotient.mk ⟨fun x => φ x • v, tensSub_mono hU'_le_U₂ (hφv_mem_U' v)⟩,
            ⟨⟨fun x => φ x • v, tensSub_mono hU'_le_U₂ (hφv_mem_U' v)⟩, hφv_mem_U' v, rfl⟩⟩
        map_add' := fun v₁ v₂ => by
          apply Subtype.ext
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]
          congr 1; ext x; simp [smul_add]
        map_smul' := fun a v => by
          apply Subtype.ext
          change Submodule.Quotient.mk _ = a • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]
          congr 1; ext x; change φ x • (a • v) = a • (φ x • v); rw [smul_comm] }
    let π0 : ((L ⧸ H) → M) →ₗ[ZMod p] M :=
      { toFun := fun f => ∑ x : L ⧸ H, c x • f x
        map_add' := fun f₁ f₂ => by simp [smul_add, Finset.sum_add_distrib]
        map_smul' := fun a f => by
          change ∑ x : L ⧸ H, c x • (a • f x) = a • ∑ x : L ⧸ H, c x • f x
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => smul_comm _ _ _ }
    have hπ0_U₁ : ∀ f ∈ tensSub p M U₁, π0 f = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨ψ, hψ, v, rfl⟩
        change ∑ x : L ⧸ H, c x • (ψ x • v) = 0
        simp only [smul_smul, ← Finset.sum_smul]
        rw [← hlam_eq ψ, hlamU₁ ψ hψ, zero_smul]
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro a x _ hx; rw [map_smul, hx, smul_zero]
    have hι_inj : Function.Injective ι := by
      intro v₁ v₂ h
      have hq : Submodule.Quotient.mk (p := T₁)
          ⟨fun x => φ x • v₁, tensSub_mono hU'_le_U₂ (hφv_mem_U' v₁)⟩ =
          Submodule.Quotient.mk ⟨fun x => φ x • v₂, tensSub_mono hU'_le_U₂ (hφv_mem_U' v₂)⟩ :=
        congrArg Subtype.val h
      rw [Submodule.Quotient.eq] at hq
      have h0 := hπ0_U₁ _ hq
      have hcalc : ∀ v : M, π0 (fun x => φ x • v) = v := by
        intro v
        change ∑ x : L ⧸ H, c x • (φ x • v) = v
        simp only [smul_smul, ← Finset.sum_smul, ← hlam_eq φ, hlamφ, one_smul]
      have hsub : π0 (fun x => φ x • v₁) - π0 (fun x => φ x • v₂) = 0 := by
        rw [← map_sub]; exact h0
      rw [hcalc v₁, hcalc v₂, sub_eq_zero] at hsub
      exact hsub
    have hι_surj : Function.Surjective ι := by
      rintro ⟨_, ⟨⟨f, hfU₂⟩, hfU', rfl⟩⟩
      suffices h : ∀ g ∈ tensSub p M U', ∃ v : M,
          g - (fun x => φ x • v) ∈ tensSub p M U₁ by
        obtain ⟨v, hv⟩ := h f hfU'
        refine ⟨v, Subtype.ext ?_⟩
        symm
        exact (Submodule.Quotient.eq T₁).mpr hv
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨ψ, hψ, v, rfl⟩
        rcases Submodule.mem_sup.mp hψ with ⟨u, hu, w, hw, rfl⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
        refine ⟨a • v, ?_⟩
        have hdiff : (fun x => (u + a • φ) x • v) - (fun x => φ x • (a • v)) =
            fun x => u x • v := by
          ext x
          change (u x + a * φ x) • v - φ x • (a • v) = u x • v
          rw [add_smul, smul_smul, mul_comm a (φ x), add_sub_cancel_right]
        rw [hdiff]
        exact Submodule.subset_span ⟨u, hu, v, rfl⟩
      · exact ⟨0, by
          have h0 : (0 : (L ⧸ H) → M) - (fun x => φ x • (0 : M)) = 0 := by ext; simp
          rw [h0]; exact Submodule.zero_mem _⟩
      · intro g₁ g₂ _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
        refine ⟨v₁ + v₂, ?_⟩
        have hdiff : (g₁ + g₂) - (fun x => φ x • (v₁ + v₂)) =
            (g₁ - fun x => φ x • v₁) + (g₂ - fun x => φ x • v₂) := by
          ext x; simp [smul_add]; abel
        rw [hdiff]
        exact Submodule.add_mem _ hv₁ hv₂
      · intro a g₁ _ ⟨v₁, hv₁⟩
        refine ⟨a • v₁, ?_⟩
        have hdiff : a • g₁ - (fun x => φ x • (a • v₁)) =
            a • (g₁ - fun x => φ x • v₁) := by
          ext x
          change a • g₁ x - φ x • (a • v₁) = a • (g₁ x - φ x • v₁)
          rw [smul_sub, smul_comm]
        rw [hdiff]
        exact Submodule.smul_mem _ a hv₁
    have hIsoA : RightRep.Iso ρ (Qrep.sub A hA_inv) :=
      { equiv := LinearEquiv.ofBijective ι ⟨hι_inj, hι_surj⟩
        map_act := fun g v => by
          apply Subtype.ext
          change Submodule.Quotient.mk (p := T₁) _ =
            Submodule.Quotient.mk (p := T₁) ⟨(cosetRep ρ H).act g (fun x => φ x • v), _⟩
          rw [Submodule.Quotient.eq]
          have hdiff : (fun x => φ x • ρ.act g v) - (cosetRep ρ H).act g (fun x => φ x • v) =
              fun x => (φ - (scalarCosetRep p L H).act g φ) x • ρ.act g v := by
            ext x; simp [cosetRep, scalarCosetRep, RightRep.trivial, map_smul, sub_smul]
          change (fun x => φ x • ρ.act g v) - (cosetRep ρ H).act g (fun x => φ x • v) ∈ tensSub p M U₁
          rw [hdiff]
          exact Submodule.subset_span ⟨_, by
            have := U₁.neg_mem (hφ_inv g)
            simpa [neg_sub] using this, ρ.act g v, rfl⟩ }
    -- Step 2: Q / A ≅ T_{U₂} / T_{U'} as right L-modules!
    have hT₁_le_T' : T₁ ≤ T' := fun x hx => tensSub_mono hU₁_le_U' hx
    let isoQ : ((tensSub p M U₂ ⧸ T₁) ⧸ A) ≃ₗ[ZMod p] (tensSub p M U₂ ⧸ T') :=
      Submodule.quotientQuotientEquivQuotient T₁ T' hT₁_le_T'
    have hIsoQ : RightRep.Iso (Qrep.quot A hA_inv) (ρ₂.quot T' hT'_inv) :=
      { equiv := isoQ
        map_act := fun g x => by
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective A x
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective T₁ y
          rfl }
    have hbA : bVal (Qrep.sub A hA_inv) = bVal ρ := (bVal_of_iso hIsoA).symm
    have hbQ : bVal (Qrep.quot A hA_inv) = bVal (ρ₂.quot T' hT'_inv) := bVal_of_iso hIsoQ
    have hdim_step : Module.finrank (ZMod p) U₂ - Module.finrank (ZMod p) U' = k := by
      have hle2 : Module.finrank (ZMod p) U' ≤ Module.finrank (ZMod p) U₂ :=
        Submodule.finrank_mono hU'_le_U₂
      omega
    have hIH := ih U' U₂ hU'_inv hU₂ hU'_le_U₂ hdim_step
    rw [hbA, hbQ] at hsubadd
    have hkcast : ((k + 1 : ℕ) : ℤ) * bVal ρ = bVal ρ + (k : ℤ) * bVal ρ := by push_cast; ring
    linarith

/-- Lemma 2.1(ii): `b_H(M) ≤ [L:H] * b_L(M)`, and in case of equality,
    derivations lift along `T → T/ηM` and `ε : T → M`. -/
lemma restriction_bound [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) (H : Subgroup L) :
    bVal (ρ.restrict H) ≤ (Nat.card (L ⧸ H) : ℤ) * bVal ρ := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  have : Fintype (L ⧸ H) := Fintype.ofFinite (L ⧸ H)
  rw [Nat.card_eq_fintype_card]
  have h1 := (bVal_cosetRep ρ H).2
  have h2 := bVal_tensSub_quot_le hL ρ H (Fintype.card (L ⧸ H)) ⊥ ⊤
    (fun _ _ hx => by simp at hx; subst hx; simp) (fun _ _ _ => Submodule.mem_top) bot_le
    (by simp [Module.finrank_fintype_fun_eq_card])
  -- Show T_⊤ / T_⊥ ≅ T
  let Tbot : Submodule (ZMod p) (tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p))) :=
    (tensSub p M (⊥ : Submodule (ZMod p) ((L ⧸ H) → ZMod p))).comap
      (tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p))).subtype
  have hTbot : Tbot = ⊥ := by
    ext ⟨x, hx⟩
    simp [Tbot, tensSub_bot]
  have hTtop : tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p)) = ⊤ := tensSub_top
  let e1 : ((L ⧸ H) → M) ≃ₗ[ZMod p] tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p)) :=
    (LinearEquiv.ofTop _ hTtop).symm
  let e2 : tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p)) ≃ₗ[ZMod p]
      (tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p)) ⧸ Tbot) :=
    (Submodule.quotEquivOfEqBot Tbot hTbot).symm
  have hiso : RightRep.Iso (cosetRep ρ H)
      (((cosetRep ρ H).sub (tensSub p M ⊤) (tensSub_isInv ρ H ⊤ (fun _ _ _ => Submodule.mem_top))).quot
        Tbot (fun g x hx => tensSub_isInv ρ H ⊥ (fun _ _ hx => by simp at hx; subst hx; simp) g x.1 hx)) :=
    { equiv := e1.trans e2
      map_act := fun g f => rfl }
  rw [← h1, bVal_of_iso hiso]
  exact h2

/-- Lemma 2.1(ii), first surjectivity: when `b_H(M) = [L:H] * b_L(M)`,
    `Der(L, T) → Der(L, T / ηM)` is surjective. -/
lemma restriction_eq_surj_quot_eta [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) (H : Subgroup L)
    (heq : bVal (ρ.restrict H) = (Nat.card (L ⧸ H) : ℤ) * bVal ρ) :
    Function.Surjective (derQuotMap (cosetRep ρ H) (LinearMap.range (etaMap p L H M))
      (etaRange_isInv ρ H)) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  have : Fintype (L ⧸ H) := Fintype.ofFinite (L ⧸ H)
  rw [Nat.card_eq_fintype_card] at heq
  let U₁ : Submodule (ZMod p) ((L ⧸ H) → ZMod p) :=
    Submodule.span (ZMod p) {fun _ => (1 : ZMod p)}
  have hU₁_inv : (scalarCosetRep p L H).IsInv U₁ := by
    intro g ψ hψ
    rcases Submodule.mem_span_singleton.mp hψ with ⟨c, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    ext x; simp [scalarCosetRep, cosetRep, RightRep.trivial]
  have hT_U₁ : tensSub p M U₁ = LinearMap.range (etaMap p L H M) := by
    apply le_antisymm
    · rw [tensSub, Submodule.span_le]
      rintro f ⟨ψ, hψ, v, rfl⟩
      rcases Submodule.mem_span_singleton.mp hψ with ⟨c, rfl⟩
      exact ⟨c • v, by ext x; simp [etaMap]⟩
    · rintro _ ⟨m, rfl⟩
      exact Submodule.subset_span ⟨fun _ => 1, Submodule.subset_span (Set.mem_singleton _), m,
        by ext x; simp [etaMap]⟩
  have hU₁_dim : Module.finrank (ZMod p) U₁ = 1 :=
    finrank_span_singleton (fun h0 => by
      have := congrFun h0 (baseCoset H)
      exact one_ne_zero this)
  have hm_pos : 1 ≤ Fintype.card (L ⧸ H) := Fintype.card_pos_iff.mpr ⟨baseCoset H⟩
  have hbound := bVal_tensSub_quot_le hL ρ H (Fintype.card (L ⧸ H) - 1) U₁ ⊤
    hU₁_inv (fun _ _ _ => Submodule.mem_top) le_top
    (by rw [finrank_top, Module.finrank_fintype_fun_eq_card, hU₁_dim])
  have hTtop : tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p)) = ⊤ := tensSub_top
  let eTop : ((L ⧸ H) → M) ≃ₗ[ZMod p] tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p)) :=
    (LinearEquiv.ofTop _ hTtop).symm
  let A := LinearMap.range (etaMap p L H M)
  let T₁ : Submodule (ZMod p) (tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p))) :=
    (tensSub p M U₁).comap (tensSub p M (⊤ : Submodule (ZMod p) ((L ⧸ H) → ZMod p))).subtype
  have hisoQ : RightRep.Iso ((cosetRep ρ H).quot A (etaRange_isInv ρ H))
      (((cosetRep ρ H).sub (tensSub p M ⊤) (tensSub_isInv ρ H ⊤ (fun _ _ _ => Submodule.mem_top))).quot
        T₁ (fun g x hx => tensSub_isInv ρ H U₁ hU₁_inv g x.1 hx)) :=
    { equiv := Submodule.Quotient.equiv A T₁ eTop (by
        ext ⟨x, hx⟩
        simp [A, hT_U₁, T₁, eTop])
      map_act := fun g x => by
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective A x
        rfl }
  have hisoA : RightRep.Iso ρ ((cosetRep ρ H).sub A (etaRange_isInv ρ H)) :=
    { equiv := LinearEquiv.ofInjective (etaMap p L H M) (fun a b h => congrFun h (baseCoset H))
      map_act := fun g m => rfl }
  have hsub := bVal_le_sub_add_quot (cosetRep ρ H) A (etaRange_isInv ρ H)
  have hT_eq : bVal (cosetRep ρ H) = (Fintype.card (L ⧸ H) : ℤ) * bVal ρ :=
    (bVal_cosetRep ρ H).2.trans heq
  have hcast : ((Fintype.card (L ⧸ H) - 1 : ℕ) : ℤ) * bVal ρ + bVal ρ =
      (Fintype.card (L ⧸ H) : ℤ) * bVal ρ := by
    have : ((Fintype.card (L ⧸ H) - 1 : ℕ) : ℤ) = (Fintype.card (L ⧸ H) : ℤ) - 1 := by omega
    rw [this]; ring
  have heq_sub : bVal (cosetRep ρ H) =
      bVal ((cosetRep ρ H).sub A (etaRange_isInv ρ H)) +
      bVal ((cosetRep ρ H).quot A (etaRange_isInv ρ H)) := by
    have hsub1 := hsub.1
    rw [← bVal_of_iso hisoA, bVal_of_iso hisoQ] at hsub1 ⊢
    linarith
  exact hsub.2.mp heq_sub

/-- Lemma 2.1(ii), second surjectivity: when `b_H(M) = [L:H] * b_L(M)`,
    `ε : Der(L, T) → Der(L, M)` is surjective. -/
lemma restriction_eq_surj_eps [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) (H : Subgroup L)
    (heq : bVal (ρ.restrict H) = (Nat.card (L ⧸ H) : ℤ) * bVal ρ) :
    ∀ [Fintype (L ⧸ H)], ∀ c ∈ Der ρ, ∃ Δ ∈ Der (cosetRep ρ H),
      ∀ g : L, ∑ x : L ⧸ H, Δ g x = c g := by
  intro _ c hc
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card] at heq
  let sumLin : ((L ⧸ H) → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun ψ => ∑ x : L ⧸ H, ψ x
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by
        change ∑ x : L ⧸ H, c * a x = c * ∑ x : L ⧸ H, a x
        rw [← Finset.mul_sum] }
  let U₂ : Submodule (ZMod p) ((L ⧸ H) → ZMod p) := LinearMap.ker sumLin
  have hU₂_inv : (scalarCosetRep p L H).IsInv U₂ := by
    intro g ψ hψ
    change ∑ x : L ⧸ H, ψ (g • x) = 0
    exact (Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)).trans hψ
  have hsum_surj : Function.Surjective sumLin := fun a =>
    ⟨Pi.single (baseCoset H) a, by simp [sumLin]⟩
  have hU₂_dim : Module.finrank (ZMod p) U₂ = Fintype.card (L ⧸ H) - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [LinearMap.range_eq_top.mpr hsum_surj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card] at hrn
    change Module.finrank (ZMod p) (LinearMap.ker sumLin) = _
    omega
  have hker_eq : tensSub p M U₂ = LinearMap.ker (epsMap p L H M) := by
    apply le_antisymm
    · rw [tensSub, Submodule.span_le]
      rintro f ⟨ψ, hψ, v, rfl⟩
      change ∑ x : L ⧸ H, ψ x • v = 0
      rw [← Finset.sum_smul]
      have : ∑ x : L ⧸ H, ψ x = 0 := hψ
      rw [this, zero_smul]
    · intro f hf
      have hf0 : ∑ x : L ⧸ H, f x = 0 := hf
      have hdecomp : f = ∑ x : L ⧸ H,
          (fun y : L ⧸ H => ((Pi.single x (1 : ZMod p) : (L ⧸ H) → ZMod p) -
            (Pi.single (baseCoset H) (1 : ZMod p) : (L ⧸ H) → ZMod p)) y • f x) := by
        ext y
        simp only [Finset.sum_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
          Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        by_cases hy : y = baseCoset H
        · subst hy; simp [hf0]
        · simp [hy]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨_, ?_, f x, rfl⟩
      change ∑ y : L ⧸ H, ((Pi.single x (1 : ZMod p) : (L ⧸ H) → ZMod p) y -
        (Pi.single (baseCoset H) (1 : ZMod p) : (L ⧸ H) → ZMod p) y) = 0
      simp [Finset.sum_sub_distrib]
  let K := LinearMap.ker (epsMap p L H M)
  have hK_inv : (cosetRep ρ H).IsInv K := by
    intro g f hf
    change epsMap p L H M ((cosetRep ρ H).act g f) = 0
    rw [epsMap_equivariant, hf, map_zero]
  have heps_surj : Function.Surjective (epsMap p L H M) := fun m =>
    ⟨Pi.single (baseCoset H) m, by simp [epsMap]⟩
  let hisoQ : RightRep.Iso ((cosetRep ρ H).quot K hK_inv) ρ :=
    { equiv := LinearMap.quotKerEquivOfSurjective (epsMap p L H M) heps_surj
      map_act := fun g x => by
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective K x
        exact epsMap_equivariant ρ H g f }
  have hbound := bVal_tensSub_quot_le hL ρ H (Fintype.card (L ⧸ H) - 1) ⊥ U₂
    (fun _ _ hx => by simp at hx; subst hx; simp) hU₂_inv bot_le
    (by simp [hU₂_dim])
  let Tbot : Submodule (ZMod p) (tensSub p M U₂) :=
    (tensSub p M (⊥ : Submodule (ZMod p) ((L ⧸ H) → ZMod p))).comap (tensSub p M U₂).subtype
  have hTbot : Tbot = ⊥ := by ext ⟨x, hx⟩; simp [Tbot, tensSub_bot]
  have hisoK : RightRep.Iso ((cosetRep ρ H).sub K hK_inv)
      (((cosetRep ρ H).sub (tensSub p M U₂) (tensSub_isInv ρ H U₂ hU₂_inv)).quot
        Tbot (fun g x hx => tensSub_isInv ρ H ⊥ (fun _ _ hx => by simp at hx; subst hx; simp) g x.1 hx)) :=
    { equiv := (LinearEquiv.ofEq _ _ hker_eq.symm).trans (Submodule.quotEquivOfEqBot Tbot hTbot).symm
      map_act := fun g x => rfl }
  have hsub := bVal_le_sub_add_quot (cosetRep ρ H) K hK_inv
  have hT_eq : bVal (cosetRep ρ H) = (Fintype.card (L ⧸ H) : ℤ) * bVal ρ :=
    (bVal_cosetRep ρ H).2.trans heq
  have hm_pos : 1 ≤ Fintype.card (L ⧸ H) := Fintype.card_pos_iff.mpr ⟨baseCoset H⟩
  have hcast : ((Fintype.card (L ⧸ H) - 1 : ℕ) : ℤ) * bVal ρ + bVal ρ =
      (Fintype.card (L ⧸ H) : ℤ) * bVal ρ := by
    have : ((Fintype.card (L ⧸ H) - 1 : ℕ) : ℤ) = (Fintype.card (L ⧸ H) : ℤ) - 1 := by omega
    rw [this]; ring
  have heq_sub : bVal (cosetRep ρ H) =
      bVal ((cosetRep ρ H).sub K hK_inv) + bVal ((cosetRep ρ H).quot K hK_inv) := by
    have hsub1 := hsub.1
    rw [bVal_of_iso hisoK, bVal_of_iso hisoQ] at hsub1 ⊢
    linarith
  have hsurj := hsub.2.mp heq_sub
  obtain ⟨⟨Δ, hΔ⟩, hΔeq⟩ := hsurj ((derEquivOfIso hisoQ.symm) ⟨c, hc⟩)
  refine ⟨Δ, hΔ, fun g => ?_⟩
  have hg := congrArg (fun d : Der ((cosetRep ρ H).quot K hK_inv) => hisoQ.equiv (d.1 g)) hΔeq
  have hlhs : hisoQ.equiv (Submodule.Quotient.mk (Δ g)) = epsMap p L H M (Δ g) :=
    LinearMap.quotKerEquivOfSurjective_apply_mk (epsMap p L H M) heps_surj (Δ g)
  have hrhs : hisoQ.equiv (hisoQ.equiv.symm (c g)) = c g := hisoQ.equiv.apply_symm_apply (c g)
  exact hlhs.symm.trans (hg.trans hrhs)

end Cosets

/-! ### Lemma 2.2 (`extend`) and Corollary 2.3 (`split`) -/

section ExtendSplit

variable {p : ℕ} {L : Type} [Group L] {M : Type} [AddCommGroup M] [Module (ZMod p) M]

/-- Lemma 2.2: Extending an `R`-equivariant map `s : K → M` from `J = π⁻¹(H)` to `R`
    when `b_H(M) = [L:H] * b_L(M)`. -/
lemma extend_der [Fact p.Prime] [Finite L] [Finite M]
    {R : Type} [Group R] [Finite R]
    (hL : IsPGroup p L) (ρ : RightRep p L M)
    (π : R →* L) (hπ : Function.Surjective π)
    (H : Subgroup L) (heq : bVal (ρ.restrict H) = (Nat.card (L ⧸ H) : ℤ) * bVal ρ)
    (dJ : Der ((ρ.inflate π).restrict (H.comap π)))
    (hequiv : ∀ (r u : R) (hu : π u = 1),
      dJ.1 ⟨r⁻¹ * u * r, by simp [H.one_mem, hu]⟩ =
        ρ.act (π r) (dJ.1 ⟨u, by simp [H.one_mem, hu]⟩)) :
    ∃ δ ∈ Der (ρ.inflate π), ∀ (u : R) (hu : π u = 1),
      δ u = dJ.1 ⟨u, by simp [H.one_mem, hu]⟩ := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  have : Fintype (L ⧸ H) := Fintype.ofFinite (L ⧸ H)
  let liftR : (L ⧸ H) → R := fun x =>
    if x = baseCoset H then 1 else Classical.choose (hπ (cosetRepElem H x))
  have hliftR_pi : ∀ x : L ⧸ H, π (liftR x) = cosetRepElem H x := by
    intro x
    unfold liftR
    split_ifs with hx
    · rw [hx, map_one, cosetRepElem_base]
    · exact Classical.choose_spec (hπ (cosetRepElem H x))
  let J : Subgroup R := H.comap π
  have hnR_mem : ∀ (r : R) (x : L ⧸ H), (liftR (π r • x))⁻¹ * r * liftR x ∈ J := by
    intro r x
    change π ((liftR (π r • x))⁻¹ * r * liftR x) ∈ H
    simp only [map_mul, map_inv, hliftR_pi]
    exact (cosetFactor H (π r) x).2
  let nR : R → (L ⧸ H) → J := fun r x => ⟨(liftR (π r • x))⁻¹ * r * liftR x, hnR_mem r x⟩
  have hnR_mul : ∀ (r₁ r₂ : R) (x : L ⧸ H),
      nR (r₁ * r₂) x = nR r₁ (π r₂ • x) * nR r₂ x := by
    intro r₁ r₂ x
    ext
    simp [nR, map_mul, mul_smul, mul_assoc]
  let Δ : R → ((L ⧸ H) → M) := fun r x =>
    ρ.act (cosetRepElem H x)⁻¹ (dJ.1 (nR r x))
  have hΔ_der : Δ ∈ Der ((cosetRep ρ H).inflate π) := by
    intro r₁ r₂
    ext x
    change ρ.act (cosetRepElem H x)⁻¹ (dJ.1 (nR (r₁ * r₂) x)) =
      ρ.act (π r₂) (ρ.act (cosetRepElem H (π r₂ • x))⁻¹ (dJ.1 (nR r₁ (π r₂ • x)))) +
      ρ.act (cosetRepElem H x)⁻¹ (dJ.1 (nR r₂ x))
    rw [hnR_mul, dJ.2, map_add]
    congr 1
    change ρ.act (cosetRepElem H x)⁻¹
        (ρ.act (π (nR r₂ x).1) (dJ.1 (nR r₁ (π r₂ • x)))) =
      ρ.act (π r₂) (ρ.act (cosetRepElem H (π r₂ • x))⁻¹ (dJ.1 (nR r₁ (π r₂ • x))))
    rw [← ρ.act_mul_apply, ← ρ.act_mul_apply]
    congr 1
    simp [nR, hliftR_pi, mul_assoc]
  have hΔ_ker : ∀ (u : R) (hu : π u = 1),
      Δ u = etaMap p L H M (dJ.1 ⟨u, by simp [H.one_mem, hu]⟩) := by
    intro u hu
    ext x
    simp only [Δ, etaMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hsm : π u • x = x := by rw [hu, one_smul]
    have hnr : nR u x = ⟨(liftR x)⁻¹ * u * liftR x, by simp [J, H.one_mem, hu]⟩ := by
      ext; simp [nR, hsm]
    rw [hnr, hequiv (liftR x) u hu, hliftR_pi, ρ.act_inv_act]
  let A := LinearMap.range (etaMap p L H M)
  have hA_inv := etaRange_isInv ρ H
  let qΔ : L → (((L ⧸ H) → M) ⧸ A) := fun g =>
    Submodule.Quotient.mk (Δ (Classical.choose (hπ g)))
  have hqΔ_eq : ∀ r : R, qΔ (π r) = Submodule.Quotient.mk (Δ r) := by
    intro r
    let r' := Classical.choose (hπ (π r))
    have hr' : π r' = π r := Classical.choose_spec (hπ (π r))
    have hu : π (r⁻¹ * r') = 1 := by simp [hr']
    have h1 := hΔ_der r (r⁻¹ * r')
    rw [mul_inv_cancel_left] at h1
    change Submodule.Quotient.mk (Δ r') = Submodule.Quotient.mk (Δ r)
    rw [h1, Submodule.Quotient.mk_add]
    have hact1 : ((cosetRep ρ H).inflate π).act (r⁻¹ * r') (Δ r) = Δ r := by
      simp [RightRep.inflate, hu]
    rw [hact1]
    have hmem : Δ (r⁻¹ * r') ∈ A := by
      rw [hΔ_ker _ hu]; exact ⟨_, rfl⟩
    rw [(Submodule.Quotient.mk_eq_zero A).mpr hmem, add_zero]
  have hqΔ_der : qΔ ∈ Der ((cosetRep ρ H).quot A hA_inv) := by
    intro g₁ g₂
    obtain ⟨r₁, rfl⟩ := hπ g₁
    obtain ⟨r₂, rfl⟩ := hπ g₂
    rw [← map_mul, hqΔ_eq, hqΔ_eq, hqΔ_eq]
    rw [hΔ_der r₁ r₂]
    rfl
  obtain ⟨⟨c, hc⟩, hceq⟩ := restriction_eq_surj_quot_eta hL ρ H heq ⟨qΔ, hqΔ_der⟩
  have hdiff_mem : ∀ r : R, Δ r - c (π r) ∈ A := by
    intro r
    have h1 : Submodule.Quotient.mk (p := A) (c (π r)) = qΔ (π r) :=
      congrArg (fun d : Der ((cosetRep ρ H).quot A hA_inv) => d.1 (π r)) hceq
    rw [hqΔ_eq] at h1
    exact (Submodule.Quotient.eq A).mp h1.symm
  let δ : R → M := fun r => (Δ r - c (π r)) (baseCoset H)
  have hηδ : ∀ r : R, etaMap p L H M (δ r) = Δ r - c (π r) := by
    intro r
    obtain ⟨m, hm⟩ := hdiff_mem r
    have h1 : δ r = m := by
      simp only [δ, ← hm, etaMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1, hm]
  have hη_inj : Function.Injective (etaMap p L H M) := fun a b h => congrFun h (baseCoset H)
  refine ⟨δ, ?_, ?_⟩
  · intro r₁ r₂
    apply hη_inj
    change etaMap p L H M (δ (r₁ * r₂)) =
      etaMap p L H M (ρ.act (π r₂) (δ r₁) + δ r₂)
    rw [map_add, ← etaMap_equivariant, hηδ, hηδ, hηδ]
    have hΔmul : Δ (r₁ * r₂) = (cosetRep ρ H).act (π r₂) (Δ r₁) + Δ r₂ := hΔ_der r₁ r₂
    rw [map_mul, hΔmul, hc (π r₁) (π r₂), map_sub]
    abel
  · intro u hu
    apply hη_inj
    have hc0 : c (π u) = 0 := by rw [hu]; exact der_one (cosetRep ρ H) hc
    rw [hηδ, hΔ_ker u hu, hc0, sub_zero]

/-- Explicit twisted group extension `L × M` determined by a normalized 2-cocycle `c : L → L → M`. -/
structure TwistedExt (p : ℕ) {L : Type} [Group L] {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (ρ : RightRep p L M) (c : L → L → M) where
  fst : L
  snd : M

section TwistedGroup

variable {p : ℕ} {L : Type} [Group L] {M : Type} [AddCommGroup M] [Module (ZMod p) M]

def IsTwoCocycle (ρ : RightRep p L M) (c : L → L → M) : Prop :=
  (∀ g : L, c 1 g = 0) ∧ (∀ g : L, c g 1 = 0) ∧
    (∀ g h k : L, ρ.act k (c g h) + c (g * h) k = c g (h * k) + c h k)

/-- Group structure on `TwistedExt ρ c` for a normalized 2-cocycle `c`. -/
def mkTwistedGroup {p : ℕ} {L : Type} [Group L] {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (ρ : RightRep p L M) (c : L → L → M) (hc : IsTwoCocycle ρ c) :
    Group (TwistedExt p ρ c) where
  mul x y := ⟨x.fst * y.fst, ρ.act y.fst x.snd + y.snd + c x.fst y.fst⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.fst⁻¹, -(ρ.act x.fst⁻¹ (x.snd + c x.fst⁻¹ x.fst))⟩
  mul_assoc x y z := by
    cases x with | mk g₁ m₁ =>
    cases y with | mk g₂ m₂ =>
    cases z with | mk g₃ m₃ =>
    change (⟨(g₁ * g₂) * g₃, ρ.act g₃ (ρ.act g₂ m₁ + m₂ + c g₁ g₂) + m₃ + c (g₁ * g₂) g₃⟩ :
      TwistedExt p ρ c) =
      ⟨g₁ * (g₂ * g₃), ρ.act (g₂ * g₃) m₁ + (ρ.act g₃ m₂ + m₃ + c g₂ g₃) + c g₁ (g₂ * g₃)⟩
    simp only [TwistedExt.mk.injEq, mul_assoc, map_add, ρ.act_mul_apply, true_and]
    have h := hc.2.2 g₁ g₂ g₃
    have h' : ρ.act g₃ (c g₁ g₂) + c (g₁ * g₂) g₃ - (c g₁ (g₂ * g₃) + c g₂ g₃) = 0 :=
      sub_eq_zero.mpr h
    calc ρ.act g₃ (ρ.act g₂ m₁) + ρ.act g₃ m₂ + ρ.act g₃ (c g₁ g₂) + m₃ + c (g₁ * g₂) g₃
        = ρ.act g₃ (ρ.act g₂ m₁) + (ρ.act g₃ m₂ + m₃ + c g₂ g₃) + c g₁ (g₂ * g₃) +
          (ρ.act g₃ (c g₁ g₂) + c (g₁ * g₂) g₃ - (c g₁ (g₂ * g₃) + c g₂ g₃)) := by abel
      _ = _ := by rw [h', add_zero]
  one_mul x := by
    cases x with | mk g m =>
    change (⟨1 * g, ρ.act g 0 + m + c 1 g⟩ : TwistedExt p ρ c) = ⟨g, m⟩
    simp [hc.1]
  mul_one x := by
    cases x with | mk g m =>
    change (⟨g * 1, ρ.act 1 m + 0 + c g 1⟩ : TwistedExt p ρ c) = ⟨g, m⟩
    simp [hc.2.1]
  inv_mul_cancel x := by
    cases x with | mk g m =>
    change (⟨g⁻¹ * g, ρ.act g (-(ρ.act g⁻¹ (m + c g⁻¹ g))) + m + c g⁻¹ g⟩ :
      TwistedExt p ρ c) = ⟨1, 0⟩
    simp only [TwistedExt.mk.injEq, inv_mul_cancel, true_and, map_neg, ρ.act_act_inv]
    abel

end TwistedGroup

/-- Corollary 2.3 (2-cocycle coboundary form): if `b_H(M) = [L:H] * b_L(M)` and a normalized
    2-cocycle `c : L → L → M` vanishes on `H × H`, then `c` is a coboundary on `L`. -/
lemma split_cocycle [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) (H : Subgroup L)
    (heq : bVal (ρ.restrict H) = (Nat.card (L ⧸ H) : ℤ) * bVal ρ)
    (c : L → L → M) (hc : IsTwoCocycle ρ c)
    (hcH : ∀ u v : H, c u.1 v.1 = 0) :
    ∃ ψ : L → M, ∀ g h : L, c g h = ρ.act h (ψ g) + ψ h - ψ (g * h) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  let _ : Group (TwistedExt p ρ c) := mkTwistedGroup ρ c hc
  have : Finite (TwistedExt p ρ c) :=
    Finite.of_equiv (L × M)
      { toFun := fun q => ⟨q.1, q.2⟩
        invFun := fun x => (x.fst, x.snd)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  let π : TwistedExt p ρ c →* L :=
    { toFun := TwistedExt.fst
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπ : Function.Surjective π := fun g => ⟨⟨g, 0⟩, rfl⟩
  let dJ : Der ((ρ.inflate π).restrict (H.comap π)) :=
    { val := fun x => x.1.snd
      property := fun x y => by
        change ρ.act y.1.fst x.1.snd + y.1.snd + c x.1.fst y.1.fst =
          ρ.act y.1.fst x.1.snd + y.1.snd
        rw [hcH ⟨x.1.fst, x.2⟩ ⟨y.1.fst, y.2⟩, add_zero] }
  have hequiv : ∀ (r u : TwistedExt p ρ c) (hu : π u = 1),
      dJ.1 ⟨r⁻¹ * u * r, by simp [H.one_mem, hu]⟩ =
        ρ.act (π r) (dJ.1 ⟨u, by simp [H.one_mem, hu]⟩) := by
    intro ⟨g, m⟩ ⟨u1, um⟩ hu
    change u1 = 1 at hu
    subst hu
    change ((⟨g, m⟩ : TwistedExt p ρ c)⁻¹ * ⟨1, um⟩ * ⟨g, m⟩).snd = ρ.act g um
    change ρ.act g (ρ.act 1 (-(ρ.act g⁻¹ (m + c g⁻¹ g))) + um + c g⁻¹ 1) + m + c (g⁻¹ * 1) g =
      ρ.act g um
    simp only [ρ.act_one_apply, hc.2.1, mul_one, add_zero, map_add, map_neg, ρ.act_act_inv]
    abel
  obtain ⟨δ, hδ_der, hδ_ker⟩ := extend_der hL ρ π hπ H heq dJ hequiv
  refine ⟨fun g => δ ⟨g, 0⟩, fun g h => ?_⟩
  have hmul : (⟨g, 0⟩ : TwistedExt p ρ c) * ⟨h, 0⟩ = ⟨g * h, 0⟩ * ⟨1, c g h⟩ := by
    change (⟨g * h, ρ.act h 0 + 0 + c g h⟩ : TwistedExt p ρ c) =
      ⟨g * h * 1, ρ.act 1 0 + c g h + c (g * h) 1⟩
    simp [hc.2.1]
  have h1 := hδ_der ⟨g, 0⟩ ⟨h, 0⟩
  have h2 := hδ_der ⟨g * h, 0⟩ ⟨1, c g h⟩
  rw [hmul] at h1
  have hker := hδ_ker ⟨1, c g h⟩ rfl
  change δ ⟨1, c g h⟩ = c g h at hker
  have h3 : ρ.act h (δ ⟨g, 0⟩) + δ ⟨h, 0⟩ = δ ⟨g * h, 0⟩ + c g h := by
    have := h1.symm.trans h2
    change ρ.act h (δ ⟨g, 0⟩) + δ ⟨h, 0⟩ = ρ.act 1 (δ ⟨g * h, 0⟩) + δ ⟨1, c g h⟩ at this
    rw [ρ.act_one_apply, hker] at this
    exact this
  exact eq_sub_of_add_eq' h3.symm

end ExtendSplit

/-! ### Explicit 2-Cocycle Shapiro Lemmas -/

section ShapiroCocycle

variable {p : ℕ} {L : Type} [Group L] {M : Type} [AddCommGroup M] [Module (ZMod p) M]

/-- Explicit 5-line Shapiro coboundary formula for `T = Map(L/H, M)` with trivial `H`-action on `M`:
    any 2-cocycle `c : L → L → T` with `c(u, v)(baseCoset H) = 0` for all `u, v ∈ H` is a coboundary! -/
lemma cocycle_shapiro_coboundary (H : Subgroup L)
    (c : L → L → ((L ⧸ H) → M))
    (hc : IsTwoCocycle (cosetRep (RightRep.trivial p L M) H) c)
    (hcH : ∀ u v : H, c u.1 v.1 (baseCoset H) = 0) :
    ∃ a : L → ((L ⧸ H) → M), ∀ g h : L,
      c g h = (cosetRep (RightRep.trivial p L M) H).act h (a g) + a h - a (g * h) := by
  let a : L → ((L ⧸ H) → M) := fun g x =>
    c g (cosetRepElem H x) (baseCoset H) -
    c (cosetRepElem H (g • x)) (cosetFactor H g x).1 (baseCoset H)
  refine ⟨a, fun g h => ?_⟩
  ext x
  have hrx : cosetRepElem H x • baseCoset H = x := by
    rw [smul_baseCoset]; exact cosetRepElem_mk H x
  have h1 := congrFun (hc.2.2 g h (cosetRepElem H x)) (baseCoset H)
  simp only [cosetRep, RightRep.trivial, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    Pi.add_apply, hrx] at h1
  have hhr : h * cosetRepElem H x = cosetRepElem H (h • x) * (cosetFactor H h x).1 := by
    simp [cosetFactor, mul_assoc]
  have hn1 : (cosetFactor H h x).1 • baseCoset H = baseCoset H :=
    smul_baseCoset_of_mem H (cosetFactor H h x).2
  have h2 := congrFun (hc.2.2 g (cosetRepElem H (h • x)) (cosetFactor H h x).1) (baseCoset H)
  simp only [cosetRep, RightRep.trivial, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    Pi.add_apply, hn1] at h2
  have hgr : g * cosetRepElem H (h • x) =
      cosetRepElem H (g • (h • x)) * (cosetFactor H g (h • x)).1 := by
    simp [cosetFactor, mul_assoc]
  have h3 := congrFun (hc.2.2 (cosetRepElem H (g • (h • x)))
    (cosetFactor H g (h • x)).1 (cosetFactor H h x).1) (baseCoset H)
  simp only [cosetRep, RightRep.trivial, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    Pi.add_apply, hn1] at h3
  have hmul_fac : (cosetFactor H g (h • x)).1 * (cosetFactor H h x).1 =
      (cosetFactor H (g * h) x).1 := congrArg Subtype.val (cosetFactor_mul H g h x).symm
  rw [← hgr, hmul_fac, ← mul_smul] at h3
  have h30 : c (cosetFactor H g (h • x)).1 (cosetFactor H h x).1 (baseCoset H) = 0 := hcH _ _
  rw [h30, add_zero] at h3
  rw [hhr] at h1
  change c g h x = a g (h • x) + a h x - a (g * h) x
  simp only [a, mul_smul]
  have h2' : c g (cosetRepElem H (h • x) * (cosetFactor H h x).1) (baseCoset H) =
      c g (cosetRepElem H (h • x)) (baseCoset H) +
      c (g * cosetRepElem H (h • x)) (cosetFactor H h x).1 (baseCoset H) -
      c (cosetRepElem H (h • x)) (cosetFactor H h x).1 (baseCoset H) := eq_sub_of_add_eq h2.symm
  have h3' : c (g * cosetRepElem H (h • x)) (cosetFactor H h x).1 (baseCoset H) =
      c (cosetRepElem H ((g * h) • x)) (cosetFactor H (g * h) x).1 (baseCoset H) -
      c (cosetRepElem H ((g * h) • x)) (cosetFactor H g (h • x)).1 (baseCoset H) := eq_sub_of_add_eq' h3
  have h1' : c g h x =
      c g (cosetRepElem H (h • x) * (cosetFactor H h x).1) (baseCoset H) +
      c h (cosetRepElem H x) (baseCoset H) -
      c (g * h) (cosetRepElem H x) (baseCoset H) := eq_sub_of_add_eq h1
  rw [h1', h2', h3', mul_smul]
  abel

/-- Explicit 3-line Shapiro induction of a 2-cocycle `cH : H → H → M` to `L → L → Map(L/H, M)`. -/
noncomputable def cocycle_shapiro_induce (H : Subgroup L) (cH : H → H → M) :
    L → L → ((L ⧸ H) → M) :=
  fun g h x => cH (cosetFactor H g (h • x)) (cosetFactor H h x)

lemma cocycle_shapiro_induce_isTwoCocycle (H : Subgroup L) (cH : H → H → M)
    (hcH : IsTwoCocycle (RightRep.trivial p H M) cH) :
    IsTwoCocycle (cosetRep (RightRep.trivial p L M) H) (cocycle_shapiro_induce H cH) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g; ext x
    have h1 : cosetFactor H 1 (g • x) = 1 := by ext; simp [cosetFactor]
    simp [cocycle_shapiro_induce, h1, hcH.1]
  · intro g; ext x
    have h1 : cosetFactor H 1 x = 1 := by ext; simp [cosetFactor]
    simp [cocycle_shapiro_induce, h1, hcH.2.1]
  · intro g h k; ext x
    change cH (cosetFactor H g (h • (k • x))) (cosetFactor H h (k • x)) +
        cH (cosetFactor H (g * h) (k • x)) (cosetFactor H k x) =
      cH (cosetFactor H g ((h * k) • x)) (cosetFactor H (h * k) x) +
        cH (cosetFactor H h (k • x)) (cosetFactor H k x)
    rw [cosetFactor_mul, cosetFactor_mul, mul_smul]
    simpa [RightRep.trivial] using
      hcH.2.2 (cosetFactor H g (h • (k • x))) (cosetFactor H h (k • x)) (cosetFactor H k x)

end ShapiroCocycle

/-! ### Lemma 2.4 (`regular`) and Lemma 2.5 (`iterate`) -/

section RegularIterate

variable {p : ℕ} {L : Type} [Group L] {M : Type} [AddCommGroup M] [Module (ZMod p) M]

/-- The free `𝔽_p[L]`-module `L → V` with right action `f^g(x) = f(gx)`. -/
def freeRep (p : ℕ) (L : Type) [Group L] (V : Type) [AddCommGroup V] [Module (ZMod p) V] :
    RightRep p L (L → V) where
  act g :=
    { toFun := fun f x => f (g * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  act_one := by ext f x; simp
  act_mul g h := by ext f x; simp [mul_assoc]

/-- Identification of `freeRep p L V` with `cosetRep (trivial p L V) ⊥`. -/
def freeRepIsoCoset (p : ℕ) (L : Type) [Group L] (V : Type) [AddCommGroup V] [Module (ZMod p) V] :
    RightRep.Iso (freeRep p L V) (cosetRep (RightRep.trivial p L V) ⊥) where
  equiv :=
    { toFun := fun f x => f ((QuotientGroup.quotientBot (G := L)) x)
      invFun := fun f g => f ((QuotientGroup.quotientBot (G := L)).symm g)
      left_inv := fun f => by ext g; rfl
      right_inv := fun f => by
        ext x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_act g f := by
    ext x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    change f (g * QuotientGroup.quotientBot (G := L) (QuotientGroup.mk y)) =
      f (QuotientGroup.quotientBot (G := L) (QuotientGroup.mk (g * y)))
    have h1 : QuotientGroup.quotientBot (G := L) (QuotientGroup.mk y) = y := rfl
    have h2 : QuotientGroup.quotientBot (G := L) (QuotientGroup.mk (g * y)) = g * y := rfl
    rw [h1, h2]

/-- Lemma 2.4(i): `h_L(M) = 0 ↔ M ≅ freeRep p L M^L`. -/
lemma hVal_eq_zero_iff_free [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) :
    hVal ρ = 0 ↔ Nonempty (RightRep.Iso ρ (freeRep p L ρ.fixed)) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  have : Fintype (L ⧸ (⊥ : Subgroup L)) := Fintype.ofFinite _
  constructor
  · intro hh0
    obtain ⟨r, hr⟩ := ρ.fixed.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    let emb : M →ₗ[ZMod p] (L → ρ.fixed) :=
      { toFun := fun m x => r (ρ.act x m)
        map_add' := fun a b => by ext x; simp [map_add]
        map_smul' := fun c a => by ext x; simp [map_smul] }
    have hemb_act : ∀ g m, emb (ρ.act g m) = (freeRep p L ρ.fixed).act g (emb m) := by
      intro g m; ext x; simp [emb, freeRep, ρ.act_mul_apply]
    have hker_inv : ρ.IsInv (LinearMap.ker emb) := by
      intro g m hm
      rw [LinearMap.mem_ker] at hm ⊢
      rw [hemb_act, hm, map_zero]
    have hemb_inj : Function.Injective emb := by
      rw [← LinearMap.ker_eq_bot]
      by_contra hne
      have : Nontrivial (LinearMap.ker emb) := Submodule.nontrivial_iff_ne_bot.mpr hne
      obtain ⟨⟨m, hm⟩, hm0, hmfix⟩ := RightRep.exists_ne_zero_fixed hL (ρ.sub _ hker_inv)
      have hm_fix' : m ∈ ρ.fixed := fun g => congrArg Subtype.val (hmfix g)
      have hrm : r m = ⟨m, hm_fix'⟩ := congrArg (fun l => l ⟨m, hm_fix'⟩) hr
      have h1 : emb m 1 = 0 := congrFun hm 1
      simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, ρ.act_one_apply, hrm] at h1
      have hm_eq0 : m = 0 := congrArg Subtype.val h1
      exact hm0 (Subtype.ext hm_eq0)
    have hcardBot : Nat.card (L ⧸ (⊥ : Subgroup L)) = Fintype.card L := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr (QuotientGroup.quotientBot (G := L)).toEquiv
    have hbBot : bVal (ρ.restrict (⊥ : Subgroup L)) = -(Module.finrank (ZMod p) M : ℤ) := by
      have hsubDer : Subsingleton (Der (ρ.restrict (⊥ : Subgroup L))) :=
        ⟨fun a b => Subtype.ext (funext fun x => by
          have hx : x = 1 := Subtype.ext x.2
          rw [hx]; exact (der_one _ a.2).trans (der_one _ b.2).symm)⟩
      have h0 : Module.finrank (ZMod p) (Der (ρ.restrict (⊥ : Subgroup L))) = 0 :=
        @Module.finrank_zero_of_subsingleton (ZMod p) _ _ _ _ _ hsubDer
      simp [bVal, h0]
    have hbd := restriction_bound hL ρ ⊥
    rw [hbBot, hcardBot] at hbd
    have hbρ : bVal ρ = -(Module.finrank (ZMod p) ρ.fixed : ℤ) := by
      have hcoe := hVal_coe ρ
      rw [hh0, Nat.cast_zero] at hcoe
      linarith
    rw [hbρ] at hbd
    have hdim_ge : Fintype.card L * Module.finrank (ZMod p) ρ.fixed ≤
        Module.finrank (ZMod p) M := by
      have : (Fintype.card L : ℤ) * (Module.finrank (ZMod p) ρ.fixed : ℤ) ≤
          (Module.finrank (ZMod p) M : ℤ) := by linarith
      exact_mod_cast this
    have hdim_free : Module.finrank (ZMod p) (L → ρ.fixed) =
        Fintype.card L * Module.finrank (ZMod p) ρ.fixed := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hemb_bij : Function.Bijective emb := by
      refine ⟨hemb_inj, ?_⟩
      rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq]
      have h1 := LinearMap.finrank_range_of_inj hemb_inj
      have h2 := Submodule.finrank_le (LinearMap.range emb)
      omega
    exact ⟨⟨LinearEquiv.ofBijective emb hemb_bij, hemb_act⟩⟩
  · rintro ⟨e⟩
    rw [hVal_of_iso e, hVal_of_iso (freeRepIsoCoset p L ρ.fixed)]
    have hb := (bVal_cosetRep (RightRep.trivial p L ρ.fixed) ⊥).2
    have hb_triv : bVal ((RightRep.trivial p L ρ.fixed).restrict ⊥) =
        -(Module.finrank (ZMod p) ρ.fixed : ℤ) := by
      have hsub : Subsingleton (Der ((RightRep.trivial p L ρ.fixed).restrict ⊥)) :=
        ⟨fun a b => Subtype.ext (funext fun x => by
          have hx : x = 1 := Subtype.ext x.2
          rw [hx]; exact (der_one _ a.2).trans (der_one _ b.2).symm)⟩
      have h0 : Module.finrank (ZMod p) (Der ((RightRep.trivial p L ρ.fixed).restrict ⊥)) = 0 :=
        @Module.finrank_zero_of_subsingleton (ZMod p) _ _ _ _ _ hsub
      simp [bVal, h0]
    have hfix_free : (freeRep p L ρ.fixed).fixed ≃ₗ[ZMod p] ρ.fixed :=
      { toFun := fun f => f.1 1
        invFun := fun v => ⟨fun _ => v, fun _ => rfl⟩
        left_inv := fun f => by
          ext x
          have hx := congrFun (f.2 x) 1
          simpa [freeRep] using hx.symm
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcoe := hVal_coe (freeRep p L ρ.fixed)
    have hb_free : bVal (freeRep p L ρ.fixed) = -(Module.finrank (ZMod p) ρ.fixed : ℤ) := by
      rw [bVal_of_iso (freeRepIsoCoset p L ρ.fixed), hb, hb_triv]
    rw [hb_free, hfix_free.finrank_eq, neg_add_cancel] at hcoe
    have hfree0 : hVal (freeRep p L ρ.fixed) = 0 := by exact_mod_cast hcoe
    rw [← hVal_of_iso (freeRepIsoCoset p L ρ.fixed)]
    exact hfree0

/-- Lemma 2.4(ii) (2-cocycle form): if `h_L(M) = 0`, every normalized 2-cocycle is a coboundary. -/
lemma split_cocycle_of_hVal_zero [Fact p.Prime] [Finite L] [Finite M]
    (hL : IsPGroup p L) (ρ : RightRep p L M) (hh0 : hVal ρ = 0)
    (c : L → L → M) (hc : IsTwoCocycle ρ c) :
    ∃ ψ : L → M, ∀ g h : L, c g h = ρ.act h (ψ g) + ψ h - ψ (g * h) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype M := Fintype.ofFinite M
  have : Fintype (L ⧸ (⊥ : Subgroup L)) := Fintype.ofFinite _
  obtain ⟨e⟩ := (hVal_eq_zero_iff_free hL ρ).mp hh0
  have hcardBot : Nat.card (L ⧸ (⊥ : Subgroup L)) = Fintype.card L := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (QuotientGroup.quotientBot (G := L)).toEquiv
  have hdimM : Module.finrank (ZMod p) M = Fintype.card L * Module.finrank (ZMod p) ρ.fixed := by
    rw [e.equiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hbBot : bVal (ρ.restrict (⊥ : Subgroup L)) = -(Module.finrank (ZMod p) M : ℤ) := by
    have hsub : Subsingleton (Der (ρ.restrict (⊥ : Subgroup L))) :=
      ⟨fun a b => Subtype.ext (funext fun x => by
        have hx : x = 1 := Subtype.ext x.2
        rw [hx]; exact (der_one _ a.2).trans (der_one _ b.2).symm)⟩
    have h0 : Module.finrank (ZMod p) (Der (ρ.restrict (⊥ : Subgroup L))) = 0 :=
      @Module.finrank_zero_of_subsingleton (ZMod p) _ _ _ _ _ hsub
    simp [bVal, h0]
  have hbρ : bVal ρ = -(Module.finrank (ZMod p) ρ.fixed : ℤ) := by
    have hcoe := hVal_coe ρ
    rw [hh0, Nat.cast_zero] at hcoe; linarith
  have heq : bVal (ρ.restrict (⊥ : Subgroup L)) =
      (Nat.card (L ⧸ (⊥ : Subgroup L)) : ℤ) * bVal ρ := by
    rw [hbBot, hcardBot, hbρ, hdimM]; push_cast; ring
  exact split_cocycle hL ρ ⊥ heq c hc (fun u v => by
    have hu : u.1 = 1 := u.2
    rw [hu, hc.1])

/-- Lemma 2.4(iii): for odd `p` and a nonzero free `𝔽_p[L]`-module, `(g - 1)^2 ≠ 0` for `g ≠ 1`. -/
lemma free_sq_sub_one_ne_zero [Fact p.Prime] [Finite L] [Finite M]
    (hodd : p ≠ 2) (hL : IsPGroup p L) (ρ : RightRep p L M)
    [Nontrivial M] (hh0 : hVal ρ = 0) {g : L} (hg : g ≠ 1) :
    ∃ m : M, ρ.act g (ρ.act g m) - 2 • ρ.act g m + m ≠ 0 := by
  classical
  obtain ⟨e⟩ := (hVal_eq_zero_iff_free hL ρ).mp hh0
  obtain ⟨v, hv0, hvfix⟩ := RightRep.exists_ne_zero_fixed hL ρ
  let f : L → ρ.fixed := fun x => if x = 1 then ⟨v, hvfix⟩ else 0
  let m : M := e.equiv.symm f
  refine ⟨m, ?_⟩
  intro hzero
  have h1 := congrArg (fun y => (e.equiv y) g⁻¹) hzero
  have hm : e.equiv m = f := e.equiv.apply_symm_apply f
  simp only [map_add, map_sub, map_nsmul, map_zero, e.map_act, hm,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at h1
  change f (g * (g * g⁻¹)) - 2 • f (g * g⁻¹) + f g⁻¹ = 0 at h1
  rw [mul_inv_cancel, mul_one] at h1
  have hg1 : g ≠ 1 := hg
  have hginv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
  simp only [f, hg1, hginv, ↓reduceIte, zero_sub, add_zero, neg_eq_zero] at h1
  have h2 : (2 : ZMod p) • v = 0 := by
    have h' : (2 : ℕ) • v = 0 := congrArg Subtype.val h1
    simpa [two_smul] using h'
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hp : p.Prime := Fact.out
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  rcases smul_eq_zero.mp h2 with h2z | hvz
  · exact h2ne h2z
  · exact hv0 hvz

/-- Lemma 2.5: Iteration formula for `α ∈ MulAut P` inducing id on `P/E` and `e ↦ e * s(e)` on `E`
    with `s(s(e)) = 1`. -/
lemma iterate_aut_formula {P : Type} [Group P]
    (α : MulAut P) (E : Subgroup P) [E.Normal]
    (_hE_inv : ∀ e ∈ E, α e ∈ E)
    (s : E →* E) (hs : ∀ e : E, α e.1 = e.1 * (s e).1) (hs2 : ∀ e : E, s (s e) = 1)
    (hquot : ∀ g : P, g⁻¹ * α g ∈ E) :
    (∀ e f : E, f.1 * (s e).1 = (s e).1 * f.1) ∧
    ∀ (n : ℕ) (g : P),
      let eg : E := ⟨g⁻¹ * α g, hquot g⟩
      (α ^ n) g = g * eg.1 ^ n * (s eg).1 ^ n.choose 2 := by
  have hcent : ∀ e f : E, f.1 * (s e).1 = (s e).1 * f.1 := by
    intro e f
    have h1 : α (e.1 * f.1) = α e.1 * α f.1 := map_mul α e.1 f.1
    have h2 : α (e.1 * f.1) = (e * f).1 * (s (e * f)).1 := hs (e * f)
    rw [h2, hs e, hs f, map_mul] at h1
    simp only [Subgroup.coe_mul] at h1
    -- h1 : e * f * (s e * s f) = e * s e * (f * s f)
    have h3 : e.1 * (f.1 * (s e).1) * (s f).1 = e.1 * ((s e).1 * f.1) * (s f).1 := by
      simpa [mul_assoc] using h1
    exact mul_left_cancel (mul_right_cancel h3)
  refine ⟨hcent, fun n g => ?_⟩
  dsimp only
  set eg : E := ⟨g⁻¹ * α g, hquot g⟩ with heg_def
  induction n with
  | zero => simp
  | succ n ih =>
    have hαg : α g = g * eg.1 := by simp [eg]
    let w : E := eg ^ n * (s eg) ^ n.choose 2
    have hw_val : w.1 = eg.1 ^ n * (s eg).1 ^ n.choose 2 := by simp [w]
    have hsw : s w = s eg ^ n := by
      simp [w, map_mul, map_pow, hs2]
    have hcomm : ∀ k : ℕ, ∀ x : E, x.1 * (s eg).1 ^ k = (s eg).1 ^ k * x.1 := by
      intro k x
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', ← mul_assoc, hcent eg x, mul_assoc, ihk, ← mul_assoc]
    have hstep : (α ^ (n + 1)) g = α ((α ^ n) g) := by
      rw [pow_succ']
      rfl
    rw [hstep, ih, mul_assoc, ← hw_val, map_mul, hαg, hs w, hsw, hw_val]
    have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hchoose, pow_add, pow_succ']
    simp only [Subgroup.coe_pow]
    group

/-- Corollary of Lemma 2.5 for odd prime `p`: `α ^ p = 1`. -/
lemma iterate_aut_pow_prime {P : Type} [Group P] {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (α : MulAut P) (E : Subgroup P) [E.Normal]
    (hE_inv : ∀ e ∈ E, α e ∈ E)
    (hE_exp : ∀ e ∈ E, e ^ p = 1)
    (s : E →* E) (hs : ∀ e : E, α e.1 = e.1 * (s e).1) (hs2 : ∀ e : E, s (s e) = 1)
    (hquot : ∀ g : P, g⁻¹ * α g ∈ E) :
    α ^ p = 1 := by
  have hform := (iterate_aut_formula α E hE_inv s hs hs2 hquot).2
  ext g
  rw [hform p g]
  have hdvd : p ∣ p.choose 2 := by
    have h2 : 2 ∣ p - 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd'
      · exact absurd rfl hodd
      · omega
    obtain ⟨k, hk⟩ := h2
    have hch : p.choose 2 = p * k := by
      rw [Nat.choose_two_right, hk, ← mul_assoc, mul_comm p 2, mul_assoc,
        Nat.mul_div_right _ (by norm_num)]
    exact ⟨k, hch⟩
  obtain ⟨k, hk⟩ := hdvd
  have h1 : (⟨g⁻¹ * α g, hquot g⟩ : E).1 ^ p = 1 := hE_exp _ (hquot g)
  have h2 : (s ⟨g⁻¹ * α g, hquot g⟩).1 ^ p.choose 2 = 1 := by
    rw [hk, pow_mul, hE_exp _ (s _).2, one_pow]
  rw [h1, h2, mul_one, mul_one]
  rfl

/-- Corollary of Lemma 2.5 for `p = 2`: `α^2(g) = g * s(e_g)`. -/
lemma iterate_aut_sq_two {P : Type} [Group P]
    (α : MulAut P) (E : Subgroup P) [E.Normal]
    (hE_inv : ∀ e ∈ E, α e ∈ E)
    (hE_exp : ∀ e ∈ E, e ^ 2 = 1)
    (s : E →* E) (hs : ∀ e : E, α e.1 = e.1 * (s e).1) (hs2 : ∀ e : E, s (s e) = 1)
    (hquot : ∀ g : P, g⁻¹ * α g ∈ E) (g : P) :
    (α ^ 2) g = g * (s ⟨g⁻¹ * α g, hquot g⟩).1 := by
  have hform := (iterate_aut_formula α E hE_inv s hs hs2 hquot).2 2 g
  rw [hform, hE_exp _ (hquot g), mul_one]
  simp

end RegularIterate

end BerkovichOuterOrder
