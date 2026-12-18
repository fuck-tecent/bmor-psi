import Mathlib

namespace BenGreenU4SeparatedAux

noncomputable section

open Finset BigOperators
open scoped Matrix

/-! ### Part 1: Basic matrix rank inequalities over a field -/

section BasicRank

variable {K : Type*} [Field K]

lemma rank_add_le {i j : ℕ} (A B : Matrix (Fin i) (Fin j) K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_
    (Submodule.finrank_add_le_finrank_add_finrank
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

lemma rank_neg_le {i j : ℕ} (A : Matrix (Fin i) (Fin j) K) :
    (-A).rank ≤ A.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact Submodule.neg_mem _ ⟨x, rfl⟩

lemma rank_neg {i j : ℕ} (A : Matrix (Fin i) (Fin j) K) :
    (-A).rank = A.rank :=
  le_antisymm (rank_neg_le A) (by simpa using rank_neg_le (-A))

lemma rank_sub_le {i j : ℕ} (A B : Matrix (Fin i) (Fin j) K) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg, ← rank_neg B]
  exact rank_add_le A (-B)

lemma rank_smul_le {i j : ℕ} (c : K) (A : Matrix (Fin i) (Fin j) K) :
    (c • A).rank ≤ A.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ c ⟨x, rfl⟩

lemma rank_smul_eq {i j : ℕ} {c : K} (hc : c ≠ 0) (A : Matrix (Fin i) (Fin j) K) :
    (c • A).rank = A.rank := by
  apply le_antisymm (rank_smul_le c A)
  have h := rank_smul_le c⁻¹ (c • A)
  rwa [inv_smul_smul₀ hc] at h

lemma rank_zero {i j : ℕ} : (0 : Matrix (Fin i) (Fin j) K).rank = 0 := by
  unfold Matrix.rank
  have h : LinearMap.range (0 : Matrix (Fin i) (Fin j) K).mulVecLin = ⊥ := by
    ext v
    simp
  rw [h, finrank_bot]

lemma rank_eq_zero_iff {i j : ℕ} (A : Matrix (Fin i) (Fin j) K) :
    A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    unfold Matrix.rank at h
    have hbot : LinearMap.range A.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h
    ext r c
    have hmem : A.mulVecLin (Pi.single c 1) ∈ (⊥ : Submodule K (Fin i → K)) := by
      rw [← hbot]
      exact ⟨Pi.single c 1, rfl⟩
    rw [Submodule.mem_bot] at hmem
    have := congr_fun hmem r
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  · rintro rfl
    exact rank_zero

lemma rank_sum_le {ι : Type*} {i j : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin i) (Fin j) K) :
    (∑ a ∈ s, f a).rank ≤ ∑ a ∈ s, (f a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (rank_add_le _ _) (Nat.add_le_add_left ih _)

end BasicRank

/-! ### Part 2: Subspace quotient dimension, orthogonality, and projection rank `rho` -/

section SubspaceProj

variable {K : Type*} [Field K]

abbrev Vec (K : Type*) (m : ℕ) := Fin m → K
abbrev Mat (K : Type*) (m : ℕ) := Matrix (Fin m) (Fin m) K

def qdim {m : ℕ} (D S : Submodule K (Vec K m)) : ℕ :=
  Module.finrank K (S.map D.mkQ)

lemma qdim_add_inf {m : ℕ} (D S : Submodule K (Vec K m)) :
    qdim D S + Module.finrank K ↥(S ⊓ D) = Module.finrank K ↥S := by
  unfold qdim
  let f : ↥S →ₗ[K] Vec K m ⧸ D := D.mkQ.comp S.subtype
  have hr : LinearMap.range f = S.map D.mkQ := by
    ext x
    simp [f, Submodule.mem_map]
  have hk : Module.finrank K ↥(LinearMap.ker f) = Module.finrank K ↥(S ⊓ D) := by
    let e : ↥(LinearMap.ker f) ≃ₗ[K] ↥(S ⊓ D) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, (Submodule.Quotient.mk_eq_zero D).mp x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, (Submodule.Quotient.mk_eq_zero D).mpr y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, hk] at h
  exact h

lemma qdim_add_finrank {m : ℕ} (D S : Submodule K (Vec K m)) :
    qdim D S + Module.finrank K ↥D = Module.finrank K ↥(S ⊔ D) := by
  have h1 := qdim_add_inf D S
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S D
  omega

lemma qdim_mono_right {m : ℕ} {D S₁ S₂ : Submodule K (Vec K m)} (h : S₁ ≤ S₂) :
    qdim D S₁ ≤ qdim D S₂ := by
  unfold qdim
  exact Submodule.finrank_mono (Submodule.map_mono h)

lemma qdim_anti_left {m : ℕ} {D₁ D₂ S : Submodule K (Vec K m)} (h : D₁ ≤ D₂) :
    qdim D₂ S ≤ qdim D₁ S := by
  have h1 := qdim_add_inf D₁ S
  have h2 := qdim_add_inf D₂ S
  have h3 : Module.finrank K ↥(S ⊓ D₁) ≤ Module.finrank K ↥(S ⊓ D₂) :=
    Submodule.finrank_mono (inf_le_inf_left S h)
  omega

lemma qdim_bot {m : ℕ} (S : Submodule K (Vec K m)) :
    qdim (⊥ : Submodule K (Vec K m)) S = Module.finrank K ↥S := by
  have h := qdim_add_inf (⊥ : Submodule K (Vec K m)) S
  rw [inf_bot_eq, finrank_bot, add_zero] at h
  exact h

lemma qdim_le_finrank {m : ℕ} (D S : Submodule K (Vec K m)) :
    qdim D S ≤ Module.finrank K ↥S := by
  have h := qdim_add_inf D S
  omega

lemma qdim_eq_zero_of_le {m : ℕ} {D S : Submodule K (Vec K m)} (h : S ≤ D) :
    qdim D S = 0 := by
  have h1 := qdim_add_inf D S
  rw [inf_eq_left.mpr h] at h1
  omega

lemma qdim_le_add_qdim {m : ℕ} (D₁ D₂ S : Submodule K (Vec K m)) :
    qdim D₁ S ≤ qdim D₂ S + qdim D₁ D₂ := by
  have h1 := qdim_add_finrank D₁ S
  have h2 := qdim_add_finrank D₂ S
  have h3 := qdim_add_finrank D₁ D₂
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (S ⊔ D₂) (D₂ ⊔ D₁)
  have h5 : S ⊔ D₁ ≤ (S ⊔ D₂) ⊔ (D₂ ⊔ D₁) :=
    sup_le (le_trans le_sup_left le_sup_left) (le_trans le_sup_right le_sup_right)
  have h6 : D₂ ≤ (S ⊔ D₂) ⊓ (D₂ ⊔ D₁) := le_inf le_sup_right le_sup_left
  have h5' := Submodule.finrank_mono h5
  have h6' := Submodule.finrank_mono h6
  omega

lemma qdim_inf_left_le {m : ℕ} (A₁ A₂ S : Submodule K (Vec K m)) :
    qdim (A₁ ⊓ A₂) S ≤ qdim A₁ S + qdim A₂ S := by
  let f : ↥S →ₗ[K] (Vec K m ⧸ A₁) × (Vec K m ⧸ A₂) :=
    (A₁.mkQ.prod A₂.mkQ).comp S.subtype
  have hk : Module.finrank K ↥(LinearMap.ker f) = Module.finrank K ↥(S ⊓ (A₁ ⊓ A₂)) := by
    let e : ↥(LinearMap.ker f) ≃ₗ[K] ↥(S ⊓ (A₁ ⊓ A₂)) :=
      { toFun := fun x =>
          ⟨x.1.1, x.1.2,
            (Submodule.Quotient.mk_eq_zero A₁).mp (congr_arg Prod.fst x.2),
            (Submodule.Quotient.mk_eq_zero A₂).mp (congr_arg Prod.snd x.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y =>
          ⟨⟨y.1, y.2.1⟩, Prod.ext
            ((Submodule.Quotient.mk_eq_zero A₁).mpr y.2.2.1)
            ((Submodule.Quotient.mk_eq_zero A₂).mpr y.2.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hr : LinearMap.range f ≤ (S.map A₁.mkQ).prod (S.map A₂.mkQ) := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  have hr' : Module.finrank K ↥(LinearMap.range f) ≤ qdim A₁ S + qdim A₂ S := by
    let eprod : ↥((S.map A₁.mkQ).prod (S.map A₂.mkQ)) ≃ₗ[K]
        ↥(S.map A₁.mkQ) × ↥(S.map A₂.mkQ) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc Module.finrank K ↥(LinearMap.range f)
        ≤ Module.finrank K ↥((S.map A₁.mkQ).prod (S.map A₂.mkQ)) := Submodule.finrank_mono hr
      _ = Module.finrank K (↥(S.map A₁.mkQ) × ↥(S.map A₂.mkQ)) := eprod.finrank_eq
      _ = Module.finrank K ↥(S.map A₁.mkQ) + Module.finrank K ↥(S.map A₂.mkQ) :=
          Module.finrank_prod
      _ = qdim A₁ S + qdim A₂ S := rfl
  have h := LinearMap.finrank_range_add_finrank_ker f
  have hq := qdim_add_inf (A₁ ⊓ A₂) S
  omega

lemma qdim_inf_add_qdim_sup_le {m : ℕ} (D U Z : Submodule K (Vec K m)) :
    qdim D (U ⊓ Z) + qdim (D ⊔ U) Z ≤ qdim D Z := by
  have h1 := qdim_add_finrank D (U ⊓ Z)
  have h2 := qdim_add_finrank (D ⊔ U) Z
  have h3 := qdim_add_finrank D Z
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (Z ⊔ D) (D ⊔ U)
  have hsup : (Z ⊔ D) ⊔ (D ⊔ U) = Z ⊔ (D ⊔ U) := by
    rw [sup_assoc, ← sup_assoc D D U, sup_idem]
  have hle : (U ⊓ Z) ⊔ D ≤ (Z ⊔ D) ⊓ (D ⊔ U) :=
    sup_le (le_inf (le_trans inf_le_right le_sup_left) (le_trans inf_le_left le_sup_right))
      (le_inf le_sup_right le_sup_left)
  have hle' := Submodule.finrank_mono hle
  rw [hsup] at h4
  omega

/-! Dot product and orthogonal complement -/

def dotVec {m : ℕ} (u v : Vec K m) : K := ∑ i, u i * v i

lemma dotVec_comm {m : ℕ} (u v : Vec K m) : dotVec u v = dotVec v u := by
  unfold dotVec
  congr 1; ext i; ring

lemma dotVec_add_left {m : ℕ} (u₁ u₂ v : Vec K m) :
    dotVec (u₁ + u₂) v = dotVec u₁ v + dotVec u₂ v := by
  simp [dotVec, add_mul, Finset.sum_add_distrib]

lemma dotVec_add_right {m : ℕ} (u v₁ v₂ : Vec K m) :
    dotVec u (v₁ + v₂) = dotVec u v₁ + dotVec u v₂ := by
  simp [dotVec, mul_add, Finset.sum_add_distrib]

lemma dotVec_smul_left {m : ℕ} (c : K) (u v : Vec K m) :
    dotVec (c • u) v = c * dotVec u v := by
  simp [dotVec, Finset.mul_sum, mul_assoc]

lemma dotVec_smul_right {m : ℕ} (c : K) (u v : Vec K m) :
    dotVec u (c • v) = c * dotVec u v := by
  rw [dotVec_comm, dotVec_smul_left, dotVec_comm]

lemma dotVec_mulVec_transpose {m : ℕ} (M : Mat K m) (u v : Vec K m) :
    dotVec (Mᵀ.mulVecLin u) v = dotVec u (M.mulVecLin v) := by
  simp only [dotVec, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext i; congr 1; ext j; ring

def orth {m : ℕ} (U : Submodule K (Vec K m)) : Submodule K (Vec K m) :=
  { carrier := {v | ∀ u ∈ U, dotVec u v = 0}
    zero_mem' := fun u _ => by simp [dotVec]
    smul_mem' := fun c {_} hv u hu => by rw [dotVec_smul_right, hv u hu, mul_zero], add_mem' := fun h₁ h₂ u hu => by
      rw [dotVec_add_right, h₁ u hu, h₂ u hu, add_zero] }

lemma orth_antitone {m : ℕ} {U V : Submodule K (Vec K m)} (h : U ≤ V) :
    orth V ≤ orth U := fun _ hv u hu => hv u (h hu)

lemma orth_sup {m : ℕ} (U V : Submodule K (Vec K m)) :
    orth (U ⊔ V) = orth U ⊓ orth V := by
  ext x
  simp only [Submodule.mem_inf]
  constructor
  · intro hx
    exact ⟨fun u hu => hx u (Submodule.mem_sup_left hu),
      fun v hv => hx v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rw [dotVec_add_left, h1 u hu, h2 v hv, add_zero]

lemma orth_bot {m : ℕ} : orth (⊥ : Submodule K (Vec K m)) = ⊤ := by
  ext v
  simp [orth, dotVec]

lemma finrank_orth {m : ℕ} (U : Submodule K (Vec K m)) :
    Module.finrank K ↥(orth U) + Module.finrank K ↥U = m := by
  let φ : Vec K m →ₗ[K] Module.Dual K ↥U :=
    { toFun := fun v =>
        { toFun := fun u => dotVec u.1 v
          map_add' := fun u₁ u₂ => dotVec_add_left u₁.1 u₂.1 v
          map_smul' := fun c u => by simp [dotVec_smul_left] }
      map_add' := fun v₁ v₂ => by ext u; exact dotVec_add_right u.1 v₁ v₂
      map_smul' := fun c v => by ext u; simp [dotVec_smul_right] }
  have hker : LinearMap.ker φ = orth U := by
    ext v
    constructor
    · intro hv u hu
      exact LinearMap.congr_fun hv ⟨u, hu⟩
    · intro hv
      ext ⟨u, hu⟩
      exact hv u hu
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨g, hg⟩ := Submodule.exists_isCompl U
    let fext : Vec K m →ₗ[K] K := f.comp (Submodule.projectionOnto U g hg)
    refine ⟨fun i => fext (Pi.single i 1), ?_⟩
    ext ⟨u, hu⟩
    have hu_eq : u = ∑ i : Fin m, u i • Pi.single i (1 : K) := by
      ext j
      simp [Pi.single_apply]
    change dotVec u (fun i => fext (Pi.single i 1)) = f ⟨u, hu⟩
    have h1 : fext u = dotVec u (fun i => fext (Pi.single i 1)) := by
      conv_lhs => rw [hu_eq]
      simp [map_sum, map_smul, dotVec]
    rw [← h1]
    change f (Submodule.projectionOnto U g hg (⟨u, hu⟩ : ↥U)) = f ⟨u, hu⟩
    rw [Submodule.projectionOnto_apply_left hg]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, hrange, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at h
  omega

lemma le_orth_orth {m : ℕ} (U : Submodule K (Vec K m)) : U ≤ orth (orth U) := by
  intro u hu v hv
  rw [dotVec_comm]
  exact hv u hu

lemma orth_orth {m : ℕ} (U : Submodule K (Vec K m)) : orth (orth U) = U := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_orth_orth U)
  have h1 := finrank_orth U
  have h2 := finrank_orth (orth U)
  omega

lemma ker_mulVecLin_eq_orth_row {m : ℕ} (M : Mat K m) :
    LinearMap.ker M.mulVecLin = orth (LinearMap.range Mᵀ.mulVecLin) := by
  ext v
  simp only [LinearMap.mem_ker, orth, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.mem_range]
  constructor
  · rintro hv _ ⟨u, rfl⟩
    rw [dotVec_mulVec_transpose, hv]
    simp [dotVec]
  · intro hv
    ext i
    have hi := hv (Mᵀ.mulVecLin (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
    rw [dotVec_mulVec_transpose] at hi
    simpa [dotVec, Pi.single_apply] using hi

lemma range_transpose_eq_orth_ker {m : ℕ} (M : Mat K m) :
    LinearMap.range Mᵀ.mulVecLin = orth (LinearMap.ker M.mulVecLin) := by
  rw [ker_mulVecLin_eq_orth_row, orth_orth]

/-! Projections and projection rank `rho` -/

lemma exists_proj_of_isCompl {m : ℕ} {D C : Submodule K (Vec K m)} (h : IsCompl D C) :
    ∃ P : Mat K m, P * P = P ∧
      LinearMap.range P.mulVecLin = D ∧
      LinearMap.ker P.mulVecLin = C ∧
      LinearMap.ker (1 - P).mulVecLin = D ∧
      LinearMap.range (1 - Pᵀ).mulVecLin = orth D := by
  let f : Vec K m →ₗ[K] Vec K m := D.subtype.comp (Submodule.projectionOnto D C h)
  let P : Mat K m := LinearMap.toMatrix' f
  have hPf : P.mulVecLin = f := by
    apply LinearMap.ext; intro v; ext i
    change (Matrix.toLin' (LinearMap.toMatrix' f)) v i = f v i
    rw [Matrix.toLin'_toMatrix']
  have hff : f.comp f = f := by
    apply LinearMap.ext; intro v
    simp only [f, LinearMap.comp_apply, Submodule.coe_subtype]
    exact congr_arg Subtype.val (Submodule.projectionOnto_apply_left h (Submodule.projectionOnto D C h v))
  have hPP : P * P = P := by
    apply Matrix.toLin'.injective
    change (P * P).mulVecLin = P.mulVecLin
    rw [Matrix.mulVecLin_mul, hPf, hff]
  have hrangeP : LinearMap.range P.mulVecLin = D := by
    rw [hPf]
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact (Submodule.projectionOnto D C h w).2
    · intro hv
      refine ⟨v, ?_⟩
      change ((Submodule.projectionOnto D C h (⟨v, hv⟩ : ↥D)) : Vec K m) = v
      rw [Submodule.projectionOnto_apply_left h]
  have hkerP : LinearMap.ker P.mulVecLin = C := by
    rw [hPf]
    ext v
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_eq_zero]
    rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
  have hker1P : LinearMap.ker (1 - P).mulVecLin = D := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
    constructor
    · intro hv
      rw [← hrangeP]
      exact ⟨v, hv.symm⟩
    · intro hv
      rw [← hrangeP] at hv
      rcases hv with ⟨w, rfl⟩
      have : (P * P).mulVecLin w = P.mulVecLin w := by rw [hPP]
      simpa [Matrix.mulVecLin_mul] using this.symm
  have hrange1Pt : LinearMap.range (1 - Pᵀ).mulVecLin = orth D := by
    have h1 : (1 - Pᵀ) = (1 - P)ᵀ := by simp
    rw [h1, range_transpose_eq_orth_ker, hker1P]
  exact ⟨P, hPP, hrangeP, hkerP, hker1P, hrange1Pt⟩

lemma exists_proj {m : ℕ} (D : Submodule K (Vec K m)) :
    ∃ P : Mat K m, P * P = P ∧
      LinearMap.range P.mulVecLin = D ∧
      LinearMap.ker (1 - P).mulVecLin = D ∧
      LinearMap.range (1 - Pᵀ).mulVecLin = orth D := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl D
  obtain ⟨P, h1, h2, _, h4, h5⟩ := exists_proj_of_isCompl hC
  exact ⟨P, h1, h2, h4, h5⟩

def rho {m : ℕ} (M : Mat K m) (L R : Submodule K (Vec K m)) : ℕ :=
  qdim L ((orth R).map M.mulVecLin)

lemma finrank_map_eq_qdim_of_ker {m : ℕ} (A : Mat K m) (L S : Submodule K (Vec K m))
    (hker : LinearMap.ker A.mulVecLin = L) :
    Module.finrank K ↥(S.map A.mulVecLin) = qdim L S := by
  let f : ↥S →ₗ[K] Vec K m := A.mulVecLin.comp S.subtype
  have hr : LinearMap.range f = S.map A.mulVecLin := by
    ext x; simp [f, Submodule.mem_map]
  have hk : Module.finrank K ↥(LinearMap.ker f) = Module.finrank K ↥(S ⊓ L) := by
    let e : ↥(LinearMap.ker f) ≃ₗ[K] ↥(S ⊓ L) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by rw [← hker]; exact x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, by change A.mulVecLin y.1 = 0; rw [← LinearMap.mem_ker, hker]; exact y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have hr' : Module.finrank K ↥(LinearMap.range f) = Module.finrank K ↥(S.map A.mulVecLin) := by
    rw [hr]
  have h2 := qdim_add_inf L S
  rw [hr', hk] at h1
  omega

lemma rho_eq_rank_proj {m : ℕ} (M P_L P_R : Mat K m) (L R : Submodule K (Vec K m))
    (hL : LinearMap.ker (1 - P_L).mulVecLin = L)
    (hR : LinearMap.range (1 - P_Rᵀ).mulVecLin = orth R) :
    rho M L R = ((1 - P_L) * M * (1 - P_Rᵀ)).rank := by
  unfold rho Matrix.rank
  have hrange : LinearMap.range ((1 - P_L) * M * (1 - P_Rᵀ)).mulVecLin =
      ((orth R).map M.mulVecLin).map (1 - P_L).mulVecLin := by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, hR,
      Submodule.map_comp]
  rw [hrange, finrank_map_eq_qdim_of_ker _ L _ hL]

lemma rho_transpose {m : ℕ} (M : Mat K m) (L R : Submodule K (Vec K m)) :
    rho Mᵀ R L = rho M L R := by
  obtain ⟨P_L, _, _, hLker, hLrt⟩ := exists_proj L
  obtain ⟨P_R, _, _, hRker, hRrt⟩ := exists_proj R
  rw [rho_eq_rank_proj M P_L P_R L R hLker hRrt,
      rho_eq_rank_proj Mᵀ P_R P_L R L hRker hLrt]
  rw [← Matrix.rank_transpose]
  congr 1
  simp [Matrix.mul_assoc]

lemma rho_add_le {m : ℕ} (M₁ M₂ : Mat K m) (L R : Submodule K (Vec K m)) :
    rho (M₁ + M₂) L R ≤ rho M₁ L R + rho M₂ L R := by
  obtain ⟨P_L, _, _, hLker, _⟩ := exists_proj L
  obtain ⟨P_R, _, _, _, hRrt⟩ := exists_proj R
  rw [rho_eq_rank_proj (M₁ + M₂) P_L P_R L R hLker hRrt,
      rho_eq_rank_proj M₁ P_L P_R L R hLker hRrt,
      rho_eq_rank_proj M₂ P_L P_R L R hLker hRrt]
  have : (1 - P_L) * (M₁ + M₂) * (1 - P_Rᵀ) =
      (1 - P_L) * M₁ * (1 - P_Rᵀ) + (1 - P_L) * M₂ * (1 - P_Rᵀ) := by
    rw [mul_add, add_mul]
  rw [this]
  exact rank_add_le _ _

lemma rho_neg {m : ℕ} (M : Mat K m) (L R : Submodule K (Vec K m)) :
    rho (-M) L R = rho M L R := by
  obtain ⟨P_L, _, _, hLker, _⟩ := exists_proj L
  obtain ⟨P_R, _, _, _, hRrt⟩ := exists_proj R
  rw [rho_eq_rank_proj (-M) P_L P_R L R hLker hRrt,
      rho_eq_rank_proj M P_L P_R L R hLker hRrt]
  have : (1 - P_L) * (-M) * (1 - P_Rᵀ) = -((1 - P_L) * M * (1 - P_Rᵀ)) := by
    simp
  rw [this, rank_neg]

lemma rho_sub_le {m : ℕ} (M₁ M₂ : Mat K m) (L R : Submodule K (Vec K m)) :
    rho (M₁ - M₂) L R ≤ rho M₁ L R + rho M₂ L R := by
  rw [sub_eq_add_neg, ← rho_neg M₂ L R]
  exact rho_add_le M₁ (-M₂) L R

lemma rho_smul_le {m : ℕ} (c : K) (M : Mat K m) (L R : Submodule K (Vec K m)) :
    rho (c • M) L R ≤ rho M L R := by
  obtain ⟨P_L, _, _, hLker, _⟩ := exists_proj L
  obtain ⟨P_R, _, _, _, hRrt⟩ := exists_proj R
  rw [rho_eq_rank_proj (c • M) P_L P_R L R hLker hRrt,
      rho_eq_rank_proj M P_L P_R L R hLker hRrt]
  have : (1 - P_L) * (c • M) * (1 - P_Rᵀ) = c • ((1 - P_L) * M * (1 - P_Rᵀ)) := by
    simp
  rw [this]
  exact rank_smul_le c _

lemma rho_anti_left {m : ℕ} (M : Mat K m) {L₁ L₂ R : Submodule K (Vec K m)} (h : L₁ ≤ L₂) :
    rho M L₂ R ≤ rho M L₁ R := qdim_anti_left h

lemma rho_anti_right {m : ℕ} (M : Mat K m) {L R₁ R₂ : Submodule K (Vec K m)} (h : R₁ ≤ R₂) :
    rho M L R₂ ≤ rho M L R₁ := by
  rw [← rho_transpose M L R₂, ← rho_transpose M L R₁]
  exact rho_anti_left Mᵀ h

lemma rho_le_rank {m : ℕ} (M : Mat K m) (L R : Submodule K (Vec K m)) :
    rho M L R ≤ M.rank := by
  obtain ⟨P_L, _, _, hLker, _⟩ := exists_proj L
  obtain ⟨P_R, _, _, _, hRrt⟩ := exists_proj R
  rw [rho_eq_rank_proj M P_L P_R L R hLker hRrt]
  exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

lemma rho_bot_bot {m : ℕ} (M : Mat K m) :
    rho M ⊥ ⊥ = M.rank := by
  unfold rho Matrix.rank
  rw [qdim_bot, orth_bot, Submodule.map_top]

lemma rho_eq_zero_of_col_le {m : ℕ} {M : Mat K m} {L R : Submodule K (Vec K m)}
    (h : LinearMap.range M.mulVecLin ≤ L) : rho M L R = 0 := by
  unfold rho
  apply qdim_eq_zero_of_le
  exact le_trans (Submodule.map_mono le_top) (by simpa [Submodule.map_top] using h)

lemma rho_eq_zero_of_row_le {m : ℕ} {M : Mat K m} {L R : Submodule K (Vec K m)}
    (h : LinearMap.range Mᵀ.mulVecLin ≤ R) : rho M L R = 0 := by
  rw [← rho_transpose]
  exact rho_eq_zero_of_col_le h

lemma rho_le_add_qdim_left {m : ℕ} (M : Mat K m) (L₁ L₂ R : Submodule K (Vec K m)) :
    rho M L₁ R ≤ rho M L₂ R + qdim L₁ L₂ :=
  qdim_le_add_qdim L₁ L₂ ((orth R).map M.mulVecLin)

lemma rho_le_add_qdim_right {m : ℕ} (M : Mat K m) (L R₁ R₂ : Submodule K (Vec K m)) :
    rho M L R₁ ≤ rho M L R₂ + qdim R₁ R₂ := by
  rw [← rho_transpose M L R₁, ← rho_transpose M L R₂]
  exact rho_le_add_qdim_left Mᵀ R₁ R₂ L

lemma rho_inf_left_le {m : ℕ} (M : Mat K m) (A₁ A₂ R : Submodule K (Vec K m)) :
    rho M (A₁ ⊓ A₂) R ≤ rho M A₁ R + rho M A₂ R :=
  qdim_inf_left_le A₁ A₂ ((orth R).map M.mulVecLin)

lemma rho_inf_right_le {m : ℕ} (M : Mat K m) (L B₁ B₂ : Submodule K (Vec K m)) :
    rho M L (B₁ ⊓ B₂) ≤ rho M L B₁ + rho M L B₂ := by
  rw [← rho_transpose M L (B₁ ⊓ B₂), ← rho_transpose M L B₁, ← rho_transpose M L B₂]
  exact rho_inf_left_le Mᵀ B₁ B₂ L

lemma rho_four_way {m : ℕ} (M : Mat K m) (V X Y Z : Submodule K (Vec K m)) :
    rho M V V ≤ rho M X Y + rho M Z Y + rho M X Z + rho M Y Z +
      qdim V (X ⊓ Z) + qdim V (X ⊓ Y) + qdim V (Y ⊓ Z) := by
  have h1 : rho M V Y ≤ rho M X Y + rho M Z Y + qdim V (X ⊓ Z) :=
    le_trans (rho_le_add_qdim_left M V (X ⊓ Z) Y)
      (Nat.add_le_add_right (rho_inf_left_le M X Z Y) _)
  have h2 : rho M V Z ≤ rho M X Z + rho M Y Z + qdim V (X ⊓ Y) :=
    le_trans (rho_le_add_qdim_left M V (X ⊓ Y) Z)
      (Nat.add_le_add_right (rho_inf_left_le M X Y Z) _)
  have h3 : rho M V V ≤ rho M V Y + rho M V Z + qdim V (Y ⊓ Z) :=
    le_trans (rho_le_add_qdim_right M V V (Y ⊓ Z))
      (Nat.add_le_add_right (rho_inf_right_le M V Y Z) _)
  omega

/-! Lemma A (nested projections for Step 1) and Lemma B (restriction to `X ⊗ X` for Step 2) -/

lemma exists_nested_proj {m : ℕ} (X Z : Submodule K (Vec K m)) :
    ∃ P_Z P_X : Mat K m,
      P_Z * P_X = 0 ∧ P_X * P_Z = 0 ∧
      LinearMap.range P_X.mulVecLin ≤ X ∧
      LinearMap.ker (1 - P_Z).mulVecLin = Z ∧
      LinearMap.range (1 - P_Zᵀ).mulVecLin = orth Z ∧
      LinearMap.ker (1 - (P_Z + P_X)).mulVecLin = X ⊔ Z ∧
      LinearMap.range (1 - (P_Z + P_X)ᵀ).mulVecLin = orth (X ⊔ Z) := by
  let subXZ : Submodule K ↥X := Z.comap X.subtype
  obtain ⟨Esub, hEsub⟩ := Submodule.exists_isCompl subXZ
  let E : Submodule K (Vec K m) := Esub.map X.subtype
  have hEX : E ≤ X := Submodule.map_subtype_le X Esub
  have hEZ_inf : E ⊓ Z = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨⟨x, hx⟩, hxE, rfl⟩, hxZ⟩
    have hxI : (⟨x, hx⟩ : ↥X) ∈ subXZ ⊓ Esub := ⟨hxZ, hxE⟩
    rw [hEsub.inf_eq_bot] at hxI
    exact congr_arg Subtype.val hxI
  have hEZ_sup : E ⊔ Z = X ⊔ Z := by
    apply le_antisymm (sup_le (le_trans hEX le_sup_left) le_sup_right)
    refine sup_le ?_ le_sup_right
    intro x hx
    have hx_mem : (⟨x, hx⟩ : ↥X) ∈ subXZ ⊔ Esub := by rw [hEsub.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx_mem with ⟨⟨a, ha⟩, haZ, ⟨b, hb⟩, hbE, hab⟩
    have hxeq : x = b + a := by
      have := congr_arg Subtype.val hab
      simpa [add_comm] using this.symm
    rw [hxeq]
    exact Submodule.add_mem_sup ⟨⟨b, hb⟩, hbE, rfl⟩ haZ
  obtain ⟨F, hF⟩ := Submodule.exists_isCompl (X ⊔ Z)
  have hZ_compl : IsCompl Z (E ⊔ F) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro v ⟨hvZ, hvEF⟩
      rcases Submodule.mem_sup.mp hvEF with ⟨e, he, f, hf, rfl⟩
      have hfXZ : f ∈ X ⊔ Z := by
        have : e + f - e ∈ X ⊔ Z :=
          Submodule.sub_mem _ (Submodule.mem_sup_right hvZ) (le_trans hEX le_sup_left he)
        simpa using this
      have hf0 : f = 0 := by
        have : f ∈ (X ⊔ Z) ⊓ F := ⟨hfXZ, hf⟩
        rw [hF.inf_eq_bot] at this
        exact this
      subst hf0
      simp only [add_zero] at hvZ ⊢
      have : e ∈ E ⊓ Z := ⟨he, hvZ⟩
      rw [hEZ_inf] at this
      exact this
    · rw [codisjoint_iff, ← sup_assoc, sup_comm Z E, hEZ_sup, hF.sup_eq_top]
  have hE_compl : IsCompl E (Z ⊔ F) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro v ⟨hvE, hvZF⟩
      rcases Submodule.mem_sup.mp hvZF with ⟨z, hz, f, hf, rfl⟩
      have hfXZ : f ∈ X ⊔ Z := by
        have : z + f - z ∈ X ⊔ Z :=
          Submodule.sub_mem _ (le_trans hEX le_sup_left hvE) (Submodule.mem_sup_right hz)
        simpa using this
      have hf0 : f = 0 := by
        have : f ∈ (X ⊔ Z) ⊓ F := ⟨hfXZ, hf⟩
        rw [hF.inf_eq_bot] at this
        exact this
      subst hf0
      simp only [add_zero] at hvE ⊢
      have : z ∈ E ⊓ Z := ⟨hvE, hz⟩
      rw [hEZ_inf] at this
      exact this
    · rw [codisjoint_iff, ← sup_assoc, hEZ_sup, hF.sup_eq_top]
  obtain ⟨P_Z, hPZ_id, hPZ_ran, hPZ_ker, hPZ_ker1, hPZ_rt1⟩ := exists_proj_of_isCompl hZ_compl
  obtain ⟨P_X, hPX_id, hPX_ran, hPX_ker, _, _⟩ := exists_proj_of_isCompl hE_compl
  have hZ_X : P_Z * P_X = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    change (P_Z * P_X).mulVecLin v = (0 : Mat K m).mulVecLin v
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    simp only [Matrix.mulVecLin_apply, Matrix.zero_mulVec]
    rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, hPZ_ker]
    have : P_X.mulVecLin v ∈ E := by rw [← hPX_ran]; exact ⟨v, rfl⟩
    exact Submodule.mem_sup_left this
  have hX_Z : P_X * P_Z = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    change (P_X * P_Z).mulVecLin v = (0 : Mat K m).mulVecLin v
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    simp only [Matrix.mulVecLin_apply, Matrix.zero_mulVec]
    rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, hPX_ker]
    have : P_Z.mulVecLin v ∈ Z := by rw [← hPZ_ran]; exact ⟨v, rfl⟩
    exact Submodule.mem_sup_left this
  have hsum_ker1 : LinearMap.ker (1 - (P_Z + P_X)).mulVecLin = X ⊔ Z := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.add_mulVec, sub_eq_zero]
    constructor
    · intro hv
      rw [hv]
      have h1 : P_Z.mulVecLin v ∈ Z := by rw [← hPZ_ran]; exact ⟨v, rfl⟩
      have h2 : P_X.mulVecLin v ∈ X := hEX (by rw [← hPX_ran]; exact ⟨v, rfl⟩)
      exact Submodule.add_mem _ (Submodule.mem_sup_right h1) (Submodule.mem_sup_left h2)
    · intro hv
      rw [← hEZ_sup] at hv
      rcases Submodule.mem_sup.mp hv with ⟨e, he, z, hz, rfl⟩
      have hPe : P_X.mulVecLin e = e := by
        rw [← hPX_ran] at he; rcases he with ⟨w, rfl⟩
        have := congr_arg (fun A : Mat K m => A.mulVecLin w) hPX_id
        simpa [Matrix.mulVecLin_mul] using this
      have hPz : P_Z.mulVecLin z = z := by
        rw [← hPZ_ran] at hz; rcases hz with ⟨w, rfl⟩
        have := congr_arg (fun A : Mat K m => A.mulVecLin w) hPZ_id
        simpa [Matrix.mulVecLin_mul] using this
      have hPZe : P_Z.mulVecLin e = 0 := by
        rw [← LinearMap.mem_ker, hPZ_ker]; exact Submodule.mem_sup_left he
      have hPXz : P_X.mulVecLin z = 0 := by
        rw [← LinearMap.mem_ker, hPX_ker]; exact Submodule.mem_sup_left hz
      have := map_add P_Z.mulVecLin e z
      have := map_add P_X.mulVecLin e z
      simp only [Matrix.mulVecLin_apply] at hPe hPz hPZe hPXz
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hPZe, hPz, hPe, hPXz]
      abel
  have hsum_rt1 : LinearMap.range (1 - (P_Z + P_X)ᵀ).mulVecLin = orth (X ⊔ Z) := by
    have h1 : 1 - (P_Z + P_X)ᵀ = (1 - (P_Z + P_X))ᵀ := by simp
    rw [h1, range_transpose_eq_orth_ker, hsum_ker1]
  exact ⟨P_Z, P_X, hZ_X, hX_Z, by rw [hPX_ran]; exact hEX, hPZ_ker1, hPZ_rt1, hsum_ker1, hsum_rt1⟩

lemma exists_J_of_rho {m : ℕ} (M : Mat K m) (X Y Z : Submodule K (Vec K m)) :
    ∃ J : Mat K m,
      LinearMap.range J.mulVecLin ≤ X ∧
      LinearMap.range Jᵀ.mulVecLin ≤ X ∧
      rho (M - J) Z Y ≤ rho M Z (X ⊔ Y) + rho M (X ⊔ Z) Y := by
  obtain ⟨P_Z, P_X, hZX, hXZ, hPX_le, hPZ_ker, _, hPXZ_ker, _⟩ := exists_nested_proj X Z
  obtain ⟨Q_Y, Q_X, hYX, hXY, hQX_le, _, hQY_rt, _, hQXY_rt⟩ := exists_nested_proj X Y
  refine ⟨P_X * M * Q_Xᵀ, ?_, ?_, ?_⟩
  · refine le_trans ?_ hPX_le
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    exact le_trans (LinearMap.range_comp_le_range _ _) (LinearMap.range_comp_le_range _ _)
  · refine le_trans ?_ hQX_le
    have hT : (P_X * M * Q_Xᵀ)ᵀ = Q_X * Mᵀ * P_Xᵀ := by simp [Matrix.mul_assoc]
    rw [hT, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    exact le_trans (LinearMap.range_comp_le_range _ _) (LinearMap.range_comp_le_range _ _)
  · rw [rho_eq_rank_proj (M - P_X * M * Q_Xᵀ) P_Z Q_Y Z Y hPZ_ker hQY_rt,
        rho_eq_rank_proj M P_Z (Q_Y + Q_X) Z (X ⊔ Y) hPZ_ker hQXY_rt,
        rho_eq_rank_proj M (P_Z + P_X) Q_Y (X ⊔ Z) Y hPXZ_ker hQY_rt]
    have hQXt_QY : Q_Xᵀ * Q_Yᵀ = 0 := by
      rw [← Matrix.transpose_mul, hYX, Matrix.transpose_zero]
    have hid : (1 - P_Z) * (M - P_X * M * Q_Xᵀ) * (1 - Q_Yᵀ) =
        P_X * ((1 - P_Z) * M * (1 - (Q_Y + Q_X)ᵀ)) +
        (1 - (P_Z + P_X)) * M * (1 - Q_Yᵀ) := by
      have h1 : (1 - P_Z) * P_X = P_X := by rw [sub_mul, one_mul, hZX, sub_zero]
      have h2 : P_X * (1 - P_Z) = P_X := by rw [mul_sub, mul_one, hXZ, sub_zero]
      have h3 : Q_Xᵀ * (1 - Q_Yᵀ) = Q_Xᵀ := by rw [mul_sub, mul_one, hQXt_QY, sub_zero]
      have h4 : (1 - P_Z) * (P_X * M * Q_Xᵀ) * (1 - Q_Yᵀ) = P_X * M * Q_Xᵀ := by
        calc (1 - P_Z) * (P_X * M * Q_Xᵀ) * (1 - Q_Yᵀ)
            = ((1 - P_Z) * P_X) * M * (Q_Xᵀ * (1 - Q_Yᵀ)) := by simp [Matrix.mul_assoc]
          _ = P_X * M * Q_Xᵀ := by rw [h1, h3]
      have h5 : (1 - P_Z) * M * (1 - Q_Yᵀ) - P_X * M * Q_Xᵀ =
          P_X * M * (1 - Q_Yᵀ - Q_Xᵀ) + (1 - P_Z - P_X) * M * (1 - Q_Yᵀ) := by
        noncomm_ring
      calc (1 - P_Z) * (M - P_X * M * Q_Xᵀ) * (1 - Q_Yᵀ)
          = (1 - P_Z) * M * (1 - Q_Yᵀ) - (1 - P_Z) * (P_X * M * Q_Xᵀ) * (1 - Q_Yᵀ) := by
              noncomm_ring
        _ = (1 - P_Z) * M * (1 - Q_Yᵀ) - P_X * M * Q_Xᵀ := by rw [h4]
        _ = P_X * M * (1 - Q_Yᵀ - Q_Xᵀ) + (1 - P_Z - P_X) * M * (1 - Q_Yᵀ) := h5
        _ = P_X * ((1 - P_Z) * M * (1 - (Q_Y + Q_X)ᵀ)) +
            (1 - (P_Z + P_X)) * M * (1 - Q_Yᵀ) := by
            simp only [Matrix.transpose_add, ← Matrix.mul_assoc, h2, sub_add_eq_sub_sub]
    rw [hid]
    refine le_trans (rank_add_le _ _) ?_
    exact Nat.add_le_add_right (Matrix.rank_mul_le_right _ _) _

lemma exists_proj_preserving {m : ℕ} (X B : Submodule K (Vec K m)) :
    ∃ P : Mat K m,
      (∀ v ∈ X, P.mulVecLin v = v) ∧
      (∀ b ∈ B, P.mulVecLin b ∈ X ⊓ B) := by
  let subXB : Submodule K ↥B := X.comap B.subtype
  obtain ⟨Csub, hCsub⟩ := Submodule.exists_isCompl subXB
  let CB : Submodule K (Vec K m) := Csub.map B.subtype
  have hCB_B : CB ≤ B := Submodule.map_subtype_le B Csub
  have hX_CB : X ⊓ CB = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvX, ⟨⟨b, hb⟩, hbC, rfl⟩⟩
    have : (⟨b, hb⟩ : ↥B) ∈ subXB ⊓ Csub := ⟨hvX, hbC⟩
    rw [hCsub.inf_eq_bot] at this
    exact congr_arg Subtype.val this
  obtain ⟨F, hF⟩ := Submodule.exists_isCompl (X ⊔ CB)
  have hcompl : IsCompl X (CB ⊔ F) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro v ⟨hvX, hvCF⟩
      rcases Submodule.mem_sup.mp hvCF with ⟨c, hc, f, hf, rfl⟩
      have hfXC : f ∈ X ⊔ CB := by
        have : c + f - c ∈ X ⊔ CB :=
          Submodule.sub_mem _ (Submodule.mem_sup_left hvX) (Submodule.mem_sup_right hc)
        simpa using this
      have hf0 : f = 0 := by
        have : f ∈ (X ⊔ CB) ⊓ F := ⟨hfXC, hf⟩
        rw [hF.inf_eq_bot] at this
        exact this
      subst hf0
      simp only [add_zero] at hvX ⊢
      have : c ∈ X ⊓ CB := ⟨hvX, hc⟩
      rw [hX_CB] at this
      exact this
    · rw [codisjoint_iff, ← sup_assoc, hF.sup_eq_top]
  obtain ⟨P, hPid, hPran, hPker, _, _⟩ := exists_proj_of_isCompl hcompl
  refine ⟨P, ?_, ?_⟩
  · intro v hv
    rw [← hPran] at hv
    rcases hv with ⟨w, rfl⟩
    have := congr_arg (fun A : Mat K m => A.mulVecLin w) hPid
    simpa [Matrix.mulVecLin_mul] using this
  · intro b hb
    have hb_mem : (⟨b, hb⟩ : ↥B) ∈ subXB ⊔ Csub := by rw [hCsub.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hb_mem with ⟨⟨x, hxB⟩, hxX, ⟨c, hcB⟩, hcC, hxc⟩
    have hbeq : b = x + c := (congr_arg Subtype.val hxc).symm
    have hxX' : x ∈ X := hxX
    have hPx : P.mulVecLin x = x := by
      rw [← hPran] at hxX'; rcases hxX' with ⟨w, rfl⟩
      have := congr_arg (fun A : Mat K m => A.mulVecLin w) hPid
      simpa [Matrix.mulVecLin_mul] using this
    have hPc : P.mulVecLin c = 0 := by
      rw [← LinearMap.mem_ker, hPker]
      exact Submodule.mem_sup_left ⟨⟨c, hcB⟩, hcC, rfl⟩
    rw [hbeq, map_add, hPx, hPc, add_zero]
    exact ⟨hxX, hxB⟩

lemma rho_inf_of_col_row_le {m : ℕ} {D : Mat K m} {X A B : Submodule K (Vec K m)}
    (hcol : LinearMap.range D.mulVecLin ≤ X)
    (hrow : LinearMap.range Dᵀ.mulVecLin ≤ X) :
    rho D (X ⊓ B) (X ⊓ A) ≤ rho D B A := by
  obtain ⟨P_B, _, hPBran, hPBker1, _⟩ := exists_proj B
  obtain ⟨P_A, _, hPAran, _, hPArt1⟩ := exists_proj A
  obtain ⟨PX, hPX_fix, hPX_B⟩ := exists_proj_preserving X B
  obtain ⟨QX, hQX_fix, hQX_A⟩ := exists_proj_preserving X A
  have hPXD : PX * D = D := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    change (PX * D).mulVecLin v = D.mulVecLin v
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    exact hPX_fix _ (hcol ⟨v, rfl⟩)
  have hDQXt : D * QXᵀ = D := by
    apply Matrix.transpose_injective
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    change (QX * Dᵀ).mulVecLin v = Dᵀ.mulVecLin v
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    exact hQX_fix _ (hrow ⟨v, rfl⟩)
  have hD_decomp : D = PX * (P_B * D) * QXᵀ + PX * ((1 - P_B) * D * P_Aᵀ) * QXᵀ +
      PX * ((1 - P_B) * D * (1 - P_Aᵀ)) * QXᵀ := by
    have h0 : P_B * D + (1 - P_B) * D * P_Aᵀ + (1 - P_B) * D * (1 - P_Aᵀ) = D := by
      noncomm_ring
    calc D = PX * D * QXᵀ := by rw [hPXD, hDQXt]
      _ = PX * (P_B * D + (1 - P_B) * D * P_Aᵀ + (1 - P_B) * D * (1 - P_Aᵀ)) * QXᵀ := by rw [h0]
      _ = PX * (P_B * D) * QXᵀ + PX * ((1 - P_B) * D * P_Aᵀ) * QXᵀ +
          PX * ((1 - P_B) * D * (1 - P_Aᵀ)) * QXᵀ := by noncomm_ring
  have h1 : rho (PX * (P_B * D) * QXᵀ) (X ⊓ B) (X ⊓ A) = 0 := by
    apply rho_eq_zero_of_col_le
    rintro _ ⟨v, rfl⟩
    have : (P_B * D * QXᵀ).mulVecLin v ∈ B := by
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, ← hPBran]
      exact ⟨_, rfl⟩
    have hassoc : (PX * (P_B * D) * QXᵀ).mulVecLin v =
        PX.mulVecLin ((P_B * D * QXᵀ).mulVecLin v) := by
      simp [Matrix.mulVecLin_mul, Matrix.mul_assoc]
    rw [hassoc]
    exact hPX_B _ this
  have h2 : rho (PX * ((1 - P_B) * D * P_Aᵀ) * QXᵀ) (X ⊓ B) (X ⊓ A) = 0 := by
    apply rho_eq_zero_of_row_le
    rintro _ ⟨v, rfl⟩
    have hT : (PX * ((1 - P_B) * D * P_Aᵀ) * QXᵀ)ᵀ =
        QX * (P_A * (Dᵀ * (1 - P_B)ᵀ * PXᵀ)) := by
      simp [Matrix.mul_assoc]
    rw [hT, Matrix.mulVecLin_mul]
    apply hQX_A
    rw [Matrix.mulVecLin_mul, ← hPAran]
    exact ⟨_, rfl⟩
  have h3 : rho (PX * ((1 - P_B) * D * (1 - P_Aᵀ)) * QXᵀ) (X ⊓ B) (X ⊓ A) ≤ rho D B A := by
    rw [rho_eq_rank_proj D P_B P_A B A hPBker1 hPArt1]
    exact le_trans (rho_le_rank _ _ _)
      (le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _))
  conv_lhs => rw [hD_decomp]
  calc rho (PX * (P_B * D) * QXᵀ + PX * ((1 - P_B) * D * P_Aᵀ) * QXᵀ +
        PX * ((1 - P_B) * D * (1 - P_Aᵀ)) * QXᵀ) (X ⊓ B) (X ⊓ A)
      ≤ rho (PX * (P_B * D) * QXᵀ + PX * ((1 - P_B) * D * P_Aᵀ) * QXᵀ) (X ⊓ B) (X ⊓ A) +
        rho (PX * ((1 - P_B) * D * (1 - P_Aᵀ)) * QXᵀ) (X ⊓ B) (X ⊓ A) := rho_add_le _ _ _ _
    _ ≤ rho (PX * (P_B * D) * QXᵀ) (X ⊓ B) (X ⊓ A) +
        rho (PX * ((1 - P_B) * D * P_Aᵀ) * QXᵀ) (X ⊓ B) (X ⊓ A) +
        rho (PX * ((1 - P_B) * D * (1 - P_Aᵀ)) * QXᵀ) (X ⊓ B) (X ⊓ A) :=
          Nat.add_le_add_right (rho_add_le _ _ _ _) _
    _ ≤ rho D B A := by omega

end SubspaceProj

/-! ### Part 3: Variational subspace minimizer -/

section Variational

variable {p : ℕ} [Fact p.Prime]

lemma exists_variational_subspace {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m : ℕ}
    (Z : Ω → Submodule (ZMod p) (Vec (ZMod p) m)) {t : ℝ} (ht : 0 < t) :
    ∃ D : Submodule (ZMod p) (Vec (ZMod p) m),
      t * (Fintype.card Ω : ℝ) * (Module.finrank (ZMod p) ↥D : ℝ) ≤
        ∑ ω : Ω, (Module.finrank (ZMod p) ↥(Z ω) : ℝ) ∧
      ∀ U : Submodule (ZMod p) (Vec (ZMod p) m),
        ∑ ω : Ω, (qdim D (U ⊓ Z ω) : ℝ) ≤
          t * (Fintype.card Ω : ℝ) * (Module.finrank (ZMod p) ↥U : ℝ) := by
  classical
  let Φ : Submodule (ZMod p) (Vec (ZMod p) m) → ℝ := fun D =>
    (∑ ω : Ω, (qdim D (Z ω) : ℝ)) +
      t * (Fintype.card Ω : ℝ) * (Module.finrank (ZMod p) ↥D : ℝ)
  have hfin : (Set.univ : Set (Submodule (ZMod p) (Vec (ZMod p) m))).Finite := Set.toFinite _
  let S_all : Finset (Submodule (ZMod p) (Vec (ZMod p) m)) := hfin.toFinset
  have hbot_mem : (⊥ : Submodule (ZMod p) (Vec (ZMod p) m)) ∈ S_all := by
    simp [S_all]
  obtain ⟨D, _, hDmin⟩ := Finset.exists_min_image S_all Φ ⟨⊥, hbot_mem⟩
  refine ⟨D, ?_, ?_⟩
  · have hbot := hDmin ⊥ hbot_mem
    have hq_nonneg : (0 : ℝ) ≤ ∑ ω : Ω, (qdim D (Z ω) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hΦbot : Φ ⊥ = ∑ ω : Ω, (Module.finrank (ZMod p) ↥(Z ω) : ℝ) := by
      simp [Φ, qdim_bot]
    linarith [hbot, hq_nonneg, hΦbot]
  · intro U
    have hsup_mem : D ⊔ U ∈ S_all := by simp [S_all]
    have hsup := hDmin (D ⊔ U) hsup_mem
    have hsum_le :
        (∑ ω : Ω, (qdim D (U ⊓ Z ω) : ℝ)) + (∑ ω : Ω, (qdim (D ⊔ U) (Z ω) : ℝ)) ≤
          ∑ ω : Ω, (qdim D (Z ω) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      exact_mod_cast qdim_inf_add_qdim_sup_le D U (Z ω)
    have hdim_le : (Module.finrank (ZMod p) ↥(D ⊔ U) : ℝ) -
        (Module.finrank (ZMod p) ↥D : ℝ) ≤ (Module.finrank (ZMod p) ↥U : ℝ) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq D U
      have h1r : (Module.finrank (ZMod p) ↥(D ⊔ U) : ℝ) +
          (Module.finrank (ZMod p) ↥(D ⊓ U) : ℝ) =
          (Module.finrank (ZMod p) ↥D : ℝ) + (Module.finrank (ZMod p) ↥U : ℝ) := by
        exact_mod_cast h1
      have hnonneg : (0 : ℝ) ≤ (Module.finrank (ZMod p) ↥(D ⊓ U) : ℝ) := Nat.cast_nonneg _
      linarith
    have hcoeff : 0 ≤ t * (Fintype.card Ω : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdim_le hcoeff
    dsimp only [Φ] at hsup
    linarith

end Variational


end
end BenGreenU4SeparatedAux
