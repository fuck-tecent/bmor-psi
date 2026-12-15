import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C029PrimeTwist

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Subdirect.Lower
/-! # Horizontal obstructions for proper projections of nilpotent Lie algebras -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- The m-th lower central term, indexed from zero. -/
abbrev layer (L : Type*) [LieRing L] [LieAlgebra ℚ L] (m : ℕ) : LieIdeal ℚ L :=
  lowerCentralSeries ℚ L L m

/-- The commutator subspace. -/
abbrev comm (L : Type*) [LieRing L] [LieAlgebra ℚ L] : Submodule ℚ L :=
  (layer L 1).toSubmodule

/-- The horizontal functionals are exactly the annihilator of the
    commutator subspace. -/
def Horizontal (χ : L →ₗ[ℚ] ℚ) : Prop := ∀ x y : L, χ ⁅x,y⁆ = 0

theorem bracket_mem {n : ℕ} (x : L) {y : L} (hy : y ∈ layer L n) :
    ⁅x,y⁆ ∈ layer L (n+1) := by
  rw [layer, lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hy

theorem mem_comm (x y : L) : ⁅x,y⁆ ∈ comm L :=
  bracket_mem x (show y ∈ layer L 0 from LieSubmodule.mem_top _)

theorem layer_le {U : Submodule ℚ L} {n : ℕ}
    (h : ∀ x y : L, y ∈ layer L n → ⁅x,y⁆ ∈ U) :
    (layer L (n+1)).toSubmodule ≤ U := by
  rw [layer, lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
    Submodule.span_le]
  rintro _ ⟨x,_,y,hy,rfl⟩
  exact h x y hy

theorem comm_le {U : Submodule ℚ L} (h : ∀ x y : L, ⁅x,y⁆ ∈ U) :
    comm L ≤ U := layer_le (n := 0) (fun x y _ => h x y)

theorem horizontal_iff (χ : L →ₗ[ℚ] ℚ) :
    Horizontal χ ↔ comm L ≤ LinearMap.ker χ :=
  ⟨fun h => comm_le (fun x y => h x y), fun h x y => h (mem_comm x y)⟩

theorem subalgebra_supplement (A : LieSubalgebra ℚ L)
    (h : A.toSubmodule ⊔ comm L = ⊤) (n : ℕ) :
    A.toSubmodule ⊔ (layer L n).toSubmodule = ⊤ := by
  induction n with
  | zero => simp [layer, LieSubmodule.top_toSubmodule]
  | succ n ih =>
    apply top_unique
    rw [← h]
    refine sup_le le_sup_left (comm_le ?_)
    intro x y
    have hx : x ∈ A.toSubmodule ⊔ (layer L n).toSubmodule := by rw [ih]; trivial
    have hy : y ∈ A.toSubmodule ⊔ (layer L n).toSubmodule := by rw [ih]; trivial
    obtain ⟨a,ha,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b,hb,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    refine Submodule.mem_sup.mpr ⟨⁅a,b⁆, A.lie_mem ha hb, ⁅u,b⁆ + ⁅a+u,v⁆, ?_, ?_⟩
    · apply Submodule.add_mem
      · have hbr := bracket_mem b (show u ∈ layer L n from hu)
        rw [← lie_skew u b]
        exact Submodule.neg_mem _ hbr
      · exact bracket_mem (n := n) _ hv
    · simp only [lie_add, add_lie, add_assoc]

theorem subalgebra_eq_top (hnil : layer L s = ⊥) (A : LieSubalgebra ℚ L)
    (h : A.toSubmodule ⊔ comm L = ⊤) : A = ⊤ := by
  have hu := subalgebra_supplement A h s
  rw [hnil, LieSubmodule.bot_toSubmodule, sup_bot_eq] at hu
  exact top_unique fun x _ => show x ∈ A.toSubmodule by rw [hu]; trivial

theorem separating_form (U : Submodule ℚ L) (hU : U ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ U ≤ LinearMap.ker χ := by
  have h : U.dualAnnihilator ≠ ⊥ := mt Submodule.dualAnnihilator_eq_bot_iff.mp hU
  obtain ⟨χ,hχ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨χ,hne,fun x hx => (Submodule.mem_dualAnnihilator _).mp hχ x hx⟩

theorem proper_obstruction (hnil : layer L s = ⊥) (A : LieSubalgebra ℚ L) (ha : A ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Horizontal χ ∧ ∀ x ∈ A, χ x = 0 := by
  obtain ⟨χ,hχ,hker⟩ := separating_form (A.toSubmodule ⊔ comm L)
    (fun h => ha (subalgebra_eq_top hnil A h))
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact ⟨χ,hχ,(horizontal_iff χ).mpr h₂,fun _ hx => h₁ hx⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Kernel
/-! # Detecting the one-sided center from a nonzero kernel -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule LieAlgebra

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- A subspace stable under bracketing and missing the full one-dimensional
    center must vanish. This induction starts at the last central layer
    and does not require a choice of a flag of ideals. -/
theorem zero_of_missing_center (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (P : L → Prop) (hsmul : ∀ c : ℚ, ∀ x, P x → P (c • x))
    (hbr : ∀ x y : L, P x → P ⁅y,x⁆)
    (h : ¬ ∀ z ∈ center ℚ L, P z) :
    ∀ x, P x → x = 0 := by
  suffices h₀ : ∀ x ∈ layer L 0, P x → x = 0 from
    fun x hx => h₀ x (LieSubmodule.mem_top _) hx
  refine Nat.decreasingInduction (motive := fun n _ => ∀ x ∈ layer L n, P x → x = 0)
    ?_ ?_ (Nat.zero_le s)
  · intro n _ ih x hx hp
    have hc : x ∈ center ℚ L := fun y => ih _ (bracket_mem y hx) (hbr x y hp)
    by_contra hne
    apply h
    intro z hz
    have hx' : (⟨x,hc⟩ : center ℚ L) ≠ 0 := fun he => hne (congrArg Subtype.val he)
    obtain ⟨c,he⟩ := exists_smul_eq_of_finrank_eq_one hd hx' ⟨z,hz⟩
    have he' : c • x = z := congrArg Subtype.val he
    exact he' ▸ hsmul c x hp
  · rw [hnil]
    exact fun x hx _ => (LieSubmodule.mem_bot x).mp hx

variable (K : LieSubalgebra ℚ (L × L))

/-- Projection of the given Lie subalgebra to the first factor. -/
def left : K →ₗ⁅ℚ⁆ L := (LieHom.fst ℚ L L).comp K.incl

/-- Projection to the second factor. -/
def right : K →ₗ⁅ℚ⁆ L := (LieHom.snd ℚ L L).comp K.incl

@[simp] theorem left_apply (u : K) : left K u = u.val.1 := rfl

@[simp] theorem right_apply (u : K) : right K u = u.val.2 := rfl

def LeftCenter : Prop := ∀ z ∈ center ℚ L, (z,0) ∈ K

def RightCenter : Prop := ∀ z ∈ center ℚ L, (0,z) ∈ K

theorem right_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (h : ¬ LeftCenter K) :
    Function.Injective (right K) := by
  have h₀ : ∀ x, (x,0) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (x,0) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u,rfl⟩ := hL y
      simpa only [left_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using K.lie_mem u.property hx
  intro a b he
  have he' : a.val.2 = b.val.2 := he
  refine Subtype.ext (Prod.ext (sub_eq_zero.mp (h₀ _ ?_)) he')
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1,a.val.2) ∈ K from a.property)
      (show (b.val.1,b.val.2) ∈ K from b.property)

theorem left_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hR : Function.Surjective (right K)) (h : ¬ RightCenter K) :
    Function.Injective (left K) := by
  have h₀ : ∀ x, (0,x) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (0,x) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u,rfl⟩ := hR y
      simpa only [right_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using K.lie_mem u.property hx
  intro a b he
  have he' : a.val.1 = b.val.1 := he
  refine Subtype.ext (Prod.ext he' (sub_eq_zero.mp (h₀ _ ?_)))
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1,a.val.2) ∈ K from a.property)
      (show (b.val.1,b.val.2) ∈ K from b.property)

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Graph
/-! # The obstruction trichotomy and the rational graph -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule LieAlgebra

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

variable {K : LieSubalgebra ℚ (L × L)}

/-- The automorphism sends the second projection to the first. -/
def Graph (K : LieSubalgebra ℚ (L × L)) (φ : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∀ x y, (x,y) ∈ K ↔ x = φ y

theorem graph_of_surjective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (hR : Function.Surjective (right K))
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ := by
  let e := LieEquiv.ofBijective (left K) ⟨left_injective K hnil hd hR hr,hL⟩
  let d := LieEquiv.ofBijective (right K) ⟨right_injective K hnil hd hL hl,hR⟩
  refine ⟨d.symm.trans e,?_⟩
  intro x y
  constructor
  · intro hxy
    let u : K := ⟨(x,y),hxy⟩
    change e u = e (d.symm (d u))
    rw [d.symm_apply_apply]
  · intro he
    have h1 : (d.symm y).val.1 = x := he.symm
    have h2 : (d.symm y).val.2 = y := d.apply_symm_apply y
    rw [← show (d.symm y).val = (x,y) from Prod.ext h1 h2]
    exact (d.symm y).property

theorem Graph.unique {φ ψ : L ≃ₗ⁅ℚ⁆ L} (hφ : Graph K φ) (hψ : Graph K ψ) : φ = ψ := by
  apply LieEquiv.ext
  intro y
  exact (hψ _ _).mp ((hφ _ _).mpr rfl)

theorem surjective_of_abelianization {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    (hnil : layer L s = ⊥) (g : M →ₗ⁅ℚ⁆ L) (h : g.range.toSubmodule ⊔ comm L = ⊤) :
    Function.Surjective g := by
  intro x
  exact (g.mem_range x).mp (by rw [subalgebra_eq_top hnil g.range h]; trivial)

theorem graph_of_abelianization (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : (left K).range.toSubmodule ⊔ comm L = ⊤)
    (hR : (right K).range.toSubmodule ⊔ comm L = ⊤)
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ :=
  graph_of_surjective hnil hd (surjective_of_abelianization hnil _ hL)
    (surjective_of_abelianization hnil _ hR) hl hr

/-- A horizontal form killing one of the two projected subalgebras. -/
def Obstruction (K : LieSubalgebra ℚ (L × L)) (χ : L →ₗ[ℚ] ℚ) : Prop :=
  χ ≠ 0 ∧ Horizontal χ ∧
    ((∀ x y, (x,y) ∈ K → χ x = 0) ∨ (∀ x y, (x,y) ∈ K → χ y = 0))

theorem choices (hnil : layer L s = ⊥) (hd : Module.finrank ℚ (center ℚ L) = 1)
    (K : LieSubalgebra ℚ (L × L)) :
    (∃ χ, Obstruction K χ) ∨ LeftCenter K ∨ RightCenter K ∨ ∃ φ, Graph K φ := by
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases hl : LeftCenter K
      · exact Or.inl hl
      right
      by_cases hr : RightCenter K
      · exact Or.inl hr
      exact Or.inr (graph_of_abelianization hnil hd hL hR hl hr)
    obtain ⟨χ,hχ,hker⟩ := separating_form _ hR
    obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
    exact Or.inl ⟨χ,hχ,(horizontal_iff χ).mpr h₂,Or.inr
      (fun x y hxy => h₁ ((right K).mem_range_self ⟨(x,y),hxy⟩))⟩
  obtain ⟨χ,hχ,hker⟩ := separating_form _ hL
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact Or.inl ⟨χ,hχ,(horizontal_iff χ).mpr h₂,Or.inl
    (fun x y hxy => h₁ ((left K).mem_range_self ⟨(x,y),hxy⟩))⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.RealForm
/-! # Real extension of horizontal functionals -/

noncomputable section

noncomputable section

open scoped TensorProduct
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- Real-linear extension of a rational functional. -/
def realForm (χ : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ).toLinearMap.comp (χ.baseChange ℝ)

@[simp] theorem realForm_tmul (χ : L →ₗ[ℚ] ℚ) (r : ℝ) (x : L) :
    realForm χ (r ⊗ₜ[ℚ] x) = r * χ x := by
  change χ x • r = _
  rw [Rat.smul_def, mul_comm]

theorem realForm_lie {χ : L →ₗ[ℚ] ℚ} (h : Horizontal χ) (x y : ℝ ⊗[ℚ] L) :
    realForm χ ⁅x,y⁆ = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, realForm_tmul, h, Rat.cast_zero, mul_zero]
    | add y z hy hz => rw [lie_add, map_add, hy, hz, add_zero]
  | add x y hx hy => rw [add_lie, map_add, hx, hy, add_zero]

end Chowla.Subdirect
end
end

-- Chowla.OrbitNet.Grid
/-! # Covering a polynomially sensitive family of sequences

A bounded finite array of real parameters can be rounded simultaneously.
Polynomial growth of the coordinate sensitivity up to time h then costs
only logarithmically many bits in h and the target accuracy. -/

noncomputable section

noncomputable section
open Real
open scoped Classical

namespace Chowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M δ : ℝ}

omit [Fintype ι] in
private theorem scalar_labels (hδ : 0 < δ)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ M) :
    ∃ code : X → Fin (⌊2*M/δ⌋₊+1), ∀ x y, code x = code y → |f x - f y| ≤ δ := by
  let r (x : X) := (f x + M) / δ
  have hr (x : X) : 0 ≤ r x := div_nonneg (by linarith [(abs_le.mp (hf x)).1]) hδ.le
  have hu (x : X) : r x ≤ 2*M/δ := by
    refine div_le_div_of_nonneg_right ?_ hδ.le
    linarith [(abs_le.mp (hf x)).2]
  let c (x : X) : Fin (⌊2*M/δ⌋₊+1) := ⟨⌊r x⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hu x))⟩
  have hd (x y : X) (h : c x = c y) : f x - f y ≤ δ := by
    have he : ⌊r x⌋₊ = ⌊r y⌋₊ := congrArg Fin.val h
    have hh := Nat.lt_floor_add_one (r x)
    rw [he] at hh
    have ht : r x - r y ≤ 1 := by linarith [Nat.floor_le (hr y)]
    rw [show r x - r y = (f x - f y)/δ by unfold r; rw [← sub_div]; ring,
      div_le_one hδ] at ht
    exact ht
  exact ⟨c,fun x y h => abs_le.mpr ⟨by linarith [hd y x h.symm], hd x y h⟩⟩

theorem array_labels (hM : 0 < M) (hδ : 0 < δ)
    (f : X → ι → ℝ) (hf : ∀ x i, |f x i| ≤ M) :
    ∃ n : ℕ, log n ≤ Fintype.card ι * log (2*M/δ+1) ∧
      ∃ code : X → Fin n, ∀ x y, code x = code y → ∀ i, |f x i - f y i| ≤ δ := by
  choose c hc using fun i => scalar_labels hδ (fun x => f x i) (fun x => hf x i)
  let N := ⌊2*M/δ⌋₊+1
  let tag (x : X) : ι → Fin N := fun i => c i x
  refine ⟨Fintype.card (ι → Fin N),?_,(Fintype.equivFin _) ∘ tag,?_⟩
  · have hn : 0 < N := Nat.succ_pos _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply log_le_log (by positivity)
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro x y h i
    have ht : tag x = tag y := (Fintype.equivFin _).injective h
    exact hc i x y (congrFun ht i)

/-- Parameter differences at scale δ permit an error A h^k δ in each
of the first h observations. -/
theorem polynomial_labels (v : X → ℤ → ℂ) (f : X → ι → ℝ)
    (hM : 0 < M) (hf : ∀ x i, |f x i| ≤ M) {A : ℝ} (hA : 1 ≤ A) (k : ℕ)
    (hs : ∀ (h : ℕ), 2 ≤ h → ∀ δ : ℝ, 0 < δ → ∀ x y,
      (∀ i, |f x i - f y i| ≤ δ) →
      ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ A * (h:ℝ)^k * δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let B := 2*M*A+1
  have ha := zero_lt_one.trans_le hA
  have hb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hbl := log_nonneg hb
  let d := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d*(log B + k + 1)+1,by positivity,?_⟩
  intro h hh η hη hη1
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh' := zero_lt_one.trans_le h1
  have hh1 : 1 ≤ 1/η := (one_le_div hη).mpr hη1
  let δ := η/(A*h^k)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : 2*M/δ+1 ≤ B*h^k*(1/η) := by
    calc
      _ ≤ 2*M/δ + (h:ℝ)^k*(1/η) := add_le_add le_rfl
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) hh1)
      _ = _ := by unfold B δ; field_simp
  obtain ⟨n,hn,c,hc⟩ := array_labels hM hδ f hf
  refine ⟨n,hn.trans ?_,c,?_⟩
  · refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ht) hd).trans ?_
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow]
    have hhl := log_nonneg h1
    have hηl := log_nonneg hh1
    have he : log B + (k:ℝ) * log h + log (1/η) ≤
        (log B + k + 1) * (1 + log h + log (1/η)) := by
      nlinarith [mul_nonneg hbl hhl, mul_nonneg hbl hηl,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hηl]
    exact (mul_le_mul_of_nonneg_left he hd).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  · intro x y he t ht'
    refine (hs _ hh δ hδ x y (hc _ _ he) t ht').trans_eq ?_
    exact mul_div_cancel₀ η (by positivity)

end Chowla.OrbitNet
end
end

-- Chowla.OrbitNet.Trajectory
/-! # Polynomial trajectories in real coordinates

Here the dependence of the observable on the radius of the coordinate
box is allowed to be polynomial. This accommodates the BCH metric. -/

noncomputable section

noncomputable section
open Real Finset
open scoped BigOperators

namespace Chowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M : ℝ} {s h t : ℕ}

def trajectory (f : Fin (s+1) × ι → ℝ) (t : ℕ) (i : ι) :=
  ∑ j : Fin (s+1), (t:ℝ)^j.val * f (j,i)

omit [Fintype ι] in
theorem trajectory_bound (hh : 2 ≤ h) (ht : t < h)
    {f : Fin (s+1) × ι → ℝ} (hf : ∀ j, |f j| ≤ M) (i : ι) :
    |trajectory f t i| ≤ (s+1:ℝ)*(h:ℝ)^s*M := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (s+1), (h:ℝ)^s*M := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^j.val)]
      have hj : j.val ≤ s := by omega
      exact mul_le_mul ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht.le) _).trans
        (pow_le_pow_right₀ hh' hj)) (hf _) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

omit [Fintype ι] in
theorem trajectory_close (hh : 2 ≤ h) (ht : t < h) {δ : ℝ}
    {f g : Fin (s+1) × ι → ℝ} (hf : ∀ j, |f j - g j| ≤ δ) (i : ι) :
    |trajectory f t i - trajectory g t i| ≤ (s+1:ℝ)*(h:ℝ)^s*δ := by
  have hfg := trajectory_bound hh ht (f := fun j => f j - g j) hf i
  simpa only [trajectory,mul_sub,sum_sub_distrib] using hfg

/-- A box of radius B contributes a factor of at most A B^r to the
observable error. Both the dimension and the degree are fixed. -/
theorem trajectory_labels (v : X → ℤ → ℂ) (f : X → Fin (s+1) × ι → ℝ)
    (hM : 0 < M) (hf : ∀ x j, |f x j| ≤ M) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hv : ∀ x y (t : ℕ) (B ε : ℝ), 1 ≤ B → 0 < ε →
      (∀ i, |trajectory (f x) t i| ≤ B) → (∀ i, |trajectory (f y) t i| ≤ B) →
      (∀ i, |trajectory (f x) t i - trajectory (f y) t i| ≤ ε) →
      ‖v x t - v y t‖ ≤ A * B^r * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let L : ℝ := (s+1:ℝ)*M + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  let A' := A*L^r*(s+1)
  have hL' := zero_lt_one.trans_le hL
  have ha : 0 ≤ A' := by unfold A'; positivity
  refine polynomial_labels v f hM hf (A := A'+1)
    (le_add_of_nonneg_left ha) (s*r+s) ?_
  intro h hh δ hδ x y hxy t ht
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh₀ := zero_lt_one.trans_le hh'
  have hb : 1 ≤ L*(h:ℝ)^s := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hh')
  have hu (z : X) (i : ι) : |trajectory (f z) t i| ≤ L*(h:ℝ)^s := by
    refine (trajectory_bound hh ht (hf z) i).trans ?_
    unfold L
    linarith only [pow_nonneg hh₀.le s]
  refine (hv x y t _ _ hb (by positivity : 0 < (s+1:ℝ) * (h:ℝ)^s * δ)
    (hu x) (hu y) (trajectory_close hh ht hxy)).trans ?_
  calc
    _ = A' * (h:ℝ)^(s*r+s) * δ := by
      unfold A'
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hδ.le

end Chowla.OrbitNet
end
end

-- Chowla.Lift.Interpolate
/-! # Interpolation on arbitrary real intervals -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset Chowla.PrimeTwist.Spectrum
noncomputable section
namespace Poly

/-- A single interpolation constant for all coefficients of order ≤ d. -/
def interpolation (d : ℕ) : ℝ :=
  1 + ∑ i ∈ range (d+1), rowWeight d i * ((d:ℝ)+1)^i

theorem interpolation_ge (d : ℕ) : 1 ≤ interpolation d :=
  le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (rowWeight_nonneg _ _) (by positivity))

theorem row_le {d i : ℕ} (hi : i ≤ d) :
    rowWeight d i * ((d:ℝ)+1)^i ≤ interpolation d := by
  refine (single_le_sum (f := fun i => rowWeight d i * ((d:ℝ)+1)^i)
    (fun j _ => mul_nonneg (rowWeight_nonneg _ _) (by positivity))
    (mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_
  exact le_add_of_nonneg_left zero_le_one

variable {p : ℝ[X]} {d i : ℕ} {c R K : ℝ}

theorem dilation_degree (p : ℝ[X]) (s : ℝ) : (p.comp (C s * X)).natDegree ≤ p.natDegree := by
  apply natDegree_comp_le.trans
  exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)).trans (by simp)

theorem translated_bound (hd : p.natDegree ≤ d) (hR : 0 < R)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K) (hi : i ≤ d) :
    |(taylor c p).coeff i| * R^i ≤ interpolation d * K := by
  let s := R / (d+1 : ℝ)
  have hs : 0 < s := by unfold s; positivity
  let q := (taylor c p).comp (C s * X)
  have hq : q.natDegree ≤ d := (dilation_degree _ _).trans (by rwa [natDegree_taylor])
  have hK : 0 ≤ K := (abs_nonneg _).trans (h c (by simpa using hR.le))
  have hval (j : ℕ) (hj : j ∈ range (d+1)) : |q.eval (j : ℝ)| ≤ K := by
    rw [show q = _ from rfl, eval_comp,eval_mul,eval_C,eval_X,taylor_eval]
    apply h
    rw [add_sub_cancel_right,abs_of_nonneg (by positivity : 0 ≤ s*(j:ℝ)),mul_comm]
    have hj' : (j:ℝ) ≤ d+1 := by exact_mod_cast (mem_range.mp hj).le
    exact (mul_le_mul_of_nonneg_right hj' hs.le).trans
      (le_of_eq (mul_div_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)))
  have hcoef := interpolate_coeff hq hval i
  unfold q at hcoef
  rw [comp_C_mul_X_coeff,abs_mul,abs_of_pos (pow_pos hs _)] at hcoef
  calc
    _ = |(taylor c p).coeff i| * s^i * ((d:ℝ)+1)^i := by
      rw [mul_assoc,← mul_pow,show s*((d:ℝ)+1) = R from div_mul_cancel₀ _ (by positivity)]
    _ ≤ rowWeight d i * K * ((d:ℝ)+1)^i := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (row_le hi) hK

theorem top_bound (hd : p.natDegree ≤ d) (hR : 0 < R)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K) :
    |p.coeff d| * R^d ≤ interpolation d * K := by
  simpa only [shift_top hd] using translated_bound hd hR h (i := d) le_rfl

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Rigidity
/-! # Rigidity of an integral polynomial on a long interval -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {p : ℝ[X]} {d i : ℕ} {c R K B : ℝ}

/-- If B^i clears each coefficient of positive order i, a bounded polynomial
on an interval of length much larger than BK is constant. -/
theorem const_of_clear (hd : p.natDegree ≤ d) (hB : 0 < B)
    (hc : ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, p.coeff i * B^i = z)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K)
    (hr : B * max 1 (interpolation d * K) < R) : p.natDegree = 0 := by
  have hr' := (lt_div_iff₀' hB).mpr hr
  have h1 := (le_max_left _ _).trans_lt hr'
  have hR := (mul_pos hB (zero_lt_one.trans_le (le_max_left _ _))).trans hr
  by_contra hne
  have hp : p ≠ 0 := by
    rintro rfl
    exact hne natDegree_zero
  have hn : 1 ≤ p.natDegree := Nat.pos_of_ne_zero hne
  obtain ⟨z,hz⟩ := hc p.natDegree hn hd
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hB.ne') hz
  have hz1 : (1:ℝ) ≤ |(z:ℝ)| := by
    have h1 : (1:ℤ) ≤ |z| := by simpa using Int.add_one_le_of_lt (abs_pos.mpr hz0)
    exact_mod_cast h1
  rw [← hz,abs_mul,abs_of_pos (pow_pos hB _)] at hz1
  have hu := translated_bound hd hR h hd
  rw [coeff_taylor_natDegree, ← coeff_natDegree] at hu
  have hlt := (le_max_right _ _).trans_lt hr'
  exact hlt.not_ge (calc
    R/B ≤ (R/B)^p.natDegree := by
      simpa only [pow_one] using pow_le_pow_right₀ h1.le hn
    _ ≤ |p.coeff p.natDegree| * B^p.natDegree * (R/B)^p.natDegree :=
      le_mul_of_one_le_left (by positivity) hz1
    _ = |p.coeff p.natDegree| * R^p.natDegree := by rw [div_pow]; field_simp
    _ ≤ _ := hu)

theorem pos_coeff_zero (hd : p.natDegree ≤ d) (hB : 0 < B)
    (hc : ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, p.coeff i * B^i = z)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K)
    (hr : B * max 1 (interpolation d * K) < R) (hi : 0 < i) :
    p.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt ((const_of_clear hd hB hc h hr).trans_lt hi)

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Series
/-! # Converting finite coefficient arrays to polynomials -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist.Spectrum

def series (d : ℕ) (v : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (d+1), C (v j) * X^j

variable {d i : ℕ} {v w : ℕ → ℝ}

theorem series_degree (d : ℕ) (v : ℕ → ℝ) : (series d v).natDegree ≤ d := by
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))

theorem series_eval (d : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    (series d v).eval t = coeffEval d v t := by simp [series,coeffEval,eval_finsetSum]

theorem series_coeff (hi : i ≤ d) (v : ℕ → ℝ) : (series d v).coeff i = v i := by
  rw [series,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp [coeff_C_mul]
  intro j _ hj
  simp [coeff_C_mul, coeff_X_pow, hj.symm]

theorem series_coeff_all (d : ℕ) (v : ℕ → ℝ) (i : ℕ) :
    (series d v).coeff i = if i ≤ d then v i else 0 := by
  split
  · exact series_coeff ‹_› _
  exact coeff_eq_zero_of_natDegree_lt ((series_degree _ _).trans_lt (by omega))

theorem series_of_coeff {p : ℝ[X]} (hp : p.natDegree ≤ d) : series d p.coeff = p := by
  ext i
  rw [series_coeff_all]
  split
  · rfl
  exact (coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))).symm

theorem eval_of_coeff {p : ℝ[X]} (hp : p.natDegree ≤ d) (t : ℝ) :
    coeffEval d p.coeff t = p.eval t := by rw [← series_eval,series_of_coeff hp]

theorem compare_integer {a b : ℕ} {c R K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v w : ℕ → ℤ) (d : ℕ)
    (h : ∀ t : ℝ, |t-c| ≤ R →
      |coeffEval d (fun i => v i) (t/a) - coeffEval d (fun i => w i) (t/b)| ≤ K)
    (hr : ((a:ℝ)*b) * max 1 (interpolation d * K) < R) (hi : 0 < i) (hid : i ≤ d) :
    (v i : ℝ) * b^i = (w i : ℝ) * a^i := by
  let p := (series d (fun i => v i)).comp (C (a:ℝ)⁻¹ * X) -
    (series d (fun i => w i)).comp (C (b:ℝ)⁻¹ * X)
  have hp : p.natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le
    ((dilation_degree _ _).trans (series_degree _ _))
    ((dilation_degree _ _).trans (series_degree _ _)))
  have he (j) (hj : j ≤ d) :
      p.coeff j * ((a:ℝ)*b)^j = (v j:ℝ)*b^j - (w j:ℝ)*a^j := by
    rw [show p = _ from rfl,coeff_sub,comp_C_mul_X_coeff,comp_C_mul_X_coeff,
      series_coeff hj,series_coeff hj,inv_pow,inv_pow,mul_pow]
    field_simp
  have hv (t : ℝ) (ht : |t-c| ≤ R) : |p.eval t| ≤ K := by
    simp only [p,eval_sub,eval_comp,eval_mul,eval_X,eval_C,series_eval]
    simpa only [div_eq_inv_mul] using h t ht
  have hc : ∀ j, 0 < j → j ≤ d → ∃ z : ℤ, p.coeff j * ((a:ℝ)*b)^j = z := by
    intro j _ hj
    rw [he j hj]
    exact ⟨v j*b^j - w j*a^j,by push_cast; rfl⟩
  have h0 := pos_coeff_zero hp (by positivity : 0 < (a:ℝ)*b) hc hv hr hi
  rw [← sub_eq_zero,← he i hid,h0,zero_mul]

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Failures
/-! # Charging failures of cluster transport to useful points -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Clusters.Frame
open scoped Classical
noncomputable section

/-- Summation over all choices of prime label commutes with the bound for
the cardinality of a finite union. -/
theorem sum_biUnion_card {ι κ γ : Type*} [DecidableEq γ]
    (I : Finset ι) (J : Finset κ) (f : ι → κ → Finset γ) :
    ∑ i ∈ I, ((J.biUnion (f i)).card : ℝ) ≤ ∑ j ∈ J, ∑ i ∈ I, ((f i j).card : ℝ) := by
  rw [sum_comm (s := J)]
  exact sum_le_sum fun i _ => by exact_mod_cast card_biUnion_le

variable {α : Type*} [DecidableEq α] [Fintype α] {E : Edges α} {P : Finset ℕ}
  {ξ : ℝ} {r p q : ℕ} {x y : α} {S : Finset (Pt α)}

/-- Arcs failing the usefulness test in a fixed cluster at a fixed label pair. -/
def underused (E : Edges α) (S : Finset (Pt α)) (ξ : ℝ) (r : ℕ) (pq : ℕ × ℕ) :=
  if ((useful E pq.1 pq.2 S).card : ℝ) < ξ * S.card then
    (arcs E).filter (fun e => e.2.2 = pq ∧ (e.1,r) ∈ S)
  else ∅

@[simp] theorem mem_underused {u v : ℕ} :
    (x,y,p,q) ∈ underused E S ξ r (u,v) ↔
      ((useful E u v S).card : ℝ) < ξ*S.card ∧ (p,q) ∈ E x y ∧
      (p,q) = (u,v) ∧ (x,r) ∈ S := by
  unfold underused
  split <;> simp_all

/-- The arcs counted here are injectively determined by the useful source
point after fixing the two labels. -/
theorem underused_count (he : Labelling E P) (hξ : 0 ≤ ξ) (S : Finset (Pt α))
    (pq : ℕ × ℕ) :
    ∑ r ∈ P, ((underused E S ξ r pq).card : ℝ) ≤ ξ * S.card := by
  obtain ⟨p,q⟩ := pq
  by_cases h : ((useful E p q S).card : ℝ) < ξ * S.card
  · have hle (r) : (underused E S ξ r (p,q)).card ≤
        ((useful E p q S).filter fun a => a.2 = r).card := by
      apply card_le_card_of_injOn (fun e => (e.1,r))
      · rintro ⟨x,y,u,v⟩ ha
        obtain ⟨_,hp,heq,hx⟩ := mem_underused.mp ha
        rw [heq] at hp
        exact mem_filter.mpr ⟨mem_useful.mpr ⟨hx,y,hp⟩,rfl⟩
      rintro ⟨x,y,u,v⟩ ha ⟨x',y',u',v'⟩ hb heq
      have hxx : x = x' := (Prod.mk.inj heq).1
      subst x'
      obtain ⟨_,ha',heqa,_⟩ := mem_underused.mp ha
      obtain ⟨_,hb',heqb,_⟩ := mem_underused.mp hb
      rw [heqa] at ha' ⊢
      rw [heqb] at hb' ⊢
      rw [he.target ha' hb']
    have hsum := sum_le_sum (s := P) (fun r _ => hle r)
    rw [sum_card_fiberwise_eq_card_filter _ _ Prod.snd] at hsum
    exact (show ∑ r ∈ P, ((underused E S ξ r (p,q)).card : ℝ) ≤
      (useful E p q S).card by exact_mod_cast hsum.trans (card_filter_le _ _)).trans h.le
  · simp [underused,h,mul_nonneg hξ]

def failed (E : Edges α) (P : Finset ℕ) (K : Finset (Finset (Pt α))) (ξ : ℝ) (r : ℕ) :=
  K.biUnion fun S => (P ×ˢ P).biUnion (underused E S ξ r)

theorem useful_of_not_failed {K : Finset (Finset (Pt α))} (he : Labelling E P)
    (hpq : (p,q) ∈ E x y) (h : (x,y,p,q) ∉ failed E P K ξ r)
    (S : Finset (Pt α)) (hS : S ∈ K) (hx : (x,r) ∈ S) :
    ξ * S.card ≤ ((useful E p q S).card : ℝ) := by
  by_contra! hlt
  exact h (mem_biUnion.mpr ⟨S,hS,mem_biUnion.mpr ⟨(p,q),mem_product.mpr (he.labels hpq),
    mem_underused.mpr ⟨hlt,hpq,rfl,hx⟩⟩⟩)

theorem failed_count (he : Labelling E P) (hξ : 0 ≤ ξ)
    (K : Finset (Finset (Pt α)))
    (hk : (∑ S ∈ K, S.card) ≤ 3 * Fintype.card α * P.card) :
    ∑ r ∈ P, ((failed E P K ξ r).card : ℝ) ≤ 3 * ξ * Fintype.card α * (P.card : ℝ)^3 := by
  unfold failed
  apply (sum_biUnion_card P K _).trans
  calc
    _ ≤ ∑ S ∈ K, ∑ _ ∈ P ×ˢ P, ξ * S.card := by
      refine sum_le_sum fun S _ => (sum_biUnion_card P (P ×ˢ P) (underused E S ξ)).trans ?_
      exact sum_le_sum fun pq _ => underused_count he hξ S pq
    _ = ((P.card : ℝ)^2 * ξ) * (↑(∑ S ∈ K, S.card) : ℝ) := by
      simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,Nat.cast_sum,← mul_sum]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity)).trans
      push_cast
      exact le_of_eq (by ring)

end
end Chowla.Lift
end

-- Chowla.Lift.Gates
/-! # Simultaneous transport and regularity over all radii -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Clusters.Frame
noncomputable section

variable {α : Type*} {F : Frame α} {E G : Edges α} {σ θ ξ : ℝ} {r i : ℕ}

def baseRadius (F : Frame α) := F.grow (1/10)

/-- The terminal radius bounds every constant used through a lifting round. -/
structure Sized (F : Frame α) (σ θ : ℝ) : Prop where
  ready : F.Ready (baseRadius F) σ θ
  packing : (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N^((9 : ℝ)/10)
  movement : 2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) ≤ F.N^((9 : ℝ)/10)

theorem Sized.lift (h : Sized F σ θ) (hr : r ∈ F.P) (ψ : α → ℝ) :
    Sized (F.lifted r hr ψ) σ θ := by
  refine ⟨h.ready.lift hr ψ,?_,?_⟩
  · change ((F.lifted r hr ψ).packConst ((F.lifted r hr ψ).radii (baseRadius F) 11) : ℝ) ≤ _
    rw [lifted_radii]
    exact h.packing
  · change 2 * (moveConst ((F.lifted r hr ψ).outer
      ((F.lifted r hr ψ).radii (baseRadius F) 11)) : ℝ) ≤ _
    rw [lifted_radii]
    exact h.movement

theorem Sized.pack (h : Sized F σ θ) :
    (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N^((96 : ℝ)/100) :=
  h.packing.trans (Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num))

theorem Sized.small (h : Sized F σ θ) : F.Small (1/10) := by
  have hc := h.ready.nonneg
  have hle : 1/10 ≤ F.radii (baseRadius F) 11 := h.ready.hC.trans (F.radii_ge hc 11)
  have h0 : 0 ≤ F.radii (baseRadius F) 11 := hc.trans (F.radii_ge hc 11)
  exact F.small_mono ((hle.trans (F.le_outer h0)).trans (F.le_grow (h0.trans (F.le_outer h0))))
    h.ready.hsmall

theorem Sized.pack_error (h : Sized F σ θ) :
    (F.packConst (F.radii (baseRadius F) 11) : ℝ) * F.N^((4:ℝ)/100) ≤ F.weak * F.N := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.packing (Real.rpow_nonneg hp.le _)).trans
  unfold Frame.weak
  rw [← Real.rpow_add hp, show F.N ^ ((-1:ℝ)/10000) * F.N =
    F.N ^ ((-1:ℝ)/10000 + 1) by rw [Real.rpow_add hp,Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

theorem Sized.movement_error (h : Sized F σ θ) :
    2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) * F.N^((105:ℝ)/100) ≤
      F.weak * F.N^2 := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.movement (Real.rpow_nonneg hp.le _)).trans
  unfold Frame.weak
  rw [← Real.rpow_add hp, show F.N ^ ((-1:ℝ)/10000) * F.N^2 =
    F.N ^ ((-1:ℝ)/10000 + 2) by rw [Real.rpow_add hp,Real.rpow_two]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

variable [Fintype α] [DecidableEq α]

theorem Sized.exception_sum (h : Sized F σ θ) (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∑ r ∈ F.P, ((F.exceptional (F.outer (F.radii (baseRadius F) i)) r F.cutoff).card : ℝ) ≤
      ξ * Fintype.card α * F.N^3 := by
  calc
    _ ≤ ∑ _ ∈ F.P, (ξ * F.N^2 * Fintype.card α) := by
      refine sum_le_sum fun r hr => (h.ready.exceptions hr (show i ≤ 11 by omega)).trans ?_
      rw [mul_right_comm _ (Fintype.card α : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (h.movement_error.trans (mul_le_mul_of_nonneg_right hξ (sq_nonneg _))) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold Frame.N; ring

theorem Sized.regular_set (h : Sized F σ θ) :
    ∃ B : ℕ → Finset α,
      (∀ r, ∀ x ∉ B r, F.Regular (F.radii (baseRadius F) 11) F.threshold (x,r)) ∧
      ∑ r ∈ F.P, ((B r).card : ℝ) ≤ F.weak * Fintype.card α * F.N := by
  obtain ⟨_,bad,_,_,hr,_,hb⟩ := h.ready.cover h.pack (i := 11) le_rfl
  let B := fun r => univ.filter fun x => (x,r) ∈ bad
  refine ⟨B,fun r x hx => hr _ (fun hz => hx (mem_filter.mpr ⟨mem_univ _,hz⟩)),?_⟩
  have hle : ∑ r ∈ F.P, (B r).card ≤ bad.card := by
    calc
      _ ≤ ∑ r ∈ F.P, (bad.filter (fun z => z.2 = r)).card := by
        refine sum_le_sum fun r _ => card_le_card_of_injOn (fun x => (x,r)) ?_ ?_
        · exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
        · exact (Prod.mk_left_injective r).injOn
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter _ _ Prod.snd]
        exact card_filter_le _ _
  have hle' : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ bad.card := by exact_mod_cast hle
  apply (hle'.trans hb).trans
  rw [mul_right_comm _ (Fintype.card α : ℝ), mul_right_comm F.weak]
  exact mul_le_mul_of_nonneg_right h.pack_error (Nat.cast_nonneg _)

theorem Sized.one_gate (h : Sized F σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii (baseRadius F) i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 4 * ξ * Fintype.card α * F.N^3 := by
  obtain ⟨K,_,hc,_,_,hk,_⟩ := h.ready.cover h.pack (i := i) (by omega)
  let A := fun r => F.exceptional (F.outer (F.radii (baseRadius F) i)) r F.cutoff
  let B := failed E F.P K ξ
  refine ⟨fun r => A r ∪ B r,?_,?_⟩
  · intro r E' hle V
    refine ⟨K,hc,?_⟩
    intro x y p q _ _ hp
    obtain ⟨hpq,hn,_⟩ := mem_remove.mp (hle x y hp)
    exact ⟨hpq, fun h => hn (mem_union_left _ h),
      useful_of_not_failed (F.labelling he) hpq (fun h => hn (mem_union_right _ h))⟩
  calc
    _ ≤ ∑ r ∈ F.P, (((A r).card : ℝ) + (B r).card) :=
      sum_le_sum fun r _ => by exact_mod_cast card_union_le (A r) (B r)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add (h.exception_sum hi hξ)
        (failed_count (F.labelling he) (h.ready.weak_pos.le.trans hξ) K hk)).trans
        (le_of_eq (by unfold Frame.N; ring))

theorem Sized.all_gates (h : Sized F σ θ) (he : F.Respects E) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ i ≤ 10, ∀ V, F.Gate E (remove E (D r)) V r ξ (F.radii (baseRadius F) i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 44 * ξ * Fintype.card α * F.N^3 := by
  choose D hg hs using fun i : Fin 11 => h.one_gate he (i := i.val) (by omega) hξ
  let T := fun r => univ.biUnion (fun i => D i r)
  refine ⟨T,?_,?_⟩
  · intro r i hi
    let j : Fin 11 := ⟨i,by omega⟩
    apply hg j r
    rintro x y ⟨p,q⟩ hp
    obtain ⟨h1,h2,h3⟩ := mem_remove.mp hp
    have sub : D j r ⊆ T r := subset_biUnion_of_mem (fun k => D k r) (mem_univ j)
    exact mem_remove.mpr ⟨h1, fun h => h2 (sub h), fun h => h3 (sub h)⟩
  calc
    _ ≤ ∑ i : Fin 11, ∑ r ∈ F.P, ((D i r).card : ℝ) :=
      sum_biUnion_card F.P univ (fun r i => D i r)
    _ ≤ ∑ _ : Fin 11, 4 * ξ * Fintype.card α * F.N^3 := sum_le_sum fun i _ => hs i
    _ = _ := by simp; ring

end
end Chowla.Lift
end

-- Chowla.Lift.Average
/-! # Simultaneous averaging of the two edge losses and one vertex loss -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters
noncomputable section

variable {P A : Finset ℕ} {a N d Y θ w c : ℝ}

/-- One member of A simultaneously controls all three nonnegative functions. -/
theorem three_costs (f g h : ℕ → ℝ) (hA : A ⊆ P) (ha : 0 < a) (hn : 0 < N)
    (hs : a*N ≤ (A.card : ℝ))
    (h₀ : ∀ r, 0 ≤ f r ∧ 0 ≤ g r ∧ 0 ≤ h r)
    (hf : ∑ r ∈ P, f r ≤ d*N) (hg : ∑ r ∈ P, g r ≤ d*N) (hh : ∑ r ∈ P, h r ≤ d*N) :
    ∃ r ∈ A, f r ≤ 3*d/a ∧ g r ≤ 3*d/a ∧ h r ≤ 3*d/a := by
  let cost := fun r => f r + g r + h r
  have hnn : ∀ r, 0 ≤ cost r := fun r =>
    (add_nonneg) (add_nonneg (h₀ r).1 (h₀ r).2.1) (h₀ r).2.2
  have hex := card_pos.mp (Nat.cast_pos.mp ((mul_pos ha hn).trans_le hs))
  obtain ⟨r,hr,hmin⟩ := exists_min_image A cost hex
  have hbd : cost r ≤ 3*d/a := by
    rw [le_div_iff₀ ha]
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = (a*N) * cost r := by ring
      _ ≤ (A.card : ℝ) * cost r := mul_le_mul_of_nonneg_right hs (hnn r)
      _ = ∑ _ ∈ A, cost r := by simp
      _ ≤ ∑ i ∈ A, cost i := sum_le_sum hmin
      _ ≤ ∑ i ∈ P, cost i := sum_le_sum_of_subset_of_nonneg hA fun i _ _ => hnn i
      _ ≤ _ := by unfold cost; rw [sum_add_distrib,sum_add_distrib]; linarith
  unfold cost at hbd
  obtain ⟨h1,h2,h3⟩ := h₀ r
  exact ⟨r,hr,by linarith,by linarith,by linarith⟩

theorem normalized_count (f : ℕ → ℝ) (hθ : 0 < θ) (hn : 0 < N)
    (hs : ∑ r ∈ P, f r ≤ c * θ * d * N^3) :
    ∑ r ∈ P, f r / (θ * N^2) ≤ (c*d)*N := by
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact hs.trans (le_of_eq (by ring))

variable {α : Type*} [Fintype α]

/-- Choose one available prime with simultaneous loss bounds. The same proof
works for a grouped collection of supply sets by changing c. -/
theorem choose_label (Ds Dw : ℕ → Finset (Arc α)) (B : ℕ → Finset α)
    (hA : A ⊆ P) (ha : 0 < a) (hn : 0 < N) (hθ : 0 < θ) (hw : 0 < w) (hc : 0 ≤ c)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hs : a*N ≤ (A.card : ℝ))
    (hst : ∑ r ∈ P, ((Ds r).card : ℝ) ≤ c * θ * Fintype.card α * N^3)
    (hwk : ∑ r ∈ P, ((Dw r).card : ℝ) ≤ c * w * Fintype.card α * N^3)
    (hb : ∑ r ∈ P, ((B r).card : ℝ) ≤ c * w * Fintype.card α * N) :
    ∃ r ∈ A, 2 * ((Ds r).card : ℝ) ≤ (12*c*θ/a) * (Y*N^2) ∧
      2 * ((Dw r).card : ℝ) ≤ (12*c*w/a) * (Y*N^2) ∧
      2 * ((B r).card : ℝ) ≤ (12*c*w/a) * Y := by
  have hb' : ∑ r ∈ P, ((B r).card : ℝ) / w ≤ c * Fintype.card α * N := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hw]
    exact hb.trans (le_of_eq (by ring))
  obtain ⟨r,hr,h1,h2,h3⟩ := three_costs _ _ _ hA ha hn hs (fun _ => by
    exact ⟨by positivity,by positivity,by positivity⟩)
    (normalized_count _ hθ hn hst) (normalized_count _ hw hn hwk) hb'
  have hle : 3*(c*Fintype.card α)/a ≤ 6*c*Y/a :=
    div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hc)
        (by norm_num : (0:ℝ) ≤ 3)).trans (le_of_eq (by ring))) ha.le
  have h1' := (div_le_iff₀ (mul_pos hθ (pow_pos hn 2))).mp (h1.trans hle)
  have h2' := (div_le_iff₀ (mul_pos hw (pow_pos hn 2))).mp (h2.trans hle)
  have h3' := (div_le_iff₀ hw).mp (h3.trans hle)
  refine ⟨r,hr,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left h1' (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left h2' (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left h3' (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

end
end Chowla.Lift
end

-- Chowla.Lift.Spread
/-! # Spreading the seeds after two sets of symmetric edge deletions -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Paths
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Finset ℕ} {X : α → ℝ}
  {Y Q σ t d β C e ε : ℝ} {E : Edges α} {S U W : Finset α} {V : ℕ → Finset α}

theorem spread_labels (h : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (hd : Design (1/Y) (kernel Y P E) U W V t d σ β)
    (hmaj : Majorant (1/Y) C ε (kernel Y P E))
    (hS : S ⊆ U) (hSm : σ * Y ≤ S.card)
    (Ds Dw : Finset (Arc α)) (B : Finset α) (he : ε ≤ e) (hσ : C*σ ≤ t/2)
    (hs : 2 * (Ds.card : ℝ) < (β / 4) * (Y * (P.card : ℝ)^2))
    (hw : 2 * (Dw.card : ℝ) ≤ e * (Y * (P.card : ℝ)^2))
    (hb : 2 * (B.card : ℝ) ≤ e * Y) :
    ∃ (H : Edges α) (Z : Finset α), H ≤ remove E Dw ∧ Balanced H ∧ Z ⊆ V 4 ∧
      (∀ x ∈ Z, x ∉ B) ∧ (∀ ⦃x y p q⦄, (p,q) ∈ H x y → x ∈ Z ∧ y ∈ Z) ∧
      countEdges E univ univ - countEdges H univ univ ≤
        (2 + 20*(2/d)^6) * e * (Y * (P.card : ℝ)^2) ∧
      ∀ x ∈ Z, ∃ y, Paths.Reaches (kernel Y P (remove E Ds)) S 4 y ∧
        Paths.Reaches (kernel Y P (remove E Dw)) {y} 6 x := by
  have hY := h.ypos
  have hN : 0 < Y * (P.card : ℝ)^2 := by positivity
  have bs := (h.sub (remove_le E Ds)).bounds (hsym.remove Ds) hP
  have bw := (h.sub (remove_le E Dw)).bounds (hsym.remove Dw) hP
  have hsl := (remove_edges hY hP E Ds).trans_lt ((div_lt_iff₀ hN).mpr hs)
  have hwl := (remove_edges hY hP E Dw).trans ((div_le_iff₀ hN).mpr hw)
  obtain ⟨R,_,hR,hr⟩ := hd.spread hmaj h.mass_bound bs bw
    (kernel_mono hY.le (remove_le _ _) P) (kernel_mono hY.le (remove_le _ _) P)
    hsl hwl he hσ hS ((mass_ge hY).mpr hSm)
  let Z := V 4 \ (R ∪ B)
  let H := induced (remove E Dw) (univ \ (R ∪ B))
  refine ⟨H,Z,induced_le _ _,(hsym.remove Dw).induced _,sdiff_subset,?_,?_,?_,?_⟩
  · intro x hx hxB
    exact (mem_sdiff.mp hx).2 (mem_union_right _ hxB)
  · intro x y p q hp
    obtain ⟨hx,hy,hpq⟩ := mem_induced.mp hp
    have he' := ((mem_remove.mp hpq).1)
    have hv := hd.support x y ((kernel_pos hY hP).mpr ⟨_,he'⟩)
    exact ⟨mem_sdiff.mpr ⟨hv.1,(mem_sdiff.mp hx).2⟩,mem_sdiff.mpr ⟨hv.2,(mem_sdiff.mp hy).2⟩⟩
  · have hB : 2 * mass (1/Y) B ≤ e := by
      rw [mass,one_div,inv_mul_eq_div,← mul_div_assoc,div_le_iff₀ hY]
      exact hb
    have hsum : mass (1/Y) (R ∪ B) ≤ mass (1/Y) R + mass (1/Y) B := by
      unfold mass
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le R B) (by positivity)
    have hcut := survivor_edges_loss bw (R ∪ B)
    rw [survivors, ← kernel_induced] at hcut
    have hcost : edges (1/Y) (kernel Y P E) univ univ -
        edges (1/Y) (kernel Y P H) univ univ ≤ (2 + 20*(2/d)^6) * e := by
      unfold H
      linarith only [hB,hsum,hR,hcut,hwl]
    rwa [kernel_edges hY, kernel_edges hY, ← sub_div,div_le_iff₀ hN] at hcost
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact hr x (mem_sdiff.mpr ⟨hx,fun h => hn (mem_union_left _ h)⟩)

end
end Chowla.Lift
end

-- Chowla.Lift.One
/-! # A single scalar frequency lift -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Paths Chowla.Clusters
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : Frame α} {E : Edges α} {σ θ a Y t d β C ε : ℝ}
  {U W : Finset α} {V : ℕ → Finset α}

theorem Sized.choice (h : Sized F σ θ) (he : F.Respects E)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (ha : 0 < a)
    (hA : a*F.N ≤ (available F U σ Y).card) :
    ∃ (r : ℕ) (Ds Dw : Finset (Arc α)) (B : Finset α),
      r ∈ available F U σ Y ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Ds) V r θ (F.radii (baseRadius F) i)) ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Dw) V r F.weak (F.radii (baseRadius F) i)) ∧
      (∀ x ∉ B, F.Regular (F.radii (baseRadius F) 11) F.threshold (x,r)) ∧
      2 * (Ds.card : ℝ) ≤ (600*θ/a) * (Y*F.N^2) ∧
      2 * (Dw.card : ℝ) ≤ (600*F.weak/a) * (Y*F.N^2) ∧
      2 * (B.card : ℝ) ≤ (600*F.weak/a) * Y := by
  obtain ⟨Ds,hs,hs'⟩ := h.all_gates he h.ready.hθ
  obtain ⟨Dw,hw,hw'⟩ := h.all_gates he le_rfl
  obtain ⟨B,hb,hb'⟩ := h.regular_set
  have ht := h.ready.theta_pos
  have hw0 := h.ready.weak_pos
  have hN := h.ready.pos
  have hA' : available F U σ Y ⊆ F.P := filter_subset _ _
  have hbb : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ 50 * F.weak * Fintype.card α * F.N := by
    exact hb'.trans (by
      rw [mul_assoc (50:ℝ), mul_assoc (50:ℝ)]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨r,hr,h1,h2,h3⟩ := choose_label Ds Dw B hA' ha hN ht hw0
    (by norm_num : (0:ℝ) ≤ 50) hY hA
    (hs'.trans (by gcongr; norm_num)) (hw'.trans (by gcongr; norm_num)) hbb
  norm_num only [show (12:ℝ)*50=600 by norm_num] at h1 h2 h3
  exact ⟨r,Ds r,Dw r,B r,hr,hs r,hw r,hb r,h1,h2,h3⟩

/-- Lift at one of the primes. A small exceptional set of irregular vertices
is deleted at the end of the round. Regularity is used only when choosing
the final roots, so the starting set may include irregular vertices. -/
theorem Sized.single (h : Sized F σ θ) (he : F.Respects E) (hsym : Balanced E)
    (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1/Y) (kernel Y F.P E) U W V t d σ β)
    (hmaj : Majorant (1/Y) C ε (kernel Y F.P E))
    (hσ : C*σ ≤ t/2) (hsmall : 24 * σ ≤ t^3) (hlarge : 8 ≤ t^3 * F.N)
    (hs : 600*θ/(t^3/4) < β/4) (hw : ε ≤ 600*F.weak/(t^3/4)) :
    ∃ (H : Edges α), H ≤ E ∧ Balanced H ∧
      countEdges E univ univ - countEdges H univ univ ≤
        (2 + 20*(2/d)^6) * (600*F.weak/(t^3/4)) * (Y * F.N^2) ∧
      ∃ (r : ℕ) (hr : r ∈ F.P) (ψ : α → ℝ),
        (∀ x, Near ((r : ℝ)^F.d * ψ x - F.φ x) 0) ∧ (F.lifted r hr ψ).Respects H := by
  have hY := hpos.ypos
  have hN := h.ready.pos
  have hP : 0 < F.P.card := Nat.cast_pos.mp hN
  have hY' : (Fintype.card α : ℝ) ≤ 2*Y := by simpa using hpos.card_bound univ
  have ht := hd.dpos.trans_le hd.small
  have hdeg (u) (hu : u ∈ U) : t*F.N^2 ≤ (row E W u).card := by
    have h' := hd.toRight u hu
    rwa [kernel_degree hY, le_div_iff₀ (by positivity)] at h'
  have hs0 := h.ready.weak_pos.le.trans h.ready.hσ
  have hav := many_starts F he h.small hY' hY hN hs0 ht.le ((mass_ge hY).mp hd.left)
    W hdeg hsmall hlarge
  obtain ⟨r,Ds,Dw,B,hr,hgs,hgw,hreg,h1,h2,h3⟩ := h.choice he hY' (by positivity) hav
  obtain ⟨hr,hseed⟩ := mem_filter.mp hr
  have hseed' : σ*Y ≤ (seeds F U σ r).card := by
    linarith only [hseed,mul_nonneg hs0 hY.le]
  have hsub : seeds F U σ r ⊆ U := filter_subset _ _
  have h1' := h1.trans_lt (mul_lt_mul_of_pos_right hs (show 0 < Y * F.N^2 by positivity))
  obtain ⟨H,Z,hH,hHb,hZ,hB,hz,hcost,hpath⟩ := spread_labels hpos hsym hP hd hmaj hsub hseed'
    Ds Dw B hw hσ h1' h2 h3
  refine ⟨H,hH.trans (remove_le _ _),hHb,hcost,r,hr,?_⟩
  apply F.respects_lift h.ready he hr (hgw 10 le_rfl (V 4)) hZ
    (fun x hx => hreg x (hB x hx))
  · intro x hx
    exact F.propagate h.ready he (fun i hi => hgs i (by omega) (V 4))
      (fun i hi => hgw (4+i) (by omega) (V 4))
      (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
      (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
      (fun _ hy => (mem_filter.mp hy).2) (hpath x hx)
  intro x y p q hp
  have hv := hz hp
  exact ⟨hv.1,hv.2,hH x y hp⟩

end
end Chowla.Lift
end

-- Chowla.Lift.Evolution
/-! # Keeping the total integer multiplier through the lifting process -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Paths
noncomputable section

variable {α : Type*} {F : Frame α} {E G : Edges α} {σ θ H Y Q t d β C : ℝ}
  {X φ : α → ℝ} {P : Finset ℕ} {k n : ℕ}

def frame (h : Positions E X P Y Q) (k : ℕ) (hH : 0 < H) (φ : α → ℝ) : Frame α :=
  ⟨k,Q,H,P,X,φ,h.hQ,hH,h.primes,h.band,h.sep⟩

theorem frame_respects (h : Positions E X P Y Q) (hH : 0 < H)
    (hφ : Phase E φ k (1 / (10*H))) : (frame h k hH φ).Respects E := by
  intro x y p q hp
  refine ⟨(h.labels hp).1,(h.labels hp).2,?_,?_⟩
  · exact (h.loc hp).trans (le_of_eq (show Q/10 = 1/10 * Q by ring))
  exact (hφ hp).mono (le_of_eq (show 1/(10*H) = 1/10 / H by ring))

def shifted (F : Frame α) (H : ℝ) (hH : 0 < H) (ψ : α → ℝ) : Frame α :=
  { F with H := H, hH := hH, φ := ψ }

/-- The lift multiplier is carried integrally. Only a lower bound for its
growth and exact equality modulo one are needed after the last round. -/
def Progress (F : Frame α) (σ θ : ℝ) (n : ℕ) (E : Edges α) : Prop :=
  ∃ (m : ℕ) (H : ℝ) (hH : 0 < H) (ψ : α → ℝ),
    F.Q^n ≤ m ∧ H = m * F.H ∧ (∀ x, Near (m * ψ x - F.φ x) 0) ∧
    Sized (shifted F H hH ψ) σ θ ∧ (shifted F H hH ψ).Respects E

theorem Progress.initial (h : Sized F σ θ) (he : F.Respects E) : Progress F σ θ 0 E := by
  refine ⟨1,F.H,F.hH,F.φ,by simp,by simp,?_,h,he⟩
  exact fun x => Near.of_abs (by simp)

theorem Progress.sub (h : Progress F σ θ n E) (hle : G ≤ E) : Progress F σ θ n G := by
  obtain ⟨m,H,hH,ψ,h1,h2,h3,h4,h5⟩ := h
  exact ⟨m,H,hH,ψ,h1,h2,h3,h4,fun {x y _ _} hp => h5 (hle x y hp)⟩

theorem Progress.final (h : Progress F σ θ n E) :
    ∃ (m : ℕ) (ψ : α → ℝ), F.Q^n ≤ m ∧ (∀ x, Near (m * ψ x - F.φ x) 0) ∧
      Phase E ψ F.d (1 / (10 * (m * F.H))) := by
  obtain ⟨m,H,hH,ψ,h1,h2,h3,_,h5⟩ := h
  refine ⟨m,ψ,h1,h3,?_⟩
  intro x y p q hp
  exact (h5 hp).2.2.2.mono (le_of_eq (show 1/10/H = 1/(10*(m*F.H)) by rw [h2]; ring))

theorem progress_lift {m r : ℕ} {ψ ψ' : α → ℝ}
    (hd : 0 < F.d) (hH : 0 < H)
    (h₁ : F.Q^n ≤ m) (h₂ : H = m * F.H) (h₃ : ∀ x, Near (m * ψ x - F.φ x) 0)
    (hs : Sized (shifted F H hH ψ) σ θ)
    (hr : r ∈ F.P) (hp : ∀ x, Near ((r : ℝ)^F.d * ψ' x - ψ x) 0)
    (he : ((shifted F H hH ψ).lifted r hr ψ').Respects E) :
    Progress F σ θ (n+1) E := by
  have hQ := F.Qpos
  have hpow : F.Q ≤ (r : ℝ)^F.d := (F.band _ hr).1.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (F.hQ.trans (F.band _ hr).1)
      (show 1 ≤ F.d from hd))
  refine ⟨m*r^F.d,(r:ℝ)^F.d * H,mul_pos (hQ.trans_le hpow) hH,ψ',?_,?_,?_,
    hs.lift hr ψ',he⟩
  · rw [Nat.cast_mul,Nat.cast_pow,pow_succ]
    exact mul_le_mul h₁ hpow hQ.le (Nat.cast_nonneg _)
  · rw [h₂,Nat.cast_mul,Nat.cast_pow]
    ring
  intro x
  have h := ((hp x).nat_mul m).add (h₃ x)
  rw [mul_zero,zero_add,mul_sub,sub_add_sub_cancel,← mul_assoc] at h
  simpa only [Nat.cast_mul,Nat.cast_pow] using h

def supply (t β : ℝ) := (t^3/4)*β/3000

def Round (N t d σ β : ℝ) : Prop :=
  StageParams N t d σ (t^3/4) (supply t β)
    (N^(-(1:ℝ)/10000)) (600*N^(-(1:ℝ)/10000)/(t^3/4))

theorem strong_gap (ht : 0 < t) (hβ : 0 < β) : 600*supply t β/(t^3/4) < β/4 := by
  rw [show 600*supply t β/(t^3/4) = β/5 by unfold supply; field_simp; norm_num]
  linarith

theorem Progress.advance [Fintype α] [DecidableEq α]
    {U W : Finset α} {V : ℕ → Finset α}
    (hp : Progress F σ (supply t β) n E) (hk : 0 < F.d)
    (hsym : Balanced E) (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1/Y) (kernel Y F.P E) U W V t d σ β) (hβ : 0 < β)
    (hmaj : Majorant (1/Y) C (spectralError F.N) (kernel Y F.P E))
    (hσ : C*σ ≤ t/2) (hround : Round F.N t d σ β) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧
      countEdges E univ univ - countEdges G univ univ ≤ stageLoss F.N * (Y * F.N^2) ∧
      Progress F σ (supply t β) (n+1) G := by
  obtain ⟨m,H,hH,ψ,h1,h2,h3,hs,he⟩ := hp
  unfold Round at hround
  obtain ⟨G,hG,hb,hl,r,hr,ψ',hψ',he'⟩ := hs.single he hsym hpos hd hmaj hσ
    hround.small hround.large (strong_gap (hd.dpos.trans_le hd.small) hβ) hround.major
  exact ⟨G,hG,hb,hl.trans (mul_le_mul_of_nonneg_right hround.loss
    (mul_nonneg hpos.ypos.le (sq_nonneg _))),progress_lift hk hH h1 h2 h3 hs hr hψ' he'⟩

end
end Chowla.Lift
end

-- Chowla.Lift.Radius
/-! # Uniformity of the cluster radii and their packing costs -/

noncomputable section

namespace Chowla.Lift

open Filter Chowla.Clusters Chowla.Clusters.Frame
noncomputable section

/-- Purely numerical radii. They depend only on the degree. -/
def enlarge (k : ℕ) (C : ℝ) := 6 * (2:ℝ)^k * C

def coverRadius (k : ℕ) (C : ℝ) := enlarge k (enlarge k C)

def geometricRadius (k : ℕ) : ℕ → ℝ
  | 0 => enlarge k (1/10)
  | i+1 => coverRadius k (coverRadius k (geometricRadius k i))

theorem geometricRadius_eq {α : Type*} (F : Frame α) (i : ℕ) :
    F.radii (baseRadius F) i = geometricRadius F.d i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [radii_succ,ih]
    rfl

def coverCost (k : ℕ) :=
  let C := geometricRadius k 11
  let R := coverRadius k C
  4 * Clusters.width C * (Clusters.width (2*R))^2 * Clusters.width R

def moveCost (k : ℕ) := 2 * moveConst (coverRadius k (geometricRadius k 11))

def separationCost (k : ℕ) :=
  6 * ((2:ℝ)^k)^2 * enlarge k (coverRadius k (geometricRadius k 11))

/-- All three fixed constants are absorbed by a threshold independent of the
location set, the dyadic interval and the chosen frequencies. -/
theorem eventually_sized {k : ℕ} (hk : 0 < k) :
    ∀ᶠ L : ℝ in atTop, ∀ {α : Type*} (F : Frame α), F.d = k → L ≤ F.Q → L ≤ F.N →
      F.Q^(3*F.d) ≤ F.H → ∀ σ θ, F.weak ≤ σ → F.weak ≤ θ → θ ≤ 1 → Sized F σ θ := by
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (separationCost k),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/10000)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually
      (eventually_ge_atTop (coverCost k : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually
      (eventually_ge_atTop (moveCost k : ℝ))] with L hl hq hbig hc hm
  intro α F hd hQ hN hH σ θ hσ hθ hu
  subst k
  have hL := zero_le_one.trans hl
  have hn := hl.trans hN
  have hr := Real.rpow_le_rpow hL hN (by norm_num : (0:ℝ) ≤ 9/10)
  have h1 : (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N^((9:ℝ)/10) := by
    rw [geometricRadius_eq]
    exact hc.trans hr
  have h2 : 2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) ≤ F.N^((9:ℝ)/10) := by
    rw [geometricRadius_eq]
    have hm' : (moveCost F.d : ℝ) ≤ F.N^((9:ℝ)/10) := hm.trans hr
    unfold moveCost at hm'
    push_cast at hm'
    exact hm'
  refine ⟨F.ready_of_height (F.le_grow (by norm_num)) hn ?_ hH ?_
    (h1.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))) hσ hθ hu,h1,h2⟩
  · exact hbig.trans (Real.rpow_le_rpow hL hN (by norm_num : (0:ℝ) ≤ 3/10000))
  rw [geometricRadius_eq]
  exact (hq.trans_le hQ).trans_le (by
    simpa only [pow_one] using pow_le_pow_right₀ F.hQ (show 1 ≤ F.d from hk))

end
end Chowla.Lift
end

-- Chowla.Lift.Scale
/-! # Numerical scales for the terminal walks -/

noncomputable section

namespace Chowla.Lift

open Finset
noncomputable section

/-- The dyadic prime count enters via these inequalities only. -/
structure Scale (Y Q : ℝ) (N : ℕ) : Prop where
  large : 16 ≤ Real.log Y
  lower : Real.log Y ^ 44 ≤ Q
  upper : Q ≤ Y
  many : Real.log Y ^ 16 ≤ (N : ℝ)
  size : (N : ℝ) ≤ Y
  prime_bound : 2 * Q ≤ (N : ℝ)^2
  count : (N : ℝ) ≤ 3*Q

variable {Y Q t : ℝ} {N k : ℕ}

def length (Y : ℝ) (N : ℕ) : ℕ := ⌈2 * Real.log Y / Real.log N⌉₊

def rounds (Y : ℝ) := ⌈Real.log Y ^ 10⌉₊

def exponent (k : ℕ) := 12 * k

theorem half_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  rw [show (1:ℝ)/2 = 1 - 2⁻¹ by norm_num]
  exact Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)

namespace Scale

theorem log_one (h : Scale Y Q N) : 1 ≤ Real.log Y := by linarith [h.large]

theorem log_q (h : Scale Y Q N) : Real.log Y ≤ Q := by
  exact (show Real.log Y ≤ Real.log Y ^ 44 by
    simpa only [pow_one] using pow_le_pow_right₀ h.log_one (show 1 ≤ 44 by decide)).trans h.lower

theorem log_n (h : Scale Y Q N) : Real.log Y ≤ (N : ℝ) := by
  exact (show Real.log Y ≤ Real.log Y ^ 16 by
    simpa only [pow_one] using pow_le_pow_right₀ h.log_one (show 1 ≤ 16 by decide)).trans h.many

theorem y16 (h : Scale Y Q N) : 16 ≤ Y := (h.large.trans h.log_q).trans h.upper

theorem q16 (h : Scale Y Q N) : 16 ≤ Q := h.large.trans h.log_q

theorem n16 (h : Scale Y Q N) : 16 ≤ (N : ℝ) := h.large.trans h.log_n

theorem ypos (h : Scale Y Q N) : 0 < Y := by linarith [h.y16]

theorem qpos (h : Scale Y Q N) : 0 < Q := by linarith [h.q16]

theorem npos (h : Scale Y Q N) : (0:ℝ) < N := by linarith [h.n16]

theorem logN (h : Scale Y Q N) : (1:ℝ)/2 ≤ Real.log N :=
  half_log_two.trans (Real.log_le_log (by norm_num) (by linarith [h.n16]))

theorem logQ (h : Scale Y Q N) : (1:ℝ)/2 ≤ Real.log Q :=
  half_log_two.trans (Real.log_le_log (by norm_num) (by linarith [h.q16]))

theorem len (h : Scale Y Q N) : (length Y N : ℝ) ≤ 5 * Real.log Y := by
  have hn : 0 < Real.log N := by linarith [h.logN]
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log Y / Real.log N)).le.trans
  have hq : 2 * Real.log Y / Real.log N ≤ 4 * Real.log Y := by
    rw [div_le_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left h.logN hy]
  linarith [h.large]

theorem length_lo (h : Scale Y Q N) : Y^2 ≤ (N : ℝ)^(length Y N) := by
  have hY := h.ypos
  have hN := h.npos
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  exact (div_le_iff₀ (by linarith [h.logN] : 0 < Real.log N)).mp (Nat.le_ceil _)

theorem length_hi (h : Scale Y Q N) : (N : ℝ)^(length Y N) ≤ Y^3 := by
  have hY := h.ypos
  have hN := h.npos
  have hn : 0 < Real.log N := by linarith [h.logN]
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  apply (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log Y / Real.log N)).le hn.le).trans
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  linarith [Real.log_le_log hN h.size]

theorem power_bound (h : Scale Y Q N) (k : ℕ) :
    (((2*Q)^k)^(length Y N))^2 ≤ Y^(exponent k) := by
  have hQ := h.qpos
  have hN := h.npos
  calc
    _ ≤ ((((N:ℝ)^2)^k)^(length Y N))^2 := by gcongr; exact h.prime_bound
    _ = ((N:ℝ)^(length Y N))^(4*k) := by
      simp only [← pow_mul]
      congr 1
      ring
    _ ≤ (Y^3)^(4*k) := pow_le_pow_left₀ (by positivity) h.length_hi _
    _ = _ := by rw [← pow_mul,exponent]; congr 1; ring

theorem walk_size (h : Scale Y Q N) (v : ℕ) (hv : (v:ℝ) ≤ 2*Y) :
    v < N ^ length Y N := by
  have hlt : (v:ℝ) < (N:ℝ) ^ length Y N := hv.trans_lt
    ((by nlinarith [h.y16] : 2*Y < Y^2).trans_le h.length_lo)
  exact_mod_cast hlt

theorem reserve (h : Scale Y Q N) (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) :
    Real.log Y ^ 4 ≤ t * N := by
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have hn := h.npos
  have h1 := Real.rpow_le_rpow (pow_nonneg hy 16) h.many (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul hy, show ((16:ℕ):ℝ)*(1/4) = (4:ℕ) by norm_num,
    Real.rpow_natCast] at h1
  apply h1.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hn.le)
  rw [← Real.rpow_add_one hn.ne']
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.n16]) (by norm_num)

theorem degree (h : Scale Y Q N) (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t)
    {v : ℕ} (hv : t * (N : ℝ)^2 ≤ v) : capacity (length Y N) N ≤ v := by
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have h1 : (length Y N : ℝ)+1 ≤ 6 * Real.log Y := by linarith [h.len,h.large]
  have h2 : ((length Y N : ℝ)+1)^2 + (length Y N + (length Y N : ℝ) + 1) ≤
      72 * (Real.log Y)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2,
      mul_le_mul_of_nonneg_left h.log_one hy, h.len, h.log_one]
  have h3 : 72 * (Real.log Y)^2 ≤ (Real.log Y)^4 := by
    have hh : 72 ≤ (Real.log Y)^2 := by nlinarith [h.large]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_of_eq (by ring))
  have hle : (capacity (length Y N) N : ℝ) ≤ v := by
    unfold capacity
    push_cast
    apply (mul_le_mul_of_nonneg_right (h2.trans (h3.trans (h.reserve ht))) h.npos.le).trans
    rwa [mul_assoc,← sq]
  exact_mod_cast hle

theorem factors (h : Scale Y Q N) (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t)
    (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (b : ℕ) (hb : 0 < b) (hb' : (b:ℝ) ≤ Y^(exponent k)) :
    2 * (b.primeFactors.card : ℝ) ≤ (t/4) * N := by
  have hlo : (2:ℝ)^b.primeFactors.card ≤ (b:ℝ) := by exact_mod_cast few_factors hb
  have hle := Real.log_le_log (by positivity) (hlo.trans hb')
  rw [Real.log_pow,Real.log_pow] at hle
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have h2 : Real.log Y^2 ≤ Real.log Y^4 :=
    pow_le_pow_right₀ h.log_one (show 2 ≤ 4 by decide)
  linarith only [h2,h.reserve ht,hle,mul_le_mul_of_nonneg_left half_log_two
    (Nat.cast_nonneg b.primeFactors.card),mul_le_mul_of_nonneg_right hk hy]

end Scale
end
end Chowla.Lift
end

-- Chowla.Lift.Height
/-! # Separation of rational and residual equations at the final height -/

noncomputable section

namespace Chowla.Lift

noncomputable section
namespace Scale

variable {Y Q H : ℝ} {N k m : ℕ}

/-- A polynomial bound for every single prime power. -/
theorem prime_power (h : Scale Y Q N) (k : ℕ) : (2*Q)^k ≤ Y^(exponent k) := by
  have hQ := h.qpos
  have hY := h.ypos
  have h1 : 2 * Q ≤ Y^2 := h.prime_bound.trans (pow_le_pow_left₀ h.npos.le h.size 2)
  apply (pow_le_pow_left₀ (by positivity) h1 k).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith [h.y16]) (by unfold exponent; omega)

/-- Rounding up the number of lifts gives more than enough precision. -/
theorem multiplier (h : Scale Y Q N) (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (hm : Q^(rounds Y) ≤ (m : ℝ)) : Y^(4 * exponent k + 2) ≤ (m : ℝ) := by
  have hQ := h.qpos
  have hY := h.ypos
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  apply le_trans _ hm
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have hin : Real.log Y^2 ≤ (rounds Y : ℝ) :=
    (pow_le_pow_right₀ h.log_one (show 2 ≤ 10 by decide)).trans (Nat.le_ceil _)
  have he : 4 * (exponent k : ℝ) + 2 ≤ Real.log Y / 2 := by linarith [h.large]
  linarith only [hin,mul_le_mul_of_nonneg_right he hy,
    mul_le_mul_of_nonneg_left h.logQ (Nat.cast_nonneg (rounds Y))]

theorem small_error (h : Scale Y Q N) (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (hm : Q^(rounds Y) ≤ (m : ℝ)) (hH : 1 ≤ H) :
    let R := Y^(exponent k)
    let ε := 1 / (10 * ((m:ℝ) * H))
    R^2 * (ε + 2 * (2*Q)^k * (2 * length Y N * R * ε)) < 1 := by
  let R := Y^(exponent k)
  have hQ := h.qpos
  have hY := h.ypos
  have hm' := (pow_pos hQ (rounds Y)).trans_le hm
  have hH' := zero_lt_one.trans_le hH
  have hR : 1 ≤ R := one_le_pow₀ (by linarith [h.y16])
  have hR' := zero_lt_one.trans_le hR
  have hl : (length Y N : ℝ) ≤ 5 * Y :=
    h.len.trans (mul_le_mul_of_nonneg_left (h.log_q.trans h.upper) (by norm_num))
  have hmR : R^4 * Y^2 ≤ (m : ℝ) * H := by
    apply le_trans _ (le_mul_of_one_le_right hm'.le hH)
    unfold R
    rw [← pow_mul, ← pow_add, Nat.mul_comm (exponent k)]
    exact h.multiplier hk hm
  have hsmall : R^2 + 4*(2*Q)^k * length Y N * R^3 < 10 * ((m:ℝ)*H) := by
    calc
      _ ≤ R^4 + 4 * R * (5 * Y) * R^3 := by
        apply add_le_add (pow_le_pow_right₀ hR (by decide))
        have hp : (2*Q)^k ≤ R := h.prime_power k
        gcongr
      _ = (1 + 20*Y) * R^4 := by ring
      _ < (10 * Y^2) * R^4 :=
        mul_lt_mul_of_pos_right (by nlinarith [h.y16]) (by positivity)
      _ = 10 * (R^4 * Y^2) := by ring
      _ ≤ _ := by gcongr
  change R^2 * (1 / (10 * ((m:ℝ) * H)) + 2 * (2*Q)^k *
    (2 * length Y N * R * (1 / (10 * ((m:ℝ) * H))))) < 1
  field_simp
  linarith only [hsmall]

end Scale
end
end Chowla.Lift
end

-- Chowla.Lift.PrimeScale
/-! # Uniform dyadic scales from the prime number estimates -/

noncomputable section

namespace Chowla.Lift

open Filter Finset ErdosGRH Chowla.PrimeTwist
noncomputable section

theorem eventually_scale (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      Scale Y Q (dyadicPrimes Q).card := by
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀)] with Y hy hy'
  intro Q hq hu
  have hl : 1 ≤ Real.log Y := by linarith
  have hLQ : Real.log Y ≤ Q := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hl (show 1 ≤ 1000000 by decide)).trans hq
  have hQ : 2 ≤ Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQY : Q ≤ Y := by
    simpa only [pow_one] using (pow_le_pow_right₀ hQ1 (show 1 ≤ 3 by decide)).trans hu
  have hp := hQ₀ Q (hy'.trans hLQ)
  have hN := Paths.scale_card_lower (by linarith : 8 ≤ Real.log Y) hq hQY hp
  refine ⟨hy,(pow_le_pow_right₀ hl (show 44 ≤ 1000000 by decide)).trans hq,hQY,
    (pow_le_pow_right₀ hl (show 16 ≤ 440000 by decide)).trans hN,Paths.dyadic_upper hQ hu,?_,?_⟩
  · have hle : 16 * Real.log Q ≤ ((dyadicPrimes Q).card : ℝ) := by
      calc
        _ ≤ Real.log Y * Real.log Y :=
          mul_le_mul hy (Real.log_le_log (by linarith) hQY) (Real.log_nonneg hQ1)
            (zero_le_one.trans hl)
        _ ≤ _ := by
          rw [← sq]
          exact (pow_le_pow_right₀ hl (show 2 ≤ 440000 by decide)).trans hN
    have hq' := (div_le_iff₀ (Real.log_pos (by linarith : 1 < Q))).mp hp
    linarith only [hq',mul_le_mul_of_nonneg_left hle
      (Nat.cast_nonneg (α := ℝ) (dyadicPrimes Q).card)]
  have hcard : (dyadicPrimes Q).card ≤ ⌈2*Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  exact (Nat.cast_le.mpr hcard).trans
    ((Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*Q)).le.trans (by linarith))

/-- Apply a large-N assertion uniformly over every admissible dyadic interval. -/
theorem eventually_counts (hGRH : DirichletLNonvanishingRightOfHalf)
    {A : ℝ → Prop} (ha : ∀ᶠ N : ℝ in atTop, A N) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      A (dyadicPrimes Q).card := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp ha
  filter_upwards [eventually_scale hGRH, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop n)] with Y hs hy
  exact fun Q hQ hu => hn _ (hy.trans (hs Q hQ hu).log_n)

end
end Chowla.Lift
end

-- Chowla.Lift.Expansion
/-! # The two mixing inputs on the terminal lifted graph -/

noncomputable section

namespace Chowla.Lift

open Finset Filter ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
noncomputable section

variable {α : Type*} {E : Edges α} {P : Finset ℕ}
  {Y Q D : ℝ} {X : α → ℝ} {d : ℕ}

def residueError (N : ℕ) : ℝ := discrepancyConst * 2 * (N : ℝ)^(-(2:ℝ)/3)

def residueCost (d : ℕ) : ℝ := 2 * arithmeticConst * rootLoss d

def locationError (D : ℝ) (N : ℕ) : ℝ :=
  2 * (discrepancyConst * (4 * (2 * D + 1) + 1) * (N : ℝ)^(-(2:ℝ)/3))

def locationCost : ℝ := 4 * arithmeticConst

theorem residueCost_pos (hd : 0 < d) : 0 < residueCost d := by
  have := arithmeticConst_pos
  unfold residueCost rootLoss
  positivity

theorem locationCost_pos : 0 < locationCost :=
  mul_pos (by norm_num) arithmeticConst_pos

theorem Positions.configuration (h : Positions E X P Y Q) (S : Finset α) :
    Configuration S X Y 2 := by
  refine ⟨?_,h.unit_bound S⟩
  intro x _
  constructor <;> linarith [(h.scale x).1,(h.scale x).2,h.hY]

theorem Positions.located (h : Positions E X (dyadicPrimes Q) Y Q)
    (S : Finset α) (F : Edges α) (hF : ∀ x ∈ S, ∀ y ∈ S, F x y ⊆ E x y) :
    Located S S F X X Q 1 := by
  intro x hx y hy p q hpq
  have h' := hF x hx y hy hpq
  exact ⟨(h.labels h').1,(h.labels h').2,(h.loc h').trans (by linarith [h.hQ])⟩

def reverse (E : Edges α) : Edges α := fun x y => (E x y).image Prod.swap

@[simp] theorem mem_reverse {x y : α} {p q : ℕ} :
    (p,q) ∈ reverse E x y ↔ (q,p) ∈ E x y := by
  simp [reverse, Prod.ext_iff, and_comm]

theorem reverse_card (E : Edges α) (x y : α) : (reverse E x y).card = (E x y).card :=
  card_image_of_injective _ Prod.swap_injective

theorem eventually_twisted (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      0 < (dyadicPrimes Q).card → ∀ {α : Type*} (E : Edges α) (X : α → ℝ),
      Positions E X (dyadicPrimes Q) Y Q → ∀ (V : Finset α) (d : ℕ), 0 < d →
      TwistedMix E V (dyadicPrimes Q) d (Y ^ C)
        (residueError (dyadicPrimes Q).card) (residueCost d) := by
  filter_upwards [eventually_self_mixing hGRH C hC] with Y hmix
  intro Q hQ hQY hN α E X h V d hd b hb hR S _ f F hf hF
  let : NeZero b := ⟨hb.ne'⟩
  have hc : Compatible S S F f f d := by
    intro i hi j hj p q hpq
    obtain ⟨_,hp,hq,he⟩ := hF i hi j hj hpq
    exact ⟨(ZMod.isUnit_iff_coprime _ _).mpr hp,(ZMod.isUnit_iff_coprime _ _).mpr hq,he⟩
  have hl := h.located S F (by
    rintro x hx y hy ⟨p,q⟩ hpq
    exact (hF _ hx _ hy hpq).1)
  have H := hmix Q 1 2 hQ hQY (inv_le_one_of_one_le₀ h.hY) le_rfl b hR d hd S X f F
    (h.configuration S) hf hl hc
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((dyadicPrimes Q).card:ℝ)^2)).mp
  apply H.trans
  unfold residueError residueCost
  have hY := h.ypos
  have hroot : 0 ≤ rootLoss d := by unfold rootLoss; positivity
  have ha := arithmeticConst_pos
  calc
    _ ≤ discrepancyConst * 2 * ((dyadicPrimes Q).card : ℝ)^(-(2:ℝ)/3) * S.card +
        arithmeticConst * (rootLoss d / Real.sqrt b) * (1 * (2*Y) * S.card / Y) := by
      gcongr
      exact h.card_bound S
    _ = _ := by field_simp

theorem eventually_spatial (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      0 < (dyadicPrimes Q).card → ∀ {α : Type*} (E : Edges α) (X : α → ℝ),
      Positions E X (dyadicPrimes Q) Y Q → ∀ (V : Finset α) (D : ℝ), 0 ≤ D →
      SpatialMix E V X (dyadicPrimes Q) Y Q D
        (locationError D (dyadicPrimes Q).card) locationCost := by
  filter_upwards [eventually_location_self hGRH] with Y hmix
  intro Q hQ hQY hN α E X h V D hD S _ v s hs hs' hv hloc
  let M := 4 * (2 * D + 1) + 1
  have hc : Configuration S v Y M :=
    ⟨fun x hx => ⟨(hv x hx).1,(hv x hx).2.1⟩,
      h.inverse_unit_bound S hD (fun x hx => (hv x hx).2.2)⟩
  have hl : Located S S (reverse E) v v Q s := by
    intro i hi j hj p q hpq
    have he := mem_reverse.mp hpq
    exact ⟨(h.labels he).2,(h.labels he).1,hloc i hi j hj he⟩
  have H := hmix Q s M hQ hQY hs hs' S v (reverse E) hc hl
  simp only [reverse_card] at H
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((dyadicPrimes Q).card:ℝ)^2)).mp
  apply H.trans
  have hY := h.ypos
  have hs0 := (inv_pos.mpr hY).trans_le hs
  have hM : 0 < M := by unfold M; positivity
  have ha := arithmeticConst_pos
  have hd := discrepancyConst_pos
  calc
    _ ≤ discrepancyConst * M * ((dyadicPrimes Q).card : ℝ)^(-(2:ℝ)/3) * (2*Y) +
        arithmeticConst * (s * (2*Y) * (2*Y) / Y) := by
      gcongr <;> exact h.card_bound S
    _ = _ := by unfold locationError locationCost M; field_simp; ring

end
end Chowla.Lift
end

-- Chowla.Lift.PolyStatement
/-! # Polynomial phase comparison and the logarithmic conclusion -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter Chowla.PrimeTwist

variable {α : Type*}

/-- Edge polynomial before translation to the common integral center. -/
def edge (f : α → ℝ[X]) (x y : α) (p q : ℕ) : ℝ[X] :=
  (f x).comp (C (q:ℝ) * X) - (f y).comp (C (p:ℝ) * X)

/-- On each prescribed edge, one integral center works simultaneously
for all coefficients of positive order. -/
def Compatible (E : Edges α) (x : α → ℝ) (f : α → ℝ[X]) (k b : ℕ) (Q h L : ℝ) : Prop :=
  ∀ ⦃a b' p q⦄, (p,q) ∈ E a b' → ∃ m : ℤ, |(m:ℝ) - h*x a / q| ≤ h / Q ∧
    ∀ i : ℕ, 0 < i → i ≤ k →
      Near ((b:ℝ) * (taylor (m:ℝ) (edge f a b' p q)).coeff i) (L*(Q/h)^i)

def integerPart (R : ℤ[X]) : ℝ[X] := R.map (Int.castRingHom ℝ)

/-- One local decomposition, with an explicit Lipschitz bound. -/
def Local (p : ℝ[X]) (k b : ℕ) (z h T M : ℝ) : Prop :=
  ∃ (c : ℝ) (R : ℤ[X]) (F : ℝ → ℝ), R.natDegree ≤ k ∧
    (∀ t : ℝ, |t-z| ≤ h → p.eval t = c + (integerPart R).eval t / b +
      T * Real.log (t/z) + F t ∧ |F t| ≤ M) ∧
    ∀ u v : ℝ, |u-z| ≤ h → |v-z| ≤ h → |F v - F u| ≤ M * |v-u| / h

/-- The form with Lipschitz control on the original interval. -/
def LipschitzConclusion [Fintype α] (E : Edges α) (x : α → ℝ) (f : α → ℝ[X])
    (P : Finset ℕ) (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card:ℝ)^2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b:ℝ) ≤ M ∧ |T| ≤ M * L * Y^(k+1) ∧
    ∀ a ∈ S, Local (f a) k b (h*x a) h T (M*L)

/-- Uniform over vertex sets, intervals, edge subcollections and polynomials. -/
def LipschitzTheorem (k D : ℕ) : Prop :=
  ∃ (A : ℝ) (L : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q^5 * E₀ ≤ h →
        (P.card : ℝ)^(-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ 1/δ^D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        LipschitzConclusion E x f P k Y h E₀ (A/δ^L)

end Poly
end
end Chowla.Lift
end
