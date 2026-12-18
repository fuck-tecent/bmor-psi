import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GeneralPosition

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 把整数环上点的消失条件写成格表达式，估计相对维数和系数大小。 通过整本原元作限制标量，以判别式控制坐标和特征多项式的大小。 -/

/- P.M09190 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial NumberField modularCard

abbrev ArithAllDegreesFormCarrier_2 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev ArithAllDegreesFormCarrier_3 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def elimAux_25 (z : ι → R) (U V : Fin s → R) : ArithAllDegreesFormCarrier_2 ι s → R := Sum.elim z (Sum.elim U V)

def mvPolyAux_129 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : ArithAllDegreesFormCarrier_3 κ s →
    MvPolynomial (ArithAllDegreesFormCarrier_2 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def inrInl_11 (u : ℕ → ι) (s : ℕ) : ℕ → ArithAllDegreesFormCarrier_2 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def elimAux_28 (τ : ι → ℝ) : ArithAllDegreesFormCarrier_2 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def arithmeticAllDegreesForm_12 (k : ℕ) : ℕ := 8 * k ^ 2

def finrankExp_3 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)

def InfinitePlaceFinrankExpCond {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, finrankExp_3 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * finrankExp_3 F * c

def renameElimInr (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    psIdl K (fun _ : ι => n) →ₐ[K] psIdl K (fun _ : ι' => n) :=
  rename fun v : inrE (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : inrE (fun _ : ι' => n))

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard

def NumFieldFractionalIdealCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F)
      (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExp_3 F * N w ≤ w u ∧ w u ≤ 3 * finrankExp_3 F * N w

def NumFieldExpCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ InfinitePlaceFinrankExpCond (u * v) (Real.exp (logNorm u))

def NumFieldHouseCond_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ finrankExp_3 F * c →
      InfinitePlaceFinrankExpCond x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * finrankExp_3 F * c ∧
    Real.log (finrankExp_3 F * c) ≤ logNorm x ∧ logNorm x ≤ Real.log (3 * finrankExp_3 F * c)

def NumFieldHouseCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm u ≤ logNorm U ∧
    varLocalHeight U ≤ varLocalHeight u + Real.log (9 * finrankExp_3 F) ∧ varLocalHeight V ≤ varLocalHeight u + Real.log (9 * finrankExp_3 F) ∧
    varLocalHeight M ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ logNorm M ≤ Real.log (9 * finrankExp_3 F ^ 2)

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial

def PrimeCond_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : psIdl K (fun _ : ν => n) →ₐ[K] psIdl K (fun _ : ν' => n)) (r : Pt p κ (psIdl K fun _ : ν => n))
    (r' : Pt p κ' (psIdl K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → psIdl K fun _ : ν => n) (U' : ℕ → φ → psIdl K fun _ : ν' => n),
    (smDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ smDep p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (smDep p (fun _ : ν => n) K 1 k ⊓ smDep p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      smDep p (fun _ : ν' => n) K 1 k' ⊓ smDep p (fun _ : ν' => n) K τ' (γ' j)) →
    (sm15 p K n k r).map ψ.toLinearMap ≤ sm15 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (smDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ sm15 p K n k' r') * smDep p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def PrimeSubmodDepCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
      (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (smDep p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤
        smDep p (fun _ : ι' => n) K ω' (c * γ) ∧
    (smDep3 p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤
        smDep3 p (fun _ : ι' => n) K ω' (c * γ)

def PrimeCond_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S]
      (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : Pt p ι' S) (G : psIdl K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (renameElimInr K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def PrimeGrpOverCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    renameElimInr K n f (grpOver p (fun _ : ι => n) K (X l)) = grpOver p (fun _ : ι' => n) K (X (f l))

def PrimeMvPolyCond_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (WittVectorSubfieldCarrier p)),
    eval₂ (WittVector.map C) (aevalId p (fun _ : ι' => n) (ResGeo.PFC p)) (rename f P) =
      WittVector.map (renameElimInr (ResGeo.PFC p) n f).toRingHom
        (eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) P)

def PrimeWittVectorCond_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι')
      (e : κ → κ')
    (r : Pt p κ (psIdl K fun _ : ι => n)) (r' : Pt p κ' (psIdl K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i)) →
    (sm15 p K n k r).map (renameElimInr K n f).toLinearMap ≤ sm15 p K n k' r'

def PrimeSubfieldCond_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ)
      (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ν => n)) (i : κ)
    (m : WittVectorSubfieldCarrier p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (aevalId p (fun _ : ν => n) (ResGeo.PFC p))
        (C m * X a - X b * X c) →
    Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ν => n) (ResGeo.PFC p) (X a) ^ g} *
        smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 k ≤
      (Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ν => n) (ResGeo.PFC p) (X b) ^ g} ⊔
        sm15 p (ResGeo.PFC p) n k' r) * smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 k'

/-- 规定维特向量所需满足的全称条件。 -/
def PrimeMvPolyCond_20 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → WittVectorSubfieldCarrier p)
      (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → WittVectorSubfieldCarrier p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    SubmodSubfieldSubfieldCond p n s k' (elimAux_25 z U V) (mvPolyAux_129 ρ u m) (inrInl_11 u s) g (elimAux_28 τ)
        (fun j => γ j / 2) →
    SubmodSubfieldSubfieldCond p n s k z ρ u g τ γ

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard

def NumFieldLogCond_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * finrankExp_3 F) ≤ J / 4 →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, varLocalHeight (U j) ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧
      varLocalHeight (V j) ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F)) →
    ∀ l, varLocalHeight (elimAux_25 z U V l) ≤ elimAux_28 τ l * (2 * J) ∧ elimAux_28 τ l ≤ 1 / 4

def NumFieldMvPolyCond_57 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, TotalDegreeCoeffCond k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * varLocalHeight (m j) ≤ 2 * J) →
    ∀ i, TotalDegreeCoeffCond (arithmeticAllDegreesForm_12 k) Q' (2 * J) (mvPolyAux_129 ρ u m i) ∧ eval (elimAux_25 z U V) (mvPolyAux_129 ρ u m i) = 0

/-- 规定共轭绝对值所需满足的全称条件。 -/
def NumFieldLogCond_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      logNorm (z (u j)) ≤ logNorm (U j) ∧ logNorm (m j) ≤ Real.log (9 * finrankExp_3 F ^ 2)) →
    (∀ j < s, g j ≤ arithmeticAllDegreesForm_12 k ∧
      (∀ φ : F →+* ℂ, house ((elimAux_25 z U V (inrInl_11 u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((elimAux_25 z U V (inrInl_11 u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (arithmeticAllDegreesForm_12 k : ℝ) ≤
          g j * (logNorm (elimAux_25 z U V (inrInl_11 u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ logNorm (M * ∏ j, m j) ≤ (arithmeticAllDegreesForm_12 k : ℝ) * (2 * J)

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF NumberField modularCard

namespace MemSpanSingletonSpanSingletonEqTheory

lemma valuePos_53 (F : Type) [Field F] [NumberField F] : 0 < finrankExp_3 F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold finrankExp_3
  positivity

lemma fractionalIdealLeInfinitePlace {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logNorm u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, logNorm, mul_div_cancel₀ _ hd.ne', intHt,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end MemSpanSingletonSpanSingletonEqTheory

/-- 在给定条件下推出 NumFieldExpCond_5。 -/
theorem fractionalIdealSpanSingleton : ∀ (_ : NumFieldFractionalIdealCond_5), NumFieldExpCond_5 := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F))
      (fun _ => Real.exp (logNorm u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _)
        (MemSpanSingletonSpanSingletonEqTheory.fractionalIdealLeInfinitePlace u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (MemSpanSingletonSpanSingletonEqTheory.valuePos_53 F) (Real.exp_pos _)))

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open NumberField

private lemma houseLeB {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma normInfinitePlace {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma finrankLeNorm_4 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ)
    (hc : 1 ≤ finrankExp_3 F * c)
    (hx : InfinitePlaceFinrankExpCond x c) :
    (finrankExp_3 F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * finrankExp_3 F * c) ^ Module.finrank ℚ F := by
  rw [normInfinitePlace, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

/-- 逐步推得条件 NumFieldHouseCond_6。 -/
theorem hconjInfinitePlace : NumFieldHouseCond_6 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * finrankExp_3 F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * finrankExp_3 F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have logMax_18 : house (x : F) ≤ 3 * finrankExp_3 F * c := houseLeB _ hB hconj
  obtain ⟨hlo, hhi⟩ := finrankLeNorm_4 x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have hlpAux : Arithmetic.intHt (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [Arithmetic.intHt, max_eq_right hN1]
  refine ⟨fun φ => ?_, logMax_18, ?_, ?_⟩
  · refine logMax_18.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [Arithmetic.AllDegreesForm.logNorm, hlpAux, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [Arithmetic.AllDegreesForm.logNorm, hlpAux, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open NumberField Module
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

namespace IdealSheafHeights

theorem logEq_44 (F : Type) [Field F] [NumberField F] :
    Real.log (finrankExp_3 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp_3
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem valuePos_53 (F : Type) [Field F] [NumberField F] : 0 < finrankExp_3 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp_3
  positivity

end IdealSheafHeights

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial

/-- 用归纳法证明条件 PrimeCond_18。 -/
theorem keyNull : PrimeCond_18 := by
  intro p _ K _ ν ν' κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup, Submodule.sup_mul,
          Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply]
        have hA := hU j hjs f
        have hS : Submodule.span K {U' j f} ⊔ sm15 p K n k' r' ≤
            Submodule.span K {U' j f} ⊔ sm15 p K n k' r' ⊔ null p K n k' r' τ' γ' U' j :=
                le_sup_left
        exact hA.trans (mul_le_mul' hS le_rfl)
      · exact (mul_le_mul' h0 hD).trans (mul_le_mul' (le_sup_right.trans le_sup_left) le_rfl)
      · exact (mul_le_mul' ih' hD).trans (mul_le_mul' le_sup_right le_rfl)
  exact key s le_rfl

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial

theorem aevalRename : PrimeCond_12 := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end
end

/- P.M33370 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF NumberField modularCard

namespace IdealBirationalCond

variable {F : Type} [Field F] [NumberField F]

theorem finrankFinrankPosLe_2 : 2 ≤ finrankExp_3 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ logRootDiscr F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hr
  unfold finrankExp_3
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem logNonneg_3 (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem normNeZero_2 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem normEqInfinitePlace {x : 𝓞 F} (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold intHt
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (normNeZero_2 hx)

theorem mulEqAdd_7 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm
  rw [normEqInfinitePlace (mul_ne_zero ha hb), normEqInfinitePlace ha, normEqInfinitePlace hb, ← add_div, map_mul,
      Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 hb)

theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem finrankFinrankPosLe (x : 𝓞 F) : logNorm x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm intHt varLocalHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem houseBoundByPlaces {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem logBound_21 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤
    Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem logEq_79 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end IdealBirationalCond

open IdealBirationalCond in
/-- 逐步推得条件 NumFieldHouseCond_5。 -/
theorem expOneLeExp (h₁ : NumFieldExpCond_5) (h₂ : NumFieldHouseCond_6) : NumFieldHouseCond_5 := by
  intro F _ _ u hu
  obtain ⟨v, hvAux, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v hvAux
  have hμ : 2 ≤ finrankExp_3 F := finrankFinrankPosLe_2
  have hcu : 1 ≤ Real.exp (logNorm u) := Real.one_le_exp (logNonneg_3 u)
  have hcvImpl : 1 ≤ Real.exp (logNorm v) := Real.one_le_exp (logNonneg_3 v)
  obtain ⟨hUbImpl, hMem_28, hLogEqBy_26, hArtinLSeriesEq_5⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, hValuePos_36, -, hFlipCondBound⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < finrankExp_3 F := by linarith
  have hOne14 : logNorm v ≤ Real.log (3 * finrankExp_3 F) := by
    have := hArtinLSeriesEq_5
    rw [mulEqAdd_7 hu hvAux, logEq_79 (by positivity)] at this
    linarith
  have hExpEqBy_62 : Real.exp (logNorm v) ≤ 3 * finrankExp_3 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * finrankExp_3 F)]
    exact Real.exp_le_exp.mpr hOne14
  have hPowEqPowSucc_5 : 3 * finrankExp_3 F * Real.exp (logNorm v) ≤ 9 * finrankExp_3 F ^ 2 := by nlinarith
  have diffExp : Real.log (3 * finrankExp_3 F) ≤ Real.log (9 * finrankExp_3 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero hvAux hV, hUbImpl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [logEq_79 hμ0] at hLogEqBy_26
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ finrankExp_3 F)
    linarith
  ·
    have h := logBound_21 (by nlinarith) hMem_28
    rw [logEq_79 (by positivity)] at h
    linarith [finrankFinrankPosLe u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hMulEqBy_8 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * finrankExp_3 F * m := by
      intro w
      have hIccMembership := (hU w).1
      have hInlEq_3 := (hM w).2
      have hwu : w (u : F) ≤ m := (houseBound w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at hIccMembership hInlEq_3
      rw [map_mul] at hIccMembership hInlEq_3
      have h1 : finrankExp_3 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : finrankExp_3 F * w (V : F) ≤ finrankExp_3 F * (9 * finrankExp_3 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := logBound_21 (by nlinarith) (houseBoundByPlaces hMulEqBy_8)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact logBound_21 (by nlinarith) (hValuePos_36.trans hPowEqPowSucc_5)
  · exact hFlipCondBound.trans (Real.log_le_log (by positivity) hPowEqPowSucc_5)

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial

private lemma finsupp5 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
    (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : inrE (fun _ : ι => n) → inrE (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : ProjH fun _ : ι => n) :
    idlEqP p ω' (a.mapDomain e) = c * idlEqP p ω a := by
  unfold idlEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [natBd, he, hω, nsmul_eq_mul]
  ring

private lemma bEqDom {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

/-- 由 p 推出 PrimeSubmodDepCond_2。 -/
theorem memRestrictSupportIffFinsupp : PrimeSubmodDepCond_2 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqDom _ G hd
    have h : idlEqP p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (finsupp5 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqDom _ G hd
    have h : γ ≤ idlEqP p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (finsupp5 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial

namespace RenameXCoeffMkTheory

theorem aevalEqEq_73 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ)
    (f : ι → ι')
    (l : ι) :
    renameElimInr K n f ((aevalId p (fun _ : ι => n) K l).coeff 0) =
        (aevalId p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end RenameXCoeffMkTheory

theorem grpOverAevalX : PrimeGrpOverCond := by
  intro p _ K _ ι ι' n f l
  rw [grpOver, grpOver, aeval_X, aeval_X, map_pow, RenameXCoeffMkTheory.aevalEqEq_73]

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial

namespace RenameCRenameXTheory

theorem wittEqEval2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    WittVector.map (renameElimInr K n f).toRingHom (aevalId p (fun _ : ι => n) K l) =
        aevalId p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk]
  split_ifs with h
  · simp only [renameElimInr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem wittVectorEq_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (renameElimInr K n f).toRingHom (WittVector.map (C : K →+* psIdl K fun _ : ι => n) a) =
      WittVector.map (C : K →+* psIdl K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, renameElimInr]

end RenameCRenameXTheory

/-- 用归纳法证明条件 PrimeMvPolyCond_11。 -/
theorem mvPolyInductionOn_2 : PrimeMvPolyCond_11 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, RenameCRenameXTheory.wittVectorEq_12]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, RenameCRenameXTheory.wittEqEval2]

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial

namespace PrimeWittVectorCond_16

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem sfE {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (ψ : S →ₐ[K] S')
    (r : Pt p κ S) (G : psIdl K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n)
        (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem subfieldEqWittVectorGt (h₂ : PrimeCond_12) (f : ι → ι') (e : κ → κ') (r : Pt p κ (psIdl K fun _ : ι => n))
    (r' : Pt p κ' (psIdl K fun _ : ι' => n))
    (hr : ∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i))
    (G : psIdl K fun _ : κ => n) :
    renameElimInr K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (renameElimInr K n e G) := by
  rw [h₂ p K (psIdl K fun _ : ι' => n) κ κ' n e r' G, sfE]
  have hreImpl : (fun i => r' (e i)) = fun i => WittVector.map (renameElimInr K n f).toRingHom (r i) := funext hr
  rw [hreImpl]

end PrimeWittVectorCond_16

open PrimeWittVectorCond_16 in
/-- 逐步推得条件 PrimeWittVectorCond_16。 -/
theorem zeroLeOneOneMul (h₁ : PrimeSubmodDepCond_2) (h₂ : PrimeCond_12) : PrimeWittVectorCond_16 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨logSc, hLe⟩ := hG
  refine ⟨renameElimInr K n e G, ⟨?_, ?_⟩, (subfieldEqWittVectorGt h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, logSc, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, hLe, rfl⟩
    rw [one_mul] at h
    have hmono : smDep p (fun _ : κ' => n) K 1 (k : ℝ) ≤ smDep p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold smDep
      exact restrictSupport_mono K fun a (ha : idlEqP p 1 a ≤ (k : ℝ)) =>
          ha.trans (by exact_mod_cast hk)
    exact hmono h

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial

namespace PrimeSubfieldCond_18

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem mulEq_641 {v : inrE dep} {k : ℕ} {a : ProjH dep} (ha : a ∈ ((X v ^ k : psIdl K dep)).support) :
    idlEqP p 1 a = k * natBd p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 γ) :
    Q ∈ smDep p dep K 1 γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

def bottomA {n : ℕ} (hn : 0 < n) (l : ι) : inrE fun _ : ι => n := ⟨(l, 0), hn⟩

theorem bottomEqOne {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * natBd p (bottomA hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [natBd, bottomA, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem tEq_17 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : ProjH fun _ : ι => n}
    (ha : a ∈ ((X (bottomA hn l) ^ (p ^ (n - 1) * t) : psIdl K fun _ : ι => n)).support) :
        idlEqP p 1 a = t := by
  rw [mulEq_641 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, bottomEqOne, mul_one]

theorem bottomMemSubmodDep {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (bottomA hn l) ^ p ^ (n - 1) : psIdl K fun _ : ι => n) ∈ smDep p (fun _ : ι => n) K 1 1 := by
  refine depIffSupp.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [tEq_17 hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem depEq_4 (hn : 0 < n) (l : ν) :
    grpOver p (fun _ : ν => n) (ResGeo.PFC p) (X l) = X (bottomA hn l) ^ p ^ (n - 1) := by
  simp [grpOver, aevalId, bottomA, hn]

theorem evalEqCoeff_8 (hn : 0 < n) (m : WittVectorSubfieldCarrier p) (a b c : ν) :
    (eval₂ (WittVector.map C) (aevalId p (fun _ : ν => n) (ResGeo.PFC p))
        (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (bottomA hn a) - X (bottomA hn b) * X (bottomA hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, aevalId, bottomA, hn]

theorem sfDep {γ : ℝ} (N : ℕ) {Q : psIdl (ResGeo.PFC p) fun _ : ν => n}
    (hQ : Q ∈ smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 γ) :
    (N : psIdl (ResGeo.PFC p) fun _ : ν => n) * Q ∈ smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeffMemSubfield (hn : 0 < n) (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ν => n)) (i : κ)
    {t k' : ℕ}
    (ht : 1 ≤ t) (mulEq_19 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ sm15 p
        (ResGeo.PFC p) n k' r := by
  rw [← pow_mul, sm15]
  refine ⟨X (bottomA hn i) ^ (p ^ (n - 1) * t),
      ⟨depIffSupp3.2 fun a ha => ?_, depIffSupp.2 fun a ha => ?_⟩, ?_⟩
  · rw [tEq_17 hn i t ha]; exact_mod_cast ht
  · rw [tEq_17 hn i t ha]; exact_mod_cast mulEq_19
  · change ev (ResGeo.PFC p) (fun _ : κ => n) r (X (bottomA hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end PrimeSubfieldCond_18

open PrimeSubfieldCond_18 in
/-- 用线性估计证明条件 PrimeSubfieldCond_18。 -/
theorem depEqCoeff : PrimeSubfieldCond_18 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [depEq_4 hn a, depEq_4 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (bottomA hn a) - X (bottomA hn b) * X
      (bottomA hn c) := by
    rw [hr, evalEqCoeff_8 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have isIntegralAux_184 : (r i).coeff 0 ^ p ^ (n - 1) =
      C (m.coeff 0 ^ p ^ (n - 1)) * X (bottomA hn a) ^ p ^ (n - 1) -
      X (bottomA hn b) ^ p ^ (n - 1) * X (bottomA hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (bottomA hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (bottomA hn b) ^ p ^ (n - 1) * X
          (bottomA hn c) ^ p ^ (n - 1)) := by
    rw [isIntegralAux_184, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have eqnCutSubIff : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := bottomMemSubmodDep (p := p) (K := ResGeo.PFC p) hn b
  have hc := bottomMemSubmodDep (p := p) (K := ResGeo.PFC p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | ht0Aux
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z :
        psIdl (ResGeo.PFC p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine depBound ?_ (mulDep (sfDep _ (powDep hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : psIdl (ResGeo.PFC p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right
        (coeffMemSubfield hn r i ht0Aux (k' := k') (by omega))) ?_
    refine depBound ?_ (mulDep (sfDep _ (powDep (mulDep hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub eqnCutSubIff] at this ⊢
    linarith
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end
end

/- P.M13015 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial

namespace UnivSupCond_2

theorem depBound (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end UnivSupCond_2

/-- 逐步推得条件 PrimeMvPolyCond_20。 -/
theorem subfieldInl (h₁ : PrimeCond_18) (h₂ : PrimeSubmodDepCond_2) (h₃ : PrimeWittVectorCond_16)
    (h₄ : PrimeSubfieldCond_18)
    (h₅ : PrimeCond_12) (h₆ : PrimeGrpOverCond) (h₇ : PrimeMvPolyCond_11) : PrimeMvPolyCond_20 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := renameElimInr (ResGeo.PFC p) n (Sum.inl : ι → ArithAllDegreesFormCarrier_2 ι s) with hψ
  have hkkImpl : k ≤ k' := by omega
  have hd : (smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k).map ψ.toLinearMap ≤
      smDep p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p) 1 k := by
    have := (h₂ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k).map ψ.toLinearMap ≤
      smDep p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p) 1 k' :=
    hd.trans (UnivSupCond_2.depBound p _ _ _ (by exact_mod_cast hkkImpl))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (aevalId p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p))
      (mvPolyAux_129 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) := fun i =>
    h₇ p ι (ArithAllDegreesFormCarrier_2 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) κ (ArithAllDegreesFormCarrier_3 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p))
        (mvPolyAux_129 ρ u m i))
    hkkImpl hr
  have hmapAux := h₁ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) κ (ArithAllDegreesFormCarrier_3 κ s) Unit n k k' s ψ _ _ τ
      (elimAux_28 τ) γ
    (fun j => γ j / 2) (fun j _ => grpOver p _ _ (X (u j)) ^ g j)
    (fun j _ => grpOver p _ _ (X (inrInl_11 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ submodSubfield_6 p n k' (mvPolyAux_129 ρ u m) (inrInl_11 u s) g (elimAux_28 τ)
        (fun j => γ j / 2) s :=
      hmapAux (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) n Sum.inl τ (elimAux_28 τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [elimAux_28]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (grpOver p _ _ (X (u j)) ^ g j) = grpOver p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : inrInl_11 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [inrInl_11, hj]
    rw [hb]
    refine h₄ p (ArithAllDegreesFormCarrier_2 ι s) (ArithAllDegreesFormCarrier_3 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mvPolyAux_129]

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard

private lemma xLeMul_3 {x t J L : ℝ} (hJA : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

/-- 逐步推得条件 NumFieldLogCond_12。 -/
theorem arithmeticAllDegreesForm_19 : NumFieldLogCond_12 := by
  intro F _ _ ι s J z u τ U V hJA hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change varLocalHeight (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change varLocalHeight (U j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJA hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change varLocalHeight (V j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJA hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard

namespace CharZeroH

variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, house]

theorem valueEqZero_589 : varLocalHeight (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [varLocalHeight, h]

theorem renameEqZero_3 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem renameInl_3 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (hJA : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : TotalDegreeCoeffCond k Q J P) :
    TotalDegreeCoeffCond (arithmeticAllDegreesForm_12 k) Q' (2 * J) (rename (Sum.inl : ι → ArithAllDegreesFormCarrier_2 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold arithmeticAllDegreesForm_12
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * varLocalHeight x ≤ J → (Q' : ℝ) * varLocalHeight x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * varLocalHeight x ≤ Q * varLocalHeight x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (valueNonneg_7 x)
      linarith
    rcases renameEqZero_3 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, valueEqZero_33]; linarith

/-- 分情况证明多元多项式的等式。 -/
theorem mvPolyEq_298 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have ec2 : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, ec2, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end CharZeroH

open CharZeroH in
/-- 逐步推得条件 NumFieldMvPolyCond_57。 -/
theorem renameInlMvPoly : NumFieldMvPolyCond_57 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ hJA hρ hm i
  rcases i with i | j
  · refine ⟨renameInl_3 hk hQ hJA (ρ i) (hρ i).1, ?_⟩
    simp only [mvPolyAux_129, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mvPolyAux_129, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold arithmeticAllDegreesForm_12; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold arithmeticAllDegreesForm_12; nlinarith
    · simp only [mvPolyAux_129, Sum.elim_inr]
      rcases mvPolyEq_298 (m j) (x := (Sum.inl (u j) : ArithAllDegreesFormCarrier_2 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, valueEqZero_589]; linarith
      · rw [h, valueEqZero_33]; linarith
    · simp [mvPolyAux_129, elimAux_25, (hm j).1]

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open NumberField

private theorem arithmeticBound (a b : ℤ) : Arithmetic.intHt (a * b) ≤ Arithmetic.intHt a + Arithmetic.intHt b := by
  unfold Arithmetic.intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem normFinrankBound_2 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    logNorm (x * y) ≤ logNorm x + logNorm y := by
  unfold logNorm
  rw [map_mul, ← add_div]
  gcongr
  exact arithmeticBound _ _

private theorem normFinrankBound_4 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : logNorm (∏ i ∈ t, f i) ≤ ∑ i ∈ t, logNorm (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [logNorm, Arithmetic.intHt]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (normFinrankBound_2 _ _).trans (add_le_add le_rfl ih)

private theorem powEq_391 (k : ℕ) : (arithmeticAllDegreesForm_12 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [arithmeticAllDegreesForm_12]

/-- 分情况证明条件 NumFieldLogCond_11。 -/
theorem mulNeZeroProdNeZeroIff_2 : NumFieldLogCond_11 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk hJA hL hXMemBound hM hMJ hm
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkAux : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, hCardLeG_3⟩ := hXMemBound j hj
    obtain ⟨-, hbal_2, diffExp, -⟩ := hm ⟨j, hj⟩
    have hptAux : elimAux_25 z U V (inrInl_11 u s j) = U ⟨j, hj⟩ := by simp [inrInl_11, hj, elimAux_25]
    rw [hptAux]
    refine ⟨?_, hbal_2, div_nonneg hγ zero_le_two, ?_⟩
    · unfold arithmeticAllDegreesForm_12
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (logNorm (U ⟨j, hj⟩) / J) := by
        refine hCardLeG_3.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (logNorm (U ⟨j, hj⟩) / (2 * J)) = g j * (logNorm (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [powEq_391, h3]
      linarith
  · have hsum : ∑ j, logNorm (m j) ≤ J := by
      calc ∑ j, logNorm (m j) ≤ ∑ _j : Fin s, Real.log (9 * finrankExp_3 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * finrankExp_3 F ^ 2) := by simp
        _ ≤ J := by
          by_cases hL0Aux : 0 ≤ Real.log (9 * finrankExp_3 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hL0Aux).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc logNorm (M * ∏ j, m j) ≤ logNorm M + ∑ j, logNorm (m j) :=
          (normFinrankBound_2 _ _).trans (add_le_add le_rfl (normFinrankBound_4 _ _))
      _ ≤ k * J + J := add_le_add hMJ hsum
      _ ≤ (arithmeticAllDegreesForm_12 k : ℝ) * (2 * J) := by
        rw [powEq_391]
        nlinarith [mul_nonneg (sub_nonneg.2 hk1Aux) hJA.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hk1Aux) (sub_nonneg.2 hk1Aux)) hJA.le]

end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

end

end
end

/- P.M37527 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace NormMulLeNormSumLeTheory
open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F]

theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem scaleRootsIffEval {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s,
    house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))

end NormMulLeNormSumLeTheory

end Arithmetic
end
end
end
