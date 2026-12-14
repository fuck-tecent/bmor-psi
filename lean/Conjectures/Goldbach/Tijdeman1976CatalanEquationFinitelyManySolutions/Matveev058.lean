import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev029
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev057

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Rebase -/
section
open Finset

namespace Matveev

variable {K : Type*} [Field K] {σ : K →+* ℂ} {ι : Type*} [Fintype ι] {α : ι → K} {ℓ : ι → ℂ}

lemma shift_eq_of_sub_mem {Λ : AddSubgroup (ι → ℝ)} {v₀ v₀' : ι → ℝ} (hv : v₀' - v₀ ∈ Λ)
    (hN : (intLattice ι).relIndex Λ ≠ 0) :
    shift ((intLattice ι).relIndex Λ) v₀' = shift ((intLattice ι).relIndex Λ) v₀ := by
  funext j
  set N := (intLattice ι).relIndex Λ
  obtain ⟨k, hk⟩ := nsmul_mem_intLattice hv j
  simp only [Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul] at hk
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have e : (N : ℝ) * v₀' j = (N : ℝ) * v₀ j + k := by rw [← hk]; ring
  unfold shift
  rw [e, round_add_intCast]
  push_cast
  field_simp
  linarith

lemma kInt_rebase {l v₀ v₀' : ι → ℝ} (hl : l - v₀ ∈ fracMult σ α ℓ)
    (hl' : l - v₀' ∈ fracMult σ α ℓ) (hv : v₀' - v₀ ∈ fracMult σ α ℓ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) : kInt hl' hN = kInt hl hN := by
  funext j
  have h1 := kInt_spec hl' hN j
  have h2 := kInt_spec hl hN j
  rw [shift_eq_of_sub_mem hv hN] at h1
  exact_mod_cast h1.symm.trans h2

lemma coeff_rebase [CharZero K] [DecidableEq ι] (H : ℕ) (hH : 1 ≤ H) (L₀ S : ℕ) (b : ι → ℤ)
    (j₀ : ι) {v₀ v₀' : ι → ℝ} (𝓛 : Finset (ι → ℝ)) (h𝓛 : ∀ l ∈ 𝓛, l - v₀ ∈ fracMult σ α ℓ)
    (h𝓛' : ∀ l ∈ 𝓛, l - v₀' ∈ fracMult σ α ℓ) (hv : v₀ - v₀' ∈ fracMult σ α ℓ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) (x : ℤ) (m : ι → ℕ)
    (u : Fin (L₀ + 1) × {l // l ∈ 𝓛}) :
    coeff H hH L₀ S b j₀ v₀' 𝓛 h𝓛' hN x m u =
      coeff H hH L₀ S b j₀ v₀ 𝓛 h𝓛 hN x m u *
        expPart σ α ℓ (AddSubgroup.zsmul_mem _ hv x) := by
  have hv' : v₀' - v₀ ∈ fracMult σ α ℓ := by
    have := neg_mem hv; rwa [neg_sub] at this
  unfold coeff expVec
  rw [kInt_rebase (h𝓛 u.2.1 u.2.2) (h𝓛' u.2.1 u.2.2) hv' hN]
  rw [expPart_add_eq σ α ℓ (AddSubgroup.zsmul_mem _ (h𝓛 u.2.1 u.2.2) x)
    (AddSubgroup.zsmul_mem _ hv x) (AddSubgroup.zsmul_mem _ (h𝓛' u.2.1 u.2.2) x)
    (by rw [← smul_add]; congr 1; abel)]
  ring

lemma coeff_rebase_sum [CharZero K] [DecidableEq ι] (H : ℕ) (hH : 1 ≤ H) (L₀ S : ℕ)
    (b : ι → ℤ) (j₀ : ι) {v₀ v₀' : ι → ℝ} (𝓛 : Finset (ι → ℝ))
    (h𝓛 : ∀ l ∈ 𝓛, l - v₀ ∈ fracMult σ α ℓ) (h𝓛' : ∀ l ∈ 𝓛, l - v₀' ∈ fracMult σ α ℓ)
    (hv : v₀ - v₀' ∈ fracMult σ α ℓ) (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0)
    (x : ℤ) (m : ι → ℕ) (p : Fin (L₀ + 1) × {l // l ∈ 𝓛} → K)
    (h : ∑ u, coeff H hH L₀ S b j₀ v₀ 𝓛 h𝓛 hN x m u * p u = 0) :
    ∑ u, coeff H hH L₀ S b j₀ v₀' 𝓛 h𝓛' hN x m u * p u = 0 := by
  simp_rw [coeff_rebase H hH L₀ S b j₀ 𝓛 h𝓛 h𝓛' hv hN x m]
  have e : ∑ u, coeff H hH L₀ S b j₀ v₀ 𝓛 h𝓛 hN x m u *
      expPart σ α ℓ (AddSubgroup.zsmul_mem _ hv x) * p u =
      expPart σ α ℓ (AddSubgroup.zsmul_mem _ hv x) *
        ∑ u, coeff H hH L₀ S b j₀ v₀ 𝓛 h𝓛 hN x m u * p u := by
    rw [mul_sum]; exact sum_congr rfl fun u _ ↦ by ring
  rw [e, h, mul_zero]

end Matveev
end

/- Matveev.Step18 -/
section
open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

section

variable (A : AuxSetup K ι)

noncomputable def coefMixT (s : ℕ) (x : ℤ) (m₀ : ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    ℂ := by
  classical
  exact if h : A.inLs (s + 1) u.2 then
    ((polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s - 1) m₀ u.1 x : ℚ) : ℂ) *
      A.σ (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h x)) * A.σ (A.p u)
  else 0

lemma sigma_algebraMap (q : ℚ) : A.σ (algebraMap ℚ K q) = (q : ℂ) := by
  rw [eq_ratCast (algebraMap ℚ K) q, map_ratCast]

lemma sigma_mix (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    A.σ (A.coeffMix s x m u * A.p u) = A.coefMixT s x (m A.j₀) u *
      ∏ j : A.Jdx, (mBinom ℂ (m j)).eval
        ((2 * ((intLattice ι).relIndex A.lat : ℂ)) * (A.yv (s + 1) u j - A.wv s j / 2)) := by
  classical
  unfold coeffMix coefMixT
  by_cases h : A.inLs (s + 1) u.2
  · rw [dif_pos h, dif_pos h]
    simp only [map_mul, sigma_algebraMap]
    rw [binomPart_eq A s u.2 (A.inLs_of_succ h) m]
    have hp : ∀ j : A.Jdx, ((intLattice ι).relIndex A.lat : ℂ) *
        (((A.chiT (A.lam s u.2) j : ℝ) : ℂ) - -((A.chiT (((2 : ℝ) ^ s)⁻¹ • A.v₀ -
          shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ s)⁻¹ • A.v₀)) j : ℝ) : ℂ)) =
        (2 * ((intLattice ι).relIndex A.lat : ℂ)) * (A.yv (s + 1) u j - A.wv s j / 2) := by
      intro j
      unfold yv wv
      rw [A.lam_succ s u.2, A.chiT_add]
      push_cast; ring
    simp only [hp]
    ring
  · simp [h]

lemma sigma_phiS_succ (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    A.σ (A.coeffS (s + 1) x m u * A.p u) = A.coefMixT s x (m A.j₀) u *
      ∏ j : A.Jdx, (mBinom ℂ (m j)).eval
        (((intLattice ι).relIndex A.lat : ℂ) * (A.yv (s + 1) u j - A.wv (s + 1) j)) := by
  classical
  unfold coeffS coefMixT
  by_cases h : A.inLs (s + 1) u.2
  · rw [dif_pos h, dif_pos h]
    simp only [map_mul, sigma_algebraMap]
    rw [binomPart_eq A (s + 1) u.2 h m]
    have e : A.P.S - (s + 1) = A.P.S - s - 1 := by omega
    rw [e]
    unfold yv wv
    ring
  · simp [h]

theorem phiS_succ_of_mix (s : ℕ) (x : ℤ) (M : ℕ)
    (hmix : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiMix s x m' = 0) (m : ι → ℕ)
    (hm : ∑ j, m j ≤ M) : A.phiS (s + 1) x m = 0 := by
  classical
  set N : ℂ := ((intLattice ι).relIndex A.lat : ℂ) with hNdef
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr A.hN
  have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN
  
  have hbin : ∀ mt : A.Jdx → ℕ, ∑ j, mt j ≤ M - m A.j₀ →
      ∑ u, A.coefMixT s x (m A.j₀) u * ∏ j : A.Jdx, (mBinom ℂ (mt j)).eval
        ((2 * N) * (A.yv (s + 1) u j - A.wv s j / 2)) = 0 := by
    intro mt hmt
    set m' := A.joinIdx (m A.j₀) mt with hm'def
    have hj : m' A.j₀ = m A.j₀ := A.joinIdx_j₀ _ _
    have hm' : ∑ j, m' j ≤ M := by
      rw [A.sum_joinIdx]; have := A.sum_eq_j₀_add m; omega
    have h0 := congrArg A.σ (hmix m' hm')
    rw [map_zero] at h0
    unfold phiMix at h0
    rw [map_sum] at h0
    simp only [A.sigma_mix, hj] at h0
    rw [← h0]
    refine sum_congr rfl fun u _ ↦ congrArg _ (prod_congr rfl fun j _ ↦ ?_)
    rw [hm'def, A.joinIdx_ne]
  
  set r : A.Jdx → Polynomial ℂ := fun j ↦
    (mBinom ℂ (m j)).comp (Polynomial.C N * (Polynomial.X - Polynomial.C (A.wv (s + 1) j)))
    with hrdef
  have hr : ∀ j, (r j).natDegree ≤ m j := by
    intro j
    rw [hrdef]; simp only
    rw [Polynomial.natDegree_comp, natDegree_mBinom, natDegree_lin hN, mul_one]
  have hd : ∑ j : A.Jdx, m j ≤ M - m A.j₀ := by have := A.sum_eq_j₀_add m; omega
  have hv := lemma31_vanish_prod h2N (fun j ↦ A.wv s j / 2) (A.coefMixT s x (m A.j₀))
    (A.yv (s + 1)) (M - m A.j₀) hbin r (fun j ↦ m j) hr hd
  apply A.σ.injective
  rw [map_zero, ← hv]
  unfold phiS
  rw [map_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [A.sigma_phiS_succ]
  refine congrArg _ (prod_congr rfl fun j _ ↦ ?_)
  simp only [hrdef, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  rfl

end

variable {A : AuxSetup K ι} {a : ι → ℝ}

theorem Hyp.van_succ_zero (hA : A.Hyp a) {s : ℕ} (hs : s + 1 ≤ A.P.S) (hp : A.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (A.P.qw u)⁻¹) A.p) ≤ A.P.D * (A.P.n * A.P.e1 * A.P.G))
    (hL₀c : (A.L₀.card : ℝ) ≤ A.P.Xc + 1) (hκ : A.kapSigma = A.P.κ)
    (hΛ : log ‖A.Lam‖ <
      -(1.14 * (2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G)))
    (hind : A.Van s A.P.n) : A.Van (s + 1) 0 := by
  obtain ⟨B⟩ := HalfData.exists A.σ A.α A.ℓ A.hN
  intro x hx m hm
  have hx' : ∃ y : ℤ, x = 2 * y + 1 := by
    have hx2 := hx
    rw [MData.Xset, if_pos rfl, if_neg (Nat.succ_ne_zero s)] at hx2
    obtain ⟨k, -, hk⟩ := mem_image.mp hx2
    exact ⟨k, hk.symm⟩
  obtain ⟨y, rfl⟩ := hx'
  have hMpos := MData.Mnu_pos A.hP (s + 1) (Nat.zero_le A.P.n)
  set M : ℕ := (A.P.Mnu (s + 1) 0).toNat with hMdef
  have hMc : (M : ℤ) = A.P.Mnu (s + 1) 0 := Int.toNat_of_nonneg hMpos.le
  refine A.phiS_succ_of_mix s (2 * y + 1) M (fun m' hm' ↦ A.phiMix_eq_zero B s y m'
    (hA.phiHalf_eq_zero B hs hp hLp hL₀c hκ hΛ hind y hx m' ?_)) m ?_
  · rw [← hMc]; exact_mod_cast hm'
  · have : ((∑ j, m j : ℕ) : ℤ) ≤ M := by rw [hMc]; exact hm
    exact_mod_cast this

end AuxSetup

end Matveev
end
