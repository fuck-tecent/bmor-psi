import Conjectures.Goldbach.AlreadRationalInjection.EffectiveHeightBounds
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants12
import Conjectures.Goldbach.AlreadRationalInjection.SubspaceAuxiliaryPolynomial4

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
通过多项式的构造和消失阶估计得到子空间界。逐层估计辅助常数，累积各步骤的幂塔开销。对齐次线性式的高度求界，并控制例外子空间。
-/

/- P.M41875 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial Arithmetic
variable {p : ℕ} [Fact p.Prime]
section eqZeroOrEqSucc_4
variable (N q d t u : ℕ) {R : Type} [CommRing R]
/-- 改写后证明属于smDep。 -/
theorem subfieldMemSubmodDep_7 (hL : PrimeWittVectorCond_8) (i : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    {P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1} {γ : ℝ} (hP : P ∈ smDep p _ (ResGeo.PFC p) 1 γ) :
    ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P ∈
      smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1 γ := by
  have h := depMemSubmodDep_4 (fun _ : Fin N => kappa10 N q t + 1) (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
    (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) zero_le_one (fun l j hj => depIffSupp.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (ResGeo.PFC p) _ (kappa10 N q t + 1) (Fin (N - 1)) a (fun b => (InrCarrierCarrier.y b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h
/-- 逐点验证和式为一。 -/
theorem oneEq_108 {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- 清分母后证明属于sm15。 -/
theorem grpOverMemSubmod_8 (hL : PrimeWittVectorCond_8) (hS : PrimeCharPCond_32) (hF : PrimeCharPCond_30)
    (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1) (γ : ℝ)
    (hdetAux : (σ i (B (finIdx15 ρ₀)).det).coeff 0 ≠ 0) (hPMemSubmodDep_2 : P ∈ smDep2 p _ (ResGeo.PFC p) 1 γ) (hValueNonneg_24 : 0 ≤ γ)
    (hγ : γ ≤ kappa14 N q d t) (realAux_148 : (W : ℝ) = γ * (p : ℝ) ^ kappa10 N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (z : Pt p (Fin N) S) (x : S),
      ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) z P)
    (hcnAux : (kappa10 N q t + 1) * kappa14 N q d t + kappa12 N q d t ≤ cn ρ₀) (hsum : ∑ ρ, cn ρ = kappa13 N q d t * kappa12 N q d t) :
    (∏ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ, i)) ^ cn ρ) *
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i)) ^ kappa12 N q d t *
        ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P -
      subfieldCarrier_4 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ cn W a P ∈
      sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u) (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) *
        smDep p _ (ResGeo.PFC p) 1 (arithmeticRoth_15 N q d t) := by
  classical
  have isPreconnected12 : kappa12 N q d t ≤ cn ρ₀ := by omega
  have hWleAux : (kappa10 N q t + 1) * W ≤ p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) := by
    have h1 : (W : ℝ) ≤ kappa14 N q d t * (p : ℝ) ^ kappa10 N q t := by
      rw [realAux_148]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have h1Impl : W ≤ kappa14 N q d t * p ^ kappa10 N q t := by exact_mod_cast h1
    have h2 : (kappa10 N q t + 1) * kappa14 N q d t ≤ cn ρ₀ - kappa12 N q d t := by omega
    calc (kappa10 N q t + 1) * W ≤ (kappa10 N q t + 1) * (kappa14 N q d t * p ^ kappa10 N q t) := Nat.mul_le_mul_left _ h1Impl
      _ = p ^ kappa10 N q t * ((kappa10 N q t + 1) * kappa14 N q d t) := by ring
      _ ≤ p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) := Nat.mul_le_mul_left _ h2
  have eqnsAux_3 : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ₀, i)) =
      X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ p ^ kappa10 N q t := grpOverEqSuccPos_2 _ _
  have hexpAux : p ^ kappa10 N q t * cn ρ₀ = (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W) +
      (kappa10 N q t + 1) * W + p ^ kappa10 N q t * kappa12 N q d t := by
    rw [Nat.sub_add_cancel hWleAux, ← Nat.mul_add, Nat.sub_add_cancel isPreconnected12]
  have hsplit : (∏ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
      (X (InrCarrierCarrier.epImpl ρ, i)) ^ cn ρ) *
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i)) ^ kappa12 N q d t *
        ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
        (X (InrCarrierCarrier.epImpl ρ, i)) ^ cn ρ) *
        X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W)) *
      ((grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ₀, i)) *
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i))) ^ kappa12 N q d t *
      (X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ ((kappa10 N q t + 1) * W) *
        ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, eqnsAux_3, ← pow_mul, ← pow_mul, hexpAux,
      pow_add, pow_add]
    ring
  have hchain := elimInrEqSubfield N q d t hF σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ hdetAux a P W hWs
  have hQeq := subfieldMemSubmodDep_2 hS (subfieldMemSubmodDep_4 hL (matrixWittVector p N q d σ B i (finIdx15 ρ₀)) hPMemSubmodDep_2)
  have hKBound_4 : ((kappa10 N q t : ℝ) + 1) * γ ≤ kappa22 N q d t u := by
    have h1 : (((kappa10 N q t + 1) * kappa14 N q d t : ℕ) : ℝ) ≤ kappa22 N q d t u := by exact_mod_cast addBound_176 N q d t u
    push_cast at h1
    nlinarith
  have hClBallMem : ∀ j, ∀ l < kappa10 N q t + 1, (subfieldCarrier_3 p N q d t i ρ₀ a j).coeff l ∈
      smDep p _ (ResGeo.PFC p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
    intro j l hl
    have h := subfieldCarrierCoeff N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [oneEq_108] at h
  have hE : ∀ j, ∀ l < kappa10 N q t + 1, (subfieldCarrier p N q d t i ρ₀ a j).coeff l ∈
      smDep2 p _ (ResGeo.PFC p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [subfieldCarrier, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [subfieldCarrier, Fin.cases_succ]
      exact depIffSupp2.2 fun a' ha' =>
        (hL p (ResGeo.PFC p) _ (kappa10 N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i)) l hl a' ha').2
  have hZModEq_7 : ev (ResGeo.PFC p) (fun _ : Fin (N + 1) => kappa10 N q t + 1)
      (subfieldCarrier_3 p N q d t i ρ₀ a + subfieldCarrier_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ a)
        (subfieldAux_28 p N q d t σ B i (finIdx15 ρ₀) P) - insertRange_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ a P ∈
      sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u) (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) *
        smDep p _ (ResGeo.PFC p) 1 (1 * (((kappa10 N q t : ℝ) + 1) * γ)) :=
    supportLtMonom (subfieldAux_28 p N q d t σ B i (finIdx15 ρ₀) P) hQeq hKBound_4 zero_le_one
      (subfieldCarrier_3 p N q d t i ρ₀ a) (subfieldCarrier_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ a)
      (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) (subfieldCarrier p N q d t i ρ₀ a) hClBallMem hE (fun _ => rfl)
  have hidAux : (∏ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
      (X (InrCarrierCarrier.epImpl ρ, i)) ^ cn ρ) *
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i)) ^ kappa12 N q d t *
        ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P -
      subfieldCarrier_4 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
        (X (InrCarrierCarrier.epImpl ρ, i)) ^ cn ρ) *
        X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W)) *
      ((((grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ₀, i)) *
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i))) ^ kappa12 N q d t -
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.n' ρ₀, i)) ^
          kappa12 N q d t)) *
      (X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ ((kappa10 N q t + 1) * W) *
        ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
        (X (InrCarrierCarrier.epImpl ρ, i)) ^ cn ρ) *
        X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W)) *
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.n' ρ₀, i)) ^
          kappa12 N q d t) *
      (ev (ResGeo.PFC p) (fun _ : Fin (N + 1) => kappa10 N q t + 1)
        (subfieldCarrier_3 p N q d t i ρ₀ a + subfieldCarrier_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ a)
          (subfieldAux_28 p N q d t σ B i (finIdx15 ρ₀) P) - insertRange_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀ a P) := by
    rw [hsplit, subfieldCarrier_4, ← hchain]
    ring
  rw [hidAux]
  have hk1Aux := powEqAdd_3 realAux_148 isPreconnected12 hWleAux
  have logNonneg_4 : (∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ, i)) ^ cn ρ) *
      X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W) ∈
      smDep p _ (ResGeo.PFC p) 1 (((kappa13 N q d t * kappa12 N q d t : ℕ) : ℝ) - kappa12 N q d t - ((kappa10 N q t : ℝ) + 1) * γ) := by
    have h1 := prodMemSubmodDep_2 (K := ResGeo.PFC p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ, i)))
      cn (fun _ => 1) (fun ρ _ => grpOverMemSubmodDep_6 (kappa10 N q t) 1 _)
    have h2 := succPosMemSubmodDep (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) 1 (InrCarrierCarrier.epImpl ρ₀, i)
      (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W)
    refine qMemSubmodDep_6 (le_of_eq ?_) (mulDep h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((kappa13 N q d t * kappa12 N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((kappa13 N q d t * kappa12 N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W : ℕ) : ℝ) *
        ((1 : InrCarrierCarrier N q d (kappa5 N t) × Fin d → ℝ) (InrCarrierCarrier.epImpl ρ₀, i) / (p : ℝ) ^ kappa10 N q t) =
        (cn ρ₀ : ℝ) - kappa12 N q d t - ((kappa10 N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, hk1Aux]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have hValuedStrictBound := addBound_144 N q d t
  have hArithRothEq : (kappa12 N q d t : ℝ) * (kappa13 N q d t + 1) + kappa14 N q d t + 1 ≤ arithmeticRoth_15 N q d t := by exact_mod_cast hValuedStrictBound
  have cofNorm : (1 : ℝ) ≤ kappa12 N q d t := by
    have := addBound_155 N q d t
    have h4 : 1 ≤ kappa12 N q d t := by omega
    exact_mod_cast h4
  have hIndepGt_2 : ((kappa13 N q d t * kappa12 N q d t : ℕ) : ℝ) = (kappa13 N q d t : ℝ) * kappa12 N q d t := by push_cast; ring
  refine add_mem ?_ ?_
  · have hx : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ₀, i)) *
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i)) ∈
        smDep p _ (ResGeo.PFC p) 1 2 := by
      have h := mulDep (grpOverMemSubmodDep_6 (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) 1 (InrCarrierCarrier.epImpl ρ₀, i))
        (grpOverMemSubmodDep_6 (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) 1 (InrCarrierCarrier.polyMvP, i))
      refine qMemSubmodDep_6 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.n' ρ₀, i)) ∈
        smDep p _ (ResGeo.PFC p) 1 2 :=
      qMemSubmodDep_6 (by simp only [Pi.one_apply]; norm_num) (grpOverMemSubmodDep_6 (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) 1 _)
    have hEImpl : X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ ((kappa10 N q t + 1) * W) *
        ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P ∈
        smDep p _ (ResGeo.PFC p) 1 (((kappa10 N q t : ℝ) + 1) * γ + γ) := by
      refine qMemSubmodDep_6 (le_of_eq ?_) (mulDep (succPosMemSubmodDep (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) 1
        (InrCarrierCarrier.epImpl ρ₀, i) ((kappa10 N q t + 1) * W)) (subfieldMemSubmodDep_7 N q d t hL i a (pMemSubmodDep hPMemSubmodDep_2)))
      have hp : (p : ℝ) ^ kappa10 N q t ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, realAux_148]
      push_cast
      field_simp
    have hrel : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ₀, i)) *
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i)) -
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.n' ρ₀, i)) ∈
        sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (grpOverMemSubmod N q d t u σ B finIdx15 M M₀ jjImpl j₁ j₂ i ρ₀)
    have h := mulMemSubmodDep_2 (powMemSubmodDep_2 (by norm_num) hx hy hEImpl hrel (kappa12 N q d t)) logNonneg_4
    refine pMemDep ?_ h
    nlinarith [hIndepGt_2, hArithRothEq, hγ, cofNorm]
  · have hSubfieldEq_19 := powDep (grpOverMemSubmodDep_6 (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) 1 (InrCarrierCarrier.n' ρ₀, i)) (kappa12 N q d t)
    have h := mulMemSubmodDep_2 hZModEq_7 (mulDep logNonneg_4 hSubfieldEq_19)
    refine pMemDep ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [hIndepGt_2, hArithRothEq, hγ, cofNorm]
end eqZeroOrEqSucc_4
section main
/-- 由多项式不等式推出属于smDep。 -/
theorem submodDepMembership_8 {m N : ℕ} {P' : psIdl (ResGeo.PFC p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ smDep2 p _ (ResGeo.PFC p) 1 D)
    (hfr : ∀ k, P' ∈ smDep3 p _ (ResGeo.PFC p) (valLtOne2 {k}) L) (hD : D ≤ N * L + S0) (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ smDep p _ (ResGeo.PFC p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine depIffSupp.2 fun b hb => ?_
  have hd : ∀ k, L ≤ idlEqP p (valLtOne2 {k}) b := fun k => depIffSupp3.1 (hfr k) b hb
  have hSumEq_18 : ∑ k, idlEqP p (valLtOne2 {k}) b = D := by
    rw [← depIffSupp2.1 hP' b hb, sumEq_63 1 b]
    simp
  rw [sumEq_63]
  have hk : ∀ k, (w + c k) * idlEqP p (valLtOne2 {k}) b ≤ w * idlEqP p (valLtOne2 {k}) b + (c k * L + (idlEqP p (valLtOne2 {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumEq_18, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    hSumEq_18, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- 用反证法证明该结论。 -/
theorem hhSubmod (hL : PrimeWittVectorCond_8) (hS : PrimeCharPCond_32) (hR : PrimeWittVectorCond_9) (hT : PrimeSubmodDepCond)
    (hF : PrimeCharPCond_30) : PrimeWittVectorCond_29 := by
  intro N q d t u hN hd p _ hpk R _ σ B finIdx15 M M₀ jjImpl j₁ j₂ hdetAux c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, subfieldAux_24, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, realAux_148, hWs⟩ := hT p (ResGeo.PFC p) N (kappa10 N q t) P γ hP
  have realAux_148 := realAux_148 hP0
  have hValueNonneg_24 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← depIffSupp2.1 hP b hb]
    exact degNonneg (fun _ => zero_le_one) b
  have hcnt : ∀ f : Fin (kappa13 N q d t * kappa12 N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = kappa13 N q d t * kappa12 N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have hKeysEqBy : ∀ f : Fin (kappa13 N q d t * kappa12 N q d t) → Fin d, ∃ ρ,
      (kappa10 N q t + 1) * kappa14 N q d t + kappa12 N q d t ≤ (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ eqZeroOrEqSucc_2 : Fin d, ((kappa10 N q t + 1) * kappa14 N q d t + kappa12 N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [hcnt f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mulEqAdd_19] at h1
    exact lt_irrefl _ h1
  choose ρ₀ hOneBound_25 using hKeysEqBy
  have he1 := oneBound_104 N q t hd
  have heR : (0 : ℝ) < kappa13 N q d t := by exact_mod_cast he1
  have hcoordEach_2 : (4 : ℝ) + 4 * d * N ≤ kappa12 N q d t := by exact_mod_cast addBound_155 N q d t
  have hValuedStrictBound := addBound_144 N q d t
  have hArithRothEq : (kappa12 N q d t : ℝ) * (kappa13 N q d t + 1) + kappa14 N q d t + 1 ≤ arithmeticRoth_15 N q d t := by exact_mod_cast hValuedStrictBound
  have hCard18 : γ ≤ kappa14 N q d t := hγ
  have hAddEq_84 : (kappa14 N q d t : ℝ) = N * (kappa9 N q t + kappa8 N q) * kappa12 N q d t := by
    unfold kappa14; push_cast; ring
  refine ⟨∑ f, subfieldCarrier_4 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have hlowAux := insertRangeMemSubmodDep N q d t hL hR σ B finIdx15 M M₀ jjImpl j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((kappa10 N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num) (by norm_num)
      (by norm_num) (fun l => by rw [oneEq_108]; simp) (by norm_num)
      (by rw [oneEq_108]; exact pMemSubmodDep (subfieldMemSubmodDep_2 hS (subfieldMemSubmodDep_4 hL _ hP)))
    have h := subfieldCarrierMemSubmodDep N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _ (fun _ => rfl) rfl hlowAux (hcnt f)
    refine qMemSubmodDep_6 ?_ h
    have isPreconnected12 : kappa12 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := hOneBound_25 f; omega
    have hWleAux : (kappa10 N q t + 1) * W ≤ p ^ kappa10 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - kappa12 N q d t) := by
      have h1 : (W : ℝ) ≤ kappa14 N q d t * (p : ℝ) ^ kappa10 N q t := by
        rw [realAux_148]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h1Impl : W ≤ kappa14 N q d t * p ^ kappa10 N q t := by exact_mod_cast h1
      have h2 : (kappa10 N q t + 1) * kappa14 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card - kappa12 N q d t := by
        have := hOneBound_25 f; omega
      calc (kappa10 N q t + 1) * W ≤ (kappa10 N q t + 1) * (kappa14 N q d t * p ^ kappa10 N q t) := Nat.mul_le_mul_left _ h1Impl
        _ = p ^ kappa10 N q t * ((kappa10 N q t + 1) * kappa14 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hk1Aux := powEqAdd_3 realAux_148 isPreconnected12 hWleAux
    have e1 : ((p ^ kappa10 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - kappa12 N q d t) - (kappa10 N q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ kappa10 N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - kappa12 N q d t -
          ((kappa10 N q t : ℝ) + 1) * γ := by rw [mul_one_div, hk1Aux]
    rw [e1]
    push_cast
    nlinarith [hArithRothEq, hCard18, hValueNonneg_24]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((kappa11 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (kappa13 N q d t : ℝ)) with ht0Aux
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
      rw [hA]; exact_mod_cast h
    have hMulEqFieldSimp_8 : t0 * kappa13 N q d t = 1 / 2 := by rw [ht0Aux]; field_simp
    have hEqZeroOrEqSucc : 0 < t0 := by rw [ht0Aux]; positivity
    set basisDim : ℝ := ((kappa10 N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((kappa9 N q t : ℝ) * kappa12 N q d t * ∑ k, c (ρ₀ f) k + N * kappa8 N q * kappa12 N q d t) with hIsCoprimeEqOfMulLeftRight
    have hP' := subfieldMemSubmodDep_4 hL (matrixWittVector p N q d σ B i (finIdx15 (ρ₀ f))) hP
    have hAevalEqZero_2 : subfieldAux_28 p N q d t σ B i (finIdx15 (ρ₀ f)) P ∈ smDep p _ (ResGeo.PFC p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) basisDim := by
      refine subfieldMemSubmodDep_3 hS _ ?_
      have hw : (fun k : Fin N => (kappa10 N q t : ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) k.succ) =
          fun k => ((kappa10 N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := submodDepMembership_8 (w := ((kappa10 N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (kappa9 N q t : ℝ) * kappa12 N q d t) (S0 := N * kappa8 N q * kappa12 N q d t)
        (fun k => by have := hfr (finIdx15 (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [hAddEq_84] at hCard18; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine qMemSubmodDep_6 (le_of_eq ?_) h
      rw [hIsCoprimeEqOfMulLeftRight]
      try ring
    have hlowAux := insertRangeMemSubmodDep N q d t hL hR σ B finIdx15 M M₀ jjImpl j₁ j₂ i (ρ₀ f) a P
      (fun x => inlInr_10 N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) (2 * A + t0 + 2) 2
      (2 * A + t0 - 2 * d * N) basisDim rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) hAevalEqZero_2
    have h := subfieldCarrierMemSubmodDep N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i (ρ₀ f) _ W a P (fun x => inlInr_10 N q d t c h' x.1)
      (2 * A + t0) (3 * A - ((kappa9 N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * kappa8 N q) + t0) _ (fun _ => rfl) rfl hlowAux (hcnt f)
    refine qMemSubmodDep_6 ?_ h
    rw [addEq_209 N q t u hd h']
    have isPreconnected12 : kappa12 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := hOneBound_25 f; omega
    have hWleAux : (kappa10 N q t + 1) * W ≤ p ^ kappa10 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - kappa12 N q d t) := by
      have h1 : (W : ℝ) ≤ kappa14 N q d t * (p : ℝ) ^ kappa10 N q t := by
        rw [realAux_148]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h1Impl : W ≤ kappa14 N q d t * p ^ kappa10 N q t := by exact_mod_cast h1
      have h2 : (kappa10 N q t + 1) * kappa14 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card - kappa12 N q d t := by
        have := hOneBound_25 f; omega
      calc (kappa10 N q t + 1) * W ≤ (kappa10 N q t + 1) * (kappa14 N q d t * p ^ kappa10 N q t) := Nat.mul_le_mul_left _ h1Impl
        _ = p ^ kappa10 N q t * ((kappa10 N q t + 1) * kappa14 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hk1Aux := powEqAdd_3 realAux_148 isPreconnected12 hWleAux
    have e1 : ((p ^ kappa10 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - kappa12 N q d t) - (kappa10 N q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ kappa10 N q t) = (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - kappa12 N q d t -
          ((kappa10 N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← hk1Aux]; ring
    rw [e1, hIsCoprimeEqOfMulLeftRight, ← hA]
    push_cast
    have hIndepGt_2 : (kappa13 N q d t : ℝ) * kappa12 N q d t * t0 = kappa12 N q d t / 2 := by
      rw [mul_comm (kappa13 N q d t : ℝ), mul_assoc, mul_comm (kappa13 N q d t : ℝ) t0, hMulEqFieldSimp_8]; ring
    linarith [hIndepGt_2, hcoordEach_2]
  · have hZImpl : (∑ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
        (X (InrCarrierCarrier.epImpl ρ, i))) ^ (kappa13 N q d t * kappa12 N q d t) =
        ∑ f : Fin (kappa13 N q d t * kappa12 N q d t) → Fin d, ∏ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
          (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have hidAux : subfieldAux_24 p N q d t (kappa10 N q t + 1) i a P - ∑ f, subfieldCarrier_4 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t -
          ((∑ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ, i))) ^
            kappa13 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
              (X (InrCarrierCarrier.polyMvP, i))) ^ kappa12 N q d t) *
          ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P +
        ∑ f : Fin (kappa13 N q d t * kappa12 N q d t) → Fin d,
          ((∏ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
            (X (InrCarrierCarrier.epImpl ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i)) ^
              kappa12 N q d t *
            ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P -
          subfieldCarrier_4 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i (ρ₀ f) (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hZImpl, subfieldAux_24, mul_pow, ← pow_mul]
      ring
    rw [hidAux]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => grpOverMemSubmod_8 N q d t u hL hS hF σ B finIdx15 M M₀ jjImpl j₁ j₂ i
      (ρ₀ f) _ W a P γ (hdetAux i (finIdx15 (ρ₀ f))) hP hValueNonneg_24 hγ realAux_148 hWs (hOneBound_25 f) (hcnt f))
    have hx : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) ∈
        smDep p _ (ResGeo.PFC p) 1 ((kappa13 N q d t : ℝ) + 1) :=
      qMemSubmodDep_6 (by simp only [Pi.one_apply]; linarith) (grpOverMemSubmodDep_6 (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) 1 _)
    have hs : ∑ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.epImpl ρ, i)) ∈
        smDep p _ (ResGeo.PFC p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      qMemSubmodDep_6 (by simp only [Pi.one_apply]; rfl) (grpOverMemSubmodDep_6 (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) 1 _)
    have hy : (∑ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
        (X (InrCarrierCarrier.epImpl ρ, i))) ^ kappa13 N q d t *
          grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.polyMvP, i)) ∈
        smDep p _ (ResGeo.PFC p) 1 ((kappa13 N q d t : ℝ) + 1) :=
      qMemSubmodDep_6 (by simp only [Pi.one_apply, mul_one]; rfl)
        (mulDep (powDep hs (kappa13 N q d t)) (grpOverMemSubmodDep_6 (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) 1 (InrCarrierCarrier.polyMvP, i)))
    have h := powMemSubmodDep_2 (by positivity) hx hy (subfieldMemSubmodDep_7 N q d t hL i a (pMemSubmodDep hP))
      (grpOverMemSubmod_2 N q d t u σ B finIdx15 M M₀ jjImpl j₁ j₂ i) (kappa12 N q d t)
    refine pMemDep ?_ h
    nlinarith [hArithRothEq, hCard18, hValueNonneg_24]
end main
/-- 由hhSubmod推出该结论。 -/
theorem hhSubmodRangeDsimp : PrimeWittVectorCond_29 :=
  hhSubmod rangeDsimp keySucc keyAux_2 keySupport_2 matrixIsUnit
end Arithmetic.Roth.Subspace
end
end

/- P.M86231 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
namespace Arithmetic.Roth.Subspace
open Arithmetic.E
/-- 由hcomapEqHh推出该结论。 -/
theorem hcArith_3 : PrimeWittVectorCond_20 :=
  hcomapEqHh hcArith powPosOut_2 powPosOut monotoneDepFactorial
  elimInrHsupp hhSubmodRangeDsimp haveICharP_4
/-- 由sqrtDiscr_2推出kappa28。 -/
theorem finrankPosHsmulHbasic : NumFieldFinrankCond_46 kappa28 :=
  countablePolyHNsubH _ _ _ sqrtDiscr_2
    (finrankPos_6 (finrankPosLogDiscr numberFieldEqInfinitePlace finrankPosMax)
      sumLeSumUniv)
    (hsmulHbasic matrixMulVecLin neIffHcard haAffineHeight) unfoldAux_6 hNHd finrankPosMax
/-- 由lamIsUnit推出kappa33。 -/
theorem arithmeticRoth_88 : NumFieldFinrankCond_39 (kappa33 kappa32) :=
  lamIsUnit eqZeroOrPosEquiv minpolyNatDegree
/-- 由lamLog推出kappa34。 -/
theorem lamLog_4 : NumFieldFinrankCond_30 kappa34 := lamLog eqZeroOrPosEquiv
/-- 由lamDim推出kappa35。 -/
theorem lamDimLamLog : NumFieldFinrankCond_34 (kappa35 kappa34) := lamDim lamLog_4
section
/-- 由inlInr_52推出该结论。 -/
theorem hcArith_2 : PrimeWittVectorCond_12 :=
  inlInr_52 hcArith_3 infinitePlaceHaveI arithmeticRoth_41 elimInrHsupp
end
end Arithmetic.Roth.Subspace
end

/- P.M15024 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
namespace Arithmetic.Roth.Subspace
open Arithmetic.E
/-- 由kappa30构造blockSizeAux_7。 -/
def blockSizeAux_7 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30 (kappa29 (kappa31 DepZMODTheory.sizeMvPoly blockSize) kappa28)
/-- 由blockSizeAux_3推出blockSizeAux_7。 -/
theorem blockSizeAux_12 : NumFieldFinrankCond_25 blockSizeAux_7 :=
  blockSizeAux_3 DepZMODTheory.cardCond_18 blockSizeAux blockSizePowTwo oneLeCastCastNonneg cardCond_7
    logDiscr_10 finrankPosHsmulHbasic hcArith_2 finrankPos_4
/-- 由blockSizeAux_12推出ComputableCond_6。 -/
theorem blockSizeAux_4 :
    ComputableCond_6
      (kappa39 blockSizeAux_7 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36) :=
  computableCond_2 blockSizeAux_12 lamLogDiscr_2 succAux_2 infMatrixIsUnit lamLog_4
    arithmeticRoth_88 matrixEq_99 matrixDetApply matrixDetApply_2 cardUniv lamDimLamLog
    logDiscr_8 succEmbMemUniv
namespace ExplicitConstantsForm
open LamStmt
variable {y n N q d t s u : ℕ}
/-- 用归纳法证明乘积的上界。 -/
theorem mulLePow_42 (hy : 4 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith
/-- 由belowAux推出BelowA。 -/
theorem belowAux_7 {h a : ℕ} (ha : a ≤ 2 ^ y) : BelowA h y 0 a := belowAux ha
/-- 由belowAux_7推出BelowA。 -/
theorem belowAux_25 {h a : ℕ} (ha : a ≤ y) : BelowA h y 0 a :=
  belowAux_7 (ha.trans Nat.lt_two_pow_self.le)
/-- 逐步推得BelowA。 -/
theorem belowAux_20 {h a b : ℕ} (hy : 4 ≤ y) (ha : a ≤ y + 1) (hb : b ≤ y) : BelowA h y 0 (a ^ b) :=
  calc a ^ b ≤ (2 ^ y) ^ y :=
        (Nat.pow_le_pow_left (ha.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)) b).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos y) hb)
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ 2 ^ AbcStatement.tower h y :=
        Nat.pow_le_pow_right two_pos ((mulLePow_42 hy).trans (Nat.pow_le_pow_right two_pos (yLeTower h y)))
/-- 改写后证明幂的上界。 -/
theorem cardBd59 (m : ℕ) : 4 ^ m ≤ 2 ^ (2 * m) := by rw [pow_mul]; norm_num
/-- 由Nat.sub_le推出幂的上界。 -/
theorem powBoundAux_1198 (m : ℕ) : 4 ^ (m / 2) - 1 ≤ 2 ^ (2 * m) :=
  (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (cardBd59 m))
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_35 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) : BelowA 0 y 10 (kappa6 N q) := by
  have c := @belowBelow 0 y hy
  exact ((((c 8).mul (hq.add (c 1))).mul hN |>.lam2 (Nat.log_le_self 2 _)).add (c 1)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_32 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) : BelowA 0 y 20 (kappa7 N q) := by
  have c := @belowBelow 0 y hy
  have hb := belowAux_35 hy hN hq
  exact ((hN.add ((hb.add (c 1)).mul hN)).add hb).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_38 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) : BelowA 0 y 30 (kappa8 N q) := by
  have c := @belowBelow 0 y hy
  exact (((belowAux_35 hy hN hq).add ((c 2).mul (belowAux_32 hy hN hq))).add (c 4)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_29 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (ht : BelowA 0 y 0 t) :
    BelowA 0 y 40 (kappa9 N q t) := by
  have c := @belowBelow 0 y hy
  exact ((((c 16).mul hN).mul (belowAux_38 hy hN hq)).mul (ht.add (c 1))).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_42 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (ht : BelowA 0 y 0 t) : BelowA 0 y 15 (kappa5 N t) := by
  have c := @belowBelow 0 y hy
  exact (((((c 24).mul hN).mul (hN.add (c 1))).mul (ht.add (c 1))).pow 2).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_33 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (ht : BelowA 0 y 0 t) :
    BelowA 1 y 50 (kappa10 N q t) := by
  have c := @belowBelow 0 y hy
  exact (((c 2).mul ((((belowAux_29 hy hN hq ht).add (c 3)).add (belowAux_35 hy hN hq)).add (c 1))).exp.lam2
    (powBoundAux_1198 _)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_39 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) : BelowA 0 y 50 (kappa11 N q d t) := by
  have c := @belowBelow 0 y hy
  exact (((((c 2).mul hd).mul (hN.pow 2)).mul ((belowAux_29 hy hN hq ht).add (belowAux_38 hy hN hq))).add
    (c 1)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_44 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) : BelowA 1 y 70 (kappa12 N q d t) := by
  have c := @belowBelow 1 y hy
  have hm := belowAux_33 hy hN hq ht
  exact ((((((c 4).mul hm).add (c 1)).mul (hm.add (c 1))).mul ((belowAux_42 hy hN ht).up.add (c 1))).add
    ((c 8).mul (belowAux_39 hy hN hq hd ht).up) |>.add (c 5)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_60 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) : BelowA 1 y 70 (kappa13 N q d t) := by
  have c := @belowBelow 1 y hy
  exact (hd.up.mul (((((belowAux_33 hy hN hq ht).add (c 1)).mul hN.up).mul
    ((belowAux_29 hy hN hq ht).add (belowAux_38 hy hN hq)).up).add (c 1))).mono (by decide)
/-- 由hN.mul推出BelowA。 -/
theorem belowAux_27 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) : BelowA 1 y 80 (kappa14 N q d t) :=
  ((hN.mul ((belowAux_29 hy hN hq ht).add (belowAux_38 hy hN hq))).up.mul (belowAux_44 hy hN hq hd ht)).mono
    (by decide)
/-- 由belowAux_29推出BelowA。 -/
theorem belowAux_57 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (ht : BelowA 0 y 0 t) :
    BelowA 0 y 50 (kappa15 N q t) :=
  (((belowAux_29 hy hN hq ht).mul hN).mul (belowAux_42 hy hN ht)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_58 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) : BelowA 3 y 90 (kappa16 N q d t) := by
  have c := @belowBelow 1 y hy
  have hm := belowAux_33 hy hN hq ht
  have hds := belowAux_27 hy hN hq hd ht
  have four : BelowA 2 y 52 (4 ^ kappa10 N q t) := (((c 2).mul hm).exp.lam2 (cardBd59 _)).mono (by decide)
  have base : BelowA 3 y 84 (2 * kappa14 N q d t + 2) := (((c 2).mul hds).add (c 2)).up.up.mono (by decide)
  exact ((base.belowMax four).add ((hm.add (c 1)).mul hds).up.up).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_56 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) (hu : BelowA 0 y 0 u) : BelowA 3 y 100 (kappa17 N q d t u) := by
  have c := @belowBelow 3 y hy
  have a3 := (belowAux_39 hy hN hq hd ht).up.up.up
  have SpanAct := (belowAux_44 hy hN hq hd ht).up.up
  have e3A := (belowAux_60 hy hN hq hd ht).up.up
  have onePt2 := hN.up.up.up
  have x := ((((c 2).mul SpanAct).mul ((((c 2).mul a3).mul e3A).add ((c 2).mul a3))).add SpanAct).add
    (((c 2).mul (belowAux_58 hy hN hq hd ht)).mul onePt2)
  exact (((hd.up.up.up.mul onePt2).mul (hu.up.up.up.add (c 1))).mul x).mono (by decide)
/-- 由kappa16构造该量。 -/
def explicitConstantsForm_11 (N q d t u : ℕ) : ℕ := d * kappa16 N q d t + kappa16 N q d t + kappa17 N q d t u + 2
/-- 由多项式不等式推出和式的上界。 -/
theorem addBound_644 (N q d t u j : ℕ) :
    kappa18 N q d t u (j + 1) + explicitConstantsForm_11 N q d t u ≤ (5 * d + 5) * (kappa18 N q d t u j + explicitConstantsForm_11 N q d t u) := by
  have hk : kappa16 N q d t + 2 + kappa17 N q d t u ≤ explicitConstantsForm_11 N q d t u := by unfold explicitConstantsForm_11; omega
  have hk' : d * kappa16 N q d t ≤ explicitConstantsForm_11 N q d t u := by unfold explicitConstantsForm_11; omega
  cases j with
  | zero =>
    show d * kappa16 N q d t + explicitConstantsForm_11 N q d t u ≤ (5 * d + 5) * (0 + explicitConstantsForm_11 N q d t u)
    nlinarith
  | succ j =>
    show kappa18 N q d t u (j + 1) + kappa16 N q d t +
        (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) + explicitConstantsForm_11 N q d t u ≤
      (5 * d + 5) * (kappa18 N q d t u (j + 1) + explicitConstantsForm_11 N q d t u)
    have h₁ : (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) ≤
        d * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) :=
      Nat.mul_le_mul_right _ (Nat.sub_le d 1)
    have h₂ := Nat.mul_le_mul_left d hk
    have h₃ : kappa16 N q d t ≤ explicitConstantsForm_11 N q d t u := by omega
    have h₄ := Nat.mul_le_mul_left d h₃
    nlinarith
/-- 用归纳法证明和式的上界。 -/
theorem addLePow_139 (N q d t u j : ℕ) :
    kappa18 N q d t u j + explicitConstantsForm_11 N q d t u ≤ (5 * d + 5) ^ j * explicitConstantsForm_11 N q d t u := by
  induction j with
  | zero => simp [kappa18]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (addBound_644 N q d t u j).trans (Nat.mul_le_mul_left _ ih)
/-- 由整数约束推出kappa18的上界。 -/
theorem powBoundAux_1667 (N q d t u : ℕ) {j : ℕ} (hj : j ≤ d + 1) :
    kappa18 N q d t u j ≤ (5 * d + 5) ^ (d + 1) * explicitConstantsForm_11 N q d t u :=
  (Nat.le_add_right _ _).trans ((addLePow_139 N q d t u j).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)))
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_52 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) (hu : BelowA 0 y 0 u) {j : ℕ} (hj : j ≤ d + 1) : BelowA 3 y 120 (kappa18 N q d t u j) := by
  have c := @belowBelow 0 y hy
  have hk := belowAux_58 hy hN hq hd ht
  have hS : BelowA 3 y 110 (explicitConstantsForm_11 N q d t u) :=
    ((((hd.up.up.up.mul hk).add hk).add (belowAux_56 hy hN hq hd ht hu)).add (belowBelow (h := 3) hy 2)).mono
      (by decide)
  have hP : BelowA 3 y 6 ((5 * d + 5) ^ (d + 1)) :=
    ((((c 5).mul hd).add (c 5)).up.belowMax (hd.add (c 1))).up.up.mono (by decide)
  exact ((hP.mul hS).lam2 (powBoundAux_1667 N q d t u hj)).mono (by decide)
/-- 由整数约束推出BelowA。 -/
theorem belowAux_61 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) (hu : BelowA 0 y 0 u) : BelowA 3 y 130 (kappa19 N q d t u (d + 1)) := by
  have c := @belowBelow 3 y hy
  exact ((((c 4).mul ((belowAux_52 hy hN hq hd ht hu (j := d + 1 - 1) (by omega)).add
    (belowAux_58 hy hN hq hd ht))).add (c 2)).add (belowAux_56 hy hN hq hd ht hu)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_30 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (ht : BelowA 0 y 0 t) :
    BelowA 1 y 25 (kappa20 N q t) := by
  have c := @belowBelow 0 y hy
  exact (hq.up.mul (((belowAux_42 hy hN ht).add (c 1)).up.belowMax hN)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_53 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) : BelowA 1 y 90 (kappa21 N q d t) := by
  have c := @belowBelow 0 y hy
  have c1 := @belowBelow 1 y hy
  have a1 := (belowAux_39 hy hN hq hd ht).up
  exact (((((((c1 4).mul a1).mul (belowAux_60 hy hN hq hd ht)).add ((c1 4).mul a1)).add
    (((belowAux_57 hy hN hq ht).up.mul (belowAux_30 hy hN hq ht)).mul ((((c 8).mul hd).mul hN).add (c 8)).up)).add
    ((c1 4).mul hN.up)).add (c1 4)).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_34 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) (hu : BelowA 0 y 0 u) : BelowA 3 y 150 (kappa22 N q d t u) := by
  have c := @belowBelow 3 y hy
  have hm := (belowAux_33 hy hN hq ht).up.up
  have hr := (belowAux_42 hy hN ht).up.up.up
  have ha := (belowAux_39 hy hN hq hd ht).up.up.up
  have hT := (belowAux_44 hy hN hq hd ht).up.up
  have he := (belowAux_60 hy hN hq hd ht).up.up
  have hg := (belowAux_57 hy hN hq ht).up.up.up
  have hds := (belowAux_27 hy hN hq hd ht).up.up
  have hw := (belowAux_53 hy hN hq hd ht).up.up
  have hn := (belowAux_30 hy hN hq ht).up.up
  exact (((((((((((((((((((hN.up.up.up.add hq.up.up.up).add hd.up.up.up).add ht.up.up.up).add hu.up.up.up).add
    hm).add hr).add ha).add hT).add he).add hg).add hds).add (belowAux_58 hy hN hq hd ht)).add
    (belowAux_56 hy hN hq hd ht hu)).add (belowAux_52 hy hN hq hd ht hu le_rfl)).add
    (belowAux_61 hy hN hq hd ht hu)).add hw).add hn).add (c 10)).pow 8).mono (by decide)
/-- 由belowBelow推出BelowA。 -/
theorem belowAux_48 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) (hu : BelowA 0 y 0 u) : BelowA 1 y 90 (kappa28 N q d t u) := by
  have c := @belowBelow 0 y hy
  have c1 := @belowBelow 1 y hy
  have he := belowAux_60 hy hN hq hd ht
  have hg := (belowAux_57 hy hN hq ht).up
  have hr := (belowAux_42 hy hN ht).up
  have hn := belowAux_30 hy hN hq ht
  have hW : BelowA 0 y 20 (kappa24 N d) :=
    (((((((c 16).mul ((hd.add (c 1)).pow 2)).add ((hd.add (c 1)).mul (hN.pow 2))).add ((hd.add (c 1)).mul hN)).add
      ((c 2).mul hN)).add hd).add (c 3)).mono (by decide)
  have hI : BelowA 1 y 80 (kappa25 N q d t u) :=
    (((((c 8).mul (hN.add (c 1))).up.mul (he.add (c1 1))).mul hW.up)).mono (by decide)
  have hF : BelowA 1 y 80 (kappa26 N q d t u) :=
    (((((c 16).mul ((hd.add (c 1)).pow 2)).up.mul (((((((c1 2).add (hn.mul hd.up)).add
      (((hd.add (c 2)).up.mul hg).mul hn)).add ((hg.mul hn).mul hd.up)).add hn).add ((hr.mul hn).mul hd.up)).add
      (hr.mul hd.up))).add hN.up).add (c1 1)).mono (by decide)
  have hP : BelowA 1 y 20 (kappa27 N q d t u) :=
    (((c1 2).mul ((hN.up.belowMax hN).lam2 (Nat.factorial_le_pow N))).add
      ((((c1 64).mul ((hd.add (c 1)).pow 3).up).mul (hu.add (c 1)).up).mul hN.up)).mono (by decide)
  exact (((((hg.add hr).add (he.mul hd.up)).add hd.up).add (c1 4)).mul (((hI.add hF).add hP).add (c1 1))).mono
    (by decide)
/-- 由整数约束推出BelowA。 -/
theorem belowBlockSize_7 (hy : 20 ≤ y) (hN : BelowA 0 y 0 N) (hq : BelowA 0 y 0 q) (hd : BelowA 0 y 0 d)
    (ht : BelowA 0 y 0 t) (hu : BelowA 0 y 0 u) : BelowA 4 y 340 (blockSizeAux_7 N q d t u) := by
  have ofNatH := @belowBelow 4 y hy
  have hk : BelowA 3 y 160 (5 * kappa22 N q d t u ^ 2) :=
    ((belowBelow (h := 3) hy 5).mul ((belowAux_34 hy hN hq hd ht hu).pow 2)).mono (by decide)
  have hs : BelowA 3 y 190 (blockSize (5 * kappa22 N q d t u ^ 2)) := (belowBlockSize (by omega) hk.isTranscendenceBasisA).belowAux_5.mono (by decide)
  have hB : BelowA 4 y 320 (DepZMODTheory.sizeMvPoly (blockSize (5 * kappa22 N q d t u ^ 2))) :=
    (DepZMODTheory.belowAux_24 (by omega) hs.isTranscendenceBasisA).belowAux_5.mono (by decide)
  exact ((((((hB.add (ofNatH 1)).mul (hs.up.add (ofNatH 1))).add (ofNatH 1)).mul
    ((belowAux_48 hy hN hq hd ht hu).up.up.up.add (ofNatH 1))).add (hu.up.up.up.up.add (ofNatH 1))).add
    (((ofNatH 6).mul (hd.up.up.up.up.pow 2)).mul (hN.up.up.up.up.pow 2))).mono (by decide)
/-- 由整数约束推出BelowA。 -/
theorem belowBlockSize_6 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (hs : BelowA 0 y 10 s) (hu : BelowA 0 y 20 u) :
    BelowA 4 y 370 (kappa37 blockSizeAux_7 kappa34 (kappa33 kappa32) n (n + 1) d s u) := by
  have c := @belowBelow 0 y hy
  have ofNatH := @belowBelow 4 y hy
  have hn0Aux : BelowA 0 y 0 n := belowAux_25 hn
  have hd0Aux : BelowA 0 y 0 d := belowAux_25 hd
  have hR : BelowA 0 y 0 ((n + 1) ^ n) := belowAux_20 (by omega) (by omega) hn
  have hnR : BelowA 0 y 10 (n + (n + 1) + 1) := ((hn0Aux.add (hn0Aux.add (c 1))).add (c 1)).mono (by decide)
  have htsAux : BelowA 0 y 20 (2 * (n + (n + 1) + 1) * (s + 1) - 1) :=
    ((((c 2).mul hnR).mul (hs.add (c 1))).lam2 (Nat.sub_le _ _)).mono (by decide)
  have hComputableGt_2 := fun k =>
    (belowBlockSize_7 (y := y + 20) (by omega)
      ((belowAux_7 ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right two_pos hn)) :
        BelowA 0 y 0 (n.choose k)).mono (by decide)).isTranscendenceBasisA
      (hR.mono (by decide)).isTranscendenceBasisA (hd0Aux.mono (by decide)).isTranscendenceBasisA htsAux.isTranscendenceBasisA hu.isTranscendenceBasisA).belowAux_5
  have hsum := Finset.sum_le_card_nsmul (Finset.range n)
    (fun k => blockSizeAux_7 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) _
    fun k _ => hComputableGt_2 k
  have hBelowMemRange : BelowA 4 y 362 (∑ k ∈ Finset.range n,
      blockSizeAux_7 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) :=
    (((belowAux_25 hn : BelowA 4 y 0 n).mul (le_rfl : BelowA 4 y (20 + 340) _)).lam2
      (hsum.trans_eq (by rw [Finset.card_range, smul_eq_mul]))).mono (by decide)
  have hC3 : BelowA 0 y 12 (kappa34 n (n + 1) d) :=
    ((c 6).mul ((((hn0Aux.add (c 1)).pow 2).mul ((hd0Aux.add (c 1)).pow 2)).mul ((hR.add hd0Aux).add (c 2)))).mono
      (by decide)
  have hCe : BelowA 0 y 10 (kappa33 kappa32 n (n + 1) d) :=
    ((((belowAux_20 (by omega) (by omega) hn : BelowA 0 y 0 (2 ^ n)).mul hn0Aux).add (hn0Aux.pow 2)).add
      (hn0Aux.mul (((c 2).mul hd0Aux).mul (hd0Aux.add (c 1))))).mono (by decide)
  have hfactImpl : BelowA 0 y 0 n.factorial :=
    (belowAux_20 (by omega) (by omega) hn : BelowA 0 y 0 (n ^ n)).lam2 (Nat.factorial_le_pow n)
  have hsq := ((hn0Aux.add (hn0Aux.add (c 1))).add (c 2)).pow 2
  have hpre := ((((((hC3.add hCe).add (c 1)).mul hsq).mul (hd0Aux.add (c 1))).mul (hfactImpl.add (c 1))).mul (hs.add (c 1)))
  exact (hpre.up.up.up.up.mul ((ofNatH 1).add hBelowMemRange)).mono (by decide)
/-- 由整数约束推出BelowA。 -/
theorem belowBlockSize_2 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (ht : BelowA 0 y 0 t) :
    BelowA 4 y 380
      (kappa39 blockSizeAux_7 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 n d t) := by
  have c := @belowBelow 0 y hy
  have ofNatH := @belowBelow 4 y hy
  have hn0Aux : BelowA 0 y 0 n := belowAux_25 hn
  have hd0Aux : BelowA 0 y 0 d := belowAux_25 hd
  have hR : BelowA 0 y 0 ((n + 1) ^ n) := belowAux_20 (by omega) (by omega) hn
  have hnR : BelowA 0 y 10 (n + (n + 1) + 1) := ((hn0Aux.add (hn0Aux.add (c 1))).add (c 1)).mono (by decide)
  have hs : BelowA 0 y 10 (n ^ 2 * (t + 1) - 1) :=
    (((hn0Aux.pow 2).mul (ht.add (c 1))).lam2 (Nat.sub_le _ _)).mono (by decide)
  have hu : BelowA 0 y 20 (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1) :=
    ((((((c 2).mul hR).mul (hn0Aux.pow 2)).mul hnR).mul (ht.add (c 1))).lam2 (Nat.sub_le _ _)).mono (by decide)
  have hC3 : BelowA 0 y 12 (kappa34 n (n + 1) d) :=
    ((c 6).mul ((((hn0Aux.add (c 1)).pow 2).mul ((hd0Aux.add (c 1)).pow 2)).mul ((hR.add hd0Aux).add (c 2)))).mono
      (by decide)
  have hHcomm : BelowA 0 y 20 (kappa35 kappa34 n (n + 1) d) :=
    ((hn0Aux.mul hC3).add ((((c 16).mul (hR.add (c 1))).mul (belowAux_20 (by omega) (by omega) hn :
      BelowA 0 y 0 (2 ^ n))).mul ((hn0Aux.add (c 1)).pow 3))).mono (by decide)
  have hB : BelowA 0 y 40 ((kappa34 n (n + 1) d + kappa35 kappa34 n (n + 1) d + kappa36 d + 1) *
      (0 + 1) * (n + (n + 1) + 1) * (d + 1) * ((n + 1) ^ n + 1)) :=
    (((((((hC3.add hHcomm).add ((c 2).mul hd0Aux |>.add (c 2))).add (c 1)).mul ((c 0).add (c 1))).mul hnR).mul
      (hd0Aux.add (c 1))).mul (hR.add (c 1))).mono (by decide)
  have hG := belowBlockSize_6 hy hn hd hs hu
  exact ((((((c 8).mul (hn0Aux.pow 2)).mul (ht.add (c 1))).mul hB).up.up.up.up.mul (hG.add (ofNatH 1))).add
    (((belowAux_20 (by omega) (by omega) hn : BelowA 0 y 0 (4 ^ n)).mul hn0Aux).mul
      ((((c 2).mul (c 0)).add hn0Aux).add (c 1))).up.up.up.up).mono (by decide)
/-- 由整数约束推出BelowA。 -/
theorem belowBlockSize_3 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    BelowA 4 y 400 (kappa40 (kappa39 blockSizeAux_7 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36) n d 0) := by
  have c := @belowBelow 0 y hy
  have ht : BelowA 0 y 10 ((0 + 1) * (n.choose 2 + 1)) :=
    (((c 0).add (c 1)).mul ((belowAux_7 ((Nat.choose_le_two_pow n 2).trans
      (Nat.pow_le_pow_right two_pos hn)) : BelowA 0 y 0 (n.choose 2)).add (c 1))).mono (by decide)
  have hA := (belowBlockSize_2 (y := y + 10) (n := n) (d := d) (by omega) (by omega) (by omega) ht.isTranscendenceBasisA).belowAux_5
  exact ((hA.add (((belowBelow (h := 4) hy 2).mul (belowAux_25 hn)).mul (belowAux_25 hn)))).mono
    (by decide)
end ExplicitConstantsForm
end Arithmetic.Roth.Subspace
end

/-
Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Levent Alpöge
Readable edition, naming and organization by Andrew V. Sutherland.
Copyright 2026 Andrew V. Sutherland
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the License for the specific language governing permissions
and limitations under the License. Mathlib is separately licensed under Apache 2.0.
移植说明：按 4.36.0 的要求重组第三项目的证明，选取所需声明，改名并补充中文注释。
-/

/-!
# 有理数对的幂和相等时如何恢复两个坐标

原文件在 Arithmetic/project-03/src/P。M89084 的三个定义说明所需的数论估计，
M15143 将其用于整数，再清除分母。原命名空间 w439130.v648205.w308999 在此为
Arithmetic.DeductionA.RationalValues。各条声明注明原名，未引入无关的双射问题。

给定非平凡的碰撞，把四项都移到等号左边。若没有消失的真子和，去掉最大公因数
后应用根基界。素数只来自底数或系数三，所以根基至多为 3M⁴，其中 M 是最大底数的
绝对值。这样便能把原来的 n 次幂控制在常数倍的十六次幂以内。
-/

namespace Arithmetic.DeductionA.RationalValues

/- P.M89084 -/
/-- 从严格下界 N 起，所有更大的奇次幂都能区分任意两个有理数对。 原编号 w061301。 -/
def InjectiveAbove (N : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → N < n →
    Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

/-- 本原三项或四项零和的根基界。要求任意非空真子和都不为零。
每个坐标的绝对值至多是根基的四次幂乘以固定常数 exp A。 原编号 w487288。 -/
def ShortSumBound (A : ℕ) : Prop := ∀ (r : ℕ) (x : Fin r → ℤ), r = 3 ∨ r = 4 → ∑ i, x i = 0 →
  (∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) → Finset.univ.gcd x = 1 →
    ∀ i, |(x i : ℝ)| ≤ Real.exp A * (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ 4

/-- 证明单射性所需的归约。指数超过 24 + 2A 时，短零和的根基界可以排除所有非平凡碰撞。 原编号 w349447。 -/
def CollisionReduction : Prop := ∀ A : ℕ, ShortSumBound A → InjectiveAbove (24 + 2 * A)

/- P.M15143 -/

/-- 绝对值不超过一的整数只有三个。奇次幂在这三个点都等于原数。 原编号 w697995。 -/
theorem oddPowerOfSmallInt {n : ℕ} (hn : Odd n) {x : ℤ} (hx : |x| ≤ 1) : x ^ n = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hn0 : n ≠ 0 := hn.pos.ne'
  interval_cases x
  · exact hn.neg_one_pow
  · exact zero_pow hn0
  · exact one_pow n

/-- 若 n 至少为二，则等式 xⁿ = 3yⁿ 迫使 y 为零。
否则两边的三进赋值除以 n 所得的余数分别为零和一。 原编号 w180286。 -/
theorem threeTimesPowerObstruction {n : ℕ} (hn : 2 ≤ n) {x y : ℤ} (h : x ^ n = 3 * y ^ n) :
    y = 0 := by
  by_contra hy
  have hN : x.natAbs ^ n = 3 * y.natAbs ^ n := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs h
  have hy' : y.natAbs ^ n ≠ 0 := pow_ne_zero n (Int.natAbs_ne_zero.2 hy)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

  -- 对绝对值等式取三进赋值。乘以三恰好让赋值增加一。
  have hVal := congrArg (multiplicity (3 : ℕ)) hN
  rw [Nat.multiplicity_pow, Nat.multiplicity_mul (show (3 : ℕ) ≠ 0 by norm_num) hy', Nat.multiplicity_pow,
    Nat.Prime.multiplicity_self] at hVal
  have h1 := congrArg (· % n) hVal
  simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 1 < n by omega)] at h1
  omega

/-- 三项零和中各项非零时，二项和是剩下一项的相反数，故所有非空真子和都非零。 原编号 w915860。 -/
theorem nonvanishingTriple (y : Fin 3 → ℤ) (hs : ∑ i, y i = 0) (hy : ∀ i, y i ≠ 0) :
    ∀ I : Finset (Fin 3), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, y i ≠ 0 := by
  intro I hI hU
  rw [Fin.sum_univ_three] at hs
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have key : ∑ i ∈ I, y i = ∑ i, if i ∈ I then y i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [key, Fin.sum_univ_three]
  by_cases a0 : (0 : Fin 3) ∈ I <;> by_cases a1 : (1 : Fin 3) ∈ I <;>
    by_cases a2 : (2 : Fin 3) ∈ I <;> simp only [a0, a1, a2, ↓reduceIte] <;>
    first
    | omega
    | (exfalso; obtain ⟨x, hx⟩ := hI; fin_cases x <;> simp_all; done)
    | (refine absurd (Finset.eq_univ_of_forall ?_) hU; intro x; fin_cases x <;> simp_all)

/-- 四项零和还须检查二项和。取补集后只须检查含第零项的三种二项和。 原编号 w372530。 -/
theorem nonvanishingQuadruple (y : Fin 4 → ℤ) (hs : ∑ i, y i = 0) (hy : ∀ i, y i ≠ 0)
    (h01 : y 0 + y 1 ≠ 0) (h02 : y 0 + y 2 ≠ 0) (h03 : y 0 + y 3 ≠ 0) :
    ∀ I : Finset (Fin 4), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, y i ≠ 0 := by
  intro I hI hU
  rw [Fin.sum_univ_four] at hs
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  have key : ∑ i ∈ I, y i = ∑ i, if i ∈ I then y i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [key, Fin.sum_univ_four]
  by_cases a0 : (0 : Fin 4) ∈ I <;> by_cases a1 : (1 : Fin 4) ∈ I <;>
    by_cases a2 : (2 : Fin 4) ∈ I <;> by_cases a3 : (3 : Fin 4) ∈ I <;>
    simp only [a0, a1, a2, a3, ↓reduceIte] <;>
    first
    | omega
    | (exfalso; obtain ⟨x, hx⟩ := hI; fin_cases x <;> simp_all; done)
    | (refine absurd (Finset.eq_univ_of_forall ?_) hU; intro x; fin_cases x <;> simp_all)

/-- 设各系数都整除三，且底数没有公共素因子。对无消失子和的三项或四项关系，
最大底数 M 若至少为二，根基界给出的增长率将小于 Mⁿ 的增长率。 原编号 w690467。 -/
theorem smallBasesOfPrimitiveRelation {A n r : ℕ} (hT : ShortSumBound A) (hn : 24 + 2 * A < n) (hr : r = 3 ∨ r = 4)
    (z s : Fin r → ℤ) (hs : ∀ i, s i ∣ 3) (hs0 : ∀ i, s i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hsum : ∑ i, s i * z i ^ n = 0)
    (hSubsum : ∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, s i * z i ^ n ≠ 0)
    (hH : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ z i) → False) : ∀ i, |z i| ≤ 1 := by
  have hr4 : r ≤ 4 := by omega
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩

  -- 若所有 n 次幂有公共素因子，该素数也整除每个底数。
  have hG : Finset.univ.gcd (fun i => z i ^ n) = 1 := by
    obtain ⟨G, hGdef⟩ : ∃ G, G = Finset.univ.gcd (fun i => z i ^ n) := ⟨_, rfl⟩
    rw [← hGdef]
    have hGnorm : normalize G = G := by rw [hGdef]; exact Finset.normalize_gcd
    have hGnonneg : 0 ≤ G := Int.nonneg_of_normalize_eq_self hGnorm
    by_contra hne
    have hAbs : G.natAbs ≠ 1 := by
      intro h1
      apply hne
      have h2 := Int.natAbs_of_nonneg hGnonneg
      rw [h1] at h2
      exact_mod_cast h2.symm
    obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd hAbs
    refine hH p hp fun i => ?_
    have h3 : G ∣ z i ^ n := by rw [hGdef]; exact Finset.gcd_dvd (Finset.mem_univ i)
    exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow ((Int.natCast_dvd.2 hpG).trans h3)

  -- 加上系数后出现的新公因数只可能整除三。
  obtain ⟨g, hgdef⟩ : ∃ g, g = Finset.univ.gcd (fun i => s i * z i ^ n) := ⟨_, rfl⟩
  have hg3 : g ∣ 3 := by
    have h3 : Finset.univ.gcd (fun i => 3 * z i ^ n) = 3 := by
      rw [Finset.gcd_mul_left, hG, mul_one, Int.normalize_of_nonneg (by norm_num)]
    rw [← h3, hgdef]
    exact Finset.dvd_gcd fun i _ =>
      (Finset.gcd_dvd (Finset.mem_univ i)).trans (mul_dvd_mul_right (hs i) _)
  have hgn : normalize g = g := by rw [hgdef]; exact Finset.normalize_gcd
  have hdvd : ∀ i, g ∣ s i * z i ^ n := fun i => by
    rw [hgdef]; exact Finset.gcd_dvd (Finset.mem_univ i)
  have hy0 : ∀ i, s i * z i ^ n ≠ 0 := fun i => mul_ne_zero (hs0 i) (pow_ne_zero _ (hz i))
  have hg0 : g ≠ 0 := by
    intro h
    have h1 := hdvd ⟨0, by omega⟩
    rw [h, zero_dvd_iff] at h1
    exact hy0 _ h1
  have hgpos : 0 < g := lt_of_le_of_ne (Int.nonneg_of_normalize_eq_self hgn) (Ne.symm hg0)
  have hgle : g ≤ 3 := Int.le_of_dvd (by norm_num) hg3

  -- 逐坐标除以 g 得到本原向量 x。乘回 g 验证总和与真子和的条件保持不变。
  obtain ⟨x, hxdef⟩ : ∃ x : Fin r → ℤ, x = fun i => s i * z i ^ n / g := ⟨_, rfl⟩
  have hyx : ∀ i, s i * z i ^ n = g * x i := fun i => by
    rw [hxdef]; exact (Int.mul_ediv_cancel' (hdvd i)).symm
  have hxsum : ∑ i, x i = 0 := by
    have h1 : g * ∑ i, x i = 0 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun i _ => (hyx i).symm).trans hsum
    exact (mul_eq_zero.1 h1).resolve_left hg0
  have hxSubsum : ∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0 := by
    intro I hI hU h0
    apply hSubsum I hI hU
    have h1 : g * ∑ i ∈ I, x i = ∑ i ∈ I, s i * z i ^ n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (hyx i).symm
    rw [← h1, h0, mul_zero]

  -- 把每个分量的公因数 g 提到最大公因数之外，消去非零的 g。
  have hxg : Finset.univ.gcd x = 1 := by
    have h1 : Finset.univ.gcd (fun i => g * x i) = normalize g * Finset.univ.gcd x :=
      Finset.gcd_mul_left
    have h2 : Finset.univ.gcd (fun i => g * x i) = g := by
      exact (Finset.gcd_congr rfl fun i _ => (hyx i).symm).trans hgdef.symm
    rw [h2, hgn] at h1
    exact mul_left_cancel₀ hg0 (h1.symm.trans (mul_one g).symm)

  -- 反设最大绝对值至少为二。接下来的比较在实数中进行。
  obtain ⟨i0, hmax⟩ := Finite.exists_max fun i => |z i|
  intro i
  refine (hmax i).trans ?_
  by_contra hM
  push Not at hM
  have h2int : (2 : ℤ) ≤ |z i0| := by linarith [Int.add_one_le_of_lt hM]
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = |(z i0 : ℝ)| := ⟨_, rfl⟩
  have hM2 : (2 : ℝ) ≤ M := by rw [hMdef, ← Int.cast_abs]; exact_mod_cast h2int
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMle : ∀ j, |(z j : ℝ)| ≤ M := fun j => by
    rw [hMdef, ← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hmax j

  -- 在最大坐标应用根基界，并追踪约分后每个素因子的来源。
  have hTi := hT r x hr hxsum hxSubsum hxg i0
  have hP0 : (3 * ∏ j, z j) ≠ 0 :=
    mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.2 fun j _ => hz j)
  have hsub : (∏ j, x j).natAbs.primeFactors ⊆ (3 * ∏ j, z j).natAbs.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    obtain ⟨hpp, hpdvd, -⟩ := hp
    refine ⟨hpp, ?_, Int.natAbs_ne_zero.2 hP0⟩
    have hpprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hpp
    have h1 : (p : ℤ) ∣ ∏ j, s j * z j ^ n :=
      (Int.natCast_dvd.2 hpdvd).trans
        (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ⟨g, by rw [hyx j]; ring⟩)
    obtain ⟨j, -, hj⟩ := hpprime.exists_mem_finset_dvd h1
    apply Int.natCast_dvd.1
    rcases hpprime.dvd_or_dvd hj with h | h
    · exact (h.trans (hs j)).mul_right _
    · exact ((hpprime.dvd_of_dvd_pow h).trans (Finset.dvd_prod_of_mem z (Finset.mem_univ j))).mul_left _

  -- 根基中的每个素数只出现一次，因此根基整除三乘以各底数的乘积。
  have hrad : ∏ p ∈ (∏ j, x j).natAbs.primeFactors, p ≤ (3 * ∏ j, z j).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hP0)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
  have hρ : ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) ≤ 3 * M ^ 4 := by
    calc ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)
        = ((∏ p ∈ (∏ j, x j).natAbs.primeFactors, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (((3 * ∏ j, z j).natAbs : ℕ) : ℝ) := by exact_mod_cast hrad
      _ = 3 * ∏ j, |(z j : ℝ)| := by
          rw [Nat.cast_natAbs]; push_cast; rw [abs_mul, Finset.abs_prod]; norm_num
      _ ≤ 3 * ∏ _j : Fin r, M := by
          gcongr with j
          exact hMle j
      _ = 3 * M ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ 3 * M ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hr4) (by norm_num)

  -- 从 g ≤ 3 和非零整系数的绝对值至少为一，恢复对 Mⁿ 的上界。
  have hMpow : M ^ n ≤ 3 * |(x i0 : ℝ)| := by
    have e : (s i0 : ℝ) * (z i0 : ℝ) ^ n = (g : ℝ) * (x i0 : ℝ) := by exact_mod_cast hyx i0
    have e' : |(s i0 : ℝ)| * M ^ n = (g : ℝ) * |(x i0 : ℝ)| := by
      rw [hMdef, ← abs_pow, ← abs_mul, e, abs_mul,
        abs_of_pos (by exact_mod_cast hgpos : (0 : ℝ) < g)]
    have hs1 : (1 : ℝ) ≤ |(s i0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (hs0 i0)
    have hgcast : (g : ℝ) ≤ 3 := by exact_mod_cast hgle
    have hnonneg : 0 ≤ M ^ n := by positivity
    calc M ^ n = 1 * M ^ n := (one_mul _).symm
      _ ≤ |(s i0 : ℝ)| * M ^ n := mul_le_mul_of_nonneg_right hs1 hnonneg
      _ = g * |(x i0 : ℝ)| := e'
      _ ≤ 3 * |(x i0 : ℝ)| := mul_le_mul_of_nonneg_right hgcast (abs_nonneg _)

  -- 将 exp A 放大到 4ᴬ。系数三的五次幂为二百四十三。
  have hE : Real.exp (A : ℝ) ≤ 4 ^ A := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) A
  have hupper : M ^ n ≤ 243 * (4 ^ A * M ^ 16) := by
    have h1 : |(x i0 : ℝ)| ≤ Real.exp A * (3 * M ^ 4) ^ 4 :=
      hTi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ 4)
        (Real.exp_pos _).le)
    have h2 : Real.exp A * M ^ 16 ≤ 4 ^ A * M ^ 16 := mul_le_mul_of_nonneg_right hE (by positivity)
    calc M ^ n ≤ 3 * (Real.exp A * (3 * M ^ 4) ^ 4) := hMpow.trans (by linarith)
      _ = 243 * (Real.exp A * M ^ 16) := by ring
      _ ≤ 243 * (4 ^ A * M ^ 16) := by linarith

  -- 另一方面 n − 16 至少是 9 + 2A，而二的九次幂已经超过二百四十三。
  have hlower : 512 * (4 ^ A * M ^ 16) ≤ M ^ n := by
    have h1 : (2 : ℝ) ^ (9 + 2 * A) ≤ M ^ (n - 16) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) hM2 _)
    have h2 : (2 : ℝ) ^ (9 + 2 * A) = 512 * 4 ^ A := by rw [pow_add, pow_mul]; norm_num
    calc 512 * (4 ^ A * M ^ 16) = 2 ^ (9 + 2 * A) * M ^ 16 := by rw [h2]; ring
      _ ≤ M ^ (n - 16) * M ^ 16 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M ^ n := pow_sub_mul_pow M (by omega)
  have hK : 0 < 4 ^ A * M ^ 16 := by positivity
  linarith

/-- 三项关系中无需另验真子和。将非零项条件传给三项零和引理即可。 原编号 w132494。 -/
theorem smallBasesOfTriple {A n : ℕ} (hT : ShortSumBound A) (hn : 24 + 2 * A < n) (z s : Fin 3 → ℤ)
    (hs : ∀ i, s i ∣ 3) (hs0 : ∀ i, s i ≠ 0) (hz : ∀ i, z i ≠ 0) (hsum : ∑ i, s i * z i ^ n = 0)
    (hH : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ z i) → False) : ∀ i, |z i| ≤ 1 :=
  smallBasesOfPrimitiveRelation hT hn (Or.inl rfl) z s hs hs0 hz hsum
    (nonvanishingTriple _ hsum fun i => mul_ne_zero (hs0 i) (pow_ne_zero _ (hz i))) hH

/-- 本原整数解必须逐坐标相等。先排除成对消去的情形，然后按有无零坐标调用三项或四项界。 原编号 w450191。 -/
theorem primitiveCollision {A n : ℕ} (hT : ShortSumBound A) (hn : 24 + 2 * A < n) (hodd : Odd n)
    {a b c e : ℤ} (h : a ^ n + 3 * b ^ n = c ^ n + 3 * e ^ n)
    (hH : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → (p : ℤ) ∣ c → (p : ℤ) ∣ e → False) :
    a = c ∧ b = e := by
  have hinj : Function.Injective fun t : ℤ => t ^ n := hodd.strictMono_pow.injective
  have hn2 : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have z0 : (0 : ℤ) ^ n = 0 := zero_pow hn0

  -- 奇次幂严格递增。已有一对坐标相等时，可直接消去它并恢复另一对。
  by_cases hac : a = c
  · subst hac
    exact ⟨rfl, hinj (by linarith : b ^ n = e ^ n)⟩
  by_cases hbe : b = e
  · subst hbe
    exact absurd (hinj (by linarith : a ^ n = c ^ n)) hac
  have hPowNe : a ^ n ≠ c ^ n := fun h' => hac (hinj h')

  -- 若一侧的和为零，三进赋值迫使两侧的两个坐标同时为零。
  have hValue : a ^ n + 3 * b ^ n ≠ 0 := by
    intro h0
    have hb : b = 0 := neg_eq_zero.1
      (threeTimesPowerObstruction (x := a) hn2 (by rw [hodd.neg_pow]; linarith))
    have he : e = 0 := neg_eq_zero.1
      (threeTimesPowerObstruction (x := c) hn2 (by rw [hodd.neg_pow]; linarith))
    subst hb he
    exact hac (((pow_eq_zero_iff hn0).1 (by linarith)).trans ((pow_eq_zero_iff hn0).1 (by linarith)).symm)

  -- 交叉配对的消去同样违反三进赋值条件。
  have hCross : a ^ n ≠ 3 * e ^ n := by
    intro h0
    have he : e = 0 := threeTimesPowerObstruction hn2 h0
    have hb : b = 0 := threeTimesPowerObstruction (x := c) hn2 (by subst he; linarith)
    subst hb he
    exact hac (((pow_eq_zero_iff hn0).1 (by linarith)).trans ((pow_eq_zero_iff hn0).1 (by linarith)).symm)
  have hSmall : |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧ |e| ≤ 1 := by

    -- 依次处理四种零坐标。删去零项不会改变公共素因子的集合。
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b ≠ 0 := by rintro rfl; exact hValue (by linarith)
      have hc0 : c ≠ 0 := by rintro rfl; exact hac rfl
      have he0 : e ≠ 0 := by rintro rfl; exact hCross (by linarith)
      have hL := smallBasesOfTriple hT hn ![b, c, e] ![3, -1, -3]
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp [hb0, hc0, he0])
        (by simp [Fin.sum_univ_three]; linarith)
        (fun p hp hd => hH p hp (dvd_zero _) (by simpa using hd 0) (by simpa using hd 1)
          (by simpa using hd 2))
      exact ⟨by simp, by simpa using hL 0, by simpa using hL 1, by simpa using hL 2⟩
    by_cases hb0 : b = 0
    · subst hb0
      have hc0 : c ≠ 0 := by rintro rfl; exact hCross (by linarith)
      have he0 : e ≠ 0 := by rintro rfl; exact hbe rfl
      have hL := smallBasesOfTriple hT hn ![a, c, e] ![1, -1, -3]
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp [ha0, hc0, he0])
        (by simp [Fin.sum_univ_three]; linarith)
        (fun p hp hd => hH p hp (by simpa using hd 0) (dvd_zero _) (by simpa using hd 1)
          (by simpa using hd 2))
      exact ⟨by simpa using hL 0, by simp, by simpa using hL 1, by simpa using hL 2⟩
    by_cases hc0 : c = 0
    · subst hc0
      have he0 : e ≠ 0 := by rintro rfl; exact hValue (by linarith)
      have hL := smallBasesOfTriple hT hn ![a, b, e] ![1, 3, -3]
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp [ha0, hb0, he0])
        (by simp [Fin.sum_univ_three]; linarith)
        (fun p hp hd => hH p hp (by simpa using hd 0) (by simpa using hd 1) (dvd_zero _)
          (by simpa using hd 2))
      exact ⟨by simpa using hL 0, by simpa using hL 1, by simp, by simpa using hL 2⟩
    by_cases he0 : e = 0
    · subst he0
      have hL := smallBasesOfTriple hT hn ![a, b, c] ![1, 3, -1]
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp [ha0, hb0, hc0])
        (by simp [Fin.sum_univ_three]; linarith)
        (fun p hp hd => hH p hp (by simpa using hd 0) (by simpa using hd 1) (by simpa using hd 2)
          (dvd_zero _))
      exact ⟨by simpa using hL 0, by simpa using hL 1, by simpa using hL 2, by simp⟩

    -- 现在四项都非零。逐个验证含第一项的三个二项和不会消失。
    have hsum : ∑ i, (![1, 3, -1, -3] : Fin 4 → ℤ) i * (![a, b, c, e] : Fin 4 → ℤ) i ^ n = 0 := by
      simp [Fin.sum_univ_four]; linarith
    have hL := smallBasesOfPrimitiveRelation hT hn (Or.inr rfl) ![a, b, c, e] ![1, 3, -1, -3]
      (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp [ha0, hb0, hc0, he0]) hsum
      (nonvanishingQuadruple _ hsum (fun i => by fin_cases i <;> simp [ha0, hb0, hc0, he0, hn0])
        (by simp; intro h'; exact hValue (by linarith))
        (by simp; intro h'; exact hPowNe (by linarith))
        (by simp; intro h'; exact hCross (by linarith)))
      (fun p hp hd => hH p hp (by simpa using hd 0) (by simpa using hd 1) (by simpa using hd 2)
        (by simpa using hd 3))
    exact ⟨by simpa using hL 0, by simpa using hL 1, by simpa using hL 2, by simpa using hL 3⟩

  -- 每个坐标已在闭区间内，去掉奇次幂。a − c 是三的倍数且绝对值至多为二。
  obtain ⟨h1, h2, h3, h4⟩ := hSmall
  rw [oddPowerOfSmallInt hodd h1, oddPowerOfSmallInt hodd h2,
    oddPowerOfSmallInt hodd h3, oddPowerOfSmallInt hodd h4] at h
  obtain ⟨h1l, h1u⟩ := abs_le.1 h1
  obtain ⟨h3l, h3u⟩ := abs_le.1 h3
  exact absurd (by omega) hac

/-- 从一般整数解中提取最大公因数。方程齐次，约去其 n 次幂后便得到本原解。 原编号 w372016。 -/
theorem integerCollision {A n : ℕ} (hT : ShortSumBound A) (hn : 24 + 2 * A < n)
    (hodd : Odd n) {a b c e : ℤ} (h : a ^ n + 3 * b ^ n = c ^ n + 3 * e ^ n) : a = c ∧ b = e := by
  by_cases hall : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hall
    exact ⟨rfl, rfl⟩

  -- 四个坐标并非同时为零，因此提取出的最大公因数非零。
  obtain ⟨G, hG⟩ : ∃ G, G = Finset.univ.gcd (![a, b, c, e] : Fin 4 → ℤ) := ⟨_, rfl⟩
  obtain ⟨w, hw, hw1⟩ :=
    Finset.extract_gcd (s := Finset.univ) (![a, b, c, e] : Fin 4 → ℤ) Finset.univ_nonempty
  rw [← hG] at hw
  have ha : a = G * w 0 := by simpa using hw 0 (Finset.mem_univ _)
  have hb : b = G * w 1 := by simpa using hw 1 (Finset.mem_univ _)
  have hc : c = G * w 2 := by simpa using hw 2 (Finset.mem_univ _)
  have he : e = G * w 3 := by simpa using hw 3 (Finset.mem_univ _)
  have hGne : G ≠ 0 := by
    rintro rfl
    exact hall ⟨by simpa using ha, by simpa using hb, by simpa using hc, by simpa using he⟩
  rw [ha, hb, hc, he] at h

  -- 利用齐次性消去 Gⁿ，所得四元组的最大公因数为一。
  have hw' : w 0 ^ n + 3 * w 1 ^ n = w 2 ^ n + 3 * w 3 ^ n :=
    mul_left_cancel₀ (pow_ne_zero n hGne) (by linear_combination h)
  have hH : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ w 0 → (p : ℤ) ∣ w 1 → (p : ℤ) ∣ w 2 →
      (p : ℤ) ∣ w 3 → False := by
    intro p hp h0 h1 h2 h3
    have hd : (p : ℤ) ∣ Finset.univ.gcd w := Finset.dvd_gcd fun i _ => by
      fin_cases i
      exacts [h0, h1, h2, h3]
    rw [hw1] at hd
    have hpdvd : p ∣ 1 := by exact_mod_cast hd
    exact hp.not_dvd_one hpdvd
  obtain ⟨hw02, h13⟩ := primitiveCollision hT hn hodd hw' hH
  exact ⟨by rw [ha, hc, hw02], by rw [hb, he, h13]⟩

/-- 若有理数的分母整除 m，则将它乘以 m 就得到整数。 原编号 w242572。 -/
theorem clearDenominator (q : ℚ) {m : ℤ} (h : (q.den : ℤ) ∣ m) : ∃ k : ℤ, (k : ℚ) = q * m := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨q.num * t, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

/-- 四个分母的乘积是公共分母。齐次化后用整数结论，最后在有理数域中约去此非零因子。 原编号 w462419。 -/
theorem injectiveOfShortSumBound : CollisionReduction := by
  intro A hT n hodd hn ⟨u, v⟩ ⟨u', v'⟩ hzw
  simp only at hzw

  -- 用四个分母的乘积 D 取得四个整数坐标。
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (u.den : ℤ) * v.den * u'.den * v'.den := ⟨_, rfl⟩
  have hD0 : (D : ℚ) ≠ 0 := by simp [hD]
  obtain ⟨a, ha⟩ := clearDenominator u (m := D)
    (by rw [hD]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  obtain ⟨b, hb⟩ := clearDenominator v (m := D)
    (by rw [hD]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  obtain ⟨c, hc⟩ := clearDenominator u' (m := D)
    (by rw [hD]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨e, he⟩ := clearDenominator v' (m := D) (by rw [hD]; exact dvd_mul_left _ _)

  -- 将原等式乘以 Dⁿ，并利用整数到有理数的嵌入是单射。
  have hint : a ^ n + 3 * b ^ n = c ^ n + 3 * e ^ n := by
    have h1 : (a : ℚ) ^ n + 3 * (b : ℚ) ^ n = (c : ℚ) ^ n + 3 * (e : ℚ) ^ n := by
      rw [ha, hb, hc, he]
      linear_combination (D : ℚ) ^ n * hzw
    exact_mod_cast h1
  obtain ⟨hac, hbe⟩ := integerCollision hT hn hodd hint
  have h1 : u * D = u' * D := by rw [← ha, ← hc, hac]
  have h2 : v * D = v' * D := by rw [← hb, ← he, hbe]
  exact Prod.ext (mul_right_cancel₀ hD0 h1) (mul_right_cancel₀ hD0 h2)

end Arithmetic.DeductionA.RationalValues

/-
Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Levent Alpöge
Readable edition, naming and organization by Andrew V. Sutherland.
Copyright 2026 Andrew V. Sutherland
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the License for the specific language governing permissions
and limitations under the License. Mathlib is separately licensed under Apache 2.0.
移植说明：按 4.36.0 的要求重组第三项目的证明，选取所需声明，改名并补充中文注释。
-/

/-!
# 从多项根基不等式推出幂和的显式单射性

源文件 Arithmetic/project-03/src/P/M12871.lean。M15143 提供碰撞归约。
M22364 的 w658676 即 corollariesExp 将一般估计转化为整数的根基估计。
其中所用的两个输入来自 M23531 的 w358349 即 natAbsForallFinTwo，
以及 M32891 的 w397538 即 natAbsProdNeZeroIff。
M15024 中的 w582772 即 blockSizeAux_4 给出具体估计，其 w645837
即 ExplicitConstantsForm.belowBlockSize_3 控制估计中的常数。
原命名空间 w439130.v648205.w308999 对应 Arithmetic.DeductionA.RationalValues。

给定六层幂塔的底值 z ≥ 421，把它写成 y + 400 + 1。由于 y ≥ 20，
三项、四项所需的常数都可用底值 y + 400 的六层幂塔控制。
再把底值升高一，即可使指数满足碰撞归约需要的严格不等式。
-/

/- P.M12871 -/
namespace Arithmetic.DeductionA.RationalValues
open Arithmetic.Roth.Subspace Arithmetic.E.LamStmt

/-- 从底值 z 连续六次取二的幂。满足这个下界的每个奇数 n 都给出单射。 原编号 w920831。 -/
def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

/-- 把多项根基不等式限制到三个或四个整数之和。此时根基的指数可统一放大到四。 原编号 w634733。 -/
theorem shortSumBoundOfManyTermAbc {A : ℕ → ℕ → ℕ → ℕ} (hA : ManyTermAbcWith A)
    {B : ℕ} (hB : ∀ n ≤ 3, A n 1 0 ≤ B) : ShortSumBound B := by
  intro r x hr hsum hSubsum hg i

  -- 一般公式以项数减一为参数。三项与四项分别给出 n = 2 和 n = 3。
  obtain ⟨n, rfl, two, three⟩ : ∃ n, r = n + 1 ∧ 2 ≤ n ∧ n ≤ 3 := ⟨r - 1, by omega, by omega, by omega⟩

  -- 取误差参数为零，使根基的实指数成为自然数。
  have h := corollariesExp hA natAbsProdNeZeroIff natAbsForallFinTwo
    n 0 two x hsum hg hSubsum i

  -- 把整数根基的实数像写成不同素因子的实数乘积。
  have hR : ((AbcStatement.naturalRadical (∏ j, x j).natAbs : ℕ) : ℝ) =
      ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h

  -- 根基至少为一，故将指数放大到四只会增大上界。
  have one : (1 : ℝ) ≤ ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.2 (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have four : n.choose 2 + 1 ≤ 4 := Nat.succ_le_succ (Nat.choose_le_choose 2 three)
  exact h.trans (mul_le_mul (Real.exp_le_exp.2 (Nat.cast_le.2 (hB n three))) (pow_le_pow_right₀ one four)
    (by positivity) (Real.exp_pos _).le)

/-- 内层参数至少为二时，升高一单位可使双重指数超过原值的两倍再加二十四。 原编号 w389733。 -/
theorem doublePowerGap {u v : ℕ} (two : 2 ≤ u) (lt : u + 1 ≤ v) : 24 + 2 * 2 ^ 2 ^ u < 2 ^ 2 ^ v := by

  -- 由 v ≥ u + 1 得到 2ᵛ 至少比 2ᵘ 大二，外层的幂因而至少乘以四。
  have h₁ : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos two
  have h₂ : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right two_pos lt
  have h₃ : 2 ^ 4 ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right two_pos h₁
  have h₄ : 2 ^ (2 ^ u + 2) ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at h₄
  omega

/-- 对迭代次数归纳，将二次幂函数的反复作用改写成递归定义的二底幂塔。 原编号 w168711。 -/
theorem iteratePowTwoEqTower (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = AbcStatement.tower h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, AbcStatement.tower]

/-- 取底值不小于四百二十一。先借四层幂塔控制多项根基界的常数，再用外面两层吸收归约的开销。 原编号 w711713。 -/
theorem injectiveFrom (z : ℕ) (hz : 421 ≤ z) : InjectiveFrom z := fun n odd le => by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 400 + 1 := ⟨z - 401, by omega⟩

  -- 在数域次数为一、误差参数为零处使用显式估计。四层幂塔外再取两次二的幂。
  refine injectiveOfShortSumBound (2 ^ 2 ^ AbcStatement.tower 4 (y + 400))
    (shortSumBoundOfManyTermAbc
      (computableCond_5 blockSizeAux_4 singletonNonemptyCard haveISucc listHeightUnfold iSupNonnegUnfold)
      fun m hm => ExplicitConstantsForm.belowBlockSize_3 (by omega) (by omega) (by omega)) n odd ?_

  -- 只展开幂塔最外面的两层，用双重指数的严格间隙完成比较。
  rw [iteratePowTwoEqTower, AbcStatement.tower, AbcStatement.tower] at le
  exact (doublePowerGap (le_trans (by omega) (yLeTower 4 (y + 400)))
    (towerBoundAux_2 4 (y + 400) 1)).trans_le le

/-- 取底值四百二十一，恰好得到原项目的显式单射性。 原编号 w884596。 -/
theorem fueterPolyaExplicit : InjectiveFrom 421 := injectiveFrom 421 le_rfl

end Arithmetic.DeductionA.RationalValues
