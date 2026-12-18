import Conjectures.Goldbach.AlreadFourTerm.Abc.ArithmeticConstants
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.EliminationBounds
import Conjectures.Goldbach.AlreadFourTerm.Higher.PositiveCharacteristic
import Conjectures.Goldbach.AlreadFourTerm.Higher.TangentSizes
import Conjectures.Goldbach.AlreadFourTerm.Higher.TensorDerivatives
import Conjectures.Goldbach.AlreadFourTerm.Higher.WittTaylorTransfer


/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M28497 -/
/- WittVectorDivisibility · 控制 Witt 向量的整除性。选取足够分离的权重，将低次整系数关系与局部估计合并。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld.w067918
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.submoduleMatrix.v542217
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V.v801307 Arithmetic.V.v801307.w739217 Arithmetic.V.v801307.w715458
open Arithmetic.V.v801307.w331017 Arithmetic.V.w618655.MatFld

private theorem w486352 {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : w094033 κ R y) (hR : R ≤ R') : w094033 κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩

set_option maxHeartbeats 700000 in
theorem w392725 (w392772 : w041269) {G : ℕ → ℕ} (hG : ValH G)
    (wide : w247575 G) (algebra : w615660 G) (short : w207829 G)
    (bound : w709533 G) {γ α β σ : Type} [Finite γ] [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (u : α) {n k d a a' κ E g addSubgroupLam W₀ w369169 T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (w209972 σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g) (w931121 : a + E ≤ g) (hκ : κ ≤ g)
    (hden : BddDegA g den) (hnum : ∀ l, BddDegA g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrrAux : r ≤ r₁) (short3 : (short d (w209972 σ κ)).choose ≤ addSubgroupLam) (monic36 : W₀ = κ * k + addSubgroupLam + 2)
    (hSumMemRange : w369169 = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * w369169 + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * w369169 + W₀ + Fintype.card (w209972 σ κ) * W₀ +
      (Fintype.card (w209972 σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (w660213 : 0 < k')
    (kAux : 0 < ρ) (algMap148 : ρ ≤ 1) (algebraMapAux_170 : ρ ≤ r / (4 * (addSubgroupLam + 1)))
    (w499485 : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (w821099 : ρ ≤ (wide d (v409706 α β (w209972 σ κ))
      (β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ)) n (d + 1) k' hn w660213).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      w980936 den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * intHt (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
        w445050 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        w363468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      w094033 κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M hptAux hγ' hu hK
  have := Fintype.ofFinite σ
  have bGt := w692435
  obtain ⟨w958743, hN₀⟩ := bound γ α den g hden
  have hbq := fun q => bound γ (v409706 α β (w209972 σ κ))
    (w824710 den num e u a E Subtype.val q) (g + 1)
    (w595856 den num e u Subtype.val hg1 w931121 hκ (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (w209972 σ κ)).choose_spec
  generalize (short d (w209972 σ κ)).choose = CsA at short3 hC
  obtain ⟨w846097, w193087⟩ :=
    (wide d (v409706 α β (w209972 σ κ))
      (β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ)) n (d + 1) k' hn w660213).choose_spec
  generalize (wide d (v409706 α β (w209972 σ κ))
    (β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ)) n (d + 1) k' hn w660213).choose = ρ'
    at w821099 w846097 w193087
  classical
  have w953708 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le w846097) (Nat.cast_nonneg _)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' w821099
  have hgk : g + 1 ≤ k' := by have := w833966 hG (g + 1); omega
  set m := Fintype.card (w209972 σ κ) with hm
  by_contra w864593
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (bGt F).1
  have w298106 : 1 ≤ ρ * J := hOneLeLogDiscr.trans hptAux.discr
  have hJ0Aux : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h kAux.le
    linarith
  have w224490 : ρ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le algMap148
  have hJ1 : 1 ≤ J := w298106.trans w224490
  have w036293 : logDiscr F ≤ J := hptAux.discr.trans w224490
  have hform : ¬ w094033 κ (r * J) fun i => z (.inl (e i)) := fun h =>
    w864593 (w486352 h (mul_le_mul_of_nonneg_right hrrAux hJ0Aux.le))
  have hd1Aux : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have w168132 : k ≤ k' := by omega
  have w697104 : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have w579332 : ∀ l, varLocalHeight (z l) ≤ k * J := fun l =>
    (hptAux.size l).1.trans (mul_le_mul_of_nonneg_right (hptAux.size l).2 hJ0Aux.le)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (valueNonneg_7 bGt (z l)).trans (hptAux.size l).1) hJ0Aux
  set D : 𝓞 F := w021680 c (z ∘ Sum.inl) den with hD
  have w313210 : eval (z ∘ Sum.inl) (specialize c den) = D := w133095 c _ den
  have hD0 : D ≠ 0 := hptAux.w330723
  have w428043 : varLocalHeight D ≤ G g * ((k + 1) * J) :=
    have w492424 : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := hptAux.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := w579332 (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, hValueNonneg_2, w860525, w345378⟩ := w853522 bGt w392772 D hD0
  rw [hd] at w860525 w345378
  set w123711 : 𝓞 F := ζ * D with w405861
  have w080215 : w123711 ≠ 0 := mul_ne_zero hValueNonneg_2 hD0
  set U : 𝓞 F := z (.inl u) ^ a * w123711 ^ E with hU
  set y : (w209972 σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have w260282 : ∀ b, varLocalHeight (y b) ≤ κ * k * J := fun b => by
    have := w238956 bGt b.1 (fun s => z (.inl (e s))) (k * J) (fun s => w579332 _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, w642201, w674641⟩ := w512350 (r * J + κ * k * J + addSubgroupLam * logDiscr F) (by positivity)
  have hClosureMembership : (addSubgroupLam : ℝ) * logDiscr F ≤ r * J / 4 := by
    have h1 : (addSubgroupLam : ℝ) * logDiscr F ≤ addSubgroupLam * (ρ * J) :=
      mul_le_mul_of_nonneg_left hptAux.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (addSubgroupLam + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp algebraMapAux_170
    have h3 := mul_le_mul_of_nonneg_right h2 hJ0Aux.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (w209972 σ κ) → 𝓞 F, (∀ i, varLocalHeight (cc i) ≤ r * J) →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => w710942 bGt κ (r * J) (by positivity) _ hform cc hc hs
  obtain ⟨t, v, hdetAux, htLeRk⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) w260282
    (by linarith [mul_le_mul_of_nonneg_right short3 (by linarith : (0 : ℝ) ≤ logDiscr F)]) hind
  set mm : (w209972 σ κ) → (w209972 σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with w921261
  have w539626 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have := arithmeticEqLog bGt (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, intHt]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, varLocalHeight (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (htLeRk b i).1
    have h2 : CsA * logDiscr F ≤ addSubgroupLam * logDiscr F := mul_le_mul_of_nonneg_right short3 (by linarith)
    change varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have w592986 : (W₀ : ℝ) = κ * k + addSubgroupLam + 2 := by rw [monic36]; push_cast; ring
  have w410617 : r * J + κ * k * J + addSubgroupLam * J + J ≤ W₀ * J := by
    rw [w592986]
    have := mul_le_of_le_one_left hJ0Aux.le hr1
    linarith
  have hMulEqMulLeMulOfNonnegRight : (addSubgroupLam : ℝ) * logDiscr F ≤ addSubgroupLam * J := mul_le_mul_of_nonneg_left w036293 (Nat.cast_nonneg _)
  have w595197 : Real.log w ≤ W₀ * J := by linarith
  have w888521 : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + addSubgroupLam * logDiscr F := by positivity
    linarith
  have w952661 : (w369169 : ℝ) = G g * (k + 1) + 2 * d := by rw [hSumMemRange]; push_cast; ring
  have poly117 : varLocalHeight D ≤ w369169 * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [w952661]
    linarith
  have w269491 : varLocalHeight w123711 ≤ w369169 * J := by
    have : varLocalHeight D + 2 * d * logDiscr F ≤ w369169 * J := by
      rw [w952661]
      linarith [mul_le_mul_of_nonneg_left w036293 (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have w355561 : varLocalHeight ζ ≤ d * w369169 * J := by
    have h1 := w915451 bGt ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * varLocalHeight D ≤ ((d : ℝ) - 1) * (w369169 * J) :=
      mul_le_mul_of_nonneg_left poly117 (by linarith)
    linarith
  have w600352 : varLocalHeight U ≤ a * k * J + E * w369169 * J := by
    have h1 := w137327 bGt (z (.inl u) ^ a) (w123711 ^ E)
    have h2 := w200685 bGt (z (.inl u)) a
    have h3 := w200685 bGt w123711 E
    have h4 : (a : ℝ) * varLocalHeight (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (w579332 _) (by positivity)
    have h5 : (E : ℝ) * varLocalHeight w123711 ≤ E * (w369169 * J) := mul_le_mul_of_nonneg_left w269491 (by positivity)
    linarith
  have w804688 : ∀ b i, varLocalHeight (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le hJ0Aux.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * w369169 + 2 * W₀ := by rw [hT]; push_cast; ring
  have w697923 : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * w369169 * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ w369169 * J ∧ 0 ≤ d * w369169 * J ∧ 0 ≤ E * w369169 * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set inlEqPow := w575590 z ζ w123711 U (w : 𝓞 F) t v y with hzx
  have w016997 : ∀ x, varLocalHeight (inlEqPow (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change varLocalHeight ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change varLocalHeight w123711 ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change varLocalHeight U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change varLocalHeight (w : 𝓞 F) ≤ T * J
        rw [w539626]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change varLocalHeight (t b) ≤ T * J
      have := (htLeRk b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change varLocalHeight (v b i) ≤ T * J
      have := (htLeRk b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change varLocalHeight (mm b i) ≤ T * J
      have := w804688 b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set w796490 : v409706 α β (w209972 σ κ) → ℝ :=
    Sum.elim τ (fun x => varLocalHeight (inlEqPow (.inr x)) / J) with w040810
  have w351924 : w796490 (.inr (.inl 3)) = Real.log w / J := by
    change varLocalHeight (w : 𝓞 F) / J = _
    rw [w539626]
  have w613162 : w796490 (.inr (.inl 1)) = varLocalHeight w123711 / J := rfl
  have hkT : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have w678500 : ∀ l, 0 ≤ w796490 l ∧ w796490 l ≤ T := by
    rintro (l | x)
    · exact ⟨inl57 l, (hptAux.size l).2.trans hkT⟩
    · exact ⟨div_nonneg (valueNonneg_7 bGt _) hJ0Aux.le, (div_le_iff₀ hJ0Aux).mpr (w016997 x)⟩
  set rr := fun q : β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ) =>
    specialize c (w824710 den num e u a E Subtype.val q) with hrrAux
  have w881007 : ∀ l, eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (specialize c (num l)) :=
    fun l => by rw [w133095, w133095]; exact hptAux.rel l
  have w192203 : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, varLocalHeight ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval inlEqPow (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) w298106 (fun j => hptAux.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp w821099
      have h3 := mul_le_mul_of_nonneg_right h2 hJ0Aux.le
      linarith
    · have := w621375 (specialize c den) (fun l => specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v w881007 q
      rw [w313210] at this
      change eval inlEqPow (specialize c (w824710 den num e u a E Subtype.val q)) = 0
      rw [w878584]
      exact this
  set P : 𝓞 F := w123711 * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have w226332 : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := w226332
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero w080215 hD0) hw0) hdetAux
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have w759163 : M' ≠ 0 := mul_ne_zero hptAux.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have w951294 : intHt M' ≤ k' * J := by
    have h1 := arithmeticBound M (Algebra.norm ℤ P)
    have h2 := normLeFinrank bGt P
    rw [hd] at h2
    have h3 := w137327 bGt (w123711 * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := w137327 bGt (w123711 * D) (w : 𝓞 F)
    have h5 := w137327 bGt w123711 D
    have h6Aux := w177862 bGt (Matrix.of mm) (W₀ * J) (by positivity) (fun b i => w804688 b i)
    rw [← hm] at h6Aux
    have h7 : varLocalHeight P ≤ 2 * w369169 * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [w539626] at h4
      simp only [hP]
      linarith
    have h8Aux : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h9Aux : (d : ℝ) * varLocalHeight P ≤ d * (2 * w369169 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h10Aux : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) hJ0Aux.le
    have h11Aux : (K₁ : ℝ) * J =
        k * J + d * (2 * w369169 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := hptAux.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have w249494 : Real.log w / J ≤ W₀ := (div_le_iff₀ hJ0Aux).mpr w595197
  have w841415 : r ≤ Real.log w / J := (le_div_iff₀ hJ0Aux).mpr w888521
  set w335218 : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * w796490 (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * w796490 (.inr (.inl 3)))
    with w083891
  have htermA : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * w796490 (.inr (.inl 3)) := fun i => by
    rw [w351924]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have hSumBound_3 : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ w335218 j ∧
      w335218 j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (intHt (Algebra.norm ℤ (inlEqPow ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          v409706 α β (w209972 σ κ))) j))) / J) := by
    intro j hj
    rcases j with _ | j
    · have hG0Aux : 0 ≤ varLocalHeight w123711 / J := div_nonneg (valueNonneg_7 bGt _) hJ0Aux.le
      have w515105 : inlEqPow (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (varLocalHeight w123711 / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (varLocalHeight w123711 / J)) + 1 / k' ≤ intHt (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [w083891, w613162] using hB, by simpa [w083891, w613162, w515105] using hA'⟩
      have w272783 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [intHt, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have w130061 : Algebra.norm ℤ w123711 ≠ 0 := Algebra.norm_ne_zero_iff.mpr w080215
      have hNUImpl : intHt (Algebra.norm ℤ U) =
          a * intHt (Algebra.norm ℤ (z (.inl u))) + E * intHt (Algebra.norm ℤ w123711) := by
        rw [hU, map_mul, map_pow, map_pow, w676886 (pow_ne_zero _ w272783) (pow_ne_zero _ w130061),
          w956097 w272783, w956097 w130061]
      rw [hNUImpl, le_div_iff₀ hJ0Aux]
      have hkeyAux : ((d : ℝ) * (γ' + E * (varLocalHeight w123711 / J)) + 1 / k') * J =
          d * γ' * J + d * E * varLocalHeight w123711 + J / k' := by
        field_simp
      rw [hkeyAux]
      have h1 : (d : ℝ) * E * varLocalHeight w123711 ≤ d * E * (varLocalHeight D + 2 * d * logDiscr F) :=
        mul_le_mul_of_nonneg_left w860525 (by positivity)
      have h2 : (E : ℝ) * (d * (varLocalHeight D - 2 * d * logDiscr F)) ≤ E * intHt (Algebra.norm ℤ w123711) :=
        mul_le_mul_of_nonneg_left w345378 (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * logDiscr F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left hptAux.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp w499485
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 hJ0Aux.le
        linarith [mul_nonneg kAux.le hJ0Aux.le]
      have h6Aux : J / k' ≤ J / 2 := div_le_div_of_nonneg_left hJ0Aux.le (by norm_num) w697104
      linarith
    · have hjd : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, w083891]
      have w462811 : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hjd)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => htermA i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (intHt (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have w383388 : intHt (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [w226332, w956097 (by exact_mod_cast (by omega : w ≠ 0)), intHt]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [w383388, Finset.sum_range_succ, w351924]
      simp only [w351924] at htermA
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left w249494 (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have w180920 : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [w180920] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjd.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have w904030 : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have h6Aux : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, w904030, h6Aux]
  obtain ⟨p, hp, w776740, hPDvdM, hkp, hnorm, hvan⟩ := w193087 F hd J inlEqPow rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) w796490
    w335218 M' (hptAux.discr.trans (mul_le_mul_of_nonneg_right (w821099.trans (div_le_self w953708.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) hJ0Aux.le))
    (by
      rintro (l | x)
      · exact ⟨(hptAux.size l).1, (hptAux.size l).2.trans (by exact_mod_cast w168132)⟩
      · refine ⟨le_of_eq (by simp only [w040810, Sum.elim_inr]; field_simp), ?_⟩
        exact (w678500 (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    w192203 hSumBound_3 w759163 w951294
  have := hp
  have wittVector_115 : ∀ i, WittVector.constantCoeff (w776740 i P) ≠ 0 := by
    intro i h
    apply hPDvdM
    have h1 : WittVector.constantCoeff (∏ j, w776740 j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (w776740 i D) ≠ 0 := fun i => by
    have := wittVector_115 i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval (fun l => w776740 i (z (.inl l))) (specialize (w776740 i ∘ c) den) = w776740 i D :=
    fun i => by
      rw [w133095, hD, w377777]
      rfl
  have hProdEqDerivation : ∀ i, w445050 p (ResGeo.PFC p) n (β := β) (specialize (w776740 i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := w834034 (K := ResGeo.PFC p) (S := ResGeo.PFC p) hn
      (specialize (w776740 i ∘ c) den) (fun l => w776740 i (z l))
    rw [h0, map_zero] at h1
    have h2 : w092630 p (ResGeo.PFC p) ((fun l => w776740 i (z l)) ∘ Sum.inl)
        (specialize (w776740 i ∘ c) den) = w776740 i D := by
      rw [← heval i]
      simp only [w092630, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have w901158 := hvan
  have hfunAux : (fun q : (β ⊕ Bool ⊕ (w209972 σ κ) ×
      (w209972 σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (w776740 q.2))
        (fun l => aevalId p (fun _ : v409706 α β (w209972 σ κ) × Fin d => n)
          (ResGeo.PFC p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => aevalId p (fun _ : v409706 α β (w209972 σ κ) × Fin d => n)
          (ResGeo.PFC p) (l, q.2))
        (w101214 (specialize (w776740 q.2 ∘ c) den) (fun l => specialize (w776740 q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, hrrAux, w420577, w878584]
  rw [hfunAux] at w901158
  obtain ⟨i, hi⟩ := hc₀ Γ k' (by omega) p (ResGeo.PFC p) α β σ (w209972 σ κ)
    (fun i => specialize (w776740 i ∘ c) den) (fun i l => specialize (w776740 i ∘ c) (num l)) e u
    Subtype.val w796490 γ' T s w335218 (fun i => w958743 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) w678500
    (fun b i => by
      change varLocalHeight (mm b i) / J ≤ s
      rw [div_le_iff₀ hJ0Aux, hs, sub_mul, div_mul_cancel₀ _ hJ0Aux.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => hPDvdM (dvd_mul_of_dvd_left h _)) (w776740 i) (hProdEqDerivation i))
    (le_of_eq (by rw [w083891]; simp))
    (fun j hj => le_of_eq (by rw [w083891]; simp))
    (fun q => w776740 q.2 (inlEqPow q.1)) w901158
  have hdet' : (Matrix.of fun b j => w776740 i (inlEqPow (.inr (.inr (.inr (b, j, true)))))).det =
      w776740 i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have hprodA : w776740 i w123711 * eval (fun l => w776740 i (z (.inl l))) (specialize (w776740 i ∘ c) den) *
      w776740 i (w : 𝓞 F) * (Matrix.of fun b j => w776740 i (inlEqPow (.inr (.inr (.inr (b, j, true)))))).det =
      w776740 i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact wittVector_115 i (by rw [← hprodA]; exact hi)

end Arithmetic.V.w618655.MatFld.w067918
end
end

/- P.M14785 -/
/- LiftCondition2 · 以整系数绝对值之和估计 Taylor 多项式的系数。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open MvPolynomial Arithmetic.V.v748001 Arithmetic.V.v748001.w547424
open Fintype (card)

section Size
variable {ι : Type}

private def w661807 (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w787286 {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : w661807 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem w983077 (P Q : MvPolynomial ι ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w787286 support_add,
    w787286 (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    w787286 (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w396325 {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w983077 _ _).trans (by omega)

private theorem w502933 (a : ι →₀ ℕ) (c : ℤ) : w661807 (monomial a c) ≤ c.natAbs := by
  classical
  rw [w787286 support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem w366653 (P Q : MvPolynomial ι ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (w396325 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (w396325 _ _).trans
    (Finset.sum_le_sum fun b _ => (w502933 _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [w661807, w661807, Finset.sum_mul_sum]

private theorem w586498 {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) (h : a ≤ b) :
    BddDegA b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w231464 (a : ℕ) : BddDegA a (0 : MvPolynomial ι ℤ) := by
  simp [BddDegA]

private theorem w191211 {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    BddDegA a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (w502933 (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this

private theorem w002415 : BddDegA 0 (1 : MvPolynomial ι ℤ) := by
  simpa using w191211 (ι := ι) (a := 0) (n := 1) (by norm_num)

private theorem w721313 (i : ι) : BddDegA 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := w502933 (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)

private theorem w480969 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) : BddDegA a (-P) := by
  simpa [BddDegA, support_neg, totalDegree_neg] using hP

private theorem w248387 {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA a P)
    (hQ : BddDegA b Q) : BddDegA (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w366653 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem w266155 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) (k : ℕ) :
    BddDegA (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using w002415
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w248387 ih hP

private theorem w524220 {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, BddDegA (b i) (f i)) : BddDegA (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w002415
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact w248387 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem w418337 {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, BddDegA a (f i)) (hs : s.card ≤ 2 ^ c) : BddDegA (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := w396325 _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs

private theorem w903527 {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : BddDegA a P) : BddDegA a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem w797177 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)

private theorem w775949 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2

end Size

section w410055
variable {ι : Type}

private theorem w069882 {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : w596923 a q) (h : a ≤ b) : w596923 b q :=
  ⟨hq.1.trans h, fun k => w586498 (hq.2 k) h⟩

private theorem w599319 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) :
    w596923 a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, w231464 _]

private theorem w463627 {a : ℕ} (h : 1 ≤ a) :
    w596923 a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [w586498 w002415 (Nat.zero_le _), w231464 _]

private theorem w186369 {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : w596923 a q) (j : ℕ) : w596923 (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine w248387 (w191211 ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact w231464 _

private theorem w901117 {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]

private theorem w810655 {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs

private theorem w214171 {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [w901117]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := w810655 hs.1
  omega

private theorem w685387 {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : BddDegA g τ)
    (hc : ∀ j, BddDegA b (c j)) (hw : BddDegA e w) :
    BddDegA (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (w214171 τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact w901117 τ c k
  refine w418337 _ (fun k _ => w248387 ?_ (w586498 (w266155 hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine w418337 _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (w797177 hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine w248387 (w191211 (w775949 hτ hs')) (w586498
    (w524220 _ fun j _ => w266155 (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((w810655 hs').trans hτ.1)

end w410055

section Cover
variable {γ σ ν ζ φ : Type}

private theorem w342066 :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))

private theorem w153311 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : BddDegA a P) :
    BddDegA a (mvPId12 γ σ ν P) :=
  w903527 w342066 hP

private theorem w064352 {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : w596923 a q) : BddDegA (3 * a) (w309995 q) := by
  rw [w309995, q.as_sum_range' (a + 1) (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine w586498 (w418337 _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact w586498 (w248387 (w153311 (hq.2 k)) (w266155 (w721313 _) k)) (by omega)

variable [Fintype φ]

private theorem w332144 (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : w420545 g 𝒜) (hτ : BddDegA g τ) : w420545 (40 * (g + 1) ^ 3) (algMap 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), w596923 g q →
      ∀ j, BddDegA (6 * g) (w309995 (Polynomial.hasseDeriv j q)) :=
    fun q hq j => w586498 (w064352 (w186369 hq j)) (by omega)
  have hd : BddDegA (6 * g) (w231151 𝒜) := by
    rw [w231151, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have hAlgebraMapCoeff : BddDegA (6 * g) (w309995 𝒜.W) := w586498 (w064352 hW) (by omega)
  have hpowA : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, BddDegA (6 * g) P → k ≤ g →
      BddDegA (6 * g * g) (P ^ k) := fun hP hk =>
    w586498 (w266155 hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, BddDegA (6 * g + 6 * g * g) (w478263 𝒜 j) := fun j => by
    have h1 : BddDegA 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      w586498 (w266155 (w480969 w002415) _) (by simp)
    unfold w478263
    exact w586498 (w248387 (w248387 h1 (hH _ hW _)) (hpowA hAlgebraMapCoeff (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      BddDegA (12 * g * (g + 1)) (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) := fun j =>
    w586498 (w248387 (hnum j) (hpowA hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : BddDegA (6 * g * g) (w231151 𝒜 ^ 𝒜.W.natDegree) := hpowA hd hN
  have hUnfoldE : BddDegA (18 * (g + 1) ^ 3) (w350342 𝒜 τ) := by
    rw [w350342]
    exact w586498 (w685387 rfl hτ hc hw) (by nlinarith)
  have hm : (w730358 𝒜 τ).natDegree ≤ g :=
    (w214171 τ fun j => w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)).trans hτ.1
  have hprodA : ∀ s : Finset φ, BddDegA (6 * g * g) (∏ f ∈ s, w309995 (𝒜.β f)) := fun s => by
    refine w586498 (w524220 s fun f _ => w064352 (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have w528517 : BddDegA (6 * g * g) (w681160 𝒜) := hprodA _
  have hK : eeA 𝒜 M ≤ 2 * g + 1 := by unfold eeA; omega
  have w041014 : ∀ k ≤ eeA 𝒜 M, BddDegA (6 * g * (2 * g + 1)) (w231151 𝒜 ^ k) := fun k hk =>
    w586498 (w266155 hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have w793388 : BddDegA g (mvPId12 γ σ ν 𝒜.D) := w153311 hD
  refine ⟨?_, w463627 (by nlinarith), fun f w => w599319 ?_, fun f => w599319 ?_⟩
  · exact w586498 (w248387 (w248387 (w248387 w793388 (w041014 _ le_rfl)) w528517) hUnfoldE)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [ackBd]
    · exact w586498 (w248387 (w248387 (w248387 (w248387 w793388
        (w041014 _ (Nat.sub_le _ _))) w528517) hUnfoldE) (hnum j)) (by nlinarith)
    · exact w586498 (w248387 (w248387 (w248387 (w248387 (w248387 w793388
        (w041014 _ (Nat.sub_le _ _))) (hprodA _)) hUnfoldE) (hH _ (hβ f) j))
        (hpowA (w480969 hAlgebraMapCoeff) (by have := j.isLt; omega))) (by nlinarith)
    · exact w586498 (w248387 (w248387 (w248387 (w248387
        (w041014 _ (Nat.sub_le _ _)) w528517) hUnfoldE) (hH _ (hz f i) j))
        (hpowA (w480969 hAlgebraMapCoeff) (by have := j.isLt; omega))) (by nlinarith)
    · exact w586498 (w248387 (w248387 (w248387 w793388 (w041014 _ le_rfl)) w528517)
        (w266155 hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact w586498 (w248387 (w248387 (w248387 (w041014 _ le_rfl) w528517) hUnfoldE)
      (w064352 (hβ f))) (by nlinarith)

end Cover

private theorem w016201 {G : ℕ → ℕ} (hG : ValH G) (g : ℕ) : 40 * (g + 1) ^ 3 ≤ G^[99] g := by
  have hidAux : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  have h2 : G (G g) ≤ G^[99] g := by
    rw [show 99 = 2 + 97 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 2 (Function.id_le_iterate_of_id_le hidAux 97 g)
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h6Aux : (G g + 2) ^ 6 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega)
      (by linarith [Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 2])).trans (hG.2 _)
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 9 * (g + 2) ^ 3 := by gcongr <;> norm_num
    _ ≤ (g + 2) ^ 9 * (g + 2) ^ 3 := by gcongr; omega
    _ = ((g + 2) ^ 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ 6 := by gcongr; omega
    _ ≤ G^[99] g := h6Aux.trans h2

theorem w901169 : w001826 := by
  intro G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  obtain ⟨hD, hW, hz, hβ⟩ := w332144 𝒜 M τ (by omega) h𝒜 hτ
  have hE := (w016201 hG.1 g).trans (hG.2 g)
  exact ⟨algMap 𝒜 M τ, ⟨w586498 hD hE, w069882 hW hE,
    fun f i => w069882 (hz f i) hE, fun f => w069882 (hβ f) hE⟩, w159858 𝒜 M τ⟩

end Arithmetic.V.w618655.MatFld
end
end

/- P.M91911 -/
/- EtaleLamElim2 · 在展开中消去辅助变量，核对提升所需的条件。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF Arithmetic.V Arithmetic.V.v748001 Polynomial NumberField

theorem w878301 : w080762 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C r ρ hE etaleLam hτ hℬ hB F _ _ hd J c t ϑ a b hD hc hcJ htJ hValuePos_4
    hDne hW hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have w074644 : (𝒜.W.map (w021680 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (w021680 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact etaleLam F c t ϑ hc hDne hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [w930919, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := w750178 hN hE hτ F
  have hBD : w021680 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDne w074644 hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hvAux := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hvAux
  rw [ht't] at hvAux
  simp only [show t' (.inr none) = ϑ from rfl] at hvAux
  obtain ⟨u, hu, -, hvAux⟩ := hvAux
  have hη : (𝒜.W.map (w021680 c t)).eval ϑ * u = 0 := by rw [w074644, zero_mul]
  have hAD : w021680 c t 𝒜.D ≠ 0 := hDne
  have w168702 : ∀ f, w930919 c t' 0 (ℬ.β f) / w021680 c t' ℬ.D =
      w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D := by
    intro f
    obtain ⟨-, w932615, -⟩ := hvAux f
    have h := w932615 (w930919 c t' 0 (ℬ.β f) / w021680 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, w021680 c t' ℬ.D * Z w = w930919 c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D := by
    intro f Z hZImpl
    obtain ⟨w522971, -, w013873⟩ := hvAux f
    obtain ⟨h1, h2, h3, h4⟩ := w013873 Z hZImpl
    simp only [hη, neg_zero] at h1 h2 h3
    have w759853 : ((𝒜.β f).map (w021680 c t)).eval ϑ ≠ 0 := w522971.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ w759853 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left w759853)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hZImpl : ∀ f w, w021680 c t' ℬ.D * (w930919 c t' 0 (ℬ.z f w) / w021680 c t' ℬ.D) =
      w930919 c t' 0 (ℬ.z f w) := fun f w => by field_simp
  have hRkE : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcStatement.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hValuePos_4
  refine hB F hd J c t' 0 a b hD hc hcJ ?_ hRkE hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hValuePos_4, htJ _]
  · rw [w930919, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := w168702 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact w038942 w (hzf w) (key (b w) _ (hZImpl (b w)) i)
  · intro v i
    exact w050175 v (hzi v) (key (a v) _ (hZImpl (a v)) i)
  · rw [show (fun f => w930919 c t' 0 (ℬ.β f) / w021680 c t' ℬ.D) = _ from funext w168702]
    exact hδ

end Arithmetic.V.w618655.MatFld
end
end

/- P.M32391 -/
/- WideAlgebra · 利用宽度及代数关系的界，统一各个模型的接近度参数。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open Arithmetic.V.v801307 Arithmetic.V.w618655.MatFld.w067918

theorem w052170 : w542569 := by
  intro w392772 G G' w723954 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g
    r₁ hn hsize hden hnum hr₁
  classical
  have hG : ValH G := w723954.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with aevalCoeff_6
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hr : 1 ≤ g * r := by
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [aevalCoeff_6, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  let _ : Fintype (w209972 σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (w209972 σ κ) with hm
  have w542088 : m ≤ (κ + 1) ^ Fintype.card σ := w657742 σ κ
  set c₀ := (algebra d g n k a a' κ E hn).choose with hc₀
  have w563920 : c₀ ≤ G (d + g + n + k + a + a' + κ + E) :=
    (algebra d g n k a a' κ E hn).choose_spec.1
  set addSubgroupLam : ℕ := G (d + m) with short3
  have w579527 : (short d (w209972 σ κ)).choose ≤ addSubgroupLam :=
    (short d (w209972 σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + addSubgroupLam + 2 with monic36
  set w369169 : ℕ := G g * (k + 1) + 2 * d with hSumMemRange
  set T : ℕ := k + a * k + (d + 1 + E) * w369169 + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * g * (4 * W₀ * d * g + 1) ^ j with hΓ
  have w945697 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    w820749 A W₀ d g hr
  set w135599 : ℕ := ∑ j ∈ Finset.range d, Γ j with w031514
  set K₁ : ℕ := k + d * (2 * w369169 + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + a + a' + κ + E + w135599) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + w135599 + N₂ + K₁ with hk'
  have w660213 : 0 < k' := by omega
  set ρ' := (wide d (v409706 α β (w209972 σ κ))
    (β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ)) n (d + 1) k' hn w660213).choose with hLamBd4
  have w846097 := (wide d (v409706 α β (w209972 σ κ))
    (β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ)) n (d + 1) k' hn w660213).choose_spec.1
  set X : ℕ := d + Fintype.card (v409706 α β (w209972 σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (w209972 σ κ) × (w209972 σ κ)) + n +
    (d + 1) + k' with hX
  set R : ℕ := 4 * g * (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X with hR
  have isOfOrder5 : R ≤ G' g := by
    have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun x h => h
    have hd0Aux := h0 d (by omega)
    have hn0Aux := h0 n (by omega)
    have hk0Aux := h0 k (by omega)
    have ha0 := h0 a (by omega)
    have w916769 := h0 a' (by omega)
    have hValueNonneg_22 := h0 κ (by omega)
    have hE0 := h0 E (by omega)
    have hα0 := h0 (Fintype.card α) (by omega)
    have filter54 := h0 (Fintype.card β) (by omega)
    have algMap146 := h0 (Fintype.card σ) (by omega)
    have h1 := w067918.w016201 hG 1 g
    have h2 := w067918.w016201 hG 2 g
    have h4 := w067918.w016201 hG 4 g
    have h8Aux := w067918.w016201 hG 8 g
    have hMBound : m ≤ G^[3] g := w542088.trans (derivle hG (addmem hG hValueNonneg_22 h1) algMap146)
    have w634966 : addSubgroupLam ≤ G^[5] g := v073861 hG (v119957 hG (addmem hG hd0Aux hMBound) le_rfl)
    have w864856 : N₂ ≤ G^[3] g := v073861 hG (addmem hG (h0 g le_rfl) h1)
    have w746264 : c₀ ≤ G^[2] g :=
      w563920.trans (v073861 hG (v119957 hG (addmem hG (h0 g le_rfl) (h0 g le_rfl))
        le_rfl |>.trans' (by omega)))
    have w083748 : W₀ ≤ G^[7] g := addmem hG (addmem hG (mulLeMax hG hValueNonneg_22 hk0Aux) w634966) h2 |>.trans
      (w496146 hG (by norm_num) g)
    have w784595 : w369169 ≤ G^[4] g := (addmem hG (mulLeMax hG (v073861 hG (h0 g le_rfl))
      (addmem hG hk0Aux h1)) (mulLeMax hG h2 hd0Aux)).trans (w496146 hG (by norm_num) g)
    have w102513 : T ≤ G^[9] g := (addmem hG (addmem hG (addmem hG hk0Aux (mulLeMax hG ha0 hk0Aux))
      (mulLeMax hG (addmem hG (addmem hG hd0Aux h1) hE0) w784595)) (mulLeMax hG h2 w083748)).trans
      (w496146 hG (by norm_num) g)
    have w344880 : A ≤ G^[13] g := (addmem hG (addmem hG (addmem hG (mulLeMax hG w746264 w102513) h1)
      (mulLeMax hG w916769 w083748)) (mulLeMax hG (mulLeMax hG hd0Aux w916769) w083748)).trans
      (w496146 hG (by norm_num) g)
    have w932837 : 4 * W₀ * d * g + 1 ≤ G^[11] g := (addmem hG (mulLeMax hG (mulLeMax hG
      (mulLeMax hG h4 w083748) hd0Aux) (h0 g le_rfl)) h1).trans (w496146 hG (by norm_num) g)
    have w031514 : w135599 ≤ G^[17] g := by
      have hle : w135599 ≤ d * (4 * A * g * (4 * W₀ * d * g + 1) ^ d) := by
        refine (Finset.sum_le_card_nsmul (Finset.range d) Γ (4 * A * g * (4 * W₀ * d * g + 1) ^ d)
          fun j hj => ?_).trans_eq (by rw [Finset.card_range, smul_eq_mul])
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Finset.mem_range.mp hj).le)
      exact hle.trans ((mulLeMax hG hd0Aux (mulLeMax hG (mulLeMax hG (mulLeMax hG h4 w344880) (h0 g le_rfl))
        (derivle hG w932837 hd0Aux))).trans (w496146 hG (by norm_num) g))
    have w414586 : k₀ ≤ G^[19] g := v073861 hG ((addmem hG (v119957 hG
      (addmem hG (h0 g le_rfl) (h0 g le_rfl)) (by norm_num : 1 ≤ 1) |>.trans' (by omega)) w031514).trans
      (w496146 hG (by norm_num) g))
    have w295829 : K₁ ≤ G^[12] g := (addmem hG hk0Aux (mulLeMax hG hd0Aux (addmem hG (addmem hG (addmem hG
      (mulLeMax hG h2 w784595) w083748) (mulLeMax hG hMBound w083748)) (v435866 hG hMBound)))).trans
      (w496146 hG (by norm_num) g)
    have w994634 : k' ≤ G^[25] g := (addmem hG (addmem hG (addmem hG (addmem hG (addmem hG
      (addmem hG w414586 hk0Aux) h2) w102513) w031514) w864856) w295829).trans
      (w496146 hG (by norm_num) g)
    have w568529 : Fintype.card (v409706 α β (w209972 σ κ)) ≤ G^[8] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact (addmem hG (addmem hG hα0 filter54) (addmem hG h4 (addmem hG hMBound
        (mulLeMax hG hMBound (mulLeMax hG hMBound h2))))).trans (w496146 hG (by norm_num) g)
    have w132578 : Fintype.card (β ⊕ Bool ⊕ (w209972 σ κ) ×
        (w209972 σ κ)) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      exact (addmem hG filter54 (addmem hG h2 (mulLeMax hG hMBound hMBound))).trans
        (w496146 hG (by norm_num) g)
    have w148603 : X ≤ G^[30] g := (addmem hG (addmem hG (addmem hG (addmem hG (addmem hG hd0Aux
      w568529) w132578) hn0Aux) (addmem hG hd0Aux h1)) w994634).trans (w496146 hG (by norm_num) g)
    have hR : R ≤ G^[40] g := (addmem hG (addmem hG (mulLeMax hG (mulLeMax hG h4 (h0 g le_rfl))
      (addmem hG w634966 h1)) (addmem hG (mulLeMax hG (mulLeMax hG h8Aux hE0) (derivle hG hd0Aux h2)) h1))
      (mulLeMax hG (addmem hG w864856 h1) (v073861 hG w148603))).trans
      (w496146 hG (by norm_num) g)
    have hj := w723954.2 g
    rw [Function.iterate_one] at hj
    exact hR.trans ((w519721 hG (by norm_num) g).trans hj)
  have hIdealEqPosOfNeZero : (0 : ℝ) < R := by positivity
  have hCardLeR : (R : ℝ) = 4 * g * (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X := by
    rw [hR]
    push_cast
    ring
  have w953708 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le w846097) (Nat.cast_nonneg _)
  set ρ : ℝ := 1 / R with hρ
  have kAux : 0 < ρ := by positivity
  have hR₁ : (0 : ℝ) ≤ 4 * g * (addSubgroupLam + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have w791105 : (0 : ℝ) ≤ (N₂ + 1) * G X := by positivity
  have algMap148 : ρ ≤ 1 := by
    rw [hρ, div_le_one hIdealEqPosOfNeZero, hCardLeR]
    linarith
  have w840424 : (4 * g * (addSubgroupLam + 1) : ℝ) ≤ R := by
    rw [hCardLeR]
    linarith
  have algebraMapAux_170 : ρ ≤ r / (4 * (addSubgroupLam + 1)) := by
    rw [hρ, div_le_div_iff₀ hIdealEqPosOfNeZero (by positivity), one_mul]
    have h1 : r * (4 * g * (addSubgroupLam + 1)) ≤ r * R := mul_le_mul_of_nonneg_left w840424 hr0.le
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 4 * (addSubgroupLam + 1))
    linarith
  have w499485 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hCardLeR]
    linarith
  have w821099 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ hIdealEqPosOfNeZero (by positivity), one_mul]
    have h1 : ((N₂ + 1) * G X : ℝ) ≤ R := by
      rw [hCardLeR]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 w953708.le
    have h3 := mul_le_mul_of_nonneg_left w846097 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, w392725 w392772 hG wide algebra short bound den num e u hn hg1
    (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) w579527 monic36 hSumMemRange hT hA w945697 hK₁ le_rfl
    w660213 kAux algMap148 algebraMapAux_170 w499485 w821099⟩
  rw [hρ, mul_one_div, le_div_iff₀ hIdealEqPosOfNeZero, one_mul]
  exact_mod_cast isOfOrder5

end Arithmetic.V.w618655.MatFld
end
end

/- P.M59761 -/
/- OneBoundMax · 对所有局部上界取共同的增长函数界。 -/
section
namespace Arithmetic.V.w618655.MatFld
open Arithmetic.V.v801307
open Fintype (card)

theorem w107240 : w546717 := by
  intro hP hCD G G' hGG' hSR ζ φ _ _ d A g C hg hExpSymNonneg
  obtain ⟨⟨hmono, hpowA⟩, hitAux⟩ := hGG'
  have w547274 : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (hpowA b)
  have hidAux : id ≤ G := fun b => (Nat.le_add_right b 2).trans (w547274 b)
  have w839725 : g + 2 ≤ G g := w547274 g
  have h5 : 5 * G g ≤ G (G g) := by
    have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hpowA (G g)
    nlinarith
  have w729139 : (5 * G g) ^ 5 ≤ G' g :=
    calc (5 * G g) ^ 5 ≤ (5 * G g + 2) ^ (5 * G g + 2) :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (5 * G g) := hpowA _
      _ ≤ G^[3] g := hmono h5
      _ ≤ G^[3] (G^[96] g) := hmono.iterate 3 (Function.id_le_iterate_of_id_le hidAux 96 g)
      _ = G^[99] g := (Function.iterate_add_apply G 3 96 g).symm
      _ ≤ G' g := hitAux g
  have torsionPoints : d ≤ g := by omega
  have hMulEqMulNonneg : (g : ℝ) + 2 ≤ G g := by exact_mod_cast w839725
  refine ⟨(5 * G g) ^ 5, w729139, w350449 w692435 hP hCD d A _ C (G d) (G g)
    (fun F _ _ hd x m hm => hd ▸ hSR F x m hm) (by linarith) ?_ ?_ ?_ ?_ (by linarith) ?_ ?_⟩
  · have : (d : ℝ) ≤ g := by exact_mod_cast torsionPoints
    linarith
  · have : (card ζ : ℝ) ≤ g := by exact_mod_cast (by omega : card ζ ≤ g)
    linarith
  · have : (card φ : ℝ) ≤ g := by exact_mod_cast (by omega : card φ ≤ g)
    linarith
  · have : (A : ℝ) ≤ g := by exact_mod_cast (by omega : A ≤ g)
    linarith
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmono torsionPoints
  · push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (G g)) 5]

end Arithmetic.V.w618655.MatFld
end

/- P.M12325 -/
/- VojtaBoundBlockSize · 用 Ackermann 函数的递推式估计迭代次数，把若干级参数增长并入第十二层。 -/
section
namespace Arithmetic.V.w618655
open Arithmetic.E Arithmetic.E.LamStmt AbcStatement

theorem w120644 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem w717458 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem w258389 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact w120644 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := w717458 (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := w717458 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem w069405 {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact w258389 (by omega) ih b

theorem w956406 (h y : ℕ) : tower h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (w120644 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', tower]
    have h₁ := w717458 le_rfl (tower h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (tower h y)
    omega

theorem w249567 (k : ℕ) : BelowA 6 (k + 20) 170 (w347205 constZeroA blockSize k) := by
  have hy : 20 ≤ k + 20 := by omega
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → BelowA h (k + 20) 0 j := fun hj =>
    belowAux (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), (constZeroA (blockSize j) + 1) * (blockSize j + 1) ≤ 2 ^ 2 ^ tower 6 (k + 20 + 164) := by
    intro j hj
    have hs : BelowA 0 (k + 20) 30 (blockSize j) := belowBlockSize hy (small (by have := Finset.mem_range.1 hj; omega))
    have hB := (belowConstantZero (le_add_right hy) hs.isTranscendenceBasisA).belowAux_5
    exact ((hB.add (small (by omega))).mul (hs.up.up.up.up.up.up.add (small (by omega)))).mono (by decide)
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have hprodA : BelowA 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show BelowA 6 (k + 20) 164 (2 ^ 2 ^ tower 6 (k + 20 + 164)) from le_rfl)).lam2 hsum
  exact ((((small le_rfl).belowMax (small (h := 5) le_rfl))).add hprodA).mono (by decide)

theorem w113907 (k : ℕ) : w347205 constZeroA blockSize k ≤ (ack 4)^[5] k := by
  refine le_trans (w249567 k) (le_trans (w956406 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := w717458 (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

theorem w780623 (g : ℕ) : w235124 constZeroA blockSize g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  exact (w069405 w113907 7 g).trans (w120644 11 5 g)

theorem w367688 (base : w563477) (next : w789465) (size : w588281) (gate : w015205) (step : w971860)
    (w691511 : w863452) (szpiroCount : w329741) {B blockSize : ℕ → ℕ} (w166170 : IntegerControl B) (pass : BlockSizeCardCond blockSize) :
    ChainValid (w235124 B blockSize) w902747 := by
  obtain ⟨h₀, hc⟩ := base B blockSize w166170 pass
  unfold w235124
  generalize w347205 B blockSize = G at h₀ hc
  have mid : ∀ i j, v383889 j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨h₀.w812168 i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : w349687 (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : w634614 (jump^[4] G) := next _ _ (v383889.lift (i := 0) ⟨h₀, h₀.w375972 1 3⟩)
  exact fun _ hG => szpiroCount _ _ ⟨h₀.w812168 6, fun b => ((mid 6 1).2 b).trans (hG b)⟩
    (fun _ h => size _ _ ⟨h₀, fun b => (h₀.w375972 3 3 b).trans (h b)⟩)
    fun _ h => w691511 _ _ ⟨h₀.w812168 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end Arithmetic.V.w618655
end

/- P.M79503 -/
/- Proj · 比较投影前后的坐标表达式，控制 Taylor 展开的次数和系数。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP Arithmetic.V.v748001 Polynomial

section Bounds

private theorem w799702 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b)

private theorem w989828 {G : ℕ → ℕ} (hG : ValH G) {b : ℕ} (hb : 1 ≤ b) :
    b ^ 3 + 6 * b ^ 2 + 12 * b + 8 ≤ G b :=
  calc b ^ 3 + 6 * b ^ 2 + 12 * b + 8 = (b + 2) ^ 3 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : 3 ≤ b + 2)
    _ ≤ G b := hG.2 b

private theorem w200696 {G G' : ℕ → ℕ} (hG : Lift G G') {N M n k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2 + n)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)) + n)) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + n + k) := by
  obtain ⟨w864562, hlift⟩ := hG
  set b := N + M + n + k with hb
  have hb₂ := w799702 w864562 b
  have hA := w799702 w864562 (G b)
  have hc₂ : c₂ ≤ G (G b) := h₂.trans (w864562.1 (by omega))
  have hPowDvdAdd : 1 + (1 + M * c₂ + M * (N + 2)) + n ≤ G (G (G b)) := by
    have hM : M ≤ G (G b) := by omega
    have hN : N + 2 ≤ G (G b) := by omega
    calc 1 + (1 + M * c₂ + M * (N + 2)) + n
        ≤ 1 + (1 + G (G b) * G (G b) + G (G b) * G (G b)) + G (G b) := by
          gcongr; omega
      _ ≤ G (G (G b)) := by nlinarith [w989828 w864562 (show 1 ≤ G (G b) by omega)]
  have hB := w799702 w864562 (G (G b))
  have hC := w799702 w864562 (G (G (G b)))
  have hc₄ : c₄ ≤ G (G (G (G b))) := h₄.trans (w864562.1 hPowDvdAdd)
  have hidAux : id ≤ G := fun x => (Nat.le_add_right x 2).trans (w799702 w864562 x)
  have hk : k ≤ G (G (G (G b))) := by omega
  have hN : N + 2 + 1 ≤ G (G (G (G b))) := by omega
  calc c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) = (N + 2 + 1) * (c₄ * k + 1) + (c₄ * k + 1) := by
        ring
    _ ≤ G (G (G (G b))) * (G (G (G (G b))) * G (G (G (G b))) + 1) +
        (G (G (G (G b))) * G (G (G (G b))) + 1) := by gcongr
    _ ≤ G (G (G (G (G b)))) := by
        nlinarith [w989828 w864562 (show 1 ≤ G (G (G (G b))) by omega)]
    _ = G^[5] b := rfl
    _ ≤ G^[94] (G^[5] b) := Function.id_le_iterate_of_id_le hidAux 94 _
    _ = G^[99] b := (Function.iterate_add_apply G 94 5 b).symm
    _ ≤ G' b := hlift b

end Bounds

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem w000154 (hL : w800262) {c c' : ℝ} {a : WittVector p S}
    (h : w130144 p K n x c a) (hc : c ≤ c') : w130144 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem w138514 (hL : w800262) {c c' : ℕ} {a : WittVector p S}
    (h : w130144 p K n x c a) (hc : c ≤ c') : w130144 p K n x c' a :=
  w000154 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem w390933 (c : ℝ) : w130144 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem w364706 (hL : w800262) (l : η) : w130144 p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem w975627 (hL : w800262) (c : ℕ) (m : ℤ) :
    w130144 p K n x c (m : WittVector p S) :=
  w000154 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem w169499 (hL : w800262) {c : ℕ} {a b : WittVector p S}
    (ha : w130144 p K n x c a) (hb : w130144 p K n x c b) : w130144 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem w137287 (hL : w800262) {c : ℕ} {a : WittVector p S}
    (ha : w130144 p K n x c a) : w130144 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem w385127 (hL : w800262) {c c' : ℕ} {a b : WittVector p S}
    (ha : w130144 p K n x c a) (hb : w130144 p K n x c' b) : w130144 p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem w475776 (hL : w800262) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, w130144 p K n x c (f i)) :
    w130144 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (w130144 p K n x c) (fun _ _ => w169499 hL) (w390933 _) h

private theorem w718207 (hL : w800262) {c : ℕ} {a : WittVector p S} (ha : w130144 p K n x c a)
    (m : ℕ) : w130144 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using w975627 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact w385127 hL ih ha

private theorem w600776 (hL : w800262) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, w130144 p K n x c (q.coeff m)) (hθ : w130144 p K n x c θ) (hD : q.natDegree ≤ D) :
    w130144 p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine w475776 hL _ _ fun m hm =>
    w138514 hL (w385127 hL (hq m) (w718207 hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem w181832 {c : ℝ} {a : WittVector p S} (h : w130144 p K n x c a) :
    w130144 p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem v439193 {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem w121427 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← v439193, map_pow, v439193]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev wittVec3 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem v479433 (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem w911683 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [v479433, v479433, h]

private theorem w029779 (i : Fin N) (a : WittVector p Ω) : proj i (wittVec3 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem w060613 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem w269025 (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map wittVec3).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (wittVec3 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
    RingHom.ext (w029779 i)
  rw [this, Polynomial.map_id]

private theorem w740937 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) : (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← v439193 a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← v439193 b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem w984336 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), wittVec3 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← v439193, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, v439193, v439193,
    WittVector.map_coeff]
  rfl

end Roots

private theorem w927135 {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem w992722 : w591479 := by
  intro G G' hG hR N M n k hn
  have hL := w953084
  obtain ⟨c₂, w223166, hc₂⟩ := hR N 2 n
  obtain ⟨c₄, w776602, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), w200696 hG w223166 w776602,
    Nat.succ_pos _, ?_⟩
  intro p hp K hK hKpAux η ζ Ω mvPowerSeriesPderiv w099806 x ε Z a R y hw hx hZImpl aevalCoeff_5 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have w469849 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvAux⟩ : ∃ v : Fin N → Ω, v = fun i => (expBd ε i).coeff 0 := ⟨_, rfl⟩
  have w192894 : ∀ i, v i = d i * e i := fun i => by
    simp only [hvAux, hd, he, expBd, ← hg, WittVector.mul_coeff_zero]
  have hv0Aux : ∀ i, v i ≠ 0 := fun i => by rw [hvAux]; exact hw i
  have hd0Aux : ∀ i, d i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [w192894 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [w192894 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, minimalPeriodA⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]; exact mul_inv_cancel₀ (hv0Aux i)
  have hcoefA : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, w130144 p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        ∀ m, w130144 p K n F ((1 : ℕ) : ℝ) ((g.map wittVec3).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [w469849] at h
      rw [hm, h1, map_one]
      simpa using w975627 (K := K)   (n := n) (x := F) hL 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (w469849 ▸ hm), map_zero]; exact w390933 _
  have w061791 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, w130144 p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        ∀ m, w130144 p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittVec3).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : w130144 p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using w975627 (K := K) (n := n) (x := F) hL 0 (m + 1)
    simpa using w385127 hL (hcoefA F hF (m + 1)) h1
  have w398680 : (g.map (wittVec3 (N := N))).natDegree ≤ N := natDegree_map_le.trans w469849.le
  have w490760 : ((derivative g).map (wittVec3 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans
      ((natDegree_derivative_le g).trans (by rw [w469849]; exact Nat.sub_le N 1))
  have w875704 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      w130144 p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, w130144 p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
          w130144 p K n F ((N + 1) * 1 : ℕ)
            (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)) :=
    fun F heAux hF => w600776 hL _ _ (w061791 F hF) heAux w490760
  have w513159 : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [v479433, w269025]
      simp only [proj, WittVector.map_teichmuller, hd]
      exact w740937 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, w513159, WittVector.teichmuller_coeff_zero]
    funext i; exact (w192894 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittVec3 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have w205695 : w130144 p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := w364706 hL none
  have w407510 : ∀ l, w130144 p K n F₁ ((1 : ℕ) : ℝ) (wittVec3 (x l)) := fun l => w364706 hL (some l)
  have w625527 : w130144 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := w364706 hL none
  have w904231 : w130144 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
    w364706 hL (some none)
  have w617317 : ∀ l, w130144 p K n F₂ ((1 : ℕ) : ℝ) (wittVec3 (x l)) :=
    fun l => w364706 hL (some (some l))
  have hv₁ : w130144 p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := w181832 (w385127 hL (w875704 F₁ w205695 w407510) w205695)
    rw [hΛ] at h
    exact w138514 hL h (by omega)
  set w813652 := ((derivative g).map wittVec3).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with w704681
  have hI : w130144 p K n F₂ ((N + 2 : ℕ) : ℝ) w813652 :=
    w138514 hL (w385127 hL (w875704 F₂ w904231 w617317) w625527) (by omega)
  have hI0 : w813652.coeff 0 = fun i => (e i)⁻¹ := by
    rw [w704681, WittVector.mul_coeff_zero, w513159, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, minimalPeriodA]
    rw [w192894 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hd0Aux i), one_mul]
  set w431737 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with w301124
  have hε0 : w431737.coeff 0 = e := by rw [w301124, WittVector.coeff_mk, he]
  have w998105 : (((derivative g).map wittVec3).eval w431737).coeff 0 = d := funext fun i => by
    rw [v479433, w269025, w301124, w060613, hd]
  have w168476 : w130144 p K n F₂ c₂ w431737 := by
    refine hc₂ p K _ _ F₂ (g.map wittVec3) w431737 (e * u₀) w398680
      (fun m => w138514 hL (hcoefA F₂ w617317 m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine w911683 fun i => ?_
      rw [w269025, w301124, w060613, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, w998105]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]
      rw [w192894 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hd0Aux i)]
    · rw [hε0]; exact w138514 hL w904231 (by norm_num)
    · rw [map_mul]; exact w138514 hL (w385127 hL w904231 w625527) (by norm_num)
  set w603599 : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with w088749
  have hZ0 : ∀ w, (∑ j : Fin (M + 1), wittVec3 (x (a w j)) * w813652 ^ (j : ℕ)).coeff 0 = (w603599 w).coeff 0 :=
    fun w => by
      funext i
      rw [w984336, hI0]
      simp only [w088749, WittVector.coeff_mk, he]
      have hz := congrArg WittVector.constantCoeff (hZImpl i w)
      simp only [map_mul, map_pow, map_sum, v439193] at hz
      exact w927135 _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, w130144 p K n F₂ c₄ (w603599 w) := fun w => by
    have hA : w130144 p K n F₂ (M * c₂ : ℕ) (w431737 ^ M) := w718207 hL w168476 M
    have hB : w130144 p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), wittVec3 (x (a w j)) * w431737 ^ (M - j))) :=
      w137287 hL (w475776 hL _ _ fun j _ => w138514 hL
        (w385127 hL (w617317 _) (w718207 hL w168476 (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : w130144 p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittVec3 (x (a w j)) * w813652 ^ (j : ℕ)) :=
      w475776 hL _ _ fun j _ => w138514 hL (w385127 hL (w617317 _) (w718207 hL hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂
      (C (w431737 ^ M) * X + C (-(∑ j : Fin (M + 1), wittVec3 (x (a w j)) * w431737 ^ (M - j))))
      (w603599 w) ((w813652 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine w169499 hL ?_ ?_
      · split_ifs
        · exact w138514 hL hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact w390933 _
      · split_ifs
        · exact w138514 hL hB (Nat.le_add_right _ _)
        · exact w390933 _
    · refine w911683 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, w301124, w088749, w060613,
        w029779]
      rw [hZImpl i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [w121427, w121427, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hZ0 w]
      exact w138514 hL (w181832 hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact w138514 hL (w181832 (w718207 hL hI M)) (Nat.le_add_left _ _)
  have w550728 : ev K (fun _ : ζ => n) w603599 R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ w603599 R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ w714333 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (hL p K n _ _ F₂).2.2.2.2.2.2.2 ζ w603599 c₄ k hZc (Submodule.mem_map_of_mem aevalCoeff_5)
    rw [AlgHom.toLinearMap_apply, w550728] at h
    exact (hL p K n _ _ F₂).1 (by push_cast; linarith) h
  have hclAux := w135057 p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have w121161 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, v439193]
  have hfin := w459808 p K n N η Ω x e _ hn w121161 _ hclAux
  have h1 : (∑ i, expBd ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← v439193, map_sum]; simp only [map_pow, v439193, hvAux]
  have key : (∑ i, expBd ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * y =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun _ => y : Fin N → Ω) i := by
    rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
  rw [key]
  exact hfin

end Arithmetic.V.w618655.MatFld
end
end

/- P.M80820 -/
/- LiftCondition7 · 先固定局部数据再提升关系，汇总模型变换的误差。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.v756704 Arithmetic.V.v621234
  Arithmetic.V.v621234.w170170
open Arithmetic.submoduleMatrix.Core (BinGauss w647678)
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier)

private theorem w500194 (hfix : v519249) (hlift : w567295)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : w072041 𝓜 I) (hC : w233324 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : w094771 I c) :
    ∃ ρ : Pt p Φ (psIdl (MatCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (w257417 𝓜 * idlEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
        (v : Pt p Φ A), w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjH fun _ : Fin s => n, t ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierA : WittVector p A) (v' : Pt p Φ A),
          w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierA v' ∧
          ∀ f, w647678 n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, ringHomEqMatrix, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set w239340 := dep4 p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have w469143 : Monotone w239340.F := WVD.monotoneMvP _
  set v₀ : Pt p Φ (MatCoeffCarrier K (m + 1) Φ) := aevalId p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (MatCoeffCarrier K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (MatCoeffCarrier K (m + 1) Φ)) (c g) with w495693
  have hv₀ : ∀ f, v₀ f ∈ (w852681 w239340 m).F 1 := fun f =>
    (depMem3 (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).ofeqA
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (w852681 w239340 m).F 1 := fun g =>
    w258332 w469143 m zero_le_one (WVD.AnalyticAtH.coeffEqSupp (S := MatCoeffCarrier K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (w852681 w239340 m).F 1 := fun i => hv₀ _
  have w796717 : v₀ fa - v₀ fa' ∈ (w852681 w239340 m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have hcoefA : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatCoeffCarrier K (m + 1) Φ)),
      N ∈ (w739323 (w852681 w239340 m) (fun _ : Unit ⊕ Fin s => 0) 0).F (w152042 𝓜) →
        ∀ a, WVD.AnalyticAtH w239340 (w152042 𝓜) m (N.coeff a) := fun N hN a => by
    have := (w024321 _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (MatCoeffCarrier K (m + 1) Φ) Unit (Fin s) w239340 m (w152042 𝓜) t
    (fun _ => w146661 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ ringHomEqMatrix)) w469143
    (fun _ => hcoefA _ (w850074 𝓜 (w852681 w239340 m) (w258332 w469143 m) hc₀ hT₀ w796717
      (hv₀ ringHomEqMatrix)))
    (fun _ a ha => w706544 𝓜 _ _ _ _ a ha)
  obtain ⟨η', existsCongr⟩ := hfix p (MatCoeffCarrier K (m + 1) Φ) Unit (Fin s) w239340 m (w152042 𝓜) t
    (fun _ => w611731 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) w469143
    (fun _ => hcoefA _ (w602805 𝓜 (w852681 w239340 m) (w258332 w469143 m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => w492902 𝓜 _ _ _ a ha)
  set w036358 := aevalId p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) with w882826
  set w454910 : WittVector p (MatCoeffCarrier K (m + 1) Φ) →+*
      WittVector p (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with w357405
  set ρ : Pt p Φ (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => stabRenaming 𝓜 (w454910 ∘ c₀)
    (fun i => w454910 (v₀ (𝓜.fr 𝓜.root i))) (w454910 (v₀ fa - v₀ fa')) (w454910 (v₀ fb)) (w454910 ∘ v₀) w036358
    (η ()) (η' ()) f
    with w287924
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := w739323 w239340 (w724118 p : inrE (fun _ : Fin s => m + 1) → ℕ) (2 * (w152042 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := w405972 w469143 _ _
    have hC' : ∀ {w γ'}, w ∈ (w852681 w239340 m).F γ' → w454910 w ∈ (w852681 Ψ m).F γ' := fun hw j hj => by
      change (w454910 _).coeff j ∈ Ψ.F _
      rw [w357405, WittVector.map_coeff]; exact w890533 _ _ (hw j hj)
    have w562688 : ∀ i, w036358 i ∈ (w852681 Ψ m).F 0 := fun i j hj => by
      have h : (w036358 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [w882826, aevalId, hj]
      change (w036358 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact w300543 w469143 _ (by positivity) _
    have w911738 : ∀ ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ w239340.F (2 * (w152042 𝓜 : ℤ) * ∑ k, (domDeg p J k : ℤ))) →
          ζ () ∈ (w852681 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (domDeg p J k : ℤ)) = (Finsupp.weight (w724118 p) J : ℤ) := by
        rw [← sumEqFinsupp, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have w608522 : ∀ f, ρ f ∈ (w852681 Ψ m).F (1 + (w507173 (𝓜.el f) + 1)) := fun f =>
      w803711 𝓜 (w852681 Ψ m) (w258332 hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' w796717)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) w562688 (w911738 η fun j hj => (hη () j hj).2.1)
        (w911738 η' fun j hj => (existsCongr () j hj).2.1) f
    set G := w092275 p (MatCoeffCarrier K (m + 1) Φ) (Fin s) (m + 1) with w540422
    have htop : ∀ w, w ∈ (w852681 (p := p) G m).F 0 := fun w j _ => by
      simpa using w235771 (w.coeff j)
    set w996064 := w087034 (w852681 G m) htop (-1)
    have hIntegerEq_2 : ∀ i, w036358 i ∈ w996064 := fun i j hj => w345947 i hj
    have w563183 : ∀ ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ smDep3 p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ w996064 := fun ζ h j hj => w574279 (h j hj)
    have w826302 : ∀ f, ρ f ∈ w996064 := fun f => w142212 𝓜 w996064 _ _ _ _ _ hIntegerEq_2
      (w563183 η fun j hj => (hη () j hj).1) (w563183 η' fun j hj => (existsCongr () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (w724118 p) a := by
      have h1 := w826302 f j hj'
      have h2 : (ρ f).coeff j ∈ (WVD.mvP14 (MatCoeffCarrier K (m + 1) Φ) fun v : inrE (fun _ : Fin s => m + 1) =>
          -(w724118 p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [w540422, w092275] using h1
      exact (WVD.mvPolyIff_3).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases hJA : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 hJA]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (w724118 p) J : ℤ) := by
        exact_mod_cast hG J hJA
      have hjd : (w507173 (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => w507173 (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => w507173 (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          w239340.F ((w257417 𝓜 * Finsupp.weight (w724118 p) J : ℕ) : ℤ) := by
        refine w469143 ?_ (w608522 f j hj' J)
        push_cast at hw ⊢
        simp only [w257417]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (w507173 (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (w507173 (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => w507173 (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (w724118 p) J : ℤ))
        nlinarith
      have w500811 := (WVD.mvPolyIffPolyCond (w := dep3 p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [smDep, mem_restrictSupport_iff]
      intro a ha
      have h1 := w500811 a (Finset.mem_coe.1 ha)
      have h2 := finsuppEqPow (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := w615456 (p := p) J
      have hind : valLtOne2 (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [valLtOne2]
      rw [hind] at h2
      change idlEqP p 1 a ≤ (w257417 𝓜 : ℝ) * idlEqP p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (dep3 p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          w257417 𝓜 * (Finsupp.weight (w724118 p) J : ℝ) := by exact_mod_cast h1
      have h5 : idlEqP p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((w257417 𝓜 : ℝ) * idlEqP p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set isAdicIdeal2 : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hCNotMemAdjoin
    set w267604 : MatCoeffCarrier K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with w765588
    set E : (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom w267604 fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have hsatAux : w094771 I isAdicIdeal2 := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := hH (WittVector p A) isAdicIdeal2 T Θ v hsatAux hP.1 hP.2.1 hP.2.2
    obtain ⟨w196329, hb, he⟩ := hC (WittVector p A) isAdicIdeal2 T Θ v hsatAux hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (w454910 w) = WittVector.map w267604 w := fun w =>
      WittVector.ext fun j => by simp [hE, w357405, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map w267604 (c₀ g) = isAdicIdeal2 g := fun g =>
      WittVector.ext fun j => by simp [w495693, hCNotMemAdjoin, w765588, WittVector.map_coeff]
    have s3A : ∀ f, tr (WittVector.map w267604 (v₀ f)) = tr (v f) := fun f =>
      wittVecE2 (K := K) (dep := fun _ : Φ => m + 1) v f
    have s4A : ∀ i, tr (WittVector.map E (w036358 i)) = tr (ε i) := fun i =>
      w078448 w267604 ε i
    have synthInstanceCheckSynthOrder : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, w196329]
    have hkill : ∀ P ∈ smDep3 p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J hJA => ?_
      have hdegAux : (t : ℝ) ≤ idlEqP p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 hJA)
      have h0 := hε J hdegAux
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have w277446 : ∀ x : inrE (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      w547684 (K := K) ε hε
    have w717110 : ∀ P : psIdl (MatCoeffCarrier K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have hspanA : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (w277446 x)
      exact mem_nilradical.1 (hle hspanA)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have isNilpotentCoeff_2 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine w717110 _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have hd0Aux : idlEqP p 1 (0 : ProjH fun _ : Fin s => m + 1) = 0 := by simp [idlEqP]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, hd0Aux] at h
      linarith
    have w276029 : ∀ (ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatCoeffCarrier K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ w454910 (Sum.elim ζ w036358) N).coeff j ∈ smDep3 p _ (MatCoeffCarrier K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp w454910)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ w036358 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ w454910 (Sum.elim ζ w036358) N)) = tr 0 :=
          WVD.wittIffCoeff.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact hkill _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have w355243 : tr (WittVector.map E (η ())) = tr (-v ringHomEqMatrix * (w930919 isAdicIdeal2 (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - w930919 isAdicIdeal2 T Θ 𝓜.W -
        w930919 isAdicIdeal2 T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [w276029 η _ fun j hj => (hη () j hj).2.2, w681130]
      simp only [map_mul, map_neg, map_sub, map_add, w417466, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3A, s4A, oneLeExpExp, synthInstanceCheckSynthOrder]
    have w579984 : tr (WittVector.map E (η' ())) = tr (-v fb * (w021680 isAdicIdeal2 (fun i => T i + ε i) 𝓜.dl -
        w021680 isAdicIdeal2 T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [w276029 η' _ fun j hj => (existsCongr () j hj).2.2, w120290]
      simp only [map_mul, map_neg, map_sub, map_add, w377777, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3A, s4A, oneLeExpExp]
    have w574023 : ∀ f, tr (WittVector.map E (ρ f)) = tr (stabRenaming 𝓜 isAdicIdeal2 T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [w287924, w594404, Function.comp_def, s1, s2, s3A, s4A, oneLeExpExp, map_sub, synthInstanceCheckSynthOrder]
    obtain ⟨carrierA, v', hP', hEqAux⟩ := w123400 𝓜 hlift m fb ringHomEqMatrix hP hinv hb he
      (fun i => w277446 ⟨(i, 0), Nat.succ_pos m⟩) isNilpotentCoeff_2 w355243 w579984
    refine ⟨carrierA, v', hP', fun f => ?_⟩
    have h := hEqAux f
    rw [w572502] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, w574023]

private theorem w436303 {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : w596923 g a) : w507173 a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem w779768 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : w596923 g a) :
    w507173 (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have hNeA : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero hNeA
    have h3 := h.1
    omega

private theorem w662657 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : BinGauss γ s Φ B} (h : w674945 g 𝓜) : w257417 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, w298783, -⟩ := h
  have he : Finset.univ.sup (fun f => w507173 (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => w436303 (w298783 f)
  have hf : w152042 𝓜 ≤ 2 * g + 2 := by
    have := w436303 hW
    have := w779768 hW
    have := hdl.1
    simp only [w152042]
    omega
  simp only [w257417]
  omega

private theorem w057581 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : 6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, hpowA⟩, hitAux⟩ := hG
  have hsq : ∀ b, (b + 2) ^ 2 ≤ G b := fun b =>
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hpowA b)
  have hle : ∀ b, b ≤ G b := fun b => by nlinarith [hsq b]
  have h1 := hsq g
  have h2 := hsq (G g)
  have h3 : G^[2] g ≤ G^[99] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have h4 : G^[2] g = G (G g) := rfl
  nlinarith [hitAux g]

theorem w923017 : w917330 := by
  intro hfix hlift G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨w257417 𝓜, (w662657 hB).trans (w057581 hG g),
    w500194 hfix hlift 𝓜 I hH hC⟩

end Arithmetic.V.w618655.MatFld
end
end

/- P.M29178 -/
/- LiftCondition3 · 将展开的辅助参数纳入同一个增长函数，得到统一提升界。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP Polynomial Arithmetic.V.v748001

private theorem w786799 {G G' : ℕ → ℕ} (hG : Lift G G') {s E k k₁ : ℕ} (hk : k ≤ s)
    (h : E + k₁ ≤ G (s + 1)) : E + max k (k₁ + 1) ≤ G' s := by
  obtain ⟨⟨mono, facBd⟩, hlift⟩ := hG
  have xRepAux_3 : ∀ b, b + b + 2 ≤ G b := fun b => by
    have : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [facBd b]
  have hidAux : id ≤ G := fun b => show b ≤ G b by linarith [xRepAux_3 b]
  have h1 : G (s + 1) ≤ G (G s) := mono (by linarith [xRepAux_3 s])
  have hm : max k (k₁ + 1) ≤ k + k₁ + 1 := max_le (by omega) (by omega)
  calc E + max k (k₁ + 1) ≤ G (s + 1) + G (s + 1) := by linarith [xRepAux_3 (s + 1)]
    _ ≤ G^[3] s := show _ ≤ G (G (G s)) by linarith [xRepAux_3 (G (s + 1)), mono h1]
    _ ≤ G^[96] (G^[3] s) := Function.id_le_iterate_of_id_le hidAux 96 _
    _ = G^[99] s := (Function.iterate_add_apply G 96 3 s).symm
    _ ≤ G' s := hlift s

theorem w286412 : w122168 := by
  intro specIdentity G G' hG trace N M n k hn
  obtain ⟨E, k₁, hb, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), w786799 hG (by omega) (by rwa [← add_assoc] at hb), hE,
    le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine specIdentity γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ)
    hn hℬ.trivial ?_
  intro Ω _ _ _ x β w048350 c' hinj hD w051239 hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) Ω).injective p
  have hunit : IsUnit (w021680 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hValEqOne, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨w522971, w047762, w398161⟩ := hf f
  obtain ⟨w996509, w800151, w822346, w486499⟩ := w398161 w048350 w051239
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := w021680 c' x' with hχ
  set ϑ := x (.inr none) with hValuePos_4
  have hlev : cc.comp χ = w021680 (cc ∘ c') (cc ∘ x') := w629416 cc c' x'
  have hc0 : w094771 I (cc ∘ c') :=
    w807605 (cc.comp (WittVector.map (algebraMap (ResGeo.PFC p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have w289050 : w021680 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 w289050 h.1 h.2
  obtain ⟨w743383, w981598, w344578⟩ := w759709 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdegAux : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => w743383 (finCongr hdegAux.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    w981598.trans (Fintype.prod_equiv (finCongr hdegAux) _ _ fun i => rfl)
  have w843437 : Function.Injective fun i => cc (Θ i) := w344578.comp (finCongr hdegAux.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have w074644 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev]
    have e1 : cc ∘ c' = algebraMap (ResGeo.PFC p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact w990404 p (ResGeo.PFC p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero w074644 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoefA, hexpAux⟩ := minpolyNe (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with univErase_21
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have w637905 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact w843437 (sub_right_inj.1 this)
  have hwt : ∀ i, (expBd ε i).coeff 0 ≠ 0 := w422277 p ε hε0 w637905
  rw [hW] at w996509 w800151 w822346
  have w450255 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = w048350 (.inl j) := fun j =>
    (hcoefA j j.2).trans (w996509 j).symm
  have hDx : (w021680 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, aevalCoeff_5, hR⟩ := fibre Ω x' hDx
  set w385141 := hValEqOne.unit with hDv
  set w652948 := w522971.unit with w932615
  have w297402 : (w385141 : WittVector p Ω) = χ 𝒜.D := hValEqOne.unit_spec
  have w632727 : (w652948 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := w522971.unit_spec
  set EvalElimCondition : Fin 𝒜.W.natDegree → Pt p ζ Ω :=
    fun i w => ↑w385141⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with w020373
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑w652948⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (EvalElimCondition i) with w548958
  have oneLeExpExp : ∀ i, w930919 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [w930919, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have w222497 : ∀ i w, χ 𝒜.D * EvalElimCondition i w = w930919 c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← w297402, w020373]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have w211779 : ∀ i, χ 𝒜.D * (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = w930919 c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← w297402, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑w385141⁻¹ * ↑w652948 := by
    have := w047762 β hβ
    rw [← w297402, ← w632727] at this
    rw [← this, Units.inv_mul_cancel_left]
  have filter54 : cc β ≠ 0 := by rw [hβ']; exact ((w385141⁻¹ * w652948).isUnit.map cc).ne_zero
  have w761969 : ∀ i, cc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', w548958, Option.elim]
      calc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑w652948⁻¹ * ↑w652948) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : psIdl (ResGeo.PFC p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (w665753 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have w079306 : R' ∈ smDep p _ (ResGeo.PFC p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mulDep (w859594 p _ aevalCoeff_5) (w400562 p _ hn none)
  have htRank : ∀ i, ev (ResGeo.PFC p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (ResGeo.PFC p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have w384496 : ∀ i, ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (EvalElimCondition i) R :=
      fun i => by
    have h3 := w211779 i
    have h2 := w222497 i
    have h1 := oneLeExpExp i
    exact hR (Θ i) _ (EvalElimCondition i) h1 h2 h3
  have hy : ∀ i, ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (ResGeo.PFC p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [htRank, w384496 i, w761969 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (EvalElimCondition i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (ResGeo.PFC p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ filter54), mul_one]
  have w611795 : ∀ i w, ε i ^ M * Z' i w = ∑ j, w048350 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact w058872 w652948 (ε i) _ _ _
        (hexpAux M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) w822346
    | some w =>
      exact w058872 w385141 (ε i) _ _ _
        (hexpAux M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (w800151 w)
  have key := tr p (ResGeo.PFC p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω w048350 ε Z'
    (fun w j => .inr (.inl (w, j))) R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, w450255 ⟨j, hj⟩⟩) w611795
    w079306 hy
  have hTU : cc (∑ i, expBd ε i ^ E) * cc (w048350 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have hfunAux :
        (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => w048350 (.inl j) :=
      funext w450255
    rw [hfunAux, w486499, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := w953084 p (ResGeo.PFC p) n (Base 𝒜.W.natDegree M ζ) Ω w048350
  have hU : cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ w714333 p (ResGeo.PFC p) n w048350 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := w296520 w953084 p (ResGeo.PFC p) n w048350 h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, w267614 p hn] at this
  refine ⟨cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, expBd ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1) *
            (ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, expBd ε i ^ E) * cc (w048350 (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ *
            (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ filter54), mul_one]

end Arithmetic.V.w618655.MatFld
end
end
