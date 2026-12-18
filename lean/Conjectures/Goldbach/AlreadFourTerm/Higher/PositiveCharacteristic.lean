import Conjectures.Goldbach.AlreadFourTerm.Abc.HeightTransfer
import Conjectures.Goldbach.AlreadFourTerm.Abc.IdealNorms
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightFramework




/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M45836 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w715458
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.submoduleMatrix.v542217
open Arithmetic.modularCard (varLocalHeight logDiscr)

section Integers

theorem valNonneg15 (a : ℤ) : 0 ≤ intHt a := Real.log_nonneg (le_max_left _ _)

theorem arithmeticBound (a b : ℤ) : intHt (a * b) ≤ intHt a + intHt b := by
  unfold intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem w640513 {a : ℤ} (ha : a ≠ 0) : intHt a = Real.log |(a : ℝ)| := by
  unfold intHt
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem w676886 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : intHt (a * b) = intHt a + intHt b := by
  rw [w640513 ha, w640513 hb, w640513 (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem w956097 {a : ℤ} (ha : a ≠ 0) (m : ℕ) : intHt (a ^ m) = m * intHt a := by
  induction m with
  | zero => simp [intHt]
  | succ m ih =>
    rw [pow_succ, w676886 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section w474616
variable (bGt : w291650) {F : Type} [Field F] [NumberField F]
include bGt

theorem w137327 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((bGt F).2 x y).1

theorem w608365 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := ((bGt F).2 x y).2.1

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := ((bGt F).2 x x).2.2.1

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := ((bGt F).2 x x).2.2.2.1

theorem w915451 (x y : 𝓞 F) (hy : y ≠ 0) : varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y :=
  ((bGt F).2 x y).2.2.2.2.1 hy

theorem normLeFinrank (x : 𝓞 F) : intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x := ((bGt F).2 x x).2.2.2.2.2.2.1

theorem w500956 (x : 𝓞 F) (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.1 hx

theorem w763320 (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem arithmeticEqLog (m : ℤ) : varLocalHeight (m : 𝓞 F) = intHt m := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem w915336 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have := arithmeticEqLog bGt (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [intHt]

theorem w214858 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have := arithmeticEqLog bGt (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [intHt]

theorem w200685 (x : 𝓞 F) (m : ℕ) : varLocalHeight (x ^ m) ≤ m * varLocalHeight x := by
  induction m with
  | zero => simp [w915336 bGt]
  | succ m ih =>
    rw [pow_succ]
    have := w137327 bGt (x ^ m) x
    push_cast
    linarith

theorem w755273 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : varLocalHeight (∏ i ∈ s, f i) ≤ ∑ i ∈ s, varLocalHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w915336 bGt]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := w137327 bGt (f a) (∏ i ∈ s, f i)
    linarith

theorem w119883 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, varLocalHeight (f i) ≤ B) :
    varLocalHeight (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w214858 bGt, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := w608365 bGt (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (varLocalHeight (f a)) (varLocalHeight (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem w177862 {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, varLocalHeight (A b i) ≤ B) : varLocalHeight A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have htermA : ∀ π : Equiv.Perm μ, varLocalHeight (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hprodA : varLocalHeight (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (w755273 bGt _ _).trans ?_
      calc ∑ i, varLocalHeight (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact hprodA
    · rw [hs, Units.neg_smul, one_smul, houseCanonicalEmbeddingEq bGt]; exact hprodA
  have := w119883 bGt Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => htermA π
  simpa [Fintype.card_perm] using this

theorem w238956 {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, varLocalHeight (f s) ≤ Y) :
    varLocalHeight (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (w755273 bGt _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (w200685 bGt _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem w710942 {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ w094033 κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, varLocalHeight (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra hNeA
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hNeA
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), w214858 bGt]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end w474616

section inverseAux_5
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem w834034 (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : Pt p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (w445050 p K n (β := β) den) = (w092630 p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [w445050, map_pow]
  congr 1
  have key : ∀ W : WittVector p (MatCoeffCarrier K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (MatCoeffCarrier K n (α ⊕ β)))) (fun a => aevalId p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, aevalId, ev, hn]
    exact aeval_X _ _

end inverseAux_5

end Arithmetic.V.v801307.w715458
end
end

/- P.M31305 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w739217
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem w283736 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem w317882 (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (specialize c P) = w021680 (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize, w021680]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [specialize, w021680]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize, w021680]

theorem w133095 (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (specialize c P) = w021680 c y P := by
  exact w317882 (RingHom.id S) c y P

theorem w420577 (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]

theorem w377777 (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (w021680 c x P) = w021680 (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w021680]
  | add P Q hP hQ => simp_all [w021680]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [w021680]

theorem w380003 (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, w283736]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem w071000 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]

end Substitution

section PrAxioms
variable {γ α β σ μ R : Type} [CommRing R]

def w824710 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ v409706 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem w878584 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (w824710 den num e u a E mon q) =
      w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : v409706 α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddAux : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpowA : ∀ (P : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [w824710, w101214, hsub, hmul, hX, w380003]
  · cases b <;> simp only [w824710, w101214, hsub, hmul, hpowA, hX, w380003]
  · simp only [w824710, w101214, hsub, haddAux, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ v409706 α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      w071000]
    simp

def w575590 (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : v409706 α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem w621375 (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (w575590 z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (w101214 den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [w101214, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [w101214, eval_rename, w575590, Function.comp_def]
  · simp [w101214, eval_rename, w575590, Function.comp_def]

end PrAxioms

end Arithmetic.V.v801307.w739217
end
end

/- P.M34581 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.w618655.Field Arithmetic.V.valAuxL Arithmetic.V.MatrixLinearIndependentCondition
open Fintype (card)
variable (G : ℕ → ℕ)

def w338281 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, BddDegA g (ρ i)) → (∀ k, BddDegA g (p k) ∧ BddDegA g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      v732650 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      w536890 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, w015344 u v' (a w) ≠ 0) → (∀ w, w015344 u v' (b w) ≠ 0) →
        w449595 (w015344 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w044721 : Prop := ∀ (S : JetSystem) (lead : S.B → S.σ), S.w892719 lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v →
    S.w192684 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.w105166 lead x v (a w) ≠ 0) ∧ (∀ w, S.w105166 lead x v (b w) ≠ 0) ∧
      logHeight (S.w349835 v) ≤ w449595 (S.w105166 lead x v) (S.w794167 lead x) a b +
        ∑ s, w313156.w485692 S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def w768123 : Prop := ∀ (S : JetSystem) (lead : S.B → S.σ) (g : ℕ), S.w892719 lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.w192684 lead x →
    (w536890 g fun t : S.LeadInlCarrier lead => x (.inl t)) → S.w536890 (G g) x

def w335817 : Prop := ∀ (S : JetSystem) (lead : S.B → S.σ) (n : ℕ), S.w892719 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, w313156.MatDer S.β n (S.ρ i)) → S.w074647 lead (1 / (n + 1)) (G n) fun d => G (n + d)

def w184697 : Prop := ∀ (S : JetSystem) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.w892719 lead → S.w074647 lead ε e C) → S.NumRk5 ε e C

def w682428 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ BddDegA g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ BddDegA (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def w788424 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ BddDegA g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def w360299 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.evalEqPoly j (P.x (T i)) = if i = j then 1 else 0

def w998252 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), w260337 g P T → w360299 P T → card B ≤ g → (∀ β i, w913216 g P.x (u β i)) →
  (∀ β, P.w965591 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, w133511 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (w536890 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w626318 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : MatrixLinearIndependentCondition.v748001 P m k f), f ≠ 0 → w260337 g P T → w360299 P T → w855163 g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ w133511 (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, w913216 g P.x (u a i)) ∧ (∀ a, P.w965591 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.w965591 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (w636813 : Fin m → InfinitePlace F → Fin n) (w348315 : Fin m → FinitePlace F → Fin n),
        w691286 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.w965591 (u a)))
          (fun a i => z.val (u a i)) (w621167 P fun b => z.val (P.x b)) w636813 w348315

def w557829 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : MatrixLinearIndependentCondition.v748001 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), w360299 P T → w260337 g P T → w855163 g 𝒞 →
    (∀ i, BddDegA g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y → w536890 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w315431 : Prop := CharZeroH.w472291 → ∀ G G', Lift G G' → w332159 G → w747220 G → w050735 G →
  w811703 G' (w300917 G')
def w703689 : Prop := ∀ G G', Lift G G' → w332159 G → w811703 G (w300917 G) → w338281 G'
def w093818 : Prop := ∀ G G', Lift G G' → w044721 G'
def w775391 : Prop := ∀ G G', Lift G G' → w768123 G'
def w065694 : Prop := w449102 → ∀ G G', Lift G G' → w338281 G → w044721 G →
  w768123 G → w335817 G'
def w787850 : Prop := w184697 → ∀ G G', Lift G G' → w335817 G → w313156.w299671 G' (w300917 G')
def w039142 : Prop := ∀ G G', Lift G G' → w338281 G → w302033 G' (w300917 G')
def w872573 : Prop := ∀ G G', Lift G G' → w302033 G (w300917 G) → w015560 G' G'
def w681193 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w682428 G'
def w856223 : Prop := ∀ G G', Lift G G' → w682428 G → w788424 G'
def w803928 : Prop := ∀ G G', Lift G G' → w788424 G → w313156.w299671 G (w300917 G) →
  w134627 G' (w300917 G')
def w724341 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w632519 G → w811703 G (w300917 G) →
  w998252 G'
def w805485 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w626318 G'
def w057562 : Prop := w739761 → w919304 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w659887 G →
  w626318 G → w998252 G → w557829 G'
def w851057 : Prop := w866641 → w850248.w469660 → ∀ G, w557829 G → w368785 G (w300917 G)

end Arithmetic.V.w618655.w798481
end
end

/- P.M56690 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.Core

def w126998 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  w647678 n (D * w588920 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def w347211 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (MatCoeffCarrier K n ι)),
  (∀ j < n, D.coeff j ∈ smDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (w588920 n D).coeff j ∈ smDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-w588920 n D).coeff j ∈ smDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w790259 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (w649324 p K n (β := β) den).coeff j ∈ smDep p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ smDep p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w186466 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : Pt p κ (MatCoeffCarrier K n ι)) (i : κ)
  (Z : WittVector p (MatCoeffCarrier K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ smDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ w712334 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * smDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w961100 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (v805014 p K n den num (.inr l)).coeff j ∈
      w712334 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * smDep p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w706934 : Prop := w347211 → w790259 → w186466 → w961100

def w831616 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : MatCoeffCarrier K n (α ⊕ β)),
  0 < n → w445050 p K n (β := β) den ≠ 0 → A ∈ smDep p _ K 1 b → w138053 p K n den num A →
  ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, D p K I A * ((w649324 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - w724118 p I)) * ev K _ (v805014 p K n den num) (monomial I 1)) = 0

def w180145 : Prop := w126998 → w831616

def w518688 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : MatCoeffCarrier K n α) (A : MatCoeffCarrier K n (α ⊕ β)),
  posBd p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * posBd p K n den num t A

def w721636 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  posBd p K n den num t 1 = w445050 p K n (β := β) den ^ (n * t)

def w524374 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : MatCoeffCarrier K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
    posBd p K n den num t A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def w768826 : Prop := w347211 → w790259 → w524374

def w376244 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → w445050 p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : MatCoeffCarrier K n (α ⊕ β)), t ≤ b → A ∈ smDep p _ K 1 b → w138053 p K n den num A →
    w445050 p K n (β := β) den ^ (n * (b - t)) * posBd p K n den num t A ∈
      maxIdealId p K n t b (rel p K n den num) * smDep p _ K 1 (b + n * c * b : ℕ)

def w478137 : Prop := w831616 → w961100 → w790259 → w376244

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M90796 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def w735239 {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : w632181 R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ w358701 : MvPolynomial (w650207 s m) R, (∀ a, w358701.coeff a ∈ V) ∧ PolyH (w112940 p) κ w358701 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (w617962 p u u' t) w358701

def w735338 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : w632181 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (w944057 p) W q → w735239 p K V (2 * W) q 0 0 0

def w442344 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : w632181 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (w944057 p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    PolyH (w125640 p i₀) N (w537215 p R m e i₀ q) → w735239 p K V (4 * W) q e 0 (min N W)

def w752820 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : w632181 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (w944057 p) W q → ∀ e : Fin s → ℤ, w735239 p K V (2 * W) q e 1 W

def v704209 : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e  %  (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def w877294 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), PolyH d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def w270025 : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : TotalTop K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def w169707 : Prop := w286904 p K → w735338 p K → w442344 p K → w752820 p K →
  w270025 K → w865998 p K

def w516008 : Prop := w877294 → w735338 p K

def w729504 : Prop := v704209 p → w877294 → w442344 p K

def w016976 : Prop := v704209 p → w877294 → w752820 p K

end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end

/- P.M93010 -/
section
noncomputable section
namespace Arithmetic.V.v801307
open NumberField Module Arithmetic.modularCard Arithmetic.F AbcStatement

theorem w726462 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ varLocalHeight x := by
  have h := finrankCastPos_2 F x 1 one_ne_zero
  have hspanA : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : logNorm (1 : 𝓞 F) = 0 := by simp [logNorm]
  rw [hspanA, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * varLocalHeight x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold varLocalHeight
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (houseBound_14 w _))
  rw [← Finset.sum_mul, infinitePlaceEqFinrank_4] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * varLocalHeight x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem w347384 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = logNorm x := by
  unfold intHt logNorm
  rw [max_eq_right (NormEqProdEmbeddingsHxyTheory.absNormBound x hx)]

theorem w692435 : w291650 := by
  intro F _ _
  refine ⟨oneLeLogDiscr_2, fun x y => ?_⟩
  obtain ⟨hmul, haddAux, hneg, hnn, hdivAux, hnorm, -, hint⟩ := finrankBoundFinrankNonneg F x y
  refine ⟨hmul, haddAux, hneg, hnn, hdivAux, w726462 x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * varLocalHeight (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [intHt] using this
    · rw [w347384 x hx]
      exact (hnorm hx).2
  · intro hx
    rw [w347384 x hx, infinitePlaceEqNormFinrank x hx]
  · intro L hL
    refine ⟨fun h w => ?_, lBound_8 hL⟩
    have h1 : w (x : F) ≤ Real.exp (varLocalHeight x) := by
      unfold varLocalHeight
      rw [Real.exp_log (by positivity)]
      exact (houseBound_14 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

theorem w869169 : w802908 := finrankFinrankPos_7

end Arithmetic.V.v801307
end
end

/- P.M04412 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP NumberField Module AbcStatement Arithmetic.V.v748001 Arithmetic.V.v756704 Arithmetic.V.v621234
open Arithmetic.submoduleMatrix.Core (BinGauss w647678)
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier v483322)
open Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition (w875186)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def w308684 : Prop := ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, w130144 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → w130144 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    w130144 p K n x c (WittVector.teichmuller p u) → w130144 p K n x c' θ

def w313691 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : psIdl K fun _ : ζ => n) (y : Ω),
    (∀ i, (expBd ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ smDep p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, expBd ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ w714333 p K n x k'

def w029875 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, BddDegA (G (N + E)) τ ∧ w754724 E τ

def w923546 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → w420545 g 𝒜 → BddDegA g τ →
    ∃ ℬ, w420545 (G g) ℬ ∧ v696127 𝒜 M τ ℬ

def w780614 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.v961944 I → w754724 E τ → v696127 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResGeo.PFC p)) f Q₀, w094771 I c → w022963 𝒜 p n k c f Q₀ →
      ∃ R' ∈ smDep p _ (ResGeo.PFC p) 1 k', ℬ.FpDual p n c f Q₀ R'

def w080762 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.v961944 I → w754724 E τ → v696127 𝒜 M τ ℬ →
    w649349 ℬ I d e δ C r ρ → w649349 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def w221508 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 → ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → w094771 I c → ∃ ρ : Pt p Φ (psIdl (MatCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A) (v : Pt p Φ A),
        w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjH fun _ : Fin s => n, t ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierA : WittVector p A) (v' : Pt p Φ A),
          w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierA v' ∧ ∀ f, w647678 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def w766960 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 →
  ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (ResGeo.PFC p)), w094771 I c → ∀ (κ : v943885 Φ B s) (l E k : ℕ) Q R,
    R ∈ smDep p _ _ 1 k → κ.FpDual 𝓜 l E p n c Q R → ∀ J, idlEqP p 1 J ≤ t →
      ∃ R', R' ∈ smDep p _ _ 1 (k + D' : ℕ) ∧ κ.FpDual 𝓜 l (E + D') p n c (D p _ J Q) R'

def w527589 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : MatCoeffCarrier K n (Fin s)), Q ≠ 0 → Q ∈ smDep p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → ProjH fun _ : Fin s => n) (A : Fin m → MatCoeffCarrier K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, idlEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ smDep p _ K 1 e

def w432690 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 →
  ∀ n : ℕ, 0 < n → ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (ResGeo.PFC p), w094771 I c → ∀ Q₀ : MatCoeffCarrier (ResGeo.PFC p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ smDep p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n (Fin s))
      (h : MvPolynomial (Fin s) (ResGeo.PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ smDep p _ _ 1 e ∧ ∀ (κ : v943885 Φ B s) (l E : ℕ) R₀, R₀ ∈ smDep p _ _ 1 k → κ.FpDual 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ smDep p _ _ 1 e ∧ v943885.FpDual 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def w494267 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (g₀ : ℕ), w674945 g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧ ∀ I : Ideal (MvPolynomial γ ℤ), w072041 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), w094771 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : w875186 Λ 𝒜 s g ρ Φ B), w517946 𝓜 c M

def w216022 (g : ℕ) {Φ B : Type} {s : ℕ} (κ : v943885 Φ B s) : Prop := (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def w746291 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (φ : Type) [Fintype φ] (κ : φ → v943885 Φ B s) (l D g : ℕ), w674945 g 𝓜 → l + D + card φ ≤ g →
  (∀ f, w216022 g (κ f)) → ∃ 𝒜 : v748001 γ (Fin s ⊕ Bool) (TowerConstsAux Φ s) φ, w420545 (G g) 𝒜 ∧
    (∀ I, w072041 𝓜 I → 𝒜.v961944 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) Q R,
      (κ f).FpDual 𝓜 l D p n c Q R → 𝒜.FpDual p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 → (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      w021680 c x 𝒜.D ≠ 0 ∧ w930919 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, w930919 c x ϑ (𝒜.z f i) / w021680 c x 𝒜.D = (κ f).tower 𝓜 v u i) ∧
        ∀ f, w930919 c x ϑ (𝒜.β f) / w021680 c x 𝒜.D = (κ f).mvP4 𝓜 l D v u

def w018133 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
  {κ : v943885 Φ B s | w216022 g κ}.Finite ∧ {κ : v943885 Φ B s | w216022 g κ}.ncard ≤ G g

def w967666 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (g : ℕ),
  0 < s → w674945 g 𝓜 → ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
    ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), w072041 𝓜 I →
      w787351 𝓜 I {κ | κ.NatAbsMin l c W A} l D n k (max k A)

def w675986 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (v943885 Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ), g + l + D + p₀ + d ≤ g' → C' ≤ g' →
    1 ≤ g' * r → (∀ κ ∈ 𝒞, w216022 g' κ) → w787351 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → v943885 Φ B s) (b : FinitePlace F → v943885 Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 →
          (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J ≤ w136331 (fun κ : v943885 Φ B s => κ.mvP4 𝓜 l D v u) a b → w739731 e (r * J) t

def w395872 : Prop := ∀ G G', v383889 1 G G' → w308684 G'
def w591479 : Prop := ∀ G G', Lift G G' → w308684 G → w313691 G'
def w004645 : Prop := ∀ G G', v383889 1 G G' → w029875 G'
def w001826 : Prop := ∀ G G', Lift G G' → w923546 G'
def w122168 : Prop := w895891 → ∀ G G', Lift G G' → w313691 G → w780614 G'
def w633369 : Prop := w080762 → ∀ G G', Lift G G' → w029875 G → w923546 G →
  w780614 G → w457236 G (· = 1) → w457236 G' fun _ => True
def w917330 : Prop := v519249 → w567295 → ∀ G G', Lift G G' → w221508 G'
def w744619 : Prop := w309416 → ∀ G G', Lift G G' → w221508 G → w766960 G'
def w513652 : Prop := w309416 → ∀ G G', v383889 1 G G' → w527589 G'
def w505106 : Prop := ∀ G G', Lift G G' → w766960 G → w527589 G → w432690 G'
def w206877 : Prop := ∀ G G', Lift G G' → w494267 G'
def w324776 : Prop := ∀ G G', Lift G G' → w746291 G'
def w283774 : Prop := ∀ G G', Lift G G' → w018133 G'
def w807164 : Prop := w664717 → (∀ (p : ℕ) [Fact p.Prime], submoduleMatrix.SubgroupCoreConditionCondition.w865998 p (ResGeo.PFC p)) →
  ∀ G G', Lift G G' → w494267 G → w967666 G'
def w326947 : Prop := ∀ G G', Lift G G' → w432690 G → w746291 G → w018133 G →
  (w457236 G fun _ => True) → w675986 G'
def w892975 : Prop := w915604 → ∀ G G', Lift G G' → w967666 G → w675986 G →
  w731413 G'

end Arithmetic.V.w618655.MatFld
end
end

/- P.M28704 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.w930355
open MvPolynomial

namespace w161731

variable {σ : Type}

theorem w567830 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    w526300 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold w526300
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem w802252 : w526300 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [w526300]

theorem w423254 (P : MvPolynomial σ ℤ) : w526300 (-P) = w526300 P := by
  simp [w526300, support_neg, Int.natAbs_neg]

theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  rw [w567830 (P + Q) (P.support ∪ Q.support) support_add,
    w567830 P (P.support ∪ Q.support) Finset.subset_union_left,
    w567830 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem w856059 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w802252]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w187810 _ _).trans (Nat.add_le_add_left ih _)

theorem w289370 (m : σ →₀ ℕ) (c : ℤ) : w526300 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w802252]
  · simp [w526300, support_monomial, hc]

theorem w748342 (P Q : MvPolynomial σ ℤ) : w526300 (P * Q) ≤ w526300 P * w526300 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w856059 _ _).trans ?_
  unfold w526300
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (w856059 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, w289370, Int.natAbs_mul]

theorem w775602 : w526300 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', w289370]
  rfl

theorem w192587 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w775602]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w748342 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w473754 (P : MvPolynomial σ ℤ) (n : ℕ) : w526300 (P ^ n) ≤ w526300 P ^ n := by
  simpa using w192587 (Finset.range n) fun _ => P

theorem w663916 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem w585398 (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem w312832 (P : MvPolynomial σ ℤ) (i : σ) :
    w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w856059 _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, w289370, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (w663916 P ha i)

variable {τ : Type}

theorem w225877 {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, MatDer X b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      w526300 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * X ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc w526300 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ w526300 (C (P.coeff d)) * w526300 (∏ i ∈ d.support, Q i ^ d i) := w748342 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, X ^ (b * d i) := by
        rw [C_apply, w289370]
        refine Nat.mul_le_mul_left _ ((w192587 _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (w473754 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * X ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (Nat.mul_le_mul_left _ hsum))

theorem w819278 {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (Q : σ → MvPolynomial τ ℤ)
    (hP : MatDer X a P) (hQ : ∀ i, MatDer X b (Q i)) : MatDer X (a + a * b) (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (w225877 hX P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc w526300 (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * X ^ (a * b) :=
          (w856059 _ _).trans (Finset.sum_le_sum fun d hd => (w225877 hX P hP.1 Q hQ hd).2)
      _ = w526300 P * X ^ (a * b) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hP.2
      _ = X ^ (a + a * b) := (pow_add _ _ _).symm

end w161731

open w161731 in
theorem w633780 : w689631 := by
  intro σ X a b P P' hX
  have hX1 : 1 ≤ X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩ hab
    exact ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(totalDegree_neg P).le.trans h1, (w423254 P).le.trans h2⟩
  · rintro ⟨h1, h2⟩ ⟨h1Impl, h2'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max h1 h1Impl).trans (Nat.le_succ _)), ?_⟩
    calc w526300 (P + P') ≤ w526300 P + w526300 P' := w187810 _ _
      _ ≤ X ^ max a b + X ^ max a b :=
        Nat.add_le_add (h2.trans (Nat.pow_le_pow_right hX1 (le_max_left _ _)))
          (h2'.trans (Nat.pow_le_pow_right hX1 (le_max_right _ _)))
      _ = 2 * X ^ max a b := by ring
      _ ≤ X * X ^ max a b := Nat.mul_le_mul_right _ hX
      _ = X ^ (max a b + 1) := by ring
  · rintro ⟨h1, h2⟩ ⟨h1Impl, h2'⟩
    exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h1 h1Impl),
      (w748342 _ _).trans ((Nat.mul_le_mul h2 h2').trans_eq (pow_add _ _ _).symm)⟩
  · rintro i ⟨h1, h2⟩
    refine ⟨(w585398 P i).trans (h1.trans (by omega)), ?_⟩
    calc w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := w312832 P i
      _ ≤ X ^ b * X ^ b := Nat.mul_le_mul (h1.trans (Nat.lt_pow_self hX).le) h2
      _ = X ^ (2 * b) := by ring
  · intro τ Q hP hQ
    exact w819278 hX1 P Q hP hQ

end Arithmetic.submoduleMatrix.w930355
end
end

/- P.M00631 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.w008858
open MvPolynomial WVD

section Weight

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def w384247 (x : ℤ) : AddSubgroup (MvPolynomial σ R) := {
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}, add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb) }

theorem w367075 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ w384247 w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl

theorem w734590 (a : R) : C a ∈ w384247 (σ := σ) w 0 := (w367075 w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem w816979 (v : σ) : (X v : MvPolynomial σ R) ∈ w384247 w (w v) :=
  (w367075 w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def w883223 : MulSubgroups (MvPolynomial σ R) where
  F := w384247 w
  one := C_1 (R := R) ▸ w734590 w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem w767254 : Monotone (w883223 (R := R) w).F := fun _ _ hxy _ hP =>
  (w367075 w).2 fun b hb => ((w367075 w).1 hP b hb).trans hxy

theorem w134677 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ w384247 w (N : ℤ) ↔ PolyH w N P := by
  simp only [w367075, PolyH, Nat.cast_le]

theorem w797579 {S : Type} [CommRing S] (Φ : MulSubgroups S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring

theorem w756350 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ w384247 w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ w384247 w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ w384247 w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (w883223 w').one
    | insert v t hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.cast_add]
      have h1 := w797579 (w883223 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (w883223 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support

theorem w066292 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ w384247 w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ w384247 w x) :
    aeval φ Q ∈ w384247 w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (w883223 w').mul (w734590 w' (Q.coeff b)) (w756350 w w' φ hφ b)
  rw [zero_add] at h
  exact w767254 w' ((w367075 w).1 hQ b hb) h

end Weight

variable (p : ℕ) [Fact p.Prime]

theorem w345637 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (inlE p x₀ y) = inlE p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [inlE]
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs <;> simp

def w380395 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  inlE p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else inlE p 1 fun j => y (i, j))

theorem w092330 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (w380395 p y n i₀ i) = w380395 p (fun v => g (y v)) n i₀ i := by
  unfold w380395
  split_ifs <;> simp [w345637]

def w615160 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) (v : Fin s × Fin m) :
    w632181 R s m :=
  (w380395 p (X : Fin s × Fin m → w632181 R s m) (e v.1  %  (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)

theorem w058014 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    w537215 p R m e i₀ = aeval (w615160 p R m e i₀) :=
  rfl

theorem w799625 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    Coeff3 (w883223 (R := R) (w944057 p (s := s) (m := m))) 0 m (inlE p (A := w632181 R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlE] using (w883223 (R := R) (w944057 p (s := s) (m := m))).one
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs with h
    · refine w767254 _ (le_of_eq ?_) (w816979 (R := R) (w944057 p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [w944057]
      push_cast
      ring
    · exact zero_mem _

theorem w950772 {R : Type} [CommRing R] {s m : ℕ} [CharP (w632181 R s m) p] (n : ℕ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (w380395 p (X : Fin s × Fin m → w632181 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      w384247 (w944057 p) (w944057 p v : ℤ) := by
  have hm := w767254 (R := R) (w944057 p (s := s) (m := m))
  have h1 : Coeff3 (w883223 (R := R) (w944057 p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else inlE p (A := w632181 R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact AnalyticAtH.toR hm AnalyticAtH.ackMem
    · exact w799625 p v.1
  have h : Coeff3 (w883223 (R := R) (w944057 p (s := s) (m := m))) 0 m
      (w380395 p (X : Fin s × Fin m → w632181 R s m) n i₀ v.1) := by
    unfold w380395
    simpa only [add_zero] using Coeff3.mul hm (Coeff3.pow hm (w799625 p i₀) n) h1
  have hvAux := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [w944057]
  push_cast
  ring

variable (K : Type) [Field K] [CharP K p]

theorem w823016 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : w632181 R s m) (N : ℕ) (hQ : PolyH (w944057 p) N Q) : PolyH (w944057 p) N (w537215 p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (w632181 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (w632181 R s m)).injective p
    rw [← w134677] at hQ ⊢
    rw [w058014]
    exact w066292 _ _ _ (fun v => w950772 p _ i₀ v) hQ

theorem w141194 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : w632181 R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (w537215 p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      w615160 p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨w615160 p K m e i₀ v, by
      unfold w615160
      rw [← WittVector.map_coeff, w092330]
      simp [map_X]⟩
  rw [w058014, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have hprodA : (c.prod fun v k => w615160 p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, w615160 p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 hprodA
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)

theorem w799654 {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : w632181 R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (w537215 p R m e i₀ Q) =
      eval₂ f (fun v => (w380395 p v' (e v.1  %  (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (w632181 R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (w537215 p R m e i₀ Q) = _
  rw [w058014, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, w615160]
  rw [← WittVector.map_coeff, w092330]
  simp

end Arithmetic.submoduleMatrix.elim2.w008858

open Arithmetic.submoduleMatrix.elim2.w008858 in
theorem Arithmetic.submoduleMatrix.elim2.w193775 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.w970494 p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => w823016 p K e i₀ Q N hN, fun V hV b => w141194 p K e i₀ Q V hV b,
    fun A _ f v' => w799654 p e i₀ Q f v'⟩
end
end

/- P.M67324 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open APF APF.PPM.WCP MvPolynomial

section bGt
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem w251555 : Monotone (w714333 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => depIffSupp.2 fun d hd => (depIffSupp.1 hQ d hd).trans hab

theorem w386298 (c : K) : algebraMap K S c ∈ w714333 p K n x 0 := by
  classical
  refine ⟨C c, depIffSupp.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [idlEqP]
    · exact absurd rfl hd
  · simp

theorem w732725 : (1 : S) ∈ w714333 p K n x 0 := by
  simpa using w386298 p K n x 1

theorem w346921 {a b : ℝ} {y z : S} (hy : y ∈ w714333 p K n x a) (hz : z ∈ w714333 p K n x b) :
    y * z ∈ w714333 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mulDep hQ hR, by simp⟩

theorem w115614 {a : ℝ} {y : S} (hy : y ∈ w714333 p K n x a) (e : ℕ) :
    y ^ e ∈ w714333 p K n x (e * a) := by
  induction e with
  | zero => simpa using w732725 p K n x
  | succ e ih =>
    have h := w346921 p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem w421733 {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ w714333 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ w714333 p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w251555 p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ w714333 p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using w732725 p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact w346921 p K n x (w115614 p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem w825008 (v : inrE fun _ : η => n) : (X v : psIdl K fun _ : η => n) ∈ smDep p (fun _ : η => n) K 1 (natBd p v) :=
  depIffSupp.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [idlEqP, Finsupp.weight_single]

theorem w870894 (l : η) : w130144 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, w825008 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem w663776 (m : ℤ) : w130144 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact w386298 p K n x _

def w565369 : WVD.MulSubgroups S where
  F z := (w714333 p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using w732725 p K n x
  mul := fun ha hb => by
    have h := w346921 p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem w404653 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    w130144 p K n x c a ↔ WVD.AnalyticAtH (w565369 p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end bGt

theorem w953084 : w800262 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨w251555 p K n x, w732725 p K n x, fun a b y z => w346921 p K n x,
    w870894 p K n x, w663776 p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (w404653 p K n x hn).1 ha
      have hb' := (w404653 p K n x hn).1 hb
      exact ⟨(w404653 p K n x hn).2 (ha'.add hb'), (w404653 p K n x hn).2 ha'.exAlgClos⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (w404653 p K n x hn).1 ha
      have hb' := (w404653 p K n x hn).1 hb
      exact (w404653 p K n x hn).2 ((ha'.mul hb').ofeqA (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine w421733 p K n x (fun v : inrE fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * natBd p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : inrE fun _ : η' => n => (c : ℝ) * natBd p v) d = c * idlEqP p 1 d := by
        rw [idlEqP, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (depIffSupp.1 hQ d hd) (Nat.cast_nonneg c)

end Arithmetic.V.v748001
end
end

/- P.M26718 -/
section
noncomputable section

namespace Arithmetic.submoduleMatrix.elim2

namespace w031176

open MvPolynomial WVD

section w397142

def w719803 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then w719803 step k else 0) j
termination_by j

theorem w615627 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hstepA : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    w719803 step j = step (w719803 step) j := by
  rw [w719803]
  exact hstepA _ _ _ fun k hk => by simp [hk]

end w397142

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem w992719 (Φ : TotalTop K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx

theorem w900671 (Φ : TotalTop K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hprodA : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      simpa using Φ.mul (w992719 Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (hprodA b.support))

theorem w585398 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem w071838 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (wittVec22 p K b Q).coeff 0 = f (w733208 p K x Q) := by
  change WittVector.constantCoeff (eval₂ (coeffEqSupp p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v

theorem w599059 {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (depSR.algIndepEqZero j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

def w303274 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → w632181 R s m) (o : Option (Fin s)) :
    WittVector p (w632181 R s m) :=
  o.elim (inlE p (C y) fun k : Fin m => e k) fun i => inlE p (C (ξ i)) fun k => X (i, k)

theorem w487694 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → w632181 R s m) (o : Option (Fin s)) :
    (w303274 p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl

theorem w381660 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → w632181 R s m) {n : ℕ}
    (hn : n < m) : (w303274 p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]

theorem w950017 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → w632181 R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (w303274 p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : w632181 R s m) else 0) = _
  simp [hn]

theorem w939252 (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → w632181 R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    depSR.algIndepEqZero j (w303274 p y ξ m e o) = depSR.algIndepEqZero j (w303274 p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [w599059, w599059]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl

variable [Fact p.Prime] {H g : ℕ} {Φ : TotalTop K R s H} {y : R} {ξ : Fin s → R}

def w279590 (E : v883623 p K Φ g y ξ) (m : ℕ) (e : ℕ → w632181 R s m) (j : ℕ) : w632181 R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (w303274 p y ξ m e (some i)).coeff (j + 1) +
      (wittVec22 p K (fun o => depSR.algIndepEqZero j (w303274 p y ξ m e o)) E.P).coeff (j + 1))

def w758340 (E : v883623 p K Φ g y ξ) (m : ℕ) : ℕ → w632181 R s m :=
  w719803 (w279590 p E m)

theorem w617167 (E : v883623 p K Φ g y ξ) (m : ℕ) (e e' : ℕ → w632181 R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : w279590 p E m e j = w279590 p E m e' j := by
  unfold w279590
  have ht : (fun o => depSR.algIndepEqZero j (w303274 p y ξ m e o)) = fun o => depSR.algIndepEqZero j (w303274 p y ξ m e' o) :=
    funext (w939252 p y ξ h)
  rw [ht]
  rfl

theorem w338612 (E : v883623 p K Φ g y ξ) (m j : ℕ) :
    w758340 p E m j = w279590 p E m (w758340 p E m) j :=
  w615627 _ (w617167 p E m) j

theorem evalMemPow_2 (hW : w048226 p) (hT : w738273) [CharP R p] (E : v883623 p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : MulSubgroups (w632181 R s m)) (w434792 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → w632181 R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (wittVec22 p K (fun o => depSR.algIndepEqZero j (w303274 p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, w615786, w857824⟩, hI₁, w873329⟩ := hW (w632181 R s m) Ψ α (j + 1) w434792
  obtain ⟨⟨matrixMvPoly_41, w778414, w341983⟩, hI₀, -⟩ := hW (w632181 R s m) Ψ 0 (j + 1) w434792
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have w863238 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (w857824 γ w).2 (hI₁ γ w h).1
  have w718504 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ matrixMvPoly_41.F γ := fun γ w h => (w341983 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (w857824 _ w).2 ((hI₁ γ w h).2 h0)
  have w062246 : ∀ (γ : ℤ) w, w ∈ matrixMvPoly_41.F γ → AnalyticAtH Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (w341983 γ w).1 h k hk
  have w760891 : ∀ (γ : ℤ) (t : w632181 R s m), t ∈ Ψ.F γ →
      AnalyticAtH Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, AnalyticAtH Ψ 0 (j + 1) (coeffEqSupp p K (w632181 R s m) r) := by
    intro r k _
    rw [zero_mul, coeffEqSupp, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, coeffEqSupp p K (w632181 R s m) r ∈ Ψ₁.F 0 := fun r => w863238 0 _ (hcst r)
  have hc₀ : ∀ r, coeffEqSupp p K (w632181 R s m) r ∈ matrixMvPoly_41.F 0 := fun r => w718504 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (w632181 R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (w632181 R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (depSR.algIndepEqZero j (w303274 p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have w518885 : ∀ o, depSR.algIndepEqZero j (w303274 p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, w599059, w487694]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have hcomapA : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact w863238 _ _ (w760891 _ _ (hcomapA o))
  have ha₀ : ∀ o, a o ∈ matrixMvPoly_41.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact w718504 _ _ (w760891 _ _ (hcomapA o))
  have w555566 : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : w632181 R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine w434792 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (w549586 g E.i₀ i : ℤ) := by
      unfold w549586; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (w857824 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hk0Aux
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [w599059]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [w381660           p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [w950017           p y ξ e i hnm]
          convert w555566 i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := coeffEqSupp p K (w632181 R s m) with w215133
  have w235021 : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have w455624 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have w782627 : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have hdegAux : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, hrem⟩ := hT (WittVector p K) (WittVector p (w632181 R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P w615786 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hdegAux
  have w933932 : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ matrixMvPoly_41.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (w632181 R s m)) (Option (Fin s)) c matrixMvPoly_41 1 0 (g - 1) a 0 Q
      w778414 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := w071838 p (IsScalarTower.toAlgHom K R (w632181 R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (w062246 _ _ (w933932 E.P hdegAux)) hP0
  obtain ⟨tt, httAux⟩ : ∃ tt : Option (Fin s) → WittVector p (w632181 R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hXDistinct : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (w585398 o E.P).trans hdegAux
  have w345153 : ∀ o, AnalyticAtH Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [httAux]; exact w760891 _ _ (by simpa using w062246 _ _ (w933932 _ (hXDistinct o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (w062246 _ _ (sub_mem (w933932 _ (hXDistinct o)) (w718504 _ _ (w345153 o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, httAux]
    exact sub_eq_zero.2 rfl
  obtain ⟨iteratedPreimage, hp1, hp2, hp3, w431311⟩ : ∃ iteratedPreimage : Bool × Option (Option (Fin s)) → WittVector p (w632181 R s m),
      iteratedPreimage (false, none) = eval₂ c a E.P ∧
      iteratedPreimage (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, iteratedPreimage (false, some o) = tt o * h o) ∧
      (∀ o, iteratedPreimage (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, iteratedPreimage x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun w215611 => iteratedPreimage (true, w215611)),
      Fintype.sum_option (fun w215611 => iteratedPreimage (false, w215611)), hp1, hp2]
    simp only [hp3, w431311]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      w403795 p Ψ α (-(2 * g : ℤ)) (j + 1) (iteratedPreimage x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (w857824 _ _).1 (w615786 (by linarith) hPa)
    · rw [hp3]
      exact (w857824 _ _).1 (w615786 (by linarith) (Ψ₁.mul (w863238 _ _ (w345153 o)) (hh₁ o)))
    · rw [hp2]; exact (w857824 _ _).1 (w615786 (by linarith) hrem)
    · rw [w431311]; exact (w857824 _ _).1 (w615786 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hcar := w873329 (-(2 * g : ℤ)) _ Finset.univ iteratedPreimage hball (j + 1) (by omega) le_rfl
  have subMemL : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine w434792 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((w857824 γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have hcoefA : ∀ x, (iteratedPreimage x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact subMemL _ _ hPa (by linarith)
    · rw [hp3, httAux, WVD.wittEqCoeff]
      simp [hh, w599059]
    · rw [hp2]; exact subMemL _ _ hrem (by linarith)
    · rw [w431311]; exact subMemL _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have w687996 : (∑ x, iteratedPreimage x).coeff (j + 1) - ∑ x, (iteratedPreimage x).coeff (j + 1) + ∑ x, (iteratedPreimage x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := add_mem (w434792 hle hcar) (sum_mem fun x _ => hcoefA x)
  rw [sub_add_cancel] at w687996
  show (eval₂ c (fun o => depSR.algIndepEqZero j (w303274 p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => depSR.algIndepEqZero j (w303274 p y ξ m e o)) = a + h from funext w518885, hsum]
  exact w687996

theorem w015135 (hW : w048226 p) (hT : w738273) [CharP R p] (E : v883623 p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : MulSubgroups (w632181 R s m)) (w434792 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * w758340 p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have hptAux : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have hdegAux : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have w513159 : ∀ o, w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => w900671 Φ _ hc0 _ hptAux ((w585398 o E.P).trans hdegAux)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (w513159 (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have hMulEqOne_2 : E.M * E.M' = 1 := by
    simp only [v883623.M, v883623.M']
    linear_combination
      (E.u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, w758340 p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (w992719 Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMulEqOne_2, one_pow, map_one, one_mul] at h3
    refine w434792 (le_of_eq ?_) h3
    push_cast; ring
  have hr := evalMemPow_2 p hW hT E hα hg Ψ w434792 hC hX (w758340 p E m) hj he
  have hkeyAux : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [v883623.M']
    linear_combination (-E.u') * E.hu
  rw [w338612, w279590, ← mul_assoc, mul_neg, ← map_mul, hkeyAux,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [w950017 p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have hr4 : w549586 g E.i₀ i = 4 * g := by simp [w549586, hi]
      rw [hr4] at hx
      refine w434792 (le_of_eq ?_) (Ψ.mul (hC _ _ (w992719 Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (w513159 (some i))
        rwa [hg'] at this
      have w128653 : w549586 g E.i₀ i = 8 * g := by simp [w549586, hi]
      rw [w128653] at hx
      refine w434792 ?_ (Ψ.mul (hC _ _ (w992719 Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (w434792 (le_of_eq ?_)
      (Ψ.mul (hC _ _ (w992719 Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring

theorem w882736 [CharP K p] (hL : w568536 p) (E : v883623 p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (w758340 p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : w632181 R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have w063781 : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have w744408 : ∀ r, φ (C r) = f r := fun r => by rw [← w063781, eval₂_C]; rfl
  have w249483 : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← w063781, eval₂_X]
  have hmapAux : ∀ w : WittVector p K, WittVector.map φ (coeffEqSupp p K (w632181 R s m) w) = coeffEqSupp p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [coeffEqSupp, coeffEqSupp, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, w744408, AlgHom.commutes]
  have hb0Aux : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hagreeA : ∀ o, depSR.algIndepEqZero j (o.elim Y x) =
      WittVector.map φ (depSR.algIndepEqZero j (w303274 p y ξ m (w758340 p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, w599059, w599059]
    split_ifs with hn
    · rcases n with _ | n
      · rw [w487694, w744408, hb0Aux]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [w381660           p y ξ _ hnm, ← w063781]
          exact ih n (by omega) hnm
        · rw [w950017           p y ξ _ i hnm, w249483]
          rfl
    · rw [map_zero]
  have hlinAux := hL (WittVector p K) A (Option (Fin s)) (coeffEqSupp p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at hlinAux
  rw [show (eval₂ (coeffEqSupp p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at hlinAux
  have htrAux : eval₂ (coeffEqSupp p K A) (fun o => depSR.algIndepEqZero j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (coeffEqSupp p K (w632181 R s m)) (fun o => depSR.algIndepEqZero j (w303274 p y ξ m (w758340 p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext hmapAux).symm
    · funext o; exact hagreeA o
  have hlev : ∀ o, (eval₂ (coeffEqSupp p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    w071838 p f _ _ hb0Aux _
  rw [htrAux, WittVector.map_coeff, Fintype.sum_option] at hlinAux
  simp only [hlev, Option.elim_none, Option.elim_some] at hlinAux
  have hq : (f E.u * f (w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [w338612, w279590, w063781]
  unfold wittVec22
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, w744408]
  simp only [w950017 p y ξ _ _ hj, w249483]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * hlinAux + (-Y.coeff (j + 1)) * hq

end Witt

end w031176

open MvPolynomial w031176 in
theorem w483559 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w090059 p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => w758340 p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    w882736 p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, w434792, hΨ, w800569, w563723⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (w015135 p hW hT E hg hα Ψ w434792 w800569 w563723 j j.2)

end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M22206 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.w817985
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2

section Weight
variable {p : ℕ}

theorem v551194 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem finsuppBound_3 {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [v551194, v551194]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem w268167 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : w125640 p i v ≤ w944057 p v := by
  unfold w125640 w944057
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem w286275 {s m : ℕ} (i : Fin s) (a : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (w125640 p i) a = ∑ j : Fin m, a (i, j) * p ^ ((j : ℕ) + 1) := by
  rw [v551194, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [w125640, mul_ite]

variable [Fact p.Prime]

theorem w163867 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (w944057 p) b := by
  have hvAux : 0 < w944057 p v := by
    unfold w944057
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [v551194]
  calc b v ≤ b v * w944057 p v := Nat.le_mul_of_pos_right _ hvAux
    _ ≤ ∑ u, b u * w944057 p u :=
      Finset.single_le_sum (f := fun u => b u * w944057 p u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

theorem finsuppBd2 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (w944057 p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((w163867 b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)

theorem w294155 {y y' w₀ : ℕ} (h : y ≤ y') {b : Fin s × Fin m →₀ ℕ} (hb : v448075 p l y w₀ b) :
    v448075 p l y' w₀ b := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hT : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
  refine ⟨fun i => (h1 i).trans ?_, h2, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hT
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem w591329 {w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (w944057 p) b ≤ w₀) :
    v448075 p l (w₀ + l) w₀ b := by
  have hT : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine ⟨fun i => ?_, hb, ?_⟩
  · have hd : Finsupp.weight (w125640 p i) b ≤ w₀ := (finsuppBound_3 (w268167 i) b).trans hb
    have hT' : (1 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast hT
    have hd' : ((Finsupp.weight (w125640 p i) b : ℕ) : ℤ) ≤ w₀ := by exact_mod_cast hd
    have hw : (w₀ : ℤ) ≤ w₀ * (p : ℤ) ^ m := le_mul_of_one_le_right (by positivity) hT'
    have hd0Aux : (0 : ℤ) ≤ ((Finsupp.weight (w125640 p i) b : ℕ) : ℤ) := by positivity
    have hAlgNeZero : (0 : ℤ) ≤ l * (p : ℤ) ^ m := by positivity
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  · calc w₀ ≤ (w₀ + l) * p ^ m := (Nat.le_add_right w₀ l).trans (Nat.le_mul_of_pos_right _ hT)
      _ ≤ _ := Nat.le_add_left _ _

theorem submodLeZMod {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (w944057 p) b ≤ w₀)
    (hc : ¬ v448075 p l c w₀ b) :
    ∃ y, c < y ∧ y ≤ w₀ + l ∧ v448075 p l y w₀ b ∧ ¬ v448075 p l (y - 1) w₀ b := by
  classical
  have hex : ∃ y, v448075 p l y w₀ b := ⟨_, w591329 p l hb⟩
  have hpos : c < Nat.find hex := by
    by_contra h
    exact hc (w294155 p l (not_lt.1 h) (Nat.find_spec hex))
  exact ⟨Nat.find hex, hpos, Nat.find_min' hex (w591329 p l hb), Nat.find_spec hex,
    Nat.find_min hex (by omega)⟩

theorem w257956 {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : v448075 p l c w₀ b) :
    w₀ ≤ (m * s * (l + c) + c) * p ^ m := by
  obtain ⟨h1, -, h3⟩ := hb
  have hdegAux : ∀ i, Finsupp.weight (w125640 p i) b ≤ (l + c) * p ^ m := fun i => by
    have h := (abs_le.1 (h1 i)).2
    have : ((Finsupp.weight (w125640 p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hptAux : ∀ v : Fin s × Fin m, w944057 p v ≤ m * ∑ i, w125640 p i v := fun v => by
    have hs : ∑ i, w125640 p i v = p ^ ((v.2 : ℕ) + 1) := by simp [w125640]
    rw [hs]
    unfold w944057
    exact Nat.mul_le_mul_right _ v.2.isLt
  have heq : Finsupp.weight (fun v => m * ∑ i, w125640 p i v) b = m * ∑ i, Finsupp.weight (w125640 p i) b := by
    simp only [v551194, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
  have hwt : Finsupp.weight (w944057 p) b ≤ m * ∑ i, Finsupp.weight (w125640 p i) b := (finsuppBound_3 hptAux b).trans heq.le
  have hsum : ∑ i, Finsupp.weight (w125640 p i) b ≤ s * ((l + c) * p ^ m) :=
    (Finset.sum_le_sum fun i _ => hdegAux i).trans (by simp)
  calc w₀ ≤ Finsupp.weight (w944057 p) b + c * p ^ m := h3
    _ ≤ m * (s * ((l + c) * p ^ m)) + c * p ^ m :=
      Nat.add_le_add_right (hwt.trans (Nat.mul_le_mul_left _ hsum)) _
    _ = _ := by ring

end Shell

section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H)

theorem w992719 {x : R} (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx

theorem w792247 {ι : Type} (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w166926 (a : K) : algebraMap K R a ∈ Φ.F 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Φ.one

theorem w154845 {S σ ι : Type} [CommSemiring S] [Fintype σ] (c : S →+* R)
    (hc : ∀ z, c z ∈ Φ.F 0) (x : σ → R) (hx : ∀ i, x i ∈ Φ.F 1) (t : Finset ι) (a : ι → σ →₀ ℕ) (r : ι → S)
    {d : ℕ} (hd : ∀ j ∈ t, ∑ i, a j i ≤ d) : eval₂ c x (∑ j ∈ t, monomial (a j) (r j)) ∈ Φ.F d := by
  rw [eval₂_sum]
  refine Submodule.sum_mem _ fun j hj => Φ.mono (hd j hj) ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simpa using Φ.mul (hc (r j)) (w792247 Φ _ _ _ fun i _ => w992719 Φ (hx i) (a j i))

end Degree

section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
  {s H : ℕ} (Φ : TotalTop K R s H)

theorem w413328 {g : ℕ} {y : R} {ξ : Fin s → R} (E : v883623 p K Φ g y ξ) (o : Option (Fin s)) :
    w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) := by
  have hP : pderiv o E.P = ∑ a ∈ E.P.support, monomial (a - Finsupp.single o 1) (E.P.coeff a * (a o : _)) := by
    conv_lhs => rw [E.P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => pderiv_monomial
  rw [w733208, hP]
  refine w154845 Φ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K)))
    (fun z => ?_) (fun o : Option (Fin s) => o.elim y ξ) (fun o => ?_) E.P.support
    (fun a => a - Finsupp.single o 1) (fun a => E.P.coeff a * (a o : WittVector p K)) fun a ha => ?_
  · rw [RingHom.comp_apply]
    exact w166926 Φ _
  · cases o with
    | none => exact E.mem.1
    | some i => exact E.mem.2.1 i
  · have h1 := le_totalDegree ha
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
    have h2 := E.deg
    calc ∑ i, (a - Finsupp.single o 1 : Option (Fin s) →₀ ℕ) i ≤ ∑ i, a i :=
          Finset.sum_le_sum fun i _ => by simp only [Finsupp.coe_tsub, Pi.sub_apply]; exact Nat.sub_le _ _
      _ ≤ g - 1 := by omega

theorem w782932 {g : ℕ} {y : R} {ξ : Fin s → R} (E : v883623 p K Φ g y ξ) (hg : 0 < g) : E.M ∈ Φ.F g := by
  refine Submodule.neg_mem _ ?_
  have h := Φ.mul E.mem.2.2.1 (w413328 Φ E (some E.i₀))
  rwa [show 1 + (g - 1) = g by omega] at h

theorem w698058 {g : ℕ} {y : R} {ξ : Fin s → R} (E : v883623 p K Φ g y ξ) (hg : 0 < g) : E.M' ∈ Φ.F g := by
  refine Submodule.neg_mem _ ?_
  have h := Φ.mul E.mem.2.2.2 (w413328 Φ E none)
  rwa [show 1 + (g - 1) = g by omega] at h

theorem w376939 {g : ℕ} {y : R} {ξ : Fin s → R} (E : v883623 p K Φ g y ξ) : E.M * E.M' = 1 := by
  have key : ∀ u u' a b : R, u * b = 1 → u' * a = 1 → -(u * a) * -(u' * b) = 1 :=
    fun u u' a b hb ha => by linear_combination (u' * a) * hb + ha
  exact key _ _ _ _ E.hu E.hu'

end Edge

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
  {s H g m : ℕ} {Φ : TotalTop K R s H} {B : Type} [DecidableEq B] (𝒯 : v370472 p K Φ g B)
  (η : B → Fin m → w632181 R s m) (N : ℕ)

theorem w731253 {β : B} : 𝒯.rk β = 0 ↔ β = 𝒯.root :=
  ⟨fun h => by
    by_contra hNeA
    have := (𝒯.step β hNeA).1
    omega, fun h => h ▸ 𝒯.w947049⟩

theorem w847278 (Q₀ : w632181 R s m) (n : ℕ) : w770573 p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [w770573]

theorem w434509 (Q₀ : w632181 R s m) (n : ℕ) {β : B} (h : β ≠ 𝒯.root) :
    w770573 p K 𝒯 η N Q₀ (n + 1) β =
      inlBd2 (𝒯.pos β) (η β) (𝒯.E β h).M' N (w770573 p K 𝒯 η N Q₀ n (𝒯.par β)) := by
  simp only [w770573, dif_neg h]

theorem w516885 (n : ℕ) (β : B) :
    ∃ L : w632181 R s m →ₗ[R] w632181 R s m, ∀ Q₀, w770573 p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun Q₀ => by simp [w770573]⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, w847278]; rfl⟩
    · obtain ⟨L, hL⟩ := ih (𝒯.par β)
      refine ⟨LinearMap.mulLeft R (C ((𝒯.E β h).M' ^ N)) ∘ₗ
        (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
        fun Q₀ => ?_⟩
      rw [w434509 𝒯 η N Q₀ n h, hL]
      rfl

theorem w854575 (Q₀ : w632181 R s m) (n : ℕ) :
    ∀ β : B, 𝒯.rk β ≤ n → w770573 p K 𝒯 η N Q₀ (n + 1) β = w770573 p K 𝒯 η N Q₀ n β := by
  induction n with
  | zero =>
    intro β hβ
    rw [(w731253 𝒯 (β := β)).1 (by omega), w847278, w847278]
  | succ n ih =>
    intro β hβ
    by_cases h : β = 𝒯.root
    · rw [h, w847278, w847278]
    · have h1 := (𝒯.step β h).1
      rw [w434509 𝒯 η N Q₀ _ h, w434509 𝒯 η N Q₀ _ h, ih _ (by omega)]

theorem w487964 (Q₀ : w632181 R s m) {n : ℕ} {β : B} (hn : 𝒯.rk β ≤ n) :
    w770573 p K 𝒯 η N Q₀ n β = w770573 p K 𝒯 η N Q₀ (𝒯.rk β) β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, w854575 𝒯 η N Q₀ _ β (by omega), ih (by omega)]

theorem w204340 (Q₀ : w632181 R s m) {β : B} (h : β ≠ 𝒯.root) :
    w770573 p K 𝒯 η N Q₀ (𝒯.rk β) β = inlBd2 (𝒯.pos β) (η β) (𝒯.E β h).M' N
      (w770573 p K 𝒯 η N Q₀ (𝒯.rk (𝒯.par β)) (𝒯.par β)) := by
  have h1 := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.rk β = r + 1 := ⟨𝒯.rk β - 1, by omega⟩
  rw [hr, w434509 𝒯 η N Q₀ r h, w487964 𝒯 η N Q₀ (by omega)]

end Frames

section w791034
variable {s m : ℕ}

def w842390 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) : inrE (fun _ : Fin s => m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v =>
    if h : v.1.2 = 0 then k v.1.1 else a (v.1.1, ⟨v.1.2 - 1, by have := v.2; simp only at this; omega⟩)

theorem w029498 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) :
    w842390 a k ⟨(i, 0), Nat.succ_pos m⟩ = k i := by
  simp [w842390]

theorem w879817 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) (j : Fin m) :
    w842390 a k ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩ = a (i, j) := by
  simp [w842390]

theorem w851550 :
    Function.Injective fun x : (Fin s × Fin m →₀ ℕ) × (Fin s → ℕ) => w842390 x.1 x.2 := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  simp only at h
  have hk : k = k' := funext fun i => by
    have := DFunLike.congr_fun h ⟨(i, 0), Nat.succ_pos m⟩
    rwa [w029498, w029498] at this
  have ha : a = a' := Finsupp.ext fun v => by
    have := DFunLike.congr_fun h ⟨(v.1, (v.2 : ℕ) + 1), Nat.succ_lt_succ v.2.isLt⟩
    rwa [w879817, w879817] at this
  rw [hk, ha]

def w246293 (s m : ℕ) : Fin s × Fin (m + 1) ≃ inrE (fun _ : Fin s => m + 1) where
  toFun x := ⟨(x.1, x.2), x.2.isLt⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem w551195 {M : Type} [CommMonoid M] (φ : inrE (fun _ : Fin s => m + 1) → M) :
    ∏ v, φ v = ∏ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ *
      ∏ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (w246293 s m).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ]
  rfl

theorem w324739 {M : Type} [AddCommMonoid M] (φ : inrE (fun _ : Fin s => m + 1) → M) :
    ∑ v, φ v = ∑ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ +
      ∑ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (w246293 s m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  rfl

theorem w538021 (p : ℕ) [Fact p.Prime] (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) {d : ℕ}
    (hk : ∀ i, k i ≤ p ^ m) (ha : ∀ i, Finsupp.weight (w125640 p i) a ≤ d * p ^ m) :
    idlEqP p (1 : Fin s → ℝ) (w842390 a k) ≤ ((s * (d + 1) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : idlEqP p (1 : Fin s → ℝ) (w842390 a k) =
      (∑ v, (w842390 a k v : ℝ) * (p : ℝ) ^ (v.1.2 + 1)) / (p : ℝ) ^ (m + 1) := by
    rw [idlEqP, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul]
    ring
  have hw : ∀ i, (Finsupp.weight (w125640 p i) a : ℝ) = ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) :=
    fun i => by rw [w286275]; push_cast; rfl
  rw [key, div_le_iff₀ (pow_pos hp _), w324739]
  simp only [w029498, w879817]
  calc ∑ i : Fin s, ((k i : ℝ) * (p : ℝ) ^ (0 + 1) +
        ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1))
      ≤ ∑ _i : Fin s, ((p : ℝ) ^ m * p + p * (d * (p : ℝ) ^ m)) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
        · rw [zero_add, pow_one]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i) hp.le
        · calc ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1)
              = p * ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = p * (Finsupp.weight (w125640 p i) a : ℝ) := by rw [hw]
            _ ≤ p * (d * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) hp.le
    _ = ((s * (d + 1) : ℕ) : ℝ) * (p : ℝ) ^ (m + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

variable (K : Type) [Field K]

def w111802 (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) :
    (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] psIdl K (fun _ : Fin s => m + 1) :=
  Fintype.linearCombination K fun x => monomial (w842390 x.1.1 fun i => (x.2 i : ℕ)) 1

def w941099 {R : Type} [CommRing R] [Algebra K R] (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    (ξ : Fin s → R) : (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] w632181 R s m :=
  Fintype.linearCombination K fun x => monomial x.1.1 (∏ i, ξ i ^ (x.2 i : ℕ))

theorem w841821 (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (u : A × (Fin s → Fin (n + 1)) → K)
    (x : A × (Fin s → Fin (n + 1))) :
    (w111802 K A n u).coeff (w842390 x.1.1 fun i => (x.2 i : ℕ)) = u x := by
  rw [w111802, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  rw [Finset.sum_eq_single x (fun y _ hy => by
    rw [if_neg, smul_zero]
    intro h
    have h' := w851550 (a₁ := (y.1.1, fun i => (y.2 i : ℕ))) (a₂ := (x.1.1, fun i => (x.2 i : ℕ))) h
    simp only [Prod.mk.injEq] at h'
    exact hy (Prod.ext (Subtype.ext h'.1) (funext fun i => Fin.ext (congr_fun h'.2 i))))
    (fun h => absurd (Finset.mem_univ x) h)]
  simp

theorem w121499 (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {u : A × (Fin s → Fin (n + 1)) → K}
    (hu : u ≠ 0) : w111802 K A n u ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
  intro h
  apply hx
  rw [← w841821 K A n u x, h, hahnEqPS]
  rfl

theorem w466302 (p : ℕ) [Fact p.Prime] {A : Finset (Fin s × Fin m →₀ ℕ)} {d : ℕ}
    (hA : ∀ a ∈ A, ∀ i, Finsupp.weight (w125640 p i) a ≤ d * p ^ m) (u : A × (Fin s → Fin (p ^ m + 1)) → K) :
    w111802 K A (p ^ m) u ∈ smDep p (fun _ : Fin s => m + 1) K 1 ((s * (d + 1) : ℕ) : ℝ) := by
  rw [w111802, Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  rw [Set.mem_setOf_eq, Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))]
  exact w538021 p _ _ (fun i => Nat.lt_succ_iff.1 (x.2 i).isLt) (hA _ x.1.2)

theorem w220011 (p : ℕ) [Fact p.Prime] {R A : Type} [CommRing R] [Algebra K R] [CommRing A]
    [Algebra K A] (B : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (ξ : Fin s → R) (f : R →ₐ[K] A)
    (x : Fin s → WittVector p A) (hx : ∀ i, (x i).coeff 0 = f (ξ i)) (u : B × (Fin s → Fin (n + 1)) → K) :
    APF.PPM.WCP.ev K (fun _ : Fin s => m + 1) x (w111802 K B n u) =
      eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (w941099 K B n ξ u) := by
  rw [w111802, w941099, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum,
    eval₂_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, smul_monomial, eval₂_monomial, APF.PPM.WCP.ev, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    w551195, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  simp only [w029498, w879817, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_prod, map_pow,
    ← hx, smul_mul_assoc]

theorem w520063 {R : Type} [CommRing R] [Algebra K R] {H : ℕ} (Φ : TotalTop K R s H)
    (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {ξ : Fin s → R} (hξ : ∀ i, ξ i ∈ Φ.F 1)
    (u : A × (Fin s → Fin (n + 1)) → K) (b : Fin s × Fin m →₀ ℕ) :
    (w941099 K A n ξ u).coeff b ∈ Φ.F (s * n) ∧ (b ∉ A → (w941099 K A n ξ u).coeff b = 0) := by
  rw [w941099, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  refine ⟨Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_, fun hb => ?_⟩
  · split_ifs
    · refine Φ.mono ?_ (w792247 Φ _ _ _ fun i _ => w992719 Φ (hξ i) _)
      calc ∑ i, (x.2 i : ℕ) ≤ ∑ _i : Fin s, n := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (x.2 i).isLt
        _ = s * n := by simp
    · exact zero_mem _
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg (fun h : (x.1 : Fin s × Fin m →₀ ℕ) = b => hb (h ▸ x.1.2)), smul_zero]

end w791034

section Arithmetic

theorem w887308 {s g T r c y : ℕ} (hr : r + 1 ≤ s) (w924030 : c ≤ y) :
    s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T ≤ s * T + 25 * g * s ^ 2 * y * T := by
  have h1 : r * (25 * g * s * c * T) ≤ r * (25 * g * s * y * T) := Nat.mul_le_mul_left _ (by gcongr)
  calc s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T
      ≤ s * T + (r + 1) * (25 * g * s * y * T) := by nlinarith
    _ ≤ s * T + s * (25 * g * s * y * T) := by gcongr
    _ = s * T + 25 * g * s ^ 2 * y * T := by ring

theorem w846484 {s g T y : ℕ} (hs : 0 < s) (hg : 0 < g) (hT : 0 < T) (hy : 0 < y) :
    s * T + 25 * g * s ^ 2 * y * T + 1 ≤ 52 * g * s ^ 2 * y * T := by
  have hP : 1 ≤ g * s * y := Nat.mul_pos (Nat.mul_pos hg hs) hy
  have hQ : 1 ≤ s * T := Nat.mul_pos hs hT
  have e : g * s ^ 2 * y * T = (g * s * y) * (s * T) := by ring
  have h : 1 * (s * T) ≤ (g * s * y) * (s * T) := Nat.mul_le_mul_right _ hP
  have h' : 1 * 1 ≤ (g * s * y) * (s * T) := Nat.mul_le_mul hP hQ
  rw [show 52 * g * s ^ 2 * y * T = 52 * (g * s ^ 2 * y * T) by ring,
    show 25 * g * s ^ 2 * y * T = 25 * (g * s ^ 2 * y * T) by ring, e]
  omega

theorem w090743 {s g T r c : ℕ} (hr : r ≤ s) (hs : 0 < s) (hg : 0 < g) (hc : 0 < c) :
    s * T + r * (25 * g * s * c * T) + s * c * T ≤ 27 * g * s ^ 2 * c * T := by
  have h1 : s * T ≤ s * c * T := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)
  have h2 : r * (25 * g * s * c * T) ≤ s * (25 * g * s * c * T) := Nat.mul_le_mul_right _ hr
  have h3 : s * c * T ≤ g * s ^ 2 * c * T := by
    have : s ≤ g * s ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  nlinarith

end Arithmetic

end Arithmetic.submoduleMatrix.elim2.w817985
end
end

/- P.M57851 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL.w458312
open Finset NumberField w094451 w442329

variable (S : JetSystem)

theorem w365749 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.OrderHypotheses x v) {lead : S.B → S.σ} (hl : S.w892719 lead) (hN : S.w192684 lead x)
    (abv : AbsoluteValue F ℝ) (κ : ℝ) (hOneBd3 : 1 ≤ κ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) :
    ∃ (fromBlocksE : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν),
      (∀ t, abv (x (I t)) ≤ abv (x (fromBlocksE (S.β (.inl t))))) ∧ (∀ t, x (fromBlocksE (S.β (.inl t))) ≠ 0) ∧
      (∀ s, abv (x (fromBlocksE (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
      ∀ c : S.σ → Fin 3, (∀ t, S.w794167 lead x (fromBlocksE, I, c) t ≠ 0) →
        S.w105166 lead x v (fromBlocksE, I, c) ≠ 0 ∧ ∀ J, abv (S.w349835 v J) ≤ κ ^ Fintype.card S.σ *
          ((∏ s, abv (x (fromBlocksE (S.β (.inl s))))) * (∏ t, abv (S.w794167 lead x (fromBlocksE, I, c) t)) *
            abv (S.w105166 lead x v (fromBlocksE, I, c))) := by
  classical
  have hbl : ∀ B, ∃ b : S.σ ⊕ S.ν, (∃ s, S.β (.inl s) = B) →
      S.β b = B ∧ ∀ l, S.β l = B → abv (x l) ≤ abv (x b) := by
    intro B
    by_cases hB : ∃ s, S.β (.inl s) = B
    · obtain ⟨s, hs⟩ := hB
      obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (univ.filter fun l => S.β l = B) (fun l => abv (x l))
        ⟨.inl s, by simp [hs]⟩
      exact ⟨b, fun _ => ⟨(Finset.mem_filter.mp hb).2, fun l hl' => hmax l (by simp [hl'])⟩⟩
    · exact ⟨.inl (lead B), fun h' => absurd h' hB⟩
  choose fromBlocksE hbl using hbl
  have hb : ∀ s, S.β (fromBlocksE (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (fromBlocksE (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have honeA : ∀ s, 1 ≤ abv (x (fromBlocksE (S.β (.inl s)))) := by
    intro s
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rwa [hN.2 s, map_one] at h1
  have hxb : ∀ s, x (fromBlocksE (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have := honeA s
    rw [h0, map_zero] at this
    linarith
  obtain ⟨I, hI, hlead, w651298⟩ := w006420 S (lead := lead) h abv κ hOneBd3 hκ fromBlocksE hb hmax hxb
  refine ⟨fromBlocksE, I, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨fromBlocksE (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac := w232360 S h hl hN (fromBlocksE, I, c) hI hlead hxb hu
  have hidAux : v015178 S v Sum.inl = 1 := by
    have hvAux := h.2.2.1
    rw [v015178]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [hvAux, Matrix.one_apply]
  have hpos : 0 < abv (v015178 S v I) := by
    have h1 := w651298 Sum.inl (fun _ => rfl)
    rw [hidAux, map_one] at h1
    by_contra hle
    push_neg at hle
    have h2 : κ ^ Fintype.card S.σ * abv (v015178 S v I) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  refine ⟨fun hJ0Aux => ?_, fun J => ?_⟩
  · have : v015178 S v I = 0 := by
      show v015178 S v (fromBlocksE, I, c).2.1 = 0
      rw [hfac, hJ0Aux, mul_zero]
    rw [this, map_zero] at hpos
    exact lt_irrefl _ hpos
  · have hJA : ∀ t, S.β (J.1 t) = S.β (.inl t) := fun t => congrFun J.2 t
    have h1 := w651298 J.1 hJA
    have h2 : abv (v015178 S v I) = (∏ s, abv (x (fromBlocksE (S.β (.inl s))))) *
        (∏ t, abv (S.w794167 lead x (fromBlocksE, I, c) t)) * abv (S.w105166 lead x v (fromBlocksE, I, c)) := by
      show abv (v015178 S v (fromBlocksE, I, c).2.1) = _
      rw [hfac, map_mul, map_mul, map_prod, map_prod]
    rw [← h2]
    exact h1

theorem w037014 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (f : S.σ → F) (m : ℝ) (hm : 0 ≤ m)
    (hf : ∀ i, abv (f i) ≤ m) : abv (∑ i, f i) ≤ ((Fintype.card S.σ : ℝ) + 1) * m := by
  calc abv (∑ i, f i) ≤ ∑ i, abv (f i) := abv.sum_le _ _
    _ ≤ ∑ _i : S.σ, m := Finset.sum_le_sum fun i _ => hf i
    _ = (Fintype.card S.σ : ℝ) * m := by simp [Finset.card_univ]
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) * m := by nlinarith

theorem w266678 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι : Type} (s : Finset ι)
    (f : ι → F) (m : ℝ) (hm : 0 ≤ m) (hf : ∀ i, w (f i) ≤ m) : w (∑ i ∈ s, f i) ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le w _ _).trans (max_le (hf a) ih)

theorem w484971 {F : Type} [Field F] [NumberField F] {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (h : S.OrderHypotheses x v) {lead : S.B → S.σ} (hl : S.w892719 lead)
    (hN : S.w192684 lead x) (w : InfinitePlace F) :
    ∃ k : S.Frame, (S.w105166 lead x v k ≠ 0 ∧ ∀ t, S.w794167 lead x k t ≠ 0) ∧
      ∀ J, w (S.w349835 v J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v k)) := by
  classical
  have hOneBd3 : (1 : ℝ) ≤ (Fintype.card S.σ : ℝ) + 1 := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card S.σ)]
  obtain ⟨fromBlocksE, I, hle, hxb, hsup, hfr⟩ := w365749 S h hl hN w.1 _ hOneBd3 (w037014 S w.1)
  set c : S.σ → Fin 3 := fun t => if x (I t) / x (fromBlocksE (S.β (.inl t))) + 1 = 0 then 2 else 1 with hc
  have w144612 : ∀ t, (((c t : ℕ)) : F) = if x (I t) / x (fromBlocksE (S.β (.inl t))) + 1 = 0 then 2 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hu : ∀ t, S.w794167 lead x (fromBlocksE, I, c) t ≠ 0 := by
    intro t
    simp only [JetSystem.w794167, w144612]
    split_ifs with h0
    · intro h2
      have : (1 : F) = 0 := by linear_combination h2 - h0
      exact one_ne_zero this
    · exact h0
  have hu3 : ∀ t, w.1 (S.w794167 lead x (fromBlocksE, I, c) t) ≤ 3 := by
    intro t
    simp only [JetSystem.w794167, w144612]
    have hr : w.1 (x (I t) / x (fromBlocksE (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    have h2 : w.1 (2 : F) ≤ 2 := by
      calc w.1 (2 : F) = w.1 (1 + 1) := by norm_num
        _ ≤ w.1 1 + w.1 1 := w.1.add_le _ _
        _ = 2 := by rw [map_one]; norm_num
    split_ifs
    · linarith [w.1.add_le (x (I t) / x (fromBlocksE (S.β (.inl t)))) 2]
    · linarith [w.1.add_le (x (I t) / x (fromBlocksE (S.β (.inl t)))) 1, map_one w.1]
  obtain ⟨hJ0Aux, hbound⟩ := hfr c hu
  refine ⟨(fromBlocksE, I, c), ⟨hJ0Aux, hu⟩, fun J => ?_⟩
  have hprodA : ∏ t, w.1 (S.w794167 lead x (fromBlocksE, I, c) t) ≤ 3 ^ Fintype.card S.σ := by
    calc ∏ t, w.1 (S.w794167 lead x (fromBlocksE, I, c) t) ≤ ∏ _t : S.LeadInlCarrier lead, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => w.1.nonneg _) (fun t _ => hu3 t)
      _ = 3 ^ Fintype.card (S.LeadInlCarrier lead) := by simp
      _ ≤ 3 ^ Fintype.card S.σ := pow_le_pow_right₀ (by norm_num) (Fintype.card_subtype_le _)
  have hP : 0 ≤ ∏ s, w.1 (x (fromBlocksE (S.β (.inl s)))) := Finset.prod_nonneg fun s _ => w.1.nonneg _
  have hb2 := hbound J
  have hValueNonneg_22 : (0 : ℝ) ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ := by positivity
  calc w (S.w349835 v J) = w.1 (S.w349835 v J) := rfl
    _ ≤ _ := hb2
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ *
        ((∏ s, w.1 (x (fromBlocksE (S.β (.inl s))))) * 3 ^ Fintype.card S.σ * w.1 (S.w105166 lead x v (fromBlocksE, I, c))) := by
      gcongr
    _ = _ := by
      simp only [InfinitePlace.coe_apply, hsup]
      ring

theorem w614010 {F : Type} [Field F] [NumberField F] {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (h : S.OrderHypotheses x v) {lead : S.B → S.σ} (hl : S.w892719 lead)
    (hN : S.w192684 lead x) (w : FinitePlace F) :
    ∃ k : S.Frame, (S.w105166 lead x v k ≠ 0 ∧ ∀ t, S.w794167 lead x k t ≠ 0) ∧
      (∀ t, w (S.w794167 lead x k t) = 1) ∧
      ∀ J, w (S.w349835 v J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v k) := by
  classical
  obtain ⟨fromBlocksE, I, hle, hxb, hsup, hfr⟩ := w365749 S h hl hN w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact w266678 w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t => if w (x (I t) / x (fromBlocksE (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have w144612 : ∀ t, (((c t : ℕ)) : F) = if w (x (I t) / x (fromBlocksE (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hu1 : ∀ t, w (S.w794167 lead x (fromBlocksE, I, c) t) = 1 := by
    intro t
    simp only [JetSystem.w794167, w144612]
    have hr : w (x (I t) / x (fromBlocksE (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    split_ifs with h1
    · simpa using h1
    · have hlt : w (x (I t) / x (fromBlocksE (S.β (.inl t)))) < 1 := lt_of_le_of_ne hr h1
      apply le_antisymm
      · exact (FinitePlace.add_le w _ _).trans (max_le hr (by simp))
      · by_contra w501449
        push_neg at w501449
        have h3 : w (1 : F) ≤ max (w (x (I t) / x (fromBlocksE (S.β (.inl t))) + 1)) (w (-(x (I t) / x (fromBlocksE (S.β (.inl t)))))) := by
          have := FinitePlace.add_le w (x (I t) / x (fromBlocksE (S.β (.inl t))) + 1) (-(x (I t) / x (fromBlocksE (S.β (.inl t)))))
          simpa using this
        rw [map_one, map_neg_eq_map] at h3
        have := max_lt w501449 hlt
        linarith
  have hu : ∀ t, S.w794167 lead x (fromBlocksE, I, c) t ≠ 0 := fun t h0 => by
    have := hu1 t
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨hJ0Aux, hbound⟩ := hfr c hu
  refine ⟨(fromBlocksE, I, c), ⟨hJ0Aux, hu⟩, hu1, fun J => ?_⟩
  have hb2 := hbound J
  have hU : ∏ t, w.1 (S.w794167 lead x (fromBlocksE, I, c) t) = 1 := Finset.prod_eq_one fun t _ => hu1 t
  calc w (S.w349835 v J) = w.1 (S.w349835 v J) := rfl
    _ ≤ _ := hb2
    _ = _ := by
      rw [hU]
      simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end Arithmetic.V.valAuxL.w458312
end
end
