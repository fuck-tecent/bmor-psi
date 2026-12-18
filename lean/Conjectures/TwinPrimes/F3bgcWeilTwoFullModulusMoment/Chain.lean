import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Operators
import Conjectures.Goldbach.TgfqtLong.Frobenius

namespace FullMoment
open Finset Polynomial
open scoped Classical
noncomputable section

lemma push_tensor {A B Y : Type} [Fintype A] [Fintype B]
    (a : A → ℂ) (b : B → ℂ) (p : A → Y) (q : B → Y)
    (he : ∀ V : Y → ℂ, (∑ x, a x * V (p x)) = ∑ y, b y * V (q y))
    (k : ℕ) (V : (Fin k → Y) → ℂ) :
    (∑ x : Fin k → A, (∏ i, a (x i)) * V (fun i => p (x i))) =
      ∑ y : Fin k → B, (∏ i, b (y i)) * V (fun i => q (y i)) := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique, Fintype.sum_unique, prod_of_isEmpty, prod_of_isEmpty]
    congr 2
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    have hs {S : Type} [Fintype S] (w : S → ℂ) (f : S → Y) :
        (∑ x : Fin (k+1) → S, (∏ i, w (x i)) * V (fun i => f (x i))) =
        ∑ x : S, w x * ∑ t : Fin k → S, (∏ i, w (t i)) *
          V (Fin.cons (α := fun _ => Y) (f x) (fun i => f (t i))) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => S)), Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      have hh : (fun i => f (Fin.cons (α := fun _ => S) x t i)) =
          Fin.cons (α := fun _ => Y) (f x) (fun i => f (t i)) := by
        funext i
        cases i using Fin.cases <;> simp
      change (∏ i : Fin (k+1), w (Fin.cons (α := fun _ => S) x t i)) *
        V (fun i => f (Fin.cons (α := fun _ => S) x t i)) = _
      rw [Fin.prod_univ_succ, hh, mul_assoc]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hs a p, hs b q]
    refine Eq.trans (he (fun y => ∑ t : Fin k → A, (∏ i, a (t i)) *
      V (Fin.cons (α := fun _ => Y) y (fun i => p (t i))))) ?_
    refine sum_congr rfl fun y _ => ?_
    exact congrArg (fun c => b y * c)
      (ih (fun u => V (Fin.cons (α := fun _ => Y) (q y) u)))

variable {ι F : Type} [Fintype ι] [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 3) F]

def blockWeight (ψ : AddChar F ℂ) (b : ι → Poly) (Δ : Poly) (u : Fin 6 → F) : ℂ :=
  (quadraticChar F (u 2) : ℂ) * (quadraticChar F (u 3) : ℂ) * ψ (phaseSix b Δ u)

def blockRoot (b : ι → Poly) (Δ : Poly) (t : F) : ℂ :=
  if aeval t Δ = 0 then 0 else (rootSum b t : ℂ)

omit [Algebra (ZMod 3) F] in
lemma weighted_phase_cut (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (D A : F) (f : F → ℂ) :
    (∑ w : F, ∑ v : F, ψ (A + v * (w * D - 1)) * f w) =
      if D = 0 then 0 else (Fintype.card F : ℂ) * ψ A * f D⁻¹ := by
  simp_rw [← sum_mul, ψ.map_add_eq_mul, ← mul_sum,
    AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
  by_cases h : D = 0
  · simp [h]
  have he (w : F) : w * D - 1 = 0 ↔ w = D⁻¹ := by
    rw [sub_eq_zero, ← one_div, eq_div_iff h]
  simp_rw [he]
  rw [sum_eq_single_of_mem D⁻¹ (mem_univ _) (by intro w _ hn; simp [hn])]
  simp [h, mul_comm]

lemma block_push (hc : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (b : ι → Poly) (Δ : Poly) (V : F × F → ℂ) :
    (∑ u : Fin 6 → F, blockWeight ψ b Δ u * V (u 0,u 4)) =
      ∑ t : F, ((Fintype.card F : ℂ)^2 * blockRoot b Δ t) * V (t,(aeval t Δ)⁻¹) := by
  rw [sum_fin_six]
  refine sum_congr rfl fun t _ => ?_
  let D := aeval t Δ
  let G := fun x : F => ∏ i, (x + aeval t (b i))
  let q : ℂ := Fintype.card F
  let χ := fun y : F => (quadraticChar F y : ℂ)
  have hh (x y z : F) :
      (∑ w, ∑ v, blockWeight ψ b Δ ![t,x,y,z,w,v] * V (t,w)) =
      χ y * χ z * (if D = 0 then 0 else q * ψ (y * G x - z) * V (t,D⁻¹)) := by
    change (∑ w : F, ∑ v : F, χ y * χ z * ψ (y * G x - z + v * (w*D-1)) * V (t,w)) = _
    simp_rw [mul_assoc (χ y * χ z), ← mul_sum]
    rw [weighted_phase_cut ψ hψ D (y * G x - z) (fun w => V (t,w))]
  change (∑ x, ∑ y, ∑ z, ∑ w, ∑ v, blockWeight ψ b Δ ![t,x,y,z,w,v] * V (t,w)) =
    (q^2 * (if D = 0 then 0 else (rootSum b t : ℂ))) * V (t,D⁻¹)
  simp_rw [hh]
  by_cases hD : D = 0
  · simp [hD]
  simp_rw [ite_eq_right hD]
  have he : (rootSum b t : ℂ) = ∑ x, χ (G x) := by
    simp only [rootSum, Complex.ofReal_sum, Complex.ofReal_intCast, χ, G]
  rw [he, mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have hg : (∑ y, ∑ z, χ y * χ z * ψ (G x * y - z)) = q * χ (G x) := by
    simpa only [one_mul, mul_one] using quadGauss_pair hc ψ hψ (G x) 1
  rw [sq, mul_assoc q q, ← hg, mul_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_comm (G x) y]
  ring

variable {k : ℕ}

def phaseChainEdge (g : Fin k → F → F → F) (c : F) (u : Fin k → F × F) : F :=
  chainPhase (fun i t => g i t (u i).2) 0 (fun i => (u i).1) + c

def phaseChainRaw (ψ : AddChar F ℂ) (b : ι → Poly) (Δ : Poly)
    (g : Fin k → F → F → F) (c h : F) : ℂ :=
  ∑ u : Fin k → Fin 6 → F, (∏ i, blockWeight ψ b Δ (u i)) *
    ψ (h * phaseChainEdge g c (fun i => (u i 0,u i 4)))

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 3) F] in
lemma phaseChainEdge_apply (g : Fin k → F → F → F) (c : F) (t : Fin k → F)
    (w : F → F) :
    phaseChainEdge g c (fun i => (t i,w (t i))) =
      chainPhase (fun i x => g i x (w x)) 0 t + c := by
  unfold phaseChainEdge
  cases k with
  | zero => rfl
  | succ n => rw [chainPhase_eq, chainPhase_eq]

theorem phaseChainRaw_eq (hc : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (b : ι → Poly) (Δ : Poly) (g : Fin k → F → F → F) (c h : F) :
    phaseChainRaw ψ b Δ g c h =
      ((Fintype.card F : ℂ)^2)^k *
      (chainValue ψ h (blockRoot b Δ) (fun i t => g i t (aeval t Δ)⁻¹) 0 * ψ (h*c)) := by
  let w : F → F := fun t => (aeval t Δ)⁻¹
  refine Eq.trans (push_tensor (blockWeight ψ b Δ)
    (fun t => (Fintype.card F : ℂ)^2 * blockRoot b Δ t)
    (fun u => (u 0,u 4)) (fun t => (t,w t)) (block_push hc ψ hψ b Δ)
    k (fun u => ψ (h * phaseChainEdge g c u))) ?_
  rw [chainValue, sum_mul, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [phaseChainEdge_apply, mul_add, ψ.map_add_eq_mul, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin]
  unfold w
  ring

theorem phaseChain_remainder (hc : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (b : ι → Poly) (Δ : Poly) (g : Fin k → F → F → F) (c : F) :
    (∑ h ∈ univ.erase (0 : F), phaseChainRaw ψ b Δ g c h) =
      -((Fintype.card F : ℂ)^2)^k *
      ((∑ t : F, blockRoot b Δ t)^k - Fintype.card F *
        chainSlice (blockRoot b Δ) (fun i t => g i t (aeval t Δ)⁻¹) c) := by
  rw [chain_identity ψ hψ]
  simp_rw [phaseChainRaw_eq hc ψ hψ, ← mul_sum, neg_mul_neg]
  congr 1
  refine sum_congr (by ext; simp) (fun _ _ => rfl)

lemma blockRoot_sum (b : ι → Poly) (Δ : Poly) :
    (∑ t : F, blockRoot b Δ t) = (surfaceInt F b Δ : ℂ) := by
  rw [surfaceInt, Int.cast_sum, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : aeval t Δ = 0
  · simp [blockRoot, h]
  simp only [blockRoot, h, ite_false, ne_eq, not_false_eq_true, ite_true, rootSum,
    Complex.ofReal_sum, Complex.ofReal_intCast, Int.cast_sum]

theorem phaseChain_surface (hc : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (b : ι → Poly) (Δ : Poly) (g : Fin k → F → F → F) (c : F)
    {j : ℕ} (hj : 1 ≤ j) (hF : Fintype.card F = 3^j) :
    (∑ h ∈ univ.erase (0 : F), phaseChainRaw ψ b Δ g c h) =
      -((3 : ℂ)^j)^ (2*k) * (surface b Δ j ^ k - (3:ℂ)^j *
        chainSlice (blockRoot b Δ) (fun i t => g i t (aeval t Δ)⁻¹) c) := by
  rw [phaseChain_remainder hc ψ hψ, blockRoot_sum, surfaceInt_eq_surface b Δ hj hF,
    hF, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

theorem phaseChain_bound (hc : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (b : ι → Poly) (Δ : Poly) (g : Fin k → F → F → F) (c : F)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ a : F,
       ‖blockRoot b Δ a‖ ≤ C * Real.sqrt (Fintype.card F)) :
    ‖∑ h ∈ univ.erase (0 : F), phaseChainRaw ψ b Δ g c h‖ ≤
      ((Fintype.card F : ℝ)^2)^k *
        (C^k * (Fintype.card F : ℝ)^((k : ℝ) + 3/2)) := by
  rw [phaseChain_remainder hc ψ hψ, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (chain_remainder_bound ψ hψ _ C hC hf _ _) (by positivity)

end
end FullMoment

namespace FullMoment
open Finset Polynomial TgfqtLongProof TgfqtLongProof.EvalSum Dwork
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d n k : ℕ}

abbrev ChainBlock (k : ℕ) := Fin k × Fin 6

def chainBodyPoly (k : ℕ) (b : ι → Poly) (Δ : Poly) :
    MvPolynomial (ChainBlock k) (ZMod 3) :=
  ∑ i : Fin k, MvPolynomial.rename (fun j => (i,j)) (sixPoly b Δ)

def chainAdjacent {R : Type} [CommRing R] : {k : ℕ} → (Fin k → R) → R
  | 0, _ => 0
  | m+1, t => ∑ i : Fin m, t i.castSucc * t i.succ

def chainEdgePoly (k M : ℕ) : MvPolynomial (ChainBlock k) (ZMod 3) :=
  let V := MvPolynomial.X (R := ZMod 3) (σ := ChainBlock k)
  (∑ i, (V (i,0) ^ (M+2) + V (i,4) ^ M)) + chainAdjacent (fun i => V (i,0))

def chainPlusPoly (k M : ℕ) (b : ι → Poly) (Δ : Poly) :
    MvPolynomial (Option (ChainBlock k)) (ZMod 3) :=
  MvPolynomial.rename some (chainBodyPoly k b Δ) +
    MvPolynomial.X none * MvPolynomial.rename some (chainEdgePoly k M)

def chainPlusCoeffs (c : FF 3 d 1) {I : Type} (P : MvPolynomial (Option I) (ZMod 3)) :
    Option ↥P.support → FF 3 d 1
  | none => c
  | some m => phaseCoeffs d P m

def chainPlusIndices {I : Type} (P : MvPolynomial (Option I) (ZMod 3)) :
    Option ↥P.support → EvalSum.Index (Option I)
  | none => fun i => match i with | none => 1 | some _ => 0
  | some m => phaseIndices P m

def chainBodyMask (k : ℕ) : Finset (ChainBlock k) :=
  univ.filter fun i => i.2 ∈ sixMask

def chainPlusMask (k : ℕ) : Finset (Option (ChainBlock k)) :=
  (chainBodyMask k).image some

def chainBodyTwisted (d n k : ℕ) (b : ι → Poly) (Δ : Poly) : ℂ_[3] :=
  let P := chainBodyPoly k b Δ
  EvalSum.twisted (phaseCoeffs d P) (phaseIndices P) (chainBodyMask k) n

def chainPlusTwisted (n k M : ℕ) (c : FF 3 d 1) (b : ι → Poly) (Δ : Poly) : ℂ_[3] :=
  let P := chainPlusPoly k M b Δ
  EvalSum.twisted (chainPlusCoeffs c P) (chainPlusIndices P) (chainPlusMask k) n

def chainPsi (d n : ℕ) : AddChar (FF 3 d n) ℂ where
  toFun t := Crystalline.emb 3 (EvalSum.add 3 d n t)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [AddChar.map_add_eq_mul, map_mul]

lemma chainPsi_ne (d n : ℕ) : chainPsi d n ≠ 1 := by
  have hψ : EvalSum.add 3 d n ≠ 1 :=
    canonicalAddChar_ne_one 3 d n dworkTheta_one_pow_p dworkTheta_one_ne_one
  intro he
  apply hψ
  refine AddChar.ext _ _ fun t => (Crystalline.emb 3).injective ?_
  change chainPsi d n t = Crystalline.emb 3 1
  rw [he, map_one]
  rfl

lemma chainBodyPoly_eval (b : ι → Poly) (Δ : Poly) (u : ChainBlock k → FF 3 d n) :
    MvPolynomial.aeval u (chainBodyPoly k b Δ) =
      ∑ i : Fin k, phaseSix b Δ (fun j => u (i,j)) := by
  simp only [chainBodyPoly, map_sum, MvPolynomial.aeval_rename, sixPoly_eval, Function.comp_def]

lemma chainEdgePoly_eval (M : ℕ) (u : ChainBlock k → FF 3 d n) (c : FF 3 d n) :
    MvPolynomial.aeval u (chainEdgePoly k M) + c =
      phaseChainEdge (fun _ t w => t ^ (M+2) + w ^ M) c
        (fun i : Fin k => (u (i,0),u (i,4))) := by
  cases k with
  | zero => simp [chainEdgePoly, chainAdjacent, phaseChainEdge, chainPhase]
  | succ k =>
    simp only [chainEdgePoly, chainAdjacent, phaseChainEdge, chainPhase_eq, zero_mul, zero_add,
      map_sum, map_add, map_mul, map_pow, MvPolynomial.aeval_X]

lemma chainPlus_eval {I : Type} [Fintype I] (P : MvPolynomial (Option I) (ZMod 3))
    (c : FF 3 d 1) (u : Option I → FF 3 d n) :
    EvalSum.poly (chainPlusCoeffs c P) (chainPlusIndices P) u =
      fqSubfieldIncl 3 d n c * u none + MvPolynomial.aeval u P := by
  rw [← phasePoly_eval, EvalSum.poly, Fintype.sum_option]
  congr 1
  rw [Fintype.prod_option]
  simp [chainPlusCoeffs, chainPlusIndices]

lemma chainPlusPoly_eval (M : ℕ) (c : FF 3 d 1) (b : ι → Poly) (Δ : Poly)
    (u : Option (ChainBlock k) → FF 3 d n) :
    EvalSum.poly (chainPlusCoeffs c (chainPlusPoly k M b Δ))
      (chainPlusIndices (chainPlusPoly k M b Δ)) u =
      (∑ i : Fin k, phaseSix b Δ (fun j => u (some (i,j)))) +
      u none * phaseChainEdge (fun _ t w => t ^ (M+2) + w ^ M)
        (fqSubfieldIncl 3 d n c) (fun i : Fin k => (u (some (i,0)),u (some (i,4)))) := by
  rw [chainPlus_eval, chainPlusPoly, map_add, map_mul, MvPolynomial.aeval_rename,
    MvPolynomial.aeval_X, MvPolynomial.aeval_rename, chainBodyPoly_eval]
  erw [← chainEdgePoly_eval M (u ∘ some)]
  simp only [Function.comp_apply]
  ring

def chainBlockValue (b : ι → Poly) (Δ : Poly) (u : ChainBlock k → FF 3 d n) : ℂ :=
  ∏ i : Fin k, blockWeight (chainPsi d n) b Δ (fun j => u (i,j))

def chainBodySign (u : ChainBlock k → FF 3 d n) : ℂ_[3] :=
  ∏ i : Fin k, ((quadraticChar (FF 3 d n) (u (i,2)) : ℂ_[3]) *
    (quadraticChar (FF 3 d n) (u (i,3)) : ℂ_[3]))

lemma chainBodyMask_sign (u : ChainBlock k → FF 3 d n) :
    (∏ i, EvalSum.sign (p := 3) (i ∈ chainBodyMask k) (u i)) = chainBodySign u := by
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (sixMask_sign (fun j => u (i,j)))
  exact prod_congr rfl fun j _ => by simp [chainBodyMask, EvalSum.sign]

lemma chainPlusMask_sign (u : Option (ChainBlock k) → FF 3 d n) :
    (∏ i, EvalSum.sign (p := 3) (i ∈ chainPlusMask k) (u i)) = chainBodySign (u ∘ some) := by
  rw [Fintype.prod_option, ← chainBodyMask_sign]
  have hn : none ∉ chainPlusMask k := by simp [chainPlusMask]
  rw [show EvalSum.sign (p := 3) (none ∈ chainPlusMask k) (u none) = 1 by
    simp [EvalSum.sign, hn], one_mul]
  exact prod_congr rfl fun j _ => by simp [chainPlusMask, EvalSum.sign]

lemma chainBlockValue_eq (b : ι → Poly) (Δ : Poly) (u : ChainBlock k → FF 3 d n) :
    Crystalline.emb 3 (chainBodySign u *
      EvalSum.add 3 d n (∑ i : Fin k, phaseSix b Δ (fun j => u (i,j)))) =
      chainBlockValue b Δ u := by
  rw [EvalSum.add_sum, chainBodySign, ← prod_mul_distrib, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_intCast, map_intCast]
  rfl

lemma twisted_apply_emb {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (a : J → FF 3 d 1) (W : J → EvalSum.Index I) (T : Finset I) (n : ℕ) :
    Crystalline.emb 3 (EvalSum.twisted a W T n) =
    ∑ u : I → FF 3 d n, Crystalline.emb 3
      ((∏ i, EvalSum.sign (p := 3) (i ∈ T) (u i)) * EvalSum.add 3 d n (EvalSum.poly a W u)) := by
  rw [EvalSum.twisted, map_sum]
  refine sum_congr (by ext; simp) fun u _ => ?_
  congr 2
  exact prod_congr rfl fun i _ => by unfold EvalSum.sign; split_ifs <;> rfl

lemma chainBodyTwisted_eq (k M : ℕ) (c : FF 3 d 1) (b : ι → Poly) (Δ : Poly) :
    Crystalline.emb 3 (chainBodyTwisted d n k b Δ) =
      phaseChainRaw (chainPsi d n) b Δ (fun _ : Fin k => fun t w => t ^ (M+2) + w ^ M)
        (fqSubfieldIncl 3 d n c) 0 := by
  rw [chainBodyTwisted, twisted_apply_emb, phaseChainRaw]
  refine Fintype.sum_equiv (Equiv.curry (Fin k) (Fin 6) (FF 3 d n)) _ _ fun u => ?_
  rw [phasePoly_eval, chainBodyPoly_eval, chainBodyMask_sign, chainBlockValue_eq,
    zero_mul, AddChar.map_zero_eq_one, mul_one]
  rfl

lemma chainPlusTwisted_eq (k M : ℕ) (c : FF 3 d 1) (b : ι → Poly) (Δ : Poly) :
    Crystalline.emb 3 (chainPlusTwisted n k M c b Δ) =
      ∑ h : FF 3 d n, phaseChainRaw (chainPsi d n) b Δ
        (fun _ : Fin k => fun t w => t ^ (M+2) + w ^ M) (fqSubfieldIncl 3 d n c) h := by
  rw [chainPlusTwisted, twisted_apply_emb]
  unfold phaseChainRaw
  rw [← Fintype.sum_prod_type'
    (fun h (v : Fin k → Fin 6 → FF 3 d n) => (∏ i, blockWeight (chainPsi d n) b Δ (v i)) *
      chainPsi d n (h * phaseChainEdge (fun _ t w => t ^ (M+2) + w ^ M)
        (fqSubfieldIncl 3 d n c) (fun i => (v i 0, v i 4))))]
  let e : (Option (ChainBlock k) → FF 3 d n) ≃ FF 3 d n × (Fin k → Fin 6 → FF 3 d n) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))
  refine Fintype.sum_equiv e _ _ fun u => ?_
  rw [chainPlusPoly_eval, chainPlusMask_sign, AddChar.map_add_eq_mul, ← mul_assoc,
    map_mul]
  erw [chainBlockValue_eq b Δ (u ∘ some)]
  rfl

theorem chainTwisted_raw (k M : ℕ) (c : FF 3 d 1) (b : ι → Poly) (Δ : Poly) :
    Crystalline.emb 3 (chainPlusTwisted n k M c b Δ - chainBodyTwisted d n k b Δ) =
      ∑ h ∈ univ.erase (0 : FF 3 d n), phaseChainRaw (chainPsi d n) b Δ
        (fun _ : Fin k => fun t w => t ^ (M+2) + w ^ M) (fqSubfieldIncl 3 d n c) h := by
  rw [map_sub, chainPlusTwisted_eq, chainBodyTwisted_eq k M c, sum_erase_eq_sub (mem_univ _)]

theorem chainTwisted_surface (hd : 1 ≤ d) (hn : 1 ≤ n) (k M : ℕ) (c : FF 3 d 1)
    (b : ι → Poly) (Δ : Poly) :
    Crystalline.emb 3 (chainPlusTwisted n k M c b Δ - chainBodyTwisted d n k b Δ) =
      -((3 : ℂ)^(d*n))^(2*k) * (surface b Δ (d*n) ^ k - (3:ℂ)^(d*n) *
        chainSlice (blockRoot b Δ) (fun _ : Fin k => fun t =>
          t ^ (M+2) + (aeval t Δ)⁻¹ ^ M) (fqSubfieldIncl 3 d n c)) := by
  rw [chainTwisted_raw]
  exact phaseChain_surface (by rw [ringChar.eq (FF 3 d n) 3]; decide)
    _ (chainPsi_ne d n) _ _ _ _ (Nat.mul_pos hd hn) (card_fqSubfield 3 d n hd hn)

theorem chainTwisted_bound (hd : 1 ≤ d) (hn : 1 ≤ n) (k M : ℕ) (c : FF 3 d 1)
    (b : ι → Poly) (Δ : Poly) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t : FF 3 d n, ‖blockRoot b Δ t‖ ≤ C * Real.sqrt ((3:ℝ)^(d*n))) :
    ‖Crystalline.emb 3 (chainPlusTwisted n k M c b Δ - chainBodyTwisted d n k b Δ)‖ ≤
      ((3 : ℝ)^(d*n))^(2*k) * (C^k * ((3 : ℝ)^(d*n))^((k : ℝ) + 3/2)) := by
  have hQ : (Fintype.card (FF 3 d n) : ℝ) = (3:ℝ)^(d*n) := by
    rw [card_fqSubfield 3 d n hd hn, Nat.cast_pow, Nat.cast_ofNat]
  rw [chainTwisted_raw, ← hQ, pow_mul]
  rw [← hQ] at hf
  exact phaseChain_bound (by rw [ringChar.eq (FF 3 d n) 3]; decide)
    _ (chainPsi_ne d n) _ _ _ _ C hC hf


end
end FullMoment

/- A logarithmic direction in the mixed affine trace formula.
   Follows TgfqtLong.Frobenius, especially EvalSum.super, Expansion.evaluation
   and trace_formula. Only the monomial sum changes: along h the origin
   is always omitted, so both choices of digit are zero. -/

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]
open Dwork Filter Topology
variable {I J : Type} [Fintype I] {Q : ℕ} {r : Radius}

def logScan (Q : ℕ) (t b : Prop) [Decidable t] [Decidable b] (m : ℕ) : ℂ_[p] :=
  let a := if t then (Q-1)/2 else if b then 0 else Q-1
  let z := if t then (Q-1)/2 else 0
  (-1 : ℂ_[p]) * (if fixed Q a m then 1 else 0)
    + Q * (if fixed Q z m then 1 else 0)

theorem logSuper (T : Finset I) (h : I) (r : Radius) (hq : p ≤ Q) (m : Index I) :
    (∑ S : Finset I, factor Q S * nuclearTrace (drop r (digit Q T (S.erase h)) m hq)) =
      ∏ i, logScan (p:=p) Q (i ∈ T) (i = h) (m i) := by
  unfold logScan
  rw [Fintype.prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [drop_trace, factor, ← prod_mul_prod_compl S, prod_mul_distrib, prod_mul_distrib,
      prod_const, prod_const, card_compl]
  rw [mul_mul_mul_comm]
  congr 2
  · refine prod_congr rfl fun i hi => ?_
    by_cases he : i = h <;> simp [digit, he, hi]
  · refine prod_congr rfl fun i hi => ?_
    simp [digit, mem_compl.mp hi]

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (u : L →*₀ ℂ_[p]) (hu : Function.Injective u)

def logSign (t b : Prop) [Decidable t] [Decidable b] (x : L) : ℂ_[p] :=
  if b ∧ x = 0 then 0 else sign (p:=p) t x

include hu in
theorem logPowerSum (ho : Odd (Fintype.card L)) (t b : Prop) [Decidable t] [Decidable b]
    (ht : b → ¬t) (m : ℕ) :
    (∑ x : L, logSign (p:=p) t b x * u x^m) = logScan (Fintype.card L) t b m := by
  by_cases hb : b
  · have hzero : fixed (Fintype.card L) 0 m ↔ Fintype.card L - 1 ∣ m :=
      by simp [fixed,dvd_def]
    simp only [logSign, sign, ht hb, hb, true_and, ite_false, logScan, ite_true, hzero]
    have hs : (∑ x : L, (if x = 0 then 0 else 1 : ℂ_[p]) * u x^m) =
        (∑ x : L, u x^m) - u 0^m := by
      rw [← sum_erase_eq_sub (f := fun x => u x ^ m) (mem_univ (0:L)),
        ← sum_erase_add univ _ (mem_univ (0:L))]
      simp only [ite_true, zero_mul, add_zero]
      exact sum_congr rfl fun x hx => by rw [ite_eq_right (mem_erase.mp hx).1, one_mul]
    rw [hs, geo_sum u hu, map_zero]
    by_cases hm : m = 0
    · simp [hm]; ring
    rw [ite_eq_right hm, zero_pow hm]
    split <;> ring
  simpa only [logSign, hb, false_and, ite_false, logScan, scan] using power_sum u hu ho t m

include hu in
theorem logMixedMonomial (ho : Odd (Fintype.card L)) (T : Finset I) (h : I) (hh : h ∉ T)
    (m : Index I) :
    (∑ x : I → L, (∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) * ∏ i, u (x i) ^ m i) =
      ∏ i, logScan (Fintype.card L) (i ∈ T) (i=h) (m i) := by
  have he (i : I) := logPowerSum u hu ho (i ∈ T) (i=h) (by rintro rfl; exact hh) (m i)
  simp_rw [← prod_mul_distrib, ← he]
  rw [Fintype.prod_sum (κ:=fun _ => L)]

namespace Expansion
variable (e : Expansion p I r) (T : Finset I) (h : I)

def logTrace (hq : p ≤ Q) : ℂ_[p] :=
  ∑ S : Finset I, factor Q S * nuclearTrace (e.act (digit Q T (S.erase h)) hq)

def logWeightedEval (u : L →*₀ ℂ_[p]) : ℂ_[p] :=
  ∑ x : I → L, (∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) * e.eval (fun i => u (x i))

theorem logTrace_decomp (hq : p ≤ Q) (he : e.fits Q) :
    e.logTrace T h hq = ∑' j, e.a j * ∏ i, logScan (p:=p) Q (i ∈ T) (i=h) (e.m j i) := by
  have hh : ∀ S ∈ (univ:Finset (Finset I)),
      HasSum (fun j => factor Q S * nuclearTrace (e.elem (digit Q T (S.erase h)) hq j))
        (factor Q S * nuclearTrace (e.act (digit Q T (S.erase h)) hq)) :=
    fun S _ => (trace_hasSum (e.elem_nuc _ _) (e.op_sum _ _ he).hasSum).mul_left _
  rw [logTrace, ← (hasSum_sum hh).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [← logSuper T h r hq, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [elem, nuclearTrace_smul, mul_left_comm]

include hu in
theorem logEval_decomp (hh : h ∉ T) (ho : Odd (Fintype.card L)) (hx : ∀ x, ‖u x‖ ≤ 1) :
    e.logWeightedEval T h u = ∑' j,
      e.a j * ∏ i, logScan (p:=p) (Fintype.card L) (i ∈ T) (i=h) (e.m j i) := by
  have hs : ∀ x ∈ (univ:Finset (I → L)),
      HasSum (fun j => (∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) *
        (e.a j * mon (e.m j) (fun i => u (x i))))
        ((∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) * e.eval (fun i => u (x i))) :=
    fun x _ => (e.eval_sum (x:=fun i => u (x i)) (fun i => hx _)).hasSum.mul_left _
  rw [logWeightedEval, ← (hasSum_sum hs).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [← logMixedMonomial u hu ho T h hh (e.m j), mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm ..

include hu in
theorem logarithmic_evaluation (hh : h ∉ T) (ho : Odd (Fintype.card L)) (hx : ∀ x, ‖u x‖ ≤ 1)
    (hc : Fintype.card L = Q) (hq : p ≤ Q) (he : e.fits Q) :
    e.logWeightedEval T h u = e.logTrace T h hq := by
  rw [e.logEval_decomp u hu T h hh ho hx, e.logTrace_decomp T h hq he, hc]

end Expansion

variable {d n : ℕ} [Fintype J]
variable (a : J → FF p d 1) (W : J → Index I) (T : Finset I) (h : I)
    {e : Expansion p I r}

def logTwisted (n : ℕ) : ℂ_[p] :=
  ∑ x : I → FF p d n with x h ≠ 0,
    (∏ i, sign (p:=p) (i ∈ T) (x i)) * add p d n (poly a W x)

theorem logSplit_eval (hd : 0 < d) (hn : 0 < n) {f : Expansion p I r}
    (hf : f.realizes (d*n) (fun j => lift p d 1 (a j)) W) :
    f.logWeightedEval T h (lift p d n) = logTwisted a W T h n := by
  rw [logTwisted, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x h = 0
  · have hz : (∏ i, logSign (p:=p) (i ∈ T) (i=h) (x i)) = 0 :=
      prod_eq_zero (mem_univ h) (by simp [logSign, hx])
    simp [hx, hz]
  rw [ite_eq_left hx]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = h <;> simp [logSign, hi, hx]
  rw [hf.2 _ (fun i => lift_bound _), poly, add_sum]
  refine prod_congr rfl fun j _ => ?_
  let y := fqSubfieldIncl p d n (a j) * ∏ i, x i ^ W j i
  have he : lift p d n y = lift p d 1 (a j) * mon (W j) (fun i => lift p d n (x i)) := by
    unfold y
    rw [map_mul, map_prod]
    simp only [map_pow]
    rfl
  rw [← he]
  exact prod_dworkTheta_teichLift_eq_canonicalAddChar hd hn y

def logFrobTrace (e : Expansion p I r) (hd : 0 < d) (T : Finset I) (h : I) (n : ℕ) : ℂ_[p] :=
  ∑ S : Finset I, factor (p^(d*n)) S * nuclearTrace (e.operator hd T (S.erase h) ^ n)

theorem log_trace_formula (hh : h ∉ T) (ho : Odd p) (hd : 0 < d)
    (he : e.realizes d (fun j => lift p d 1 (a j)) W) (hn : 0 < n) :
    logTwisted a W T h n = logFrobTrace e hd T h n := by
  obtain ⟨f,hf,hact⟩ := he.iterate ho (fun j t ht => fixed_base hd ht _) hd hn
  have hq := card_fqSubfield p d n hd hn
  have hOdd : Odd (Fintype.card (FF p d n)) := by rw [hq]; exact ho.pow
  rw [← logSplit_eval a W T h hd hn hf,
    f.logarithmic_evaluation (lift p d n) lift_inj T h hh hOdd lift_bound hq
      (p_le p (Nat.mul_pos hd hn)) hf.1]
  refine sum_congr rfl fun S _ => ?_
  rw [← hact T (S.erase h)]
  rfl

namespace Reduction

def logL (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r) (S : Finset I) :
    Op p I r :=
  ((p:ℂ_[p]) ^ (d * (Fintype.card I - S.card))) • e.operator hd T (S.erase h)

theorem logFrob_sum (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r) (n : ℕ) :
    logFrobTrace e hd T h n = ∑ S : Finset I,
      (-1:ℂ_[p])^S.card * nuclearTrace ((logL hd T h e S)^n) := by
  refine sum_congr rfl fun S _ => ?_
  rw [logL, smul_pow, nuclearTrace_smul, factor, Nat.cast_pow, ← pow_mul, ← pow_mul]
  ring_nf

theorem logTwisted_sum (hh : h ∉ T) (ho : Odd p) (hd : 0 < d)
    (he : e.realizes d (fun j => lift p d 1 (a j)) W) (hn : 0 < n) :
    logTwisted a W T h n = ∑ S : Finset I,
      (-1:ℂ_[p])^S.card * nuclearTrace ((logL hd T h e S)^n) := by
  rw [log_trace_formula a W T h hh ho hd he hn, logFrob_sum]

theorem logL_nuclear (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r)
    (he : e.fits (p^d)) (S : Finset I) : IsNuclear (logL hd T h e S) :=
  (e.act_nuc _ (p_le p hd) he).smul _

theorem logL_eq_L_of_notMem (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r)
    (S : Finset I) (hs : h ∉ S) : logL hd T h e S = Reduction.L hd T e S := by
  rw [logL, erase_eq_of_notMem hs, Reduction.L]

theorem logL_smul_eq_L_erase (hd : 0 < d) (T : Finset I) (h : I) (e : Expansion p I r)
    (S : Finset I) (hs : h ∈ S) :
    (p : ℂ_[p])^d • logL hd T h e S = Reduction.L hd T e (S.erase h) := by
  have hc := card_le_univ S
  have hp := card_pos.mpr ⟨h,hs⟩
  have he : Fintype.card I - (S.erase h).card = 1 + (Fintype.card I - S.card) := by
    rw [card_erase_of_mem hs]
    omega
  rw [logL, Reduction.L, he, smul_smul, Nat.mul_add, Nat.mul_one, pow_add]

end Reduction

end TgfqtLongProof.EvalSum
end

namespace FullMoment
open Finset Polynomial TgfqtLongProof TgfqtLongProof.EvalSum Dwork
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d n k : ℕ}

lemma logTwisted_apply_emb {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (a : J → FF 3 d 1) (W : J → EvalSum.Index I) (T : Finset I) (h : I) (n : ℕ) :
    Crystalline.emb 3 (EvalSum.logTwisted a W T h n) =
    ∑ u : I → FF 3 d n, if u h ≠ 0 then Crystalline.emb 3
      ((∏ i, EvalSum.sign (p := 3) (i ∈ T) (u i)) * EvalSum.add 3 d n (EvalSum.poly a W u))
      else 0 := by
  rw [EvalSum.logTwisted, map_sum, sum_filter]
  refine sum_congr (by ext; simp) fun u _ => ?_
  by_cases hu : u h = 0
  · simp [hu]
  rw [ite_eq_left hu, ite_eq_left hu]
  congr 2
  exact prod_congr rfl fun i _ => by unfold EvalSum.sign; split_ifs <;> rfl

def chainLogTwisted (n k M : ℕ) (c : FF 3 d 1) (b : ι → Poly) (Δ : Poly) : ℂ_[3] :=
  let P := chainPlusPoly k M b Δ
  EvalSum.logTwisted (chainPlusCoeffs c P) (chainPlusIndices P) (chainPlusMask k) none n

theorem chainLogTwisted_eq (k M : ℕ) (c : FF 3 d 1) (b : ι → Poly) (Δ : Poly) :
    chainLogTwisted n k M c b Δ =
      chainPlusTwisted n k M c b Δ - chainBodyTwisted d n k b Δ := by
  apply (Crystalline.emb 3).injective
  rw [chainLogTwisted, logTwisted_apply_emb, chainTwisted_raw]
  let V := fun (h : FF 3 d n) (v : Fin k → Fin 6 → FF 3 d n) =>
    (∏ i, blockWeight (chainPsi d n) b Δ (v i)) *
      chainPsi d n (h * phaseChainEdge (fun _ t w => t ^ (M+2) + w ^ M)
        (fqSubfieldIncl 3 d n c) (fun i => (v i 0, v i 4)))
  have hs : (∑ h ∈ univ.erase (0 : FF 3 d n), ∑ v, V h v) =
      ∑ z : FF 3 d n × (Fin k → Fin 6 → FF 3 d n), if z.1 ≠ 0 then V z.1 z.2 else 0 := by
    rw [Fintype.sum_prod_type, ← filter_ne' univ (0 : FF 3 d n), sum_filter]
    exact sum_congr rfl fun h _ => by by_cases hh : h = 0 <;> simp [hh]
  refine Eq.trans ?_ hs.symm
  let e : (Option (ChainBlock k) → FF 3 d n) ≃ FF 3 d n × (Fin k → Fin 6 → FF 3 d n) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))
  refine Fintype.sum_equiv e _ _ fun u => ?_
  have he : (e u).1 = u none := rfl
  rw [he]
  by_cases hu : u none = 0
  · simp [hu]
  rw [ite_eq_left hu, ite_eq_left hu, chainPlusPoly_eval, chainPlusMask_sign,
    AddChar.map_add_eq_mul, ← mul_assoc, map_mul]
  erw [chainBlockValue_eq b Δ (u ∘ some)]
  rfl


end
end FullMoment

namespace FullMoment
open Finset Polynomial Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section

variable {r k d n : ℕ}

section Transfer
variable {E F : Type} [Field E] [Field F] [Fintype E] [Fintype F] [Algebra (ZMod 3) E]
  [Algebra (ZMod 3) F] [DecidableEq E] [DecidableEq F]

def blockInt (b : Fin (2*r) → Poly) (Δ : Poly) (t : E) : ℤ :=
  if aeval t Δ = 0 then 0 else ∑ x, quadraticChar E (∏ i, (x + aeval t (b i)))

lemma blockInt_cast (b : Fin (2*r) → Poly) (Δ : Poly) (t : E) :
    (blockInt b Δ t : ℂ) = blockRoot b Δ t := by
  simp only [blockInt, blockRoot, rootSum, Int.cast_ite, Int.cast_zero, Int.cast_sum,
    Complex.ofReal_sum, Complex.ofReal_intCast]

def chainSliceInt (b : Fin (2*r) → Poly) (Δ : Poly) (g : Fin k → E → E) (c : E) : ℤ :=
  ∑ x : Fin k → E with chainPhase g 0 x + c = 0, ∏ i, blockInt b Δ (x i)

lemma chainSliceInt_cast (b : Fin (2*r) → Poly) (Δ : Poly) (g : Fin k → E → E) (c : E) :
    (chainSliceInt b Δ g c : ℂ) = chainSlice (blockRoot b Δ) g c := by
  simp only [chainSliceInt, chainSlice, Int.cast_sum, Int.cast_prod, blockInt_cast]
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

lemma blockRoot_transfer (b : Fin (2*r) → Poly) (Δ : Poly) (e : E ≃ₐ[ZMod 3] F) (t : E) :
    blockRoot b Δ t = fiberFn b Δ (e t) := by
  simp only [blockRoot, fiberFn, ne_eq, aeval_algHom_apply, map_eq_zero_iff e e.injective]
  by_cases hz : aeval t Δ = 0
  · simp [hz]
  rw [ite_eq_right hz, ite_eq_left hz, rootSum, rootSum, ← Equiv.sum_comp e.toEquiv]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← char_alg_equiv e, map_prod]
  simp only [aeval_algHom_apply, map_add]
  rfl

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
lemma chainPhase_transfer (e : E ≃ₐ[ZMod 3] F) (g : Fin k → E → E) (x : Fin k → E) :
    e (chainPhase g 0 x) =
      chainPhase (fun i t => e (g i (e.symm t))) 0 (fun i => e (x i)) := by
  cases k with
  | zero => simp [chainPhase]
  | succ k =>
    simp only [chainPhase_eq, map_zero, map_sum, map_add, map_mul, AlgEquiv.symm_apply_apply]

lemma chainSlice_transfer (b : Fin (2*r) → Poly) (Δ : Poly) (e : E ≃ₐ[ZMod 3] F)
    (g : Fin k → E → E) (c : E) :
    chainSlice (blockRoot b Δ) g c =
      chainSlice (fiberFn b Δ) (fun i t => e (g i (e.symm t))) (e c) := by
  rw [chainSlice, chainSlice, sum_filter, sum_filter]
  let a : (Fin k → E) ≃ (Fin k → F) :=
    Equiv.arrowCongr (Equiv.refl _) e.toEquiv
  refine Fintype.sum_equiv a _ _ fun x => ?_
  have he : a x = fun i => e (x i) := rfl
  rw [he, ← chainPhase_transfer, ← map_add, map_eq_zero_iff e e.injective]
  simp_rw [blockRoot_transfer b Δ e]

end Transfer

variable (b : Fin (2*r) → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1)

def chainSeq (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    ((3:ℤ)^(d*n))^(2*k) * (surfaceInt (FF 3 d n) b Δ ^ k - (3:ℤ)^(d*n) *
      chainSliceInt b Δ (fun _ : Fin k => fun t => t ^ (M+2) + (aeval t Δ)⁻¹ ^ M)
        (fqSubfieldIncl 3 d n c))

theorem chainSeq_zero : chainSeq b Δ k M c 0 = 0 := ite_eq_left rfl

theorem chainSeq_padic (hd : 0 < d) (hn : 0 < n) :
    (chainSeq b Δ k M c n : K) = -chainLogTwisted n k M c b Δ := by
  apply (Crystalline.emb 3).injective
  rw [map_intCast, map_neg, chainLogTwisted_eq, chainTwisted_surface hd hn, neg_mul, neg_neg,
    chainSeq, ite_eq_right hn.ne']
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat, chainSliceInt_cast,
    surfaceInt_eq_surface b Δ (Nat.mul_pos hd hn) (card_fqSubfield 3 d n hd hn)]

theorem chainSeq_complex (hd : 0 < d) (hn : 0 < n) :
    ∃ (g : Fin k → GaloisField 3 (d*n) → GaloisField 3 (d*n)) (a : GaloisField 3 (d*n)),
      (chainSeq b Δ k M c n : ℂ) = (((9:ℂ)^k)^d)^n * chainDifference b Δ g a := by
  let : Fintype (GaloisField 3 (d*n)) := Fintype.ofFinite _
  have hcard : Fintype.card (FF 3 d n) = Fintype.card (GaloisField 3 (d*n)) := by
    rw [card_fqSubfield 3 d n hd hn, card_extension (Nat.mul_pos hd hn)]
  let e := FiniteField.algEquivOfCardEq 3 hcard
  have hp : ((3:ℂ)^(d*n))^(2*k) = (((9:ℂ)^k)^d)^n := by
    rw [← pow_mul, mul_comm (d*n), pow_mul, pow_mul, pow_mul]
    norm_num
  let g := fun _ : Fin k => fun t : FF 3 d n => t ^ (M+2) + (aeval t Δ)⁻¹ ^ M
  refine ⟨fun i t => e (g i (e.symm t)), e (fqSubfieldIncl 3 d n c), ?_⟩
  rw [chainSeq, ite_eq_right hn.ne', chainDifference]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat, chainSliceInt_cast,
    surfaceInt_eq_surface b Δ (Nat.mul_pos hd hn) (card_fqSubfield 3 d n hd hn), hp]
  rw [chainSlice_transfer b Δ e]

lemma logTwisted_growth {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (a : J → FF 3 d 1) (W : J → EvalSum.Index I) (T : Finset I) (h : I)
    (hd : 0 < d) (hn : 0 < n) :
    ‖Crystalline.emb 3 (logTwisted a W T h n)‖ ≤ ((3 : ℝ)^(d * Fintype.card I))^n := by
  rw [logTwisted_apply_emb]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _x : I → FF 3 d n, (1 : ℝ)) (sum_le_sum fun x _ => ?_) ?_
  · split
    · rw [map_mul, map_prod, norm_mul, norm_prod]
      change _ * ‖chainPsi d n _‖ ≤ _
      rw [AddChar.norm_apply, mul_one]
      refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      by_cases hi : i ∈ T
      · rw [EvalSum.sign, ite_eq_left hi, map_intCast, ← Complex.ofReal_intCast,
          Complex.norm_real, Real.norm_eq_abs]
        exact Chowla02.quad_abs_le_one _
      simp [EvalSum.sign,hi]
    · simp
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    card_fqSubfield 3 d n hd hn, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_mul, ← pow_mul, mul_right_comm d n]

theorem chainSeq_growth (hd : 0 < d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n, |(chainSeq b Δ k M c n : ℝ)| ≤ B^n := by
  refine ⟨(3:ℝ)^(d * Fintype.card (Option (ChainBlock k))),
    one_le_pow₀ (by norm_num),fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h, chainSeq_zero]
  change ‖(chainSeq b Δ k M c n : ℝ)‖ ≤ _
  rw [← Complex.norm_real, Complex.ofReal_intCast, ← map_intCast (Crystalline.emb 3),
    chainSeq_padic b Δ k M c hd h, map_neg, norm_neg]
  exact logTwisted_growth _ _ _ _ hd h

abbrev ChainReal (hd : 0 < d) (ρ : Radius) :=
  Realization hd (chainPlusCoeffs c (chainPlusPoly k M b Δ))
    (chainPlusIndices (chainPlusPoly k M b Δ)) ρ

theorem chainReal_exists (hd : 0 < d) : ∃ ρ, Nonempty (ChainReal b Δ k M c hd ρ) :=
  realization_exists _ _ _

variable {b Δ k M c} {hd : 0 < d} {ρ : Radius}

def chainOp (R : ChainReal b Δ k M c hd ρ) : wedgeOp (Option (ChainBlock k)) ρ :=
  Reduction.logL hd (chainPlusMask k) none R.e

theorem chainOp_nuclear (R : ChainReal b Δ k M c hd ρ) (S : Finset (Option (ChainBlock k))) :
    IsNuclear (chainOp R S) :=
  Reduction.logL_nuclear hd _ _ R.e R.realizes.1 S

theorem chainOp_trace (R : ChainReal b Δ k M c hd ρ) (n : ℕ) (hn : 0 < n) :
    -(∑ S : Finset (Option (ChainBlock k)),
      (-1:K)^S.card * nuclearTrace ((chainOp R S)^n)) = (chainSeq b Δ k M c n : K) := by
  rw [chainSeq_padic b Δ k M c hd hn, chainLogTwisted,
    Reduction.logTwisted_sum _ _ _ _ (by simp [chainPlusMask]) (by decide : Odd 3)
      hd R.realizes hn]
  rfl

def chainModel (R : ChainReal b Δ k M c hd ρ) : Model (chainSeq b Δ k M c) :=
  negWedgeModel (chainOp R) (chainOp_nuclear R) _ (chainSeq_zero b Δ k M c)
    (chainSeq_growth b Δ k M c hd) (chainOp_trace R)

theorem chainModel_mult (R : ChainReal b Δ k M c hd ρ) :
    (chainModel R).mult = -wedgeWeight (chainOp R) := by
  funext z
  change (orderAt (fdProduct (oddFamily (chainOp R))) z : ℤ) -
    orderAt (fdProduct (evenFamily (chainOp R))) z =
      -((orderAt (fdProduct (evenFamily (chainOp R))) z : ℤ) -
          orderAt (fdProduct (oddFamily (chainOp R))) z)
  rw [neg_sub]

section Conjugate

variable {I : Type} [Fintype I]
    (b : Fin (2*r) → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1) (hd : 0 < d)
    (U : wedgeOp I ρ) (hnuc : ∀ S, IsNuclear (U S))
    (htr : ∀ n : ℕ, 0 < n →
      (∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((U S)^n)) = chainLogTwisted n k M c b Δ)

def chainModelOf : Model (chainSeq b Δ k M c) :=
  negWedgeModel U hnuc _ (chainSeq_zero b Δ k M c)
    (chainSeq_growth b Δ k M c hd) (fun n hn => by
      rw [htr n hn, chainSeq_padic b Δ k M c hd hn])

theorem chainModelOf_mult :
    (chainModelOf b Δ k M c hd U hnuc htr).mult = -wedgeWeight U := by
  funext z
  change (orderAt (fdProduct (oddFamily U)) z : ℤ) -
    orderAt (fdProduct (evenFamily U)) z =
      -((orderAt (fdProduct (evenFamily U)) z : ℤ) -
          orderAt (fdProduct (oddFamily U)) z)
  rw [neg_sub]

end Conjugate

end
end FullMoment
