import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Cartier
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Congruences
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Frobenius
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Leading
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Specialization

-- EightEuler
section
/-! An integer presentation of the logarithmic Cartier numerator. -/
noncomputable section
namespace EightEuler
open MvPolynomial Filter

variable {σ I H : Type} [Field H] [CharZero H] [Algebra ℚ H]
  {x : σ → H} {y : I → H}

def D : σ ⊕ I → MvPolynomial σ ℤ → MvPolynomial σ ℤ
  | Sum.inl i => fun f => pderiv i f * X i
  | Sum.inr _ => fun _ => 0

theorem D_coeff (i : σ ⊕ I) (f : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (D i f) m = AddMonoidAlgebra.coeff f m * ((Sum.elim m (fun _ : I => 0) i : ℕ) : ℤ) := by
  classical
  cases i with
  | inr j => simp [D]
  | inl j =>
    simp only [D,Sum.elim_inl, coeff_mul_X']
    split
    next h =>
      have hj : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
      rw [coeff_pderiv,tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj),
        Finsupp.tsub_apply,Finsupp.single_eq_same,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hj]
    next h => simp [Finsupp.notMem_support_iff.mp h]

theorem D_eval (hx : IsTranscendenceBasis ℚ (Sum.elim x y))
    (i : σ ⊕ I) (f : MvPolynomial σ ℤ) :
    aeval x (D i f) = Cartier.euler hx i (aeval x f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C z =>
    cases i <;> simp [D]
  | add f g hf hg =>
    have e : D i (f+g) = D i f + D i g := by cases i <;> simp [D,add_mul]
    rw [e, map_add,hf,hg,map_add,map_add]
  | mul_X f j hf =>
    have e : D i (f*X j) = f * D i (X j) + X j * D i f := by
      cases i <;> simp [D,Derivation.leibniz,smul_eq_mul,mul_assoc,add_mul]
    rw [e,map_add,map_mul,map_mul,hf,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    suffices aeval x (D i (X j)) = Cartier.euler hx i (aeval x (X j : MvPolynomial σ ℤ)) by rw [this]
    rw [aeval_X]
    change _ = (Sum.elim x y i) * (BLRowDeriv.partialD hx i (Sum.elim x y (Sum.inl j)))
    rw [BLRowDeriv.partial_apply]
    cases i with
    | inr a => simp [D]
    | inl a =>
      by_cases e : j = a
      · subst j; simp [D]
      · simp [D,pderiv_X,e,Ne.symm e]

theorem D_eval_iter (hx : IsTranscendenceBasis ℚ (Sum.elim x y))
    (i : σ ⊕ I) (f : MvPolynomial σ ℤ) (n : ℕ) :
    aeval x ((D i)^[n] f) = (Cartier.euler hx i)^[n] (aeval x f) := by
  induction n with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply',D_eval hx, h, Function.iterate_succ_apply']

theorem project_eval (hx : IsTranscendenceBasis ℚ (Sum.elim x y)) (L : List (σ ⊕ I))
    (p : ℕ) (f : MvPolynomial σ ℤ) :
    aeval x (Cartier.project p D L f) =
      Cartier.project p (fun i => ⇑(Cartier.euler hx i)) L (aeval x f) := by
  induction L with
  | nil => rfl
  | cons i L h =>
    rw [Cartier.project_cons, Cartier.project_cons, Cartier.one, Cartier.one, map_sub,
      D_eval_iter hx,h]

theorem project_coeff (p : ℕ) (hp : 1 < p) (L : List (σ ⊕ I))
    (f : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    let φ := algebraMap ℤ (ZMod p)
    AddMonoidAlgebra.coeff (MvPolynomial.map φ (Cartier.project p D L f)) (p • a) =
    AddMonoidAlgebra.coeff (MvPolynomial.map φ f) (p • a) := by
  let φ := algebraMap ℤ (ZMod p)
  have zero (i : σ ⊕ I) (g : MvPolynomial σ ℤ) :
      φ (AddMonoidAlgebra.coeff (D i g) (p • a)) = 0 := by
    rw [D_coeff,map_mul,map_natCast]
    cases i with
    | inl j =>
      simp only [Sum.elim_inl,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul,
        CharP.cast_eq_zero (ZMod p) p,zero_mul,mul_zero]
    | inr j => simp
  induction L with
  | nil => rfl
  | cons i L h =>
    dsimp only at h ⊢
    rw [Cartier.project_cons, Cartier.one,coeff_map,coeff_sub,map_sub,
      show p-1 = (p-2)+1 by omega,Function.iterate_succ_apply',zero, sub_zero,←coeff_map,h]

omit [CharZero H] [Algebra ℚ H] in
theorem sep_eval [Fintype σ] (Q : Polynomial ℤ) (c : σ → ℤ) :
    aeval x (EightTop.sep Q c) = ∑ i, (c i : H) * Polynomial.aeval (x i) Q := by
  unfold EightTop.sep
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.smul_eq_C_mul,map_mul,aeval_C, Polynomial.aeval_eq_sum_range,
    Polynomial.aeval_eq_sum_range]
  simp [map_sum,MvPolynomial.smul_eq_C_mul]

theorem sep_map [Fintype σ] (Q : Polynomial ℤ) (c : σ → ℤ)
    {p : ℕ} [Fact p.Prime] (hd : Q.leadingCoeff.natAbs < p) (hQ : Q ≠ 0) :
    let φ := algebraMap ℤ (ZMod p)
    MvPolynomial.map φ (EightTop.sep Q c) = EightTop.sep (Q.map φ) (φ ∘ c) := by
  let φ := algebraMap ℤ (ZMod p)
  have hn : (Q.map φ).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (EightReduce.mod_ne
      (Polynomial.leadingCoeff_ne_zero.mpr hQ) hd)
  dsimp only
  unfold EightTop.sep
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul,map_mul,map_C,
    Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range,hn]
  simp only [MvPolynomial.smul_eq_C_mul,map_sum,map_mul,map_C,map_pow,map_X,Polynomial.coeff_map,Function.comp_apply]

theorem numerator [Fintype σ] {p : ℕ} [Fact p.Prime]
    (Q : Polynomial ℤ) (c : σ → ℤ)
    (a : σ →₀ ℕ) (ha : a.degree = Q.natDegree)
    (hd : 0 < Q.natDegree) (hp : Q.natDegree ∣ p - 1)
    (hl : Q.leadingCoeff.natAbs < p)
    (hc : ∀ i, algebraMap ℤ (ZMod p) (c i) ≠ 0) (L : List (σ ⊕ I)) :
    MvPolynomial.map (algebraMap ℤ (ZMod p)) (Cartier.project p D L
      (monomial a 1 * EightTop.sep Q c ^ (p - 1))) ≠ 0 := by
  have hQ := Polynomial.ne_zero_of_natDegree_gt hd
  let φ := algebraMap ℤ (ZMod p)
  have hn : (Q.map φ).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (EightReduce.mod_ne
      (Polynomial.leadingCoeff_ne_zero.mpr hQ) hl)
  apply support_nonempty.mp
  refine ⟨p • a,mem_support_iff.mpr ?_⟩
  rw [project_coeff _ (Fact.out : p.Prime).one_lt,map_mul,map_pow,sep_map Q c hl hQ,
    map_monomial,map_one]
  exact EightTop.coeff_sep_ne (Q.map φ) (φ ∘ c) hc a (ha.trans hn.symm)
    (hn.symm ▸ hd) (hn.symm ▸ hp)

theorem poly [Fintype σ] (hx : IsTranscendenceBasis ℚ (Sum.elim x y)) (L : List (σ ⊕ I))
    (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime) (hP : Tendsto P atTop atTop)
    (Q : Polynomial ℤ) (c : σ → ℤ) (hc : ∀ i, c i ≠ 0)
    (a : σ →₀ ℕ) (ha : a.degree = Q.natDegree)
    (hd : 0 < Q.natDegree) (hcong : ∀ n, P n % Q.natDegree = 1) :
    ¬ CE.Vanish P (Cartier.proj hx L P (fun n =>
        aeval x (monomial a 1 * EightTop.sep Q c ^ (P n - 1)))) := by
  intro h
  have hi : AlgebraicIndependent ℚ x := hx.1.comp (Sum.inl : σ → σ ⊕ I) Sum.inl_injective
  let f := fun n => Cartier.project (P n) D L (monomial a 1 * EightTop.sep Q c ^ (P n - 1))
  have h' : CE.Vanish P (fun n => aeval x (f n)) := by
    simp only [f,project_eval hx]
    exact h
  have hcz : ∀ᶠ n in atTop, ∀ i, (c i).natAbs < P n :=
    eventually_all.mpr fun i => hP.eventually (eventually_gt_atTop _)
  obtain ⟨n,hl,hc',hz⟩ := ((hP.eventually (eventually_gt_atTop Q.leadingCoeff.natAbs)).and
      (hcz.and (EightReduce.detect_independent hi hp hP f h'))).exists
  let : Fact (P n).Prime := ⟨hp n⟩
  have hm : Q.natDegree ∣ P n - 1 := by
    refine ⟨P n / Q.natDegree,?_⟩
    have e := Nat.mod_add_div (P n) Q.natDegree
    rw [hcong] at e
    omega
  exact numerator Q c a ha hd hm hl (fun i => EightReduce.mod_ne (hc i) (hc' i)) L hz

section Four
variable {x : Fin 4 → H} [Fintype I]

theorem survives_int (hx : IsTranscendenceBasis ℚ (Sum.elim x y))
    (L : List (Fin 4 ⊕ I)) (P : ℕ → ℕ)
    (hp : ∀ n, (P n).Prime) (hP : Tendsto P atTop atTop)
    (Q : Polynomial ℤ) (hd : 4 ≤ Q.natDegree) (hcong : ∀ n, P n % Q.natDegree = 1) :
    ¬ CE.Vanish P (Cartier.proj hx L P (fun _ =>
      (x 0^(Q.natDegree-3) * x 1 * x 2 * x 3) /
      (Polynomial.aeval (x 0) Q + Polynomial.aeval (x 1) Q -
       Polynomial.aeval (x 2) Q - Polynomial.aeval (x 3) Q))) := by
  let c : Fin 4 → ℤ := ![1,1,-1,-1]
  let d := Q.natDegree
  let a := EightTop.weights d
  let z := x 0 ^ (d-3) * x 1 * x 2 * x 3
  let w := Polynomial.aeval (x 0) Q + Polynomial.aeval (x 1) Q -
    Polynomial.aeval (x 2) Q - Polynomial.aeval (x 3) Q
  have he : aeval x (EightTop.sep Q c) = w := by
    rw [sep_eval,Fin.sum_univ_four]
    simp [w,c,sub_eq_add_neg]
  have hz : aeval x (monomial a (1:ℤ)) = z := by
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
    simp [z,a,EightTop.weights]
  have hc : ∀ i, c i ≠ 0 := by decide
  intro hv
  change CE.Vanish P (Cartier.proj hx L P (fun _ => z/w)) at hv
  apply poly hx L P hp hP Q c hc a (EightTop.weights_degree hd) (by omega) hcong
  have heq : (fun n => aeval x (monomial a 1 * EightTop.sep Q c ^ (P n - 1))) =
      (fun n => w^(P n) * (z/w)) := by
    funext n
    rw [map_mul,map_pow,hz,he]
    by_cases hw : w = 0
    · have ho := (hp n).one_lt
      simp [hw,show P n - 1 ≠ 0 by omega]
    rw [← pow_sub_one_mul (hp n).ne_zero w, mul_assoc _ w (z/w), mul_div_cancel₀ _ hw, mul_comm z]
  rw [heq]
  apply (Cartier.mul_pow_ce hx L P (fun _ => z/w) (fun _ => w)
    (.const _) (.const _)).vanish
  simpa only [mul_comm] using hv.mul ((CE.Bounded.const w).pow P)

omit [Fintype I] in
theorem project_const (hx : IsTranscendenceBasis ℚ (Sum.elim x y))
    (L : List (Fin 4 ⊕ I)) (p : ℕ) (r : ℚ) (z : H) :
    Cartier.project p (fun i => ⇑(Cartier.euler hx i)) L (algebraMap ℚ H r * z) =
      algebraMap ℚ H r * Cartier.project p (fun i => ⇑(Cartier.euler hx i)) L z := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hi (m : ℕ) (w : H) : (Cartier.euler hx i)^[m] (algebraMap ℚ H r * w) =
        algebraMap ℚ H r * (Cartier.euler hx i)^[m] w := by
      induction m with
      | zero => rfl
      | succ m h => rw [Function.iterate_succ_apply',h,Derivation.leibniz,Derivation.map_algebraMap,
        smul_zero,add_zero,smul_eq_mul,Function.iterate_succ_apply']
    rw [Cartier.project_cons, Cartier.project_cons, ih, Cartier.one, Cartier.one, hi,mul_sub]

theorem survives (hx : IsTranscendenceBasis ℚ (Sum.elim x y))
    (L : List (Fin 4 ⊕ I)) (P : ℕ → ℕ)
    (hp : ∀ n, (P n).Prime) (hP : Tendsto P atTop atTop)
    (Q : Polynomial ℚ) (hd : 4 ≤ Q.natDegree) (hcong : ∀ n, P n % Q.natDegree = 1) :
    ¬ CE.Vanish P (Cartier.proj hx L P (fun _ =>
      (x 0^(Q.natDegree-3) * x 1 * x 2 * x 3) /
      (Polynomial.aeval (x 0) Q + Polynomial.aeval (x 1) Q -
       Polynomial.aeval (x 2) Q - Polynomial.aeval (x 3) Q))) := by
  let Z := IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) Q
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb)
  have hZ : Z.map (algebraMap ℤ ℚ) = Polynomial.C (b:ℚ) * Q := by
    rw [← Polynomial.smul_eq_C_mul,Int.cast_smul_eq_zsmul]
    exact he
  have hz : Z.natDegree = Q.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) Int.cast_injective,
      hZ,Polynomial.natDegree_C_mul hb']
  have ht (i : Fin 4) :
      Polynomial.aeval (x i) Z = algebraMap ℚ H (b:ℚ) * Polynomial.aeval (x i) Q := by
    rw [← Polynomial.aeval_map_algebraMap ℚ, hZ, map_mul,Polynomial.aeval_C]
  intro h
  apply survives_int hx L P hp hP Z (by omega) (by rwa [hz])
  rw [hz]
  simp only [ht,←mul_add,←mul_sub]
  let m := algebraMap ℚ H (b:ℚ)⁻¹
  have h' := h.mul (CE.Bounded.const m)
  have heq (z w : H) :
      z / (algebraMap ℚ H (b:ℚ) * w) = algebraMap ℚ H (b:ℚ)⁻¹ * (z / w) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,map_inv₀]
    ac_rfl
  simp only [heq]
  unfold Cartier.proj
  simp_rw [project_const]
  simpa only [Cartier.proj,m,mul_comm _ (algebraMap ℚ H (b:ℚ)⁻¹)] using h'
end Four

end EightEuler
end

end

-- EightOutput
section
/-! Uniform finite output after Euler projection of integral polynomials
of total degree at most C p. -/
noncomputable section
namespace EightOutput
open MvPolynomial Filter

variable {I H : Type} [Field H] [CharZero H] [Algebra ℚ H]
  {x : I → H}

def D (i : I) (f : MvPolynomial I ℤ) : MvPolynomial I ℤ :=
  pderiv i f * X i

theorem D_eval (hx : IsTranscendenceBasis ℚ x) (i : I) (f : MvPolynomial I ℤ) :
    aeval x (D i f) = Cartier.euler hx i (aeval x f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C z => simp [D]
  | add f g hf hg =>
    have e : D i (f+g) = D i f + D i g := by simp [D,add_mul]
    rw [e, map_add,hf,hg,map_add,map_add]
  | mul_X f j hf =>
    have e : D i (f*X j) = f * D i (X j) + X j * D i f := by
      simp [D,Derivation.leibniz,smul_eq_mul,mul_assoc,add_mul]
    rw [e,map_add,map_mul,map_mul,hf,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    suffices aeval x (D i (X j)) = Cartier.euler hx i (aeval x (X j : MvPolynomial I ℤ)) by rw [this]
    rw [aeval_X,Cartier.euler_apply]
    by_cases e : j = i
    · subst j; simp [D]
    · simp [D,pderiv_X,e,Ne.symm e]

theorem D_eval_iter (hx : IsTranscendenceBasis ℚ x)
    (i : I) (f : MvPolynomial I ℤ) (n : ℕ) :
    aeval x ((D i)^[n] f) = (Cartier.euler hx i)^[n] (aeval x f) := by
  induction n with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply',D_eval hx,h,Function.iterate_succ_apply']

theorem project_eval (hx : IsTranscendenceBasis ℚ x) (L : List I)
    (p : ℕ) (f : MvPolynomial I ℤ) :
    aeval x (Cartier.project p D L f) =
      Cartier.project p (fun i => ⇑(Cartier.euler hx i)) L (aeval x f) := by
  induction L with
  | nil => rfl
  | cons i L h =>
    rw [Cartier.project_cons, Cartier.project_cons, Cartier.one, Cartier.one, map_sub,
      D_eval_iter hx,h]

theorem iter_coeff (i : I) (n : ℕ) (f : MvPolynomial I ℤ) (m : I →₀ ℕ) :
    AddMonoidAlgebra.coeff ((D i)^[n] f) m = AddMonoidAlgebra.coeff f m * (m i : ℤ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have de (g : MvPolynomial I ℤ) :
        AddMonoidAlgebra.coeff (D i g) m = AddMonoidAlgebra.coeff g m * (m i : ℤ) :=
      EightEuler.D_coeff (.inl i : I ⊕ Empty) g m
    rw [Function.iterate_succ_apply',de,ih,pow_succ,mul_assoc]

theorem keep (p : ℕ) [Fact p.Prime] (L : List I) (f : MvPolynomial I ℤ) (m : I →₀ ℕ)
    (h : (AddMonoidAlgebra.coeff (Cartier.project p D L f) m : ZMod p) ≠ 0) :
    AddMonoidAlgebra.coeff f m ≠ 0 ∧ ∀ i ∈ L, p ∣ m i := by
  induction L with
  | nil =>
    constructor
    · exact fun he => h (by rw [Cartier.project_nil,he,Int.cast_zero])
    · simp
  | cons i L ih =>
    rw [Cartier.project_cons,Cartier.one,coeff_sub,iter_coeff,
      Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h
    have h' := ih (fun e => h (by rw [e,zero_mul,sub_zero]))
    have hi : p ∣ m i := by
      by_contra e
      have he : (m i : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp e
      exact h (by rw [ZMod.pow_card_sub_one_eq_one he,mul_one,sub_self])
    exact ⟨h'.1, fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hi) (h'.2 j)⟩

variable [Fintype I]

def key (C p : ℕ) (j : I → Fin (C+1)) : I →₀ ℕ :=
  p • Finsupp.equivFunOnFinite.symm (fun i => (j i : ℕ))

theorem key_apply (C p : ℕ) (j : I → Fin (C+1)) (i : I) :
    key C p j i = p * (j i : ℕ) := by
  rw [key,Finsupp.smul_apply,smul_eq_mul];rfl

theorem key_inj (C p : ℕ) (hp : 0 < p) : Function.Injective (key (I:=I) C p) := by
  intro j l h
  funext i
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [← key_apply,← key_apply,h]

theorem capture (C p : ℕ) [Fact p.Prime] (L : List I) (hL : ∀ i, i ∈ L)
    (f : MvPolynomial I ℤ) (hd : f.totalDegree ≤ C*p) (m : I →₀ ℕ)
    (h : (AddMonoidAlgebra.coeff (Cartier.project p D L f) m : ZMod p) ≠ 0) :
    ∃ j : I → Fin (C+1), key C p j = m := by
  obtain ⟨hn,he⟩ := keep p L f m h
  have hm : ∑ i ∈ m.support, m i ≤ C*p := by
    by_contra! h
    exact hn (coeff_eq_zero_of_totalDegree_lt (hd.trans_lt h))
  have hb (i : I) : m i / p < C+1 := by
    have hi : m i ≤ C * p := by
      by_cases e : m i = 0
      · simp [e]
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr e)).trans hm
    rw [Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos, Nat.succ_mul]
    exact hi.trans_lt (Nat.lt_add_of_pos_right (Fact.out : p.Prime).pos)
  refine ⟨fun i => ⟨m i / p,hb i⟩,?_⟩
  ext i
  rw [key_apply]
  exact Nat.mul_div_cancel' (he i (hL i))

variable [DecidableEq I]

def truncate (C p : ℕ) (g : MvPolynomial I ℤ) : MvPolynomial I ℤ :=
  ∑ j : I → Fin (C+1), monomial (key C p j) (AddMonoidAlgebra.coeff g (key C p j))

theorem truncate_mod (C p : ℕ) [Fact p.Prime] (L : List I) (hL : ∀ i, i ∈ L)
    (f : MvPolynomial I ℤ) (hd : f.totalDegree ≤ C*p) :
    MvPolynomial.map (algebraMap ℤ (ZMod p))
        (Cartier.project p D L f - truncate C p (Cartier.project p D L f)) = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_map,coeff_sub,map_sub]
  change _ = (0 : ZMod p)
  rw [sub_eq_zero]
  unfold truncate
  rw [coeff_sum]
  by_cases h : ∃ j : I → Fin (C+1), key C p j = m
  · obtain ⟨j,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [coeff_monomial,ite_eq_left rfl]
    intro i _ hi
    rw [coeff_monomial,ite_eq_right ((key_inj C p (Fact.out : p.Prime).pos).ne hi)]
  · rw [Finset.sum_eq_zero (fun i _ => by
      rw [coeff_monomial,ite_eq_right (fun he => h ⟨i,he⟩)]),map_zero]
    exact not_not.mp (fun he => h (capture C p L hL f hd m he))

def word (x : I → H) (C : ℕ) (j : I → Fin (C+1)) :=
  aeval x (monomial (Finsupp.equivFunOnFinite.symm (fun i => (j i : ℕ))) (1:ℤ))

omit [CharZero H] [Algebra ℚ H] in
theorem truncate_eval (x : I → H) (C p : ℕ) (g : MvPolynomial I ℤ) :
    aeval x (truncate C p g) =
      ∑ j : I → Fin (C+1), (AddMonoidAlgebra.coeff g (key C p j) : H) * word x C j ^ p := by
  unfold truncate
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold word
  rw [←map_pow,monomial_pow,one_pow]
  have e (s : I →₀ ℕ) (a : ℤ) :
      aeval x (monomial s a) = (a:H) * aeval x (monomial s (1:ℤ)) := by
    simp [aeval_monomial]
  exact e _ _

theorem uniform (hx : IsTranscendenceBasis ℚ x)
    (L : List I) (hL : ∀ i, i ∈ L) (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime) (C : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (e : J → H),
      ∀ f : ℕ → MvPolynomial I ℤ, (∀ᶠ n in atTop, (f n).totalDegree ≤ C * P n) →
        ∃ c : ℕ → J → ℤ, CE.Cong P
          (Cartier.proj hx L P (fun n => MvPolynomial.aeval x (f n))) (CE.form P e c) := by
  let J := I → Fin (C+1)
  refine ⟨J,inferInstance,word x C,?_⟩
  intro f hf
  let g := fun n => Cartier.project (P n) D L (f n)
  let c := fun n j => AddMonoidAlgebra.coeff (g n) (key C (P n) j)
  refine ⟨c,?_⟩
  have h : ∀ᶠ n in atTop, MvPolynomial.map (algebraMap ℤ (ZMod (P n)))
      (g n - truncate C (P n) (g n)) = 0 := by
    filter_upwards [hf] with n hn
    let : Fact (P n).Prime := ⟨hp n⟩
    exact truncate_mod C _ L hL _ hn
  have hv := EightRadical.poly_vanish x (fun n => g n - truncate C (P n) (g n)) h
  simp only [map_sub,truncate_eval,g,project_eval hx] at hv
  exact hv

end EightOutput
end

end

-- CUniform
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {K H I J : Type} [Field H] {P : ℕ → ℕ}

theorem bounded_by_cost {s : Set H} (hs : s.Finite) {f : ℕ → H} {C : ℕ → ℕ}
    (hf : ∀ᶠ n in atTop, Cost s (C n) (f n)) : Bounded f :=
  ⟨Algebra.adjoin ℤ s,Subalgebra.fg_def.mpr ⟨_,hs,rfl⟩,hf.mono fun _ h => h.into⟩

theorem reduce_to_chart [Field K] [Algebra K H] [FiniteDimensional K H]
    [Algebra.IsSeparable K H] {s u : Set H} (h : Chart K u) (hs : s.Finite)
    (hp : ∀ n, (P n).Prime) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (a : I → H) (C : ℕ),
      ∀ f : ℕ → H, (∀ᶠ n in atTop, Cost s (k * P n) (f n)) →
      ∃ g : I → ℕ → H, (∀ i, ∀ᶠ n in atTop, Cost u (C * P n) (g i n)) ∧
        Cong P f (fun n => ∑ i, a i ^ P n * g i n) := by
  obtain ⟨I,_,a,b,L,hL⟩ := split_frob K H hp
  let s' := s ∪ Set.range b
  obtain ⟨d,N,h0,hD⟩ := linear_cost h (hs.union (Set.finite_range b)) L
  let D := d^(k+3)
  have hD0 : D ≠ 0 := pow_ne_zero _ h0
  refine ⟨I,inferInstance,fun i => a i / D,N*(k+3),fun f hf => ?_⟩
  let g := fun i n => D ^ P n * algebraMap K H (L (b i ^ P n * f n))
  refine ⟨g,fun i => ?_,?_⟩
  · filter_upwards [hf] with n hn
    have hb : Cost s' 1 (b i) := .gen (Or.inr (Set.mem_range_self _))
    have hc := (hb.pow (P n)).times (hn.mono (t := s') Set.subset_union_left)
    have h1 : 1*P n + k*P n ≤ (k+3)*P n - 2 := by
      have := (hp n).pos; rw [add_mul]; omega
    have h2 : (k+3)*P n - 2 + 2 = (k+3)*P n := by
      have := (hp n).pos; rw [add_mul]; omega
    have he := hD (hc.raise h1)
    rw [h2] at he
    simpa only [g,D,Nat.mul_assoc,pow_mul] using he
  · convert hL f (bounded_by_cost hs hf) using 1
    funext n
    apply Finset.sum_congr rfl
    intro i _
    simp only [g,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hD0)]

variable [Algebra ℚ H] [CharZero H] [Fintype I] [DecidableEq I] {x : I → H}

theorem uniform_cost (hx : IsTranscendenceBasis ℚ x) (L : List I)
    (hL : ∀ i, i ∈ L) (hp : ∀ n, (P n).Prime) (C : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (e : J → H),
      ∀ f : ℕ → H, (∀ᶠ n in atTop, Cost (Set.range x) (C * P n) (f n)) →
        ∃ c, Cong P (Cartier.proj hx L P f) (form P e c) := by
  obtain ⟨J,_,e,he⟩ := EightOutput.uniform hx L hL P hp C
  refine ⟨J,inferInstance,e,fun f hf => ?_⟩
  have h : ∀ n, ∃ g : MvPolynomial I ℤ, Cost (Set.range x) (C * P n) (f n) →
      g.totalDegree ≤ C * P n ∧ MvPolynomial.aeval x g = f n := by
    intro n
    by_cases hn : Cost (Set.range x) (C * P n) (f n)
    · obtain ⟨g,hg⟩ := hn.polynomial
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun h => False.elim (hn h)⟩
  choose g hg using h
  obtain ⟨c,hc⟩ := he g (hf.mono (fun n hn => (hg n hn).1))
  refine ⟨c,(Cartier.proj_cong hx L P f (fun n => MvPolynomial.aeval x (g n)) ?_).trans hc⟩
  exact Vanish.of_eq_zero (hf.mono fun n hn => sub_eq_zero.mpr (hg n hn).2.symm)

omit [DecidableEq I] [Fintype I] in
theorem proj_sum_terms [Fintype J] (hx : IsTranscendenceBasis ℚ x)
    (L : List I) (P : ℕ → ℕ) (f : J → ℕ → H) :
    Cartier.proj hx L P (fun n => ∑ j, f j n) =
      (fun n => ∑ j, Cartier.proj hx L P (f j) n) := by
  funext n
  have h := map_sum (Cartier.hom (P n) (Cartier.sys hx) L) (fun j => f j n) Finset.univ
  simp only [Cartier.hom_apply] at h
  exact h

omit [DecidableEq I] [CharZero H] [Algebra ℚ H] in
theorem sum_forms [Fintype J] (a : I → H) (e : J → H) (c : I → ℕ → J → ℤ)
    (f : I → ℕ → H) (h : ∀ i, Cong P (f i) (fun n => a i ^ P n * form P e (c i) n)) :
    Cong P (fun n => ∑ i, f i n)
      (form P (fun i : I × J => a i.1 * e i.2) (fun n i => c i.1 n i.2)) := by
  have hv := Vanish.sum Finset.univ (fun i n => f i n - a i ^ P n * form P e (c i) n)
    (fun i _ => h i)
  unfold Cong form
  convert hv using 1
  funext n
  rw [Finset.sum_sub_distrib,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [form,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_pow,mul_left_comm]

theorem uniform_field [Algebra.EssFiniteType ℚ H]
    (hx : IsTranscendenceBasis ℚ x) (L : List I) (hL : ∀ i, i ∈ L)
    (hp : ∀ n, (P n).Prime) {s : Set H} (hs : s.Finite) (k : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (v : M → H),
      ∀ f : ℕ → H, (∀ᶠ n in atTop, Cost s (k * P n) (f n)) →
        ∃ c, Cong P (Cartier.proj hx L P f) (form P v c) := by
  let K := ↥(IntermediateField.adjoin ℚ (Set.range x))
  let : Algebra.IsAlgebraic K H := hx.isAlgebraic_field
  let : Algebra.EssFiniteType K H := Algebra.EssFiniteType.of_comp ℚ K H
  let : FiniteDimensional K H := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨U,_,a,C,ha⟩ := reduce_to_chart (chart_adjoin (Set.range x)) hs hp k
  obtain ⟨J,_,e,he⟩ := uniform_cost hx L hL hp C
  refine ⟨U × J,inferInstance,fun p => a p.1 * e p.2,fun f hf => ?_⟩
  obtain ⟨g,hg,hh⟩ := ha f hf
  choose c hc using fun i => he (g i) (hg i)
  refine ⟨fun n i => c i.1 n i.2,(Cartier.proj_cong hx L P _ _ hh).trans ?_⟩
  rw [proj_sum_terms hx L P (fun i n => a i ^ P n * g i n)]
  refine sum_forms a e c _ (fun i => ?_)
  have hb := bounded_by_cost (Set.finite_range x) (hg i)
  exact (Cartier.mul_pow_ce hx L P (g i) (fun _ => a i) hb (Bounded.const _)).trans
    ((Cong.refl P (fun n => a i ^ P n)).mul (hc i) ((Bounded.const _).pow P)
      (Cartier.bounded_proj hx L P (g i) hb))

/-- The space containing the reductions is independent of the multiplier
and of the exponents used to select a nonzero component. -/
theorem twice_uniform {F U : Type} [Field F] [CharZero F] [Algebra F H]
    [Fintype J] [Fintype U] [Algebra.EssFiniteType ℚ H] {z : J → H}
    (hz : IsTranscendenceBasis F z) (hx : IsTranscendenceBasis ℚ x) (t : U → F)
    (L : List J) (N : List I) (hN : ∀ i, i ∈ N)
    (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop) (g : H) (q : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (e : M → H),
      ∀ A ∈ Algebra.adjoin ℤ (Set.range t), ∀ i : ℕ → U → ℕ, (∀ n j, i n j < P n) →
      ∃ c, Cong P (twice hz hx L N P (shift (algebraMap F H ∘ t) i) q
        (algebraMap F H A * g) (algebraMap F H A * g)) (form P e c) := by
  obtain ⟨s,k,hs,h⟩ := input_cost hz hx t L N P hp ht g q
  obtain ⟨M,_,e,he⟩ := uniform_field hx N hN hp hs k
  refine ⟨M,inferInstance,e,fun A hA i hi => ?_⟩
  obtain ⟨f,hf,heq⟩ := h A hA i hi
  rw [heq]
  exact he _ hf

end
end CE

end
