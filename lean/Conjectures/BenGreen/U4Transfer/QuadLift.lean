import Mathlib

/-!
Module: QuadLift (Section 2A.2 / L01 of gpt_lean_blueprint.md).
Single full-dimension hQuad linearization of maps with many exact additive quadruples,
plus symmetrization of affine matrix tables.
Aligned with the exact hQuad signature of Conjectures.BenGreen.U4Transfer.
-/

namespace Conjectures.BenGreen.U4Transfer.QuadLift

noncomputable section

open Classical
open scoped BigOperators

abbrev VSpace (p n : ℕ) := Fin n → ZMod p

def dotV {p n : ℕ} (a x : VSpace p n) : ZMod p :=
  ∑ i : Fin n, a i * x i

def eChar (p : ℕ) (z : ZMod p) : ℂ :=
  if h : NeZero p then
    letI := h
    (ZMod.stdAddChar z : ℂ)
  else 1

lemma eChar_std {p : ℕ} [NeZero p] (z : ZMod p) :
    eChar p z = ZMod.stdAddChar z := by
  simp only [eChar,dite_eq_left (inferInstance : NeZero p)]

@[simp] lemma eChar_zero (p : ℕ) : eChar p 0 = 1 := by
  unfold eChar
  split <;> simp

lemma eChar_norm (p : ℕ) (z : ZMod p) : ‖eChar p z‖ = 1 := by
  unfold eChar
  split <;> simp [ ZMod.stdAddChar_apply]

lemma eChar_add (p : ℕ) (a b : ZMod p) :
    eChar p (a + b) = eChar p a * eChar p b := by
  unfold eChar
  split <;> simp [ AddChar.map_add_eq_mul]

lemma eChar_neg (p : ℕ) (a : ZMod p) :
    eChar p (-a) = star (eChar p a) := by
  have h1 : eChar p a * eChar p (-a) = 1 := by
    rw [← eChar_add, add_neg_cancel]
    exact eChar_zero p
  have h2 : eChar p a * star (eChar p a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, eChar_norm]
    norm_num
  have hne : eChar p a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma eChar_sub (p : ℕ) (a b : ZMod p) :
    eChar p (a - b) = eChar p a * star (eChar p b) := by
  rw [sub_eq_add_neg, eChar_add, eChar_neg]

lemma dotV_comm {p n : ℕ} (a x : VSpace p n) : dotV a x = dotV x a :=
  Finset.sum_congr rfl (fun i _ => mul_comm (a i) (x i))

lemma dotV_add_left {p n : ℕ} (a b x : VSpace p n) :
    dotV (a + b) x = dotV a x + dotV b x := by
  simp [dotV, add_mul, Finset.sum_add_distrib]

lemma dotV_add_right {p n : ℕ} (a x y : VSpace p n) :
    dotV a (x + y) = dotV a x + dotV a y := by
  simp [dotV, mul_add, Finset.sum_add_distrib]

lemma dotV_sub_left {p n : ℕ} (a b x : VSpace p n) :
    dotV (a - b) x = dotV a x - dotV b x := by
  simp [dotV, sub_mul, Finset.sum_sub_distrib]

lemma dotV_sub_right {p n : ℕ} (a x y : VSpace p n) :
    dotV a (x - y) = dotV a x - dotV a y := by
  simp [dotV, mul_sub, Finset.sum_sub_distrib]

lemma dotV_smul_left {p n : ℕ} (c : ZMod p) (a x : VSpace p n) :
    dotV (c • a) x = c * dotV a x := by
  simp [dotV, mul_assoc, Finset.mul_sum]

lemma dotV_smul_right {p n : ℕ} (c : ZMod p) (a x : VSpace p n) :
    dotV a (c • x) = c * dotV a x := by
  rw [dotV_comm, dotV_smul_left, dotV_comm]

lemma sum_eChar_dotV {p n : ℕ} [Fact p.Prime] (x : VSpace p n) :
    ∑ z : VSpace p n, eChar p (dotV z x) = if x = 0 then (p : ℂ) ^ n else 0 := by
  split_ifs with hx
  · subst hx
    simp [dotV, VSpace, ZMod.card]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    let u : VSpace p n := Pi.single i 1
    have hu : eChar p (dotV u x) ≠ 1 := by
      rw [eChar_std]
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      apply ZMod.injective_stdAddChar.ne
      simpa [u, dotV, Pi.single_apply, ite_mul] using hi
    have hshift : (∑ z : VSpace p n, eChar p (dotV z x)) * eChar p (dotV u x) =
        ∑ z : VSpace p n, eChar p (dotV z x) := by
      rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight u) (fun z => eChar p (dotV z x))]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      change eChar p (dotV z x) * eChar p (dotV u x) = eChar p (dotV (z + u) x)
      rw [dotV_add_left, eChar_add]
    have hmul0 : (∑ z : VSpace p n, eChar p (dotV z x)) * (eChar p (dotV u x) - 1) = 0 := by
      rw [mul_sub, mul_one, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hu)

set_option maxHeartbeats 800000 in
/-- Parseval identity for any unimodular phase z ↦ e_p(-Q2(z)). -/
lemma parseval_phase {p m : ℕ} [Fact p.Prime] (Q2 : VSpace p m → ZMod p) :
    ∑ v : VSpace p m, ‖((p : ℂ) ^ m)⁻¹ * ∑ z : VSpace p m, eChar p (dotV v z - Q2 z)‖ ^ 2 = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpm : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  suffices hC : ((∑ v : VSpace p m,
      ‖((p : ℂ) ^ m)⁻¹ * ∑ z : VSpace p m, eChar p (dotV v z - Q2 z)‖ ^ 2 : ℝ) : ℂ) = 1 by
    exact_mod_cast hC
  push_cast
  have hterm : ∀ v : VSpace p m,
      (‖((p : ℂ) ^ m)⁻¹ * ∑ z : VSpace p m, eChar p (dotV v z - Q2 z)‖ : ℂ) ^ 2 =
      ((p : ℂ) ^ m)⁻¹ ^ 2 * ∑ z₁ : VSpace p m, ∑ z₂ : VSpace p m,
        eChar p (dotV v (z₁ - z₂)) * eChar p (Q2 z₂ - Q2 z₁) := by
    intro v
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : star (((p : ℂ) ^ m)⁻¹ * ∑ z : VSpace p m, eChar p (dotV v z - Q2 z)) =
        ((p : ℂ) ^ m)⁻¹ * ∑ z : VSpace p m, eChar p (-(dotV v z - Q2 z)) := by
      simp only [star_mul', star_inv₀, star_pow, star_natCast, star_sum, ← eChar_neg]

    change (((p : ℂ) ^ m)⁻¹ * ∑ z : VSpace p m, eChar p (dotV v z - Q2 z)) *
        star (((p : ℂ) ^ m)⁻¹ * ∑ z : VSpace p m, eChar p (dotV v z - Q2 z)) = _
    rw [hconj]
    calc (((p : ℂ) ^ m)⁻¹ * ∑ z₁ : VSpace p m, eChar p (dotV v z₁ - Q2 z₁)) *
          (((p : ℂ) ^ m)⁻¹ * ∑ z₂ : VSpace p m, eChar p (-(dotV v z₂ - Q2 z₂)))
        = ((p : ℂ) ^ m)⁻¹ ^ 2 *
          ((∑ z₁ : VSpace p m, eChar p (dotV v z₁ - Q2 z₁)) *
           (∑ z₂ : VSpace p m, eChar p (-(dotV v z₂ - Q2 z₂)))) := by ring
      _ = ((p : ℂ) ^ m)⁻¹ ^ 2 * ∑ z₁ : VSpace p m, ∑ z₂ : VSpace p m,
          eChar p (dotV v (z₁ - z₂)) * eChar p (Q2 z₂ - Q2 z₁) := by
        refine congrArg (fun t : ℂ => ((p : ℂ) ^ m)⁻¹ ^ 2 * t) ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun z₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z₂ _ => ?_)
        rw [← eChar_add, ← eChar_add, dotV_sub_right]
        refine congrArg (eChar p) ?_
        ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ z₁ : VSpace p m,
      ∑ v : VSpace p m, ∑ z₂ : VSpace p m, eChar p (dotV v (z₁ - z₂)) * eChar p (Q2 z₂ - Q2 z₁) =
      (p : ℂ) ^ m := by
    intro z₁
    rw [Finset.sum_comm]
    have h2 : ∀ z₂ : VSpace p m,
        ∑ v : VSpace p m, eChar p (dotV v (z₁ - z₂)) * eChar p (Q2 z₂ - Q2 z₁) =
        if z₁ = z₂ then (p : ℂ) ^ m else 0 := by
      intro z₂
      rw [← Finset.sum_mul, sum_eChar_dotV]
      by_cases h : z₁ = z₂
      · subst h; simp
      · have hne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h
        simp [h, hne]
    simp_rw [h2]
    simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hpm]
  push_cast
  ring

/-- Exact hQuad hypothesis matching the Conjectures.BenGreen.U4Transfer template. -/
def HQuadHyp (p : ℕ) [Fact p.Prime] (A c : ℝ) : Prop :=
  ∀ n : ℕ,
    let V := Fin n → ZMod p
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (2 + 1) → V =>
      (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
    δ ^ (2 ^ (2 + 1) : ℕ) ≤
      ((((p : ℂ) ^ n) ^ (2 + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2 + 1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
      c * δ ^ A ≤ ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

/-- Decomposition of any degree <= 2 polynomial on Fin (n + m) into Q1(x) + Q2(z) + dot(T x, z). -/
lemma split_quad_poly {p n m : ℕ} [Fact p.Prime]
    (ψ : MvPolynomial (Fin (n + m)) (ZMod p)) (hdeg : ψ.totalDegree ≤ 2) :
    ∃ (Q1 : VSpace p n → ZMod p) (Q2 : VSpace p m → ZMod p)
      (T : VSpace p n →ₗ[ZMod p] VSpace p m),
      ∀ (x : VSpace p n) (z : VSpace p m),
        MvPolynomial.eval (Fin.append x z) ψ = Q1 x + Q2 z + dotV (T x) z := by
  let Good := fun f : VSpace p n → VSpace p m → ZMod p =>
    ∃ (g : VSpace p n → ZMod p) (h : VSpace p m → ZMod p)
      (T : VSpace p n →ₗ[ZMod p] VSpace p m),
      ∀ x z, f x z = g x + h z + dotV (T x) z
  have left (g : VSpace p n → ZMod p) : Good (fun x _ => g x) :=
    ⟨g,0,0,by simp [dotV]⟩
  have right (g : VSpace p m → ZMod p) : Good (fun _ z => g z) :=
    ⟨0,g,0,by simp [dotV]⟩
  have mixed (i : Fin n) (j : Fin m) (a : ZMod p) :
      Good (fun x z => a * x i * z j) := by
    let T : VSpace p n →ₗ[ZMod p] VSpace p m :=
      { toFun := fun x => Pi.single j (a*x i)
        map_add' := by
          intro x y
          ext k
          by_cases h : k = j <;> simp [h,mul_add]
        map_smul' := by
          intro r x
          ext k
          by_cases h : k = j <;> simp [h,mul_left_comm] }
    refine ⟨0,0,T,?_⟩
    intro x z
    simp [dotV,T,Pi.single_apply,ite_mul]
  have mono (s : Fin (n+m) →₀ ℕ) (hs : s ∈ ψ.support) :
      Good (fun x z => MvPolynomial.eval (Fin.append x z)
        (MvPolynomial.monomial s (ψ.coeff s))) := by
    have hd : s.toMultiset.card ≤ 2 := by
      rw [Finsupp.card_toMultiset]
      exact (MvPolynomial.le_totalDegree hs).trans hdeg
    let a := ψ.coeff s
    change Good (fun x z => MvPolynomial.eval (Fin.append x z) (MvPolynomial.monomial s a))
    have he := Finsupp.toMultiset_toFinsupp s
    interval_cases h : s.toMultiset.card
    · rw [Multiset.card_eq_zero.mp h,Multiset.toFinsupp_zero] at he
      rw [← he]
      simp only [MvPolynomial.monomial_zero',MvPolynomial.eval_C]
      exact left (fun _ => a)
    · obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp h
      rw [hi,Multiset.toFinsupp_singleton] at he
      rw [← he]
      simp only [← MvPolynomial.C_mul_X_eq_monomial,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
      cases i using Fin.addCases with
      | left i => simp only [Fin.append_left]; exact left (fun x => a*x i)
      | right j => simp only [Fin.append_right]; exact right (fun z => a*z j)
    · obtain ⟨i,j,hij⟩ := Multiset.card_eq_two.mp h
      have hsum : s.toMultiset = {i} + {j} := by rw [hij]; simp
      rw [hsum,Multiset.toFinsupp_add,Multiset.toFinsupp_singleton,Multiset.toFinsupp_singleton] at he
      rw [← he]
      simp only [MvPolynomial.monomial_add_single,← MvPolynomial.C_mul_X_eq_monomial,
        pow_one,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
      cases i using Fin.addCases <;> cases j using Fin.addCases <;>
        simp only [Fin.append_left,Fin.append_right]
      · rename_i i j; exact left (fun x => a * x i * x j)
      · rename_i i j; exact mixed i j a
      · rename_i i j; convert mixed j i a using 1; funext x z; ring
      · rename_i i j; exact right (fun z => a * z i * z j)
  have sums (S : Finset (Fin (n+m) →₀ ℕ)) (hS : S ⊆ ψ.support) :
      Good (fun x z => ∑ s ∈ S, MvPolynomial.eval (Fin.append x z)
        (MvPolynomial.monomial s (ψ.coeff s))) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact left (fun _ => 0)
    | @insert s S h ih =>
      obtain ⟨g,f,T,ht⟩ := mono s (hS (Finset.mem_insert_self _ _))
      obtain ⟨g',f',T',ht'⟩ := ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
      refine ⟨g+g',f+f',T+T',?_⟩
      intro x z
      dsimp only at ht ht' ⊢
      rw [Finset.sum_insert h,ht,ht',LinearMap.add_apply,dotV_add_left,Pi.add_apply,Pi.add_apply]
      ring
  have h := sums ψ.support (Finset.Subset.refl _)
  simp_rw [← map_sum, ← MvPolynomial.as_sum] at h
  exact h

/-- Exact additive quadruple density of Φ : D → VSpace p m. -/
def exactQuadCount {p n m : ℕ} (D : Finset (VSpace p n)) (Φ : VSpace p n → VSpace p m) : ℕ :=
  if h : NeZero p then
    letI := h
    (Finset.univ.filter (fun xab : VSpace p n × VSpace p n × VSpace p n =>
      let x := xab.1; let a := xab.2.1; let b := xab.2.2
      x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
      Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b))).card
  else
    ((D ×ˢ D ×ˢ D).filter (fun xyz =>
      xyz.2.1 + xyz.2.2 - xyz.1 ∈ D ∧
      Φ xyz.1 + Φ (xyz.2.1 + xyz.2.2 - xyz.1) = Φ xyz.2.1 + Φ xyz.2.2)).card

lemma exactQuadCount_eq {p n m : ℕ} [NeZero p] (D : Finset (VSpace p n))
    (Φ : VSpace p n → VSpace p m) : exactQuadCount D Φ =
  (Finset.univ.filter (fun xab : VSpace p n × VSpace p n × VSpace p n =>
    let x := xab.1; let a := xab.2.1; let b := xab.2.2
    x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
    Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b))).card := by
  simp only [exactQuadCount,dite_eq_left (inferInstance : NeZero p)]

def exactQuadDensity {p n m : ℕ} (D : Finset (VSpace p n)) (Φ : VSpace p n → VSpace p m) : ℝ :=
  (exactQuadCount D Φ : ℝ) / ((p : ℝ) ^ n) ^ 3

/-- Helper: 3rd multiplicative derivative used in HQuadHyp. -/
def deriv3 {p d : ℕ} (F : VSpace p d → ℂ) (h : Fin 3 → VSpace p d) (x : VSpace p d) : ℂ :=
  (List.ofFn h).foldr (fun u g y => g y * star (g (y + u))) F x

lemma deriv3_expand {p d : ℕ} (F : VSpace p d → ℂ) (h : Fin 3 → VSpace p d) (x : VSpace p d) :
    deriv3 F h x =
      (F x * star (F (x + h 2)) * star (F (x + h 1) * star (F (x + h 1 + h 2)))) *
      star (F (x + h 0) * star (F (x + h 0 + h 2)) *
        star (F (x + h 0 + h 1) * star (F (x + h 0 + h 1 + h 2)))) := by
  simp [deriv3, List.ofFn_succ, add_assoc]

set_option maxHeartbeats 2200000 in
/-- Exact U^3 identity for F(x, z) = 1_D(x) e_p(⟨Φ(x), z⟩) in terms of parallelogram fiber counts. -/
lemma u3_identity_lift {p n m : ℕ} [Fact p.Prime]
    (D : Finset (VSpace p n)) (Φ : VSpace p n → VSpace p m) :
    let F : VSpace p (n + m) → ℂ := fun xz =>
      let x : VSpace p n := fun i => xz (Fin.castAdd m i)
      let z : VSpace p m := fun j => xz (Fin.natAdd n j)
      if x ∈ D then eChar p (dotV (Φ x) z) else 0
    let wCount : VSpace p n → VSpace p n → VSpace p m → VSpace p m → ℕ := fun a b v w =>
      (Finset.univ.filter (fun x : VSpace p n =>
        x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
        Φ (x + a) - Φ x = v ∧ Φ (x + b) - Φ x = w ∧
        Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b))).card
    ((((p : ℂ) ^ (n + m)) ^ 4)⁻¹ *
      ∑ xz : VSpace p (n + m), ∑ h : Fin 3 → VSpace p (n + m), deriv3 F h xz).re =
      (((p : ℝ) ^ n) ^ 4)⁻¹ *
        ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m,
          (wCount a b v w : ℝ) ^ 2 := by
  intro F wCount
  -- Express U^3^8 = E_{a,b,u,u'} |E_{x,z} Δ_{(a,u)} Δ_{(b,u')} F(x,z)|^2
  have hcard_n : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hcard_m : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  -- Equivalence VSpace p (n + m) ≃ VSpace p n × VSpace p m
  let eqv : VSpace p (n + m) ≃ VSpace p n × VSpace p m :=
    { toFun := fun xz => (fun i => xz (Fin.castAdd m i), fun j => xz (Fin.natAdd n j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun xz => by
        ext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k
      right_inv := fun ⟨x, z⟩ => by ext i <;> simp }
  have hF_app : ∀ (x : VSpace p n) (z : VSpace p m),
      F (Fin.append x z) = if x ∈ D then eChar p (dotV (Φ x) z) else 0 := by
    intro x z; simp [F]
  -- Define inner 2nd-derivative sum S(a, b, u, u') = ∑_{x, z} Δ_{(a,u)} Δ_{(b,u')} F(x, z)
  let G2 : VSpace p n → VSpace p n → VSpace p m → VSpace p m → VSpace p n → VSpace p m → ℂ :=
    fun a b u u' x z =>
      F (Fin.append x z) * star (F (Fin.append (x + b) (z + u'))) *
      star (F (Fin.append (x + a) (z + u)) * star (F (Fin.append (x + a + b) (z + u + u'))))
  -- First sum over h 0 = (c, w0) and x, z collapses to ∑_{a,b,u,u'} |∑_{x,z} G2 a b u u' x z|^2
  have hsum_step1 :
      ∑ xz : VSpace p (n + m), ∑ h : Fin 3 → VSpace p (n + m), deriv3 F h xz =
      ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ u : VSpace p m, ∑ u' : VSpace p m,
        ((∑ x : VSpace p n, ∑ z : VSpace p m, G2 a b u u' x z) *
         star (∑ x : VSpace p n, ∑ z : VSpace p m, G2 a b u u' x z)) := by
    -- Reindex (xz, h 0, h 1, h 2) via h 1 = (a, u), h 2 = (b, u'), xz = (x, z), xz + h 0 = (x', z')
    let eqv3 : (Fin 3 → VSpace p (n + m)) ≃
        VSpace p (n + m) × VSpace p (n + m) × VSpace p (n + m) :=
      { toFun := fun h => (h 0, h 1, h 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun h => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hrew : ∑ xz : VSpace p (n + m), ∑ h : Fin 3 → VSpace p (n + m), deriv3 F h xz =
        ∑ h1 : VSpace p (n + m), ∑ h2 : VSpace p (n + m),
          (∑ xz : VSpace p (n + m),
            (F xz * star (F (xz + h2)) * star (F (xz + h1) * star (F (xz + h1 + h2))))) *
          star (∑ xz' : VSpace p (n + m),
            (F xz' * star (F (xz' + h2)) * star (F (xz' + h1) * star (F (xz' + h1 + h2))))) := by
      simp_rw [deriv3_expand]
      have h1 : ∀ xz : VSpace p (n + m),
          ∑ h : Fin 3 → VSpace p (n + m),
            (F xz * star (F (xz + h 2)) * star (F (xz + h 1) * star (F (xz + h 1 + h 2)))) *
            star (F (xz + h 0) * star (F (xz + h 0 + h 2)) *
              star (F (xz + h 0 + h 1) * star (F (xz + h 0 + h 1 + h 2)))) =
          ∑ h0 : VSpace p (n + m), ∑ h1 : VSpace p (n + m), ∑ h2 : VSpace p (n + m),
            (F xz * star (F (xz + h2)) * star (F (xz + h1) * star (F (xz + h1 + h2)))) *
            star (F (xz + h0) * star (F (xz + h0 + h2)) *
              star (F (xz + h0 + h1) * star (F (xz + h0 + h1 + h2)))) := by
        intro xz
        rw [← Equiv.sum_comp eqv3.symm]
        simp only [Fintype.sum_prod_type]
        rfl

      simp_rw [h1]
      rw [Finset.sum_comm]
      have hswap2 : ∀ h0 : VSpace p (n + m),
          ∑ xz : VSpace p (n + m), ∑ h1 : VSpace p (n + m), ∑ h2 : VSpace p (n + m),
            (F xz * star (F (xz + h2)) * star (F (xz + h1) * star (F (xz + h1 + h2)))) *
            star (F (xz + h0) * star (F (xz + h0 + h2)) *
              star (F (xz + h0 + h1) * star (F (xz + h0 + h1 + h2)))) =
          ∑ h1 : VSpace p (n + m), ∑ h2 : VSpace p (n + m), ∑ xz : VSpace p (n + m),
            (F xz * star (F (xz + h2)) * star (F (xz + h1) * star (F (xz + h1 + h2)))) *
            star (F (xz + h0) * star (F (xz + h0 + h2)) *
              star (F (xz + h0 + h1) * star (F (xz + h0 + h1 + h2)))) := by
        intro h0
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun h1 _ => Finset.sum_comm)
      simp_rw [hswap2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h1 _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h2 _ => ?_)
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun xz _ => ?_)
      rw [star_sum, Finset.mul_sum]
      exact (Equiv.sum_comp (Equiv.addLeft xz) (fun y =>
        (F xz * star (F (xz + h2)) * star (F (xz + h1) * star (F (xz + h1 + h2)))) *
        star (F y * star (F (y + h2)) * star (F (y + h1) * star (F (y + h1 + h2))))))
    rw [hrew]
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    have hsplit_h2 : ∀ (a : VSpace p n) (u : VSpace p m),
        ∑ h2 : VSpace p (n + m),
          (∑ xz : VSpace p (n + m),
            (F xz * star (F (xz + h2)) * star (F (xz + Fin.append a u) * star (F (xz + Fin.append a u + h2))))) *
          star (∑ xz' : VSpace p (n + m),
            (F xz' * star (F (xz' + h2)) * star (F (xz' + Fin.append a u) * star (F (xz' + Fin.append a u + h2))))) =
        ∑ b : VSpace p n, ∑ u' : VSpace p m,
          ((∑ x : VSpace p n, ∑ z : VSpace p m, G2 a b u u' x z) *
           star (∑ x : VSpace p n, ∑ z : VSpace p m, G2 a b u u' x z)) := by
      intro a u
      rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun u' _ => ?_))
      have happ_add : ∀ (x₁ x₂ : VSpace p n) (z₁ z₂ : VSpace p m),
          Fin.append x₁ z₁ + Fin.append x₂ z₂ = Fin.append (x₁ + x₂) (z₁ + z₂) := by
        intro x₁ x₂ z₁ z₂; ext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k
      have hinner : ∑ xz : VSpace p (n + m),
          (F xz * star (F (xz + Fin.append b u')) *
            star (F (xz + Fin.append a u) * star (F (xz + Fin.append a u + Fin.append b u')))) =
          ∑ x : VSpace p n, ∑ z : VSpace p m, G2 a b u u' x z := by
        rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
        simp only [eqv, Equiv.coe_fn_symm_mk, G2, happ_add]
      simp only [eqv, Equiv.coe_fn_symm_mk, hinner]
    simp only [eqv, Equiv.coe_fn_symm_mk, hsplit_h2]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]

  -- Evaluate ∑_z G2 a b u u' x z using character orthogonality on z
  have hsum_z' : ∀ (a b : VSpace p n) (u u' : VSpace p m),
      ∑ x : VSpace p n, ∑ z : VSpace p m, G2 a b u u' x z =
      (p : ℂ) ^ m * ∑ v : VSpace p m, ∑ w : VSpace p m,
        (wCount a b v w : ℂ) * eChar p (dotV w u + dotV v u') := by
    intro a b u u'
    have hinner_x : ∀ x : VSpace p n,
        ∑ z : VSpace p m, G2 a b u u' x z =
        if x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
           Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b)
        then (p : ℂ) ^ m * eChar p (dotV (Φ (x + b) - Φ x) u + dotV (Φ (x + a) - Φ x) u')
        else 0 := by
      intro x
      by_cases hD : x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D
      · rcases hD with ⟨h0, ha, hb, hab⟩
        have hG : ∀ z : VSpace p m,
            G2 a b u u' x z =
            eChar p (dotV z (Φ x + Φ (x + a + b) - Φ (x + a) - Φ (x + b))) *
            eChar p (dotV (Φ (x + a + b) - Φ (x + a)) u + dotV (Φ (x + a + b) - Φ (x + b)) u') := by
          intro z
          simp only [G2, hF_app, h0, ha, hb, hab, ↓reduceIte, star_mul', star_star,
            ← eChar_neg, ← eChar_add]
          congr 1
          rw [dotV_comm z]
          simp only [dotV_add_right,dotV_sub_left,dotV_add_left]

          ring
        simp_rw [hG, ← Finset.sum_mul, sum_eChar_dotV]
        have hiff : Φ x + Φ (x + a + b) - Φ (x + a) - Φ (x + b) = 0 ↔
            Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b) := by
          rw [sub_sub, sub_eq_zero]
        by_cases hq : Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b)
        · rw [ite_eq_left (hiff.mpr hq), ite_eq_left ⟨h0, ha, hb, hab, hq⟩]
          congr 2
          have hd1 : Φ (x + a + b) - Φ (x + a) = Φ (x + b) - Φ x := by
            rw [sub_eq_sub_iff_add_eq_add]; linear_combination hq
          have hd2 : Φ (x + a + b) - Φ (x + b) = Φ (x + a) - Φ x := by
            rw [sub_eq_sub_iff_add_eq_add]; linear_combination hq
          rw [hd1, hd2]
        · rw [ite_eq_right (mt hiff.mp hq), zero_mul, ite_eq_right (fun h => hq h.2.2.2.2)]
      · have h0 : ∀ z : VSpace p m, G2 a b u u' x z = 0 := by
          intro z
          by_cases hx : x ∈ D
          · by_cases hxa : x + a ∈ D
            · by_cases hxb : x + b ∈ D
              · have hxab : x + a + b ∉ D := fun h => hD ⟨hx, hxa, hxb, h⟩
                simp [G2, hF_app, hxab]
              · simp [G2, hF_app, hxb]
            · simp [G2, hF_app, hxa]
          · simp [G2, hF_app, hx]
        simp_rw [h0, Finset.sum_const_zero]
        rw [ite_eq_right (fun h => hD ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]
    simp_rw [hinner_x, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x : VSpace p n => (Φ (x + a) - Φ x, Φ (x + b) - Φ x))
      (t := (Finset.univ : Finset (VSpace p m × VSpace p m))) (fun _ _ => Finset.mem_univ _),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
    have hfilt : (Finset.univ.filter (fun x : VSpace p n =>
        x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
        Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b))).filter
        (fun x => (Φ (x + a) - Φ x, Φ (x + b) - Φ x) = (v, w)) =
        Finset.univ.filter (fun x : VSpace p n =>
          x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
          Φ (x + a) - Φ x = v ∧ Φ (x + b) - Φ x = w ∧
          Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b)) := by
      ext x; simp [and_assoc, and_left_comm, and_comm]
    rw [hfilt]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : VSpace p n =>
        x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
        Φ (x + a) - Φ x = v ∧ Φ (x + b) - Φ x = w ∧
        Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b)),
        eChar p (dotV (Φ (x + b) - Φ x) u + dotV (Φ (x + a) - Φ x) u') =
        eChar p (dotV w u + dotV v u') := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx.2.2.2.2.1, hx.2.2.2.2.2.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Now sum over u, u' using orthogonality of eChar
  have hsum_uu' : ∀ a b : VSpace p n,
      ∑ u : VSpace p m, ∑ u' : VSpace p m,
        ((∑ x : VSpace p n, ∑ z : VSpace p m, G2 a b u u' x z) *
         star (∑ x : VSpace p n, ∑ z : VSpace p m, G2 a b u u' x z)) =
      ((p : ℂ) ^ m) ^ 4 * ∑ v : VSpace p m, ∑ w : VSpace p m, ((wCount a b v w : ℂ) ^ 2) := by
    intro a b
    simp only [hsum_z', star_mul', star_pow, star_natCast]
    have hpull : ∀ u u' : VSpace p m,
        ((p : ℂ) ^ m * ∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℂ) * eChar p (dotV w u + dotV v u')) *
        ((p : ℂ) ^ m * star (∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℂ) * eChar p (dotV w u + dotV v u'))) =
        ((p : ℂ) ^ m) ^ 2 *
          ∑ v₁ : VSpace p m, ∑ w₁ : VSpace p m, ∑ v₂ : VSpace p m, ∑ w₂ : VSpace p m,
            (wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₂ : ℂ) *
            eChar p (dotV u (w₁ - w₂)) * eChar p (dotV u' (v₁ - v₂)) := by
      intro u u'
      simp only [star_sum, star_mul', star_natCast, ← eChar_neg]

      calc _ = ((p : ℂ) ^ m) ^ 2 *
            ((∑ v₁ : VSpace p m, ∑ w₁ : VSpace p m, (wCount a b v₁ w₁ : ℂ) * eChar p (dotV w₁ u + dotV v₁ u')) *
             (∑ v₂ : VSpace p m, ∑ w₂ : VSpace p m, (wCount a b v₂ w₂ : ℂ) * eChar p (-(dotV w₂ u + dotV v₂ u')))) := by ring
        _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun v₁ _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun w₁ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v₂ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w₂ _ => ?_)
          calc ((wCount a b v₁ w₁ : ℂ) * eChar p (dotV w₁ u + dotV v₁ u')) *
                ((wCount a b v₂ w₂ : ℂ) * eChar p (-(dotV w₂ u + dotV v₂ u')))
              = (wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₂ : ℂ) *
                (eChar p (dotV w₁ u + dotV v₁ u') * eChar p (-(dotV w₂ u + dotV v₂ u'))) := by ring
            _ = (wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₂ : ℂ) *
                eChar p (dotV u (w₁ - w₂) + dotV u' (v₁ - v₂)) := by
              rw [← eChar_add, dotV_comm u, dotV_comm u', dotV_sub_left, dotV_sub_left]
              congr 2; ring
            _ = _ := by rw [eChar_add]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    -- Swap sums to evaluate ∑ u and ∑ u' inside
    have hswap_u :
        ∑ u : VSpace p m, ∑ u' : VSpace p m,
          ∑ v₁ : VSpace p m, ∑ w₁ : VSpace p m, ∑ v₂ : VSpace p m, ∑ w₂ : VSpace p m,
            (wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₂ : ℂ) *
            eChar p (dotV u (w₁ - w₂)) * eChar p (dotV u' (v₁ - v₂)) =
        ((p : ℂ) ^ m) ^ 2 * ∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℂ) ^ 2 := by
      -- Pull ∑ v₁, ∑ w₁, ∑ v₂, ∑ w₂ outside ∑ u, ∑ u'
      rw [Finset.sum_comm]
      have h1 : ∀ u' : VSpace p m,
          ∑ u : VSpace p m, ∑ v₁ : VSpace p m, ∑ w₁ : VSpace p m, ∑ v₂ : VSpace p m, ∑ w₂ : VSpace p m,
            (wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₂ : ℂ) *
            eChar p (dotV u (w₁ - w₂)) * eChar p (dotV u' (v₁ - v₂)) =
          ∑ v₁ : VSpace p m, ∑ w₁ : VSpace p m, ∑ v₂ : VSpace p m,
            (p : ℂ) ^ m * ((wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₁ : ℂ) * eChar p (dotV u' (v₁ - v₂))) := by
        intro u'
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v₁ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w₁ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v₂ _ => ?_)
        rw [Finset.sum_comm]
        have hdiag : ∀ w₂ : VSpace p m,
            ∑ u : VSpace p m,
              (wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₂ : ℂ) *
              eChar p (dotV u (w₁ - w₂)) * eChar p (dotV u' (v₁ - v₂)) =
            if w₁ = w₂ then (p : ℂ) ^ m * ((wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₁ : ℂ) * eChar p (dotV u' (v₁ - v₂)))
            else 0 := by
          intro w₂
          have hfac : ∀ u : VSpace p m,
              (wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₂ : ℂ) *
              eChar p (dotV u (w₁ - w₂)) * eChar p (dotV u' (v₁ - v₂)) =
              eChar p (dotV u (w₁ - w₂)) *
              ((wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₂ : ℂ) * eChar p (dotV u' (v₁ - v₂))) := by
            intro u; ring
          simp_rw [hfac, ← Finset.sum_mul, sum_eChar_dotV]
          by_cases hw : w₁ = w₂
          · subst hw; simp
          · simp [hw, sub_ne_zero.mpr hw]
        simp_rw [hdiag]
        simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ v₁ : VSpace p m,
          ∑ u' : VSpace p m, ∑ w₁ : VSpace p m, ∑ v₂ : VSpace p m,
            (p : ℂ) ^ m * ((wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₁ : ℂ) * eChar p (dotV u' (v₁ - v₂))) =
          ((p : ℂ) ^ m) ^ 2 * ∑ w₁ : VSpace p m, (wCount a b v₁ w₁ : ℂ) ^ 2 := by
        intro v₁
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w₁ _ => ?_)
        rw [Finset.sum_comm]
        have hdiag : ∀ v₂ : VSpace p m,
            ∑ u' : VSpace p m,
              (p : ℂ) ^ m * ((wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₁ : ℂ) * eChar p (dotV u' (v₁ - v₂))) =
            if v₁ = v₂ then ((p : ℂ) ^ m) ^ 2 * (wCount a b v₁ w₁ : ℂ) ^ 2 else 0 := by
          intro v₂
          have hfac : ∀ u' : VSpace p m,
              (p : ℂ) ^ m * ((wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₁ : ℂ) * eChar p (dotV u' (v₁ - v₂))) =
              eChar p (dotV u' (v₁ - v₂)) * ((p : ℂ) ^ m * ((wCount a b v₁ w₁ : ℂ) * (wCount a b v₂ w₁ : ℂ))) := by
            intro u'; ring
          simp_rw [hfac, ← Finset.sum_mul, sum_eChar_dotV]
          by_cases hv : v₁ = v₂
          · subst hv; simp; ring
          · simp [hv, sub_ne_zero.mpr hv]
        simp_rw [hdiag]
        simp
      simp_rw [h2, ← Finset.mul_sum]
    rw [hswap_u]
    ring
  rw [hsum_step1]
  simp_rw [hsum_uu', ← Finset.mul_sum]
  have hpow_split : ((p : ℂ) ^ (n + m)) ^ 4 = ((p : ℂ) ^ n) ^ 4 * ((p : ℂ) ^ m) ^ 4 := by
    rw [pow_add, mul_pow]
  rw [hpow_split, mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 4 hcard_m)]
  have hreal : (((p : ℂ) ^ n) ^ 4)⁻¹ *
      ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℂ) ^ 2 =
      ((((((p : ℝ) ^ n) ^ 4)⁻¹ *
        ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.ofReal_re]

set_option maxHeartbeats 2200000 in
/-- Two Cauchy-Schwarz steps: ∑_{a,b,v,w} w_{a,b}(v,w)^2 / N^4 ≥ ζ^4 / 64. -/
lemma cauchy_schwarz_u3_lower {p n m : ℕ} [Fact p.Prime]
    (D : Finset (VSpace p n)) (Φ : VSpace p n → VSpace p m)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ : ζ ≤ exactQuadDensity D Φ) :
    let wCount : VSpace p n → VSpace p n → VSpace p m → VSpace p m → ℕ := fun a b v w =>
      (Finset.univ.filter (fun x : VSpace p n =>
        x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
        Φ (x + a) - Φ x = v ∧ Φ (x + b) - Φ x = w ∧
        Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b))).card
    ζ ^ 4 / 64 ≤ (((p : ℝ) ^ n) ^ 4)⁻¹ *
      ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m,
        (wCount a b v w : ℝ) ^ 2 := by
  intro wCount
  set N : ℝ := (p : ℝ) ^ n
  have hN : 0 < N := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  let μEdge : VSpace p n → VSpace p m → ℕ := fun a v =>
    (Finset.univ.filter (fun x : VSpace p n => x ∈ D ∧ x + a ∈ D ∧ Φ (x + a) - Φ x = v)).card
  have hμ_sum : ∀ a : VSpace p n, ∑ v : VSpace p m, (μEdge a v : ℝ) ≤ N := by
    intro a
    have hcard : ∑ v : VSpace p m, μEdge a v = (Finset.univ.filter (fun x : VSpace p n => x ∈ D ∧ x + a ∈ D)).card := by
      unfold μEdge
      conv_rhs => rw [ Finset.card_eq_sum_card_fiberwise (f := fun x => Φ (x + a) - Φ x)
                      (t := (Finset.univ : Finset (VSpace p m))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      congr 1; ext x; simp [and_assoc]
    have hle : (Finset.univ.filter (fun x : VSpace p n => x ∈ D ∧ x + a ∈ D)).card ≤ Fintype.card (VSpace p n) :=
      Finset.card_filter_le _ _
    have hcN : (Fintype.card (VSpace p n) : ℝ) = N := by simp [N, VSpace, ZMod.card]
    rw [← Nat.cast_sum, hcard, ← hcN]
    exact_mod_cast hle
  -- Bound ∑_b wCount a b v w ≤ (μEdge a v)^2
  have hw_edge1 : ∀ (a : VSpace p n) (v : VSpace p m),
      ∑ b : VSpace p n, ∑ w : VSpace p m, wCount a b v w ≤ μEdge a v * μEdge a v := by
    intro a v
    set E := Finset.univ.filter (fun x : VSpace p n => x ∈ D ∧ x + a ∈ D ∧ Φ (x + a) - Φ x = v)
    have hsum_w : ∀ b : VSpace p n, ∑ w : VSpace p m, wCount a b v w ≤
        (Finset.univ.filter (fun x : VSpace p n => x ∈ E ∧ x + b ∈ E)).card := by
      intro b
      let E' := Finset.univ.filter (fun x : VSpace p n =>
          x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
          Φ (x + a) - Φ x = v ∧ Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b))
      apply le_trans (b := E'.card)
      · rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Φ (x + b) - Φ x)
          (t := (Finset.univ : Finset (VSpace p m))) (fun _ _ => Finset.mem_univ _)]
        refine le_of_eq (Finset.sum_congr rfl (fun w _ => ?_))
        unfold wCount E'
        congr 1; ext x; simp [and_assoc, and_left_comm, and_comm]
      · refine Finset.card_le_card (fun x hx => ?_)
        simp only [E', Finset.mem_filter, Finset.mem_univ, true_and, E] at hx ⊢
        obtain ⟨hx, ha, hb, hab, hv, hq⟩ := hx
        refine ⟨⟨hx, ha, hv⟩, hb, by rwa [add_right_comm], ?_⟩
        rw [add_right_comm, ← hv, sub_eq_sub_iff_add_eq_add, add_comm _ (Φ x), hq]

    calc ∑ b : VSpace p n, ∑ w : VSpace p m, wCount a b v w
        ≤ ∑ b : VSpace p n, (Finset.univ.filter (fun x : VSpace p n => x ∈ E ∧ x + b ∈ E)).card :=
          Finset.sum_le_sum (fun b _ => hsum_w b)
      _ = E.card * E.card := by

          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          have hinner : ∀ x : VSpace p n,
              ∑ b : VSpace p n, (if x ∈ E ∧ x + b ∈ E then 1 else 0) =
              if x ∈ E then E.card else 0 := by
            intro x
            by_cases hx : x ∈ E
            · simp only [hx, true_and, ↓reduceIte]
              exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∈ E then (1 : ℕ) else 0)).trans
                (by simp)

            · simp [hx]
          simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  -- Symmetric bound for second edge: ∑_a ∑_v wCount a b v w ≤ (μEdge b w)^2
  have hw_edge2 : ∀ (b : VSpace p n) (w : VSpace p m),
      ∑ a : VSpace p n, ∑ v : VSpace p m, wCount a b v w ≤ μEdge b w * μEdge b w := by
    intro b w
    have hsym : ∀ a : VSpace p n × VSpace p m, wCount a.1 b a.2 w = wCount b a.1 w a.2 := by
      rintro ⟨a, v⟩
      unfold wCount
      congr 1; ext x
      simp [add_right_comm x b a, add_comm (Φ (x + b)) (Φ (x + a)), and_assoc, and_left_comm, and_comm]

    have h1 := hw_edge1 b w
    have heq : ∑ a : VSpace p n, ∑ v : VSpace p m, wCount a b v w =
        ∑ a : VSpace p n, ∑ v : VSpace p m, wCount b a w v :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun v _ => hsym (a, v)))
    rw [heq]; exact h1
  -- Heavy frequency sets H1(a) = {v | μEdge a v ≥ ζ N / 4}, |H1(a)| ≤ 4 / ζ
  let H1 : VSpace p n → Finset (VSpace p m) := fun a =>
    Finset.univ.filter (fun v : VSpace p m => ζ * N / 4 ≤ (μEdge a v : ℝ))
  have hH1_card : ∀ a : VSpace p n, (H1 a).card ≤ 4 / ζ := by
    intro a
    have h1 : (H1 a).card * (ζ * N / 4) ≤ ∑ v ∈ H1 a, (μEdge a v : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
    have h2 : ∑ v ∈ H1 a, (μEdge a v : ℝ) ≤ N :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)).trans (hμ_sum a)
    have h3 : (H1 a).card * (ζ * N / 4) ≤ N := h1.trans h2
    have hpos : 0 < ζ * N / 4 := by positivity
    rw [le_div_iff₀ hζ0]
    apply (mul_le_mul_iff_left₀ hN).mp
    linarith only [h3]
  -- Total sum of wCount equals exactQuadCount ≥ ζ N^3
  have htot : ζ * N ^ 3 ≤ ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m,
      (wCount a b v w : ℝ) := by
    have hcnt : exactQuadCount D Φ =
        ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m, wCount a b v w := by
      rw [exactQuadCount_eq]
      simp only [Finset.card_filter, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hswap : ∀ a : VSpace p n,
          ∑ x : VSpace p n, ∑ b : VSpace p n,
            (if x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
                Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b) then 1 else 0) =
          ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m, wCount a b v w := by
        intro a
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← Finset.card_filter]
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun x => (Φ (x + a) - Φ x, Φ (x + b) - Φ x))
          (t := (Finset.univ : Finset (VSpace p m × VSpace p m))) (fun _ _ => Finset.mem_univ _),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
        unfold wCount; congr 1; ext x; simp [and_assoc, and_left_comm, and_comm]
      simp_rw [hswap]
    have hmul : ζ * N ^ 3 ≤ (exactQuadCount D Φ : ℝ) := by
      unfold exactQuadDensity at hζ
      rwa [le_div_iff₀ (pow_pos hN 3)] at hζ
    rw [hcnt] at hmul
    exact_mod_cast hmul
  -- Contribution of light v ∉ H1 a is at most (ζ/4) N^3
  have hlight1 : ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v ∈ (H1 a)ᶜ, ∑ w : VSpace p m,
      (wCount a b v w : ℝ) ≤ (ζ / 4) * N ^ 3 := by
    calc ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v ∈ (H1 a)ᶜ, ∑ w : VSpace p m, (wCount a b v w : ℝ)
        = ∑ a : VSpace p n, ∑ v ∈ (H1 a)ᶜ, ∑ b : VSpace p n, ∑ w : VSpace p m, (wCount a b v w : ℝ) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ ≤ ∑ a : VSpace p n, ∑ v ∈ (H1 a)ᶜ, ((μEdge a v : ℝ) * (μEdge a v : ℝ)) := by
          refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun v _ => ?_))
          exact_mod_cast hw_edge1 a v
      _ ≤ ∑ a : VSpace p n, ∑ v ∈ (H1 a)ᶜ, ((ζ * N / 4) * (μEdge a v : ℝ)) := by
          refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun v hv => ?_))
          have hlt : (μEdge a v : ℝ) < ζ * N / 4 := by
            simp only [H1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
            exact hv
          exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
      _ ≤ ∑ a : VSpace p n, (ζ * N / 4) * N := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.cast_nonneg _)).trans (hμ_sum a)
      _ = (ζ / 4) * N ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
          have : ((p ^ n : ℕ) : ℝ) = N := by simp [N]
          rw [this]; ring
  -- Symmetric bound for light w ∉ H1 b
  have hlight2 : ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w ∈ (H1 b)ᶜ,
      (wCount a b v w : ℝ) ≤ (ζ / 4) * N ^ 3 := by
    calc ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w ∈ (H1 b)ᶜ, (wCount a b v w : ℝ)
        = ∑ b : VSpace p n, ∑ w ∈ (H1 b)ᶜ, ∑ a : VSpace p n, ∑ v : VSpace p m, (wCount a b v w : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

      _ ≤ (ζ / 4) * N ^ 3 := by
          -- Bound each inner sum by (μEdge b w)^2
          calc ∑ b : VSpace p n, ∑ w ∈ (H1 b)ᶜ, ∑ a : VSpace p n, ∑ v : VSpace p m, (wCount a b v w : ℝ)
              ≤ ∑ b : VSpace p n, ∑ w ∈ (H1 b)ᶜ, ((μEdge b w : ℝ) * (μEdge b w : ℝ)) := by
                refine Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun w _ => ?_))
                exact_mod_cast hw_edge2 b w
            _ ≤ ∑ b : VSpace p n, ∑ w ∈ (H1 b)ᶜ, ((ζ * N / 4) * (μEdge b w : ℝ)) := by
                refine Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun w hw => ?_))
                have hlt : (μEdge b w : ℝ) < ζ * N / 4 := by
                  simp only [H1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw
                  exact hw
                exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
            _ ≤ ∑ b : VSpace p n, (ζ * N / 4) * N := by
                refine Finset.sum_le_sum (fun b _ => ?_)
                rw [← Finset.mul_sum]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Nat.cast_nonneg _)).trans (hμ_sum b)
            _ = (ζ / 4) * N ^ 3 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
                have : ((p ^ n : ℕ) : ℝ) = N := by simp [N]
                rw [this]; ring
  -- Heavy mass on H1(a) × H1(b) is at least (ζ/2) N^3
  have hheavy : (ζ / 2) * N ^ 3 ≤
      ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v ∈ H1 a, ∑ w ∈ H1 b, (wCount a b v w : ℝ) := by
    have hsplit : ∀ a b : VSpace p n,
        ∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℝ) ≤
        (∑ v ∈ H1 a, ∑ w ∈ H1 b, (wCount a b v w : ℝ)) +
        (∑ v ∈ (H1 a)ᶜ, ∑ w : VSpace p m, (wCount a b v w : ℝ)) +
        (∑ v : VSpace p m, ∑ w ∈ (H1 b)ᶜ, (wCount a b v w : ℝ)) := by
      intro a b
      rw [← Finset.sum_add_sum_compl (H1 a)]
      have hinner : ∑ v ∈ H1 a, ∑ w : VSpace p m, (wCount a b v w : ℝ) ≤
          (∑ v ∈ H1 a, ∑ w ∈ H1 b, (wCount a b v w : ℝ)) +
          (∑ v : VSpace p m, ∑ w ∈ (H1 b)ᶜ, (wCount a b v w : ℝ)) := by
        have h1 : ∀ v ∈ H1 a, ∑ w : VSpace p m, (wCount a b v w : ℝ) =
            (∑ w ∈ H1 b, (wCount a b v w : ℝ)) + ∑ w ∈ (H1 b)ᶜ, (wCount a b v w : ℝ) :=
          fun v _ => (Finset.sum_add_sum_compl (H1 b) _).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        refine add_le_add le_rfl ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      linarith
    have hsum_all := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hsplit a b))
    simp_rw [Finset.sum_add_distrib] at hsum_all
    linarith
  -- Cauchy-Schwarz over S = ∑_{a,b} (H1 a ×ˢ H1 b), |S| ≤ N^2 * (4/ζ)^2
  let heavyPairs : Finset ((VSpace p n × VSpace p n) × (VSpace p m × VSpace p m)) :=
    Finset.univ.filter (fun abvw => abvw.2.1 ∈ H1 abvw.1.1 ∧ abvw.2.2 ∈ H1 abvw.1.2)
  have hcard_heavy : (heavyPairs.card : ℝ) ≤ N ^ 2 * (4 / ζ) ^ 2 := by
    have hcard_eq : (heavyPairs.card : ℝ) =
        ∑ a : VSpace p n, ∑ b : VSpace p n, ((H1 a).card : ℝ) * ((H1 b).card : ℝ) := by
      have hnat : heavyPairs.card = ∑ a : VSpace p n, ∑ b : VSpace p n, (H1 a).card * (H1 b).card := by
        simp only [heavyPairs, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))

        have hprod : ∑ v : VSpace p m, ∑ w : VSpace p m, (if v ∈ H1 a ∧ w ∈ H1 b then (1 : ℕ) else 0) =
            (H1 a).card * (H1 b).card := by
          have h1 : ∀ v : VSpace p m,
              ∑ w : VSpace p m, (if v ∈ H1 a ∧ w ∈ H1 b then (1 : ℕ) else 0) =
              if v ∈ H1 a then (H1 b).card else 0 := by
            intro v
            by_cases hv : v ∈ H1 a
            · simp [hv]
            · simp [hv]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
        exact hprod
      exact_mod_cast hnat
    rw [hcard_eq]
    calc ∑ a : VSpace p n, ∑ b : VSpace p n, ((H1 a).card : ℝ) * ((H1 b).card : ℝ)
        ≤ ∑ a : VSpace p n, ∑ b : VSpace p n, (4 / ζ) * (4 / ζ) := by
          refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
          exact mul_le_mul (hH1_card a) (hH1_card b) (Nat.cast_nonneg _) (by positivity)
      _ = N ^ 2 * (4 / ζ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
          have : ((p ^ n : ℕ) : ℝ) = N := by simp [N]
          rw [this]; ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := heavyPairs)
    (f := fun abvw => (wCount abvw.1.1 abvw.1.2 abvw.2.1 abvw.2.2 : ℝ))
  have hsum_heavy : ∑ abvw ∈ heavyPairs, (wCount abvw.1.1 abvw.1.2 abvw.2.1 abvw.2.2 : ℝ) =
      ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v ∈ H1 a, ∑ w ∈ H1 b, (wCount a b v w : ℝ) := by
    simp only [heavyPairs, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))

    have h1 : ∀ v : VSpace p m,
        ∑ w : VSpace p m, (if v ∈ H1 a ∧ w ∈ H1 b then (wCount a b v w : ℝ) else 0) =
        if v ∈ H1 a then ∑ w ∈ H1 b, (wCount a b v w : ℝ) else 0 := by
      intro v
      by_cases hv : v ∈ H1 a
      · simp [hv, Finset.sum_ite_mem]
      · simp [hv]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_sq_le : ∑ abvw ∈ heavyPairs, (wCount abvw.1.1 abvw.1.2 abvw.2.1 abvw.2.2 : ℝ) ^ 2 ≤
      ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m,
        (wCount a b v w : ℝ) ^ 2 := by
    have hall : ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m,
        (wCount a b v w : ℝ) ^ 2 =
        ∑ abvw : (VSpace p n × VSpace p n) × (VSpace p m × VSpace p m),
          (wCount abvw.1.1 abvw.1.2 abvw.2.1 abvw.2.2 : ℝ) ^ 2 := by
      simp only [Fintype.sum_prod_type]

    rw [hall]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hsq : ((ζ / 2) * N ^ 3) ^ 2 ≤ (N ^ 2 * (4 / ζ) ^ 2) *
      (∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℝ) ^ 2) := by
    have h1 : ((ζ / 2) * N ^ 3) ^ 2 ≤
        (∑ abvw ∈ heavyPairs, (wCount abvw.1.1 abvw.1.2 abvw.2.1 abvw.2.2 : ℝ)) ^ 2 := by
      rw [hsum_heavy]
      exact pow_le_pow_left₀ (by positivity) hheavy 2
    have h2 : (heavyPairs.card : ℝ) * ∑ abvw ∈ heavyPairs, (wCount abvw.1.1 abvw.1.2 abvw.2.1 abvw.2.2 : ℝ) ^ 2 ≤
        (N ^ 2 * (4 / ζ) ^ 2) *
        (∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℝ) ^ 2) :=
      mul_le_mul hcard_heavy hsum_sq_le
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    exact (h1.trans hcs).trans h2
  have hpos_den : 0 < N ^ 4 := pow_pos hN 4
  rw [← mul_le_mul_iff_right₀ (show 0 < N ^ 4 * (N ^ 2 * (4 / ζ) ^ 2) by positivity)]
  have hsimp_lhs : N ^ 4 * (N ^ 2 * (4 / ζ) ^ 2) * (ζ ^ 4 / 64) = ((ζ / 2) * N ^ 3) ^ 2 := by
    field_simp [hζ0.ne']; ring
  have hsimp_rhs : N ^ 4 * (N ^ 2 * (4 / ζ) ^ 2) *
      ((N ^ 4)⁻¹ * ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℝ) ^ 2) =
      (N ^ 2 * (4 / ζ) ^ 2) *
      ∑ a : VSpace p n, ∑ b : VSpace p n, ∑ v : VSpace p m, ∑ w : VSpace p m, (wCount a b v w : ℝ) ^ 2 := by
    field_simp [hpos_den.ne']
  rw [hsimp_lhs, hsimp_rhs]
  exact hsq

set_option maxHeartbeats 2200000 in
/-- Main Theorem L01 (Eq. (A)): Single full-dimension hQuad call linearizes Φ on a dense subset. -/
theorem quad_lift_linearize {p n m : ℕ} [Fact p.Prime] {A c ζ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hQuad : HQuadHyp p A c)
    (D : Finset (VSpace p n)) (Φ : VSpace p n → VSpace p m)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (hζ : ζ ≤ exactQuadDensity D Φ) :
    ∃ (T : VSpace p n →ₗ[ZMod p] VSpace p m) (S : VSpace p m),
      c ^ 2 * (64 : ℝ) ^ (-(A / 4)) * ζ ^ A * (p : ℝ) ^ n ≤
        ((D.filter (fun x => Φ x = S + T x)).card : ℝ) := by
  -- The argument works for all real exponents and all positive c.
  have _bounds := And.intro hA hc1
  set N : ℝ := (p : ℝ) ^ n
  have hN : 0 < N := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  let F : VSpace p (n + m) → ℂ := fun xz =>
    let x : VSpace p n := fun i => xz (Fin.castAdd m i)
    let z : VSpace p m := fun j => xz (Fin.natAdd n j)
    if x ∈ D then eChar p (dotV (Φ x) z) else 0
  have hF_bdd : ∀ xz, ‖F xz‖ ≤ 1 := by
    intro xz; simp only [F]
    split_ifs
    · rw [eChar_norm]
    · simp
  let δ : ℝ := (ζ ^ 4 / 64) ^ ((1 : ℝ) / 8)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδ1 : δ ≤ 1 := by
    apply Real.rpow_le_one (by positivity)
    · have : ζ ^ 4 ≤ 1 := pow_le_one₀ hζ0.le hζ1
      linarith
    · norm_num
  have hδ8 : δ ^ (2 ^ (2 + 1) : ℕ) = ζ ^ 4 / 64 := by
    change ((ζ ^ 4 / 64) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = ζ ^ 4 / 64
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hu3 : δ ^ (2 ^ (2 + 1) : ℕ) ≤
      ((((p : ℂ) ^ (n + m)) ^ (2 + 2 : ℕ))⁻¹ *
        ∑ xz : VSpace p (n + m), ∑ h : Fin (2 + 1) → VSpace p (n + m), deriv3 F h xz).re := by
    rw [hδ8, u3_identity_lift D Φ]
    exact cauchy_schwarz_u3_lower D Φ hζ0 hζ
  obtain ⟨ψ, hdeg, hcorr⟩ := hQuad (n + m) F hF_bdd δ hδ0 hδ1 hu3
  obtain ⟨Q1, Q2, T, hsplit⟩ := split_quad_poly ψ hdeg
  -- Rewrite correlation via ν(v) = Pr[x ∈ D, Φ(x) - T x = v] and ω(v) = E_z e_p(⟨v, z⟩ - Q2(z))
  let ω : VSpace p m → ℂ := fun v =>
    ((p : ℂ) ^ m)⁻¹ * ∑ z : VSpace p m, eChar p (dotV v z - Q2 z)
  let ν : VSpace p m → ℝ := fun v =>
    ((D.filter (fun x => Φ x - T x = v)).card : ℝ) / N
  have hcorr_bound : c * δ ^ A ≤ ∑ v : VSpace p m, ν v * ‖ω v‖ := by
    let eqv : VSpace p (n + m) ≃ VSpace p n × VSpace p m :=
      { toFun := fun xz => (fun i => xz (Fin.castAdd m i), fun j => xz (Fin.natAdd n j))
        invFun := fun q => Fin.append q.1 q.2
        left_inv := fun xz => by ext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k
        right_inv := fun ⟨x, z⟩ => by ext i <;> simp }
    have hrew : ((p : ℂ) ^ (n + m))⁻¹ * ∑ xz : VSpace p (n + m), F xz * ZMod.stdAddChar (-(MvPolynomial.eval xz ψ)) =
        ((p : ℂ) ^ n)⁻¹ * ∑ x ∈ D, eChar p (-Q1 x) * ω (Φ x - T x) := by
      rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
      have hterm : ∀ x : VSpace p n,
          ∑ z : VSpace p m, F (Fin.append x z) * ZMod.stdAddChar (-(MvPolynomial.eval (Fin.append x z) ψ)) =
          if x ∈ D then (p : ℂ) ^ m * (eChar p (-Q1 x) * ω (Φ x - T x)) else 0 := by
        intro x
        by_cases hx : x ∈ D
        · rw [ite_eq_left hx]
          have hpm : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
          unfold ω
          rw [mul_left_comm, mul_inv_cancel_left₀ hpm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          simp only [F, Fin.append_left, Fin.append_right, hx, ↓reduceIte, hsplit, ← eChar_std]
          change eChar p (dotV (Φ x) z) * eChar p (-(Q1 x + Q2 z + dotV (T x) z)) =
            eChar p (-Q1 x) * eChar p (dotV (Φ x - T x) z - Q2 z)
          rw [← eChar_add, ← eChar_add, dotV_sub_left]
          congr 1; ring
        · rw [ite_eq_right hx]
          refine Finset.sum_eq_zero (fun z _ => ?_)
          simp [F, hx]
      simp_rw [eqv, Equiv.coe_fn_symm_mk, hterm, Finset.sum_ite_mem, Finset.univ_inter,
        ← Finset.mul_sum, pow_add, mul_inv]
      have hpm : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      field_simp [hpm]
    rw [hrew] at hcorr
    have htri : ‖((p : ℂ) ^ n)⁻¹ * ∑ x ∈ D, eChar p (-Q1 x) * ω (Φ x - T x)‖ ≤
        ∑ v : VSpace p m, ν v * ‖ω v‖ := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      calc (N)⁻¹ * ‖∑ x ∈ D, eChar p (-Q1 x) * ω (Φ x - T x)‖
          ≤ N⁻¹ * ∑ x ∈ D, ‖eChar p (-Q1 x) * ω (Φ x - T x)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le D _) (inv_nonneg.mpr hN.le)
        _ = N⁻¹ * ∑ x ∈ D, ‖ω (Φ x - T x)‖ := by
            congr 1; refine Finset.sum_congr rfl (fun x _ => by rw [norm_mul, eChar_norm, one_mul])
        _ = ∑ v : VSpace p m, ν v * ‖ω v‖ := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => Φ x - T x)
              (t := (Finset.univ : Finset (VSpace p m))) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            have hconst : ∑ x ∈ D.filter (fun x => Φ x - T x = v), ‖ω (Φ x - T x)‖ =
                ((D.filter (fun x => Φ x - T x = v)).card : ℝ) * ‖ω v‖ := by
              rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
                Finset.sum_const, nsmul_eq_mul]
            rw [hconst]; unfold ν; ring
    exact hcorr.trans htri
  -- Cauchy-Schwarz + Parseval: (∑ ν(v) ‖ω(v)‖)^2 ≤ (∑ ν(v)^2) * (∑ ‖ω(v)‖^2) = ∑ ν(v)^2 ≤ max ν(v)
  have hsum_ν_le : ∑ v : VSpace p m, ν v ≤ 1 := by
    unfold ν
    rw [← Finset.sum_div, div_le_one hN]
    have hcard : ∑ v : VSpace p m, (D.filter (fun x => Φ x - T x = v)).card = D.card :=
      Finset.sum_card_fiberwise_eq_card_filter D Finset.univ (fun x => Φ x - T x) |>.trans (by simp)
    have hle : D.card ≤ Fintype.card (VSpace p n) := Finset.card_le_univ D
    rw [← Nat.cast_sum,hcard]
    simpa [N,VSpace,ZMod.card] using (Nat.cast_le.mpr hle : (D.card : ℝ) ≤ _)
  obtain ⟨S, _, hSmax⟩ := Finset.exists_max_image (Finset.univ : Finset (VSpace p m)) ν Finset.univ_nonempty
  have hcs_sq : (c * δ ^ A) ^ 2 ≤ ν S := by
    have h1 : (c * δ ^ A) ^ 2 ≤ (∑ v : VSpace p m, ν v * ‖ω v‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcorr_bound 2
    have h2 : (∑ v : VSpace p m, ν v * ‖ω v‖) ^ 2 ≤
        (∑ v : VSpace p m, ν v ^ 2) * (∑ v : VSpace p m, ‖ω v‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ν (fun v => ‖ω v‖)
    have hparseval : ∑ v : VSpace p m, ‖ω v‖ ^ 2 = 1 := parseval_phase Q2
    have h3 : ∑ v : VSpace p m, ν v ^ 2 ≤ ν S := by
      calc ∑ v : VSpace p m, ν v ^ 2
          = ∑ v : VSpace p m, ν v * ν v := Finset.sum_congr rfl (fun v _ => sq (ν v))
        _ ≤ ∑ v : VSpace p m, ν v * ν S :=
            Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hSmax v (Finset.mem_univ v)) (by unfold ν; positivity))
        _ = (∑ v : VSpace p m, ν v) * ν S := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ν S := mul_le_mul_of_nonneg_right hsum_ν_le (by unfold ν; positivity)
        _ = ν S := one_mul _
    rw [hparseval, mul_one] at h2
    exact (h1.trans h2).trans h3
  have hpow_eval : (c * δ ^ A) ^ 2 = c ^ 2 * (64 : ℝ) ^ (-(A / 4)) * ζ ^ A := by
    rw [mul_pow, ← Real.rpow_natCast (δ ^ A) 2, ← Real.rpow_mul (by positivity)]
    have hδ_pow : δ ^ (A * (2 : ℕ)) = (64 : ℝ) ^ (-(A / 4)) * ζ ^ A := by
      unfold δ
      rw [← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) (by positivity)]
      have hζ_part : (ζ ^ 4) ^ ((1 : ℝ) / 8 * (A * (2 : ℕ))) = ζ ^ A := by
        rw [← Real.rpow_natCast ζ 4, ← Real.rpow_mul hζ0.le]
        congr 1; push_cast; ring
      have h64_part : ((64 : ℝ) ^ ((1 : ℝ) / 8 * (A * (2 : ℕ))))⁻¹ = (64 : ℝ) ^ (-(A / 4)) := by
        rw [← Real.rpow_neg (by positivity)]
        congr 1; push_cast; ring
      rw [div_eq_mul_inv, hζ_part, h64_part, mul_comm]
    rw [hδ_pow]; ring
  refine ⟨T, S, ?_⟩
  rw [hpow_eval] at hcs_sq
  have hfilt_eq : D.filter (fun x => Φ x = S + T x) = D.filter (fun x => Φ x - T x = S) := by
    ext x; simp [sub_eq_iff_eq_add]
  rw [hfilt_eq]
  unfold ν at hcs_sq
  rwa [le_div_iff₀ hN] at hcs_sq

/-- Symmetrization of a linear map M : V →ₗ V for p ≥ 5: rank(A - (M + M^T)/2) ≤ 2 * rank(A - M). -/
def transposeLinear {p n : ℕ} (L : VSpace p n →ₗ[ZMod p] VSpace p n) :
    VSpace p n →ₗ[ZMod p] VSpace p n where
  toFun x j := dotV (L (Pi.single j 1)) x
  map_add' x y := by ext j; simp [dotV_add_right]
  map_smul' c x := by ext j; simp [dotV_smul_right]

lemma dotV_transposeLinear {p n : ℕ} (L : VSpace p n →ₗ[ZMod p] VSpace p n)
    (x y : VSpace p n) :
    dotV (transposeLinear L x) y = dotV (L y) x := by
  have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : ZMod p) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hy, map_sum]
  simp only [map_smul, dotV, transposeLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)

  refine Finset.sum_congr rfl (fun i _ => by ring)

def symmetrizeLinear {p n : ℕ} (L : VSpace p n →ₗ[ZMod p] VSpace p n) :
    VSpace p n →ₗ[ZMod p] VSpace p n :=
  (2 : ZMod p)⁻¹ • (L + transposeLinear L)

lemma symmetrizeLinear_symm {p n : ℕ} (L : VSpace p n →ₗ[ZMod p] VSpace p n)
    (x y : VSpace p n) :
    dotV (symmetrizeLinear L x) y = dotV (symmetrizeLinear L y) x := by
  simp only [symmetrizeLinear, LinearMap.smul_apply, LinearMap.add_apply,
    dotV_smul_left, dotV_add_left, dotV_transposeLinear]
  ring

lemma finrank_range_transpose_le {p n : ℕ} [Fact p.Prime]
    (D : VSpace p n →ₗ[ZMod p] VSpace p n) :
    Module.finrank (ZMod p) (LinearMap.range (transposeLinear D)) =
      Module.finrank (ZMod p) (LinearMap.range D) := by
  -- Both equal rank of the representing matrix; via kernel orthogonality ker(D^T) = (range D)^⊥
  have hcard : Fintype.card (LinearMap.ker (transposeLinear D)) =
      Fintype.card (LinearMap.ker D) := by
    -- Number of orthogonal vectors to range(D) equals N / |range(D)| = |ker(D)|
    have hker_eq : ∀ x : VSpace p n,
        x ∈ LinearMap.ker (transposeLinear D) ↔ ∀ y : VSpace p n, dotV (D y) x = 0 := by
      intro x
      constructor
      · intro hx y
        rw [← dotV_transposeLinear, LinearMap.mem_ker.mp hx]
        simp [dotV]
      · intro h
        rw [LinearMap.mem_ker]
        ext j
        simpa [transposeLinear] using h (Pi.single j 1)
    -- Double count ∑_x ∑_y eChar p (dotV (D y) x) in two ways
    have hdouble : (Fintype.card (LinearMap.ker (transposeLinear D)) : ℂ) * (p : ℂ) ^ n =
        (Fintype.card (LinearMap.ker D) : ℂ) * (p : ℂ) ^ n := by
      have hL : ∑ x : VSpace p n, ∑ y : VSpace p n, eChar p (dotV (D y) x) =
          (Fintype.card (LinearMap.ker (transposeLinear D)) : ℂ) * (p : ℂ) ^ n := by
        have hinner : ∀ x : VSpace p n,
            ∑ y : VSpace p n, eChar p (dotV (D y) x) =
            if x ∈ LinearMap.ker (transposeLinear D) then (p : ℂ) ^ n else 0 := by
          intro x
          simp_rw [← dotV_transposeLinear D x, dotV_comm (transposeLinear D x), sum_eChar_dotV]
          by_cases he : transposeLinear D x = 0 <;> simp only [LinearMap.mem_ker, he, ↓reduceIte]
        simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast (Fintype.card_subtype _).symm
      have hR : ∑ y : VSpace p n, ∑ x : VSpace p n, eChar p (dotV (D y) x) =
          (Fintype.card (LinearMap.ker D) : ℂ) * (p : ℂ) ^ n := by
        have hinner : ∀ y : VSpace p n,
            ∑ x : VSpace p n, eChar p (dotV (D y) x) =
            if y ∈ LinearMap.ker D then (p : ℂ) ^ n else 0 := by
          intro y
          simp_rw [dotV_comm (D y), sum_eChar_dotV, LinearMap.mem_ker]
        simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast (Fintype.card_subtype _).symm
      rw [← hL, ← hR, Finset.sum_comm]
    have hpn : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    exact_mod_cast mul_right_cancel₀ hpn hdouble
  have h1 := LinearMap.finrank_range_add_finrank_ker (transposeLinear D)
  have h2 := LinearMap.finrank_range_add_finrank_ker D
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker (transposeLinear D)) =
      Module.finrank (ZMod p) (LinearMap.ker D) := by
    have hc1 := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker (transposeLinear D))
    have hc2 := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker D)
    rw [ZMod.card] at hc1 hc2
    have hpow : p ^ Module.finrank (ZMod p) (LinearMap.ker (transposeLinear D)) =
        p ^ Module.finrank (ZMod p) (LinearMap.ker D) := by
      rw [← hc1, ← hc2]
      exact hcard

    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hpow
  omega

lemma finrank_sub_symmetrize_le {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (M P : VSpace p n →ₗ[ZMod p] VSpace p n)
    (hMsym : ∀ x y, dotV (M x) y = dotV (M y) x) :
    Module.finrank (ZMod p) (LinearMap.range (M - symmetrizeLinear P)) ≤
      2 * Module.finrank (ZMod p) (LinearMap.range (M - P)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hM_tr : transposeLinear M = M := by
    apply LinearMap.ext; intro x; funext j
    simpa [transposeLinear, dotV, Pi.single_apply, mul_ite] using hMsym (Pi.single j 1) x
  have hdecomp : M - symmetrizeLinear P =
      (2 : ZMod p)⁻¹ • ((M - P) + transposeLinear (M - P)) := by
    apply LinearMap.ext; intro x; funext j
    simp only [symmetrizeLinear, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have htr_sub : transposeLinear (M - P) = transposeLinear M - transposeLinear P := by
      ext u k; simp [transposeLinear, dotV_sub_left]
    rw [htr_sub, hM_tr]
    simp only [LinearMap.sub_apply, Pi.sub_apply]
    field_simp [h2]
    ring
  rw [hdecomp]
  have hsmul_le : LinearMap.range ((2 : ZMod p)⁻¹ • ((M - P) + transposeLinear (M - P))) ≤
      LinearMap.range (M - P) ⊔ LinearMap.range (transposeLinear (M - P)) := by
    rintro y ⟨x, rfl⟩
    simp only [LinearMap.smul_apply, LinearMap.add_apply]
    exact Submodule.smul_mem _ _ (Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)
  calc Module.finrank (ZMod p) (LinearMap.range ((2 : ZMod p)⁻¹ • ((M - P) + transposeLinear (M - P))))
      ≤ Module.finrank (ZMod p) ↥(LinearMap.range (M - P) ⊔ LinearMap.range (transposeLinear (M - P))) :=
        Submodule.finrank_mono hsmul_le
    _ ≤ Module.finrank (ZMod p) (LinearMap.range (M - P)) +
        Module.finrank (ZMod p) (LinearMap.range (transposeLinear (M - P))) := by
        have := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range (M - P)) (LinearMap.range (transposeLinear (M - P)))
        omega
    _ = 2 * Module.finrank (ZMod p) (LinearMap.range (M - P)) := by
        rw [finrank_range_transpose_le (M - P)]; omega

lemma finrank_sup_le_add {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U W : Submodule K V) :
    Module.finrank K ↥(U ⊔ W) ≤ Module.finrank K ↥U + Module.finrank K ↥W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

end

end Conjectures.BenGreen.U4Transfer.QuadLift
