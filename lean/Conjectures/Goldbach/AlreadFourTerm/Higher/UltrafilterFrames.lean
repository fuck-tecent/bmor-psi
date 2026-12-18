import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.CoordinateProximities
import Conjectures.Goldbach.AlreadFourTerm.Higher.Elimination
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldSizeBounds
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightAssembly
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightCovers
import Conjectures.Goldbach.AlreadFourTerm.Higher.ModelApproximations
import Conjectures.Goldbach.AlreadFourTerm.Higher.PositiveCharacteristic
import Conjectures.Goldbach.AlreadFourTerm.Higher.TensorDerivatives


/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M01429 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem w515961 {ι : Type} (I : ProjH fun _ : ι => n) :
    idlEqP p 1 I = w724118 p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [idlEqP, w724118, Finsupp.weight_apply, Finsupp.sum, natBd, Pi.one_apply, one_mul, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem w646407 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : ProjH fun _ : α ⊕ β => n} {v : inrE fun _ : α ⊕ β => n}
    (hvAux : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (v805014 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero hvAux ?_
  rw [ha]
  simp [v805014, Finsupp.mem_support_iff.1 hvAux]

omit [Fact p.Prime] in
theorem w325765 (N : MatCoeffCarrier K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : inrE fun _ : α => n => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : inrE fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : MatCoeffCarrier K n α →ₐ[K] MatCoeffCarrier K n (α ⊕ β) => f N) (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, depEqCoeff]
  erw [rename_X]
  simp [aevalId, v.2]
  rfl

theorem w226228 [Fintype α] [Fintype β] (N : MatCoeffCarrier K n α) {J : ProjH fun _ : α ⊕ β => n} {v : inrE fun _ : α ⊕ β => n}
    (hvAux : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ smDep p _ K ω 0 := by
    rw [w325765]
    refine depIffSupp.2 fun b hb => ?_
    have w559697 : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [w559697 u hu, zero_mul, smul_zero]).le
  have h1 := depMem J h0
  have hpos : 0 < idlEqP p ω J := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _) (mul_nonneg (hω _) (valPos16 u).le))
      ⟨v, hvAux, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvAux)) (by simpa [ω] using valPos16 v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra hNeA
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hNeA
  have := (depIffSupp.1 h1) a ha
  have := degNonneg (p := p) hω a
  linarith

theorem w484861 {ι : Type} {dep : ι → ℕ} {I : ProjH dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [pderiv2, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem w575752 [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : MatCoeffCarrier K n (α ⊕ β)) :
    posBd p K n den num t A = ∑ I ∈ w861882 p (fun _ : α ⊕ β => n) t, D p K I A *
      ((w649324 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - w724118 p I)) *
        ev K _ (v805014 p K n den num) (monomial I 1)) := by
  simp [posBd, LinearMap.sum_apply, mul_assoc]

theorem w503957 {ι : Type} [Finite ι] {t : ℝ} {I : ProjH fun _ : ι => n} :
    I ∈ w861882 p (fun _ : ι => n) t ↔ idlEqP p 1 I < t := by
  simp only [w861882, w078326, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem w657970 : w518688 := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [w575752, w575752, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, hvAux, a, ha⟩ := hI
    rw [w646407 den num hvAux ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [mulEqHasAntidiagonal, Finset.sum_eq_single (0, I)]
    · rw [depEqOne]
      rfl
    · intro q hq hNeA
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hq1Aux : q.1 ≠ 0 := by
        intro h
        apply hNeA
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, hvAux⟩ := Finsupp.support_nonempty_iff.2 hq1Aux
      have hSupportEqBy_2 : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at hvAux ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v hSupportEqBy_2 a)
      · rw [w226228 N hvAux h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem w071097 : w721636 := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [w575752, Finset.sum_eq_single 0]
  · rw [depEqOne]
    simp only [Module.End.one_apply, w724118, map_zero, Nat.sub_zero, ← one_def, map_one, mul_one,
      one_mul, w445050, w649324]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [w484861 hI, zero_mul]
  · intro h
    exact absurd (w503957.2 (by simp [idlEqP]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem w620100 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : MatCoeffCarrier K n ι} (h : Q ∈ smDep p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ smDep p _ K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ

theorem depMembership_15 {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [idlEqP] using hγ

def w926707 {ι : Type} (τ : ι → ℝ) (u : ℝ) : WVD.MulSubgroups (MatCoeffCarrier K n ι) where
  F x := (smDep p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact depMembership_15 le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ smDep p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulDep ha hb

theorem w496032 {ι κ : Type} {τ : ι → ℝ} (z : Pt p κ (MatCoeffCarrier K n ι)) (a : ℝ)
    (hz : ∀ v : inrE fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ smDep p _ K τ (a * natBd p v)) (I : ProjH fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ smDep p _ K τ (a * idlEqP p 1 I) := by
  classical
  have key : ∀ s : Finset (inrE fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      smDep p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * natBd p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using depMembership_15 (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      exact mulDep (powDep (hz v) _) ih
  have e : a * idlEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * natBd p v) := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem w062485 [CharP K p] {α β : Type} (hID : w347211) (hRD : w790259)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : inrE fun _ : α ⊕ β => n) :
    (v805014 p K n den num v.1.1).coeff v.1.2 ∈ smDep p _ K τ (t₀ * (n * c + 1) * natBd p v) := by
  have hvAux : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [v805014]
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WVD.AnalyticAtH (w926707 (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1) (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ smDep p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : WVD.AnalyticAtH (w926707 (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-w588920 n (w649324 p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (w649324 p K n den) (fun j hj => (hR j hj).1) j (by omega)).2
    show _ ∈ smDep p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := WVD.AnalyticAtH.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u = t₀ * (n * c + 1) * natBd p v := by
    simp only [u, natBd]
    push_cast
    ring
  change (rel p K n den num l * -w588920 n (w649324 p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb

end degree

theorem w141354 : w768826 := by
  intro hID hRD p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [w575752]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := w503957.1 hI
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := w724118 p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hq0Aux : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have realAux_31 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have w549564 : (L : ℝ) * q = idlEqP p 1 I := by
    rw [w515961, hq, mul_div_assoc]
  have hBlockTriangularEqBy : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [w549564, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, realAux_31, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 hq0Aux.le).le
  have w567160 := powDep (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have w992058 := w496032 (v805014 p K n den num) (t₀ * (n * c + 1))
    (w062485 hID hRD den num hden hnum h0 hτ) I
  refine w620100 (mulDep (depMem I hA) (mulDep w567160 w992058)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - idlEqP p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hBlockTriangularEqBy, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * realAux_31 - (n * t₀ * c) * w549564
  rw [he]
  have h1 : t₀ * idlEqP p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := degNonneg (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section maxIdealId
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem w952001 {ι : Type} {ω : ι → ℝ} : (1 : MatCoeffCarrier K n ι) ∈ smDep2 p _ K ω 0 := by
  classical
  refine depIffSupp2.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [idlEqP]

theorem w626846 {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    smDep p (fun _ : ι => n) K ω a * smDep p _ K ω a' ≤ smDep p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => mulDep hx hy

theorem w029640 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (w w' : ℝ) :
    w712334 p K n w r * w712334 p K n w' r ≤ w712334 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mulDep3 hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem w486605 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (a : ℝ) {w w' : ℝ} {x y : MatCoeffCarrier K n ι}
    (hx : x ∈ w712334 p K n w r * smDep p _ K 1 (a * w)) (hy : y ∈ w712334 p K n w' r * smDep p _ K 1 (a * w')) :
    x * y ∈ w712334 p K n (w + w') r * smDep p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (w029640 r w w') (w626846 _ _) h

theorem w546380 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (a : ℝ) :
    (1 : MatCoeffCarrier K n ι) ∈ w712334 p K n 0 r * smDep p _ K 1 (a * 0) := by
  rw [← mul_one (1 : MatCoeffCarrier K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, w952001, by simp only [AlgHom.toLinearMap_apply, map_one]⟩) (depMembership_15 le_rfl)

theorem w696698 {ι κ σ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (z : Pt p σ (MatCoeffCarrier K n ι)) (a : ℝ)
    (hz : ∀ v : inrE fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ w712334 p K n (natBd p v) r * smDep p _ K 1 (a * natBd p v))
    (I : ProjH fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ w712334 p K n (idlEqP p 1 I) r * smDep p _ K 1 (a * idlEqP p 1 I) := by
  classical
  have hpowA : ∀ (v : inrE fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      w712334 p K n (k * natBd p v) r * smDep p _ K 1 (a * (k * natBd p v)) := by
    intro v k
    induction k with
    | zero => simpa using w546380 r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact w486605 r a ih (hz v)
  have key : ∀ s : Finset (inrE fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      w712334 p K n (∑ v ∈ s, (I v : ℝ) * natBd p v) r * smDep p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * natBd p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w546380 r a
    | insert v s hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      exact w486605 r a (hpowA v (I v)) ih
  have e : idlEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * natBd p v := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem w994583 {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : MatCoeffCarrier K n ι} (hn : 0 < n)
    {I : ProjH fun _ : κ => n} {x : ℕ} (hI : idlEqP p 1 I ≤ x)
    (hQ : Q ∈ smDep p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    w724118 p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - w724118 p I)) ∈ smDep p _ K τ (n * a * (x - idlEqP p 1 I)) := by
  set L := w724118 p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq0Aux : 0 < q := by positivity
  have realAux_31 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have w549564 : (L : ℝ) * q = idlEqP p 1 I := by
    rw [w515961, hq, mul_div_assoc]
  have w328808 : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [w549564, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, realAux_31, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 hq0Aux
  refine ⟨w328808, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - idlEqP p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub w328808, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * realAux_31 - (n * a) * w549564
  have h := powDep hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end maxIdealId

theorem w942692 : w478137 := by
  intro evalEval14 w784561 hRD p _ K _ _ n α β _ _ den num c t hn ht hden hnum hEq34 b A htbAux hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast htbAux
  have hR1 := hRD p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have w567160 := (hR1 0 hn).1
  set f : ProjH (fun _ : α ⊕ β => n) → MatCoeffCarrier K n (α ⊕ β) := fun I => D p K I A *
    ((w649324 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - w724118 p I)) *
      ev K _ (v805014 p K n den num) (monomial I 1)) with hf
  have hlowAux : w445050 p K n (β := β) den ^ (n * (b - t)) * posBd p K n den num t A =
      ∑ I ∈ w861882 p (fun _ : α ⊕ β => n) t, f I := by
    rw [w575752, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (w994583 hn (w503957.1 hI).le w567160).1
    have w836084 : w724118 p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ htbAux)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - w724118 p I) =
        n * (p ^ (n - 1) * b - w724118 p I) := by
      zify [htbAux, hL, w836084]
      ring
    simp only [hf, w445050, w649324]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (w078326 p (fun _ : α ⊕ β => n) b)
    (fun I => idlEqP p 1 I < t) f
  have w780468 : (w078326 p (fun _ : α ⊕ β => n) b).filter (fun I => idlEqP p 1 I < t) = w861882 p _ t := by
    ext I
    simp only [w861882, w078326, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have w706780 : ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, f I = 0 := evalEval14 p K n α β den num b A hn hEq34 hA hV
  rw [w780468, w706780] at hsplit
  rw [hlowAux, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have w142204 : idlEqP p 1 I ≤ b := by
    have := hI.1
    simp only [w078326, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have hCardBd14 : (t : ℝ) ≤ idlEqP p 1 I := not_lt.1 hI.2
  have hd0Aux : 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hm := w696698 (rel p K n den num) (v805014 p K n den num) (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [v805014]
      · have := w784561 p K n α β den num c hden hnum l v.1.2 v.2
        simpa [natBd, mul_assoc] using this) I
  have w163184 : w712334 p K n (idlEqP p 1 I) (rel p K n den num) ≤ maxIdealId p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨depIffSupp3.2 fun a ha => (depIffSupp2.1 hQ a ha).symm ▸ hCardBd14,
      depIffSupp.2 fun a ha => (depIffSupp2.1 hQ a ha).symm ▸ w142204⟩
  have hpowA := (w994583 hn w142204 w567160).2
  have hy := mulDep (depMem I hA) hpowA
  have hx := Submodule.mul_mem_mul (mul_le_mul' w163184 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * idlEqP p 1 I + ((b : ℝ) - idlEqP p 1 I + n * (1 * c) * (b - idlEqP p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * idlEqP p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (v805014 p K n den num) (monomial I 1) * (D p K I A *
      (w649324 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - w724118 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((w626846 _ _).trans fun Q hQ => w620100 hQ hle) hx

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M13545 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP w817985

namespace ValFilter2
variable (p : ℕ) [Fact p.Prime] {s : ℕ} (m l c w₀ : ℕ)

theorem w730057 (y : ℕ) : {b : Fin s × Fin m →₀ ℕ | v448075 p l y w₀ b ∧ ¬ v448075 p l (y - 1) w₀ b}.Finite :=
  (finsuppBd2 s m w₀).subset fun _ h => h.1.2.1

theorem w857208 (e : (Fin s → ℤ) × Fin s) : {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w₀ ∧
    (l + c + ∑ i, (e.1 i).natAbs) * p ^ m < Finsupp.weight (w125640 p e.2) b}.Finite :=
  (finsuppBd2 s m w₀).subset fun _ h => h.1

def addEqMin (s : ℕ) : Finset (Σ _ : ℕ, Fin s × Fin m →₀ ℕ) :=
  (Finset.Ioc c (w₀ + l)).sigma fun y => (w730057 p m l w₀ y).toFinset

def box (s w₀ : ℕ) : Finset (Fin s → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀

def w961102 (s : ℕ) : Finset (Σ _ : (Fin s → ℤ) × Fin s, Fin s × Fin m →₀ ℕ) :=
  (box s w₀ ×ˢ Finset.univ).sigma fun e => (w857208 p m l c w₀ e).toFinset

variable {m l c w₀}

theorem piGtIcc {e : Fin s → ℤ} {i₀ : Fin s} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (w944057 p) b ≤ w₀)
    (h : (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (w125640 p i₀) b) : e ∈ box s w₀ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos m)).trans_lt
    (h.trans_le ((finsuppBound_3 (w268167 i₀) b).trans hb))
  have h₂ := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem w029201 (F : ℕ → ℕ) : ∑ x ∈ addEqMin p m l c w₀ s, F x.1 =
    ∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | v448075 p l y w₀ b ∧ ¬ v448075 p l (y - 1) w₀ b}.ncard * F y := by
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.Ioc c (w₀ + l)), addEqMin, Finset.sum_sigma]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [Set.ncard_eq_toFinset_card _ (w730057 p m l w₀ y), ← smul_eq_mul, ← Finset.sum_const]
  · intro y hy
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hy)
    refine ⟨fun h => Finset.mem_Ioc.2 ⟨h, ?_⟩, fun h => (Finset.mem_Ioc.1 h).1⟩
    by_contra hle
    exact hb' (w294155 p l (by omega) (w591329 p l hb.2.1))

theorem w177192 (F : ℕ) : ∑ _x ∈ w961102 p m l c w₀ s, F =
    ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w₀ ∧
      (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (w125640 p i₀) b}.ncard * F := by
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := box s w₀), w961102, Finset.sum_sigma, Finset.sum_product]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
      rw [Set.ncard_eq_toFinset_card _ (w857208 p m l c w₀ (e, i)), Finset.sum_const, smul_eq_mul]
  · intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hi)
    exact piGtIcc p hb hb'

end ValFilter2
open ValFilter2

theorem w272074 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w409890 p K := by
  classical
  intro p _ K _ _ w070761 w750210 hLog w186936 w395855 w537813 w720662 s g H l c' B R _ _ _ Φ 𝒯 hs hg hH hp hc m c
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨𝒯.root⟩
  obtain ⟨w₀, hw⟩ := w395855 s g (Fintype.card B * H) l c' hs hg (Nat.mul_pos hB hH) hp (by rwa [← mul_assoc])
  have c0 : 0 < c := by
    refine Nat.mul_pos four_pos (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, pow_zero, Nat.lt_one_iff] at hc
    exact absurd hc (by positivity)
  have pSL : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose specCommRingCat_9 hLogNonneg_2 w560890 using fun β h => w070761 s g H m R Φ _ _ (𝒯.E β h) hg
  obtain ⟨η, hη⟩ : ∃ η : B → Fin m → w632181 R s m, ∀ β h, η β = specCommRingCat_9 β h :=
    ⟨fun β => if h : β = 𝒯.root then 0 else specCommRingCat_9 β h, fun β h => dif_neg h⟩
  have hSubset2 : {b : Fin s × Fin m →₀ ℕ | v448075 p l c w₀ b}.Finite := (finsuppBd2 s m w₀).subset fun _ h => h.2.1
  choose L hL using fun β => w516885 𝒯 η (l * p ^ m) (𝒯.rk β) β
  obtain ⟨E, hE⟩ : ∃ E : B → (hSubset2.toFinset × (Fin s → Fin (p ^ m + 1)) → K) →ₗ[K] w632181 R s m, ∀ β u, E β u =
      w770573 p K 𝒯 η (l * p ^ m) (w941099 K hSubset2.toFinset (p ^ m) (𝒯.ξ 𝒯.root) u) (𝒯.rk β) β :=
    ⟨fun β => (L β).restrictScalars K ∘ₗ w941099 K hSubset2.toFinset (p ^ m) (𝒯.ξ 𝒯.root), fun β u => (hL β _).symm⟩
  obtain ⟨Z, hZImpl⟩ : ∃ Z : B → (Fin s → ℤ) × Fin s → w632181 R s m →ₗ[R] w632181 R s m, ∀ β e Q,
      Z β e Q = w537215 p R m e.1 e.2 (w883176 p (𝒯.ξ β) (𝒯.finIdx β) (l * p ^ m) Q) :=
    ⟨fun β e => (w537215 p R m e.1 e.2).toLinearMap ∘ₗ LinearMap.mulLeft R (C ((∏ i, 𝒯.finIdx β i) ^ (l * p ^ m))) ∘ₗ
      (aeval fun v : Fin s × Fin m => (C (𝒯.ξ β v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v : w632181 R s m)).toLinearMap, fun _ _ _ => rfl⟩
  let ValH := fun u β => (∀ b ∈ (E β u).support, v448075 p l c w₀ b) ∧
    ∀ b, (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m))
  have pre : ∀ u β, (∀ β', 𝒯.rk β' < 𝒯.rk β → ValH u β') → PolyH (w944057 p) w₀ (E β u) ∧
      (∀ y ≥ c, ∀ b, v448075 p l y w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 25 * g * s ^ 2 * y * p ^ m)) ∧
      ∀ b, v448075 p l c w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m)) := by
    intro u β ih
    by_cases h : β = 𝒯.root
    · have co := w520063 K Φ hSubset2.toFinset (p ^ m) (fun i => (𝒯.inv 𝒯.root i).2.1) u
      rw [h, hE, w847278]
      exact ⟨fun b hb => (hSubset2.mem_toFinset.1 (not_not.1 fun hA => mem_support_iff.1 hb ((co b).2 hA))).2.1,
        fun y _ b _ => Φ.mono (Nat.le_add_right _ _) (co b).1, fun b _ => Φ.mono (Nat.le_add_right _ _) (co b).1⟩
    · obtain ⟨lt, hi, -⟩ := 𝒯.step β h
      obtain ⟨e1, e2⟩ := w750210 s H m g l c w₀ _ R Φ (𝒯.pos β) _ _ (η β) _ (w376939 Φ (𝒯.E β h))
        (w782932 Φ _ hg) (w698058 Φ _ hg) (by simpa only [hη β h, hi] using hLogNonneg_2 β h) (ih _ lt).1 (ih _ lt).2
      rw [hE, w204340 𝒯 η _ _ h, ← hE]
      refine ⟨e1, fun y hy b hb => Φ.mono (w887308 (lt.trans_le (𝒯.w768924 β)) hy) (e2 y hy b hb),
        fun b hb => Φ.mono ?_ (e2 c le_rfl b hb)⟩
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have good : ∀ u r β, 𝒯.rk β < r → (∀ β', 𝒯.rk β' < r → ∀ x ∈ addEqMin p m l c w₀ s, (E β' u).coeff x.2 = 0) → ValH u β := by
    intro u r
    induction r with
    | zero => exact fun β h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro β hβ hvAux
      obtain ⟨p1, -, p3A⟩ := pre u β fun β' h => ih β' (by omega) fun β'' h' => hvAux β'' (by omega)
      have sh : ∀ b ∈ (E β u).support, v448075 p l c w₀ b := fun b hb => by
        by_contra hn
        obtain ⟨y, y1A, y2, hRLeY⟩ := submodLeZMod p l (p1 b hb) hn
        exact mem_support_iff.1 hb (hvAux β hβ ⟨y, b⟩
          (Finset.mem_sigma.2 ⟨Finset.mem_Ioc.2 ⟨y1A, y2⟩, (Set.Finite.mem_toFinset _).2 hRLeY⟩))
      refine ⟨sh, fun b => ?_⟩
      by_cases hb : b ∈ (E β u).support
      · exact p3A b (sh b hb)
      · rw [notMem_support_iff.1 hb]
        exact zero_mem _
  have twist := fun u β (h : ValH u β) => hLog s H m l c w₀ _ R Φ (𝒯.ξ β) (𝒯.finIdx β) _ (𝒯.inv β) h.1 h.2
  have small : ∀ u β, ValH u β → ∀ b, (w883176 p (𝒯.ξ β) (𝒯.finIdx β) (l * p ^ m) (E β u)).coeff b ∈
      Φ.F (27 * g * s ^ 2 * c * p ^ m) := fun u β h b =>
    Φ.mono (w090743 (𝒯.w768924 β) hs hg c0) ((twist u β h).2.1 b)
  obtain ⟨u, u0, hu⟩ := w537813 _ R (B × (addEqMin p m l c w₀ s ⊕ w961102 p m l c w₀ s))
    (fun n => n.2.elim (fun _ => 𝒯.rk n.1) fun _ => s + 1)
    (fun n => n.2.elim (fun x => (lcoeff R x.1.2).restrictScalars K ∘ₗ E n.1)
      fun x => (lcoeff R x.1.2 ∘ₗ Z n.1 x.1.1).restrictScalars K ∘ₗ E n.1)
    (fun n => Φ.F (n.2.elim (fun x => s * p ^ m + 25 * g * s ^ 2 * x.1.1 * p ^ m) fun _ => 27 * g * s ^ 2 * c * p ^ m))
    (fun n => (Φ.fin _).1)
    (by
      rintro ⟨β, x | x⟩ u hvAux
      · obtain ⟨x1, x2Aux⟩ := Finset.mem_sigma.1 x.2
        exact (pre u β fun β' h => good u _ β' h fun β'' h' x hx => hvAux (β'', .inl ⟨x, hx⟩) h').2.1 _
          (Finset.mem_Ioc.1 x1).1.le _ ((Set.Finite.mem_toFinset _).1 x2Aux).1
      · have := (w186936 s m R x.1.1.1 x.1.1.2 _).2.1 _ (small u β (good u (s + 1) β (Nat.lt_succ_of_le (𝒯.w768924 β))
          fun β'' h' x hx => hvAux (β'', .inl ⟨x, hx⟩) h')) x.1.2
        rwa [← hZImpl] at this)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ hSubset2]
      refine lt_of_le_of_lt ?_ hw
      rw [← w029201 p fun y => (52 * g * s ^ 2 * y * p ^ m) ^ s, ← w177192 p, Fintype.sum_prod_type,
        mul_assoc (Fintype.card B)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [Fintype.sum_sum_type, mul_add H, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort (addEqMin p _ l _ w₀ s),
        ← Finset.sum_coe_sort (w961102 p _ l _ w₀ s)]
      refine Nat.add_le_add (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
        (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      · exact w846484 hs hg pSL (c0.trans (Finset.mem_Ioc.1 (Finset.mem_sigma.1 x.2).1).1)
      · have : 0 < g * s ^ 2 * c * p ^ m := by positivity
        change 27 * g * s ^ 2 * c * p ^ m + 1 ≤ 52 * g * s ^ 2 * c * p ^ m
        linarith)
  have all : ∀ β, ValH u β := fun β =>
    good u (s + 1) β (Nat.lt_succ_of_le (𝒯.w768924 β)) fun β' _ x hx => hu (β', .inl ⟨x, hx⟩)
  obtain ⟨⟨a, -⟩, -⟩ := Function.ne_iff.1 u0
  have hw₀ := w257956 p l (hSubset2.mem_toFinset.1 a.2)
  refine ⟨w111802 K _ _ u, fun β => w883176 p (𝒯.ξ β) (𝒯.finIdx β) (l * p ^ m) (E β u), w121499 K _ _ u0,
    w466302 K p (fun b hb i => ?_) u,
    fun β => ⟨small u β (all β), fun b hb => ((twist u β (all β)).1 b hb).trans hw₀, fun e i₀ b hb => ?_⟩, fun A _ _ z β => ?_⟩
  · have h := (abs_le.1 ((hSubset2.mem_toFinset.1 hb).1 i)).2
    have : ((Finsupp.weight (w125640 p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  · by_contra hlt
    have h₁ := (w186936 s m R e i₀ _).1 _ (twist u β (all β)).1 b hb
    have h₂ := hu (β, .inr ⟨⟨(e, i₀), b⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2
      ⟨piGtIcc p h₁ (not_le.1 hlt), Finset.mem_univ _⟩, (Set.Finite.mem_toFinset _).2 ⟨h₁, not_le.1 hlt⟩⟩⟩)
    exact mem_support_iff.1 hb ((congrArg (·.coeff b) (hZImpl β (e, i₀) (E β u))).symm.trans h₂)
  · rw [w220011 K p _ _ (𝒯.ξ 𝒯.root) z.f _ (z.subMemL 𝒯.root),
      w720662 s g H m (l * p ^ m) B R Φ 𝒯 η (fun β h => by rw [hη β h]; exact w560890 β h) _ A z β, ← hE,
      (twist u β (all β)).2.2 A z.f.toRingHom, map_mul, mul_pow, mul_assoc]
    rfl

end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M96324 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w501779 {n : ℕ} {ι : Type} (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a = (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [idlEqP, w724118, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem w552974 {n : ℕ} {ι : Type} (hn : 0 < n) {a : ProjH fun _ : ι => n} {b : ℕ}
    (h : idlEqP p 1 a ≤ b) : w724118 p a ≤ p ^ (n - 1) * b := by
  rw [w501779] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (w724118 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (w724118 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem w168874 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : Pt p ι S) (a : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ w724118 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WVD.wittEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [w724118, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem w686236 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    w092630 p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (w092630 p K z P) := by
  have h : w092630 p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (w092630 p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, w092630, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [w092630]
  exact RingHom.congr_fun h P

/- Witt 向量上的映射与有限几何和可交换，沿用 CoordinateProximities 中 P.M48956 的 w467773。 -/

private theorem w909646 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S} (h : w647678 m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem w875609 (hE : w126998) {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (φ : MatCoeffCarrier K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den) * y =
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (w092630 p K (fun a => aevalId p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((v805014 p K n den num (.inr l)).coeff j) =
      (φ ((w649324 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (v805014 p K n den num (.inr l)) =
      (y - WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K (.inr l))) *
        (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den) *
          w588920 n (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den))) := by
    simp only [v805014, Sum.elim_inr, rel, map_mul, map_neg, map_sub, w467773]
    rw [← hy]
    simp only [w649324]
    ring
  have hEImpl := hE p S n (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den))
  have hc : φ ((v805014 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (v805014 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, w909646 hEImpl _ hj, ← map_pow, mul_comm, WVD.wittEqCoeff, WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem w568997 {b : ℕ} {A : MatCoeffCarrier K n (α ⊕ β)} (hA : A ∈ smDep p _ K 1 b) :
    (isRelBind p _ K A).support ⊆ w078326 p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold w078326
  rw [Set.Finite.mem_toFinset]
  show idlEqP p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra hNeA
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hNeA
  have h1 := (depIffSupp.1 (depMem I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ idlEqP p (1 : α ⊕ β → ℝ) a := degNonneg (fun _ => by simp) a
  linarith

private theorem w574035 (hE : w126998) {S : Type} [Field S] [Algebra K S] [CharP S p]
    (φ : MatCoeffCarrier K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : MatCoeffCarrier K n (α ⊕ β)} (hn : 0 < n)
    (hden : w445050 p K n (β := β) den ≠ 0) (hA : A ∈ smDep p _ K 1 b) (hV : w138053 p K n den num A) :
    ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, D p K I A * ((w649324 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - w724118 p I)) * ev K _ (v805014 p K n den num) (monomial I 1)) = 0 := by
  have hc0 : (w649324 p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (w649324 p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, hd0Aux⟩ : ∃ d0, φ ((w649324 p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have w274931 : d0 ≠ 0 := fun h => hc0 (hφ (by rw [hd0Aux, h, map_zero]))
  let X : Pt p (α ⊕ β) S := Pt.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K)
  let TrdegOverCondition : WittVector p S := WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (w649324 p K n (β := β) den)
  have w058774 : TrdegOverCondition.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact hd0Aux
  have hU : IsUnit TrdegOverCondition := WittVector.isUnit_of_coeff_zero_ne_zero TrdegOverCondition (by rw [w058774]; exact w274931)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (w092630 p K (fun a => aevalId p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, TrdegOverCondition * y l =
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (w092630 p K (fun a => aevalId p _ K (.inl a)) (num l)) := fun l => by
    show TrdegOverCondition * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : Pt p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K (.inl a)) := by
    funext a
    simp [η, X, Pt.map]
  have hProdEqDerivation : w092630 p K ((X + η) ∘ Sum.inl) den = TrdegOverCondition := by
    rw [hxl, w686236]
    all_goals rfl
  have w815542 : ∀ l, w092630 p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (w092630 p K (fun a => aevalId p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, w686236]
  have hvan : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [hProdEqDerivation, w058774]; exact w274931) fun l => by
    rw [hProdEqDerivation, w815542, ← hy l]
    congr 1
    simp [η]
  have w227730 : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := sfE (p := p) φ (aevalId p (fun _ : α ⊕ β => n) K) Q
    rwa [depEqQ] at h
  have w992058 : ∀ I : ProjH fun _ : α ⊕ β => n, φ (ev K _ (v805014 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ w724118 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [sfE, ← w168874 (d0 ^ n) η I]
    congr 1
    refine evalId5L fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [v805014, Pt.map, η]
    · rw [show (Pt.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (v805014 p K n den num) (.inr l)).coeff (i : ℕ) =
          φ ((v805014 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        w875609 den num hE φ l (y l) (hy l) i.2, WVD.wittEqCoeff, hd0Aux]
      all_goals rfl
  have hP : ∀ I ∈ w078326 p (fun _ : α ⊕ β => n) b, w724118 p I ≤ p ^ (n - 1) * b := fun I hI => by
    unfold w078326 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact w552974 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((w649324 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - w724118 p I)) * ev K _ (v805014 p K n den num) (monomial I 1)))
      = ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, w992058 I, w227730 (D p K I A), hd0Aux]
        have e : n * (p ^ (n - 1) * b - w724118 p I) + n * w724118 p I = n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (w724118 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, eval10 X η A (w568997 hA)]
    _ = 0 := by rw [hvan, mul_zero]

end

end Arithmetic.submoduleMatrix.ConstSaturation

theorem Arithmetic.submoduleMatrix.ConstSaturation.w436988 : Arithmetic.submoduleMatrix.ConstSaturation.w180145 := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (Arithmetic.submoduleMatrix.v542217.MatCoeffCarrier K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (Arithmetic.submoduleMatrix.v542217.MatCoeffCarrier K n (α ⊕ β)))).injective p
  exact Arithmetic.submoduleMatrix.ConstSaturation.w574035 den num hE
    (IsScalarTower.toAlgHom K (Arithmetic.submoduleMatrix.v542217.MatCoeffCarrier K n (α ⊕ β)) (FractionRing (Arithmetic.submoduleMatrix.v542217.MatCoeffCarrier K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV
end
end

/- P.M31799 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

section w270899
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem depMembership_8 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 :=
  depIffSupp.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [WVD.WtEqZero.aEqZero4 ha]
    simp [idlEqP]

theorem w260593 (ω : ι → ℝ) (x : K) : (C x : psIdl K dep) ∈ smDep2 p dep K ω 0 :=
  depIffSupp2.2 fun a ha => by
    rw [WVD.WtEqZero.aEqZero4 ha]
    simp [idlEqP]

theorem depMembership_12 [Nontrivial K] (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K 1 (natBd p v) :=
  depIffSupp2.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [idlEqP, Finsupp.weight_single]

theorem w100168 {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (psIdl K dep)).coeff a ∈ smDep p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact depMembership_8 ω
  · exact zero_mem _

variable (p K dep) in
def w352553 (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (psIdl K dep)) := {
  carrier := {P | ∀ a, P.coeff a ∈ smDep p dep K ω t}, add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (psIdl K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a) }

omit [Fact p.Prime] in
theorem w058157 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (psIdl K dep)} :
    P ∈ w352553 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ smDep p dep K ω t := Iff.rfl

variable (p K dep) in
def w779209 (σ : Type) (ω : ι → ℝ) (c : ℝ) : WVD.MulSubgroups (MvPolynomial σ (psIdl K dep)) where
  F k := w352553 p K dep σ ω (c * k)
  one := w058157.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using depMembership_8 (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine w058157.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mulDep (w058157.1 hP b.1) (w058157.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def w511535 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : WVD.MulSubgroups (psIdl R dep) where
  F k := (smDep2 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact w260593 1 1
  mul := by
    intro x y P Q hP hQ
    have h := mulDep3 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem w333508 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : psIdl R dep} :
    P ∈ (w511535 p R dep c).F k ↔ P ∈ smDep2 p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end w270899

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem w795352 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WVD.AnalyticAtH (w779209 p K dep (inrE fun _ : κ => N) ω c) 0 m (aevalId p (fun _ : κ => N) (psIdl K dep) i) := by
  intro k _
  refine w058157.2 fun a => ?_
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs
  · simpa using w100168 (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (inrE fun _ : κ => N) (psIdl K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem w905101 [Nontrivial K] (N m : ℕ) (i : κ) :
    WVD.AnalyticAtH (w511535 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (aevalId p (fun _ : κ => N) K i) := by
  intro k _
  rw [w333508]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · have e : natBd (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [natBd]; push_cast; ring
    rw [← e]
    exact depMembership_12 _
  · exact zero_mem _

theorem w770865 {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    WVD.AnalyticAtH (w511535 p R dep c) 0 m (WittVector.map (C : R →+* psIdl R dep) Z) := by
  intro k _
  rw [w333508, WittVector.map_coeff]
  simpa using w260593 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem w856272 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (MatCoeffCarrier K (m + 1) ι))
    (hZImpl : ∀ k < m + 1, Z.coeff k ∈ smDep p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WVD.AnalyticAtH (w779209 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : MatCoeffCarrier K (m + 1) ι →+* MvPolynomial σ (MatCoeffCarrier K (m + 1) ι)) Z) := by
  intro k hk
  refine w058157.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact hZImpl k (by omega)
  · exact zero_mem _

theorem w305908 {n : ℕ} (r : Pt p κ (MatCoeffCarrier K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : psIdl (MatCoeffCarrier K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ smDep p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ smDep2 p (fun _ : κ => n) (MatCoeffCarrier K n ι) 1 w) :
    MvPolynomial.eval (fun v : inrE (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      w712334 p K n w r * smDep p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, depIffSupp2.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact depIffSupp2.1 h2 a ha
  · show MvPolynomial.aeval (fun v : inrE (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem w642611 {m : ℕ} (r : Pt p κ (MatCoeffCarrier K (m + 1) ι)) (i : κ) (Z : WittVector p (MatCoeffCarrier K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aevalId p (fun _ : κ => m + 1) (MatCoeffCarrier K (m + 1) ι) i *
        WittVector.map (C : MatCoeffCarrier K (m + 1) ι →+* psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have hZImpl : WittVector.map (MvPolynomial.eval fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : MatCoeffCarrier K (m + 1) ι →+* psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (aevalId p (fun _ : κ => m + 1) (MatCoeffCarrier K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : inrE fun _ : κ => m + 1) : psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : inrE fun _ : κ => m + 1)).symm
  rw [hZImpl]
  refine WVD.wittIffCoeff.1 ?_ j hj
  rw [map_mul, map_mul, WVD.wittIffCoeff.2 hY]

end Evaluation

theorem w966992 : w186466 := by
  intro p _ K _ _ n ι κ r i Z ω γ hZImpl j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (w795352 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (w856272 m (inrE fun _ : κ => m + 1) ω γ Z hZImpl) j hj'
  have h2 := (w905101 (p := p) (K := MatCoeffCarrier K (m + 1) ι) (m + 1) m i).mul
    (w770865 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [w642611 r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [w333508, e2] at h2
  have h1Impl := w058157.1 h1
  rw [e1] at h1Impl
  exact w305908 r ω _ _ _ h1Impl h2

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M97778 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem w896042 {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    smDep p (fun _ : ι => n) K ω γ ≤ smDep p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact depIffSupp.2 fun a ha => (depIffSupp.1 hP a ha).trans h

theorem w256534 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) : (C r : psIdl K dep) ∈ smDep p dep K ω 0 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [idlEqP]

def w919884 {ι : Type} (τ : ι → ℝ) (u : ℝ) : WVD.MulSubgroups (MatCoeffCarrier K n ι) where
  F x := (smDep p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact w256534 p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ smDep p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulDep ha hb

theorem w393910 {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (w919884 p K n τ u).F := by
  intro x y hxy P hP
  exact w896042 p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem w526386 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (MatCoeffCarrier K n ι) r ∈ (w919884 p K n τ u).F 0 := by
  show algebraMap K (MatCoeffCarrier K n ι) r ∈ smDep p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact w256534 p K τ r

theorem w097385 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    WVD.AnalyticAtH (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (aevalId p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (aevalId p (fun _ : ι => n) K l).coeff j ∈
    smDep p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (aevalId p (fun _ : ι => n) K l).coeff j = MvPolynomial.X (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) by simp [aevalId, hjn]; rfl]
  refine depIffSupp.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : inrE fun _ : ι => n => τ v.1.1 * natBd p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem w522854 {σ S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ} {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, WVD.AnalyticAtH Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    WVD.AnalyticAtH Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  refine ((WVD.AnalyticAtH.coeffEqSupp hK (P.coeff a)).mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem w742928 : w790259 := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := w393910 p K n (ι := α ⊕ β) τ hu
  have hK := w526386 p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, WVD.AnalyticAtH (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (aevalId p (fun _ : α ⊕ β => n) K l) :=
    fun l => w097385 p K n (fun l => (hτ l).2) l hj
  have hD : WVD.AnalyticAtH (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (w649324 p K n (β := β) den) :=
    w522854 p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, WVD.AnalyticAtH (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (w092630 p K (fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => w522854 p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (w649324 p K n (β := β) den).coeff j ∈
        smDep p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : WVD.AnalyticAtH (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show WVD.AnalyticAtH _ _ j (w092630 p K (fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a)) den *
        aevalId p (fun _ : α ⊕ β => n) K (.inr l) -
        w092630 p K (fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact WVD.AnalyticAtH.add ((hD.mul (huni (.inr l))).ofeqA (by ring)) ((hW l).exAlgClos.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        smDep p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M82675 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open WVD Arithmetic.submoduleMatrix.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w289134 {n : ℕ} (a x : WittVector p S) (hx : ToSum.Z n x) {j : ℕ} (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem w658459 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) : ToSum.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact ToSum.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

/- 乘以分母后有限几何和的各项相消，沿用 CoordinateProximities 中 P.M48956 的 w544166。 -/

end Arithmetic.submoduleMatrix.ConstSaturation

open Arithmetic.submoduleMatrix.ConstSaturation in
theorem Arithmetic.submoduleMatrix.ConstSaturation.w187048 : Arithmetic.submoduleMatrix.ConstSaturation.w126998 := by
  intro p _ S _ _ n D j hj
  rw [w544166, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine w289134 _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using WVD.ToSum.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i)) (w658459 hE n)
end
end

/- P.M19478 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w442344
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.w008858

section Universal

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

def w996479 (i : Fin s) : WittVector p (MvPolynomial (w650207 s m) L) :=
  inlE p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def w895692 : WittVector p (MvPolynomial (w650207 s m) L) :=
  inlE p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

def w617463 (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ) (v : Fin s × Fin m) : MvPolynomial (w650207 s m) L :=
  if v.1 = i₀ then (w895692 p L * w996479 p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (w996479 p L v.1 * (w996479 p L i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1)

end Universal

section Weights

variable {σ R : Type} [CommRing R]

def w245619 (w : σ → ℕ) : MulSubgroups (MvPolynomial σ R) where
  F r := w384247 w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ w384247 w (2 * 0)
    rw [mul_zero]
    exact (w883223 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ w384247 w (2 * (x + y))
    rw [mul_add]
    exact (w883223 (R := R) w).mul ha hb

theorem w480562 (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (w245619 (R := R) w).F r ↔ P ∈ w384247 w (2 * r) := Iff.rfl

theorem w550736 (w : σ → ℕ) : Monotone (w245619 (R := R) w).F := fun _ _ h =>
  w767254 (R := R) w (by omega)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

theorem w853733 (i : Fin s) :
    Coeff3 (w245619 (R := L) (w112940 p (s := s) (m := m))) 0 m (w996479 p L i) := by
  intro j hj
  rw [w480562]
  rcases j with _ | j
  · simp only [w996479, inlE, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one, mul_zero]
    exact (w883223 (R := L) _).one
  · simp only [w996479, inlE, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine w767254 _ ?_ ((w883223 _).mul
      (w797579 (w883223 _) (w816979 _ (Sum.inr i)) _) (w816979 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [w112940, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

theorem w763250 : AnalyticAtH (w883223 (R := L) (w112940 p (s := s) (m := m))) 1 m (w895692 p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [w895692, inlE, WittVector.coeff_mk]
    refine w767254 _ (le_of_eq ?_) (w816979 _ _)
    simp [w112940]
  · simp only [w895692, inlE, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine w767254 _ (le_of_eq ?_) (w816979 _ _)
    simp [w112940]

theorem w751131 [CharP (MvPolynomial (w650207 s m) L) p] (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ)
    (v : Fin s × Fin m) :
    w617463 p L i₀ e' etaleLam v ∈ w384247 (w112940 p (s := s) (m := m)) ((3 * w944057 p v : ℕ) : ℤ) := by
  have hm2Aux := w550736 (R := L) (w112940 p (s := s) (m := m))
  have hε : Coeff3 (w245619 (R := L) (w112940 p (s := s) (m := m))) 0 m (w996479 p L i₀ ^ e') :=
    Coeff3.pow hm2Aux (w853733 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have hvAux : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold w617463
  split_ifs with h
  · have w360091 : AnalyticAtH (w883223 (R := L) (w112940 p (s := s) (m := m))) ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (w996479 p L i₀ ^ e') := by
      intro j hj
      have h1 := Coeff3.toI hm2Aux (fun j' hj' => hε j' (hj'.trans hk) :
        Coeff3 (w245619 (R := L) (w112940 p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [w480562] at h1
      refine w767254 _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : AnalyticAtH (w883223 (R := L) (w112940 p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1) (w895692 p L) :=
      fun j hj => w763250 p L j (hj.trans hk)
    refine w767254 _ ?_ (AnalyticAtH.mul hu w360091 ((v.2 : ℕ) + 1) le_rfl)
    simp only [w944057]
    push_cast
    nlinarith [mul_nonneg hvAux hq]
  · have h1 := Coeff3.mul hm2Aux (w853733 p L v.1) (Coeff3.pow hm2Aux hε (p ^ m - etaleLam v.1)) ((v.2 : ℕ) + 1) hk
    rw [w480562] at h1
    refine w767254 _ ?_ h1
    simp only [w944057]
    push_cast
    nlinarith [mul_nonneg hvAux hq]

end Weights

section Lemmas

variable (p : ℕ) [Fact p.Prime]

theorem w963829 (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e  %  (p : ℤ) ^ m).toNat  %  p ^ m = 1  %  p ^ m := by
  have hp := (Fact.out : p.Prime)
  have hpmAux : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e  %  (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e  %  (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpmAux.ne')
  have hcop : Nat.Coprime (e  %  (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e  %  (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e  %  (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem w454411 {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (w125640 p i₀) b ≤ Finsupp.weight (w944057 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold w125640 w944057
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem w229487 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * w944057 p v) b = 3 * Finsupp.weight (w944057 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem w759052 {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ w384247 w x) : map g P ∈ w384247 w x :=
  (w367075 w).2 fun b hb => (w367075 w).1 h b (support_map_subset g P hb)

theorem w584637 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this

theorem w322721 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (inlE p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [inlE, h0]
  · simp only [inlE, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]

end Lemmas

end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w442344

open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.w008858 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w442344 in
theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w726493 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w729504 p K := by
  intro p _ K _ _
  unfold Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w729504 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w442344 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w735239
  intro wittVector_115 hconstAux R _ _ s m W V q hqV hqW e i₀ N he hNatBd
  obtain ⟨hc1, hc2Aux, hc3⟩ := Arithmetic.submoduleMatrix.elim2.w193775 p K s m R e i₀ q
  have w082384 : PolyH (w944057 p) W (w537215 p R m e i₀ q) := hc1 W hqW
  have w776453 : PolyH (w125640 p i₀) (min N W) (w537215 p R m e i₀ q) := fun b hb =>
    le_min (hNatBd b hb) ((w454411 p i₀ b).trans (w082384 b hb))
  obtain ⟨etaleLam, het⟩ : ∃ etaleLam : Fin s → ℕ, ∀ i, etaleLam i = (e i  %  (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', heAux⟩ := w963829 p m (e i₀) he
  rw [← het] at heAux
  haveI : CharP (MvPolynomial (w650207 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (w650207 s m) R,
      ∀ v, G v = map (algebraMap K R) (w617463 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (w537215 p R m e i₀ q).support, C ((w537215 p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : w650207 s m) ^ (min N W - Finsupp.weight (w125640 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have htermA : C ((w537215 p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : w650207 s m) ^ (min N W - Finsupp.weight (w125640 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((w537215 p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : w650207 s m) ^ (min N W - Finsupp.weight (w125640 p i₀) b) *
            ∏ v ∈ b.support, w617463 p K i₀ e' etaleLam v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [htermA, coeff_C_mul, coeff_map, mul_comm ((w537215 p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (hc2Aux V hqV b)
  · rw [← w134677]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have w723505 : ∀ v, G v ∈ w384247 (w112940 p (s := s) (m := m)) ((3 * w944057 p v : ℕ) : ℤ) := fun v => by
      rw [hG]
      exact w759052 (algebraMap K R) _ (w751131 p K i₀ e' etaleLam v)
    have hprodA := w756350 (fun v => 3 * w944057 p v) (w112940 p (s := s) (m := m)) G w723505 b
    have hX := w797579 (w883223 (R := R) (w112940 p (s := s) (m := m)))
      (w816979 (R := R) (w112940 p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (w125640 p i₀) b)
    have h := (w883223 (R := R) _).mul ((w883223 (R := R) _).mul
      (w734590 (w112940 p (s := s) (m := m)) ((w537215 p R m e i₀ q).coeff b)) hX) hprodA
    refine w767254 _ ?_ h
    have h2 := w082384 b hb
    have h3 : min N W - Finsupp.weight (w125640 p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : w112940 p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [w112940]
    rw [w229487 p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have ht1Aux : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have hpmAux : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, etaleLam i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) hpmAux
      have h2 := Int.emod_nonneg (e i) hpmAux.ne'
      have h3 : ((etaleLam i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (w650207 s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (w617962 p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have hn0Aux : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, wittEqCoeff, pow_zero, pow_one, ht1Aux]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [ToIZero.coeff24, hn0Aux, one_pow]
    have hU0Aux : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [wittEqCoeff, pow_zero, pow_one, mul_comm, ha]
    have hz0Aux : w617962 p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [w617962]
    have w000959 : WittVector.truncate (m + 1) (WittVector.map φ (w895692 p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [w895692, w345637]
      refine w322721 p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [w617962]
      · rw [hφ]; simp [w617962]
    have hTn : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (w996479 p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [w996479, w345637]
      refine w322721 p _ _ (n i) ?_ fun j => ?_
      · rw [hn0Aux, map_one]
      · rw [hn, wittEqCoeff, hφ]; simp [w617962]
    have w477122 : ∀ v : Fin s × Fin m, φ (w617463 p K i₀ e' etaleLam v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold w617463
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine w584637 p ?_ hk
        simp only [map_mul, map_pow, w000959, hTn]
      · rw [← WittVector.map_coeff]
        refine w584637 p ?_ hk
        simp only [map_mul, map_pow, hTn]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (w617463 p K i₀ e' etaleLam v)
        else φ (w617463 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
    have w405861 : ∀ v, eval₂ f.toRingHom (w617962 p u u' t) (G v) = φ (w617463 p K i₀ e' etaleLam v) := fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have w312585 : ∀ v, w617962 p (m := m) u u' t (Sum.inl (none, 0)) ^ w125640 p i₀ v * y v =
        eval₂ f.toRingHom (w617962 p u u' t) (G v) := fun v => by
      rw [w405861, hz0Aux, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, w125640, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, w125640, if_neg h, pow_zero, one_mul]
    have hH := hconstAux R A (Fin s × Fin m) (w650207 s m) f.toRingHom (w125640 p i₀) (min N W)
      (w537215 p R m e i₀ q) y G (w617962 p u u' t) (Sum.inl (none, 0)) w776453 w312585
    rw [hz0Aux] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c) (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (inlE p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine w322721 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hU0Aux, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, w477122, if_pos rfl, mul_assoc, wittEqCoeff]
    have w021286 : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (inlE p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - etaleLam i')) := fun i' hi' => by
      refine w322721 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hn0Aux, ToIZero.coeff24, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', w477122, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i *
          (if i = i₀ then 1 else inlE p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * etaleLam i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul, map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [ToIZero.wittVec9 (hn0Aux i₀) (e' * etaleLam i₀), heAux, ← ToIZero.wittVec9 (hn0Aux i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = etaleLam i + (p ^ m - etaleLam i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i * inlE p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ etaleLam i *
                (n i * (n i₀ ^ e') ^ (p ^ m - etaleLam i))) := by
              simp only [map_mul, map_pow, hV0, w021286 i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i *
                (n i₀ ^ e') ^ (etaleLam i + (p ^ m - etaleLam i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1)) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i),
                wittEqOne hε0, mul_one]
    have hN := wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [wittEqCoeff, WittVector.mul_coeff_zero, wittEqCoeff, ToIZero.coeff24, hU0Aux] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * ht1Aux i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by rw [wittEqCoeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ etaleLam i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (w584637 p hT hk).symm
end
end

/- P.M12010 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w030099
open Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open scoped TensorProduct

section weights
variable {σ τ R : Type} [CommRing R]

theorem finsupp6 (w : τ → ℕ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f a) = Finsupp.weight (w ∘ f) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem monomialAux_2 {w : σ → ℕ} {N : ℕ} {a : σ →₀ ℕ} (h : Finsupp.weight w a ≤ N) (c : R) :
    PolyH w N (monomial a c) := fun b hb => by
  classical
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  exact h

theorem renameA {w : τ → ℕ} (f : σ → τ) {N : ℕ} {P : MvPolynomial σ R} (h : PolyH (w ∘ f) N P) :
    PolyH w N (rename f P) := by
  rw [P.as_sum, map_sum]
  refine PolyH.mprA fun b hb => ?_
  rw [rename_monomial]
  exact monomialAux_2 (by rw [finsupp6]; exact h b hb) _

theorem w732487 (P : MvPolynomial σ R) : PolyH (0 : σ → ℕ) 0 P := fun a _ => by
  simp [Finsupp.weight_apply]

theorem w627642 {D : ℕ} {P : MvPolynomial σ R} (h : P.totalDegree ≤ D) :
    PolyH (1 : σ → ℕ) D P := fun b hb => by
  have := (le_totalDegree hb).trans h
  simpa [Finsupp.weight_apply] using this
theorem w889084 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) :
    (P.map f).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)

end weights

section lift
variable {K : Type} [Field K] {R G τ : Type} [CommRing R] [Algebra K R]

theorem w598179 (gen : G → R) (D κ : ℕ) (w : τ → ℕ) (w358701 : MvPolynomial τ R)
    (hc : ∀ a, w358701.coeff a ∈ (restrictTotalDegree G K D).map (aeval gen).toLinearMap) (hw : PolyH w κ w358701) :
    ∃ R' : MvPolynomial (G ⊕ τ) K, PolyH (Sum.elim 1 0) D R' ∧ PolyH (Sum.elim 0 w) κ R' ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (y : τ → A),
        aeval (Sum.elim (fun x => f (gen x)) y) R' = eval₂ f.toRingHom y w358701 := by
  choose L hL hLe using fun a => Submodule.mem_map.1 (hc a)
  refine ⟨∑ a ∈ w358701.support, rename Sum.inl (L a) * rename Sum.inr (monomial a 1), ?_, ?_, ?_⟩
  · refine PolyH.mprA fun a _ => ?_
    have h1 : PolyH (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inl) D (L a) := by
      rw [Sum.elim_comp_inl]
      exact w627642 ((mem_restrictTotalDegree _ _ _).1 (hL a))
    have h2 : PolyH (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inr) 0 (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact w732487 _
    simpa using (renameA Sum.inl h1).mul (renameA Sum.inr h2)
  · refine PolyH.mprA fun a ha => ?_
    have h1 : PolyH (Sum.elim (0 : G → ℕ) w ∘ Sum.inl) 0 (L a) := by
      rw [Sum.elim_comp_inl]
      exact w732487 _
    have h2 : PolyH (Sum.elim (0 : G → ℕ) w ∘ Sum.inr) κ (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact monomialAux_2 (hw a ha) _
    simpa using (renameA Sum.inl h1).mul (renameA Sum.inr h2)
  · intro A _ _ f y
    rw [eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, map_one,
      one_mul, ← comp_aeval_apply, ← hLe a]
    rfl
end lift

section level
variable {p : ℕ} [Fact p.Prime]

theorem w973222 {S : Type} [CommRing S] {n : ℕ} (x : TruncatedWittVector p n S) :
    WittVector.truncate n x.out = x :=
  TruncatedWittVector.truncateFun_out x

theorem w225955 {S : Type} [CommRing S] {m : ℕ} (x : TruncatedWittVector p (m + 1) S) :
    x.out.coeff 0 = x.coeff 0 := by
  simpa using TruncatedWittVector.coeff_out x 0

theorem w012442 {S : Type} [CommRing S] {m : ℕ} (x : WittVector p S) :
    (WittVector.truncate (m + 1) x).coeff 0 = x.coeff 0 := by
  rw [WittVector.coeff_truncate]
  rfl

variable (p) in
def depthAux_2 (S : Type) [CommRing S] (m : ℕ) : TruncatedWittVector p (m + 1) S →+* S where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := S) (m + 1)), w012442, WittVector.one_coeff_zero]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_mul, w012442, w012442, w012442, WittVector.mul_coeff_zero]
  map_zero' := TruncatedWittVector.coeff_zero p (m + 1) S 0
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_add, w012442, w012442, w012442, WittVector.add_coeff_zero]
end level

section frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Algebra Λ K] {s g ρ : ℕ}

variable (K) in
abbrev v245830 : 𝒜 →ₐ[Λ] K ⊗[Λ] 𝒜 := Algebra.TensorProduct.includeRight

theorem w095049 {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    eval₂ ((algebraMap K (K ⊗[Λ] 𝒜)).comp (algebraMap Λ K)) (fun i => v245830 (Λ := Λ) K (y i)) P = v245830 K (aeval y P) := by
  rw [comp_aeval_apply, aeval_def]
  congr 1

theorem w645512 {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aeval (fun i => v245830 (Λ := Λ) K (y i)) (P.map (algebraMap Λ K)) = v245830 K (aeval y P) := by
  rw [aeval_def, eval₂_map, w095049]

theorem w580013 (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {ν : Type}
    (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    w733208 p K (fun i => v245830 (Λ := Λ) K (y i)) (P.map σ) = v245830 K (aeval y P) := by
  rw [w733208, eval₂_map, ← w095049]
  congr 1
  exact RingHom.ext fun c => by
    show algebraMap K (K ⊗[Λ] 𝒜) ((σ c).coeff 0) = algebraMap K (K ⊗[Λ] 𝒜) (algebraMap Λ K c)
    rw [hσ]

theorem w426827 (M : w875186 Λ 𝒜 s g ρ G B) (β : B) :
    (fun o : Option (Fin s) => o.elim (v245830 (Λ := Λ) K (M.gen (M.fr (M.par β) (M.pos β))))
      fun i => v245830 (Λ := Λ) K (M.gen (M.fr β i))) =
      fun o => v245830 (Λ := Λ) K (M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β))) := by
  funext o
  cases o <;> rfl

def w416623 (M : w875186 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : TotalTop K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, v245830 K (M.gen x) ∈ Φ.F 1) : v370472 p K Φ g B where
  ξ β i := v245830 K (M.gen (M.fr β i))
  finIdx β i := v245830 K (M.gen (M.fr' β i))
  inv β i := ⟨by rw [← map_mul, M.inv, map_one], hgen _, hgen _⟩
  root := M.root
  par := M.par
  rk := M.rk
  w768924 := M.w768924
  w947049 := M.w947049
  pos := M.pos
  E β h :=
    { i₀ := M.pos β
      P := (M.P β).map σ
      u := v245830 K (M.gen (M.u β))
      u' := v245830 K (M.gen (M.u' β))
      deg := (w889084 _ _).trans_lt (M.deg β)
      mem := ⟨hgen _, fun _ => hgen _, hgen _, hgen _⟩
      zero := by rw [w426827, w580013 σ hσ, (M.rel β h).1, map_zero]
      hu := by rw [w426827, pderiv_map, w580013 σ hσ, ← map_mul, (M.rel β h).2.1, map_one]
      hu' := by rw [w426827, pderiv_map, w580013 σ hσ, ← map_mul, (M.rel β h).2.2, map_one] }
  step β h := ⟨(M.step β h).1, rfl, fun i hi => by simp only [(M.step β h).2 i hi]⟩
  jac β := v245830 K (M.jac β)
  w075627 := by rw [M.w075627, map_one]
  w270071 β h := by
    have key : M.jac β = M.jac (M.par β) * -(M.gen (M.u β) *
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β))) := by
      linear_combination (-M.jac β) * (M.rel β h).2.2 +
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β)) * M.w270071 β h
    show v245830 K (M.jac β) = v245830 K (M.jac (M.par β)) * -(v245830 K (M.gen (M.u β)) *
      w733208 p K (fun o : Option (Fin s) => o.elim (v245830 K (M.gen (M.fr (M.par β) (M.pos β))))
        fun i => v245830 K (M.gen (M.fr β i))) (pderiv (some (M.pos β)) ((M.P β).map σ)))
    rw [w426827, pderiv_map, w580013 σ hσ, key, map_mul, map_neg, map_mul]

theorem w823435 (S : Type) [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S]
    (φ : 𝒜 →ₐ[Λ] S) (a : 𝒜) : AlgHom.liftEquiv Λ K 𝒜 S φ (v245830 K a) = φ a := by
  show AlgHom.liftEquiv Λ K 𝒜 S φ ((1 : K) ⊗ₜ[Λ] a) = φ a
  rw [AlgHom.liftEquiv_tmul, one_smul]

def w961151 (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) (S : Type)
    [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (m : ℕ)
    (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    𝒜 →ₐ[Λ] S :=
  { (depthAux_2 p S m).comp χ with
    commutes' := fun c => by
      show depthAux_2 p S m (χ (algebraMap Λ 𝒜 c)) = algebraMap Λ S c
      rw [hχ, IsScalarTower.algebraMap_apply Λ K S, hσ]
      exact (w012442 _).trans (WittVector.map_coeff _ _ _) }

def w452128 (M : w875186 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : TotalTop K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, v245830 K (M.gen x) ∈ Φ.F 1) (m : ℕ) (S : Type) [CommRing S]
    [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    (w416623 M σ hσ Φ hgen).Pt p K m S where
  f := AlgHom.liftEquiv Λ K 𝒜 S (w961151 σ hσ S m χ hχ)
  x β i := (χ (M.gen (M.fr β i))).out
  subMemL β i := by
    rw [w225955]
    exact (w823435 (K := K) S (w961151 σ hσ S m χ hχ) (M.gen (M.fr β i))).symm
  statement_eq_proof_type β hβ i hi j _ := by
    show (χ (M.gen (M.fr (M.par β) i))).out.coeff j = (χ (M.gen (M.fr β i))).out.coeff j
    rw [(M.step β hβ).2 i hi]
  rel β h j hj := by
    have h2 : (⇑(WittVector.truncate (m + 1)) ∘ fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out) =
        ⇑χ ∘ fun o => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)) := by
      funext o
      cases o <;> exact w973222 _
    have h1 : (WittVector.truncate (m + 1)).comp ((WVD.coeffEqSupp p K S).comp σ) = χ.comp (algebraMap Λ 𝒜) :=
      RingHom.ext fun c => (hχ c).symm
    have ht : WittVector.truncate (m + 1) (wittVec22 p K (fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out)
        ((M.P β).map σ)) = 0 := by
      rw [wittVec22, eval₂_map, eval₂_comp_left, h1, h2, ← eval₂_comp_left, ← aeval_def, (M.rel β h).1, map_zero]
    have := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at this
    exact this

theorem w277244 (M : w875186 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K)
    (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {H : ℕ} (Φ : TotalTop K (K ⊗[Λ] 𝒜) s H)
    (hΦ : ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval fun x => v245830 K (M.gen x)).toLinearMap)
    (hgen : ∀ x, v245830 K (M.gen x) ∈ Φ.F 1) {l m D κ κ' : ℕ} (Q : psIdl K fun _ : Fin s => m + 1)
    (q : w632181 (K ⊗[Λ] 𝒜) s m) (β : B) {e : Fin s → ℤ} {ε N : ℕ}
    (hQ : ∀ (A : Type) [CommRing A] [Algebra K A] (z : (w416623 M σ hσ Φ hgen).Pt p K m A),
      APF.PPM.WCP.ev K _ (z.x (w416623 M σ hσ Φ hgen).root) Q =
        z.f ((w416623 M σ hσ Φ hgen).jac β * ∏ i, (w416623 M σ hσ Φ hgen).ξ β i) ^ (l * p ^ m) *
          eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) *
            z.f ((w416623 M σ hσ Φ hgen).finIdx β v.1) ^ p ^ (v.2 + 1 : ℕ)) q)
    (hCF : w735239 p K (Φ.F D) κ q e ε N) (hκ : κ ≤ κ') : M.w615009 p K σ l m D κ' Q β e ε N := by
  obtain ⟨w358701, w797648, hIsGtOne, w325312⟩ := hCF
  obtain ⟨R', w915784, w615538, w619919⟩ := w598179 (fun x => v245830 K (M.gen x)) D κ (w112940 p) w358701
    (fun a => hΦ D ▸ w797648 a) hIsGtOne
  refine ⟨R', w915784, w615538.mono hκ, ?_⟩
  intro S _ _ χ u u' t hχ hu ht hx
  letI : Algebra Λ S := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
  haveI : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z := w452128 M σ hσ Φ hgen m S χ hχ
  have hf : ∀ a, z.f (v245830 K a) = (χ a).coeff 0 := fun a =>
    w823435 (K := K) S (w961151 σ hσ S m χ hχ) a
  have hinv : ∀ i, ((χ (M.gen (M.fr β i))).out).coeff 0 * z.f (v245830 K (M.gen (M.fr' β i))) = 1 := fun i => by
    rw [w225955, hf]
    show depthAux_2 p S m (χ _) * depthAux_2 p S m (χ _) = 1
    rw [← map_mul, ← map_mul, M.inv, map_one, map_one]
  have hxj : ∀ i, ∀ j ≤ m, ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat).coeff j =
      (u ^ (e i).toNat * u' i).coeff j := fun i j hj => by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩)
      (show WittVector.truncate (m + 1) ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat) =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i) by rw [map_mul, map_pow, w973222, hx i])
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
  have w003287 := w325312 S z.f (fun i => (χ (M.gen (M.fr β i))).out) u' u
    (fun i => z.f (v245830 K (M.gen (M.fr' β i)))) t hinv hu ht hxj
  have w402477 : z.f ((w416623 M σ hσ Φ hgen).jac β * ∏ i, (w416623 M σ hσ Φ hgen).ξ β i) = (χ (M.exMatTr β)).coeff 0 := by
    rw [← hf]
    show z.f (v245830 K (M.jac β) * ∏ i, v245830 K (M.gen (M.fr β i))) = z.f (v245830 K (M.jac β * ∏ i, M.gen (M.fr β i)))
    rw [map_mul (v245830 K), map_prod]
  have hzQ : APF.PPM.WCP.ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      (χ (M.exMatTr β)).coeff 0 ^ (l * p ^ m) * eval₂ z.f.toRingHom (fun v => ((χ (M.gen (M.fr β v.1))).out).coeff (v.2 + 1) *
        z.f (v245830 K (M.gen (M.fr' β v.1))) ^ p ^ (v.2 + 1 : ℕ)) q := by
    rw [← w402477]
    exact hQ S z
  have hG : (fun a => (χ (M.gen a)).coeff 0) = fun a => z.f (v245830 K (M.gen a)) := funext fun a => (hf _).symm
  rw [hzQ, hG, w619919 S z.f (w617962 p u u' t), ← w003287]
  ring

end frames

theorem w068539 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w169707 p K := by
  intro p _ K _ _ w570170 w884265 w922695 w850257 w222301 Λ 𝒜 G B _ _ _ _ _ s g ρ l c' M σ hs hl hc'
  letI : Algebra Λ K := ((WittVector.constantCoeff (p := p) (R := K)).comp σ).toAlgebra
  have hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0 := fun _ => rfl
  have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.deg M.root)
  obtain ⟨Φ, hΦ⟩ := w222301 s g ρ (K ⊗[Λ] 𝒜) G (fun i => v245830 K (M.gen (M.fr M.root i))) (fun x => v245830 K (M.gen x))
    (M.δ.map (algebraMap Λ K)) (fun a => v245830 K (M.ω a)) (by rw [M.w692732, map_one])
    (by rw [w645512]; exact M.w657911.1.map _)
    ((w889084 _ _).trans M.w657911.2) hg (fun x a => by
      obtain ⟨μ, hμ, heq⟩ := M.table x a
      refine ⟨fun b => (μ b).map (algebraMap Λ K),
        fun b => (w889084 _ _).trans (hμ b), ?_⟩
      simp only [w645512]
      rw [← map_mul, ← map_mul, heq, map_sum]
      simp only [map_mul])
  have hgen : ∀ x, v245830 K (M.gen x) ∈ Φ.F 1 := fun x => by
    rw [hΦ]
    exact ⟨X x, (mem_restrictTotalDegree _ _ _).2 (by rw [totalDegree_X]), by simp⟩
  obtain ⟨Q, q, hAevalGtElim, w382668, hq, htRank⟩ := w570170 s g ((ρ + 1) * g ^ s) l c' B (K ⊗[Λ] 𝒜) Φ (w416623 M σ hσ Φ hgen) hs hg
    (by positivity) hl hc'
  refine ⟨Q, hAevalGtElim, w382668, fun β => ?_⟩
  obtain ⟨hqc, hqW, w814094⟩ := hq β
  have w597734 := fun (A : Type) [CommRing A] [Algebra K A] (z : (w416623 M σ hσ Φ hgen).Pt p K (2 ^ l) A) => htRank A z β
  refine ⟨w277244 M σ hσ Φ hΦ hgen Q (q β) β w597734 (w884265 _ s _ _ _ (q β) hqc hqW) ?_,
    fun e he => ?_, fun e => w277244 M σ hσ Φ hΦ hgen Q (q β) β w597734
      (w850257 _ s _ _ _ (q β) hqc hqW e) ?_⟩
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]
  · obtain ⟨i₀, hi₀⟩ := he
    have h := w922695 _ s _ _ _ (q β) hqc hqW e i₀ _ hi₀ (w814094 e i₀)
    have hminAux : ∀ a b c : ℕ, min (a * c) (b * c) = min a b * c := fun a b c => by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, min_eq_left (Nat.mul_le_mul_right c hab)]
      · rw [min_eq_right hab, min_eq_right (Nat.mul_le_mul_right c hab)]
    rw [hminAux] at h
    exact w277244 M σ hσ Φ hΦ hgen Q (q β) β w597734 h (le_of_eq (by ring))
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]

end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w030099
end
end

/- P.M23004 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w442163
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.w008858

variable (p : ℕ) [Fact p.Prime]

abbrev w597187 (s m : ℕ) := Option (Fin s) × Fin m

def w668647 {s m : ℕ} (v : w597187 s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

def w182446 {s m : ℕ} (v : w597187 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

def w918226 {A : Type} [CommRing A] {s m : ℕ} (y : w597187 s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  inlE p 1 (fun j => y (none, j)) ^ n * inlE p 1 (fun j => y (some i, j))

def w762119 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (w597187 s m) R :=
  (w918226 p (X : w597187 s m → MvPolynomial (w597187 s m) R) (e v.1  %  (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)

def w652437 (R : Type) [CommRing R] {s m : ℕ} : w597187 s m → MvPolynomial (w650207 s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def w003594 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A) (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : w597187 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

def w721808 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : w632181 R s m) :
    MvPolynomial (w650207 s m) R :=
  ∑ b ∈ (aeval (w762119 p R e) q).support, C ((aeval (w762119 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (w182446 p) b) * ∏ v ∈ b.support, w652437 p R v ^ b v

theorem w583058 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : (inlE p x₀ y).coeff 0 = x₀ := by
  simp [inlE]

theorem w076143 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ} (h : j < m) :
    (inlE p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [inlE, h]

theorem w332148 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem w460992 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ} (y : w597187 s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (w918226 p y n i) = w918226 p (fun v => g (y v)) n i := by
  simp [w918226, w345637]

theorem w833543 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    Coeff3 (w883223 (R := R) (w668647 p (s := s) (m := m))) 0 m
      (inlE p (A := MvPolynomial (w597187 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlE] using (w883223 (R := R) (w668647 p (s := s) (m := m))).one
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs with h
    · refine w767254 _ (le_of_eq ?_) (w816979 (R := R) (w668647 p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [w668647]
      push_cast
      ring
    · exact zero_mem _

theorem w741450 {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (w597187 s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : w762119 p R e v ∈ w384247 (w668647 p) (w944057 p v : ℤ) := by
  have hm := w767254 (R := R) (w668647 p (s := s) (m := m))
  have h : Coeff3 (w883223 (R := R) (w668647 p (s := s) (m := m))) 0 m
      (w918226 p (X : w597187 s m → MvPolynomial (w597187 s m) R) (e v.1  %  (p : ℤ) ^ m).toNat v.1) := by
    unfold w918226
    simpa only [add_zero] using
      Coeff3.mul hm (Coeff3.pow hm (w833543 p none) _) (w833543 p (some v.1))
  have hvAux := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [w944057]
  push_cast
  ring

theorem w861456 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : w632181 R s m) (hq : PolyH (w944057 p) W q) : PolyH (w668647 p) W (aeval (w762119 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (w597187 s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (w597187 s m) R)).injective p
    rw [← w134677] at hq ⊢
    exact w066292 _ _ _ (fun v => w741450 p e v) hq

theorem w952101 {s m : ℕ} (b : w597187 s m →₀ ℕ) :
    Finsupp.weight (w182446 p) b ≤ Finsupp.weight (w668647 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, w182446, w668647]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem w958029 {K R σ : Type} [Field K] [CommRing R] [Algebra K R] (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

theorem w942708 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : w632181 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : w597187 s m →₀ ℕ) :
    (aeval (w762119 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      w762119 p R e v ∈ (MvPolynomial.map (σ := w597187 s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨w762119 p K e v, by
      unfold w762119
      rw [← WittVector.map_coeff, w460992]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : (c.prod fun v k => w762119 p R e v ^ k) ∈
      (MvPolynomial.map (σ := w597187 s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, w762119 p R e v ^ c v) ∈ _)
  exact w958029 V (hq c) hprodA b

theorem w624246 {R : Type} [CommRing R] {s m : ℕ} (v : w597187 s m) :
    w652437 p R v ∈ w384247 (w112940 p) ((2 * w182446 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine w767254 _ (Nat.cast_le.2 ?_) (w816979 (R := R) (w112940 p) (Sum.inl (none, j.succ)))
    simp only [w112940, w182446, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (w883223 (R := R) (w112940 p (s := s) (m := m))).mul
      (w797579 (w883223 (R := R) (w112940 p (s := s) (m := m)))
        (w816979 (R := R) (w112940 p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (w816979 (R := R) (w112940 p) (Sum.inl (some i, j.succ)))
    refine w767254 _ (le_of_eq ?_) h
    simp only [w112940, w182446, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

theorem w441841 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : w632181 R s m) (hq : PolyH (w944057 p) W q) : PolyH (w112940 p) (2 * W) (w721808 p R W e q) := by
  classical
  have hq'' := w861456 p K e q hq
  rw [← w134677]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (w182446 p) b ≤ W := (w952101 p b).trans (hq'' b hb)
  have hG := w756350 (fun v => 2 * w182446 p v) (w112940 p) (w652437 p R) (w624246 p) b
  rw [Finsupp.prod] at hG
  have h := (w883223 (w112940 p)).mul ((w883223 (w112940 p)).mul
    (w734590 (w112940 p) ((aeval (w762119 p R e) q).coeff b))
    (w797579 (w883223 (w112940 p)) (w816979 (R := R) (w112940 p) (Sum.inl (none, 0) : w650207 s m))
      (W - Finsupp.weight (w182446 p) b))) hG
  refine w767254 (w112940 p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * w182446 p v) b = 2 * Finsupp.weight (w182446 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : w112940 p (Sum.inl (none, 0) : w650207 s m) = 1 := by simp [w112940]
  have w159720 : (Finsupp.weight (w182446 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith

theorem w687819 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ)
    (q : w632181 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : w650207 s m →₀ ℕ) :
    (w721808 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : w650207 s m,
      (X v : MvPolynomial (w650207 s m) R) ∈ (MvPolynomial.map (σ := w650207 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : w597187 s m,
      w652437 p R v ∈ (MvPolynomial.map (σ := w650207 s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [w652437]
      exact hX _
    · simp only [w652437]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [w721808, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact w958029 V (w942708 p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

theorem w776651 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : w632181 R s m)
    (f : R →+* A) (y : w597187 s m → A) :
    eval₂ f y (aeval (w762119 p R e) q) =
      eval₂ f (fun v => (w918226 p y (e v.1  %  (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (w597187 s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (w762119 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, w762119]
  rw [← WittVector.map_coeff, w460992]
  simp

theorem w794113 {A : Type} [CommRing A] {x₀ x' u₀ w060660 a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * w060660 = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * w060660) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

theorem w373296 {A : Type} [CommRing A] [CharP A p] (wittVector_115 : v704209 p) {s m : ℕ} (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (w918226 p (w003594 p (m := m) u u' a fun i => t i * a) (e i  %  (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (inlE p 1 fun j => w003594 p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [WVD.wittIffCoeff]
    intro j hj
    rw [WVD.wittEqCoeff]
    rcases j with _ | j
    · rw [w583058, pow_zero, pow_one]
      linear_combination -ha
    · rw [w076143 p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (inlE p 1 fun j => w003594 p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [WVD.wittIffCoeff]
    intro j hj
    rw [WVD.wittEqCoeff]
    rcases j with _ | j
    · rw [w583058, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [w076143 p _ _ (by omega : j < m)]
      rfl
  have htrAux : WittVector.truncate (m + 1)
      (w918226 p (w003594 p (m := m) u u' a fun i => t i * a) (e i  %  (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i  %  (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [w918226, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat = u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, w332148, w332148] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a := w794113 (hx i) ha (ht i) h0
  rw [WVD.wittIffCoeff.1 htrAux n hn, ← hc, ← wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    WVD.wittEqCoeff]

theorem w806126 {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1) (v : w597187 s m) :
    w617962 p (m := m) u u' t (Sum.inl (none, 0)) ^ w182446 p v * w003594 p u u' a (fun i => t i * a) v =
      eval₂ f (w617962 p u u' t) (w652437 p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [w652437, w003594, w182446, eval₂_X, w617962, Sum.elim_inl, Option.elim_none, Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [w652437, w003594, w182446, eval₂_mul, eval₂_pow, eval₂_X, w617962, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h

end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w442163

open MvPolynomial Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w442163 in
theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w338110 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w016976 p K := by
  intro p _ K _ _ wittVector_115 w815617 R _ _ s m W V q hV hW e
  unfold Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w735239
  refine ⟨w721808 p R W e q, w687819 p e q V hV, w441841 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w617962 p u u' t (Sum.inl (none, 0) : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w650207 s m) = u.coeff 0 := by
    simp [Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w617962]
  have key := w815617 R A (w597187 s m) (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w650207 s m) f.toRingHom (w182446 p) W
    (aeval (w762119 p R e) q) (w003594 p u u' a fun i => t i * a) (w652437 p R) (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w617962 p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (w952101 p b).trans (w861456 p K e q hW b hb))
    (w806126 p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [w721808]
  refine Eq.trans ?_ key
  rw [w776651]
  congr 2
  funext v
  rw [w373296 p wittVector_115 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt), mul_comm]
end
end

/- P.M15438 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial Arithmetic.submoduleMatrix.elim2

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s ρ : ℕ}

def w484003 (N : ℕ) (n : Fin s → Fin (N + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (n i : ℕ)

theorem w572210 (N : ℕ) (n : Fin s → Fin (N + 1)) (i : Fin s) : w484003 N n i ≤ N :=
  Nat.lt_succ_iff.1 (n i).2

def w438559 (T : Fin s → R) (ω : Fin (ρ + 1) → R) (N : ℕ) : Submodule K R :=
  Submodule.span K (Set.range fun nb : (Fin s → Fin (N + 1)) × Fin (ρ + 1) =>
    aeval T (monomial (w484003 N nb.1) (1 : K)) * ω nb.2)

theorem w673091 (T : Fin s → R) (ω : Fin (ρ + 1) → R) (N : ℕ) :
    Module.finrank K (w438559 (K := K) T ω N) ≤ (ρ + 1) * (N + 1) ^ s := by
  refine (finrank_range_le_card (R := K) _).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [mul_comm]

instance (T : Fin s → R) (ω : Fin (ρ + 1) → R) (N : ℕ) :
    FiniteDimensional K (w438559 (K := K) T ω N) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

theorem w618268 (T : Fin s → R) (ω : Fin (ρ + 1) → R) {N : ℕ} {n : Fin s →₀ ℕ}
    (hn : ∀ i, n i ≤ N) (c : K) (b : Fin (ρ + 1)) :
    aeval T (monomial n c) * ω b ∈ w438559 (K := K) T ω N := by
  have hmem : aeval T (monomial n (1 : K)) * ω b ∈ w438559 (K := K) T ω N := by
    refine Submodule.subset_span ⟨(fun i => ⟨n i, Nat.lt_succ_of_le (hn i)⟩, b), ?_⟩
    have h : w484003 N (fun i => (⟨n i, Nat.lt_succ_of_le (hn i)⟩ : Fin (N + 1))) = n := by
      ext i
      simp [w484003]
    simp only [h]
  rw [show monomial n c = c • monomial n (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, smul_mul_assoc]
  exact Submodule.smul_mem _ c hmem

theorem w171546 (T : Fin s → R) (ω : Fin (ρ + 1) → R) {Q : MvPolynomial (Fin s) K}
    {M N : ℕ} (hQ : Q.totalDegree ≤ M) {n : Fin s →₀ ℕ} (hn : ∀ i, n i ≤ N) (b : Fin (ρ + 1)) :
    aeval T Q * (aeval T (monomial n (1 : K)) * ω b) ∈ w438559 (K := K) T ω (N + M) := by
  rw [Q.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [← mul_assoc, ← map_mul, monomial_mul_monomial, mul_one]
  refine w618268 (K := K) T ω (fun i => ?_) _ b
  have h1 : m i ≤ M := ((Finsupp.le_degree i m).trans (le_totalDegree hm)).trans hQ
  rw [Finsupp.add_apply]
  have h2 := hn i
  omega

theorem w885491 (T : Fin s → R) (ω : Fin (ρ + 1) → R) {Q : MvPolynomial (Fin s) K}
    {M N : ℕ} (hQ : Q.totalDegree ≤ M) {w : R} (hw : w ∈ w438559 (K := K) T ω N) :
    aeval T Q * w ∈ w438559 (K := K) T ω (N + M) := by
  have h : w438559 (K := K) T ω N ≤
      (w438559 (K := K) T ω (N + M)).comap (LinearMap.mulLeft K (aeval T Q)) := by
    rw [w438559, Submodule.span_le]
    rintro _ ⟨⟨n, b⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    exact w171546 T ω hQ (w572210 N n) b
  exact Submodule.mem_comap.1 (h hw)

theorem w364362 {G : Type} (T : Fin s → R) (gen : G → R) (δ : MvPolynomial (Fin s) K)
    (ω : Fin (ρ + 1) → R) {g : ℕ}
    (w434411 : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
      aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) (x : G) {N : ℕ} {w : R}
    (hw : w ∈ w438559 (K := K) T ω N) : aeval T δ * gen x * w ∈ w438559 (K := K) T ω (N + g) := by
  have h : w438559 (K := K) T ω N ≤
      (w438559 (K := K) T ω (N + g)).comap (LinearMap.mulLeft K (aeval T δ * gen x)) := by
    rw [w438559, Submodule.span_le]
    rintro _ ⟨⟨n, b⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    obtain ⟨μ, hμ, heq⟩ := w434411 x b
    rw [mul_left_comm, heq, Finset.mul_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [mul_left_comm]
    exact w171546 T ω (hμ c) (w572210 N n) c
  exact Submodule.mem_comap.1 (h hw)

theorem w475954 {G : Type} (T : Fin s → R) (gen : G → R)
    (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R) (hω : ω 0 = 1) {g : ℕ}
    (w434411 : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
      aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) :
    ∀ (n : ℕ) (e : G →₀ ℕ), e.degree = n →
      aeval T δ ^ n * aeval gen (monomial e (1 : K)) ∈ w438559 (K := K) T ω (g * n) := by
  intro n
  induction n with
  | zero =>
    intro e he
    rw [(Finsupp.degree_eq_zero_iff e).1 he]
    have h := w618268 (K := K) T ω (N := 0) (n := 0) (fun _ => le_rfl) 1 0
    simpa [hω] using h
  | succ n ih =>
    intro e he
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [map_zero] at he
      exact Nat.succ_ne_zero n he.symm
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 he0
    have hle : Finsupp.single x 1 ≤ e := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx)
    have hsplit : e - Finsupp.single x 1 + Finsupp.single x 1 = e := tsub_add_cancel_of_le hle
    have hdegAux : (e - Finsupp.single x 1).degree = n := by
      have h := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single, he] at h
      omega
    have h := w364362 T gen δ ω w434411 x (ih _ hdegAux)
    rw [← hsplit, monomial_add_single, pow_one, map_mul, aeval_X, Nat.mul_succ]
    convert h using 1
    ring

theorem w598587 {G : Type} (T : Fin s → R) (gen : G → R) (δ : MvPolynomial (Fin s) K)
    (ω : Fin (ρ + 1) → R) (hω : ω 0 = 1) {g : ℕ} (hδ : δ.totalDegree ≤ g)
    (w434411 : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
      aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b)
    {D : ℕ} {P : MvPolynomial G K} (hP : P.totalDegree ≤ D) :
    aeval T δ ^ D * aeval gen P ∈ w438559 (K := K) T ω (g * D) := by
  rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hj : e.degree ≤ D := (le_totalDegree he).trans hP
  rw [show monomial e (P.coeff e) = P.coeff e • monomial e (1 : K) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have h1 := w475954 T gen δ ω hω w434411 _ e rfl
  have hQ : (δ ^ (D - e.degree)).totalDegree ≤ g * (D - e.degree) :=
    (totalDegree_pow δ _).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hδ)
  have h2 := w885491 (K := K) T ω hQ h1
  rw [map_pow, ← mul_assoc, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hj,
    Nat.sub_add_cancel hj] at h2
  exact h2

theorem w706375 : ∀ (K : Type) [Field K], w270025 K := by
  intro K _ s g ρ R G _ _ T gen δ ω hω hunit hδ hg w434411
  refine ⟨⟨fun D => (restrictTotalDegree G K D).map (aeval gen).toLinearMap, ?_, ?_, ?_, ?_⟩,
    fun D => rfl⟩
  · intro D D' w704827
    refine Submodule.map_mono fun P hP => ?_
    rw [mem_restrictTotalDegree] at hP ⊢
    exact hP.trans w704827
  · exact ⟨1, by rw [SetLike.mem_coe, mem_restrictTotalDegree, totalDegree_one], by simp⟩
  · rintro a b _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    refine ⟨P * Q, ?_, by simp⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree] at hP hQ ⊢
    exact (totalDegree_mul P Q).trans (Nat.add_le_add hP hQ)
  · intro D
    let F := (restrictTotalDegree G K D).map (aeval (R := K) gen).toLinearMap
    have hmem : ∀ r ∈ F, aeval T δ ^ D * r ∈ w438559 (K := K) T ω (g * D) := by
      rintro _ ⟨P, hP, rfl⟩
      rw [SetLike.mem_coe, mem_restrictTotalDegree] at hP
      exact w598587 T gen δ ω hω hδ w434411 hP
    let f : F →ₗ[K] w438559 (K := K) T ω (g * D) :=
      ((LinearMap.mulLeft K (aeval T δ ^ D)).domRestrict F).codRestrict _ fun r => hmem r r.2
    have hf : Function.Injective f := by
      intro r r' h
      have h' : aeval T δ ^ D * r = aeval T δ ^ D * r' := congrArg Subtype.val h
      exact Subtype.ext ((hunit.pow D).mul_left_cancel h')
    have hfin : FiniteDimensional K F := FiniteDimensional.of_injective f hf
    refine ⟨hfin, (LinearMap.finrank_le_finrank_of_injective hf).trans
      ((w673091 T ω _).trans ?_)⟩
    have h1 : g * D + 1 ≤ g * (D + 1) := by rw [Nat.mul_succ]; omega
    calc (ρ + 1) * (g * D + 1) ^ s ≤ (ρ + 1) * (g * (D + 1)) ^ s :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 s)
      _ = (ρ + 1) * g ^ s * (D + 1) ^ s := by rw [mul_pow, mul_assoc]

end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end

/- P.M77097 -/
section
namespace Arithmetic.V

open Arithmetic.submoduleMatrix.ConstSaturation in
theorem w661399 : Arithmetic.submoduleMatrix.v542217.v483322 :=
  w818269 (w363927 w187048 w914084 w742928 w966992 w238763
    w436988 w657970 w071097 w141354 w942692) w766870 w399236
    w572395 clear

open Arithmetic.submoduleMatrix.v973028 in
theorem w658402 : Arithmetic.submoduleMatrix.Core.w198181 := w495598 w334263

open Arithmetic.submoduleMatrix.elim2 in
theorem w199459 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w286904 p K :=
  fun p _ K _ _ => w981863 p K (w741635 p) w741302 (w457012 p) (w466199 p K)
    (w013944 p K) (w007251 p K) (w491726 p K) (w193775 p K) (w242523 p)
    (w320995 p) (w622753 p) (w495808 p) (w193993 K) (w453119 p K)
    (w272074 p K)

end Arithmetic.V
end
