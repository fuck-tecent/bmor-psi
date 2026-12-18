import Conjectures.Goldbach.AlreadFourTerm.Geometry.EdgeRelations

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

section
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w803883 (hD: w294410): w365096 := by
  rintro ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C ⟨⟨X, hX⟩, ty⟩ σ x0 m maxNonnegative_2
  have sub: ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs: ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq: ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (w957148 _).1 (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have hL0 := s.v639631 σ
  have hL3 := fun x d => hL.2.1 K F D u s _ _ _ ((w957148 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have hL30 := fun x d k => w368378 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have s0 := fun x => hL.2.1 K F D u s _ _ _ (w957148 _).1 (C.S x).subgroupEquivIdentity (hq x)
  have w214124: X ≠ 0 := hX x0 ▸ (s0 x0).1
  have hL9: primrecSucc X = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x0).finsuppStrictBound _ (C.S x0).δ0 (q0 x0)).1 fun _ _ => Iff.rfl
    rw [← hX x0, g1, (C.S x0).hPrimrecSuccEqZero]
  have hL31: ∀ x d, dEqAdd D ((C.S x).w d) ((C.S x).δ d) u = X := fun x d => w089301 (hL3 x d).1 w214124
    (hX x ▸ hL.2.2.1 K F D u s _ _ _ (bs x) (hq x) (C.frob x) d) (((ty x).1 d).trans hL9.symm)
  have w293067 := fun x d k => (w191452 σ ((hL3 x d).2.1 σ) k).2 ((hL30 x d k).2.2 trivial)
  have hL4 := fun x d o => w424583 (w316556 hD) hL hL0 ((w957148 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) (w293067 x d 0)
    (w293067 x d 1) o
  have hL5 := fun x => hL.2.1 K F D _ hL0 _ _ _ (w957148 _).1 (C.S x).subgroupEquivIdentity (hq x)
  have hL15: ∀ x, dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 (u ∘ σ) = X := fun x => ((s0 x).2.1 σ).trans (hX x)
  have hL26: ∀ x d, dEqAdd D ((C.S x).w d) ((C.S x).δ d) (u ∘ σ) = X := fun x d => ((hL3 x d).2.1 σ).trans (hL31 x d)
  simp only [hL26] at hL4
  have hL11 := fun d => w593884 s.ne (C.S x0) d σ maxNonnegative_2
  replace hL11 := fun d => (hL11 d).trans_eq (w627610 _ u σ).symm
  replace maxNonnegative_2 := maxNonnegative_2.trans_eq (w627610 _ u σ).symm
  have hL28 := fun e => w143373 s hB C sub e (i := σ 0) (j := σ 1) (σ.injective.ne (by decide))
  have hL38 := fun δ => w439672 one_pos (w393661 (D := D) δ u (σ 0) (σ 1))
  have hL16 := fun w => w877134 w u σ
  have hL32 := w448761 s.ne f hB C sub
  have mu := fun δ a => w439672 one_pos (w009693 D δ u (σ a))
  have hL19 := fun δ a b => w439672 one_pos (w999583 (D := D) δ u (σ a) (σ b))
  have hL33 := fun δ a b c => w635760 (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => w721188 s.ne (C.S x0) (i := σ i)
  have hL37 := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨w802905, w538570⟩ := hL0.w934873
  have v0 := hL0.ne 0; have v1 := hL0.ne 1; have v2 := hL0.ne 2; have v3 := hL0.ne 3
  have hL6 := hL0.off 0 1 (by decide)
  have pos: ∀ (w: Valuation F Γ) {a: F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have back: ∀ x d {a b: F}, (C.S x).w d a = (C.S x).w d b → (C.S x).finsuppStrictBound a = (C.S x).finsuppStrictBound b := fun x d _ _ h =>
    le_antisymm (DualNumberInProof.w758913 _ d h.le) (DualNumberInProof.w758913 _ d h.ge)
  have units: ∀ x d, w634662 ((C.S x).w d) v → ¬ w634662 (C.S x).finsuppStrictBound v → (C.S x).finsuppStrictBound (v 0) = (C.S x).finsuppStrictBound (v 1) →
      ∀ i, (C.S x).finsuppStrictBound (v i) = maxCoordinateValuation (C.S x).finsuppStrictBound v := fun x d o n e i => by
    have hL7: (C.S x).finsuppStrictBound (v 3) = maxCoordinateValuation (C.S x).finsuppStrictBound v := w312799.2 fun j => DualNumberInProof.w758913 _ d (w312799.1 (o.mvPolynomialIdentity hL0).2 j)
    have hL22: (C.S x).finsuppStrictBound (v 1) = (C.S x).finsuppStrictBound (v 3) := le_antisymm (w312799.1 hL7 1) (not_lt.1 fun c => n ⟨e ▸ c, c⟩)
    fin_cases i
    exacts [e.trans (hL22.trans hL7), hL22.trans hL7, (back x d (o.mvPolynomialIdentity hL0).1).trans hL7, hL7]
  have hL25: ¬ w634662 (C.S x0).finsuppStrictBound v := fun o => nm 3 (fun d =>
    (w634662.mvPolynomialIdentity hL0 ⟨DualNumberInProof.w101069 _ d o.1, DualNumberInProof.w101069 _ d o.2⟩).2.trans (hL16 _)) m
  obtain ⟨d0, hPrimrecSuccEqZero⟩ : ∃ d, w634662 ((C.S x0).w d) v := by
    by_contra c
    exact nm 1 (fun d => ((w959239 hL0 (hD K F D _ hL0 _ (hL11 d)).1).resolve_right fun p =>
      c ⟨d, p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩).2.trans (hL16 _)) m
  obtain ⟨hL35, w575353⟩ := hD K F D _ hL0 _ maxNonnegative_2
  have pu := (w959239 hL0 hL35).resolve_right fun p => hL25 ⟨p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩
  have un := units x0 d0 hPrimrecSuccEqZero hL25 (pu.1.trans pu.2.symm)
  have ne: v602622 D v 0 1 3 ≠ 0 ∧ v602622 D v 1 3 3 ≠ 0 := by
    constructor <;> intro z <;> exact w214124 (by rw [← (hL4 x0 d0 hPrimrecSuccEqZero).1, z]; simp)
  have hL13: subringIdentity D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [v602622, z])
  have hL24: subringIdentity D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [v602622, z])
  have w570589: ∀ x d, w634662 ((C.S x).w d) v → (C.S x).w d (subringIdentity D (v 0 / v 1)) < (C.S x).w d (subringIdentity D (v 0 / v 3)) →
      (C.S x).w d (subringIdentity D (v 1 / v 3)) = (C.S x).w d (subringIdentity D (v 0 / v 3)) ∧ (C.S x).w d (v 0) = (C.S x).w d (v 1) :=
    fun x d o r => by
      have a: (C.S x).w d (subringIdentity D (v 1 / v 3)) = (C.S x).w d (subringIdentity D (v 0 / v 3)) :=
        Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← w802905])
      have b := (hL4 x d o).2
      simp only [v602622, map_mul, map_pow, ← a] at b
      exact ⟨a, mul_right_cancel₀ (by simp [v3, hL24]) (mul_left_cancel₀ (by simp [v3]) b)⟩
  have c0: ∀ x d, w634662 ((C.S x).w d) v → (C.S x).finsuppStrictBound (v602622 D v 0 1 3*v602622 D v 1 3 3)^7 = X := fun x d o => by
    rw [← map_pow]
    exact w089301 (by simp [ne]) w214124 (by rw [← (hL4 x d o).1, ← map_mul, ← map_pow, (C.S x).size]) (by rw [hL9, (C.S x).hPrimrecSuccEqZero])
  obtain ⟨g, hg⟩ : ∃ g, g = ((v 0+v 1) / v 3)^7*(v602622 D v 1 3 3^2*(v 3 / v 1)^6) := ⟨_, rfl⟩
  have w586492: g ≠ 0 := by rw [hg]; simp [hL6, v1, v3, ne]
  have start: (C.S x0).w d0 (g^7) = X*(C.S x0).w d0 ((v 3 / v 1)^7) := by
    obtain ⟨τ, t0, t1, t2, w823203⟩ : ∃ τ: Equiv.Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 := by decide
    have hL23: (C.S x0).finsuppStrictBound (v 2+v 3) < maxCoordinateValuation (C.S x0).finsuppStrictBound v := by
      rwa [show v 2+v 3 = -(v 0+v 1) by linear_combination hL0.v715385, Valuation.map_neg]
    have N: CondSuccCondition D (C.S x0).finsuppStrictBound (v ∘ τ) := ⟨by rwa [w627610 _ v τ, pairedWronskianRatio, w216426 _ v τ 0 1, w216426 _ v τ 2 3, t0, t1, t2, w823203, max_comm],
      by simpa [t0, t1, un] using hL23, by simpa [t0, t1, w823203, un] using hL23⟩
    have a := w401672 hL.2.1 (hL0.v639631 τ) (w957148 _).1 (C.S x0).subgroupEquivIdentity (hq x0) N (fun i => (un _).trans (w877134 _ v τ).symm)
      (by rw [(hL5 x0).2.1, hL15, ← c0 x0 d0 hPrimrecSuccEqZero, w627610 _ v τ, map_mul, ← w535065 (un 3), ← w535065 (un 3),
            show 14 = 2*7 from rfl, pow_mul, sq]
          exact pow_lt_pow_left₀ ((mul_le_mul_right (w848307 _ _ _ _) _).trans_lt (mul_lt_mul_of_pos_right
            ((le_max_left _ _).trans_lt maxNonnegative_2) (zero_le'.trans_lt maxNonnegative_2))) zero_le' (by norm_num))
    obtain ⟨ρ, E, w873201, w680519, hL2⟩ := w293067 x0 d0 2
    have b := (hL.2.2.2.2.1 K F D _ (hL0.v639631 τ) _ _ _ (bs x0) (hq x0) (C.frob x0) d0 (τ⁻¹*ρ) _ E
      (by simp [w873201, ← t0]) (.inl ⟨N, rfl⟩) (by convert w680519 using 1; ext; simp)).trans_lt (mul_lt_of_lt_one_left
        (zero_lt_iff.2 (by rw [(hL5 x0).2.1]; exact (hL5 x0).1)) (pow_lt_one₀ zero_le' (w957148 _).1 (by norm_num)))
    rw [w971804 _ v τ, (hL5 x0).2.1, hL15] at a b
    rw [w971804 _ v ρ, hL26, w873201] at hL2
    simp only [Function.comp_apply, t0, t1, t2, w823203] at a b
    generalize gam_3 D _ _ _ / v 2 = w465394 at a b
    have hL18: ((C.S x0).finsuppStrictBound ((∏ i, v i)^2 / v 2)*(C.S x0).finsuppStrictBound E^7)^7 = X := by
      rw [← map_pow _ E, ← map_mul, ← map_pow] at hL2 ⊢
      exact w089301 (fun z => w214124 (hL2 ▸ (Valuation.zero_iff _).2 ((Valuation.zero_iff _).1 z))) w214124 (by rw [← hL2, (C.S x0).size]) (by rw [hL9, (C.S x0).hPrimrecSuccEqZero])
    have c := (C.S x0).finsuppStrictBound.map_sub_lt (w093844 (b.trans_eq hL18.symm)) (w093844 (a.trans_eq hL18.symm))
    rw [sub_sub_sub_cancel_left] at c
    rw [← ((C.S x0).w d0).map_eq_of_sub_lt (DualNumberInProof.w101069 _ d0 c), ← map_pow _ _ 7, ← map_mul,
      show subringIdentity D (v 3 / v 1) = -subringIdentity D (v 1 / v 3) by rw [w829665 v3 v1, w829665 v1 v3]; ring, Fin.prod_univ_four] at hL2
    obtain ⟨-, w704676⟩ := w570589 x0 d0 hPrimrecSuccEqZero (DualNumberInProof.w101069 _ d0 (w575353 un))
    have hL14 := (hPrimrecSuccEqZero.mvPolynomialIdentity hL0).1
    have p := (hL4 x0 d0 hPrimrecSuccEqZero).1
    have hL8: (v 0+v 1)*subringIdentity D (v 1 / v 3) = -(v 2*subringIdentity D (v 2 / v 3)+v 0*subringIdentity D (v 0 / v 1)) := by
      rw [w802905]; linear_combination w538570
    have hL29 := hPrimrecSuccEqZero.2
    have p1 := pos ((C.S x0).w d0) v1; have hL27 := pos ((C.S x0).w d0) v3; have hL17 := pos ((C.S x0).w d0) hL24
    have pt := pos ((C.S x0).w d0) hL13
    have eq := (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (hL2.trans p.symm)
    rw [hg, ← hL2]
    unfold v602622 at eq ⊢
    generalize subringIdentity D (v 1 / v 3) = y at eq hL8 hL17 ⊢
    generalize subringIdentity D (v 2 / v 3) = z at eq hL8 ⊢
    generalize subringIdentity D (v 0 / v 1) = t at eq hL8 pt
    have := p1.ne'; have := hL27.ne'; have := hL17.ne'
    have lt: (C.S x0).w d0 (v 0*t) < (C.S x0).w d0 (v 2*z) := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le' ?_
      have: (C.S x0).w d0 (v 2*z)^7 = (C.S x0).w d0 (v 0*t)^7*((C.S x0).w d0 (v 3) / (C.S x0).w d0 (v 1)) := by
        simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, w704676, hL14] at eq ⊢
        have k := congrArg (· * ((C.S x0).w d0 (v 3)^4*(C.S x0).w d0 (v 1)^3 / (C.S x0).w d0 y^7)) eq
        refine Eq.trans ?_ (k.trans ?_) <;> field_simp
      rw [this]
      exact lt_mul_of_one_lt_right (pow_pos (by rw [map_mul, w704676]; exact mul_pos p1 pt) _) ((one_lt_div₀ p1).2 hL29)
    have eβ: (C.S x0).w d0 (v 0+v 1) = (C.S x0).w d0 (v 3)*(C.S x0).w d0 z / (C.S x0).w d0 y := by
      rw [eq_div_iff hL17.ne', ← map_mul, hL8, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ lt, map_mul, hL14]
    simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, w704676, hL14, eβ]
    field_simp
  let P := fun w: Valuation F Γ => w634662 w v ∧ w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 0 / v 3))
  let val := fun e: Σ x, (C.S x).Dir => if P ((C.S e.1).w e.2) then (C.S e.1).w e.2 (g^7) else 0
  have h2: ∀ e e', C.Edge e e' → val e ≠ 0 →
      val e' ≠ 0 ∧ ∃ l: ℝ, 0 < l ∧ logLeNatAbs (val e') = logLeNatAbs (val e) - l*primrecSucc (val e) := fun e e' he n => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have c: ∀ a b: F, a ∈ univImage 1 (rangeEqTop D ((C.S e.1).δ e.2) u) → b ∈ univImage 1 (rangeEqTop D ((C.S e.1).δ e.2) u) →
        (C.S e.1).w e.2 a < (C.S e.1).w e.2 b → (C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b := fun a b ha hb => by
      rw [← not_le, ← not_le, w479188 (fun g hg => (t g (sub _ _ hg)).2.2) (w026877 (by norm_num) hb)
        (w026877 (by norm_num) ha)]
      exact id
    have p: P ((C.S e.1).w e.2) := by by_contra k; exact n (if_neg k)
    have p' : P ((C.S e'.1).w e'.2) :=
      ⟨⟨c _ _ (mu _ 0) (mu _ 3) p.1.1, c _ _ (mu _ 1) (mu _ 3) p.1.2⟩, c _ _ (hL19 _ 0 1) (hL19 _ 0 3) p.2⟩
    simp only [val, if_pos p, if_pos p']
    refine C.w266572 he (sub _ _ ?_) (by simp [w586492])
    rw [hg]
    exact w026877 (by norm_num) (w783520 7 (w169389 (pow_ne_zero 7 (div_ne_zero hL6 v3)) (w783520 7
      (w467370 one_pos (w393661 _ u (σ 0) (σ 1)) (w009693 D _ u (σ 3)) v3)) (w169389 (pow_ne_zero 2 ne.2)
      (w783520 2 (hL33 _ 1 3 3)) (w783520 6 (w467370 one_pos (w009693 D _ u (σ 3)) (w009693 D _ u (σ 1)) v1)))))
  have h3: ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val e) := fun ⟨x, d⟩ => (hL32 ⟨x, d⟩).elim .inl fun ⟨h1, h2⟩ =>
    (hL28 ⟨x, d⟩).imp_right fun h4 => by
      by_cases p: P ((C.S x).w d)
      swap
      · simp only [val, if_neg p]; simp [primrecSucc]
      have hL1 := (p.1.mvPolynomialIdentity hL0).2.trans (hL16 _)
      have c: 0 ≤ primrecSucc ((C.S x).w d (v602622 D v 1 3 3)) := (h2 _ _ _ hL1 ne.2).1
      have k := h1 (σ 1)
      rw [valuationIdentity, ← hL1] at k
      change primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3)) at k
      change min (primrecSucc ((C.S x).w d (v 0))) (primrecSucc ((C.S x).w d (v 1))) ≤ primrecSucc ((C.S x).w d (v 0+v 1)) at h4
      rw [(w570589 x d p.1 p.2).2, min_self] at h4
      simp only [val, if_pos p]
      rw [map_pow, w650837 (by simp [w586492]), hg, map_mul, map_mul, map_pow, map_pow, map_pow,
        w295601 (by simp [hL6, v3]) (by simp [ne, v1, v3]), w295601 (by simp [ne]) (by simp [v1, v3]), w650837 (by simp [hL6, v3]),
        w650837 (by simp [ne]), w650837 (by simp [v1, v3]), w752792 hL6 v3, w752792 v3 v1]
      push_cast; omega
  have p0: P ((C.S x0).w d0) := ⟨hPrimrecSuccEqZero, DualNumberInProof.w101069 _ d0 (w575353 un)⟩
  have q0: (C.S x0).w d0 ((v 3 / v 1)^7) ≠ 0 := by simp [v1, v3]
  have hL20: logLeNatAbs ((C.S x0).w d0 ((v 3 / v 1)^7)) = 0 := by
    rw [(C.S x0).size, map_pow, map_div₀, (un 3).trans (un 1).symm, div_self (pos _ v1).ne', one_pow, valueEqZero_15]
  have hL34: logLeNatAbs (val ⟨x0, d0⟩) = logLeNatAbs X := by simp only [val, if_pos p0]; rw [start, w309752 w214124 q0, hL20, add_zero]
  have hL10: primrecSucc (val ⟨x0, d0⟩) < 0 := by
    have: 1 < (C.S x0).w d0 ((v 3 / v 1)^7) := by
      rw [map_pow, map_div₀]; exact one_lt_pow₀ ((one_lt_div₀ (pos _ v1)).2 hPrimrecSuccEqZero.2) (by norm_num)
    rw [w589295 one_ne_zero q0, hL20, valueEqZero_15, normRightCongrRight] at this
    simp only [val, if_pos p0]; rw [start, w295601 w214124 q0, hL9, zero_add]
    exact (this.resolve_left (lt_irrefl _)).2
  obtain ⟨e1, he⟩ := (h3 ⟨x0, d0⟩).resolve_right hL10.not_ge
  obtain ⟨n1, l, hl, e⟩ := h2 _ _ he (by simp only [val, if_pos p0]; simp [w586492])
  have w747348: logLeNatAbs X < logLeNatAbs (val e1) := by
    have: (primrecSucc (val ⟨x0, d0⟩): ℝ) < 0 := by exact_mod_cast hL10
    rw [e, hL34]; nlinarith
  refine (C.max val (logLeNatAbs X < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n b => ?_) h2 h3 n1 w747348).elim fun Y y =>
    hL10.ne ((congrArg primrecSucc (y.2.2 _)).trans y.2.1)
  have p: P ((C.S x).w d) := by by_contra k; exact n (if_neg k)
  simp only [val, if_pos p] at b
  have pc: P (C.S x).finsuppStrictBound := by
    by_contra k
    refine absurd (w168669 (a := (C.S x).finsuppStrictBound (g^7)) (b := X) (by simp [w586492]) ?_) (not_le.2 ((C.S x).size d _ ▸ b))
    obtain ⟨a1, a2⟩ := w570589 x d p.1 p.2
    have a1 := back x d a1; have a2 := back x d a2
    have hL21: (C.S x).finsuppStrictBound (v 0+v 1) ≤ (C.S x).finsuppStrictBound (v 1) := (C.S x).finsuppStrictBound.map_add_le a2.le le_rfl
    rw [map_pow]
    by_cases o: w634662 (C.S x).finsuppStrictBound v
    · rw [← c0 x d p.1, show g = v602622 D v 0 1 3*v602622 D v 1 3 3*(((v 0+v 1) / v 1)^7 *
        (subringIdentity D (v 1 / v 3) / subringIdentity D (v 0 / v 1))^7*(v 1 / v 0)) by
          rw [hg]; unfold v602622; generalize subringIdentity D (v 1 / v 3) = y; generalize subringIdentity D (v 0 / v 1) = t at hL13 ⊢; field_simp,
        map_mul _ _ (_*(v 1 / v 0))]
      refine pow_le_pow_left₀ zero_le' (mul_le_of_le_one_right' ?_) 7
      rw [map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, map_div₀, a2, div_self (pos _ v1).ne', mul_one, a1]
      exact mul_le_one' (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ v1)).2 hL21))
        (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ hL13)).2 (not_lt.1 fun c => k ⟨o, c⟩)))
    have un := units x d p.1 o a2
    have hL12: maxCoordinateValuation (C.S x).finsuppStrictBound v ≠ 0 := un 1 ▸ (pos _ v1).ne'
    have hL36 := w848307 (D := D) (C.S x).finsuppStrictBound v 1 3
    rw [← hL15 x, hg, map_mul, map_mul, map_pow, map_pow, map_pow, map_div₀, map_div₀, un 3, un 1, div_self hL12, one_pow, mul_one,
      ← w535065 (un 3)]
    by_cases z: pairedWronskianRatio D (C.S x).finsuppStrictBound v < maxWronskianRatio D (C.S x).finsuppStrictBound v
    · rw [(hL5 x).2.2 z]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [smallerPairValuationRatio, un 0, un 1, un 2, un 3, max_self, min_self, div_self hL12, one_pow, div_one]
      gcongr
    have nz: ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound v := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (hL0.v639631 (Equiv.swap 1 i.succ)) _ (by rw [w627610]; exact w593884 hL0.ne _ d _ hi)).1
      rw [w877134, ← (p.1.mvPolynomialIdentity hL0).2] at this
      fin_cases i
      · exact z (by rw [toFunInvFun, pairedWronskianRatio, w216426 _ v _ 0 1, w216426 _ v _ 2 3] at hi; exact hi)
      · exact this.ne ((Valuation.map_add_eq_of_lt_right _ ((p.1.mvPolynomialIdentity hL0).1 ▸ p.1.1)).trans (p.1.mvPolynomialIdentity hL0).1)
      · exact this.ne (Valuation.map_add_eq_of_lt_right _ p.1.1)
    rw [dEqAdd, dif_neg nz, show 14 = 2*7 from rfl, pow_mul]
    exact pow_le_pow_left₀ zero_le' ((mul_le_of_le_one_left' (pow_le_one₀ zero_le' ((div_le_one₀ (zero_lt_iff.2 hL12)).2
      (un 1 ▸ hL21)))).trans (pow_le_pow_left₀ zero_le' (le_max_of_le_left hL36) 2)) 7
  have all: ∀ d', P ((C.S x).w d') := fun d' =>
    ⟨⟨DualNumberInProof.w101069 _ d' pc.1.1, DualNumberInProof.w101069 _ d' pc.1.2⟩, DualNumberInProof.w101069 _ d' pc.2⟩
  simp only [val, if_pos (all _)]
  exact ⟨fun d' => ⟨by simp [w586492], by simp only [(C.S x).size]⟩,
    fun h => w091661 ((C.S x).fin _) h ((C.S x).sum _).le⟩
end Arithmetic.LevelSeven
end

/- P.M85317 · FourTermFunctionFields.ZeroLeFrob -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {w: Valuation F Γ} {δ q: F → F}
  {u: Fin 4 → F}
theorem w470706 (hu: ∀ i, u i ≠ 0) (σ: Equiv.Perm (Fin 4)) (h: pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u): NonnegativeMaxNonnegativeCondition D w u := by
  rw [pairedWronskianRatio, w216426, w216426, max_lt_iff] at h
  have p: ∀ a b, (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2 →
      pp D w u a b < maxWronskianRatio D w u := by
    rintro a b ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h.1, (w593808 w hu _ _).trans_lt h.1, h.2, (w593808 w hu _ _).trans_lt h.2]
  obtain ⟨i, c⟩ := (by decide: ∀ σ: Equiv.Perm (Fin 4), ∃ i: Fin 3, ∀ a b,
    a = Equiv.swap 1 i.succ 0 ∧ b = Equiv.swap 1 i.succ 1 ∨ a = Equiv.swap 1 i.succ 2 ∧ b = Equiv.swap 1 i.succ 3 →
      (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2) σ
  exact ⟨i, by
    rw [toFunInvFun, pairedWronskianRatio, w216426, w216426]; exact max_lt (p _ _ (c _ _ (.inl ⟨rfl, rfl⟩))) (p _ _ (c _ _ (.inr ⟨rfl, rfl⟩)))⟩
theorem w202677 (s: SubMatrixRelEqCases D u) (hL1: w (u 0) < maxCoordinateValuation w u) (l1: w (u 1) < maxCoordinateValuation w u): pairedWronskianRatio D w u < maxWronskianRatio D w u := by
  obtain ⟨-, -, w780697, w991243⟩ := (w959239 s (w.map_add_lt hL1 l1)).resolve_left fun c => hL1.ne c.1
  have v2 := s.ne 2; have v3 := s.ne 3
  obtain ⟨w802905, w538570⟩ := s.w934873
  obtain ⟨i, j, n, -, e, n0⟩ := w664948 s w
  have key: ∀ (c x y f: F) k, w x ≤ w y → c*y^7 = f*v602622 D u k 3 3 → w f < 1 → w (c*x^7) < maxWronskianRatio D w u :=
    fun c x y f k h1 h2 h3 => calc
      _ ≤ w (c*y^7) := by simp only [map_mul, map_pow]; gcongr
      _ ≤ w f*maxWronskianRatio D w u := by rw [h2, map_mul, ← w535065 w991243]; exact mul_le_mul_right (w848307 _ _ _ _) _
      _ < _ := mul_lt_of_lt_one_left (zero_lt_iff.2 (by rw [e]; simpa using n0)) h3
  have hL4: ∀ {a b: F}, w a < maxCoordinateValuation w u → w b = maxCoordinateValuation w u → w (a / b) < 1 := fun h c => by
    rwa [map_div₀, c, div_lt_one₀ (zero_le'.trans_lt h)]
  have hL5: ∀ {a: F}, w a < maxCoordinateValuation w u → w ((a / u 2)^6) < 1 := fun h => by
    rw [map_pow]; exact pow_lt_one₀ zero_le' (hL4 h w780697) (by norm_num)
  rw [pairedWronskianRatio, w535065 w991243, w535065 w991243, v602622, v602622, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, w802905,
    show subringIdentity D (u 2 / u 3) = -(u 0*subringIdentity D (u 0 / u 3) / u 2+u 1*subringIdentity D (u 1 / u 3) / u 2) by
      rw [← add_div, ← neg_div, eq_div_iff v2]; linear_combination w538570]
  refine max_lt ((le_max_iff.1 (w.map_sub _ _)).elim (fun h => key _ _ _ _ 0 h ?_ (hL4 l1 w991243))
    fun h => key _ _ _ _ 1 h ?_ (hL4 hL1 w991243)) ((le_max_iff.1 ((w.map_neg _).trans_le (w.map_add _ _))).elim
      (fun h => key _ _ _ _ 0 h ?_ (hL5 hL1)) fun h => key _ _ _ _ 1 h ?_ (hL5 l1)) <;>
    unfold v602622 <;> generalize subringIdentity D _ = x <;> field_simp
theorem w651260 (ap: IsHomogeneousSubalgebraCondition 2 w δ) (w570428: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) {L: Γ}
    (h2: w (subringIdentity D g) ≤ L) (h3: w (subringIdentity D h) ≤ L): w (jjImpl D δ (-g) (-h) - jjImpl D δ g h) ≤ L := by
  have d0: δ 0 = 0 := by simpa using ap.add 0 0
  have r: ∀ g, g ≠ 0 → w ((δ g+δ (-g)) / (2*g)) ≤ 1 := fun g hg => by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [w570428, hg])), map_mul]; simpa using this
  rw [show jjImpl D δ (-g) (-h) - jjImpl D δ g h = (δ h+δ (-h)) / (2*h)*subringIdentity D g - (δ g+δ (-g)) / (2*g)*subringIdentity D h by
    simp only [jjImpl, symbol, subringIdentity, map_neg]; field_simp; ring]
  refine w.map_sub_le ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' (r h hh)).trans h2, (mul_le_of_le_one_left' (r g hg)).trans h3]
theorem w279187 (fr: BoundMaxOfFnData w δ q) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) {L: Γ} (h2: w (subringIdentity D g) ≤ L)
    (h3: w (subringIdentity D h) ≤ L) (lt: L < w (jjImpl D δ g h)): w (natDegreeIdentity D δ q g h) = w (jjImpl D δ g h)^2 := by
  have b: ∀ a x, a ≠ 0 → w x ≤ L → w (q a / a^2*x^2) ≤ L^2 := fun a x ha hx => by
    rw [map_mul, map_pow w x]
    refine (mul_le_of_le_one_left' ?_).trans (pow_le_pow_left₀ zero_le' hx 2)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  rw [← map_pow, natDegreeIdentity, add_assoc, add_assoc]
  refine w.map_add_eq_of_lt_left (lt_of_le_of_lt (w.map_add_le (b _ _ hg h3) (w.map_add_le (b _ _ hh h2) ?_)) ?_)
  · rw [map_mul, sq]; exact mul_le_mul' h2 h3
  · rw [map_pow]; exact pow_lt_pow_left₀ lt zero_le' two_ne_zero
theorem peel {a b: F} {Y: Γ} (h: w a ≤ Y) (h' : w (a - b) ≤ Y): w b ≤ Y := by
  simpa using w.map_sub_le h h'
theorem w859669 [CharZero K] (s: SubMatrixRelEqCases D u) (h2: w 2 < 1) (ap: IsHomogeneousSubalgebraCondition 2 w δ)
    (fr: BoundMaxOfFnData w δ q) (nz: ¬ NonnegativeMaxNonnegativeCondition D w u) (un: ∀ i, w (u i) = maxCoordinateValuation w u)
    (low: ∀ (σ: Equiv.Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E ≤ w 2^49*dEqAdd D w δ u) :
    ∃ t: F, t ≠ 0 ∧ w t^98 = dEqAdd D w δ u ∧ (∀ i j, w (subringIdentity D (u i / u j)) ≤ w t) ∧ ∀ σ: Equiv.Perm (Fin 4),
      (w (subringIdentity D (u (σ 0) / u (σ 1))) = w t ∨ w (subringIdentity D (u (σ 2) / u (σ 3))) = w t) ∧
      w (prodMemF D δ q (u ∘ σ)) ≤ w 2*w t^2 ∧ size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ≤ w t ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  have w570428: (2: F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have hL0: maxCoordinateValuation w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have w575353 := fun i j => div_ne_zero (s.ne i) (s.ne j)
  have P: w (∏ i, u i) = maxCoordinateValuation w u^4 := by simp [un]
  have p: ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j))^7 := fun i j => by
    rw [pp, map_mul, map_mul, un, un, map_pow, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero _ hL0)]
  obtain ⟨a, b, n, hn, e, n0⟩ := w664948 s w
  rw [← w535065 hn, p] at e
  have t0: subringIdentity D (u a / u b) ≠ 0 := fun z => n0 (by simp [v602622, z])
  generalize subringIdentity D (u a / u b) = t at e t0
  have hL2: 0 < w t := zero_lt_iff.2 (by simpa)
  have le: ∀ i j, w (subringIdentity D (u i / u j)) ≤ w t := fun i j =>
    le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le' (by rw [← p, ← e]; exact w848307 _ _ _ _)
  have le' : ∀ i j, w (subringIdentity D (-(u i / u j))) ≤ w t := fun i j => by simpa [subringIdentity, neg_div_neg_eq] using le i j
  have H: ∀ σ: Equiv.Perm (Fin 4), w (prodMemF D δ q (u ∘ σ))^49 ≤ w 2^49*dEqAdd D w δ u := fun σ => by
    have := low σ _ (.inr ⟨fun i c => nz (w470706 s.ne (σ*Equiv.swap 1 i.succ)
      (c.1.trans_eq (w627610 w u (σ*Equiv.swap 1 i.succ)))), .inl ⟨(un _).trans (w877134 w u σ).symm, rfl⟩⟩)
    rw [w971804, map_div₀, map_div₀, map_pow, P, Function.comp_apply, un] at this
    convert this using 1
    field_simp
  have J: ∀ σ: Equiv.Perm (Fin 4), w t < w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) →
      w (prodMemF D δ q (u ∘ σ)) = w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))^2 := fun σ c => by
    have k := w.map_eq_of_sub_lt ((w651260 ap w570428 (w575353 _ _) (w575353 _ _) (le _ _) (le _ _)).trans_lt c)
    rw [← k, ← w279187 fr (neg_ne_zero.2 (w575353 _ _)) (neg_ne_zero.2 (w575353 _ _)) (le' _ _) (le' _ _) (c.trans_eq k.symm)]
    simp only [prodMemF, neg_div, Function.comp_apply]
  have X: w t^98 = dEqAdd D w δ u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)
    have h := H (Equiv.swap 0 k)
    have j := J (Equiv.swap 0 k)
    rw [dEqAdd, dif_neg nz, hk, e, matrixIdentityEqToP, w877134, show ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i from Equiv.prod_comp _ u,
      map_mul, P, mul_div_cancel_left₀ _ (pow_ne_zero _ hL0), map_pow] at h ⊢
    simp only [Function.comp_apply] at h ⊢
    generalize w (jjImpl D δ _ _) = y at h j ⊢
    rcases le_or_gt y (w t) with c | c
    · rw [max_eq_left (pow_le_pow_left₀ zero_le' c 7), ← pow_mul]
    · rw [j c, max_eq_right (pow_le_pow_left₀ zero_le' c.le 7), ← pow_mul, ← pow_mul] at h
      exact absurd h (not_le.2 (mul_lt_of_lt_one_left (pow_pos (hL2.trans c) _) (pow_lt_one₀ zero_le' h2 (by norm_num))))
  have H2: ∀ σ: Equiv.Perm (Fin 4), w (prodMemF D δ q (u ∘ σ)) ≤ w 2*w t^2 := fun σ =>
    le_of_pow_le_pow_left₀ (n := 49) (by norm_num) zero_le' (by rw [mul_pow, ← pow_mul, X]; exact H σ)
  have w153466: ∀ σ: Equiv.Perm (Fin 4), w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ≤ w t := fun σ =>
    not_lt.1 fun c => absurd ((J σ c).ge.trans (H2 σ)) (not_le.2 ((mul_le_of_le_one_left' h2.le).trans_lt
      (pow_lt_pow_left₀ c zero_le' two_ne_zero)))
  refine ⟨t, t0, X, le, fun σ => ⟨?_, H2 σ, max_le (w153466 σ) (max_le (le _ _) (le _ _)), ?_⟩⟩
  · have := not_lt.1 fun c => nz (w470706 s.ne σ c)
    rw [pairedWronskianRatio, w216426, w216426, p, p, e, le_max_iff] at this
    exact this.imp (fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c))
      fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c)
  · have := w.map_add_le (w651260 ap w570428 (w575353 (σ 1) (σ 3)) (w575353 (σ 2) (σ 3)) (le _ _) (le _ _)) (w153466 σ)
    rw [sub_add_cancel] at this
    rw [neg_div, neg_div]
    exact max_le this (max_le (le' _ _) (le' _ _))
theorem w474827 [IsAlgClosed K] [CharZero K] (hK: v870906) (s: SubMatrixRelEqCases D u) (h2: w 2 < 1) (ap: IsHomogeneousSubalgebraCondition 2 w δ)
    (fr: BoundMaxOfFnData w δ q) (nz: ¬ NonnegativeMaxNonnegativeCondition D w u) (un: ∀ i, w (u i) = maxCoordinateValuation w u)
    (low: ∀ (σ: Equiv.Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E ≤ w 2^49*dEqAdd D w δ u) :
    ∃ t: F, t ≠ 0 ∧ w t^98 = dEqAdd D w δ u ∧ ∀ σ: Equiv.Perm (Fin 4), w (subringIdentity D (u (σ 0) / u (σ 1))) = w t ∧
      w (gam D (u ∘ σ)) ≤ w 2*w t ∧ w (prodMemF D δ q (u ∘ σ)) ≤ w 2*w t^2 ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  obtain ⟨t, t0, X, le, h⟩ := w859669 s h2 ap fr nz un low
  have hL0: maxCoordinateValuation w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have hL2: 0 < w t := zero_lt_iff.2 (by simpa)
  have m: ∀ i (τ: Equiv.Perm (Fin 4)), w (u i^2*prodMemF D δ q (u ∘ τ)) ≤ w 2*(maxCoordinateValuation w u*w t)^2 := fun i τ => by
    rw [map_mul, map_pow, un, mul_pow, mul_left_comm]; exact mul_le_mul_right (h τ).2.1 _
  have G: ∀ σ: Equiv.Perm (Fin 4), w (subringIdentity D (u (σ 2) / u (σ 3))) *
      w (subringIdentity D (u (σ 0) / u (σ 1))+subringIdentity D (u (σ 2) / u (σ 3))) ≤ w t*(w 2*w t) := fun σ => by
    have k := (hK K F D _ (s.v639631 σ) w δ q h2 ap fr ((un _).trans (w877134 w u σ).symm)).2
    obtain ⟨τ, t1, t2, w823203, w748634⟩ : ∃ τ: Equiv.Perm (Fin 4), τ 1 = σ 0 ∧ τ 2 = σ 2 ∧ τ 3 = σ 3 ∧
        (u ∘ σ) ∘ Equiv.swap 0 1 = u ∘ τ := ⟨σ*Equiv.swap 0 1, rfl, rfl, rfl, rfl⟩
    have a := (h τ).2.2.1
    rw [t1, t2, w823203] at a
    rw [w748634, gam] at k
    simp only [Function.comp_apply, map_mul, un] at k
    have b: max (max (maxCoordinateValuation w u*size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))
        (maxCoordinateValuation w u*size D w δ (u (σ 0) / u (σ 3)) (u (σ 2) / u (σ 3)))) (maxCoordinateValuation w u*w (subringIdentity D (u (σ 2) / u (σ 3)))) ≤
        maxCoordinateValuation w u*w t :=
      max_le (max_le (mul_le_mul_right (h σ).2.2.1 _) (mul_le_mul_right a _)) (mul_le_mul_right (le _ _) _)
    have w475049 := peel (w.map_add_le (m (σ 1) σ) (m (σ 0) τ))
      (k.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' b 2) _))
    rw [map_mul, map_mul, map_mul, un, un, mul_assoc,
      show w 2*(maxCoordinateValuation w u*w t)^2 = maxCoordinateValuation w u*maxCoordinateValuation w u*(w t*(w 2*w t)) by rw [sq]; ac_rfl] at w475049
    exact le_of_mul_le_mul_left w475049 (zero_lt_iff.2 (mul_ne_zero hL0 hL0))
  refine ⟨t, t0, X, fun σ => ?_⟩
  have g: w (subringIdentity D (u (σ 0) / u (σ 1))+subringIdentity D (u (σ 2) / u (σ 3))) ≤ w 2*w t := by
    refine le_of_mul_le_mul_left ?_ hL2
    rcases (h σ).1 with c | c
    · obtain ⟨τ, t0, t1, t2, w823203⟩ : ∃ τ: Equiv.Perm (Fin 4), τ 0 = σ 2 ∧ τ 1 = σ 3 ∧ τ 2 = σ 0 ∧ τ 3 = σ 1 :=
        ⟨σ*(Equiv.swap 0 2*Equiv.swap 1 3), rfl, rfl, rfl, rfl⟩
      have := G τ
      rwa [t0, t1, t2, w823203, c, add_comm] at this
    · have := G σ
      rwa [c] at this
  refine ⟨(h σ).1.elim id fun c => (w845403 ?_).trans c, g, (h σ).2.1, (h σ).2.2.2⟩
  rw [add_comm, c]; exact g.trans_lt (mul_lt_of_lt_one_left hL2 h2)
theorem w907515: FourTermFunctionFields.w081144 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hQ K F _ _ _ _ _ D u s f B hB C ⟨x0, h0⟩
  obtain ⟨⟨⟨X, hX⟩, ty⟩, w020806⟩ := hQ K F D u s f B hB C
  have sub: ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs: ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq: ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (w957148 _).1 (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have low := fun x => (w361507 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.v680926 s hB x).some).1
  have dir: ∀ x, ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u → ∀ d, ¬ NonnegativeMaxNonnegativeCondition D ((C.S x).w d) u := fun x h => by
    by_cases o: ArithmeticLevelSevenCondition (C.S x).finsuppStrictBound u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1
  have out := C.w946033 (fun x => ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    exact dir _ h _ ⟨i, (w811939 s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (w593884 s.ne _ e'.2 _ hi)⟩) h0
  refine ⟨fun x d m i hm hi => ?_, ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide: ∀ m i: Fin 4, i ≠ m → ∃ σ: Equiv.Perm (Fin 4), σ 0 = m ∧ σ 1 = i) m i hi
    refine (Finset.le_sup (f := fun i => (C.S x).w d (u i)) (Finset.mem_univ _)).antisymm (not_lt.1 fun c => ?_)
    exact dir x (out x) d (w470706 s.ne σ ((w202677 (s.v639631 σ) (hm.trans_eq (w877134 _ u σ).symm)
      (c.trans_eq (w877134 _ u σ).symm)).trans_eq (w627610 _ u σ)))
  obtain ⟨⟨-, -, hK, hU⟩, hS, hC, hN, hA, -⟩ := hL
  have all := fun x un => w474827 hK s (w957148 (C.S x)).1 (C.S x).subgroupEquivIdentity (hq x) (out x) un fun σ E w680519 => by
    obtain ⟨d⟩ := C.v680926 s hB x
    have hL3 := hS K F D u s _ _ _ (w957148 (C.S x)).1 (C.S x).subgroupEquivIdentity (hq x)
    obtain ⟨τ, E', e⟩ := (hN K F D u s _ _ _ ((w957148 _).2 d) ((C.S x).ap d) (C.frob x d)).1 (σ 0)
    have h' : ∃ c: Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(τ, E'), e⟩
    have y := w020806 x d (σ 0)
    rw [normedFieldEqNorm, dif_pos h', w971804, h'.choose_spec.1, ← w971804] at y
    refine (maxBound_6 _ u σ E h'.choose.2).trans (max_le (hL3.2.1 σ ▸ hA K F D _ (s.v639631 σ) _ _ _ (bs x) (hq x) (C.frob x) d
      (σ⁻¹*h'.choose.1) _ _ (by simp [h'.choose_spec.1]) w680519 (by convert h'.choose_spec.2 using 1; ext; simp)) ?_)
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).finsuppStrictBound _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    have w575353 := (hS K F D u s _ _ _ ((w957148 _).2 d) ((C.S x).ap d) (C.frob x d)).1
    have w797567 := hC K F D u s _ _ _ (bs x) (hq x) (C.frob x) d
    unfold isUnitIffEval at y ⊢
    rw [← map_pow] at y ⊢
    generalize (_: F)^7 = G at y ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have w570428: (2: F)^49 ≠ 0 := fun z => n (by rw [← map_pow, z] at y; simpa using y)
    have l := w168669 (by simpa) y
    rw [← map_pow, w309752 (by simpa using w570428) w575353, w797567, (C.S x).size, (C.S x).size,
      ← w309752 (by simpa using w570428) hL3.1, g1, ← map_mul] at l
    rw [g1, ← map_pow, ← map_mul, multiplicativeIff (by simpa) (by rw [map_mul, ← g1]; exact mul_ne_zero (by simpa using w570428) hL3.1),
      (C.S x).hPrimrecSuccEqZero, (C.S x).hPrimrecSuccEqZero]
    exact l.lt_or_eq.imp_right fun c => ⟨c, le_rfl⟩
  by_cases ex: ∃ x, ∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u
  swap
  · exact ⟨1, one_ne_zero, normRightCongrRight, fun x un => absurd ⟨x, un⟩ ex⟩
  obtain ⟨x1, w332052⟩ := ex
  obtain ⟨t1, n1, e1, -⟩ := all x1 w332052
  refine ⟨(C.S x1).finsuppStrictBound t1, by simpa, (C.S x1).hPrimrecSuccEqZero _, fun x un => ?_⟩
  obtain ⟨t, n, e, h⟩ := all x un
  rw [← (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (e.trans ((hX x).trans ((hX x1).symm.trans e1.symm)))]
  refine ⟨fun i j c => ?_, (h 1).2.1, fun d i j k c1 c2 w915672 => ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide: ∀ i j: Fin 4, i ≠ j → ∃ σ: Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j) i j c
    exact (h σ).1
  · obtain ⟨σ, rfl, rfl, rfl⟩ := (by decide: ∀ i j k: Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ: Equiv.Perm (Fin 4), σ 1 = i ∧ σ 2 = j ∧ σ 3 = k) i j k c1 c2 w915672
    have a := (hU K F D u s _ _ _ (bs x) (hq x) (C.frob x) d _ _ (div_ne_zero (neg_ne_zero.2 (s.ne (σ 1))) (s.ne (σ 3)))
      (div_ne_zero (neg_ne_zero.2 (s.ne (σ 2))) (s.ne (σ 3)))).trans
      (mul_le_mul_right (pow_le_pow_left₀ zero_le' (h σ).2.2.2 2) _)
    rw [Valuation.map_sub_swap] at a
    exact (peel (h σ).2.2.1 a).trans_lt (mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.2 (by simpa)) 2) (w957148 _).1)
end Arithmetic.LevelSeven
end

/-! 把有理函数在圆盘上的赋值写成多项式系数的上界。 -/

/- P.M38154 · PadicValuationGraphs.DenomRatFunc -/
section
noncomputable section
namespace Arithmetic.FourTermSeventhPowers
open Classical
namespace w279672
open Polynomial
abbrev w216463 (p : ℕ) [Fact p.Prime] := PadicAlgCl p
abbrev w857780 (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)
def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
def ex {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) : (w216463 p)[X] := P.comp (X + C a)
def w991681 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ) (P : (w216463 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))
theorem w350024 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl
theorem w506063 : mk 0 0 = 1 := rfl
theorem w685702 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simpa using w506063.symm
  | succ n ih =>
    rw [pow_succ, ih, w350024]
    congr 1 <;> push_cast <;> ring
theorem w072650 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero
theorem w052990 {x y : ℝ} (h : x ≤ y) (k : ℤ) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨h, fun _ => le_rfl⟩
theorem w729938 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))
theorem w543997 (p : ℕ) [Fact p.Prime] : ∃ φ : Valuation (w216463 p) Γ,
    ∀ c, φ c = if c = 0 then 0 else mk (Real.log ‖c‖) 0 := by
  refine ⟨
    { toFun := fun c => if c = 0 then 0 else mk (Real.log ‖c‖) 0
      map_zero' := by simp
      map_one' := by simpa using w506063
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, w350024, add_zero, norm_mul]
        rw [Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]
      map_add_le_max' := fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [hxy, hx, hy, ite_false]
        have hl : Real.log ‖x + y‖ ≤ max (Real.log ‖x‖) (Real.log ‖y‖) := by
          rcases le_total ‖x‖ ‖y‖ with h | h
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le h le_rfl))).trans (le_max_right _ _)
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le le_rfl h))).trans (le_max_left _ _)
        rcases le_total (Real.log ‖x‖) (Real.log ‖y‖) with h | h
        · rw [max_eq_right h] at hl
          exact (w052990 hl 0).trans (le_max_right _ _)
        · rw [max_eq_left h] at hl
          exact (w052990 hl 0).trans (le_max_left _ _) }, fun _ => rfl⟩
theorem w401881 (p : ℕ) [Fact p.Prime] (t : Bool) : ∃ φ : Valuation (w216463 p) Γ,
    ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0 := by
  cases t
  · exact ⟨1, fun c hc => by simp [Valuation.one_apply_of_ne_zero hc, w506063]⟩
  · obtain ⟨φ, hφ⟩ := w543997 p
    exact ⟨φ, fun c hc => by simp [hφ, hc]⟩
def w418424 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n
theorem w296691 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ w418424 φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le
theorem w840248 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : w418424 φ g P ≠ 0 := by
  intro h
  have h1 := w296691 φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1
theorem w223253 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    w418424 φ g 0 = 0 := by
  simp only [w418424, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le
theorem w217814 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = w418424 φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < w418424 φ g P := by
  obtain ⟨n0, w143865, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = w418424 φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨w143865, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (w296691 φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact w840248 φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)
theorem w954832 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    w418424 φ g (P + Q) ≤ max (w418424 φ g P) (w418424 φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (w296691 φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (w296691 φ g P n).trans (le_max_left _ _)
theorem w425003 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    w418424 φ g (P * Q) ≤ w418424 φ g P * w418424 φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (w296691 φ g P x.1) (w296691 φ g Q x.2)
theorem w942750 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    w418424 φ g (P * Q) = w418424 φ g P * w418424 φ g Q := by
  by_cases hP : P = 0
  · simp [hP, w223253]
  by_cases hQ : Q = 0
  · simp [hQ, w223253]
  refine le_antisymm (w425003 φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := w217814 φ hg P hP
  obtain ⟨j, hj, hj'⟩ := w217814 φ hg Q hQ
  have hA := w840248 φ hg hP
  have hB := w840248 φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have w728137 : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, w728137, hs, w728137, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact w729938 (hi' _ h) (w296691 φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (w418424 φ g P)]
      exact w729938 (hj' _ (by omega)) (w296691 φ g P _) hA
  calc w418424 φ g P * w418424 φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, w728137, hi, hj]
    _ ≤ w418424 φ g (P * Q) := w296691 φ g _ _
def w881034 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := w418424 φ g
  map_zero' := w223253 φ g
  map_one' := by
    show w418424 φ g 1 = 1
    rw [w418424, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := w942750 φ hg
  map_add_le_max' := w954832 φ g
theorem w209413 (p : ℕ) [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ)
    (φ : Valuation (w216463 p) Γ) (hφ : ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0)
    (P : (w216463 p)[X]) : w991681 a t s k P = w418424 φ (mk s k) (ex a P) := by
  unfold w991681 w418424
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [hφ _ (Polynomial.mem_support_iff.1 hn), w685702,
    w350024]
  congr 1
  ring
theorem w429564 {p : ℕ} [Fact p.Prime] (a : w216463 p) {P : (w216463 p)[X]} (hP : P ≠ 0) :
    ex a P ≠ 0 := by
  intro h
  apply hP
  have h2 : (ex a P).comp (X - C a) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← h2, h, Polynomial.zero_comp]
theorem w415297 (p : ℕ) [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ) :
    ∃ v : Valuation (w857780 p) Γ, ∀ P : (w216463 p)[X],
      v (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 a t s k P := by
  obtain ⟨φ, hφ⟩ := w401881 p t
  let V : Valuation (w216463 p)[X] Γ :=
    (w881034 φ (w072650 s k)).comap (Polynomial.compRingHom (X + C a))
  have hS : nonZeroDivisors (w216463 p)[X] ≤ V.supp.primeCompl := by
    intro P hP hsupp
    rw [SetLike.mem_coe, Valuation.mem_supp_iff] at hsupp
    exact w840248 _ (w072650 s k)
      (w429564 a (nonZeroDivisors.ne_zero hP)) hsupp
  refine ⟨V.extendToLocalization hS (w857780 p), fun P => ?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply, w209413 p a t s k φ hφ]
  rfl
def v481252 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ) : Valuation (w857780 p) Γ :=
  Classical.choose (w415297 p a t s k)
theorem w162595 (K : Type*) [Field K] :
    ∃ D : Derivation K (RatFunc K) (RatFunc K), D RatFunc.X = 1 ∧
      ∀ P : K[X], D (algebraMap K[X] (RatFunc K) P) =
        algebraMap K[X] (RatFunc K) (derivative P) := by
  let F := RatFunc K
  let i : K[X] →+* F := algebraMap K[X] F
  let g : K[X] →+* TrivSqZeroExt F F :=
    { toFun := fun P => TrivSqZeroExt.inl (i P) + TrivSqZeroExt.inr (i (derivative P))
      map_one' := by ext <;> simp
      map_mul' := by
        intro P Q
        ext
        · simp
        · simp [derivative_mul, smul_eq_mul]
          ring
      map_zero' := by ext <;> simp
      map_add' := by intro P Q; ext <;> simp <;> ring }
  have hgf : ∀ P, (g P).fst = i P := fun P => by simp [g]
  have hgs : ∀ P, (g P).snd = i (derivative P) := fun P => by simp [g]
  have hg : ∀ y : nonZeroDivisors K[X], IsUnit (g y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : (y : K[X]) ≠ 0 := nonZeroDivisors.ne_zero y.2
    rw [hgf]
    have h2 := (IsFractionRing.injective K[X] F).ne this
    rw [map_zero] at h2
    exact isUnit_iff_ne_zero.mpr h2
  let L : F →+* TrivSqZeroExt F F := IsLocalization.lift (M := nonZeroDivisors K[X]) hg
  have w467514 : ∀ P : K[X], L (i P) = g P := fun P => IsLocalization.lift_eq hg P
  have hfst : ∀ x : F, (L x).fst = x := by
    have h : ((TrivSqZeroExt.fstHom F F F).toRingHom).comp L = RingHom.id F := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [w467514 P]
      exact hgf P
    intro x
    exact congrArg (fun f : F →+* F => f x) h
  have hC : ∀ c : K, (L (algebraMap K F c)).snd = 0 := by
    intro c
    have : algebraMap K F c = i (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
    rw [this, w467514, hgs]
    simp
  let w407988 : F →ₗ[K] F :=
    { toFun := fun x => (L x).snd
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hfst, hC]
        simp }
  refine ⟨Derivation.mk' w407988 ?_, ?_, ?_⟩
  · intro a b
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [smul_eq_mul]
    ring
  · show (L RatFunc.X).snd = 1
    rw [← RatFunc.algebraMap_X]
    show (L (i Polynomial.X)).snd = 1
    rw [w467514, hgs]
    simp [i]
  · intro P
    show (L (i P)).snd = i (derivative P)
    rw [w467514, hgs]
theorem w064816 (p : ℕ) [Fact p.Prime] :
    ∃ D : Derivation (w216463 p) (w857780 p) (w857780 p), D RatFunc.X = 1 ∧
      ∀ P : (w216463 p)[X], D (algebraMap (w216463 p)[X] (w857780 p) P) = algebraMap (w216463 p)[X] (w857780 p) (derivative P) := by
  exact w162595 (w216463 p)
def w109557 (p : ℕ) [Fact p.Prime] : Derivation (w216463 p) (w857780 p) (w857780 p) := Classical.choose (w064816 p)
def w586882 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : w216463 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : w216463 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : w216463 p)‖
def w850021 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (P : (w216463 p)[X]) : (w216463 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)
def v231836 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (g : w857780 p) : w857780 p :=
  (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b g.num) -
    algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b g.denom)) /
    algebraMap (w216463 p)[X] (w857780 p) g.denom ^ 2
theorem w585412 {p : ℕ} [Fact p.Prime] (x y : w216463 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y
theorem w010223 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → w216463 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (w585412 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))
theorem w408300 {p : ℕ} [Fact p.Prime] (b : w216463 p) (A B : (w216463 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]
theorem w201265 {p : ℕ} [Fact p.Prime] (b : w216463 p) (A B : (w216463 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]
theorem w396985 {p : ℕ} [Fact p.Prime] (b : w216463 p) (A B : (w216463 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]
theorem w851929 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p)
    (P : (w216463 p)[X]) (n : ℕ) :
    (ex b (w850021 l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (w850021 l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, w850021, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp
theorem w660779 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b c : w216463 p) :
    w850021 l b (C c) = C (c * l c) := by
  simp only [w850021, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp
theorem w604771 {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩
theorem w759173 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl
theorem w354675 {p : ℕ} [Fact p.Prime] (b c : w216463 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    w991681 b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [w991681, ex, C_comp, Polynomial.support_C hc]
theorem w338133 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ w991681 b true s k P := by
  unfold w991681
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)
theorem w470175 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    w991681 b true s k P ≤ T := by
  unfold w991681
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)
theorem w369503 {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : w216463 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : w216463 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : w216463 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : w216463 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [w759173, zero_add]
  apply w604771
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith
theorem w970214 {p : ℕ} [Fact p.Prime] {e a : w216463 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)
theorem w843289 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) {ι : Type*}
    (s : Finset ι) (f : ι → w216463 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : w216463 p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := w010223 s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (w585412 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)
theorem w370039 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (A B : (w216463 p)[X]) :
    w991681 b true s k (w850021 l b (A + B) - w850021 l b A - w850021 l b B) ≤
      mk (Real.log ‖(p : w216463 p)‖) 0 * max (w991681 b true s k A) (w991681 b true s k B) := by
  refine w470175 b s k _ _ fun n hn => ?_
  have hc : (ex b (w850021 l b (A + B) - w850021 l b A - w850021 l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [w201265, coeff_sub, w851929, w408300, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := w970214 hn hb
    refine (w369503 s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((w338133 b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := w970214 hn hb
    refine (w369503 s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((w338133 b s k A n hA).trans (le_max_left _ _)) _
theorem w979792 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l)
    (a h : ℕ → w216463 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : w216463 p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (w585412 _ _).trans (max_le ?_ ?_)
  · exact w843289 l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine w010223 S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)
theorem w296258 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (A H : (w216463 p)[X]) :
    w991681 b true s k (w850021 l b (A * H) - A * w850021 l b H - w850021 l b A * H) ≤
      mk (Real.log ‖(p : w216463 p)‖) 0 * (w991681 b true s k A * w991681 b true s k H) := by
  refine w470175 b s k _ _ fun n hn => ?_
  have hc : (ex b (w850021 l b (A * H) - A * w850021 l b H - w850021 l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [w201265, coeff_sub, w851929, w396985, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := w979792 l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have w184933 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := w970214 hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul w184933
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul w184933
  refine (w369503 s k n _ _ hn w184933 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [w759173, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (w338133 b s k A _ hA) (w338133 b s k H _ hH)
def w642970 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (A B : (w216463 p)[X]) : w857780 p :=
  (algebraMap (w216463 p)[X] (w857780 p) B * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b A) -
    algebraMap (w216463 p)[X] (w857780 p) A * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b B)) /
    algebraMap (w216463 p)[X] (w857780 p) B ^ 2
theorem w094947 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (g : w857780 p) :
    v231836 l b g = w642970 l b g.num g.denom := rfl
theorem w426942 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X]) :
    v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 b true s k P :=
  Classical.choose_spec (w415297 p b true s k) P
theorem w165183 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) :
    v481252 b true s k (p : w857780 p) = mk (Real.log ‖(p : w216463 p)‖) 0 := by
  have hp : (p : w216463 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : w857780 p) = algebraMap (w216463 p)[X] (w857780 p) (C (p : w216463 p)) := by simp
  rw [e, w426942, w354675 b _ s k hp]
theorem w704860 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _
theorem w971153 {F : Type*} [Field F] (x y h w287158 w738747 w117276 w776358 w021243 : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * w776358 - x * h * w021243) / (y * h) ^ 2 - (y * w287158 - x * w738747) / y ^ 2 =
      (w776358 - x * w117276 - w287158 * h) / (y * h) - x * (w021243 - y * w117276 - w738747 * h) / (y * (y * h)) := by
  field_simp
  ring
theorem w636198 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p) (s : ℝ)
    (k : ℤ) (X Y H : (w216463 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    v481252 b true s k (w642970 l b (X * H) (Y * H) - w642970 l b X Y) ≤
      v481252 b true s k (p : w857780 p) *
        v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) X / algebraMap (w216463 p)[X] (w857780 p) Y) := by
  have hY' : algebraMap (w216463 p)[X] (w857780 p) Y ≠ 0 := by simpa using hY
  have w837062 : algebraMap (w216463 p)[X] (w857780 p) H ≠ 0 := by simpa using hH
  have hm := w296258 l hl b s k
  simp only [← w426942, map_sub, map_mul] at hm
  unfold w642970
  rw [map_mul, map_mul, w971153 _ _ _ _ _ _ _ _ hY' w837062]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine w704860 _ _ _ (algebraMap (w216463 p)[X] (w857780 p) X * algebraMap (w216463 p)[X] (w857780 p) H)
      _ _ ?_ (by field_simp)
    rw [w165183, map_mul]
    exact hm X H
  · refine w704860 _ _ _ (algebraMap (w216463 p)[X] (w857780 p) X *
      (algebraMap (w216463 p)[X] (w857780 p) Y * algebraMap (w216463 p)[X] (w857780 p) H)) _ _ ?_ (by field_simp)
    rw [w165183, map_mul, map_mul]
    calc _ ≤ v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) X) * (mk (Real.log ‖(p : w216463 p)‖) 0 *
          (v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) Y) *
            v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _
theorem w879800 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y w617143 w020316 : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = w617143) (h2 : t2 / y = w020316) :
    v (e / y) ≤ c * max (v w617143) (v w020316) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (w704860 v c e t2 y w020316 h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (w704860 v c e t1 y w617143 h h1).trans (mul_le_mul_right (le_max_left _ _) _)
theorem w921847 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p) (s : ℝ)
    (k : ℤ) (A B : (w216463 p)[X]) (hB : B ≠ 0) :
    v481252 b true s k (w642970 l b A B -
        v231836 l b (algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B)) ≤
      v481252 b true s k (p : w857780 p) *
        v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B)
  have hB' : algebraMap (w216463 p)[X] (w857780 p) B ≠ 0 := by simpa using hB
  have w393929 := RatFunc.num_div_denom
    (algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B)
  set g := algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B with hg
  have hM' : algebraMap (w216463 p)[X] (w857780 p) g.denom ≠ 0 := by simpa using hM
  have w168253 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (w216463 p)[X] (w857780 p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at w393929
    exact w393929.symm
  have e : w642970 l b A B - v231836 l b g =
      -(w642970 l b (A * g.denom) (B * g.denom) - w642970 l b A B) +
        (w642970 l b (g.num * B) (g.denom * B) - w642970 l b g.num g.denom) := by
    rw [w094947, w168253, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact w636198 l hl b s k A B g.denom hB hM
  · have := w636198 l hl b s k g.num g.denom B hM hB
    rwa [w393929] at this
theorem w451177 {F : Type*} [Field F] (a w128421 c e w015032 w271599 w685942 de w264436 w514074 w958220 w021764 : F)
    (hb : w128421 ≠ 0) (he : e ≠ 0) :
    ((w128421 * e) * w264436 - (a * e + c * w128421) * w021764) / (w128421 * e) ^ 2 - (w128421 * w015032 - a * w271599) / w128421 ^ 2 -
        (e * w685942 - c * de) / e ^ 2 =
      (w264436 - w514074 - w958220) / (w128421 * e) + (w514074 - a * de - w015032 * e) / (w128421 * e) +
        (w958220 - c * w271599 - w685942 * w128421) / (w128421 * e) -
        (a * e + c * w128421) * (w021764 - w128421 * de - w271599 * e) / ((w128421 * e) * (w128421 * e)) := by
  field_simp
  ring
theorem w331408 {F : Type*} [Field F] (a w128421 c e w015032 w271599 w685942 de w517781 w021764 : F)
    (hb : w128421 ≠ 0) (he : e ≠ 0) :
    ((w128421 * e) * w517781 - (a * c) * w021764) / (w128421 * e) ^ 2 - a / w128421 * ((e * w685942 - c * de) / e ^ 2) -
        c / e * ((w128421 * w015032 - a * w271599) / w128421 ^ 2) =
      (w517781 - a * w685942 - w015032 * c) / (w128421 * e) -
        (a * c) * (w021764 - w128421 * de - w271599 * e) / ((w128421 * e) * (w128421 * e)) := by
  field_simp
  ring
theorem w889694 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (x : w857780 p) (X H : (w216463 p)[X]) :
    v481252 b true s k (x * (algebraMap (w216463 p)[X] (w857780 p) (w850021 l b (X * H)) -
        algebraMap (w216463 p)[X] (w857780 p) X * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b H) -
        algebraMap (w216463 p)[X] (w857780 p) (w850021 l b X) * algebraMap (w216463 p)[X] (w857780 p) H)) ≤
      v481252 b true s k (p : w857780 p) *
        v481252 b true s k (x * (algebraMap (w216463 p)[X] (w857780 p) X * algebraMap (w216463 p)[X] (w857780 p) H)) := by
  have hm := w296258 l hl b s k X H
  simp only [← w426942, map_sub, map_mul] at hm
  rw [w165183, map_mul, map_mul]
  calc _ ≤ v481252 b true s k x * (mk (Real.log ‖(p : w216463 p)‖) 0 *
        (v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) X) *
          v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (v481252 b true s k) (algebraMap (w216463 p)[X] (w857780 p) X)]
      exact mul_left_comm _ _ _
theorem w674202 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (X H : (w216463 p)[X]) :
    v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) (w850021 l b (X + H)) -
        algebraMap (w216463 p)[X] (w857780 p) (w850021 l b X) - algebraMap (w216463 p)[X] (w857780 p) (w850021 l b H)) ≤
      v481252 b true s k (p : w857780 p) * max (v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) X))
        (v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) H)) := by
  have ha := w370039 l hl b s k X H
  simp only [← w426942, map_sub] at ha
  rwa [w165183]
theorem w796847 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (g h : w857780 p) :
    v481252 b true s k (v231836 l b (g + h) - v231836 l b g - v231836 l b h) ≤
      v481252 b true s k (p : w857780 p) * max (v481252 b true s k g) (v481252 b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (w216463 p)[X] (w857780 p) g.denom ≠ 0 := by simpa using hB
  have w745764 : algebraMap (w216463 p)[X] (w857780 p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (w216463 p)[X] (w857780 p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (w216463 p)[X] (w857780 p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := w921847 l hl b s k (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : v231836 l b (g + h) - v231836 l b g - v231836 l b h =
      -(w642970 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - v231836 l b (g + h)) +
        (w642970 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          w642970 l b g.num g.denom - w642970 l b h.num h.denom) := by
    rw [w094947 l b g, w094947 l b h]; ring
  rw [e]
  have hmax : v481252 b true s k (g + h) ≤ max (v481252 b true s k g) (v481252 b true s k h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [w642970]
  rw [map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.denom h.denom,
    map_add (algebraMap (w216463 p)[X] (w857780 p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.num h.denom,
    map_mul (algebraMap (w216463 p)[X] (w857780 p)) h.num g.denom,
    w451177 _ _ _ _ _ _ _ _ _ (algebraMap (w216463 p)[X] (w857780 p) (w850021 l b (g.num * h.denom)))
      (algebraMap (w216463 p)[X] (w857780 p) (w850021 l b (h.num * g.denom))) _ hB' w745764]
  have w931373 : algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p) h.denom /
      (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have w355847 : algebraMap (w216463 p)[X] (w857780 p) h.num * algebraMap (w216463 p)[X] (w857780 p) g.denom /
      (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := w674202 l hl b s k (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.num h.denom,
      map_mul (algebraMap (w216463 p)[X] (w857780 p)) h.num g.denom] at ha
    exact w879800 _ _ _ _ _ _ _ _ ha w931373 w355847
  · have hm := w889694 l hl b s k 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (w704860 _ _ _ _ _ _ hm w931373).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := w889694 l hl b s k 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (w704860 _ _ _ _ _ _ hm w355847).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := w889694 l hl b s k
      (algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p) h.denom +
        algebraMap (w216463 p)[X] (w857780 p) h.num * algebraMap (w216463 p)[X] (w857780 p) g.denom) g.denom h.denom
    refine (w704860 _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp
theorem w871513 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (g h : w857780 p) :
    v481252 b true s k (v231836 l b (g * h) - g * v231836 l b h - h * v231836 l b g) ≤
      v481252 b true s k (p : w857780 p) * (v481252 b true s k g * v481252 b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (w216463 p)[X] (w857780 p) g.denom ≠ 0 := by simpa using hB
  have w745764 : algebraMap (w216463 p)[X] (w857780 p) h.denom ≠ 0 := by simpa using hE
  have w728137 : algebraMap (w216463 p)[X] (w857780 p) (g.num * h.num) /
      algebraMap (w216463 p)[X] (w857780 p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := w921847 l hl b s k (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [w728137] at hR
  rw [← Valuation.map_mul (v481252 b true s k) g h]
  have e : v231836 l b (g * h) - g * v231836 l b h - h * v231836 l b g =
      -(w642970 l b (g.num * h.num) (g.denom * h.denom) - v231836 l b (g * h)) +
        (w642970 l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (w216463 p)[X] (w857780 p) g.num / algebraMap (w216463 p)[X] (w857780 p) g.denom *
            w642970 l b h.num h.denom -
          algebraMap (w216463 p)[X] (w857780 p) h.num / algebraMap (w216463 p)[X] (w857780 p) h.denom *
            w642970 l b g.num g.denom) := by
    rw [hg, hh, w094947 l b g, w094947 l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [w642970]
  rw [map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.denom h.denom,
    map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.num h.num,
    w331408 _ _ _ _ _ _ _ _ _ _ hB' w745764]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := w889694 l hl b s k 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine w704860 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := w889694 l hl b s k
      (algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p) h.num) g.denom h.denom
    refine w704860 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
theorem w353547 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) :
    v481252 b true s k (v231836 l b (p : w857780 p) - p) ≤
      v481252 b true s k (p : w857780 p) * v481252 b true s k (p : w857780 p) := by
  have hp0 : (p : w216463 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (w216463 p)[X] (w857780 p) (C (p : w216463 p)) / algebraMap (w216463 p)[X] (w857780 p) 1 =
      (p : w857780 p) := by simp
  have hR := w921847 l hl b s k (C (p : w216463 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : w642970 l b (C (p : w216463 p)) 1 - (p : w857780 p) =
      algebraMap (w216463 p)[X] (w857780 p) (C ((p : w216463 p) * (l p - 1 - l 1))) := by
    unfold w642970
    rw [← C_1, w660779, w660779]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : v231836 l b (p : w857780 p) - p =
      -(w642970 l b (C (p : w216463 p)) 1 - v231836 l b (p : w857780 p)) +
        (w642970 l b (C (p : w216463 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, w426942, w165183]
  have h1 : ‖l 1‖ ≤ ‖(p : w216463 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : w216463 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (w585412 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : w216463 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [w991681, ex]
  rw [w354675 b _ s k he]
  have hb : ‖(p : w216463 p) * (l p - 1 - l 1)‖ ≤ ‖(p : w216463 p)‖ * ‖(p : w216463 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using w369503 s k 0 _ _ he hp0 hb
theorem w926563 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p) (s : ℝ)
    (k : ℤ) : IsHomogeneousSubalgebraCondition p (v481252 b true s k) (v231836 l b) :=
  ⟨w796847 l hl b s k, w871513 l hl b s k, w353547 l hl b s k⟩
theorem w332261 {p : ℕ} [Fact p.Prime] (x y : w216463 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y
theorem w870209 (x y : ℝ) : mk x 0 * mk y 0 = mk (x + y) 0 := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl
theorem w970765 {x y : ℝ} (h : x ≤ y) : mk x 0 ≤ mk y 0 := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_mono ⟨h, le_rfl⟩
theorem w796444 (x : ℝ) (n : ℕ) : mk x 0 ^ n = mk (n * x) 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, w870209]
    congr 1
    push_cast
    ring
theorem w375292 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → w216463 p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w332261 _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem w784058 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) :
    ‖l 1‖ ≤ ‖(p : w216463 p)‖ := by
  have h := hl.1 1 1 one_ne_zero one_ne_zero
  have e : l (1 * 1) - l 1 - l 1 = -l 1 := by rw [mul_one]; ring
  rwa [e, norm_neg] at h
theorem w230172 {p : ℕ} [Fact p.Prime] (j : ℕ) : ‖(j : w216463 p)‖ ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    exact (w332261 _ _).trans (max_le ih norm_one.le)
theorem w174883 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) (j : ℕ) :
    ‖(j : w216463 p) * l j‖ ≤ ‖(p : w216463 p)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := hl.2.1 (j : w216463 p) 1
    have hm : max ‖(j : w216463 p)‖ ‖(1 : w216463 p)‖ ≤ 1 := max_le (w230172 j) norm_one.le
    have h3 : ‖((j : w216463 p) + 1) * l ((j : w216463 p) + 1) - (j : w216463 p) * l j - 1 * l 1‖ ≤
        ‖(p : w216463 p)‖ :=
      h2.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (le_of_eq (mul_one _)))
    have e : ((j + 1 : ℕ) : w216463 p) * l ((j + 1 : ℕ) : w216463 p) =
        (((j : w216463 p) + 1) * l ((j : w216463 p) + 1) - (j : w216463 p) * l j - 1 * l 1) +
          ((j : w216463 p) * l j + 1 * l 1) := by push_cast; ring
    rw [e]
    refine (w332261 _ _).trans (max_le h3 ((w332261 _ _).trans (max_le ih ?_)))
    simpa using w784058 hl
theorem w556995 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) {β : w216463 p}
    (hβ : β ≠ 0) (m : ℕ) : ‖l (β ^ m) - (m : w216463 p) * l β‖ ≤ ‖(p : w216463 p)‖ := by
  induction m with
  | zero => simpa using w784058 hl
  | succ m ih =>
    have h := hl.1 (β ^ m) β (pow_ne_zero _ hβ) hβ
    have e : l (β ^ (m + 1)) - ((m + 1 : ℕ) : w216463 p) * l β =
        (l (β ^ m * β) - l (β ^ m) - l β) + (l (β ^ m) - (m : w216463 p) * l β) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact (w332261 _ _).trans (max_le h ih)
theorem w314020 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) {ι : Type*}
    (s : Finset ι) (f : ι → w216463 p) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : w216463 p)‖ * M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, ‖f j‖ ≤ M := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hS := w375292 s f hM hs
    have h3 : ‖(f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
        (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)‖ ≤ ‖(p : w216463 p)‖ * M :=
      (hl.2.1 (f i) (∑ j ∈ s, f j)).trans
        (mul_le_mul_of_nonneg_left (max_le hi' hS) (norm_nonneg _))
    have e : (f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) -
        (f i * l (f i) + ∑ j ∈ s, f j * l (f j)) =
        ((f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
          (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)) +
        ((∑ j ∈ s, f j) * l (∑ j ∈ s, f j) - ∑ j ∈ s, f j * l (f j)) := by ring
    rw [e]
    exact (w332261 _ _).trans (max_le h3 (ih hs))
theorem w598233 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) (c β : w216463 p)
    (hβ : β ≠ 0) (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : k ≤ n → ‖c * β ^ (n - k)‖ ≤ M) :
    ‖c * (n.choose k : w216463 p) * β ^ (n - k) * l (c * (n.choose k : w216463 p) * β ^ (n - k)) -
      c * (n.choose k : w216463 p) * β ^ (n - k) * (l c + ((n - k : ℕ) : w216463 p) * l β)‖ ≤
      ‖(p : w216463 p)‖ * M := by
  have w729626 : 0 ≤ ‖(p : w216463 p)‖ * M := mul_nonneg (norm_nonneg _) hM
  by_cases w999132 : k ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp w999132)]
    simpa using w729626
  by_cases hc0 : c = 0
  · simpa [hc0] using w729626
  set C : w216463 p := (n.choose k : w216463 p) with w517777
  set q : w216463 p := β ^ (n - k) with hq
  have w819175 : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos w999132).ne'
  have w190203 : q ≠ 0 := pow_ne_zero _ hβ
  have w177481 : ‖C‖ ≤ 1 := w230172 _
  have hT : ‖c * C * q‖ ≤ M := by
    have := hc w999132
    rw [norm_mul] at this
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖C‖ * ‖q‖ ≤ ‖c‖ * 1 * ‖q‖ := by gcongr
      _ ≤ M := by rw [mul_one]; exact this
  have e : c * C * q * l (c * C * q) - c * C * q * (l c + ((n - k : ℕ) : w216463 p) * l β) =
      ((c * C * q * (l (c * (C * q)) - l c - l (C * q)) +
        c * C * q * (l (C * q) - l C - l q)) +
        c * C * q * (l q - ((n - k : ℕ) : w216463 p) * l β)) + c * q * (C * l C) := by
    rw [← mul_assoc c C q]; ring
  rw [e]
  have w747348 : ‖c * C * q * (l (c * (C * q)) - l c - l (C * q))‖ ≤ ‖(p : w216463 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : w216463 p)‖]
    exact mul_le_mul hT (hl.1 _ _ hc0 (mul_ne_zero w819175 w190203)) (norm_nonneg _) hM
  have w583709 : ‖c * C * q * (l (C * q) - l C - l q)‖ ≤ ‖(p : w216463 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : w216463 p)‖]
    exact mul_le_mul hT (hl.1 _ _ w819175 w190203) (norm_nonneg _) hM
  have w462446 : ‖c * C * q * (l q - ((n - k : ℕ) : w216463 p) * l β)‖ ≤ ‖(p : w216463 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : w216463 p)‖]
    exact mul_le_mul hT (w556995 hl hβ _) (norm_nonneg _) hM
  have w810668 : ‖c * q * (C * l C)‖ ≤ ‖(p : w216463 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : w216463 p)‖]
    exact mul_le_mul (hc w999132) (w174883 hl _) (norm_nonneg _) hM
  exact (w332261 _ _).trans (max_le ((w332261 _ _).trans
    (max_le ((w332261 _ _).trans (max_le w747348 w583709)) w462446)) w810668)
theorem w273635 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (P : (w216463 p)[X]) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 a true s 0 P :=
  Classical.choose_spec (w415297 p a true s 0) P
theorem w323338 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (P : (w216463 p)[X]) (n : ℕ)
    (hn : (ex a P).coeff n ≠ 0) :
    mk (Real.log ‖(ex a P).coeff n‖ + n * s) 0 ≤
      v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) P) := by
  rw [w273635]
  unfold w991681
  have h := Finset.le_sup (f := fun n : ℕ => mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) +
    (n : ℝ) * s) (0 * (n : ℤ))) (mem_support_iff.mpr hn)
  simpa using h
theorem w849639 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s t : ℝ) (P : (w216463 p)[X])
    (h : ∀ n, (ex a P).coeff n ≠ 0 → Real.log ‖(ex a P).coeff n‖ + n * s ≤ t) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) P) ≤ mk t 0 := by
  rw [w273635]
  unfold w991681
  refine Finset.sup_le fun n hn => ?_
  simp only [↓reduceIte, zero_mul]
  exact w970765 (h n (mem_support_iff.mp hn))
theorem w104068 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s t : ℝ) (e : w216463 p)
    (he : ‖e‖ ≤ Real.exp t) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) (C e)) ≤ mk t 0 := by
  refine w849639 a s t _ fun n hn => ?_
  simp only [ex, C_comp, coeff_C] at hn ⊢
  split_ifs at hn ⊢ with h0
  · subst h0
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hn
    simpa using (Real.log_le_iff_le_exp hpos).mpr he
  · exact absurd rfl hn
theorem w313251 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) :
    mk (Real.log ‖(p : w216463 p)‖) 0 ≤ v481252 a true s 0 (p : w857780 p) := by
  have hp : (p : w216463 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : (p : w857780 p) = algebraMap (w216463 p)[X] (w857780 p) (C (p : w216463 p)) := by simp
  have h := w323338 a s (C (p : w216463 p)) 0 (by simpa [ex] using hp)
  rw [e]
  simpa [ex] using h
theorem w922983 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) (X - C b)) ≤ mk s 0 := by
  refine w849639 a s s _ fun n hn => ?_
  rcases n with _ | _ | n
  · simp only [ex, sub_comp, X_comp, C_comp, coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero,
      zero_add] at hn ⊢
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hn
    rw [norm_sub_rev] at hpos
    have := (Real.log_le_iff_le_exp hpos).mpr hb
    rw [norm_sub_rev]
    simpa using this
  · simp [ex, coeff_X] at hn ⊢
  · exfalso
    apply hn
    simp [ex, coeff_X]
theorem w959212 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (s t : ℝ) (hb : ‖b - a‖ ≤ Real.exp s)
    (N : ℕ) (e : ℕ → w216463 p) (h : ∀ k ∈ Finset.range N, ‖e k‖ ≤ Real.exp (t - k * s)) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) (∑ k ∈ Finset.range N, C (e k) * (X - C b) ^ k)) ≤
      mk t 0 := by
  rw [map_sum]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  calc _ ≤ mk (t - k * s) 0 * mk s 0 ^ k :=
        mul_le_mul' (w104068 a s _ _ (h k hk)) (pow_le_pow_left' (w922983 a b s hb) k)
    _ = mk t 0 := by
        rw [w796444, w870209]
        congr 1
        ring
theorem w161191 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) :
    (ex a P).natDegree = P.natDegree := by
  rw [ex, ← taylor_apply, natDegree_taylor]
theorem w760398 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (P : (w216463 p)[X]) (k : ℕ) :
    (ex b P).coeff k = ∑ n ∈ Finset.range (P.natDegree + 1),
      (ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k) := by
  have e1 : ex b P = taylor (b - a) (ex a P) := by
    simp only [ex, ← taylor_apply, taylor_taylor, sub_add_cancel]
  rw [e1, taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
      (by rw [w161191]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_monomial]
  ring
theorem w578798 {p : ℕ} [Fact p.Prime] (N : ℕ) (f : ℕ → w216463 p) (q : (w216463 p)[X]) :
    (∑ n ∈ Finset.range N, C (f n) * X ^ n).comp q = ∑ n ∈ Finset.range N, C (f n) * q ^ n := by
  simp [sum_comp, mul_comp]
theorem w199250 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (P : (w216463 p)[X]) :
    w850021 l b P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C ((ex b P).coeff k * l ((ex b P).coeff k)) * (X - C b) ^ k := by
  rw [w850021, sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
    (by rw [w161191]; exact Nat.lt_succ_self _), w578798]
theorem w687002 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) :
    P = ∑ n ∈ Finset.range (P.natDegree + 1), C ((ex a P).coeff n) * (X - C a) ^ n := by
  have e1 : P = (ex a P).comp (X - C a) := by
    rw [ex, comp_assoc]
    simp
  conv_lhs => rw [e1, as_sum_range_C_mul_X_pow' (ex a P)
    (by rw [w161191]; exact Nat.lt_succ_self (P.natDegree))]
  rw [w578798]
theorem w822528 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N, C ((n.choose k : w216463 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      (X - C a) ^ n := by
  have e : X - C a = (X - C b) + C (b - a) := by rw [C_sub]; ring
  have hsub : Finset.range (n + 1) ⊆ Finset.range N := fun x hx => by
    simp only [Finset.mem_range] at hx ⊢; omega
  rw [e, add_pow, ← Finset.sum_subset hsub (fun k _ hk => ?_)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
theorem w113460 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N,
      C (((n - k : ℕ) : w216463 p) * (n.choose k : w216463 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      C (b - a) * (n : (w216463 p)[X]) * (X - C a) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  rw [Nat.add_one_sub_one, ← w822528 a b N m (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have w083233 : ((m + 1 - k : ℕ) : w216463 p) * ((m + 1).choose k : w216463 p) =
      ((m + 1 : ℕ) : w216463 p) * (m.choose k : w216463 p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← Nat.choose_mul_succ_eq, mul_comm]
  by_cases hk : k ≤ m
  · have hp : (b - a) ^ (m + 1 - k) = (b - a) * (b - a) ^ (m - k) := by
      rw [Nat.sub_add_comm hk, pow_succ, mul_comm]
    rw [w083233, hp]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [not_le] at hk
    have h0 : ((m + 1 - k : ℕ) : w216463 p) * ((m + 1).choose k : w216463 p) = 0 := by
      rw [w083233, Nat.choose_eq_zero_of_lt hk]; simp
    rw [h0, Nat.choose_eq_zero_of_lt hk]
    simp
theorem w585970 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) :
    derivative P = ∑ n ∈ Finset.range (P.natDegree + 1),
      C ((ex a P).coeff n) * ((n : (w216463 p)[X]) * (X - C a) ^ (n - 1)) := by
  conv_lhs => rw [w687002 a P]
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul, derivative_pow]
  simp
theorem w349847 {p : ℕ} [Fact p.Prime] (N : ℕ) (w : ℕ → w216463 p) (u : ℕ → ℕ → w216463 p)
    (Y : (w216463 p)[X]) :
    ∑ n ∈ Finset.range N, C (w n) * ∑ k ∈ Finset.range N, C (u n k) * Y ^ k =
      ∑ k ∈ Finset.range N, C (∑ n ∈ Finset.range N, w n * u n k) * Y ^ k := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [C_mul]
  ring
theorem w315869 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (a b : w216463 p) (P : (w216463 p)[X]) :
    w850021 l b P - w850021 l a P - C ((b - a) * l (b - a)) * derivative P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C ((ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : w216463 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : w216463 p) * l (b - a))) *
        (X - C b) ^ k := by
  have hA : w850021 l a P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l ((ex a P).coeff n) *
        ((n.choose k : w216463 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [w199250 l a P, ← w349847]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [w822528 a b _ n (Finset.mem_range.mp hn)]
  have hB : C ((b - a) * l (b - a)) * derivative P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l (b - a) *
        (((n - k : ℕ) : w216463 p) * (n.choose k : w216463 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [w585970 a P, Finset.mul_sum _ _ (C ((b - a) * l (b - a))), ← w349847]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [w113460 a b _ n (Finset.mem_range.mp hn)]
    rw [C_mul, C_mul]
    ring
  rw [w199250 l b P, hA, hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_mul, ← sub_mul, ← C_sub, ← C_sub]
  congr 2
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring
theorem w497363 {p : ℕ} [Fact p.Prime] (c β : w216463 p) (s L : ℝ) (n k : ℕ) (w999132 : k ≤ n)
    (hc : ‖c‖ ≤ Real.exp (L - n * s)) (hβ : ‖β‖ ≤ Real.exp s) :
    ‖c * β ^ (n - k)‖ ≤ Real.exp (L - k * s) := by
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖β‖ ^ (n - k) ≤ Real.exp (L - n * s) * Real.exp s ^ (n - k) := by gcongr
    _ = Real.exp (L - k * s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub w999132]
      congr 1
      ring
theorem w820848 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (a b : w216463 p)
    (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) (hba : b ≠ a) (P : (w216463 p)[X]) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p)
      (w850021 l b P - w850021 l a P - C ((b - a) * l (b - a)) * derivative P)) ≤
      v481252 a true s 0 (p : w857780 p) * v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) P) := by
  by_cases hP : P = 0
  · subst hP
    simp [w850021, ex]
  have hex : ex a P ≠ 0 := by
    intro h
    apply hP
    rw [w687002 a P]
    simp [h]
  obtain ⟨n0, w143865, hmax⟩ := Finset.exists_max_image (ex a P).support
    (fun n => Real.log ‖(ex a P).coeff n‖ + n * s) (Polynomial.nonempty_support_iff.mpr hex)
  have hc : ∀ n, ‖(ex a P).coeff n‖ ≤
      Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - n * s) := by
    intro n
    by_cases h0 : (ex a P).coeff n = 0
    · rw [h0, norm_zero]; exact (Real.exp_pos _).le
    · have h1 := hmax n (mem_support_iff.mpr h0)
      have hpos : 0 < ‖(ex a P).coeff n‖ := norm_pos_iff.mpr h0
      rw [← Real.log_le_iff_le_exp hpos]
      linarith
  have hβ : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hp : (p : w216463 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have w032394 : ∀ k ∈ Finset.range (P.natDegree + 1),
      ‖(ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : w216463 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : w216463 p) * l (b - a))‖ ≤
        Real.exp (Real.log ‖(p : w216463 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s) := by
    intro k _
    have hM : 0 ≤ Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
      (Real.exp_pos _).le
    have hT : ∀ n ∈ Finset.range (P.natDegree + 1),
        ‖(ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k)‖ ≤
          Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      intro n _
      by_cases w999132 : k ≤ n
      · have h1 := w497363 _ _ s _ n k w999132 (hc n) hb
        rw [norm_mul, norm_mul]
        rw [norm_mul] at h1
        calc _ ≤ ‖(ex a P).coeff n‖ * 1 * ‖(b - a) ^ (n - k)‖ := by
              gcongr
              exact w230172 _
          _ ≤ _ := by rw [mul_one]; exact h1
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp w999132)]
        simpa using hM
    have h1 := w314020 hl (Finset.range (P.natDegree + 1))
      (fun n => (ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k)) hM hT
    rw [← w760398] at h1
    have h2 : ‖∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k)) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : w216463 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : w216463 p) * l (b - a))‖ ≤
        ‖(p : w216463 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      rw [← Finset.sum_sub_distrib]
      exact w375292 _ _ (mul_nonneg (norm_nonneg _) hM) fun n _ =>
        w598233 hl _ _ hβ n k hM fun w999132 => w497363 _ _ s _ n k w999132 (hc n) hb
    have e : ∀ x y z : w216463 p, x - z = (x - y) + (y - z) := fun x y z => by ring
    rw [e _ (∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k)))]
    calc _ ≤ ‖(p : w216463 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
          (w332261 _ _).trans (max_le h1 h2)
      _ = _ := by
          rw [show Real.log ‖(p : w216463 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s =
            Real.log ‖(p : w216463 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) by ring,
            Real.exp_add, Real.exp_log (norm_pos_iff.mpr hp)]
  rw [w315869]
  calc _ ≤ mk (Real.log ‖(p : w216463 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s)) 0 :=
        w959212 a b s _ hb _ _ w032394
    _ = mk (Real.log ‖(p : w216463 p)‖) 0 * mk (Real.log ‖(ex a P).coeff n0‖ + n0 * s) 0 :=
        (w870209 _ _).symm
    _ ≤ _ := mul_le_mul' (w313251 a s) (w323338 a s P n0 (mem_support_iff.mp w143865))
theorem w954917 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (a b : w216463 p) (s : ℝ)
    (hb : ‖b - a‖ ≤ Real.exp s) (g : w857780 p) :
    v481252 a true s 0 (v231836 l b g - v231836 l a g - algebraMap (w216463 p) (w857780 p) ((b - a) * l (b - a)) * w109557 p g) ≤
      v481252 a true s 0 (p : w857780 p) * v481252 a true s 0 g := by
  by_cases hba : b = a
  · subst hba
    simp
  have hQ : algebraMap (w216463 p)[X] (w857780 p) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (w216463 p)[X] (w857780 p))).mpr g.denom_ne_zero
  have hg : g = algebraMap (w216463 p)[X] (w857780 p) g.num / algebraMap (w216463 p)[X] (w857780 p) g.denom :=
    (RatFunc.num_div_denom g).symm
  have hD : ∀ P : (w216463 p)[X], w109557 p (algebraMap (w216463 p)[X] (w857780 p) P) =
      algebraMap (w216463 p)[X] (w857780 p) (derivative P) := (Classical.choose_spec (w064816 p)).2
  have w190810 : ∀ x : w216463 p, algebraMap (w216463 p)[X] (w857780 p) (C x) = algebraMap (w216463 p) (w857780 p) x :=
    fun x => by
      rw [IsScalarTower.algebraMap_apply (w216463 p) (w216463 p)[X] (w857780 p), Polynomial.algebraMap_eq]
  have w105040 : w109557 p g = (algebraMap (w216463 p)[X] (w857780 p) g.denom *
      algebraMap (w216463 p)[X] (w857780 p) (derivative g.num) - algebraMap (w216463 p)[X] (w857780 p) g.num *
      algebraMap (w216463 p)[X] (w857780 p) (derivative g.denom)) /
        algebraMap (w216463 p)[X] (w857780 p) g.denom ^ 2 := by
    conv_lhs => rw [hg]
    rw [Derivation.leibniz_div, hD, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have key : v231836 l b g - v231836 l a g - algebraMap (w216463 p) (w857780 p) ((b - a) * l (b - a)) * w109557 p g =
      (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p)
        (w850021 l b g.num - w850021 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p)
        (w850021 l b g.denom - w850021 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) /
        algebraMap (w216463 p)[X] (w857780 p) g.denom ^ 2 := by
    unfold v231836
    rw [w105040]
    simp only [map_sub, map_mul, w190810]
    ring
  set v := v481252 a true s 0
  have hA : v (algebraMap (w216463 p)[X] (w857780 p) g.denom) ≠ 0 := (Valuation.ne_zero_iff v).mpr hQ
  have hnum : v (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p)
        (w850021 l b g.num - w850021 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p)
        (w850021 l b g.denom - w850021 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) ≤
      v (p : w857780 p) * v (algebraMap (w216463 p)[X] (w857780 p) g.num) *
        v (algebraMap (w216463 p)[X] (w857780 p) g.denom) := by
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (w216463 p)[X] (w857780 p) g.denom) *
            (v (p : w857780 p) * v (algebraMap (w216463 p)[X] (w857780 p) g.num)) :=
            mul_le_mul' le_rfl (w820848 l hl a b s hb hba g.num)
        _ = _ := by rw [mul_comm]
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (w216463 p)[X] (w857780 p) g.num) *
            (v (p : w857780 p) * v (algebraMap (w216463 p)[X] (w857780 p) g.denom)) :=
            mul_le_mul' le_rfl (w820848 l hl a b s hb hba g.denom)
        _ = _ := by rw [mul_left_comm, mul_assoc]
  rw [key]
  conv_rhs => rw [hg]
  rw [map_div₀, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
  calc _ ≤ v (p : w857780 p) * v (algebraMap (w216463 p)[X] (w857780 p) g.num) *
        v (algebraMap (w216463 p)[X] (w857780 p) g.denom) * (v (algebraMap (w216463 p)[X] (w857780 p) g.denom) ^ 2)⁻¹ :=
        mul_le_mul' hnum le_rfl
    _ = _ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_assoc _ (v (algebraMap (w216463 p)[X] (w857780 p) g.denom)),
        mul_inv_cancel₀ hA, mul_one, mul_assoc]
def v566950 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : w216463 p) : w216463 p :=
  Classical.epsilon fun y => ‖y - x‖ < Real.exp s
abbrev w362565 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) : Type :=
  Option {x : w216463 p // ‖x - a‖ ≤ Real.exp s ∧ v566950 s x = x}
def w531359 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (s : ℝ) (x : w216463 p) : w216463 p :=
  if ∃ y ∈ Z, ‖y - x‖ < Real.exp s then Classical.epsilon fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s
  else x
def w635675 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (a : w216463 p) (s : ℝ) : w362565 a s → w216463 p
  | none => a
  | some x => w531359 Z s x.1
def w882494 {p : ℕ} [Fact p.Prime] {a : w216463 p} {s : ℝ} : w362565 a s → ℤ
  | none => 1
  | some _ => -1
theorem w776074 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem w998845 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem w296406 (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  simp [logLeNatAbs, mk]
theorem w234564 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  simp [primrecSucc, mk]
theorem w514901 : logLeNatAbs 0 = 0 := by simp [logLeNatAbs]
theorem w678367 : primrecSucc 0 = 0 := by simp [primrecSucc]
theorem w179419 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩
theorem w079688 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex
theorem w529074 : (1 : Γ) = mk 0 0 := rfl
theorem w970352 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    logLeNatAbs (γ / δ) = logLeNatAbs γ - logLeNatAbs δ := by
  obtain ⟨x, k, rfl⟩ := w179419 γ hγ
  obtain ⟨y, j, rfl⟩ := w179419 δ hδ
  rw [div_eq_mul_inv, w998845, w776074]
  simp only [w296406]; ring
theorem w115917 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    primrecSucc (γ / δ) = primrecSucc γ - primrecSucc δ := by
  obtain ⟨x, k, rfl⟩ := w179419 γ hγ
  obtain ⟨y, j, rfl⟩ := w179419 δ hδ
  rw [div_eq_mul_inv, w998845, w776074]
  simp only [w234564]; ring
theorem w830642 {p : ℕ} [Fact p.Prime] (v : Valuation (w857780 p) Γ) (g : w857780 p)
    (hg : g ≠ 0) :
    v g = v (algebraMap (w216463 p)[X] (w857780 p) g.num) / v (algebraMap (w216463 p)[X] (w857780 p) g.denom) ∧
    v (algebraMap (w216463 p)[X] (w857780 p) g.num) ≠ 0 ∧
    v (algebraMap (w216463 p)[X] (w857780 p) g.denom) ≠ 0 := by
  refine ⟨by rw [← map_div₀, RatFunc.num_div_denom], ?_, ?_⟩
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _),
      RatFunc.num_eq_zero_iff]
    exact hg
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _)]
    exact RatFunc.denom_ne_zero g
theorem w912262 {p : ℕ} [Fact p.Prime] (v w : Valuation (w857780 p) Γ)
    (h : ∀ P, logLeNatAbs (v (algebraMap (w216463 p)[X] (w857780 p) P)) = logLeNatAbs (w (algebraMap (w216463 p)[X] (w857780 p) P)))
    (g : w857780 p) : logLeNatAbs (v g) = logLeNatAbs (w g) := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨w573381, hv1, w291978⟩ := w830642 v g hg
  obtain ⟨hw, hw1, w503105⟩ := w830642 w g hg
  rw [w573381, hw, w970352 _ _ hv1 w291978, w970352 _ _ hw1 w503105, h, h]
theorem w128686 {p : ℕ} [Fact p.Prime] (v : Valuation (w857780 p) Γ)
    (h : ∀ P, primrecSucc (v (algebraMap (w216463 p)[X] (w857780 p) P)) = 0) (g : w857780 p) : primrecSucc (v g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, w678367]
  obtain ⟨w573381, hv1, w291978⟩ := w830642 v g hg
  rw [w573381, w115917 _ _ hv1 w291978, h, h, sub_zero]
theorem w549590 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (w216463 p)[X]) : v481252 a t s k (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 a t s k P := by
  unfold v481252; exact Classical.choose_spec (w415297 p a t s k) P
theorem w812160 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) :
    ex a P = taylor a P := by
  rw [taylor_apply]; rfl
theorem w869274 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) (h : P ≠ 0) :
    ex a P ≠ 0 := by
  rw [w812160, Ne, taylor_eq_zero]; exact h
theorem w300643 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ) :
    w991681 a t s k (0 : (w216463 p)[X]) = 0 := by
  simp only [w991681, ex, zero_comp, support_zero, Finset.sup_empty]; rfl
theorem w608925 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (k : ℤ)
    (P : (w216463 p)[X]) (h : P ≠ 0) : ∃ n ∈ (ex a P).support,
      w991681 a true s k P = mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  unfold w991681
  exact Finset.exists_mem_eq_sup _ (nonempty_support_iff.mpr (w869274 a P h)) _
theorem w041238 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ w991681 a true s k P := by
  unfold w991681
  exact Finset.le_sup (f := fun n : ℕ =>
    mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))) hn
theorem w363466 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    Real.log ‖(ex a P).coeff n‖ + n * s ≤ logLeNatAbs (w991681 a true s k P) := by
  have hP : P ≠ 0 := by
    rintro rfl; simp [ex] at hn
  obtain ⟨m, -, he⟩ := w608925 a s k P hP
  have hle := w041238 a s k P n hn
  rw [he] at hle ⊢
  rw [w296406]
  rcases (w079688 _ _ _ _).mp hle with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem w093223 {p : ℕ} [Fact p.Prime] (Q : (w216463 p)[X]) (t : w216463 p) (s M : ℝ)
    (ht : ‖t‖ ≤ Real.exp s) (hM : ∀ m, Q.coeff m ≠ 0 → Real.log ‖Q.coeff m‖ + m * s ≤ M)
    (n : ℕ) (hn : (taylor t Q).coeff n ≠ 0) : Real.log ‖(taylor t Q).coeff n‖ + n * s ≤ M := by
  have key : ‖(taylor t Q).coeff n‖ ≤ Real.exp (M - n * s) := by
    rw [taylor_coeff, eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le ?_
    intro i _
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
    by_cases hq : Q.coeff (i + n) = 0
    · rw [hq, norm_zero, mul_zero, zero_mul]; exact (Real.exp_pos _).le
    have h1 := hM _ hq
    have hc : ‖(((i + n).choose n : ℕ) : w216463 p)‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one (w216463 p) _
    have hq' : ‖Q.coeff (i + n)‖ ≤ Real.exp (M - ((i + n : ℕ) : ℝ) * s) := by
      rw [← Real.exp_log (norm_pos_iff.mpr hq)]; exact Real.exp_le_exp.mpr (by linarith)
    have ht' : ‖t‖ ^ i ≤ Real.exp (i * s) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) ht i
    calc ‖(((i + n).choose n : ℕ) : w216463 p)‖ * ‖Q.coeff (i + n)‖ * ‖t‖ ^ i
        ≤ 1 * Real.exp (M - ((i + n : ℕ) : ℝ) * s) * Real.exp (i * s) := by gcongr
      _ = Real.exp (M - n * s) := by
        rw [one_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hpos : 0 < ‖(taylor t Q).coeff n‖ := norm_pos_iff.mpr hn
  have h2 := Real.log_le_log hpos key
  rw [Real.log_exp] at h2; linarith
theorem w905313 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (s : ℝ) (k : ℤ)
    (hb : ‖b - a‖ ≤ Real.exp s) (P : (w216463 p)[X]) :
    logLeNatAbs (w991681 b true s k P) = logLeNatAbs (w991681 a true s 0 P) := by
  by_cases hP : P = 0
  · subst hP; rw [w300643, w300643]
  have gen : ∀ (c d : w216463 p) (w456038 w475049 : ℤ), ‖d - c‖ ≤ Real.exp s →
      logLeNatAbs (w991681 d true s w456038 P) ≤ logLeNatAbs (w991681 c true s w475049 P) := by
    intro c d w456038 w475049 hcd
    obtain ⟨n, hn, he⟩ := w608925 d s w456038 P hP
    have hex : ex d P = taylor (d - c) (ex c P) := by
      rw [w812160, w812160, taylor_taylor, sub_add_cancel]
    rw [he, w296406]
    rw [hex] at hn ⊢
    exact w093223 (ex c P) (d - c) s _ hcd
      (fun m hm => w363466 c s w475049 P m (mem_support_iff.mpr hm)) n
      (mem_support_iff.mp hn)
  exact le_antisymm (gen a b k 0 hb) (gen b a 0 k (by rwa [norm_sub_rev]))
end w279672
end Arithmetic.FourTermSeventhPowers
end
end
end
