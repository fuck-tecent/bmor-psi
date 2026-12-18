import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData
import Conjectures.Goldbach.AlreadFourTerm.Geometry.QuadraticReduction
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBridge

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M16527 · TwoAdicResidueFields.TodReg -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D E: Derivation K F F} {u θ η: Fin 4 → F}
  {B: Set F} {T: (F → F) → (F → F) → Set F} {C: ValuationEvalCondition D B T} {m: Fin 4} {t: Γ}
variable (C E u θ η t) in
structure w752523: Prop extends w102596 u C where
  dt: w063846 E u θ η
  sc: ∃ c: K, c ≠ 0 ∧ E = c • D
  w421570: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e
  bs: ∀ m, u m ∈ B ∧ w902096 E (v324100 m u) ∈ B
  w130284: ∀ i, (∃ c, θ i = (algebraMap K F) c) ∧ ∃ c, η i = (algebraMap K F) c
  tm: ∀ e m, ∀ x ∈ w344057 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e), ∀ y ∈ w344057 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e), x / y ∈ w193074 C e
  two: ∀ x, (C.S x).finsuppStrictBound 2 = t
  w316179: ∀ x i j, i ≠ j → (C.S x).finsuppStrictBound (θ i - θ j) = 1
  pp: ∀ x i j, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u → (C.S x).finsuppStrictBound (u j) = maxCoordinateValuation (C.S x).finsuppStrictBound u →
    (C.S x).finsuppStrictBound (w603763 E u θ i j) ≤ (C.S x).finsuppStrictBound 2
  hs: ∀ x i j, ∃ (s: F) (k: K), ∀ d, s*s = θ i - θ j ∧ 2*s*(C.S x).δ d s = η i - η j+2*(algebraMap K F) k ∧
    (algebraMap K F) k ∈ (C.S x).finsuppStrictBound.valuationSubring
  hH: ∀ x, w265173 u (C.S x).finsuppStrictBound → ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
    (C.S x).finsuppStrictBound (natDegreeIdentity E ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < 1
variable (C E u θ η m) in
structure w895075 (e: w927134 C) (v: Valuation F Γ) (z: F) (n: ℕ): Prop where
  pl: PlaceImpl K v
  ht: primrecSucc (v z) = 1
  reg: w799124 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) v.valuationSubring
  hd: ∀ g, v (v231836 C e g) ≤ v g
  hm: primrecSucc (v (v387176 (v324100 m u) 0)) = n
  or: n = 0 ∨ 7 ≤ n
  tm: ∀ g ∈ w193074 C e, primrecSucc (W C e g) = primrecSucc (v g) ∧ (W C e g ≤ 1 → v g ≤ 1)
  ok: v364617 u m v
  ord: valuationIdentity v u m = n
namespace w752523
variable (h: w752523 E u θ η C t)
include h
theorem w165933 (e: w927134 C) (m: Fin 4) {x: F} (hx: x ∈ w344057 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e)): x ∈ w193074 C e := by
  simpa using h.tm e m x hx 1 (by simp [w344057])
theorem comapIdentity {σ: Type} [SetLike σ F] {O: σ} (a: ∀ c, (algebraMap K F) c ∈ O) (m i: Fin 4): v324100 m θ i ∈ O ∧ v324100 m η i ∈ O := by
  obtain ⟨⟨c, e⟩, c', e'⟩ := h.w130284 (v324100 m id i)
  rw [w875444 θ, w875444 η, e, e']
  exact ⟨a c, a c'⟩
theorem w644468 {e: w927134 C} (a: v364617 u m (W C e)) {v: Valuation F Γ} (b: PlacePrimrecSuccCondition_2 (C.S e.1) (C.q e.1 e.2) (w193074 C e) e.2 v) :
    ∃ z n, w895075 E u θ η C m e v z n := by
  obtain ⟨w747348, ⟨z, w583709⟩, w462446, hL1, hL0⟩ := b
  have ok: v364617 u m v := fun i hi => w008118 h.ne (fun i j => (hL0 _ (h.w022064 e i j)).2) (a i hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((w714754 w747348).1 (ok.w586492 h.ne).1)
  have o: valuationIdentity v u m = n := by
    rw [← hn, LevelSeven.valuationIdentity, ← ok _ (w216423 (i := 3) (by decide)), ← w752792 (h.ne _) (h.ne _), ok.v387176, w262950, map_div₀,
      ok _ (w216423 (i := 3) (by decide))]
  obtain ⟨c, -, hc⟩ := h.sc
  refine ⟨z, n, w747348, w583709, ⟨h.dt.v324100 m, fun g hg => ?_, fun g hg => (hL1 g).1.trans hg,
    fun i hi => ⟨(ok.v321794 h.ne hi).le, w786551 (ok.v321794 h.ne hi)⟩, h.comapIdentity (w558340 w747348) m, by simpa using w522294 w747348 7⟩,
    fun g => (hL1 g).1, hn, ?_, hL0, ok, o⟩
  · rw [hc]; exact w846310 w747348 w462446 c g hg
  · have := h.w421570 v w747348 ⟨z, w583709⟩ m
    rw [o] at this
    omega
theorem fin {e: w927134 C} (a: v364617 u m (W C e)) {f: F} (hf: f ∈ w193074 C e)
    (hR: ∀ R: Subalgebra K F, w799124 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) R → v387176 (v324100 m u) 0 ∈ R ∧ (v387176 (v324100 m u) 0)⁻¹ ∈ R → (w902096 E (v324100 m u))⁻¹ ∈ R → f ∈ R)
    (w573381: ∀ v z n, w895075 E u θ η C m e v z n → v f ≤ 1): (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e f) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, b⟩
  · have g: ∀ i, v387176 (v324100 m u) i ∈ R ∧ (v387176 (v324100 m u) i)⁻¹ ∈ R := fun i => by
      rw [v387176, inv_div, div_neg, div_eq_mul_inv, div_eq_mul_inv, w875444 u m i, w875444 u m 3]
      exact ⟨mul_mem (neg_mem (r1 _ (h.bs _).1).1) (r1 _ (h.bs _).1).2,
        neg_mem (mul_mem (r1 _ (h.bs _).1).1 (r1 _ (h.bs _).1).2)⟩
    obtain ⟨c, -, hc⟩ := h.sc
    refine (r2 f (hR R ⟨h.dt.v324100 m, fun g hg => ?_, fun g hg => (r2 g hg).2.1, fun i _ => g i,
      h.comapIdentity R.algebraMap_mem m, ?_⟩ (g 0) (r1 _ (h.bs m).2).2)).2.2.2
    · rw [hc, Derivation.smul_apply]; exact R.smul_mem (r2 g hg).1 c
    · have := R.algebraMap_mem (7: K)⁻¹
      rwa [map_inv₀, map_ofNat] at this
  · obtain ⟨z, n, c⟩ := h.w644468 a b
    rw [(c.tm f hf).1]; exact (w714754 c.pl).1 (w573381 v z n c)
theorem w504903 (x: C.V) (n: ℕ): (C.S x).finsuppStrictBound (2^n) = t^n := by rw [map_pow, h.two]
theorem tod (n: ℕ): primrecSucc (t^n) = 0 := by rw [← h.w504903 C.root, (C.S _).hPrimrecSuccEqZero]
theorem v379739: t < 1 := (h.two C.root).symm.trans_lt TwoAdicEighthPowers.normBoundInProof_5
theorem w731930 (e: w927134 C): W C e 2 = t := by
  have := w044847 _ e.2 2
  rwa [map_ofNat, h.two] at this
theorem w794211 {x: C.V} (a: v364617 u m (C.S x).finsuppStrictBound) {i: Fin 4} (hi: i ≠ 0): (C.S x).finsuppStrictBound (w603763 E (v324100 m u) (v324100 m θ) i 3) ≤ (C.S x).finsuppStrictBound 2 := by
  rw [w729922]; exact h.pp x _ _ (a _ (w216423 hi)) (a _ (w216423 (by decide)))
theorem w226963 {x: C.V} (a: v364617 u m (C.S x).finsuppStrictBound) {y: F} (e: (C.S x).finsuppStrictBound (v387176 (v324100 m u) 0) = (C.S x).finsuppStrictBound (y^28))
    (b: (C.S x).finsuppStrictBound (y^4*v413562 E (v324100 m u)) ≤ (C.S x).finsuppStrictBound 2): w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).finsuppStrictBound y :=
  ⟨h.dt.v324100 m, TwoAdicEighthPowers.normBoundInProof_5, (pow_le_one_iff_of_nonneg (a := (C.S x).finsuppStrictBound y) zero_le' (by norm_num: 28 ≠ 0)).1
    (((map_pow _ _ _).symm.trans e.symm).trans_le (a.w586492 h.ne).1), e, a.v321794 h.ne (by decide), a.v321794 h.ne (by decide),
    fun i j c => by rw [w875444 θ m i, w875444 θ m j]; exact h.w316179 x _ _ (w950455 m i j c), h.w794211 a (by decide),
    h.w794211 a (by decide), b⟩
theorem w023841 {x: C.V} (a: w265173 u (C.S x).finsuppStrictBound) (m: Fin 4): w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).finsuppStrictBound 1 :=
  h.w226963 (a.v014755 m) (by rw [a.w586492 h.ne, one_pow, map_one]) (by
    have b: (C.S x).finsuppStrictBound (w603763 E (v324100 m u) (v324100 m θ) 0 3) ≤ (C.S x).finsuppStrictBound 2 := by rw [w729922]; exact h.pp x _ _ (a _) (a _)
    exact (congrArg (C.S x).finsuppStrictBound (by linear_combination -(h.dt.v324100 m).w061671)).trans_le ((C.S x).finsuppStrictBound.map_add_le
      ((C.S x).finsuppStrictBound.map_sub_le b (h.w794211 (a.v014755 m) (i := 1) (by decide))) (h.w794211 (a.v014755 m) (i := 2) (by decide))))
theorem v546566 (e: w927134 C) {i j: Fin 4} (c: i ≠ j) (a: (C.S e.1).finsuppStrictBound (w603763 E (v324100 m u) (v324100 m θ) i j) ≤ (C.S e.1).finsuppStrictBound 2) :
    W C e (w215611 E (v324100 m u) i j) = 1 := by
  have b := h.w316179 e.1 _ _ (w950455 m i j c)
  obtain ⟨⟨c1, e1⟩, -⟩ := h.w130284 (v324100 m id i)
  obtain ⟨⟨c2, e2⟩, -⟩ := h.w130284 (v324100 m id j)
  rw [w603763, w875444 θ m i, w875444 θ m j] at a
  rw [e1, e2, ← map_sub] at a b
  exact (w305471 _ e.2 ((a.trans_lt TwoAdicEighthPowers.normBoundInProof_5).trans_eq b.symm)).trans ((w044847 _ _ _).trans b)
variable [CharZero F]
theorem v356603: 0 < t := (w893465 (C.S C.root).finsuppStrictBound two_ne_zero).trans_eq (h.two _)
theorem v749107 [IsAlgClosed K] {x: C.V} (a: v364617 u m (C.S x).finsuppStrictBound): ∃ y, w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).finsuppStrictBound y := by
  rcases w102596.w055606 a with b | b
  · exact ⟨1, h.w023841 b m⟩
  obtain ⟨d⟩ := h.tow102596.v680926 x
  have k := w692547 _ d (h.tod 7) ((h.tow102596.w258930 m).le (fun _ => v387176 (v324100 m u) 0*v413562 E (v324100 m u)^7) (pow_pos h.v356603 7).ne' (h.tod 7)
    (fun e => h.w165933 e m (by simp [w344057])) (fun _ _ _ _ _ => statement_eq_proof_type) (fun e c _ => by
      have c' := h.tow102596.v482476 c
      rw [map_mul, c'.w586492 h.ne, one_mul, map_pow, ← h.two e.1]
      exact pow_le_pow_left' (by simpa using (h.w023841 c' m).w605533) 7)
    (fun e c => h.fin (h.w597550 e m c) (h.w165933 e m (by simp [w344057])) (fun R r g _ => (r.v456095 g).1) fun v z n c => by
      have := w055674 c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (one_mem _)
        (sub_mem (c.reg.all 2 (by decide)).1 (c.reg.all 1 (by decide)).1) c.or
      rw [c.reg.tow063846.w330596] at this
      exact (congrArg v (by rw [v413562]; ring)).trans_le this) ⟨x, d⟩ (b.w807418 d))
  obtain ⟨c, hc⟩ := (C.S x).scale (v387176 (v324100 m u) 0)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num: 0 < 28)
  rw [map_pow] at hc
  refine ⟨_, h.w226963 a hc (le_of_pow_le_pow_left₀ (by norm_num: 7 ≠ 0) zero_le' ?_)⟩
  rw [map_mul, hc, ← map_mul] at k
  rw [h.two, ← map_pow]
  exact (congrArg (C.S x).finsuppStrictBound (by ring)).trans_le k
omit h in
theorem w080596 {e: w927134 C} {v: Valuation F Γ} {z: F} {n: ℕ} (c: w895075 E u θ η C m e v z n) (hu: ∀ i, u i ≠ 0) :
    v (w174216 (v324100 m u)*w065886 E (v324100 m u) (v324100 m θ)^4) ≤ 1 ∧ (n ≠ 0 → v (w174216 (v324100 m u)*w065886 E (v324100 m u) (v324100 m θ)^4) = 1 → n = 8) := by
  obtain ⟨b, w747348, b', w583709, e1⟩ := c.reg.v930430
  have := lead (X := w065886 E (v324100 m u) (v324100 m θ)) c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (c.reg.all 1 (by decide)).1 w747348 w583709
    (by rwa [c.reg.tow063846.w330596]) c.or
  rw [map_mul, w174216, map_div₀, map_mul, map_pow, c.ok.v321794 hu (i := 1) (by decide), c.ok.v321794 hu (i := 2) (by decide), mul_one,
    one_pow, div_one, ← map_mul]
  exact ⟨this.1, this.2.1⟩
theorem w868735 {e: w927134 C} {v: Valuation F Γ} {z: F} {n: ℕ} (c: w895075 E u θ η C m e v z n) (a: w265173 u (W C e)) :
    v387176 (v324100 m u) 0 ∈ v.valuationSubring ∧ (v387176 (v324100 m u) 0)⁻¹ ∈ v.valuationSubring :=
  have b := w265173.w586492 (w := v) (fun i => w008118 h.ne (fun i j => (c.tm _ (h.w022064 e i j)).2) (a i)) h.ne m
  ⟨b.le, w786551 b⟩
theorem w789401: ((∀ e m, w943200 u m (W C e) → W C e (w174216 (v324100 m u)*w065886 E (v324100 m u) (v324100 m θ)^4) ≤ t^12) ∧
    ∀ x m, v364617 u m (C.S x).finsuppStrictBound → (C.S x).finsuppStrictBound (w174216 (v324100 m u)*w065886 E (v324100 m u) (v324100 m θ)^4) ≤ t^12) ∨
    ∀ e m, w943200 u m (W C e) → ∀ v z n, w895075 E u θ η C m e v z n → n = 0 ∨ n = 8 := by
  refine (h.tow102596.w189907 (fun m => w174216 (v324100 m u)*w065886 E (v324100 m u) (v324100 m θ)^4) (w174216 (v324100 0 u)*w101007 E (v324100 0 u)^4) (pow_pos h.v356603 12).ne' (h.tod 12)
    (fun e m => ⟨h.w165933 e m (by simp [w344057]), h.w165933 e 0 (by simp [w344057])⟩) (fun x m a b => ?_)
    (fun e m c => h.fin (h.w597550 e m c) (h.w165933 e m (by simp [w344057])) (fun R r g _ => (r.v456095 g).2.2.1)
      fun v z n c => (w080596 c h.ne).1)
    fun e c => h.fin (c.v014755 0) (h.w165933 e 0 (by simp [w344057])) (fun R r g _ => (r.v456095 g).2.1)
      fun v z n k => (k.reg.v456095 (h.w868735 k c)).2.1).imp_right fun a e m b v z n c => ?_
  · have p := h.w023841 a m
    obtain ⟨s, hs, w410163⟩ := w377413 p.v918797
    have := p.w550863; have := w786551 p.g2
    have: w215611 E (v324100 m u) 1 3 ∈ (C.S x).finsuppStrictBound.valuationSubring := p.v799560.le
    have: v387176 (v324100 m u) 0 ∈ (C.S x).finsuppStrictBound.valuationSubring := (a.w586492 h.ne m).le
    have: v387176 (v324100 m u) 1 ∈ (C.S x).finsuppStrictBound.valuationSubring := p.g1.le
    rw [one_pow, one_mul] at w410163
    have k: (C.S x).finsuppStrictBound (w174216 (v324100 m u)*(w065886 E (v324100 m u) (v324100 m θ) - w101007 E (v324100 m u))^4) ≤ t^12 := (w741303
      (r := v387176 (v324100 m u) 0*v387176 (v324100 m u) 1*(v387176 (v324100 m u) 2)⁻¹^3*(3*7⁻¹*w215611 E (v324100 m u) 1 3*s^2)^4) (by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))
      (by rw [w065886, w410163, w174216]; ring)).trans_eq (h.w504903 x 12)
    rw [h.dt.w161139 0, ← h.dt.w161139 m] at b ⊢
    refine w748425 _ (k.trans_lt (b.elim (fun c => c.trans_eq ((C.S x).finsuppStrictBound.map_eq_of_sub_lt (w748425 _ ?_)).symm) id))
    exact ((congrArg (C.S x).finsuppStrictBound (by ring)).trans_le k).trans_lt c
  · exact (Classical.em _).imp_right fun n0 => (w080596 c h.ne).2 n0
      (w827733 c.pl (a e m b).1 ((c.tm _ (h.w165933 e m (by simp [w344057]))).1.symm.trans (a e m b).2))
end w752523
end Arithmetic.FourTermFunctionFields
end
end

/- P.M66214 · TwoAdicResidueFields.Term2 -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
variable {K F: Type} [Field K] [IsAlgClosed K] [Field F] [CharZero F] [Algebra K F] {D E: Derivation K F F}
  {u θ η: Fin 4 → F} {B: Set F} {T: (F → F) → (F → F) → Set F} {C: ValuationEvalCondition D B T} {m: Fin 4} {t: Γ}
omit [IsAlgClosed K] [CharZero F] in
theorem w166840.v269580 {hL6: C.V → Prop} {A: w927134 C → Prop} (R: w166840 C hL6 A) (f: (F → F) → F) {Y: Γ} (hL0: Y ≠ 0)
    (hY: primrecSucc Y = 0) (hT: ∀ e, f (v231836 C e) ∈ w193074 C e) (hC: ∀ x, ¬ hL6 x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).finsuppStrictBound (f ((C.S x).δ d)) →
      (C.S x).finsuppStrictBound (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).finsuppStrictBound (f ((C.S x).δ d)))
    (hB: ∀ e: w927134 C, hL6 e.1 → A e → W C e (f (v231836 C e)) < Y)
    (hN: ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (f (v231836 C e)))) (e: w927134 C) (h: A e) :
    W C e (f (v231836 C e)) < Y := by
  have k := R.le f hL0 hY hT (fun x a d d' b c => hC x a d d' b c.le) (fun e a b => w692547 _ _ hY (hB e a b).le) hN
  refine (k e h).lt_of_ne fun z => ?_
  obtain ⟨e', a, b⟩ := (R.top f hY hT hC k).w756910 ⟨h, z⟩
  exact (hB e' a b.1).ne b.2
namespace w752523
variable (h: w752523 E u θ η C t) (hz: ∀ x m, v364617 u m (C.S x).finsuppStrictBound → (C.S x).finsuppStrictBound (w174216 (v324100 m u)*w065886 E (v324100 m u) (v324100 m θ)^4) ≤ t^12)
include h
omit [IsAlgClosed K] in
theorem w748634 (x: C.V): (C.S x).finsuppStrictBound 4 < t := by
  rw [show (4: F) = 2*2 by norm_num, map_mul, h.two]; exact mul_lt_of_lt_one_left h.v356603 h.v379739
include hz
omit [IsAlgClosed K] in
theorem w701200 {x: C.V} (a: v364617 u m (C.S x).finsuppStrictBound) {y: F} (p: w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).finsuppStrictBound y) :
    (C.S x).finsuppStrictBound (y^7*w065886 E (v324100 m u) (v324100 m θ)) ≤ (C.S x).finsuppStrictBound 8 := by
  have k := hz x m a
  rw [map_mul, w174216, map_div₀, map_mul, map_pow, p.g1, p.g2, mul_one, one_pow, div_one, p.w507285, ← map_mul, ← h.w504903 x] at k
  refine le_of_pow_le_pow_left₀ four_ne_zero zero_le' ?_
  rw [← map_pow, ← map_pow]
  exact ((congrArg (C.S x).finsuppStrictBound (by ring)).trans_le k).trans_eq (congrArg (C.S x).finsuppStrictBound (by norm_num))
omit [IsAlgClosed K] in
theorem v156606 {x: C.V} (a: v364617 u m (C.S x).finsuppStrictBound) {y: F} (p: w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).finsuppStrictBound y) (d d' : (C.S x).Dir) :
    (C.S x).finsuppStrictBound (w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d') 1 - w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) 1) ≤ t ∧
    (C.S x).finsuppStrictBound (v387176 (v324100 m u) 0*(w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d') - w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d))^4) < t^4 ∧
    (y = 1 → (C.S x).finsuppStrictBound (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d') - w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d)) < t) ∧
    (C.S x).finsuppStrictBound (w153466 E (v324100 m u) ((C.S x).δ d') - w153466 E (v324100 m u) ((C.S x).δ d)) ≤ t*max 1 ((C.S x).finsuppStrictBound (w215611 E (v324100 m u) 0 3)) := by
  obtain ⟨c, c0, hc⟩ := h.sc
  obtain ⟨φ, hφ⟩ := w046581 (C.S x) d d'
  obtain ⟨a1, a2, a3, w560602⟩ := p.shift (h.w701200 hz a p) (δ := (C.S x).δ d) (δ' := (C.S x).δ d') (φ := φ / (algebraMap K F) c) fun g => by
    rw [hc, Derivation.smul_apply, Algebra.smul_def, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero _).2 c0)]
    exact hφ g
  rw [h.two] at a1 w560602
  refine ⟨a1, ?_, fun z => (a3 z).trans_lt (h.w748634 x), w560602⟩
  rw [map_mul, p.w507285, ← map_mul, show (28: ℕ) = 7*4 from rfl, pow_mul, ← mul_pow, map_pow]
  exact pow_lt_pow_left₀ (a2.trans_lt (h.w748634 x)) zero_le' four_ne_zero
theorem w488140 {e: w927134 C} (a: v364617 u m (W C e)): W C e (w902096 E (v324100 m u)) = 1 ∧ W C e (w215611 E (v324100 m u) 1 3) = 1 := by
  obtain ⟨y, p⟩ := h.v749107 a.up
  have a1 := h.v546566 e (by decide) p.p1
  have a3 := h.v546566 (m := m) e (i := 2) (j := 1) (by decide) ((congrArg (C.S e.1).finsuppStrictBound (by simp only [w603763, w215611]; ring)).trans_le
    ((C.S e.1).finsuppStrictBound.map_sub_le p.p2 p.p1))
  have k: W C e (-(w215611 E (v324100 m u) 1 3*w215611 E (v324100 m u) 2 3*(w215611 E (v324100 m u) 2 3 - w215611 E (v324100 m u) 1 3))) = 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, a1, h.v546566 e (by decide) p.p2, one_mul, one_mul, ← a3]
    simp only [w215611, sub_sub_sub_cancel_right]
  exact ⟨((W C e).map_eq_of_sub_lt ((w871275 _ _ normRightCongrRight ((p.w229605 (h.w701200 hz a.up p)).trans_lt p.two)).trans_eq k.symm)).trans k, a1⟩
omit [IsAlgClosed K] [CharZero F] hz in
theorem v863990 {e: w927134 C} {v: Valuation F Γ} {z f: F} {n: ℕ} (c: w895075 E u θ η C m e v z n) (hf: f ∈ w344057 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e))
    {Y: Γ} (hL0: Y ≠ 0) (hY: primrecSucc Y = 0) (a: W C e f = Y): v f = 1 :=
  w827733 c.pl (fun z => hL0 (by rw [← a, z, map_zero])) ((c.tm _ (h.w165933 e m hf)).1.symm.trans ((congrArg primrecSucc a).trans hY))
theorem w543504 {e: w927134 C} {v: Valuation F Γ} {z: F} {n: ℕ} (c: w895075 E u θ η C m e v z n) (a: v364617 u m (W C e)) :
    v231836 C e (v387176 (v324100 m u) 0) / v387176 (v324100 m u) 0 ∈ v.valuationSubring ∧ v (v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e)^4) ≤ 1 ∧
      (n ≠ 0 → v (v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e)^4) = 1 → n = 8) := by
  have x0: v231836 C e (v387176 (v324100 m u) 0) / v387176 (v324100 m u) 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (w893465 v (c.reg.tow063846.w586492 0))]; exact c.hd _
  obtain ⟨r, hr, e0⟩ := w377413 (c.hd (v413562 E (v324100 m u)))
  obtain ⟨b, w747348, b', hL3, e1⟩ := c.reg.w281531 (fun z => by simpa [z] using (h.w488140 hz a).1) hr (zero_mem _)
    (by linear_combination e0) x0
  have := lead (X := w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e)) c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (neg_mem c.reg.v153280.2.1) w747348 hL3
    (by rwa [c.reg.tow063846.w330596]) c.or
  exact ⟨x0, this.1, this.2.1⟩
omit [IsAlgClosed K] in
theorem w944199 {x: C.V} (a: MatrixAlgCondition u (C.S x)) (m: Fin 4): w613122 E (C.S x) (v324100 m u) (v324100 m θ) (v324100 m η) (C.q x) := by
  have b := h.tow102596.v482476 a
  have g: ∀ i, v387176 (v324100 m u) i = -u (v324100 m id i) / u (v324100 m id 3) := fun i => by rw [v387176, w875444 u m i, w875444 u m 3]
  refine ⟨h.w023841 b m, h.w701200 hz (b.v014755 m) (h.w023841 b m), C.frob x, ?_, fun d => ?_, fun i => ?_, ?_⟩
  · choose s k hk using h.hs x
    exact ⟨fun i => s (v324100 m id i) (v324100 m id 3), fun i => k (v324100 m id i) (v324100 m id 3), fun d i => by
      rw [w875444 θ m i, w875444 θ m 3, w875444 η m i, w875444 η m 3]; exact hk _ _ d⟩
  · rw [g, g, g]
    exact ⟨h.hH x b d _ _ _ (w950455 m _ _ (by decide)) (w950455 m _ _ (by decide)) (w950455 m _ _ (by decide)),
      h.hH x b d _ _ _ (w950455 m _ _ (by decide)) (w950455 m _ _ (by decide)) (w950455 m _ _ (by decide))⟩
  · obtain ⟨⟨c1, e1⟩, -⟩ := h.w130284 (v324100 m id i)
    obtain ⟨⟨c2, e2⟩, -⟩ := h.w130284 (v324100 m id 3)
    exact ⟨c1 - c2, by rw [w875444 θ m i, w875444 θ m 3, e1, e2, map_sub]⟩
  · obtain ⟨i, j, -, c⟩ := a
    have k: ∀ m i: Fin 4, v324100 m id (v324100 m id i) = i := by decide
    exact ⟨v324100 m id i, v324100 m id j, by rw [w875444 u m (v324100 m id i), w875444 u m (v324100 m id j), k, k]; exact c⟩
theorem w077243 (hw: ∀ e m, w943200 u m (W C e) → W C e (w174216 (v324100 m u)*w065886 E (v324100 m u) (v324100 m θ)^4) ≤ t^12): False := by
  have N := h.tow102596
  haveI := C.finite
  have d0 := fun x => (N.v680926 x).some
  obtain ⟨x0, w252789, top⟩ := Set.exists_max_image {x | MatrixAlgCondition u (C.S x)}
    (fun x => max t ((C.S x).finsuppStrictBound (w829584 E u θ η ((C.S x).δ (d0 x))))) (Set.toFinite _) (N.mv.elim fun e a => ⟨e.1, a⟩)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max t ((C.S x0).finsuppStrictBound (w829584 E u θ η ((C.S x0).δ (d0 x0)))) := ⟨_, rfl⟩
  rw [← hY] at top
  have hL2: t ≤ Y := hY ▸ le_max_left _ _
  have hL0 := h.v356603.trans_le hL2
  obtain ⟨y, hy⟩ : ∃ y: K, (C.S x0).finsuppStrictBound ((algebraMap K F) y) = Y := by
    rcases max_choice t ((C.S x0).finsuppStrictBound (w829584 E u θ η ((C.S x0).δ (d0 x0)))) with c | c <;> rw [hY, c]
    exacts [⟨2, by rw [map_ofNat, h.two]⟩, ((C.S x0).scale _).imp fun _ z => z.symm]
  have hL16: primrecSucc Y = 0 := by rw [← hy, (C.S x0).hPrimrecSuccEqZero]
  have hL4: primrecSucc (Y^4) = 0 := by rw [← hy, ← map_pow, (C.S x0).hPrimrecSuccEqZero]
  have la: ∀ x, MatrixAlgCondition u (C.S x) → ∀ d m,
      (C.S x).finsuppStrictBound (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) - w829584 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).finsuppStrictBound (w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) - w829584 E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).finsuppStrictBound (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d)) ≤ Y ∧ (C.S x).finsuppStrictBound (w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) 1) ≤ Y := fun x a d m => by
    have v := h.w944199 hz a 0
    have w747348: (C.S x).finsuppStrictBound (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d) - w829584 E u θ η ((C.S x).δ d)) < t :=
      (v.pt.w665164 v.hz (w963354 _ d) m).trans_lt (h.w748634 x)
    have hL3: (C.S x).finsuppStrictBound (w829584 E u θ η ((C.S x).δ d) - w829584 E u θ η ((C.S x).δ (d0 x))) < t :=
      (h.v156606 hz ((N.v482476 a).v014755 0) v.pt (d0 x) d).2.2.1 rfl
    have hL1 := ((C.S x).finsuppStrictBound.map_add_lt w747348 hL3).trans_le hL2
    rw [sub_add_sub_cancel] at hL1
    have hL8 := (C.S x).finsuppStrictBound.map_add_le hL1.le ((le_max_right _ _).trans (top x a))
    rw [sub_add_cancel] at hL8
    obtain ⟨hL20, w355749⟩ := (h.w944199 hz a m).w141433 d ((h.two x).trans_le hL2) hL8
    have hL14 := (C.S x).finsuppStrictBound.map_add_lt w355749 hL1
    rw [sub_add_sub_cancel] at hL14
    exact ⟨hL1, hL14, hL8, hL20⟩
  have hL15: ∀ {A: w927134 C → Prop} (m: Fin 4), w166840 C (fun x => MatrixAlgCondition u (C.S x)) A → (∀ e, A e → v364617 u m (W C e)) →
      ∀ e, A e → W C e (w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) 1) ≤ Y := fun m R o => R.le (fun δ => w617383 E (v324100 m u) (v324100 m θ) (v324100 m η) δ 1) hL0.ne' hL16
    (fun e => h.w165933 e m (by simp [w344057])) (fun x _ d d' a b => by
      obtain ⟨z, p⟩ := h.v749107 (o _ a).up
      exact ((h.v156606 hz (o _ a).up p d d').1.trans hL2).trans_lt b) (fun e a _ => (la e.1 a e.2 m).2.2.2)
    fun e a => h.fin (o e a) (h.w165933 e m (by simp [w344057])) (fun R r _ g => r.v153280.2.2 g) fun v z n c =>
      c.reg.v153280.2.2 (w786551 (h.v863990 c (by simp [w344057]) one_ne_zero normRightCongrRight (h.w488140 hz (o e a)).1))
  have hL13 := N.w015892.le (fun δ => w829584 E (v324100 0 u) (v324100 0 θ) (v324100 0 η) δ) hL0.ne' hL16 (fun e => h.w165933 e 0 (by simp [w344057]))
    (fun x _ d d' a b => (((h.v156606 hz (a.v014755 0).up (h.w023841 (fun i => w836759 _ d (a i)) 0) d d').2.2.1 rfl).trans_le hL2).trans b)
    (fun e a _ => (la e.1 a e.2 0).2.2.1) fun e a => h.fin (a.v014755 0) (h.w165933 e 0 (by simp [w344057]))
      (fun R r g _ => (r.v456095 g).2.2.2.1) fun v z n c => (c.reg.v456095 (h.w868735 c a)).2.2.2.1
  have hL12: ∀ m x, ¬ MatrixAlgCondition u (C.S x) → ∀ d d', w943200 u m (W C ⟨x, d⟩) →
      Y^4 ≤ (C.S x).finsuppStrictBound (v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d)^4) → (C.S x).finsuppStrictBound (v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d')^4 -
        v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d)^4) < (C.S x).finsuppStrictBound (v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) ((C.S x).δ d)^4) := fun m x _ d d' a b => by
    obtain ⟨z, p⟩ := h.v749107 (N.w597550 _ m a).up
    exact w748425 _ (((h.v156606 hz (N.w597550 _ m a).up p d d').2.1.trans_le (pow_le_pow_left' hL2 4)).trans_le b)
  have hL11 := fun m => (N.w258930 m).le (fun δ => v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) δ^4) (pow_pos hL0 4).ne' hL4
    (fun e => h.w165933 e m (by simp [w344057])) (fun x a d d' b c => hL12 m x a d d' b c.le) (fun e a _ => by
      have := (C.S e.1).finsuppStrictBound.map_add_le (la e.1 a e.2 m).2.1.le ((le_max_right _ _).trans (top _ a))
      rw [sub_add_cancel] at this
      rw [map_mul, (N.v482476 a).w586492 h.ne, one_mul, map_pow]; exact pow_le_pow_left' this 4)
    fun e a => h.fin (N.w597550 e m a) (h.w165933 e m (by simp [w344057]))
      (fun R r g _ => (r.v456095 g).2.2.2.2.1 fun z => by simpa [z] using (h.w488140 hz (N.w597550 e m a)).1)
      fun v z n c => (h.w543504 hz c (N.w597550 e m a)).2.1
  obtain ⟨e0, m, s0, w450000⟩ : ∃ (e: w927134 C) (m: Fin 4), w943200 u m (W C e) ∧ W C e (v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e)^4) = Y^4 := by
    obtain ⟨L, hL⟩ : ∃ L, L = w829584 E u θ η ((C.S x0).δ (d0 x0))*(algebraMap K F) y⁻¹ := ⟨_, rfl⟩
    have sc: ∀ (w: Valuation F Γ) x, w ((algebraMap K F) y) = Y → w (x*(algebraMap K F) y⁻¹) = w x / Y := fun w x a => by
      rw [map_inv₀, ← div_eq_mul_inv, map_div₀, a]
    have hL9 := fun d => (w044847 (C.S x0) d y).trans hy
    have L1: (C.S x0).finsuppStrictBound L ≤ 1 := by rw [hL, sc _ _ hy, div_le_one₀ hL0, hY]; exact le_max_right _ _
    have hL10: ∀ {X}, (C.S x0).finsuppStrictBound (X - w829584 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).finsuppStrictBound (X*(algebraMap K F) y⁻¹ - L) < 1 :=
      fun a => by rwa [hL, ← sub_mul, sc _ _ hy, div_lt_one₀ hL0]
    have hL21 := N.v482476 w252789
    have hL5: ∀ j, (C.S x0).finsuppStrictBound (v387176 u j) = 1 := (v241572 (h.w023841 hL21 0)).1
    have val: ∀ d m {X}, v364617 u m ((C.S x0).w d) → (C.S x0).finsuppStrictBound L = 1 →
        (C.S x0).finsuppStrictBound (X - w829584 E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).w d (v387176 u 0*v387176 u 1*v387176 u 2*L^4) =
          (C.S x0).w d (v387176 (v324100 m u) 0*X^4) / Y^4*(C.S x0).w d (v387176 u (v324100 m id 3))^4 := fun d m X a b c => by
      rw [w486191 h.ne m, map_mul, map_mul, map_mul, map_mul, map_mul, a.v321794 h.ne (i := 1) (by decide),
        a.v321794 h.ne (i := 2) (by decide), map_pow, map_pow, map_pow, ← w305471 _ d ((hL10 c).trans_eq b.symm), sc _ _ (hL9 d),
        mul_one, mul_one, div_pow, mul_right_comm, mul_div_assoc]
    have hL17: (C.S x0).finsuppStrictBound L < 1 → (C.S x0).finsuppStrictBound (v387176 u 0*v387176 u 1*v387176 u 2*L^4) < 1 := fun a => by
      rw [map_mul, map_mul, map_mul, hL5, hL5, hL5, map_pow, one_mul, one_mul, one_mul]
      exact pow_lt_one₀ zero_le' a four_ne_zero
    have v: w613122 E (C.S x0) u θ η (C.q x0) := h.w944199 hz w252789 0
    obtain ⟨d, i, w747348, hL3, hL1⟩ := v.exit ((C.levelSeven x0).imp fun _ a => ⟨a.1, a.2.1, fun g w586492 b d =>
        ⟨(a.2.2 g w586492 b d).1, (a.2.2 g w586492 b d).2.1, fun z => z.elim⟩⟩) (y := y⁻¹) (L := L)
      (show (C.S x0).finsuppStrictBound _ ≤ 1 by rwa [sc _ _ hy, div_le_one₀ hL0, h.two]) L1
      (by
        rw [hL, sc _ _ hy, sc _ _ hy, div_eq_one_iff_eq hL0.ne', div_eq_one_iff_eq hL0.ne', h.two, hY]
        exact (max_choice _ _).imp Eq.symm Eq.symm)
      (fun d => hL10 (la x0 w252789 d 0).1) (fun d a => by
        have a' : ∀ i, (C.S x0).w d (u i) = (C.S x0).w d (u 3) := fun i => by
          have := a i
          rwa [v387176, map_div₀, Valuation.map_neg, div_eq_one_iff_eq (w893465 _ (h.ne 3)).ne'] at this
        have un: w265173 u (W C ⟨x0, d⟩) := fun i => w312799.2 fun j => ((a' j).trans (a' i).symm).le
        refine ⟨L1.lt_or_eq.elim (fun c => (w871275 _ d normRightCongrRight c).le) fun c => ?_, ?_⟩
        · rw [← w305471 _ d ((hL10 (la x0 w252789 d 0).1).trans_eq c.symm), sc _ _ (hL9 d), div_le_one₀ hL0]; exact hL13 _ un
        · rw [sc _ _ (hL9 d), div_le_one₀ hL0]; exact hL15 0 N.w015892 (fun _ z => z.v014755 0) _ un)
      fun d => by
        rcases L1.lt_or_eq with c | c
        · exact ⟨3, by
            rw [← map_pow]; exact (DualNumberInProof.w101069 _ d ((hL17 c).trans_eq (by rw [map_pow, hL5, one_pow]))).le⟩
        rcases w806379 ((C.S x0).w d) u with a | ⟨m, a⟩
        · refine ⟨_, (val d 0 (a.v014755 0) c (la x0 w252789 d 0).1).trans_le (mul_le_of_le_one_left' ?_)⟩
          rw [div_le_one₀ (pow_pos hL0 4), map_mul, a.w586492 h.ne, one_mul, map_pow]
          exact pow_le_pow_left' (hL13 ⟨x0, d⟩ a) 4
        · exact ⟨_, (val d m (N.w597550 ⟨x0, d⟩ m a) c (la x0 w252789 d m).2.1).trans_le
            (mul_le_of_le_one_left' ((div_le_one₀ (pow_pos hL0 4)).2 (hL11 m ⟨x0, d⟩ a)))⟩
    rw [v387176, map_div₀, Valuation.map_neg, div_lt_one₀ (w893465 _ (h.ne 3))] at w747348
    have a: w943200 u i (W C ⟨x0, d⟩) := w747348.trans_le (w046069 _ _ _)
    rw [val d i (N.w597550 _ i a) (L1.lt_or_eq.resolve_left fun c => hL1.not_gt (w871275 _ d normRightCongrRight (hL17 c)))
      (la x0 w252789 d i).2.1] at hL1
    exact ⟨⟨x0, d⟩, i, a, le_antisymm (hL11 i _ a) ((one_le_div₀ (pow_pos hL0 4)).1
      (hL1.trans (mul_le_of_le_one_right' (pow_le_one' (hL3 _) 4))))⟩
  have R := (N.w258930 m).top (fun δ => v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) δ^4) hL4 (fun e => h.w165933 e m (by simp [w344057])) (hL12 m) (hL11 m)
  have hL7: ∀ {e v z n}, w895075 E u θ η C m e v z n → w943200 u m (W C e) ∧ W C e (v387176 (v324100 m u) 0*w459300 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e)^4) = Y^4 →
      n = 0 ∨ n = 8 := fun c a => (Classical.em _).imp_right fun n0 => (h.w543504 hz c (N.w597550 _ m a.1)).2.2 n0
    (h.v863990 c (by simp [w344057]) (pow_pos hL0 4).ne' hL4 a.2)
  have w586492: ∀ e, w943200 u m (W C e) → W C e (v387176 (v324100 m u) 0) < 1 := fun e a => ((N.w597550 e m a).w586492 h.ne).2.2 a
  have hL19 := R.v269580 (fun _ => v387176 (v324100 m u) 0*w215611 E (v324100 m u) 0 3^8) one_ne_zero normRightCongrRight (fun e => h.w165933 e m (by simp [w344057]))
    (fun _ _ _ _ _ a => statement_eq_proof_type (zero_lt_one.trans_le a)) (fun e a b => by
      rw [map_mul, map_pow, h.v546566 e (by decide) ((v241572 (h.w023841 (N.v482476 a) m)).2 0 (by decide)).1, one_pow, mul_one]
      exact w586492 e b.1)
    fun e a => h.fin (N.w597550 e m a.1) (h.w165933 e m (by simp [w344057])) (fun R r g _ => (r.v456095 g).2.2.2.2.2.1) fun v z n c => by
      simpa [c.reg.tow063846.w330596] using w055674 c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (one_mem _) (zero_mem _)
        ((hL7 c a).imp_right Eq.ge)
  have hL18 := R.v269580 (fun δ => v387176 (v324100 m u) 0*w153466 E (v324100 m u) δ^8) (pow_pos h.v356603 8).ne' (h.tod 8) (fun e => h.w165933 e m (by simp [w344057]))
    (fun x nb d d' a b => by
      have o := (N.w597550 _ m a.1).up
      obtain ⟨z, p⟩ := h.v749107 o
      refine w748425 _ (lt_of_lt_of_le ?_ b)
      rw [map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (h.v156606 hz o p d d').2.2.2 8)).trans_lt ?_
      rw [mul_pow, mul_left_comm]
      refine mul_lt_of_lt_one_right (pow_pos h.v356603 8) ?_
      rcases max_choice 1 ((C.S x).finsuppStrictBound (w215611 E (v324100 m u) 0 3)) with c | c <;> rw [c]
      · rw [one_pow, mul_one]; exact (o.w586492 h.ne).2.2 (N.w310522 nb a.1)
      · rw [← map_pow, ← map_mul]; exact w978236 _ d normRightCongrRight fun d' => hL19 ⟨x, d'⟩ (R.inner x nb d d' a))
    (fun e a b => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_pow_left' (((h.w944199 hz a m).jjImpl e.2).trans_eq (h.w731930 e)) 8)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos h.v356603 8) (w586492 e b.1)))
    fun e a => h.fin (N.w597550 e m a.1) (h.w165933 e m (by simp [w344057])) (fun R r g _ => (r.v456095 g).2.2.2.2.2.2) fun v z n c => by
      have := w055674 c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (neg_mem (c.reg.all 1 (by decide)).2.2.2)
        (mul_mem (h.w543504 hz c (N.w597550 e m a.1)).1 (c.reg.all 1 (by decide)).1) ((hL7 c a).imp_right Eq.ge)
      rw [c.reg.tow063846.w330596] at this
      exact (congrArg v (by rw [w153466]; ring)).trans_le this
  have t1 := fun e => h.tm e m 1 (by simp [w344057]) (v387176 (v324100 m u) 0) (by simp [w344057])
  have fin := R.le (fun _ => 1 / v387176 (v324100 m u) 0) one_ne_zero normRightCongrRight t1 (fun _ _ _ _ _ => statement_eq_proof_type)
    (fun e a _ => by rw [map_div₀, (N.v482476 a).w586492 h.ne, map_one, div_one])
    (fun e a => h.fin (N.w597550 e m a.1) (t1 e) (fun R _ g _ => by rw [one_div]; exact g.2) fun v z n c => by
      have o := N.w597550 e m a.1
      rcases hL7 c a with rfl | rfl
      · rw [map_div₀, w827733 c.pl (c.reg.tow063846.w586492 0) c.hm, map_one, div_one]
      refine ((v761359 c.pl c.ht c.reg c.hd c.hm (fun x hx y hy b => ?_)
        (h.v863990 c (by simp [w344057]) one_ne_zero normRightCongrRight (h.w488140 hz o).1) (h.v863990 c (by simp [w344057]) one_ne_zero normRightCongrRight (h.w488140 hz o).2)
        (h.v863990 c (by simp [w344057]) (pow_pos hL0 4).ne' hL4 a.2) ((h.w731930 e).trans_lt h.v379739) (h.w488140 hz o).1 (h.w488140 hz o).2
        ((h.w731930 e).trans_le hL2) ?_ (hL15 m (N.w258930 m) (fun e => N.w597550 e m) e a.1) (by rw [h.w731930]; exact hL18 e a)).ne a.2).elim
      · rcases eq_or_ne y 0 with rfl | w253539
        · rw [map_zero] at b ⊢; exact w893465 _ (v.ne_zero_iff.1 b.ne')
        · refine lt_of_not_ge fun k => b.not_ge ?_
          have := (c.tm _ (h.tm e m x hx y hy)).2 (by rwa [map_div₀, div_le_one₀ (w893465 _ w253539)])
          rwa [map_div₀, div_le_one₀ (w893465 _ w253539)] at this
      · have := hw e m a.1
        rw [map_mul, w174216, map_div₀, map_mul, map_pow, o.v321794 h.ne (i := 1) (by decide), o.v321794 h.ne (i := 2) (by decide),
          mul_one, one_pow, div_one, ← map_mul] at this
        rwa [h.w731930]) e0 ⟨s0, w450000⟩
  rw [map_div₀, map_one, div_le_one₀ (w893465 _ ((h.dt.v324100 m).w586492 0))] at fin
  exact fin.not_gt (w586492 e0 s0)
omit hz in
theorem w222408 {e: w927134 C} {v: Valuation F Γ} (b: PlacePrimrecSuccCondition_2 (C.S e.1) (C.q e.1 e.2) (w193074 C e) e.2 v) (i: Fin 4) :
    valuationIdentity v u i = 0 ∨ valuationIdentity v u i = 8 := by
  by_cases a: w943200 u i (W C e)
  · obtain ⟨z, n, c⟩ := h.w644468 (h.w597550 e i a) b
    have := h.w789401.resolve_left (fun k => h.w077243 k.2 k.1) e i a v z n c
    rw [c.ord]; omega
  · left
    rw [valuationIdentity, w008118 h.ne (fun i j => (b.2.2.2.2 _ (h.w022064 e i j)).2) (le_antisymm (w046069 _ _ _) (not_lt.1 a)), sub_self]
end w752523
end Arithmetic.FourTermFunctionFields
end
end

/- P.M07930 · FourTermFunctionFields.TendstoGtAtTop -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F}
  {B: Set F} {T: (F → F) → (F → F) → Set F} {C: ValuationEvalCondition D B T}
def w456816 (a b: K): Fin 4 → K := ![a - b, a, b, 0]
def w368920 (δ: F → F) (r: K) (i: Fin 4): F := w456816 (δ ((algebraMap K F) 1)) (δ ((algebraMap K F) r)) i
variable (D u) in
def w317680 (a b: K) (δ: F → F): Set F :=
  (⋃ m, Set.image2 (· / ·) {x | x ∈ w344057 (a⁻¹ • D) (v324100 m u) (v324100 m fun i => (algebraMap K F) (w456816 1 (b / a) i)) (v324100 m (w368920 δ (b / a))) δ}
    {x | x ∈ w344057 (a⁻¹ • D) (v324100 m u) (v324100 m fun i => (algebraMap K F) (w456816 1 (b / a) i)) (v324100 m (w368920 δ (b / a))) δ}) ∪
  ⋃ q: Fin 4 × Fin 4, {w603763 D u (fun i => (algebraMap K F) (w456816 a b i)) q.1 q.2, u q.1 / u q.2, (algebraMap K F) 2, (algebraMap K F) (w456816 a b q.1 - w456816 a b q.2)}
theorem w866361 (a b: K) (δ: F → F): (w317680 D u a b δ).Finite :=
  (Set.finite_iUnion fun _ => (List.finite_toSet _).image2 _ (List.finite_toSet _)).union
    (Set.finite_iUnion fun _ => Set.toFinite _)
theorem w138554 (c: K) (g: F): subringIdentity (c • D) g = (algebraMap K F) c*subringIdentity D g := by
  rw [subringIdentity, subringIdentity, Derivation.smul_apply, Algebra.smul_def, mul_div_assoc]
theorem w246463 (c: K) (δ q: F → F) (g h: F): natDegreeIdentity (c • D) δ q g h = (algebraMap K F) c^2*natDegreeIdentity D δ q g h := by
  simp only [natDegreeIdentity, w138554, jjImpl, symbol, Derivation.smul_apply, Algebra.smul_def]; ring
theorem w857362 (a b: K): ∀ i, w456816 ((algebraMap K F) a) ((algebraMap K F) b) i = (algebraMap K F) (w456816 a b i) :=
  v715385 (map_sub _ _ _).symm rfl rfl (map_zero _).symm
theorem w630680 (hu: ∀ i, u i ≠ 0) (i j: Fin 4): w215611 D u i j = subringIdentity D (u i / u j) := (w829665 (hu i) (hu j)).symm
theorem w589361 (N: ∀ i, u i ≠ 0) (hB: ∀ i, u i ∈ B) (w022064: ∀ e i j, u i / u j ∈ w193074 C e) (e: w927134 C) {i j: Fin 4} (c: K)
    (hT: subringIdentity D (u i / u j) - (algebraMap K F) c ∈ w193074 C e) (a: W C e (u i) = W C e (u j)) :
    (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (subringIdentity D (u i / u j) - (algebraMap K F) c)) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, w747348, -, w462446, -, hL6⟩
  · have: ∀ i, D (u i) / u i ∈ R := fun i => by
      rw [div_eq_mul_inv]; exact mul_mem (r2 _ (r1 _ (hB i)).1).1 (r1 _ (hB i)).2
    rw [w829665 (N i) (N j)]
    exact (r2 _ (sub_mem (sub_mem (this i) (this j)) (R.algebraMap_mem c))).2.2.2
  · have k: v (u i / u j) = 1 := w827733 w747348 (div_ne_zero (N i) (N j)) (by
      rw [← (hL6 _ (w022064 e i j)).1, map_div₀, a, div_self (w893465 _ (N j)).ne', normRightCongrRight])
    have := w846310 w747348 w462446 1 _ k.le
    rw [one_smul] at this
    rw [(hL6 _ hT).1, subringIdentity, div_eq_mul_inv (D _)]
    exact (w714754 w747348).1 (sub_mem (mul_mem this (w786551 k)) (w558340 w747348 c))
theorem w879437 [IsAlgClosed K] [CharZero K] (s: LevelSeven.SubMatrixRelEqCases D u) (f: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {a b: K}
    (hB: ∀ m, u m ∈ B ∧ w902096 (a⁻¹ • D) (v324100 m u) ∈ B) (hT: ∀ δ q, w317680 D u a b δ ⊆ T δ q) {l: K → K}
    (hl: ∀ x d c, (C.S x).δ d ((algebraMap K F) c) = (algebraMap K F) (l c)) (mv: ∃ e: w927134 C, MatrixAlgCondition u (C.S e.1))
    (w597550: ∀ e m, w943200 u m (W C e) → v364617 u m (W C e)) {L: Γ} (hL0: L ≠ 0) (hL10: primrecSucc L = 0)
    (hL: ∀ x, w265173 u (C.S x).finsuppStrictBound → (∀ i j, i ≠ j → (C.S x).finsuppStrictBound (subringIdentity D (u i / u j)) = L) ∧
      (C.S x).finsuppStrictBound (gam D u) ≤ (C.S x).finsuppStrictBound 2*L ∧ ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
        (C.S x).finsuppStrictBound (natDegreeIdentity D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L^2)
    {e0: w927134 C} {v: Valuation F Γ} (w573381: PlacePrimrecSuccCondition_2 (C.S e0.1) (C.q e0.1 e0.2) (w193074 C e0) e0.2 v) (v0: v (u 0) < maxCoordinateValuation v u)
    (va: v (u 1) = v (u 3) → v (subringIdentity D (u 1 / u 3) - (algebraMap K F) a) < 1) (vb: v (u 2) = v (u 3) → v (subringIdentity D (u 2 / u 3) - (algebraMap K F) b) < 1) :
    ∃ E θ η t, w752523 E u θ η C t := by
  haveI: CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨p, hp⟩ : ∃ p: Fin 4 → Fin 4 → F, ∀ i j, p i j = subringIdentity D (u i / u j) - (algebraMap K F) (w456816 a b i - w456816 a b j) := ⟨_, fun _ _ => rfl⟩
  have hp' : ∀ i j, p i j = w603763 D u (fun i => (algebraMap K F) (w456816 a b i)) i j := fun i j => by rw [hp, w603763, w630680 s.ne, map_sub]
  have tm: ∀ e i j, p i j ∈ w193074 C e ∧ u i / u j ∈ w193074 C e ∧ (algebraMap K F) 2 ∈ w193074 C e ∧ (algebraMap K F) (w456816 a b i - w456816 a b j) ∈ w193074 C e :=
    fun e i j => ⟨hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inl (hp' i j)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inl rfl)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inl rfl))⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inr rfl))⟩))⟩
  have N: w102596 u C := ⟨s.ne, fun e i j => (tm e i j).2.1, w597550, mv⟩
  have two: ∀ x, (C.S x).finsuppStrictBound 2 = (C.S C.root).finsuppStrictBound 2 := fun x => by
    simpa only [map_ofNat] using w595864 C 2 (fun e => (tm e 0 0).2.2.1) C.root x
  have t0 := (w893465 (C.S C.root).finsuppStrictBound (two_ne_zero (α := F))).ne'
  have hL7 := fun j => w008118 (j := j) s.ne fun i j => (w573381.2.2.2.2 _ (N.w022064 e0 i j)).2
  have s0: w943200 u 0 (W C e0) := (w046069 _ _ _).lt_of_ne fun z => v0.ne (hL7 0 z)
  have hL1: v364617 u 0 v := fun i hi => hL7 i (w597550 e0 0 s0 i hi)
  have co: ∀ i j k, p i k - p i j = p j k := fun i j k => by simp only [hp', w603763, w215611]; ring
  have pa: ∀ I J: Fin 4 → Fin 4, (∀ m, I m ≠ m ∧ J m ≠ m) → v (p (I 0) (J 0)) < 1 →
      (∀ m, p (I m) (J m) = p (I 0) (J 0) ∨ p (I 0) (J 0) - p (I m) (J m) = gam D u) →
      ∀ x m, v364617 u m (C.S x).finsuppStrictBound → (C.S x).finsuppStrictBound (p (I m) (J m)) ≤ (C.S C.root).finsuppStrictBound 2*L := fun I J h1 h2 h3 => by
    have r: ∀ e m, v364617 u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (p (I m) (J m))) := fun e m o => by
      rw [hp]
      exact w589361 s.ne (fun i => (hB i).1) N.w022064 e _ (hp _ _ ▸ (tm e _ _).1) ((o _ (h1 m).1).trans (o _ (h1 m).2).symm)
    refine ((N.w189907 (fun m => p (I m) (J m)) (p (I 0) (J 0)) (mul_ne_zero t0 hL0)
      (by rw [w295601 t0 hL0, hL10, (C.S _).hPrimrecSuccEqZero, add_zero]) (fun e m => ⟨(tm e _ _).1, (tm e _ _).1⟩) (fun x m c k => ?_)
      (fun e m c => r e m (w597550 e m c)) fun e c => r e 0 (c.v014755 0)).resolve_right fun k => ?_).2
    · rcases h3 m with z | z
      · simp only [z] at k ⊢; exact statement_eq_proof_type (k.elim id id)
      · have g := (hL x c).2.1
        rw [two, ← z] at g
        rw [Valuation.map_sub_swap]
        exact g.trans_lt (k.elim (fun y => y.trans_eq ((C.S x).finsuppStrictBound.map_eq_of_sub_lt (g.trans_lt y)).symm) id)
    · exact h2.ne (w827733 w573381.1 (k e0 0 s0).1 ((w573381.2.2.2.2 _ (tm e0 _ _).1).1.symm.trans (k e0 0 s0).2))
  have v1: v (p 1 3) < 1 := by
    rw [hp, show w456816 a b 1 - w456816 a b 3 = a from sub_zero a]; exact va ((hL1 1 (by decide)).trans (hL1 3 (by decide)).symm)
  have v2: v (p 2 3) < 1 := by
    rw [hp, show w456816 a b 2 - w456816 a b 3 = b from sub_zero b]; exact vb ((hL1 2 (by decide)).trans (hL1 3 (by decide)).symm)
  have eg: p 2 3 - p 1 0 = gam D u := by
    simp only [hp', w603763, gam, ← w630680 s.ne, w215611, map_sub, map_zero, w456816,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hL5: p 2 1 - p 3 0 = gam D u := by linear_combination eg - co 2 1 3+co 1 3 0
  have hL2 := pa ![2, 2, 1, 1] ![3, 3, 0, 0] (by decide) v2 (v715385 (Or.inl rfl) (Or.inl rfl) (Or.inr eg) (Or.inr eg))
  have hL3 := pa ![2, 3, 3, 2] ![1, 0, 0, 1] (by decide) ((congrArg v (show p 2 1 = p 2 3 - p 1 3 by
    linear_combination -co 2 1 3)).trans_lt
    (v.map_sub_lt v2 v1)) (v715385 (Or.inl rfl) (Or.inr hL5) (Or.inr hL5) (Or.inl rfl))
  have pp: ∀ x i j, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u → (C.S x).finsuppStrictBound (u j) = maxCoordinateValuation (C.S x).finsuppStrictBound u →
      (C.S x).finsuppStrictBound (p i j) ≤ (C.S C.root).finsuppStrictBound 2*L := fun x i j hi hj => by
    obtain ⟨m, o, m1, w066881⟩ : ∃ m, v364617 u m (C.S x).finsuppStrictBound ∧ i ≠ m ∧ j ≠ m := by
      rcases w806379 (C.S x).finsuppStrictBound u with c | ⟨m, c⟩
      · exact ((by decide: ∀ i j: Fin 4, ∃ m, i ≠ m ∧ j ≠ m) i j).imp fun m z => ⟨c.v014755 m, z⟩
      · exact ⟨m, (w597550 ⟨x, (N.v680926 x).some⟩ m (c.w807418 _)).up, fun z => c.ne (z ▸ hi), fun z => c.ne (z ▸ hj)⟩
    have w575353: ∀ i, (C.S x).finsuppStrictBound (p i i) ≤ (C.S C.root).finsuppStrictBound 2*L := fun i => by rw [← co i i i, sub_self, map_zero]; exact zero_le'
    have tr: ∀ {i j k}, (C.S x).finsuppStrictBound (p i j) ≤ (C.S C.root).finsuppStrictBound 2*L → (C.S x).finsuppStrictBound (p i k) ≤ (C.S C.root).finsuppStrictBound 2*L →
        (C.S x).finsuppStrictBound (p j k) ≤ (C.S C.root).finsuppStrictBound 2*L := fun {i j k} c c' => by
      rw [← co i j k]; exact (C.S x).finsuppStrictBound.map_sub_le c' c
    have key: ∀ m, v364617 u m (C.S x).finsuppStrictBound → ∀ i, i ≠ m → (C.S x).finsuppStrictBound (p (v324100 m id 2) i) ≤ (C.S C.root).finsuppStrictBound 2*L :=
      v715385 (fun o => v715385 (fun z => (z rfl).elim) (fun _ => hL3 x 0 o) (fun _ => w575353 2) fun _ => hL2 x 0 o)
        (fun o => v715385 (fun _ => hL3 x 1 o) (fun z => (z rfl).elim) (fun _ => tr (hL2 x 1 o) (w575353 2)) fun _ => w575353 3)
        (fun o => v715385 (fun _ => w575353 0) (fun _ => tr (hL2 x 2 o) (w575353 1)) (fun z => (z rfl).elim)
          fun _ => tr (hL3 x 2 o) (w575353 3))
        fun o => v715385 (fun _ => hL2 x 3 o) (fun _ => w575353 1) (fun _ => tr (hL3 x 3 o) (w575353 2)) fun z => (z rfl).elim
    exact tr (key m o i m1) (key m o j w066881)
  have sz: ∀ x i j, i ≠ j → (C.S x).finsuppStrictBound ((algebraMap K F) (w456816 a b i - w456816 a b j)) = L := fun x i j c => by
    obtain ⟨e, m⟩ := mv
    have k := (hL _ (N.v482476 m)).1 i j c
    have k' := (pp _ i j (N.v482476 m i) (N.v482476 m j)).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 hL0) TwoAdicEighthPowers.normBoundInProof_5)
    rw [hp, Valuation.map_sub_swap, ← k] at k'
    rw [w595864 C _ (fun e => (tm e i j).2.2.2) e.1 x, (C.S e.1).finsuppStrictBound.map_eq_of_sub_lt k', k]
  have hL4: ∀ x, (C.S x).finsuppStrictBound ((algebraMap K F) a⁻¹) = L⁻¹ := fun x => by
    rw [map_inv₀, map_inv₀, ← sz x 1 3 (by decide), show w456816 a b 1 - w456816 a b 3 = a from sub_zero a]
  have a0: a ≠ 0 := fun z => inv_ne_zero hL0 (by rw [← hL4 C.root, z]; simp)
  have ta: ∀ i, (algebraMap K F) (w456816 1 (b / a) i) = (algebraMap K F) a⁻¹*(algebraMap K F) (w456816 a b i) := fun i => by
    rw [← map_mul]
    exact congrArg (algebraMap K F) (v715385 (P := fun i => w456816 1 (b / a) i = a⁻¹*w456816 a b i) (show 1 - b / a = a⁻¹*(a - b) by field_simp)
      (inv_mul_cancel₀ a0).symm (div_eq_inv_mul b a) (mul_zero _).symm i)
  have un: ∀ x i j, i ≠ j → (C.S x).finsuppStrictBound ((algebraMap K F) (w456816 1 (b / a) i) - (algebraMap K F) (w456816 1 (b / a) j)) = 1 := fun x i j c => by
    rw [ta, ta, ← mul_sub, ← map_sub, map_mul, hL4, sz x i j c, inv_mul_cancel₀ hL0]
  have sum: ∀ x y: K, (algebraMap K F) (w456816 x y 0)+(algebraMap K F) (w456816 x y 2) = (algebraMap K F) (w456816 x y 1)+(algebraMap K F) (w456816 x y 3) := fun x y => by
    rw [← map_add, ← map_add]; exact congrArg (algebraMap K F) (show x - y+y = x+0 by ring)
  refine ⟨a⁻¹ • D, fun i => (algebraMap K F) (w456816 1 (b / a) i), fun i => (algebraMap K F) (w456816 (l 1) (l (b / a)) i), _, N,
    ⟨(Fin.sum_univ_four u).symm.trans s.eq, s.ne, sum _ _, sum _ _, fun i => Derivation.map_algebraMap _ _⟩,
    ⟨_, inv_ne_zero a0, rfl⟩, f, hB, fun i => ⟨⟨_, rfl⟩, _, rfl⟩, fun e m x hx y hy => ?_, two, un, fun x i j hi hj => ?_,
    fun x i j => ?_, fun x c d i j k c1 c2 w915672 => ?_⟩
  · rw [show (fun i => (algebraMap K F) (w456816 (l 1) (l (b / a)) i)) = w368920 (v231836 C e) (b / a) from funext fun i => by
      rw [w368920, v231836, hl, hl, w857362]] at hx hy
    exact hT _ _ (Or.inl (Set.mem_iUnion.2 ⟨m, x, hx, y, hy, rfl⟩))
  · rw [show w603763 (a⁻¹ • D) u (fun i => (algebraMap K F) (w456816 1 (b / a) i)) i j = p i j*(algebraMap K F) a⁻¹ by
      simp only [hp', w603763, w215611, w138554, ta]; ring, map_mul, hL4, mul_inv_le_iff₀ (zero_lt_iff.2 hL0), two]
    exact pp x i j hi hj
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (w456816 1 (b / a) i - w456816 1 (b / a) j)
    have e1: (algebraMap K F) r*(algebraMap K F) r = (algebraMap K F) (w456816 1 (b / a) i) - (algebraMap K F) (w456816 1 (b / a) j) := by rw [← map_mul, ← hr, map_sub]
    refine ⟨(algebraMap K F) r, r*l r - (w456816 (l 1) (l (b / a)) i - w456816 (l 1) (l (b / a)) j) / 2, fun d => ⟨e1, ?_, ?_⟩⟩
    · rw [hl, map_sub, map_div₀, map_mul, map_sub, map_ofNat]; ring
    have ap := w963354 (C.S x) d
    have o: ∀ i, (C.S x).finsuppStrictBound ((algebraMap K F) (w456816 1 (b / a) i)) ≤ (C.S x).finsuppStrictBound 1 := fun i => by
      rcases eq_or_ne i 3 with rfl | c
      · simp [w456816]
      · have := un x i 3 c
        rw [show w456816 1 (b / a) 3 = 0 from rfl, map_zero, sub_zero] at this
        rw [this, map_one]
    have k: ∀ i, ∃ y ∈ (C.S x).finsuppStrictBound.valuationSubring,
        (C.S x).δ d ((algebraMap K F) (w456816 1 (b / a) i)) = (algebraMap K F) (w456816 (l 1) (l (b / a)) i)+2*1*y := by
      refine v715385 ?_ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩
        ⟨0, zero_mem _, by simp [w456816, w833574 ap]⟩
      have := w208890 ap (o 1) (o 2)
      rwa [hl x d (w456816 1 (b / a) 1), hl x d (w456816 1 (b / a) 2), ← map_sub, ← map_sub] at this
    obtain ⟨hL8, _, w456038⟩ := k i
    obtain ⟨y2, _, w475049⟩ := k j
    obtain ⟨hL9, _, w303567⟩ := w208890 ap (o i) (o j)
    obtain ⟨w822701, _, w824431⟩ := w683508 ap ((algebraMap K F) r) ((algebraMap K F) r)
    have: (algebraMap K F) r*(algebraMap K F) r ∈ (C.S x).finsuppStrictBound.valuationSubring :=
      (congrArg (C.S x).finsuppStrictBound e1).trans_le (((C.S x).finsuppStrictBound.map_sub_le (o i) (o j)).trans_eq (map_one _))
    rw [← e1] at w303567
    rw [hl x d r] at w824431
    rw [show (algebraMap K F) (r*l r - (w456816 (l 1) (l (b / a)) i - w456816 (l 1) (l (b / a)) j) / 2) = hL8 - y2+hL9 - (algebraMap K F) r*(algebraMap K F) r*w822701 by
      rw [map_sub, map_div₀, map_mul, map_sub, map_ofNat]; linear_combination (w303567 - w824431+w456038 - w475049) / 2]
    (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)
  · rw [w246463, map_mul, map_pow, hL4, inv_pow, inv_mul_lt_iff₀ (pow_pos (zero_lt_iff.2 hL0) 2), mul_one]
    exact (hL x c).2.2 d i j k c1 c2 w915672
end Arithmetic.FourTermFunctionFields
end
end

/- P.M30712 · FourTermFunctionFields.HaveICharZero -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} {u: Fin 4 → F} {v w: Valuation F Γ}
theorem w285450: (w257818 D u).Finite := (w411942 u).union
  (((Set.finite_range fun q: Fin 4 × Fin 4 => subringIdentity D (u q.1 / u q.2)).union
    (Set.toFinite {v778588 D u^4, (∏ i, u i)^3})).subset (by
      rintro g (⟨i, j, rfl⟩ | h)
      exacts [Or.inl ⟨(i, j), rfl⟩, Or.inr h]))
theorem w407076 (e: v.IsEquiv w) {i: Fin 4} (h: v (u i) = maxCoordinateValuation v u): w (u i) = maxCoordinateValuation w u :=
  w312799.2 fun j => (e _ _).1 (w312799.1 h j)
theorem w638691 (hu: ∀ i, u i ≠ 0) (w573381: PlaceImpl K v) (hw: PlaceImpl K w) (e: v.IsEquiv w) {s t: F} (hs: primrecSucc (v s) = 1)
    (ht: primrecSucc (w t) = 1) (i: Fin 4): valuationIdentity v u i = valuationIdentity w u i := by
  have s0: s ≠ 0 := fun z => by simp [z, w802239] at hs
  have key: ∀ g, g ≠ 0 → v g ≤ 1 → primrecSucc (w g) = primrecSucc (v g)*primrecSucc (w s) := fun g w586492 h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((w714754 w573381).1 h)
    have a: primrecSucc (v g) = primrecSucc (v (s^n)) := by rw [map_pow, w650837 (w893465 v s0).ne', hs, hn, mul_one]
    rw [le_antisymm ((e _ _).1 ((w931963 w573381 w586492 (pow_ne_zero n s0)).2 a.ge))
      ((e _ _).1 ((w931963 w573381 (pow_ne_zero n s0) w586492).2 a.le)), map_pow, w650837 (w893465 w s0).ne', hn]
  have a := key t (fun z => by simp [z, w802239] at ht) (e.le_one_iff_le_one.2 ((w714754 hw).2 (by omega)))
  have b: primrecSucc (w s) = 1 := Int.eq_one_of_mul_eq_one_left
    ((w714754 hw).1 (e.le_one_iff_le_one.1 ((w714754 w573381).2 (by omega)))) (a.symm.trans ht)
  obtain ⟨k, hk⟩ := w571666 v u
  rw [valuationIdentity, valuationIdentity, ← w407076 e hk, ← hk, ← w752792 (hu i) (hu k), ← w752792 (hu i) (hu k), key _ (div_ne_zero (hu i) (hu k))
    (by rw [map_div₀, div_le_one₀ (w893465 v (hu k))]; exact w312799.1 hk i), b, mul_one]
theorem w798624 (σ: Equiv.Perm (Fin 4)) (i: Fin 4): valuationIdentity v (u ∘ σ) i = valuationIdentity v u (σ i) := by
  rw [valuationIdentity, w877134]; rfl
end
theorem w465234 (hL2: w081144) (hL3: w631531): w647741 := by
  intro hG hQ hR hE hY K F _ _ _ _ _ D u s hD hC hA f
  haveI: CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨v, w573381, j, hj⟩ : ∃ v: Valuation F Γ, PlaceImpl K v ∧ ∃ j, v (u 0) < v (u j) := by
    by_contra c
    choose k hk using fun j => hD.const (u j / u 0) fun v w573381 => by
      rw [map_div₀, div_le_one₀ (w893465 v (s.ne 0))]; exact le_of_not_gt fun z => c ⟨v, w573381, j, z⟩
    obtain ⟨i, j, h⟩ := s.atTopAlgebraMap
    exact h (by rw [← div_div_div_cancel_right₀ (s.ne 0), hk, hk, ← map_div₀, Derivation.map_algebraMap])
  have hk: ∀ i l, ∃ c: K, v (u i) = v (u l) → v (subringIdentity D (u i / u l) - algebraMap K F c) < 1 := fun i l => by
    by_cases a: v (u i) = v (u l)
    · have b: v (u i / u l) = 1 := by rw [map_div₀, a, div_self (w893465 v (s.ne l)).ne']
      exact (TwoAdicEighthPowers.InvMemClassProdEqMulTheory.injectiveGt hC w573381 (div_ne_zero (s.ne 0) (s.ne j))
        (by rwa [map_div₀, div_lt_one₀ (w893465 v (s.ne j))]) (y := subringIdentity D (u i / u l))
        (by rw [subringIdentity, map_div₀, b, div_one]; exact hD.reg v w573381 _ b.le)).imp fun _ z _ => z
    · exact ⟨0, fun z => (a z).elim⟩
  choose k hk using hk
  have hL1: ∀ σ: Equiv.Perm (Fin 4), w985607 K (u ∘ σ) fun _ e => e = 0 ∨ 7 ≤ e := fun σ w a b i => by
    rw [w798624]; exact f w a b _
  choose T₀ hL4 hT using fun σ: Equiv.Perm (Fin 4) => hL3 hE K F D _ (s.v639631 σ) hC (hL1 σ) (k (σ 2) (σ 3))
  obtain ⟨B, T, w953869, w155911, w747348, w583709, t1, t2⟩ : ∃ (B: Set F) (T: (F → F) → (F → F) → Set F), B.Finite ∧
      (∀ δ q, (T δ q).Finite) ∧ (∀ σ: Equiv.Perm (Fin 4), w257818 D (u ∘ σ) ⊆ B) ∧ (∀ m, w902096 ((k 1 3)⁻¹ • D) (v324100 m u) ∈ B) ∧
      (∀ δ q, w317680 D u (k 1 3) (k 2 3) δ ⊆ T δ q) ∧ ∀ (σ: Equiv.Perm (Fin 4)) δ q, univImageUniv D δ q (u ∘ σ) ⊆ T δ q ∧
        v013067 D δ (u ∘ σ) ⊆ T δ q ∧ T₀ σ ⊆ T δ q :=
    ⟨(⋃ σ: Equiv.Perm (Fin 4), w257818 D (u ∘ σ)) ∪ Set.range fun m => w902096 ((k 1 3)⁻¹ • D) (v324100 m u),
      fun δ q => w317680 D u (k 1 3) (k 2 3) δ ∪ ⋃ σ: Equiv.Perm (Fin 4), univImageUniv D δ q (u ∘ σ) ∪ (v013067 D δ (u ∘ σ) ∪ T₀ σ),
      (Set.finite_iUnion fun _ => w285450).union (Set.finite_range _), fun δ _ => (w866361 _ _ δ).union
        (Set.finite_iUnion fun σ => (w749994 _ _).union ((w749994 _ _).union (hL4 σ))),
      fun σ _ h => Or.inl (Set.mem_iUnion.2 ⟨σ, h⟩), fun m => Or.inr ⟨m, rfl⟩, fun _ _ _ h => Or.inl h,
      fun σ _ _ => ⟨fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inl h⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inl h)⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inr h)⟩)⟩⟩
  obtain ⟨C, ⟨l, hl⟩, w345994⟩ := hA B T w953869 w155911
  have hL0: ∀ σ: Equiv.Perm (Fin 4), LevelSeven.algebraMapIdentity (u ∘ σ) ⊆ B := fun σ _ h => w747348 σ (Or.inl h)
  have ub: ∀ i, u i ∈ B := fun i => hL0 1 (Or.inl ⟨i, rfl⟩)
  obtain ⟨x0, d0, v', e', hv'⟩ := w345994 v w573381 (by_contra fun c => hj.not_ge ((w931963 w573381 (s.ne j) (s.ne 0)).2 (by
    rw [not_not.1 fun z => c ⟨_, ub 0, z⟩, not_not.1 fun z => c ⟨_, ub j, z⟩])))
  have e: v.IsEquiv v' := Valuation.isEquiv_iff_val_le_one.2 (e' _)
  have v0: v' (u 0) < maxCoordinateValuation v' u := (w046069 _ _ _).lt_of_ne fun z => hj.not_ge (w312799.1 (w407076 e.symm z) j)
  have hk' : ∀ i l, v' (u i) = v' (u l) → v' (subringIdentity D (u i / u l) - algebraMap K F (k i l)) < 1 := fun i l a =>
    e.lt_one_iff_lt_one.1 (hk i l (le_antisymm ((e _ _).2 a.le) ((e _ _).2 a.ge)))
  have key: ∀ x d w, PlacePrimrecSuccCondition_2 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d w → ∀ i, valuationIdentity w u i = 0 ∨ valuationIdentity w u i = 8 := by
    by_cases z: NonnegativeMaxNonnegativeCondition D (C.S C.root).finsuppStrictBound u
    · obtain ⟨i, hi⟩ := z
      obtain ⟨σ, w118748, hσ⟩ : ∃ σ: Equiv.Perm (Fin 4), σ 0 = 0 ∧
          LevelSeven.pairedWronskianRatio D (C.S C.root).finsuppStrictBound (u ∘ σ) < LevelSeven.maxWronskianRatio D (C.S C.root).finsuppStrictBound (u ∘ σ) :=
        ⟨Equiv.swap 1 i.succ, Equiv.swap_apply_of_ne_of_ne (by decide) i.succ_ne_zero.symm, hi.trans_eq (w627610 _ _ _).symm⟩
      obtain ⟨L, Θ, h⟩ := hR K F D _ (s.v639631 σ) (hL1 σ) B (hL0 σ) (C.mono fun δ q => (t2 σ δ q).1) C.root hσ
      replace h: ∀ y, w582286 (u ∘ σ) (C.S y) L Θ ∧ w594461 (u ∘ σ) (C.S y) L Θ := h
      have := (hT σ B T C L Θ (w747348 σ) (fun δ q => (t2 σ δ q).2) h
        ⟨x0, d0, v', hv', by rwa [w877134, Function.comp_apply, w118748], hk' _ _⟩).resolve_right fun c =>
          hY K F D _ (s.v639631 σ) (hL1 σ) B (w747348 σ) (C.mono fun δ q => (t2 σ δ q).2.1) L Θ fun x => ⟨(h x).1, c x⟩
      intro x d w hw i
      simpa only [w798624, Equiv.apply_symm_apply] using this x d w hw (σ.symm i)
    · have C1: ∀ δ q, univImageUniv D δ q u ⊆ T δ q := fun δ q => (t2 1 δ q).1
      have bu: LevelSeven.algebraMapIdentity u ⊆ B := hL0 1
      obtain ⟨w597550, L, w763331, w736987, hL⟩ := hL2 hG hQ K F D u s f B bu (C.mono C1) ⟨C.root, z⟩
      obtain ⟨x, mv⟩ := (C.mono C1).atTopAlgebraMap s bu
      obtain ⟨E, θ, η, t, h⟩ := w879437 s f (fun m => ⟨ub m, w583709 m⟩) t1 hl ⟨⟨x, (C.v680926 s bu x).some⟩, mv⟩
        (fun e m a i => w597550 e.1 e.2 m i a) w763331 w736987 hL (e0 := ⟨x0, d0⟩) hv' v0 (hk' 1 3) (hk' 2 3)
      exact fun x d w hw => h.w222408 (e := ⟨x, d⟩) hw
  rintro w hw ⟨t, ht⟩ i
  by_cases c: ∃ g ∈ B, primrecSucc (w g) ≠ 0
  · obtain ⟨x, d, w', a, b⟩ := w345994 w hw c
    obtain ⟨t', ht'⟩ := b.2.1
    rw [w638691 s.ne hw b.1 (Valuation.isEquiv_iff_val_le_one.2 (a _)) ht ht']
    exact key x d w' b i
  · obtain ⟨n, hn⟩ := w571666 w u
    left
    rw [valuationIdentity, ← hn, not_not.1 fun z => c ⟨_, ub i, z⟩, not_not.1 fun z => c ⟨_, ub n, z⟩, sub_self]
end Arithmetic.FourTermFunctionFields
end
end

/- P.M67911 · FourTermFunctionFields.ZeroLeDrop -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields.WronskianRatios
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven Equiv
theorem finrankEqSubmodule {a b: Γ} (h: a ≤ b) (n: ℕ): a^n ≤ b^n := pow_le_pow_left₀ zero_le' h n
theorem drop {a b c: Γ} (e: c = a*b) (h: b ≤ 1): c ≤ a := e ▸ mul_le_of_le_one_right' h
theorem w178372 {a b: Γ} (h: a^7 ≤ b^7): a ≤ b := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h
theorem equivEqZero {a b c: Γ} (hc: c ≠ 0) (h: a*c ≤ b*c): a ≤ b := le_of_mul_le_mul_right h (zero_lt_iff.2 hc)
theorem low {a t τ Θ μ: Γ} (ha: a ≤ 1) (hτ: τ ≤ 1) (h1: Θ ≤ 1) (h2: Θ ≤ μ)
    (h: a*t^7 ≤ max (τ^7*Θ^4 / μ^3) (Θ^7)) {n: ℕ} (hn: n ≤ 7): a*t^n ≤ 1 := by
  rcases le_total t 1 with z | z
  · exact mul_le_one' ha (pow_le_one₀ zero_le' z)
  refine (mul_le_mul' le_rfl (pow_le_pow_right₀ z hn)).trans (h.trans (max_le (div_le_one_of_le₀ ?_ zero_le')
    (pow_le_one₀ zero_le' h1)))
  exact (drop (mul_comm _ _) (pow_le_one₀ zero_le' hτ)).trans ((drop (pow_succ Θ 3) h1).trans (finrankEqSubmodule h2 3))
theorem v321794 {τ Θ μ L y l: Γ} (h0: Θ ≠ 0) (h1: Θ ≤ 1) (h2: Θ ≤ μ) (hl: l ≤ L)
    (h: μ^2*y^7 ≤ τ^7*Θ^4*L^7): μ^2*(τ*l*y^2)^4 ≤ τ^12*Θ^2*L^12 := by
  have q: Θ^2 ≤ 1 := pow_le_one₀ zero_le' h1
  have hy: y ≤ τ*L := w178372 (equivEqZero (pow_ne_zero 2 h0) (((mul_le_mul' le_rfl (finrankEqSubmodule h2 2)).trans_eq
    (mul_comm _ _)).trans (h.trans (drop (by ((apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))) q))))
  calc μ^2*(τ*l*y^2)^4 = τ^4*l^4*(μ^2*y^7)*y := by ((apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))
    _ ≤ τ^4*L^4*(τ^7*Θ^4*L^7)*(τ*L) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (finrankEqSubmodule hl 4)) h) hy
    _ ≤ _ := drop (by ((apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))) q
theorem v113116 {a τ Θ L k z: Γ} (hk: k ≤ L) (h: a*z^4 ≤ L^4) :
    a*Θ^2*(τ*L*k*z)^4 ≤ τ^4*Θ^2*L^12 :=
  calc a*Θ^2*(τ*L*k*z)^4 = τ^4*Θ^2*L^4*k^4*(a*z^4) := by ((apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))
    _ ≤ τ^4*Θ^2*L^4*L^4*L^4 := mul_le_mul' (mul_le_mul' le_rfl (finrankEqSubmodule hk 4)) h
    _ = _ := by ((apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))
section
variable {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ)
  (b: Fin 4 → F) (κ: F)
def w802905: F := subringIdentity D (b 0 / b 1)
def w065886 (c: F): F :=
  lam D b^2*w802905 D b+(lam D b*D (w802905 D b) - w802905 D b*D (lam D b))+c*lam D b*w802905 D b^2
def wt: F := b 0 / b 1*((b 1 / b 3)^2 / (b 2 / b 3)^3)
def w485201: F := 6 / 7*lam D b*(w802905 D b+κ)^2
def w284578: F := wt b*w065886 D b 1^4
def v071449: F := wt b*(w065886 D b 1 - w485201 D b κ)^4
def w214124: F := lam D b*w802905 D b^2 / 56
def w255345: F := b 0 / b 3*(b 1 / b 3) / (b 2 / b 3)*(w802905 D b+κ)^7
def w344057: List F :=
  [κ, lam D b, (w802905 D b+κ)^7, w255345 D b κ, v071449 D b κ, w214124 D b / (w065886 D b 1 - w485201 D b κ - w214124 D b)]
def w899098 (m: Fin 4): Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 0, 1]] m
def subMemSubmodule (m: Fin 4): Fin 4 → F := fun j => b (w899098 m j)
def v458770 (m: Fin 4): F := ![κ, -κ, -κ, κ] m
def v409239 (x y z: F): F := x*(D y*D (D z) - D z*D (D y)) - y*(D x*D (D z) - D z*D (D x)) +
  z*(D x*D (D y) - D y*D (D x))
def w915899: Prop := w (b 0) < w (b 3) ∧ w (b 1) < w (b 3)
structure w117227 (N: Γ): Prop where
  le: ∀ i, w (b i) ≤ N
  t0: w (b 0) = N ↔ w (b 1) = N
  t2: w (b 2) = N ↔ w (b 3) = N
  ex: w (b 1) = N ∨ w (b 3) = N
theorem w078474: ∀ m i, ∃ j, w899098 m j = i := by decide
theorem w765890 (a x y: F) (n: ℕ): w (a*(x+y)^n) ≤ max (w (a*x^n)) (w (a*y^n)) := by
  simp only [map_mul, map_pow]
  exact (le_max_iff.1 (w.map_add x y)).elim (fun h => le_max_of_le_left (mul_le_mul' le_rfl (finrankEqSubmodule h n)))
    fun h => le_max_of_le_right (mul_le_mul' le_rfl (finrankEqSubmodule h n))
variable {D w b κ}
theorem w902724 {x y: F} (hx: x ≠ 0) (hy: y ≠ 0): subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  rw [subringIdentity, subringIdentity, subringIdentity, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem v202846 {x: F} (hx: x ≠ 0): D (subringIdentity D x) = D (D x) / x - subringIdentity D x^2 := by
  rw [subringIdentity, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem v481252 (hb: ∀ i, b i ≠ 0) (h: ∃ i j, D (b i / b j) ≠ 0) :
    D (b 2 / b 0) ≠ 0 ∨ D (b 3 / b 0) ≠ 0 ∨ D (b 3 / b 1) ≠ 0 := by
  by_contra z
  simp only [not_or, not_not] at z
  have e: ∀ i j, D (b i / b j) = 0 ↔ subringIdentity D (b i) = subringIdentity D (b j) := fun i j => by
    rw [← sub_eq_zero (a := subringIdentity D (b i)), ← w902724 (hb i) (hb j), subringIdentity, div_eq_zero_iff,
      or_iff_left (div_ne_zero (hb i) (hb j))]
  obtain ⟨i, j, h⟩ := h
  rw [e, e, e] at z
  have a: ∀ i, subringIdentity D (b i) = subringIdentity D (b 0) := fun i => by
    fin_cases i
    exacts [rfl, z.2.2.symm.trans z.2.1, z.1, z.2.1]
  exact h ((e i j).2 ((a i).trans (a j).symm))
theorem w774054 (hb: ∀ i, b i ≠ 0) (hL0: lam D b ≠ 0): w574720 D w b*w (lam D b)^12 =
    w (wt b*w065886 D b (if w (b 0) < w (b 1) then 1 / 7 else 1)^4) := by
  have e: ∀ c, v930430 D b c = w065886 D b c / lam D b^3 := fun c => by
    rw [v930430, w563421, D.leibniz_div, w065886, w802905]; simp only [smul_eq_mul]; field_simp
  have := hb 1
  have := hb 2
  have := hb 3
  rw [w574720, e, ← map_pow, ← map_mul, wt]
  congr 1; field_simp
theorem w490247 (hb: ∀ i, b i ≠ 0): w284578 D b = v409239 D (b 0) (b 1) (b 3)^4 / (b 0*b 1*(b 2*b 3))^3 := by
  have := hb 0
  have := hb 1
  have := hb 2
  have := hb 3
  have e: v409239 D (b 0) (b 1) (b 3) = -(b 0*b 1*b 3*w065886 D b 1) := by
    rw [w065886, lam, w802905, w902724 (hb 0) (hb 1), w902724 (hb 1) (hb 3), map_sub, map_sub, v202846 (hb 0), v202846 (hb 1), v202846 (hb 3), v409239]
    simp only [subringIdentity]; field_simp; ring
  rw [e, w284578, wt]; field_simp
theorem w018493 (s: LevelSeven.SubMatrixRelEqCases D b) (m: Fin 4): (∀ i, subMemSubmodule b m i ≠ 0) ∧ subMemSubmodule b m 0+subMemSubmodule b m 1+subMemSubmodule b m 2+subMemSubmodule b m 3 = 0 ∧
    w284578 D (subMemSubmodule b m) = w284578 D b := by
  have e := s.eq
  rw [Fin.sum_univ_four] at e
  have e2: b 2 = -(b 0+b 1+b 3) := by linear_combination e
  have n: ∀ i, subMemSubmodule b m i ≠ 0 := fun _ => s.ne _
  refine ⟨n, ?_, ?_⟩
  · fin_cases m
    exacts [e, (by ring: b 1+b 0+b 2+b 3 = _).trans e, (by ring: b 2+b 3+b 0+b 1 = _).trans e,
      (by ring: b 3+b 2+b 0+b 1 = _).trans e]
  rw [w490247 n, w490247 s.ne]
  have a1: v409239 D (b 1) (b 0) (b 3) = -v409239 D (b 0) (b 1) (b 3) := by simp only [v409239]; ring
  have a2: v409239 D (b 2) (b 3) (b 1) = v409239 D (b 0) (b 1) (b 3) := by simp only [v409239, e2, map_neg, map_add]; ring
  have a3: v409239 D (b 3) (b 2) (b 1) = -v409239 D (b 0) (b 1) (b 3) := by simp only [v409239, e2, map_neg, map_add]; ring
  fin_cases m
  · rfl
  · show v409239 D (b 1) (b 0) (b 3)^4 / (b 1*b 0*(b 2*b 3))^3 = _
    rw [a1]; ring
  · show v409239 D (b 2) (b 3) (b 1)^4 / (b 2*b 3*(b 0*b 1))^3 = _
    rw [a2]; ring
  · show v409239 D (b 3) (b 2) (b 1)^4 / (b 3*b 2*(b 0*b 1))^3 = _
    rw [a3]; ring
theorem w562150 {x y: F} {N: Γ} (hy: w y ≤ N) (h: w (x+y) < N) (e: w x = N): w y = N :=
  hy.eq_of_not_lt fun z => h.ne (by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ z), e])
theorem w826661 (s: LevelSeven.SubMatrixRelEqCases D b) (h: w (b 0+b 1) < maxCoordinateValuation w b): w117227 w b (maxCoordinateValuation w b) := by
  have le: ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i => Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h' : w (b 2+b 3) < maxCoordinateValuation w b := by
    have e := s.eq
    rw [Fin.sum_univ_four] at e
    rwa [show b 2+b 3 = -(b 0+b 1) by linear_combination e, w.map_neg]
  refine ⟨le, ⟨w562150 (le 1) h, w562150 (le 0) (add_comm (b 0) _ ▸ h)⟩, ⟨w562150 (le 3) h', w562150 (le 2) (add_comm (b 2) _ ▸ h')⟩, ?_⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
  fin_cases i
  exacts [.inl (w562150 (le 1) h e.symm), .inl e.symm, .inr (w562150 (le 3) h' e.symm), .inr e.symm]
variable {N: Γ} (h: w117227 w b N)
include h
theorem w117227.subMemSubmodule (m: Fin 4): w117227 w (subMemSubmodule b m) N := by
  fin_cases m
  exacts [⟨fun _ => h.le _, h.t0, h.t2, h.ex⟩, ⟨fun _ => h.le _, h.t0.symm, h.t2, h.ex.imp_left h.t0.2⟩,
    ⟨fun _ => h.le _, h.t2, h.t0, h.ex.symm⟩, ⟨fun _ => h.le _, h.t2.symm, h.t0, h.ex.symm.imp_left h.t2.2⟩]
theorem w117227.w173738: maxCoordinateValuation w b = N := le_antisymm (Finset.sup_le fun i _ => h.le i) (h.ex.elim
  (fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
  fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))
theorem w117227.small (z: w (b 0) < N): w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N :=
  have a := fun e => z.ne (h.t0.2 e)
  ⟨(h.le 1).lt_of_ne a, h.t2.2 (h.ex.resolve_left a), h.ex.resolve_left a⟩
theorem w117227.v383748 (z: w (b 0) < w (b 1)): w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N := h.small (z.trans_le (h.le 1))
theorem w117227.all (z: ¬ w915899 w b) (e: w (b 3) = N) (i: Fin 4): w (b i) = N := by
  have a: w (b 0) = N := (h.le 0).eq_of_not_lt fun y => z ⟨e ▸ y, e ▸ (h.small y).1⟩
  fin_cases i
  exacts [a, h.t0.1 a, h.t2.2 e, e]
theorem w117227.v584265 {m m' : Fin 4} (s: w (WronskianRatios.subMemSubmodule b m 0) < w (WronskianRatios.subMemSubmodule b m 1)) (s' : w (WronskianRatios.subMemSubmodule b m' 0) < w (WronskianRatios.subMemSubmodule b m' 1)) :
    m = m' := by
  have a := (h.subMemSubmodule m).v383748 s
  have a' := (h.subMemSubmodule m').v383748 s'
  fin_cases m <;> fin_cases m' <;>
    first | rfl | exact (lt_asymm s s').elim | exact absurd a'.2.1 a.1.ne | exact absurd a'.2.2 a.1.ne
theorem w117227.w859662 {m: Fin 4} (s: w (WronskianRatios.subMemSubmodule b m 0) < w (WronskianRatios.subMemSubmodule b m 1)) :
    WronskianRatios.subMemSubmodule b m = if w (b 2) = w (b 3) then w859662 w b else existsFrameFlat (w859662 w b) := by
  have a := (h.subMemSubmodule m).v383748 s
  have e := a.2.1.trans a.2.2.symm
  unfold LevelSeven.w859662
  fin_cases m
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_neg (show ¬ w (b 1) < w (b 0) from s.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_pos (show w (b 1) < w (b 0) from s),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from s.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne'), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_pos (show w (b 3) < w (b 2) from s)]
    funext i; fin_cases i <;> rfl
omit h in
theorem w594551 (z: ¬ ∃ m, w (subMemSubmodule b m 0) < w (subMemSubmodule b m 1)): w859662 w b = b ∧ w (b 0) = w (b 1) ∧ w (b 2) = w (b 3) := by
  have a: ∀ m, w (subMemSubmodule b m 1) ≤ w (subMemSubmodule b m 0) := fun m => not_lt.1 fun y => z ⟨m, y⟩
  refine ⟨?_, le_antisymm (a 1) (a 0), le_antisymm (a 3) (a 2)⟩
  unfold w859662
  rw [if_neg (show ¬ w (b 1) < w (b 0) from (a 1).not_gt), if_neg (show ¬ w (b 3) < w (b 2) from (a 3).not_gt)]
  rfl
theorem w117227.v037707 {c: Fin 4 → F} (hc: c ∈ [LevelSeven.w859662 w b, existsFrameFlat (LevelSeven.w859662 w b)]) (n: w (c 0) ≠ w (c 1)) :
    ∃ m, w (WronskianRatios.subMemSubmodule b m 0) < w (WronskianRatios.subMemSubmodule b m 1) ∧ c = WronskianRatios.subMemSubmodule b m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases z: ∃ m, w (WronskianRatios.subMemSubmodule b m 0) < w (WronskianRatios.subMemSubmodule b m 1)
  · obtain ⟨m, s⟩ := z
    have a := (h.subMemSubmodule m).v383748 s
    have e := a.2.1.trans a.2.2.symm
    have r := h.w859662 s
    refine ⟨m, s, ?_⟩
    split_ifs at r <;> rw [r] at e ⊢ <;> rcases hc with rfl | rfl
    exacts [rfl, absurd e n, absurd e n, rfl]
  · obtain ⟨a, a1, a2⟩ := w594551 z
    rw [a] at hc
    rcases hc with rfl | rfl
    exacts [absurd a1 n, absurd a2 n]
end
variable {K F: Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D: Derivation K F F} {w: Valuation F Γ}
  {δ: F → F} {u b: Fin 4 → F} {κ: F} {L Θ: Γ}
theorem w372568 (h: w 2 < 1): w 7 = 1 ∧ w (6 / 7) = w 2 := by
  have a: w 3 = 1 := by
    rw [show (3: F) = 1+2 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have c: w 6 = w 2 := by rw [show (6: F) = 2*3 by norm_num, map_mul, a, mul_one]
  have e: w 7 = 1 := by
    rw [show (7: F) = 1+6 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one, c]), map_one]
  exact ⟨e, by rw [map_div₀, e, c, div_one]⟩
omit [CharZero F] in
theorem w177947 {x y: F} (hy: y ≠ 0) (e: w x = w y): w (x / y) = 1 := by
  rw [map_div₀, e, div_self ((Valuation.ne_zero_iff w).2 hy)]
omit [CharZero F] in
theorem w337596 {x y: F} (e: w x ≤ w y): w (x / y) ≤ 1 := by
  rw [map_div₀]; exact div_le_one_of_le₀ e zero_le'
omit [CharZero F] in
theorem w704313 (s: LevelSeven.SubMatrixRelEqCases D u) (h: One D w δ u L Θ) {m: Fin 4} (z: w (subMemSubmodule u m 0) < w (subMemSubmodule u m 1)) :
    subMemSubmodule u m ∈ [w859662 w u, existsFrameFlat (w859662 w u)] ∧ w476996 D w u = w574720 D w (subMemSubmodule u m) ∧ w (lam D (subMemSubmodule u m)) = L ∧
      SubDegLowFlagData D w δ (subMemSubmodule u m) Θ := by
  have r := (w826661 s h.2.1).w859662 z
  have n: ∀ i, w859662 w u i ≠ 0 := fun _ => s.ne _
  unfold w476996
  split_ifs at r ⊢ <;> rw [r]
  · exact ⟨by simp, rfl, h.1, h.2.2.1⟩
  · refine ⟨by simp, rfl, ?_, h.2.2.2⟩
    rw [← h.1, ← w.map_neg, lam, lam, w902724 (n 1) (n 3)]
    show w (-subringIdentity D (w859662 w u 3 / w859662 w u 1)) = _
    rw [w902724 (n 3) (n 1), neg_sub]
theorem w841343 (hb: ∀ i, b i ≠ 0) (h2: w 2 < 1) (e0: w (b 0) = w (b 1)) (e2: w (b 2) = w (b 3)) (h0: Θ ≠ 0)
    (h1: Θ ≤ 1) (hμ: Θ ≤ w (b 1 / b 3)) (hl: w (lam D b) ≤ L) (h: w (w255345 D b κ) ≤ w 2^7*Θ^4*L^7) :
    w (wt b*w485201 D b κ^4) ≤ w 2^12*Θ^2*L^12 := by
  have e: w (b 0 / b 3) = w (b 1 / b 3) := by rw [map_div₀, map_div₀, e0]
  rw [w255345, map_mul, map_div₀ w (_*_), map_mul, map_pow, w177947 (hb 3) e2, div_one, e, ← sq] at h
  rw [wt, w485201, map_mul, map_mul, map_div₀ w (_^2), map_pow, map_pow, map_pow, map_mul, map_mul, map_pow,
    w177947 (hb 3) e2, w177947 (hb 1) e0, (w372568 h2).2, one_pow, div_one, one_mul]
  exact v321794 h0 h1 hμ hl h
omit [CharZero F] in
theorem w856438 (hb: ∀ i, b i ≠ 0) (e: b 0+b 1+b 2+b 3 = 0) (h2: w 2 < 1) {N: Γ} (z: w117227 w b N)
    (hL1: w (b 0) ≤ w (b 1)) (w694113: w (b 3) = N) (hL0: lam D b ≠ 0) (h1: Θ ≤ 1) (h: SubDegLowFlagData D w δ b Θ) :
    w (subringIdentity D (b 2 / b 3)) ≤ w (lam D b) := by
  obtain ⟨c1, -, w915672, -⟩ := h (w694113.trans z.w173738.symm)
  have n0 := hb 0
  have n1 := hb 1
  have hL3 := hb 3
  have hL4: D (b 1 / b 3) = b 1 / b 3*lam D b := by rw [lam, subringIdentity]; field_simp
  have dA: D (b 0 / b 1) = b 0 / b 1*lam D b*w563421 D b := by rw [w563421, subringIdentity]; field_simp
  have d2: D (b 2 / b 3) = -(lam D b*(b 1 / b 3*(1+b 0 / b 1+b 0 / b 1*w563421 D b))) := by
    rw [show b 2 / b 3 = -(1+b 1 / b 3*(1+b 0 / b 1)) by field_simp; linear_combination e, map_neg, map_add,
      D.map_one_eq_zero, D.leibniz, map_add, D.map_one_eq_zero, dA, hL4, smul_eq_mul, smul_eq_mul]
    ring
  rw [map_mul, map_pow] at w915672
  have a := low (w337596 hL1) h2.le h1 c1 w915672 (n := 1) (by norm_num)
  rw [pow_one, ← map_mul] at a
  rw [subringIdentity, map_div₀, w177947 hL3 ((z.t2.2 w694113).trans w694113.symm), div_one, d2, w.map_neg, map_mul, map_mul]
  exact drop rfl (mul_le_one' (w337596 (w694113 ▸ z.le 1)) (w.map_add_le (w.map_add_le w.map_one.le (w337596 hL1)) a))
theorem w430473 (hb: ∀ i, b i ≠ 0) (h2: w 2 < 1) {N: Γ} (z: w117227 w b N) (s: w (b 0) < w (b 1)) (hL2: L ≠ 0)
    (hl: w (lam D b) = L) (h1: Θ ≤ 1) (h: SubDegLowFlagData D w δ b Θ) (hk: w κ ≤ L)
    (hp: w (v071449 D b κ) ≤ w 2^12*Θ^2*L^12): w574720 D w b ≤ w 2^4*Θ^2 := by
  obtain ⟨-, e2, w694113⟩ := z.v383748 s
  obtain ⟨c1, -, w915672, -, w383179⟩ := h (w694113.trans z.w173738.symm)
  rw [if_neg (Valuation.map_add_eq_of_lt_right _ s).not_lt] at w383179
  have hL0: lam D b ≠ 0 := fun e => hL2 (by rw [← hl, e, map_zero])
  refine equivEqZero (pow_ne_zero 12 hL2) ?_
  have e := w774054 (w := w) hb hL0
  rw [hl, if_pos s, show w065886 D b (1 / 7) = w065886 D b 1 - w485201 D b κ+6 / 7*lam D b*κ*(2*w802905 D b+κ) by
    simp only [w065886, w485201]; ring] at e
  rw [map_mul, map_pow] at w915672
  refine e.trans_le ((w765890 w _ _ _ 4).trans (max_le (hp.trans (mul_le_mul' (mul_le_mul'
    (pow_le_pow_of_le_one zero_le' h2.le (by norm_num)) le_rfl) le_rfl)) ?_))
  rw [wt, map_mul, map_mul, map_div₀ w (_^2), map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    w177947 (hb 3) (e2.trans w694113.symm), (w372568 h2).2, one_pow, div_one, w383179, hl]
  refine v113116 hk ?_
  rw [← map_pow, ← map_mul]
  refine (w765890 w _ _ _ 4).trans (max_le ?_ ?_)
  · rw [show b 0 / b 1*(2*w802905 D b)^4 = lam D b^4*(2^4*(b 0 / b 1*w563421 D b^4)) by
      rw [w563421, w802905]; field_simp, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hl]
    exact drop rfl (mul_le_one' (pow_le_one₀ zero_le' h2.le) (low (w337596 s.le) h2.le h1 c1 w915672 (by norm_num)))
  · rw [map_mul, map_pow]
    exact (drop (mul_comm _ _) (w337596 s.le)).trans (finrankEqSubmodule hk 4)
end Arithmetic.FourTermFunctionFields.WronskianRatios
end
end

/- P.M23639 · WronskianRatioBounds.AlgebraMapStrictBound -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields.WronskianRatios
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven Equiv
variable {K F: Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D: Derivation K F F} {v: Valuation F Γ}
  {b: Fin 4 → F} {κ t: F}
section
variable {σ: Type} [SetLike σ F] [SubringClass σ F] {O: σ} (hD: ∀ g ∈ O, D g ∈ O) (hl: lam D b ∈ O)
  (ho: w802905 D b ∈ O) (hκ: κ ∈ O) (h7: (7: F)⁻¹ ∈ O) (hw: wt b ∈ O)
include hD hl ho hκ h7 hw in
omit [CharZero F] in
theorem v675756: w284578 D b ∈ O ∧ v071449 D b κ ∈ O := by
  have a1 := hD _ hl
  have a2 := hD _ ho
  simp only [w284578, v071449, w065886, w485201, div_eq_mul_inv]
  exact ⟨by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _), by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)⟩
end
omit [CharZero F] in
theorem v456095 {R: Subalgebra K F} [CharZero K] (hD: ∀ g ∈ R, D g ∈ R) (hb: ∀ i, b i ∈ R ∧ (b i)⁻¹ ∈ R)
    (hκ: κ ∈ R): (w802905 D b+κ)^7 ∈ R ∧ w255345 D b κ ∈ R ∧ w284578 D b ∈ R ∧ v071449 D b κ ∈ R := by
  have r: ∀ i j, b i / b j ∈ R := fun i j => div_eq_mul_inv (b i) _ ▸ mul_mem (hb i).1 (hb j).2
  have o: ∀ i j, subringIdentity D (b i / b j) ∈ R := fun i j => by
    rw [subringIdentity, div_eq_mul_inv (D _), inv_div]; exact mul_mem (hD _ (r i j)) (r j i)
  have a: (w802905 D b+κ)^7 ∈ R := pow_mem (add_mem (o 0 1) hκ) 7
  refine ⟨a, ?_, v675756 hD (o 1 3) (o 0 1) hκ (by simpa only [map_inv₀, map_ofNat] using R.algebraMap_mem (7: K)⁻¹) ?_⟩
  · rw [w255345, div_eq_mul_inv (_*_), inv_div]
    exact mul_mem (mul_mem (mul_mem (r 0 3) (r 1 3)) (r 3 2)) a
  · rw [wt, div_eq_mul_inv (_^2), ← inv_pow, inv_div]
    exact mul_mem (r 0 1) (mul_mem (pow_mem (r 1 3) 2) (pow_mem (r 3 2) 3))
variable (w573381: PlaceImpl K v) (ht: primrecSucc (v t) = 1) (hE: ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring)
  (hb: ∀ i, b i ≠ 0) (hκ: κ ∈ v.valuationSubring)
include hE in
omit [CharZero F] in
theorem w560195 {g: F} (h: v g = 1): subringIdentity D g ∈ v.valuationSubring := by
  rw [subringIdentity, div_eq_mul_inv]; exact mul_mem (hE g h.le) (w786551 h)
include w573381 ht hE hb hκ
omit [CharZero F] in
theorem w004624 (h2: v (b 2 / b 3) = 1) (h: ∀ i, primrecSucc (v (b i / b 3)) = 0 ∨ 7 ≤ primrecSucc (v (b i / b 3))) :
    v (w255345 D b κ) ≤ 1 := by
  have n := fun i => div_ne_zero (hb i) (hb 3)
  have p := fun i => v798554 (E := D) w573381 ht hE (n i) (Int.toNat_of_nonneg (by have := h i; omega)).symm
  have le: ∀ i, v (b i / b 3) ≤ 1 := fun i => (w714754 w573381).2 (by have := h i; omega)
  have e: w802905 D b = subringIdentity D (b 0 / b 3) - subringIdentity D (b 1 / b 3) := by
    rw [w802905, w902724 (hb 0) (hb 1), w902724 (hb 0) (hb 3), w902724 (hb 1) (hb 3)]; ring
  have a: v (t*(w802905 D b+κ)) ≤ 1 := by
    rw [e, mul_add, mul_sub]
    exact (add_mem (sub_mem (p 0).2.2.2.1 (p 1).2.2.2.1) (mul_mem (p 0).1.le hκ): _ ∈ v.valuationSubring)
  have w641148: ∀ i, 7 ≤ primrecSucc (v (b i / b 3)) → v (b i / b 3)*v (w802905 D b+κ)^7 ≤ 1 := fun i z => by
    rw [(p i).2.1]
    refine (mul_le_mul' (pow_le_pow_of_le_one zero_le' (p i).1.le (show 7 ≤ _ by omega)) le_rfl).trans ?_
    rw [← mul_pow, ← map_mul]
    exact pow_le_one₀ zero_le' a
  rw [w255345, map_mul, map_div₀ v (_*_), map_mul, map_pow, h2, div_one]
  rcases h 0 with z0 | z0
  · rw [mul_assoc]
    refine mul_le_one' (le 0) ((h 1).elim (fun w617143 => mul_le_one' (le 1) (pow_le_one₀ zero_le' ?_)) (w641148 1))
    rw [e]
    exact (add_mem (sub_mem (w560195 hE (w827733 w573381 (n 0) z0)) (w560195 hE (w827733 w573381 (n 1) w617143))) hκ :
      _ ∈ v.valuationSubring)
  · rw [mul_right_comm]
    exact mul_le_one' (w641148 0 z0) (le 1)
theorem w815438 (h1: v (b 1 / b 3) = 1) (h2: v (b 2 / b 3) = 1)
    (h: primrecSucc (v (b 0 / b 1)) = 0 ∨ 7 ≤ primrecSucc (v (b 0 / b 1))): v (v071449 D b κ) ≤ 1 ∧
    (v (v071449 D b κ) = 1 → primrecSucc (v (b 0 / b 1)) = 0 ∨ primrecSucc (v (b 0 / b 1)) = 8) ∧
    (primrecSucc (v (b 0 / b 1)) = 8 → v (lam D b) = 1 → (∃ c: K, v (b 1 / b 3 - algebraMap K F c) < 1) →
      v (w065886 D b 1 - w485201 D b κ - w214124 D b) < v (w214124 D b)) := by
  obtain ⟨m, hm⟩ : ∃ m: ℕ, primrecSucc (v (b 0 / b 1)) = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have w586492 := div_ne_zero (hb 0) (hb 1)
  have l: lam D b ∈ v.valuationSubring := w560195 hE h1
  have l' := hE _ l
  have w550863: (7: F)⁻¹ ∈ v.valuationSubring := by simpa using w522294 w573381 7
  obtain ⟨a1, a2, a3⟩ := lead w573381 ht hE w586492 hm (X := w065886 D b 1 - w485201 D b κ) l
    (show lam D b^2 - D (lam D b) - 12*7⁻¹*lam D b*κ ∈ _ by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))
    (show -(6*7⁻¹*lam D b*κ^2) ∈ _ by (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _)) (by simp only [w065886, w485201, w802905]; ring) (by omega)
  have e: v (v071449 D b κ) = v (b 0 / b 1*(w065886 D b 1 - w485201 D b κ)^4) := by
    rw [v071449, wt, map_mul, map_mul, map_div₀ v (_^2), map_pow, map_pow v _ 3, h1, h2, map_mul]; simp
  rw [e, hm]
  refine ⟨a1, fun z => (Classical.em (m = 0)).imp (by omega) fun y => by have := a2 y z; omega, ?_⟩
  rintro hL4 l1 ⟨c, hc⟩
  obtain rfl: m = 8 := by omega
  refine (a3 rfl (.inl ?_)).1
  have d1: v (D (b 1 / b 3 - algebraMap K F c)) = 1 := by
    rw [lam, subringIdentity, map_div₀, h1, div_one] at l1
    rwa [map_sub, D.map_algebraMap, sub_zero]
  generalize b 1 / b 3 - algebraMap K F c = s at hc d1
  have s0: s ≠ 0 := fun z => by simp [z] at d1
  have t0: t ≠ 0 := fun z => by simp [z, w802239] at ht
  have hL1 := (w714754 w573381).1 hc.le
  have s1: primrecSucc (v s) = 1 := by
    have p: v (t*subringIdentity D s) ≤ 1 := (v798554 (E := D) w573381 ht hE s0 (Int.toNat_of_nonneg hL1).symm).2.2.2.1
    rw [subringIdentity, map_mul, map_div₀, d1, mul_one_div, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 s0)),
      w931963 w573381 t0 s0, ht] at p
    have: primrecSucc (v s) ≠ 0 := fun z => hc.ne (w827733 w573381 s0 z)
    omega
  have f1: v (b 0 / b 1 / s^8) = 1 :=
    w177947 (pow_ne_zero 8 s0) (by rw [map_pow]; exact (v798554 (E := D) w573381 s1 hE w586492 hm).2.1)
  have c1: ∀ n: ℕ, n ≠ 0 → v (n: F) = 1 := fun n z =>
    w827733 w573381 (Nat.cast_ne_zero.2 z) (by simpa using w573381.2 (n: K))
  have hL0: v (8*D s) = 1 := by rw [map_mul, d1, mul_one]; simpa using c1 8 (by norm_num)
  have hL2: v 56 = 1 := by simpa using c1 56 (by norm_num)
  have hL3: v (s*subringIdentity D (b 0 / b 1)) = 1 := by
    have: s*subringIdentity D (b 0 / b 1) = 8*D s+s*subringIdentity D (b 0 / b 1 / s^8) := by
      rw [w902724 w586492 (pow_ne_zero 8 s0), subringIdentity, subringIdentity, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp; ring
    rw [this, Valuation.map_add_eq_of_lt_left, hL0]
    rw [hL0, map_mul]
    exact (drop rfl (w560195 hE f1)).trans_lt hc
  rw [show b 0 / b 1*(lam D b*subringIdentity D (b 0 / b 1)^2 / 56)^4 =
    b 0 / b 1 / s^8*(lam D b*(s*subringIdentity D (b 0 / b 1))^2 / 56)^4 by field_simp, map_mul, map_pow,
    map_div₀ v (_*_), map_mul, map_pow, f1, l1, hL3, hL2]
  simp
end Arithmetic.FourTermFunctionFields.WronskianRatios
end
end

/- P.M72615 · WronskianRatioBounds.Term2 -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields.WronskianRatios
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven Equiv
section
variable {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
  {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {L Θ: Γ} {d: S.Dir} {q: F → F} {T: Set F}
  {v: Valuation F Γ}
theorem w076362 (hY: w938812) (s: LevelSeven.SubMatrixRelEqCases D u) (hC: IsCurveFunctionField K F) (hA: w985607 K u fun _ e => e = 0 ∨ 7 ≤ e)
    (hn: w582286 u S L Θ) (E: PlacePrimrecSuccCondition_2 S q T d v) (hx: v013067 D (S.δ d) u ⊆ T) (hL5: ∀ i j, u i / u j ∈ T) :
    (∀ m c, (S.w d (subMemSubmodule u m 0) = S.w d (subMemSubmodule u m 1) → v ((w802905 D (subMemSubmodule u m)+(algebraMap K F) c)^7) ≤ 1) ∧
      (w915899 (S.w d) (subMemSubmodule u m) → v (w255345 D (subMemSubmodule u m) ((algebraMap K F) c)) ≤ 1) ∧ (S.w d (subMemSubmodule u m 0) < S.w d (subMemSubmodule u m 1) →
        v (v071449 D (subMemSubmodule u m) ((algebraMap K F) c)) ≤ 1 ∧ (v (v071449 D (subMemSubmodule u m) ((algebraMap K F) c)) = 1 → ∀ i, valuationIdentity v u i = 0 ∨ valuationIdentity v u i = 8) ∧
        (primrecSucc (S.w d (subMemSubmodule u m 0 / subMemSubmodule u m 1)) = 8 → lam D (subMemSubmodule u m) ∈ T →
          v (w065886 D (subMemSubmodule u m) 1 - w485201 D (subMemSubmodule u m) ((algebraMap K F) c) - w214124 D (subMemSubmodule u m)) < v (w214124 D (subMemSubmodule u m))))) ∧
    ((¬ ∃ m, S.w d (subMemSubmodule u m 0) < S.w d (subMemSubmodule u m 1)) → v (w284578 D u) ≤ 1 ∧ ∀ i, valuationIdentity v u i = 0) := by
  obtain ⟨w573381, ⟨t, ht⟩, h3, h4, hL7⟩ := E
  have hE: ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring := fun g hg => by simpa using w846310 w573381 h3 1 g hg
  have hL26 := hY K F D u s S L Θ hn hA d q ⟨v, w573381, ⟨t, ht⟩, h3, h4, fun g hg => hL7 g (hx hg)⟩
  have O := hn.2.2.2.2.2.2 d
  have z := w826661 s O.2.1
  have un: ∀ i j, primrecSucc (S.w d (u i / u j)) = 0 → v (u i / u j) = 1 := fun i j h =>
    w827733 w573381 (div_ne_zero (s.ne i) (s.ne j)) ((hL7 _ (hL5 i j)).1.symm.trans h)
  have w316179: ∀ i j, S.w d (u i) = S.w d (u j) → v (u i / u j) = 1 := fun i j h =>
    un i j (by rw [w177947 (s.ne j) h, normRightCongrRight])
  have hL32: ∀ p, (∀ i, v (u i / u p) ≤ 1) → ∀ i, valuationIdentity v u i = primrecSucc (v (u i / u p)) := fun p h i => by
    rw [LevelSeven.valuationIdentity, ← w312799.2 fun j => (div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 (s.ne p)))).1 (map_div₀ v _ _ ▸ h j),
      w752792 (s.ne i) (s.ne p)]
  have hL31: ∀ p, S.w d (u p) = maxCoordinateValuation (S.w d) u → ∀ i, valuationIdentity v u i = primrecSucc (v (u i / u p)) := fun p h =>
    hL32 p fun i => (hL7 _ (hL5 i p)).2 (w337596 (h ▸ z.le i))
  refine ⟨fun m c => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · exact (pow_mem (add_mem (w560195 hE (w316179 _ _ h)) (w558340 w573381 c)) 7: _ ∈ v.valuationSubring)
  · obtain ⟨-, e2, w694113⟩ := (z.subMemSubmodule m).small (h.1.trans_le ((z.subMemSubmodule m).le 3))
    exact w004624 w573381 ht hE (w018493 s m).1 (w558340 w573381 c) (w316179 _ _ (e2.trans w694113.symm)) fun i => by
      have := hA v w573381 ⟨t, ht⟩ (w899098 m i)
      rwa [hL31 _ w694113] at this
  · obtain ⟨-, e2, w694113⟩ := (z.subMemSubmodule m).v383748 h
    obtain ⟨m1, -, w066881, -⟩ := w704313 s O h
    have n := (w018493 s m).1
    have h1: v (subMemSubmodule u m 1 / subMemSubmodule u m 3) = 1 := un _ _ (hL26 _ m1).1
    have h2: v (subMemSubmodule u m 2 / subMemSubmodule u m 3) = 1 := w316179 _ _ (e2.trans w694113.symm)
    have o: ∀ j, valuationIdentity v u (w899098 m j) = primrecSucc (v (subMemSubmodule u m j / subMemSubmodule u m 3)) := fun j => hL31 _ w694113 _
    have hL19: valuationIdentity v u (w899098 m 0) = primrecSucc (v (subMemSubmodule u m 0 / subMemSubmodule u m 1)) := by
      rw [o, ← div_mul_div_cancel₀ (n 1), map_mul, h1, mul_one]
    obtain ⟨a1, a2, a3⟩ := w815438 w573381 ht hE n (w558340 w573381 c) h1 h2 (hL19 ▸ hA v w573381 ⟨t, ht⟩ (w899098 m 0))
    refine ⟨a1, fun y i => ?_, fun y hl => a3 ((hL7 _ (hL5 _ _)).1.symm.trans y) ?_ ?_⟩
    · obtain ⟨j, rfl⟩ := w078474 m i
      fin_cases j
      · exact hL19.symm ▸ a2 y
      · exact .inl ((o 1).trans (by rw [h1, normRightCongrRight]))
      · exact .inl ((o 2).trans (by rw [h2, normRightCongrRight]))
      · exact .inl ((o 3).trans (by rw [div_self (n 3), map_one, normRightCongrRight]))
    · exact w827733 w573381 (fun e => hn.1 (by rw [← w066881, e, map_zero])) (by rw [← (hL7 _ hl).1, w066881, hn.2.1])
    · exact TwoAdicEighthPowers.InvMemClassProdEqMulTheory.injectiveGt hC w573381 (fun e => by simp [e, w802239] at ht)
        (v798554 (E := D) (m := 1) w573381 ht hE (fun e => by simp [e, w802239] at ht) ht).1 h1.le
  · obtain ⟨a, e0, e2⟩ := w594551 h
    have h1: v (u 1 / u 3) = 1 := un _ _ (hL26 u (by simp [a])).1
    have h0 := w316179 _ _ e0
    have h2 := w316179 _ _ e2
    have al: ∀ i, v (u i / u 3) = 1 := fun i => by
      fin_cases i
      exacts [(by rw [← div_mul_div_cancel₀ (s.ne 1), map_mul, h0, h1, mul_one]: v (u 0 / u 3) = 1), h1, h2,
        w316179 3 3 rfl]
    refine ⟨(v675756 hE (w560195 hE h1) (w560195 hE h0) (zero_mem _) (by simpa using w522294 w573381 7) ?_).1,
      fun i => by rw [hL32 3 fun j => (al j).le, al, normRightCongrRight]⟩
    show v _ ≤ 1
    rw [wt, map_mul, map_div₀ v (_^2), map_pow, map_pow, h0, h1, h2]; simp
end
end Arithmetic.FourTermFunctionFields.WronskianRatios
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven Equiv WronskianRatios
theorem w610319: w631531 := by
  intro hY K F _ _ _ _ _ D u s hC hA k
  haveI: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let κ := fun m => algebraMap K F (v458770 k m)
  refine ⟨{2, w284578 D u} ∪ Set.range (fun p: Fin 4 × Fin 4 => u p.1 / u p.2) ∪ ⋃ m, {g | g ∈ WronskianRatios.w344057 D (subMemSubmodule u m) (κ m)},
    ((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_iUnion fun m => List.finite_toSet _), ?_⟩
  rintro B T C L Θ hB hT hN ⟨x0, d0, v0, hL8, z0, w450000⟩
  have hL29: ∀ e, w284578 D u ∈ w193074 C e := fun e => (hT _ _).2 (.inl (.inl (.inr rfl)))
  have hL5: ∀ e i j, u i / u j ∈ w193074 C e := fun e i j => (hT _ _).2 (.inl (.inr ⟨(i, j), rfl⟩))
  have hL1: ∀ e m (j: Fin 6), (WronskianRatios.w344057 D (subMemSubmodule u m) (κ m)).get j ∈ w193074 C e := fun e m j =>
    (hT _ _).2 (.inr (Set.mem_iUnion.2 ⟨m, List.get_mem _ _⟩))
  have hL10: ∀ i, u i ∈ B := fun i => hB (.inl (.inl ⟨i, rfl⟩))
  have dir := C.v680926 s fun g hg => hB (.inl hg)
  obtain ⟨hL2, w736987, w774703, w014808, w208138, -⟩ := (hN x0).1
  have hL18 := fun x => (hN x).1.2.2.2.2.2.1
  have hL3 := fun e: w927134 C => (hN e.1).1.2.2.2.2.2.2 e.2
  have hL16 := fun x => w826661 s (hL18 x).2.1
  have hL0 := fun e => w826661 s (hL3 e).2.1
  have n := fun m => (w018493 s m).1
  obtain ⟨τ, c0, c1⟩ : ∃ τ, (∀ x, (C.S x).finsuppStrictBound 2 = τ) ∧ ∀ e, W C e 2 = τ := by
    have a := w595864 C 2 (fun e => by rw [map_ofNat]; exact (hT _ _).2 (.inl (.inl (.inl rfl)))) x0
    have b := fun e: w927134 C => w044847 (C.S e.1) e.2 2
    simp only [map_ofNat] at a b
    exact ⟨_, a, fun e => (b e).trans (a _)⟩
  have hL15: τ < 1 := c0 x0 ▸ (w957148 (C.S x0)).1
  have hL11: τ ≠ 0 := c0 x0 ▸ (Valuation.ne_zero_iff _).2 two_ne_zero
  have hL37: primrecSucc τ = 0 := c0 x0 ▸ (C.S x0).hPrimrecSuccEqZero 2
  have hL14: ∀ a b c: ℕ, τ^a*Θ^b*L^c ≠ 0 := fun a b c => by simp [hL11, w774703, hL2]
  have w538570: ∀ a b: ℕ, primrecSucc (τ^a*Θ^b) = 0 := fun a b => by
    rw [w295601 (pow_ne_zero _ hL11) (pow_ne_zero _ w774703), w650837 hL11, w650837 w774703, hL37, w014808]; simp
  have hL6: ∀ a b c: ℕ, primrecSucc (τ^a*Θ^b*L^c) = 0 := fun a b c => by
    rw [w295601 (by simp [hL11, w774703]) (pow_ne_zero _ hL2), w650837 hL2, w538570, w736987]; simp
  have cross: ∀ e e', C.Edge e e' → ∀ i j, W C e' (u i) < W C e' (u j) ↔ W C e (u i) < W C e (u j) :=
    fun e e' he i j => by rw [← not_le, ← not_le, w541793 C he (s.ne i) (hL5 e j i)]
  have hL23: ∀ e e', C.Edge e e' → ∀ m, w915899 (W C e') (subMemSubmodule u m) ↔ w915899 (W C e) (subMemSubmodule u m) :=
    fun e e' he m => and_congr (cross e e' he _ _) (cross e e' he _ _)
  have en := fun (e: w927134 C) v (E: PlacePrimrecSuccCondition_2 (C.S e.1) (C.q e.1 e.2) (w193074 C e) e.2 v) =>
    w076362 hY s hC hA (hN e.1).1 E (hT _ _).1 (hL5 e)
  have hL9: ∀ (e: w927134 C) m g, g ∈ w193074 C e → (∀ R: Subalgebra K F, (w802905 D (subMemSubmodule u m)+κ m)^7 ∈ R ∧
      w255345 D (subMemSubmodule u m) (κ m) ∈ R ∧ w284578 D (subMemSubmodule u m) ∈ R ∧ v071449 D (subMemSubmodule u m) (κ m) ∈ R → g ∈ R) →
      (∀ v, PlacePrimrecSuccCondition_2 (C.S e.1) (C.q e.1 e.2) (w193074 C e) e.2 v → v g ≤ 1) → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e g) := by
    intro e m g hg hf he
    rcases C.kinds e.1 e.2 with h | ⟨R, r1, r2⟩ | ⟨v, E⟩
    · exact .inl h
    · exact .inr (r2 g (hf R (v456095 (fun g h => (r2 g h).1) (fun i => r1 _ (hL10 _)) (R.algebraMap_mem _)))).2.2.2
    · exact .inr (((w714754 E.1).1 (he v E)).trans_eq (E.2.2.2.2 g hg).1.symm)
  have w219048: ∀ x d m, w915899 ((C.S x).w d) (subMemSubmodule u m) → (∀ d', w915899 ((C.S x).w d') (subMemSubmodule u m)) ∨
      ∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u := fun x d m h => by
    refine (Classical.em (w915899 (C.S x).finsuppStrictBound (subMemSubmodule u m))).imp (fun a d' => ⟨DualNumberInProof.w101069 _ d' a.1, DualNumberInProof.w101069 _ d' a.2⟩) fun a i => ?_
    obtain ⟨j, rfl⟩ := w078474 m i
    refine ((hL16 x).subMemSubmodule m).all a (((hL16 x).subMemSubmodule m).ex.elim (fun e => le_antisymm (((hL16 x).subMemSubmodule m).le 3) ?_) id) j
    exact e ▸ DualNumberInProof.w758913 _ d h.2.le
  have g1: w802905 D (subMemSubmodule u 2)+κ 2 - (w802905 D (subMemSubmodule u 1)+κ 1) = gam D u := by
    show subringIdentity D (u 2 / u 3)+κ 1 - (subringIdentity D (u 1 / u 0)+κ 1) = _
    rw [gam, w902724 (s.ne 1) (s.ne 0), w902724 (s.ne 0) (s.ne 1)]; ring
  have hL13: ∀ x, (∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u) →
      (C.S x).finsuppStrictBound (1*gam D u^7) ≤ τ^7*Θ^4*L^7 ∧ (C.S x).finsuppStrictBound (1*(-gam D u)^7) ≤ τ^7*Θ^4*L^7 :=
    fun x h => by
      rw [one_mul, one_mul, map_pow, map_pow, Valuation.map_neg, and_self, ← c0 x]
      refine (hN x).2 ?_
      rw [smallerPairValuationRatio, h, h, h, h, max_self, min_self, div_self (h 0 ▸ (Valuation.ne_zero_iff _).2 (s.ne 0))]
  have hL34: W C ⟨x0, d0⟩ (u 0) < maxCoordinateValuation (W C ⟨x0, d0⟩) u := ((hL0 ⟨x0, d0⟩).le 0).lt_of_ne fun e => z0.ne (w312799.2 fun j =>
    (div_le_one₀ (zero_lt_iff.2 (v0.ne_zero_iff.2 (s.ne 0)))).1 (map_div₀ v0 _ _ ▸
      (hL8.2.2.2.2 _ (hL5 ⟨x0, d0⟩ j 0)).2 (w337596 (((hL0 ⟨x0, d0⟩).le j).trans e.ge))))
  obtain ⟨A1, A2, w800264⟩ := (hL0 ⟨x0, d0⟩).small hL34
  have hL20: ¬ w915899 (W C ⟨x0, d0⟩) (subMemSubmodule u 2) := fun h => h.1.not_ge (A1.le.trans A2.ge)
  have I: ∀ e, W C e (if w915899 (W C e) (subMemSubmodule u 2) then (w802905 D (subMemSubmodule u 1)+κ 1)^7 else (w802905 D (subMemSubmodule u 2)+κ 2)^7) ≤
      τ^7*Θ^4*L^7 := by
    refine (w416507 C _ (hL14 _ _ _) (hL6 _ _ _) (fun e => .inr ?_) (fun e e' he => if_congr (hL23 e e' he 2) rfl rfl)
      (fun x d d' h => ?_) fun e => ?_).resolve_right fun h => ?_
    · split_ifs
      exacts [hL1 e 1 2, hL1 e 2 2]
    · by_cases a: w915899 (W C ⟨x, d⟩) (subMemSubmodule u 2) <;> by_cases b: w915899 (W C ⟨x, d'⟩) (subMemSubmodule u 2) <;>
        simp only [a, b, if_true, if_false] at h ⊢
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
      · have := (hL13 x ((w219048 x d 2 a).resolve_left fun y => b (y d'))).1
        rw [← g1] at this
        have := w748425 (C.S x).finsuppStrictBound (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · have := (hL13 x ((w219048 x d' 2 b).resolve_left fun y => a (y d))).2
        rw [← g1, neg_sub] at this
        have := w748425 (C.S x).finsuppStrictBound (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
    · split_ifs with a
      · have := ((hL0 e).subMemSubmodule 2).small (a.1.trans_le ((hL0 e).le 1))
        exact hL9 e 1 _ (hL1 e 1 2) (fun _ h => h.1) fun v E => ((en e v E).1 1 _).1 (this.2.2.trans this.2.1.symm)
      · refine hL9 e 2 _ (hL1 e 2 2) (fun _ h => h.1) fun v E => ((en e v E).1 2 _).1 ?_
        have := (hL0 e).ex.elim (fun y => ((hL0 e).subMemSubmodule 2).all a y 1) id
        exact ((hL0 e).t2.2 this).trans this.symm
    · obtain ⟨h1, h2⟩ := h ⟨x0, d0⟩
      simp only [if_neg hL20] at h1 h2
      have hL35: (w802905 D (subMemSubmodule u 2)+κ 2)^7 ≠ 0 := fun e => by rw [e, map_zero] at h1; exact not_lt_zero' h1
      have hL22 := w827733 hL8.1 hL35 ((hL8.2.2.2.2 _ (hL1 ⟨x0, d0⟩ 2 2)).1.symm.trans h2)
      have y2 := w827733 hL8.1 (div_ne_zero (s.ne 2) (s.ne 3)) ((hL8.2.2.2.2 _ (hL5 ⟨x0, d0⟩ 2 3)).1.symm.trans
        (by rw [w177947 (s.ne 3) (A2.trans w800264.symm), normRightCongrRight]))
      rw [map_div₀, div_eq_one_iff_eq (v0.ne_zero_iff.2 (s.ne 3))] at y2
      have hL28 := w450000 y2
      rw [sub_eq_add_neg, ← map_neg] at hL28
      rw [map_pow] at hL22
      exact (pow_lt_one₀ zero_le' hL28 (by norm_num)).ne hL22
  have U: ∀ x, (∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u) → ∀ m,
      (C.S x).finsuppStrictBound (w802905 D (subMemSubmodule u m)+κ m)^7 ≤ τ^7*Θ^4*L^7 := fun x h => by
    obtain ⟨d⟩ := dir x
    have a := w692547 (C.S x) d (hL6 _ _ _) (I ⟨x, d⟩)
    have b: (C.S x).finsuppStrictBound (1*(w802905 D (subMemSubmodule u 1)+κ 1)^7) ≤ τ^7*Θ^4*L^7 ∧
        (C.S x).finsuppStrictBound (1*(w802905 D (subMemSubmodule u 2)+κ 2)^7) ≤ τ^7*Θ^4*L^7 := by
      split_ifs at a <;> rw [← one_mul (_^7: F)] at a
      · exact ⟨a, by rw [sub_eq_iff_eq_add.1 g1]; exact (w765890 _ _ _ _ 7).trans (max_le (hL13 x h).1 a)⟩
      · refine ⟨?_, a⟩
        rw [show w802905 D (subMemSubmodule u 1)+κ 1 = -gam D u+(w802905 D (subMemSubmodule u 2)+κ 2) by rw [← g1]; ring]
        exact (w765890 _ _ _ _ 7).trans (max_le (hL13 x h).2 a)
    rw [one_mul, one_mul, map_pow, map_pow] at b
    have r: ∀ i j, subringIdentity D (u i / u j)+algebraMap K F k = -(subringIdentity D (u j / u i)+algebraMap K F (-k)) := fun i j => by
      rw [w902724 (s.ne i) (s.ne j), w902724 (s.ne j) (s.ne i), map_neg]; ring
    intro m
    fin_cases m
    exacts [(congrArg (· ^ 7) ((congrArg _ (r 0 1)).trans (Valuation.map_neg _ _))).trans_le b.1, b.1, b.2,
      (congrArg (· ^ 7) ((congrArg _ (r 3 2)).trans (Valuation.map_neg _ _))).trans_le b.2]
  have II: ∀ m e, w915899 (W C e) (subMemSubmodule u m) → W C e (w255345 D (subMemSubmodule u m) (κ m)) ≤ τ^7*Θ^4*L^7 := fun m => by
    rcases w416507 C (fun e => if w915899 (W C e) (subMemSubmodule u m) then w255345 D (subMemSubmodule u m) (κ m) else 0) (hL14 7 4 7) (hL6 _ _ _)
      (fun e => by split_ifs; exacts [.inr (hL1 e m 3), .inl rfl]) (fun e e' he => if_congr (hL23 e e' he m) rfl rfl)
      (fun x d d' h => by
        have a: w915899 ((C.S x).w d) (subMemSubmodule u m) := by_contra fun a => by
          rw [if_neg a, map_zero] at h; exact not_lt_zero' h
        rw [if_pos a] at h ⊢
        rcases w219048 x d m a with y | y
        · rw [if_pos (y d'), sub_self, map_zero]; exact zero_le'.trans_lt h
        · have e: ∀ i, (C.S x).finsuppStrictBound (subMemSubmodule u m i / subMemSubmodule u m 3) = 1 := fun i => w177947 (n m 3) ((y _).trans (y _).symm)
          rw [w255345, map_mul, map_div₀ _ (_*_), map_mul, map_pow, e, e, e, mul_one, div_one, one_mul] at h
          exact absurd h (U x y m).not_gt)
      (fun e => by
        split_ifs with a
        · exact hL9 e m _ (hL1 e m 3) (fun _ h => h.2.1) fun v E => ((en e v E).1 m _).2.1 a
        · exact .inr (by rw [map_zero, w802239])) with h | h
    · exact fun e a => by simpa only [if_pos a] using h e
    have a: ∀ x d, (C.S x).w d (subMemSubmodule u m 2) = maxCoordinateValuation ((C.S x).w d) u ∧ (C.S x).w d (subMemSubmodule u m 3) = maxCoordinateValuation ((C.S x).w d) u :=
      fun x d => (((hL0 ⟨x, d⟩).subMemSubmodule m).small (LT.lt.trans_le (by_contra fun a => by
        have := (h ⟨x, d⟩).1
        rw [if_neg fun y: w915899 _ _ => a y.1, map_zero] at this
        exact not_lt_zero' this) (((hL0 ⟨x, d⟩).subMemSubmodule m).le 3))).2
    obtain ⟨i, j, hm⟩ := s.atTopAlgebraMap
    obtain ⟨i, rfl⟩ := w078474 m i
    obtain ⟨j, rfl⟩ := w078474 m j
    rcases v481252 (n m) ⟨i, j, hm⟩ with y | y | y <;> obtain ⟨x, d, y⟩ := C.full _ (hL10 _) _ (hL10 _) y
    exacts [absurd y (((hL0 ⟨x, d⟩).le _).trans (a x d).1.ge).not_gt,
      absurd y (((hL0 ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt, absurd y (((hL0 ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt]
  have hL36: ∀ m e, W C e (κ m) ≤ L := by
    have hL17: ∀ {g}, W C ⟨x0, d0⟩ g = L → g ≠ 0 := fun h e => hL2 (by rw [← h, e, map_zero])
    have t1 := (c1 ⟨x0, d0⟩).trans_lt hL15
    have a: W C ⟨x0, d0⟩ (subringIdentity D (u 2 / u 3)) ≤ L := by
      by_cases y: W C ⟨x0, d0⟩ (u 1) < W C ⟨x0, d0⟩ (u 0)
      · obtain ⟨-, -, w066881, hL4⟩ := w704313 s (hL3 ⟨x0, d0⟩) (m := 1) y
        exact (w856438 (n 1) (w018493 s 1).2.1 t1 ((hL0 ⟨x0, d0⟩).subMemSubmodule 1) y.le w800264 (hL17 w066881) w208138.le hL4).trans_eq w066881
      · obtain ⟨w066881, -, hL4, -⟩ := hL3 ⟨x0, d0⟩
        rw [show w859662 ((C.S x0).w d0) u = u by
          unfold w859662; rw [if_neg y, if_neg (A2.trans w800264.symm).not_gt]; rfl] at w066881 hL4
        exact (w856438 s.ne (w018493 s 0).2.1 t1 (hL0 ⟨x0, d0⟩) (not_lt.1 y) w800264 (hL17 w066881) w208138.le hL4).trans_eq w066881
    have b := I ⟨x0, d0⟩
    rw [if_neg hL20, map_pow] at b
    have c := (W C ⟨x0, d0⟩).map_sub_le (w178372 (b.trans (drop (mul_comm _ _) (mul_le_one'
      (pow_le_one₀ zero_le' hL15.le) (pow_le_one₀ zero_le' w208138.le))))) a
    rw [show w802905 D (subMemSubmodule u 2)+κ 2 - subringIdentity D (u 2 / u 3) = κ 2 from add_sub_cancel_left _ _] at c
    intro m e
    have f: W C e (κ 2) ≤ L := ((w044847 _ e.2 _).trans ((w595864 C _ (fun e => hL1 e 2 0) x0 e.1).trans
      (w044847 _ d0 _).symm)).trans_le c
    have f' : W C e (algebraMap K F k) ≤ L := by rw [← Valuation.map_neg, ← map_neg]; exact f
    fin_cases m
    exacts [f', f, f, f']
  obtain ⟨f, f1, f2⟩ : ∃ f: w927134 C → F, (∀ e m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1) → f e = v071449 D (subMemSubmodule u m) (κ m)) ∧
      ∀ e, (¬ ∃ m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1)) → f e = w284578 D u :=
    ⟨fun e => if h: ∃ m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1) then v071449 D (subMemSubmodule u h.choose) (κ h.choose) else w284578 D u,
      fun e m h => by
        have y: ∃ m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1) := ⟨m, h⟩
        simp only [dif_pos y, (hL0 e).v584265 y.choose_spec h], fun e h => dif_neg h⟩
  have mid: ∀ x d, (¬ ∃ m, (C.S x).finsuppStrictBound (subMemSubmodule u m 0) < (C.S x).finsuppStrictBound (subMemSubmodule u m 1)) → ∃ a y r, f ⟨x, d⟩ = a*y^4 ∧
      w284578 D u = a*(y+r)^4 ∧ (C.S x).finsuppStrictBound (a*r^4) ≤ τ^12*Θ^2*L^12 := fun x d h => by
    by_cases y: ∃ m, (C.S x).w d (subMemSubmodule u m 0) < (C.S x).w d (subMemSubmodule u m 1)
    swap
    · exact ⟨_, _, 0, f2 ⟨x, d⟩ y, by rw [add_zero]; rfl, by simp⟩
    obtain ⟨m, y⟩ := y
    obtain ⟨e1, e2, w694113⟩ := ((hL0 ⟨x, d⟩).subMemSubmodule m).v383748 y
    obtain ⟨-, -, w066881, hL4⟩ := w704313 s (hL3 ⟨x, d⟩) y
    refine ⟨_, _, w485201 D (subMemSubmodule u m) (κ m), f1 ⟨x, d⟩ m y, by rw [sub_add_cancel]; exact (w018493 s m).2.2.symm, ?_⟩
    rw [← c0 x]
    exact w841343 (n m) (w957148 _).1 ((DualNumberInProof.w758913 _ d y.le).eq_of_not_lt fun a => h ⟨m, a⟩)
      (le_antisymm (DualNumberInProof.w758913 _ d (e2.trans w694113.symm).le) (DualNumberInProof.w758913 _ d (e2.trans w694113.symm).ge)) w774703 w208138.le
      (w016844 _ d w014808 (hL4 (w694113.trans ((hL0 ⟨x, d⟩).subMemSubmodule m).w173738.symm)).1) (w692547 _ d w736987 w066881.le)
      (by rw [c0 x]; exact w692547 _ d (hL6 _ _ _) (II m ⟨x, d⟩ ⟨(y.trans e1).trans_eq w694113.symm, e1.trans_eq w694113.symm⟩))
  have hL25: ∀ e, f e ∈ w193074 C e := fun e => (Classical.em _).elim (fun ⟨m, y⟩ => f1 e m y ▸ hL1 e m 4) fun y => f2 e y ▸ hL29 e
  refine (w416507 C f (hL14 12 2 12) (hL6 _ _ _) (fun e => .inr (hL25 e)) (fun e e' he => ?_) (fun x d d' h => ?_)
    fun e => ?_).symm.imp (fun h x d v E => ?_) fun h x => ?_
  · exact (Classical.em _).elim (fun ⟨m, y⟩ => (f1 e' m ((cross e e' he _ _).2 y)).trans (f1 e m y).symm) fun y =>
      (f2 e' fun ⟨m, a⟩ => y ⟨m, (cross e e' he _ _).1 a⟩).trans (f2 e y).symm
  · by_cases y: ∃ m, (C.S x).finsuppStrictBound (subMemSubmodule u m 0) < (C.S x).finsuppStrictBound (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 ⟨x, d'⟩ m (DualNumberInProof.w101069 _ d' y), ← f1 ⟨x, d⟩ m (DualNumberInProof.w101069 _ d y), sub_self, map_zero]
      exact zero_le'.trans_lt h
    obtain ⟨a, z, r, e1, e2, w694113⟩ := mid x d y
    obtain ⟨a', z', r', w033666, w574061, w727708⟩ := mid x d' y
    have w747348 := w748425 (C.S x).finsuppStrictBound (a := a) (x := z) (y := z+r) (n := 4)
      (by rw [add_sub_cancel_left, ← e1]; exact w694113.trans_lt h)
    rw [← e1, ← e2] at w747348
    have hL30 := Valuation.map_eq_of_sub_lt _ w747348
    have hL27 := w748425 (C.S x).finsuppStrictBound (a := a') (x := z' + r') (y := z') (n := 4)
      (by rw [sub_add_cancel_left, Even.neg_pow (by decide), ← w574061, hL30]; exact w727708.trans_lt h)
    rw [← w033666, ← w574061, hL30] at hL27
    rw [← sub_add_sub_cancel _ (w284578 D u)]
    exact Valuation.map_add_lt _ hL27 w747348
  · by_cases y: ∃ m, W C e (subMemSubmodule u m 0) < W C e (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 e m y]
      exact hL9 e m _ (hL1 e m 4) (fun _ h => h.2.2.2) fun v E => (((en e v E).1 m _).2.2 y).1
    · rw [f2 e y]
      exact hL9 e 0 _ (hL29 e) (fun _ h => (w018493 s 0).2.2 ▸ h.2.2.1) fun v E => ((en e v E).2 y).1
  · by_cases y: ∃ m, (C.S x).w d (subMemSubmodule u m 0) < (C.S x).w d (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      refine (((en ⟨x, d⟩ v E).1 m _).2.2 y).2.1 (f1 ⟨x, d⟩ m y ▸ w827733 E.1 (fun e => ?_)
        ((E.2.2.2.2 _ (hL25 ⟨x, d⟩)).1.symm.trans (h ⟨x, d⟩).2))
      have := (h ⟨x, d⟩).1
      rw [e, map_zero] at this
      exact not_lt_zero' this
    · exact fun i => .inl (((en ⟨x, d⟩ v E).2 y).2 i)
  have st: ∀ d m, (C.S x).w d (subMemSubmodule u m 0) < (C.S x).w d (subMemSubmodule u m 1) → w574720 D ((C.S x).w d) (subMemSubmodule u m) ≤ τ^4*Θ^2 :=
    fun d m y => by
      obtain ⟨-, -, w066881, hL4⟩ := w704313 s (hL3 ⟨x, d⟩) y
      rw [← c1 ⟨x, d⟩]
      exact w430473 (n m) ((w957148 _).2 d) ((hL0 ⟨x, d⟩).subMemSubmodule m) y hL2 w066881 w208138.le hL4 (hL36 m ⟨x, d⟩)
        (by rw [c1 ⟨x, d⟩, ← f1 ⟨x, d⟩ m y]; exact h ⟨x, d⟩)
  have hL21: ∀ w δ, One D w δ u L Θ → (¬ ∃ m, w (subMemSubmodule u m 0) < w (subMemSubmodule u m 1)) → w (w284578 D u) ≤ τ^12*Θ^2*L^12 →
      w476996 D w u ≤ τ^4*Θ^2 := fun w δ o y b => by
    obtain ⟨a, e0, e2⟩ := w594551 y
    have l := o.1
    rw [a] at l
    have e := w774054 (w := w) s.ne fun e => hL2 (by rw [← l, e, map_zero])
    rw [if_neg e0.not_lt, l] at e
    rw [w476996, if_pos e2, a]
    exact (equivEqZero (pow_ne_zero 12 hL2) (e.trans_le b)).trans
      (mul_le_mul' (pow_le_pow_of_le_one zero_le' hL15.le (by norm_num)) le_rfl)
  refine ⟨⟨?_, fun d => ?_⟩, fun d => (C.kinds x d).imp_right fun hL12 b hb w648305 => ?_⟩
  · obtain ⟨d⟩ := dir x
    rw [c0 x]
    by_cases y: ∃ m, (C.S x).finsuppStrictBound (subMemSubmodule u m 0) < (C.S x).finsuppStrictBound (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      have a := st d m (DualNumberInProof.w101069 _ d y)
      rw [w574720, if_pos (DualNumberInProof.w101069 _ d y)] at a
      rw [(w704313 s (hL18 x) y).2.1, w574720, if_pos y]
      exact w692547 _ d (w538570 _ _) a
    · obtain ⟨a, z, r, e1, e2, w694113⟩ := mid x d y
      exact hL21 _ _ (hL18 x) y (e2 ▸ (w765890 _ _ _ _ 4).trans (max_le (e1 ▸ w692547 _ d (hL6 _ _ _) (h ⟨x, d⟩)) w694113))
  · rw [c0 x]
    by_cases y: ∃ m, (C.S x).w d (subMemSubmodule u m 0) < (C.S x).w d (subMemSubmodule u m 1)
    · obtain ⟨m, y⟩ := y
      rw [(w704313 s (hL3 ⟨x, d⟩) y).2.1]
      exact st d m y
    · exact hL21 _ _ (hL3 ⟨x, d⟩) y (f2 ⟨x, d⟩ y ▸ h ⟨x, d⟩)
  obtain ⟨m, y, rfl⟩ := (hL0 ⟨x, d⟩).v037707 hb fun e => by
    by_cases hL24: b 1 = 0
    · simp [hL24, w802239] at w648305
    · rw [w177947 hL24 e, normRightCongrRight] at w648305; omega
  rcases hL12 with hL12 | ⟨v, E⟩
  · rw [w752792 (n m 0) (n m 1), w415002 hL12 (a := subMemSubmodule u m 0) (hL10 _), w415002 hL12 (a := subMemSubmodule u m 1) (hL10 _)] at w648305
    omega
  have a := (((en ⟨x, d⟩ v E).1 m (v458770 k m)).2.2 y).2.2 w648305 (hL1 ⟨x, d⟩ m 1)
  have b: (C.S x).w d (WronskianRatios.w065886 D (subMemSubmodule u m) 1 - w485201 D (subMemSubmodule u m) (κ m)) = (C.S x).w d (w214124 D (subMemSubmodule u m)) := by
    by_cases e: WronskianRatios.w065886 D (subMemSubmodule u m) 1 - w485201 D (subMemSubmodule u m) (κ m) - w214124 D (subMemSubmodule u m) = 0
    · rw [sub_eq_zero.1 e]
    refine Valuation.map_eq_of_sub_lt _ (not_le.1 fun c => a.not_ge ?_)
    have: v (_ / _) ≤ 1 := (E.2.2.2.2 _ (hL1 ⟨x, d⟩ m 5)).2 (w337596 c)
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 e))] at this
  obtain ⟨-, e2, w694113⟩ := ((hL0 ⟨x, d⟩).subMemSubmodule m).v383748 y
  have w066881 := (w704313 s (hL3 ⟨x, d⟩) y).2.2.1
  have hL17: lam D (subMemSubmodule u m) ≠ 0 := fun e => hL2 (by rw [← w066881, e, map_zero])
  have c := h ⟨x, d⟩
  have n1 := n m 1
  have w570428 := n m 2
  have hL33 := n m 3
  rw [f1 ⟨x, d⟩ m y, v071449, map_mul, map_pow, b, ← map_pow, ← map_mul, show wt (subMemSubmodule u m)*w214124 D (subMemSubmodule u m)^4 =
    subMemSubmodule u m 0*subMemSubmodule u m 1*(w563421 D (subMemSubmodule u m)^2 / 8)^4 / subMemSubmodule u m 3^2*lam D (subMemSubmodule u m)^12 /
      (7^4*(subMemSubmodule u m 2 / subMemSubmodule u m 3)^3) by rw [wt, w214124, w563421, w802905]; field_simp; ring, map_div₀ _ (_*_^12),
    map_mul, map_mul, map_pow, map_pow, map_pow, w066881, (w372568 ((w957148 _).2 d)).1, w177947 hL33 (e2.trans w694113.symm),
    one_pow, one_pow, mul_one, div_one] at c
  rw [show (8: F) = 2^3 by norm_num] at c ⊢
  rw [map_pow (C.S x).finsuppStrictBound, c0 x, ← pow_mul]
  exact equivEqZero (pow_ne_zero 12 hL2) c
end Arithmetic.FourTermFunctionFields
end
end
