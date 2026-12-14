import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart4
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Zeta
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.RealLattice

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.Siegel
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Siegel's nonvanishing (`L(1, ξ) ≠ 0`) and Estermann-Siegel lower bound
`‖L(1, ξ)‖ ≥ c * N(d)^{-ε}` for all primitive sign-twisted real ray characters
`RealRay7 = (d, χ, e)` of `K7 = ℚ(ζ_7)^+`.

Because all 8 unit signatures exist in `K7`, every nontrivial quadratic Hecke character
`(d, χ, e)` automatically satisfies `χ ≠ 1`, so `analytic_ideal_character_real` applies! -/

open NumberField Complex Real MeasureTheory Filter Topology CMGold
open scoped Classical

noncomputable section

namespace Shanks7

/-- Every sign-twisted quadratic character on `K7` with `χ = 1` must also have trivial sign `e = 0`,
because all 8 sign signatures are realized by units in `(𝓞 K7)ˣ`. -/
lemma eq_false_of_unit_sgnChar {e : InfinitePlace K7 → Bool}
    (hu : ∀ u : (𝓞 K7)ˣ, sgnChar e (emb (u : 𝓞 K7)) = 1) :
    ∀ v : InfinitePlace K7, e v = false := by
  intro v
  obtain ⟨u, hsign⟩ := exists_unit_with_signs (fun w => decide (w = v))
  have h1 := hu u
  rw [← ofRealArch_embR', sgnChar_ofRealArch e (embR'_ne_zero u.ne_zero)] at h1
  have hprod : (∏ w : InfinitePlace K7, if e w && signOfR (embR' (u : 𝓞 K7)) w then (-1 : ℂ) else 1) =
      if e v then (-1 : ℂ) else 1 := by
    rw [Finset.prod_eq_single v]
    · have hsv : signOfR (embR' (u : 𝓞 K7)) v = true := by
        simp only [signOfR, decide_eq_true_eq]
        exact (hsign v).mpr (by simp)
      simp [hsv]
    · intro w _ hw
      have hsw : signOfR (embR' (u : 𝓞 K7)) w = false := by
        simp only [signOfR, decide_eq_false_iff_not]
        intro hlt
        have heq := (hsign w).mp hlt
        simp [hw] at heq
      simp [hsw]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  rw [hprod] at h1
  cases hev : e v
  · rfl
  · simp [hev] at h1; norm_num at h1

/-- A nontrivial real (quadratic) ray character on `K7`, allowing a sign character `e`.
Because all 8 unit signatures exist in `K7`, `χ ≠ 1` always holds. -/
structure RealRay7 where
  d : 𝓞 K7
  hd : d ≠ 0
  χ : QChar d
  nonprincipal : χ ≠ 1
  quadratic : χ ^ 2 = 1
  e : InfinitePlace K7 → Bool
  units : ∀ u : (𝓞 K7)ˣ, qCharEval χ (u : 𝓞 K7) * sgnChar e (emb (u : 𝓞 K7)) = 1

namespace RealRay7

def size (r : RealRay7) : ℝ := nrm r.d

lemma one_le_size (r : RealRay7) : 1 ≤ r.size := by
  have h : 1 ≤ nrm r.d := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp r.hd)
  unfold size
  exact_mod_cast h

lemma size_pos (r : RealRay7) : 0 < r.size := lt_of_lt_of_le zero_lt_one r.one_le_size

def Primitive (r : RealRay7) : Prop := qStandard r.d ∧ qIsPrimitive r.χ

lemma eval_associated (r : RealRay7) {z w : 𝓞 K7} (hz : z ≠ 0) (h : Associated z w) :
    qCharEval r.χ z * sgnChar r.e (emb z) = qCharEval r.χ w * sgnChar r.e (emb w) := by
  obtain ⟨u, rfl⟩ := h
  rw [qCharEval_mul, emb_mul, sgnChar_mul r.e (emb_ne_zero hz) (emb_ne_zero u.ne_zero)]
  calc qCharEval r.χ z * sgnChar r.e (emb z)
      = (qCharEval r.χ z * sgnChar r.e (emb z)) *
          (qCharEval r.χ (u : 𝓞 K7) * sgnChar r.e (emb (u : 𝓞 K7))) := by rw [r.units u, mul_one]
    _ = qCharEval r.χ z * qCharEval r.χ (u : 𝓞 K7) *
          (sgnChar r.e (emb z) * sgnChar r.e (emb (u : 𝓞 K7))) := by ring

/-- The ideal character induced by `RealRay7`. -/
def ξ (r : RealRay7) : Ideal (𝓞 K7) →*₀ ℂ where
  toFun I := if I = 0 then 0 else qCharEval r.χ (gen I) * sgnChar r.e (emb (gen I))
  map_zero' := by simp
  map_one' := by
    rw [ite_eq_right one_ne_zero]
    have h1 : gen (1 : Ideal (𝓞 K7)) ≠ 0 := gen_ne_zero one_ne_zero
    have ha : Associated (gen (1 : Ideal (𝓞 K7))) 1 := by
      apply Ideal.span_singleton_eq_span_singleton.mp
      change spanI (gen (1 : Ideal (𝓞 K7))) = Ideal.span {(1 : 𝓞 K7)}
      rw [spanI_gen]; simp
    rw [r.eval_associated h1 ha, qCharEval_one, emb_one]
    have hs1 : sgnChar r.e 1 = 1 := by
      simp [sgnChar, unitPhase, circleE_zero]
    rw [hs1, mul_one]
  map_mul' I J := by
    by_cases hi : I = 0
    · simp [hi]
    by_cases hj : J = 0
    · simp [hj]
    rw [ite_eq_right (mul_ne_zero hi hj), ite_eq_right hi, ite_eq_right hj]
    have ha : Associated (gen (I * J)) (gen I * gen J) := by
      apply Ideal.span_singleton_eq_span_singleton.mp
      change spanI (gen (I * J)) = spanI (gen I * gen J)
      rw [spanI_gen, spanI_mul, spanI_gen, spanI_gen]
    rw [r.eval_associated (gen_ne_zero (mul_ne_zero hi hj)) ha, qCharEval_mul, emb_mul,
      sgnChar_mul r.e (emb_ne_zero (gen_ne_zero hi)) (emb_ne_zero (gen_ne_zero hj))]
    ring

lemma eval (r : RealRay7) (z : 𝓞 K7) (hz : z ≠ 0) :
    r.ξ (spanI z) = qCharEval r.χ z * sgnChar r.e (emb z) := by
  change (if spanI z = 0 then 0 else _) = _
  rw [ite_eq_right (mt spanI_eq_zero.mp hz),
    r.eval_associated (gen_ne_zero (mt spanI_eq_zero.mp hz)) (gen_span z)]

lemma norm_le_one (r : RealRay7) (I : Ideal (𝓞 K7)) : ‖r.ξ I‖ ≤ 1 := by
  by_cases hI : I = 0
  · rw [hI, map_zero]; simp only [norm_zero, zero_le_one]
  rw [← spanI_gen I, r.eval _ (gen_ne_zero hI), norm_mul, sgnChar_norm, mul_one]
  exact norm_qCharEval_le_one r.hd r.χ _

lemma values (r : RealRay7) (I : Ideal (𝓞 K7)) :
    r.ξ I = 0 ∨ r.ξ I = 1 ∨ r.ξ I = -1 := by
  by_cases hI : I = 0
  · exact Or.inl (by rw [hI, map_zero])
  rw [← spanI_gen I, r.eval _ (gen_ne_zero hI)]
  have h1 := MulChar.isQuadratic_iff_sq_eq_one.mpr r.quadratic (qModMk r.d (gen I))
  have h2 := sgnChar_emb_values r.e (gen_ne_zero hI)
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [qCharEval, h1, h2]

lemma dirBound (r : RealRay7) {δ C : ℝ} {M : ℕ} (hray : RayBoundR K7 δ C M) :
    DirBound r.ξ δ (C * r.size ^ M) :=
  hray r.hd r.nonprincipal r.e r.ξ r.eval

lemma size_pow (r : RealRay7) {C : ℝ} {M : ℕ} (hC : 1 ≤ C) : 1 ≤ C * r.size ^ M :=
  one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ r.one_le_size)

private lemma eval_prod7 {d e : 𝓞 K7} (χ : QChar d) (ψ : QChar e) (z : 𝓞 K7) :
    qCharEval (qChangeLevel (dvd_mul_right d e) χ * qChangeLevel (dvd_mul_left e d) ψ) z =
      qCharEval χ z * qCharEval ψ z := by
  by_cases hcop : IsCoprime z (d * e)
  · change (_ * _ : QChar (d * e)) (qModMk _ z) = _
    rw [MulChar.mul_apply]
    change qCharEval (qChangeLevel (dvd_mul_right d e) χ) z *
      qCharEval (qChangeLevel (dvd_mul_left e d) ψ) z = _
    rw [qChangeLevel_eval_of_isCoprime _ _ hcop, qChangeLevel_eval_of_isCoprime _ _ hcop]
  · rw [qCharEval_eq_zero_of_not_isCoprime _ hcop]
    by_cases hd : IsCoprime z d
    · have he : ¬ IsCoprime z e := fun he => hcop (hd.mul_right he)
      rw [qCharEval_eq_zero_of_not_isCoprime ψ he, mul_zero]
    · rw [qCharEval_eq_zero_of_not_isCoprime χ hd, zero_mul]

private lemma lift_sq7 {d e : 𝓞 K7} (h : d ∣ e) {χ : QChar d} (hsq : χ ^ 2 = 1) :
    qChangeLevel h χ ^ 2 = 1 := by
  rw [sq, ← qChangeLevel_mul, ← sq, hsq, qChangeLevel_one]

private lemma sgnChar_xor_emb (e₁ e₂ : InfinitePlace K7 → Bool) {z : 𝓞 K7} (hz : z ≠ 0) :
    sgnChar (fun v => xor (e₁ v) (e₂ v)) (emb z) =
      sgnChar e₁ (emb z) * sgnChar e₂ (emb z) := by
  rw [← ofRealArch_embR', sgnChar_ofRealArch _ (embR'_ne_zero hz),
    sgnChar_ofRealArch _ (embR'_ne_zero hz), sgnChar_ofRealArch _ (embR'_ne_zero hz),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases e₁ v <;> cases e₂ v <;> cases signOfR (embR' z) v <;> norm_num

def prod {r s : RealRay7} (hr : r.Primitive) (hs : s.Primitive)
    (h : r.size < s.size) : RealRay7 where
  d := r.d * s.d
  hd := mul_ne_zero r.hd s.hd
  χ := qChangeLevel (dvd_mul_right r.d s.d) r.χ * qChangeLevel (dvd_mul_left s.d r.d) s.χ
  nonprincipal := qProdChar_ne_one hr.2 hs.2 (by
    intro ha
    have he := hr.1.eq_of_associated hs.1 ha
    exact h.ne (by rw [size, size, he]))
  quadratic := by
    rw [mul_pow, lift_sq7 _ r.quadratic, lift_sq7 _ s.quadratic, one_mul]
  e := fun v => xor (r.e v) (s.e v)
  units u := by
    rw [eval_prod7, sgnChar_xor_emb r.e s.e u.ne_zero]
    calc qCharEval r.χ (u : 𝓞 K7) * qCharEval s.χ (u : 𝓞 K7) *
          (sgnChar r.e (emb (u : 𝓞 K7)) * sgnChar s.e (emb (u : 𝓞 K7)))
        = (qCharEval r.χ (u : 𝓞 K7) * sgnChar r.e (emb (u : 𝓞 K7))) *
          (qCharEval s.χ (u : 𝓞 K7) * sgnChar s.e (emb (u : 𝓞 K7))) := by ring
      _ = 1 := by rw [r.units, s.units, one_mul]

lemma size_prod {r s : RealRay7} (hr : r.Primitive) (hs : s.Primitive)
    (h : r.size < s.size) : (prod hr hs h).size = r.size * s.size := by
  change (nrm (r.d * s.d) : ℝ) = _
  rw [nrm_mul, Nat.cast_mul]; rfl

lemma eval_prod_ideal {r s : RealRay7} (hr : r.Primitive) (hs : s.Primitive)
    (h : r.size < s.size) (I : Ideal (𝓞 K7)) :
    (prod hr hs h).ξ I = r.ξ I * s.ξ I := by
  by_cases hI : I = 0
  · rw [hI, map_zero, map_zero, zero_mul]
  rw [← spanI_gen I, eval _ _ (gen_ne_zero hI), eval _ _ (gen_ne_zero hI),
    eval _ _ (gen_ne_zero hI)]
  dsimp only [prod]
  rw [eval_prod7, sgnChar_xor_emb r.e s.e (gen_ne_zero hI)]
  ring

lemma finite_primitive (N : ℕ) : {r : RealRay7 | r.Primitive ∧ nrm r.d ≤ N}.Finite := by
  let S := {d : 𝓞 K7 | qStandard d ∧ nrm d ≤ N}
  let _ : Fintype S := (qStandard_finite K7 N).fintype
  let _ : ∀ d : S, Fintype (QChar d.1) := fun d => fintypeQChar d.2.1.1
  let f : {r : RealRay7 | r.Primitive ∧ nrm r.d ≤ N} →
      (Σ d : S, QChar d.1) × (InfinitePlace K7 → Bool) :=
    fun r => (⟨⟨r.1.d, r.2.1.1, r.2.2⟩, r.1.χ⟩, r.1.e)
  refine Finite.of_injective f ?_
  rintro ⟨⟨d, hd, χ, hχ, hχs, e, hχu⟩, hx⟩ ⟨⟨d', hd', ψ, hψ, hψs, e', hψu⟩, hy⟩ heq
  have he1 := congrArg Prod.fst heq
  have he2 : e = e' := congrArg Prod.snd heq
  have hde : d = d' := congrArg (fun a => a.1.1) he1
  subst d'; subst e'
  have hχψ : χ = ψ := eq_of_heq (Sigma.mk.inj he1).2
  subst ψ
  rfl

/-- Build a `RealRay7` from `(d, χ, e)` satisfying `χ^2 = 1` and `(χ ≠ 1 ∨ e ≠ 0)`.
The unit signature theorem in `K7` automatically rules out `χ = 1`! -/
lemma of_eval {d : 𝓞 K7} (hd : d ≠ 0) (χ : QChar d) (hsq : χ ^ 2 = 1)
    (e : InfinitePlace K7 → Bool) (hnt : χ ≠ 1 ∨ e ≠ fun _ => false)
    {ξ : Ideal (𝓞 K7) →*₀ ℂ}
    (heval : ∀ z : 𝓞 K7, z ≠ 0 → ξ (spanI z) = qCharEval χ z * sgnChar e (emb z)) :
    ∃ r : RealRay7, r.size = nrm d ∧ r.ξ = ξ := by
  have hu : ∀ u : (𝓞 K7)ˣ, qCharEval χ (u : 𝓞 K7) * sgnChar e (emb (u : 𝓞 K7)) = 1 := by
    intro u
    have hs : spanI (u : 𝓞 K7) = 1 := by
      rw [Ideal.one_eq_top]; exact Ideal.span_singleton_eq_top.mpr u.isUnit
    rw [← heval _ u.ne_zero, hs, map_one]
  have hχ : χ ≠ 1 := by
    rcases hnt with h | he
    · exact h
    · intro h1
      subst h1
      have hsu : ∀ u : (𝓞 K7)ˣ, sgnChar e (emb (u : 𝓞 K7)) = 1 := by
        intro u
        have h := hu u
        rwa [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d u), one_mul] at h
      exact he (funext (eq_false_of_unit_sgnChar hsu))
  let r : RealRay7 := ⟨d, hd, χ, hχ, hsq, e, hu⟩
  refine ⟨r, rfl, ?_⟩
  ext I
  by_cases hI : I = 0
  · rw [hI, map_zero, map_zero]
  rw [← spanI_gen I, r.eval _ (gen_ne_zero hI), heval _ (gen_ne_zero hI)]

def primitive (r : RealRay7) : RealRay7 where
  d := qConductor r.hd r.χ
  hd := qConductor_ne_zero r.hd r.χ
  χ := qPrimitiveChar r.hd r.χ
  nonprincipal := qPrimitiveChar_ne_one r.hd r.nonprincipal
  quadratic := by
    apply qChangeLevel_injective r.hd (qConductor_dvd r.hd r.χ)
    rw [sq, qChangeLevel_mul, ← eq_qChangeLevel_qPrimitiveChar, ← sq, r.quadratic, qChangeLevel_one]
  e := r.e
  units u := by
    rw [← qPrimitiveChar_eval_of_isCoprime r.hd r.χ (qIsCoprime_unit r.d u)]
    exact r.units u

lemma primitive_isPrimitive (r : RealRay7) : r.primitive.Primitive :=
  ⟨qConductor_standard r.hd r.χ, qPrimitiveChar_isPrimitive r.hd r.χ⟩

lemma size_primitive_le (r : RealRay7) : r.primitive.size ≤ r.size := by
  change (nrm (qConductor r.hd r.χ) : ℝ) ≤ (nrm r.d : ℝ)
  exact_mod_cast qConductor_nrm_le r.hd r.χ

lemma eq_primitive (r : RealRay7) (I : Ideal (𝓞 K7)) (h : IsCoprime I (spanI r.d)) :
    r.ξ I = r.primitive.ξ I := by
  by_cases hI : I = 0
  · rw [hI, map_zero, map_zero]
  rw [← spanI_gen I] at h ⊢
  rw [eval _ _ (gen_ne_zero hI), eval _ _ (gen_ne_zero hI)]
  congr 1
  exact qPrimitiveChar_eval_of_isCoprime r.hd r.χ ((Ideal.isCoprime_span_singleton_iff _ _).mp h)

lemma im_zero (r : RealRay7) (I : Ideal (𝓞 K7)) : (r.ξ I).im = 0 := by
  rcases r.values I with h | h | h <;> simp only [h, Complex.zero_im, Complex.one_im,
    Complex.neg_im, neg_zero]

lemma local_nonneg (r : RealRay7) (I : Ideal (𝓞 K7)) :
    0 ≤ (1 + r.ξ I).re ∧ (1 + r.ξ I).im = 0 := by
  rcases r.values I with h | h | h <;> simp [h]

private lemma tendsto_real_right_one7 :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
  simpa using (Complex.continuous_ofReal.continuousWithinAt
    (x := (1 : ℝ)) (s := Set.Ioi 1)).tendsto

private lemma unbounded_zeta_product7 {A : ℂ → ℂ} (hA : ContinuousAt A 1) (hA1 : A 1 ≠ 0)
    {M : ℝ} (hb : ∀ s : ℂ, 1 < s.re → ‖riemannZeta s * A s‖ ≤ M) : False := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_real_right_one7, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => (show 1 < x from hx).ne' (Complex.ofReal_eq_one.mp h)
  have h₁ := ((riemannZeta_residue_one.comp ht).mul (hA.tendsto.comp tendsto_real_right_one7)).norm
  have h₂ := (tendsto_real_right_one7.sub_const (1 : ℂ)).norm.mul_const M
  have h : ‖(1 : ℂ) * A 1‖ ≤ ‖(1 : ℂ) - 1‖ * M := by
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change ‖((x : ℂ) - 1) * riemannZeta x * A x‖ ≤ ‖(x : ℂ) - 1‖ * M
    rw [mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)
  rw [one_mul, sub_self, norm_zero, zero_mul] at h
  exact (norm_pos_iff.mpr hA1).not_ge h

/-- Nonvanishing at `s = 1` for every `RealRay7` via Landau's theorem. -/
theorem qLFunction_ne_zero_at_one (r : RealRay7) (hF1 : ContinuousAt (qLFunction r.ξ) 1) :
    qLFunction r.ξ 1 ≠ 0 := by
  intro hzero
  obtain ⟨Lext, hdiff, he⟩ := analytic_ideal_character_real r.hd r.nonprincipal r.e r.eval
  have hc : ContinuousAt Lext 1 :=
    (hdiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num))).continuousAt
  have hL1 : Lext 1 = 0 := by
    refine Eq.trans ?_ hzero
    refine tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp tendsto_real_right_one7)
      (hF1.tendsto.comp tendsto_real_right_one7) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    exact (he x hx').trans (qLFunction_eq_LSeries r.norm_le_one hx').symm
  let P : ℂ → ℂ := fun s => shanksFactor s * Lext s
  have hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re} := shanksFactor_differentiable.differentiableOn.mul hdiff
  have hP1 : P 1 = 0 := by rw [show P 1 = shanksFactor 1 * Lext 1 from rfl, hL1, mul_zero]
  have hreg := OAI.LargePrimeGaps.regularizedZetaProduct_differentiableOn hP
  have hzeta : ∀ s : ℂ, 1 < s.re → LSeries (qDirCoeff (idealOne K7)) s = riemannZeta s * shanksFactor s := by
    intro s hs
    rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_shanksZeta hs]; rfl
  have hprod : ∀ s : ℂ, 1 < s.re → OAI.LargePrimeGaps.regularizedZetaProduct P s =
      LSeries (qDirCoeff (idealOne K7)) s * LSeries (qDirCoeff r.ξ) s := by
    intro s hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [OAI.LargePrimeGaps.regularizedZetaProduct_eq (zero_lt_one.trans hs) hs1,
      hP1, zero_div, sub_zero, hzeta s hs, ← he s hs, mul_assoc]
  obtain ⟨M, hM⟩ := landau_ideal_bound r.norm_le_one r.values hreg hprod
  refine unbounded_zeta_product7 shanksFactor_differentiable.continuous.continuousAt
    (shanksFactor_ne_zero_of_one_le_re (by norm_num)) (M := M) ?_
  intro s hs
  rw [← hzeta s hs]
  exact hM s hs

lemma im_zero_L {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) (r : RealRay7) {x : ℝ} (hx : 1 - δ < x) :
    (qLFunction r.ξ (x : ℂ)).im = 0 := by
  have hi := qTail_integrable hδ hδ' (r.size_pow hC) (r.dirBound hray) zero_lt_one
    (s := (x : ℂ)) (by simpa using hx)
  have htail_im : (qTail r.ξ 1 (x : ℂ)).im = 0 := by
    unfold qTail
    change RCLike.im (∫ t in Set.Ioi (1 : ℝ), qDirSum r.ξ ⌊t⌋₊ * (t : ℂ) ^ (-((x : ℂ) + 1))) = 0
    rw [← integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t : ℂ) ^ (-((x : ℂ) + 1))).im = 0 := by
      rw [show -((x : ℂ) + 1) = ((-(x + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (zero_lt_one.trans ht).le, Complex.ofReal_im]
    have hs_im : (qDirSum r.ξ ⌊t⌋₊).im = 0 := by
      unfold qDirSum; rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun I _ => r.im_zero I
    change (qDirSum r.ξ ⌊t⌋₊ * (t : ℂ) ^ (-((x : ℂ) + 1))).im = 0
    rw [Complex.mul_im, hp, hs_im, mul_zero, zero_mul, add_zero]
  unfold qLFunction
  simp [Complex.mul_im, htail_im]

private def logs7 (f : Ideal (𝓞 K7) → ℂ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else
    (∑ I ∈ idealLayer K7 n, (vm I : ℂ) * f I) / (Real.log (n : ℝ) : ℂ)

private lemma logs7_add (f g : Ideal (𝓞 K7) → ℂ) :
    logs7 (f + g) = logs7 f + logs7 g := by
  funext n
  simp only [logs7, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  split <;> simp

private lemma logs7_nonneg {f : Ideal (𝓞 K7) → ℂ}
    (hf : ∀ I, I ≠ 0 → 0 ≤ (f I).re ∧ (f I).im = 0) (n : ℕ) :
    0 ≤ (logs7 f n).re ∧ (logs7 f n).im = 0 := by
  unfold logs7
  split
  · simp
  rename_i hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun I hI => ?_), ?_⟩
  · rw [Complex.re_ofReal_mul]
    exact mul_nonneg (vm_nonneg I) (hf I (mem_idealLayer.mp hI).1).1
  · rw [Finset.sum_eq_zero, mul_zero]
    intro I hI
    rw [Complex.im_ofReal_mul, (hf I (mem_idealLayer.mp hI).1).2, mul_zero]

private lemma logs_nonneg_single7 (r : RealRay7) (n : ℕ) :
    let b := qLogCoeff (idealOne K7) + qLogCoeff r.ξ
    0 ≤ (b n).re ∧ (b n).im = 0 := by
  change 0 ≤ ((logs7 (idealOne K7) + logs7 r.ξ) n).re ∧
    ((logs7 (idealOne K7) + logs7 r.ξ) n).im = 0
  rw [← logs7_add]
  apply logs7_nonneg
  intro I hI
  rw [Pi.add_apply, idealOne_apply hI]
  exact r.local_nonneg _

private lemma logs_nonneg_prod7 {r s : RealRay7} (hr : r.Primitive) (hs : s.Primitive)
    (h : r.size < s.size) (n : ℕ) :
    let b := qLogCoeff (idealOne K7) + qLogCoeff r.ξ + qLogCoeff s.ξ +
      qLogCoeff (prod hr hs h).ξ
    0 ≤ (b n).re ∧ (b n).im = 0 := by
  change 0 ≤ ((logs7 (idealOne K7) + logs7 r.ξ + logs7 s.ξ + logs7 (prod hr hs h).ξ) n).re ∧
    ((logs7 (idealOne K7) + logs7 r.ξ + logs7 s.ξ + logs7 (prod hr hs h).ξ) n).im = 0
  rw [← logs7_add, ← logs7_add, ← logs7_add]
  apply logs7_nonneg
  intro I hI
  simp only [Pi.add_apply, idealOne_apply hI, eval_prod_ideal]
  have ha := r.local_nonneg I
  have hb := s.local_nonneg I
  rw [show 1 + r.ξ I + s.ξ I + r.ξ I * s.ξ I = (1 + r.ξ I) * (1 + s.ξ I) by ring,
    Complex.mul_re, Complex.mul_im, ha.2, hb.2, zero_mul, mul_zero, zero_mul, sub_zero, add_zero]
  exact ⟨mul_nonneg ha.1 hb.1, rfl⟩

lemma re_pos (r : RealRay7) {x : ℝ} (hx : 1 < x) :
    0 < (qLFunction r.ξ (x : ℂ)).re := by
  rw [qLFunction_eq_LSeries r.norm_le_one (by simpa using hx),
    LSeries_qDirCoeff_eq_exp_qLogCoeff r.norm_le_one (by simpa using hx)]
  have him : (LSeries (qLogCoeff r.ξ) (x : ℂ)).im = 0 := by
    have hs := LSeriesSummable_qLogCoeff r.norm_le_one (s := (x : ℂ)) (by simpa using hx)
    rw [LSeries, Complex.im_tsum hs]
    have hzero : ∀ n : ℕ, (LSeries.term (qLogCoeff r.ξ) (x : ℂ) n).im = 0 := by
      intro n
      by_cases hn1 : n ≤ 1
      · interval_cases n <;> simp [LSeries.term, qLogCoeff]
      have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      simp only [LSeries.term_of_ne_zero hn0, qLogCoeff, ite_eq_right hn1]
      have hcoeff_im : (qPrimeCoeff r.ξ n).im = 0 := by
        unfold qPrimeCoeff; rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [Complex.mul_im, Complex.ofReal_im, zero_mul, r.im_zero z, mul_zero, add_zero]
      have hpow : (n : ℂ) ^ (x : ℂ) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
      have hreal : qPrimeCoeff r.ξ n = ((qPrimeCoeff r.ξ n).re : ℂ) :=
        Complex.ext rfl (by simp [hcoeff_im])
      rw [hreal, hpow, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_im]
    simp_rw [hzero]; simp
  rw [Complex.exp_re, him, Real.cos_zero, mul_one]
  exact Real.exp_pos _

private lemma small_disk7 {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBoundR K7 δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ T τ : ℝ, 0 < T ∧ 0 < τ ∧ τ ≤ 1 / 16 ∧ 8 * τ ≤ δ ∧
      ∀ r : RealRay7, ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
        ‖qLFunction r.ξ s‖ ≤ T * r.size ^ ε := by
  let b := ε / ((M : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1 := by
    unfold b; rw [div_le_iff₀ (by positivity)]
    linarith only [hε', Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨S, η, hS, hη, hsp⟩ := qLFunction_norm_small_power K7 hδ hδ' hb hb1
  let τ := min (δ / 8) (η / 4)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτδ : 8 * τ ≤ δ := by linarith only [show τ ≤ δ / 8 from min_le_left _ _]
  have hτη : 4 * τ ≤ η := by linarith only [show τ ≤ η / 4 from min_le_right _ _]
  have hτ1 : τ ≤ 1 / 16 := by linarith only [hτδ, hδ']
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨S * (C * 6) ^ b, τ, by positivity, hτ, hτ1, hτδ, ?_⟩
  intro r s hs
  have hdist : ‖s - 2‖ ≤ 1 + 4 * τ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hre : 1 - η ≤ s.re := by
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev, Complex.re_ofNat] at h
    linarith only [h, hdist, hτη]
  have hsn : ‖s‖ + 2 ≤ 6 := by
    have h := norm_add_le (s - 2) 2
    rw [sub_add_cancel, Complex.norm_ofNat] at h
    linarith only [h, hdist, hτ1]
  have hr := r.size_pos
  have hpow : (r.size ^ M) ^ b ≤ r.size ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_le r.one_le_size
    unfold b; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith only [hε]
  refine (hsp r.ξ r.norm_le_one (r.size_pow hC) (r.dirBound hray) s hre).trans ?_
  calc S * (C * r.size ^ M * (‖s‖ + 2)) ^ b
      ≤ S * (C * r.size ^ M * 6) ^ b :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hsn (by positivity)) hb.le) hS.le
    _ = S * (C * 6) ^ b * (r.size ^ M) ^ b := by
      rw [show C * r.size ^ M * 6 = C * 6 * r.size ^ M by ring,
        Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    _ ≤ S * (C * 6) ^ b * r.size ^ ε := mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma logs_absc7 {b : ℕ → ℂ} (hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s) :
    LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) (f := b) fun _ h => hb _ h
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))

private lemma exp_single7 (r : RealRay7) (s : ℂ) (hs : 1 < s.re) :
    shanksZeta s * qLFunction r.ξ s =
      Complex.exp (LSeries (qLogCoeff (idealOne K7) + qLogCoeff r.ξ) s) := by
  have hξ₀ := norm_idealOne_le_one (K := K7)
  rw [← LSeries_qRepCount_eq_shanksZeta hs, ← qDirCoeff_idealOne K7,
    qLFunction_eq_LSeries r.norm_le_one hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff hξ₀ hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff r.norm_le_one hs,
    ← Complex.exp_add,
    LSeries_add (LSeriesSummable_qLogCoeff hξ₀ hs) (LSeriesSummable_qLogCoeff r.norm_le_one hs)]

private lemma exp_prod7 {r t : RealRay7} (hr : r.Primitive) (ht : t.Primitive)
    (h : r.size < t.size) (s : ℂ) (hs : 1 < s.re) :
    shanksZeta s * (qLFunction r.ξ s * qLFunction t.ξ s * qLFunction (prod hr ht h).ξ s) =
      Complex.exp (LSeries (qLogCoeff (idealOne K7) + qLogCoeff r.ξ + qLogCoeff t.ξ +
        qLogCoeff (prod hr ht h).ξ) s) := by
  have h₀ := LSeriesSummable_qLogCoeff (norm_idealOne_le_one (K := K7)) hs
  have h₁ := LSeriesSummable_qLogCoeff r.norm_le_one hs
  have h₂ := LSeriesSummable_qLogCoeff t.norm_le_one hs
  have h₃ := LSeriesSummable_qLogCoeff (prod hr ht h).norm_le_one hs
  rw [← mul_assoc, ← mul_assoc, exp_single7 r s hs,
    qLFunction_eq_LSeries t.norm_le_one hs, qLFunction_eq_LSeries (prod hr ht h).norm_le_one hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff t.norm_le_one hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff (prod hr ht h).norm_le_one hs,
    ← Complex.exp_add, ← Complex.exp_add,
    LSeries_add ((h₀.add h₁).add h₂) h₃, LSeries_add (h₀.add h₁) h₂]

private lemma nonneg_of_no_zero7 {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) (r : RealRay7) {β : ℝ}
    (hβ : 1 - δ < β) (hβ' : β < 1) (hnz : qLFunction r.ξ 1 ≠ 0)
    (hno : ∀ x : ℝ, β ≤ x → x < 1 → qLFunction r.ξ (x : ℂ) ≠ 0) :
    0 ≤ (qLFunction r.ξ (β : ℂ)).re := by
  by_contra! hneg
  have hcont : ContinuousOn (fun x : ℝ => (qLFunction r.ξ (x : ℂ)).re) (Set.Icc β 2) := by
    intro x hx
    have hd := qLFunction_differentiableAt hδ hδ' (r.size_pow hC) (r.dirBound hray)
      (s := (x : ℂ)) (by simpa using hβ.trans_le hx.1)
    exact (Complex.continuous_re.continuousAt.comp
      (hd.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (qLFunction r.ξ (β : ℂ)).re
      (qLFunction r.ξ ((2 : ℝ) : ℂ)).re := ⟨hneg.le, (r.re_pos (by norm_num)).le⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by linarith only [hβ']) hcont hmem
  have hx0' : qLFunction r.ξ (x : ℂ) = 0 :=
    Complex.ext (by simpa using hx0)
      (by simpa using im_zero_L hδ hδ' hC hray r (hβ.trans_le hx.1))
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · exact hno x hx.1 hlt hx0'
  · exact hnz (by simpa using hx0')
  · exact (r.re_pos hgt).ne hx0.symm

private def Comparison7 (r : RealRay7) (β τ η A W : ℝ) : Prop :=
  ∃ (P : ℂ → ℂ) (b : ℕ → ℂ),
    DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re} ∧
    (∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ A * r.size ^ 2) ∧
    (∀ x : ℝ, 1 - 8 * τ < x → (P (x : ℂ)).im = 0) ∧
    (∀ s : ℂ, 1 < s.re → shanksZeta s * P s = Complex.exp (LSeries b s)) ∧
    (∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0) ∧
    LSeries.abscissaOfAbsConv b < (2 : ℝ) ∧ 0 ≤ (P (β : ℂ)).re ∧
    (P 1).re ≤ W * r.size ^ η * ‖qLFunction r.ξ 1‖

set_option maxHeartbeats 600000 in
private lemma comparison_family7 {δ C β₀ η T τ : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) (hη : 0 < η) (hη' : η ≤ 1) (hT : 0 < T)
    (hτ : 0 < τ) (hτδ : 8 * τ ≤ δ) (hβ₀ : 1 - δ < β₀) (hβ₀' : β₀ < 1)
    (hbound : ∀ r : RealRay7, ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
      ‖qLFunction r.ξ s‖ ≤ T * r.size ^ η) :
    ∃ β A W Q₀ : ℝ, β₀ ≤ β ∧ β < 1 ∧ 0 ≤ A ∧ 0 < W ∧
      ∀ r : RealRay7, r.Primitive → Q₀ ≤ r.size → Comparison7 r β τ η A W := by
  have hdiff : ∀ (r : RealRay7), DifferentiableOn ℂ (qLFunction r.ξ)
      {s : ℂ | 1 - 8 * τ < s.re} := fun r s hs =>
    (qLFunction_differentiableAt hδ hδ' (r.size_pow hC) (r.dirBound hray)
      ((sub_le_sub_left hτδ 1).trans_lt hs)).differentiableWithinAt
  have him : ∀ (r : RealRay7), ∀ x : ℝ, 1 - 8 * τ < x →
      (qLFunction r.ξ (x : ℂ)).im = 0 :=
    fun r _ hx => im_zero_L hδ hδ' hC hray r ((sub_le_sub_left hτδ 1).trans_lt hx)
  have hlin : ∀ (r : RealRay7), ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
      ‖qLFunction r.ξ s‖ ≤ T * r.size := fun r s hs =>
    (hbound r s hs).trans (mul_le_mul_of_nonneg_left
      (by simpa using Real.rpow_le_rpow_of_exponent_le r.one_le_size hη') hT.le)
  by_cases hex : ∃ r₀ : RealRay7, r₀.Primitive ∧
      ∃ β : ℝ, β₀ ≤ β ∧ β < 1 ∧ qLFunction r₀.ξ (β : ℂ) = 0
  · obtain ⟨r₀, hr₀, β, hβ, hβ', hzero⟩ := hex
    have hr₀pos := r₀.size_pos
    refine ⟨β, T ^ 3 * r₀.size ^ 2, (‖qLFunction r₀.ξ 1‖ + 1) * (T * r₀.size ^ η),
      r₀.size + 1, hβ, hβ', by positivity, by positivity, ?_⟩
    intro r hr hsize
    have h : r₀.size < r.size := by linarith only [hsize]
    let t := prod hr₀ hr h
    have hts : t.size = r₀.size * r.size := size_prod hr₀ hr h
    have hrpos := r.size_pos
    refine ⟨fun s => qLFunction r₀.ξ s * qLFunction r.ξ s * qLFunction t.ξ s,
      qLogCoeff (idealOne K7) + qLogCoeff r₀.ξ + qLogCoeff r.ξ + qLogCoeff t.ξ,
      ((hdiff r₀).mul (hdiff r)).mul (hdiff t), ?_, ?_, exp_prod7 hr₀ hr h,
      logs_nonneg_prod7 hr₀ hr h, logs_absc7 ?_, ?_, ?_⟩
    · intro s hs
      rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul (hlin r₀ s hs) (hlin r s hs)
        (norm_nonneg _) (by positivity)) (hlin t s hs) (norm_nonneg _) (by positivity)).trans ?_
      rw [hts]; exact le_of_eq (by ring)
    · intro x hx; simp [Complex.mul_im, him r₀ x hx, him r x hx, him t x hx]
    · intro s hs
      exact (((LSeriesSummable_qLogCoeff norm_idealOne_le_one hs).add
        (LSeriesSummable_qLogCoeff r₀.norm_le_one hs)).add
        (LSeriesSummable_qLogCoeff r.norm_le_one hs)).add
        (LSeriesSummable_qLogCoeff t.norm_le_one hs)
    · simp [hzero]
    · have h1 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := by
        rw [Metric.mem_closedBall, dist_eq_norm, show (1 : ℂ) - 2 = -1 by ring, norm_neg, norm_one]
        linarith only [hτ]
      have ht := hbound t 1 h1
      rw [hts, Real.mul_rpow hr₀pos.le hrpos.le] at ht
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)) ht (norm_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring)
  · refine ⟨β₀, T, 1, 1, le_rfl, hβ₀', hT.le, zero_lt_one, ?_⟩
    intro r hr _
    have hnz := r.qLFunction_ne_zero_at_one (qLFunction_differentiableAt hδ hδ' (r.size_pow hC)
      (r.dirBound hray) (by simp; linarith only [hδ])).continuousAt
    refine ⟨qLFunction r.ξ, qLogCoeff (idealOne K7) + qLogCoeff r.ξ,
      hdiff r, ?_, him r, exp_single7 r, logs_nonneg_single7 r, logs_absc7 ?_,
      nonneg_of_no_zero7 hδ hδ' hC hray r hβ₀ hβ₀' hnz
        (fun x hx hx' hx0 => hex ⟨r, hr, x, hx, hx', hx0⟩), ?_⟩
    · intro s hs
      exact (hlin r s hs).trans (mul_le_mul_of_nonneg_left (by nlinarith only [r.one_le_size]) hT.le)
    · intro s hs
      exact (LSeriesSummable_qLogCoeff norm_idealOne_le_one hs).add
        (LSeriesSummable_qLogCoeff r.norm_le_one hs)
    · rw [one_mul]
      exact (Complex.re_le_norm _).trans
        (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow r.one_le_size hη.le))

set_option maxHeartbeats 600000 in
/-- Estermann-Siegel lower bound for all primitive quadratic Hecke characters of `K7`. -/
theorem qLFunction_quadratic_siegel7 {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : RealRay7, r.Primitive →
      c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  have hη' : η ≤ 1 := by unfold η; linarith only [hε']
  obtain ⟨T, τ, hT, hτ, hτ', hτδ, hbound⟩ := small_disk7 hδ hδ' hC hray hη hη'
  obtain ⟨L, hf⟩ := (isCompact_closedBall (2 : ℂ) (7 / 4 : ℝ)).exists_bound_of_continuousOn
    shanksFactor_differentiable.continuous.continuousOn
  have hL : 0 ≤ L := (norm_nonneg _).trans (hf 2 (Metric.mem_closedBall_self (by norm_num)))
  obtain ⟨β₀, _, hβ₀, hneg⟩ := shanksZeta_re_neg_near_one
  let βc := max (max (1 - 2 * τ) β₀) (1 - η / (5 / τ))
  have hβc : 1 - δ < βc :=
    lt_of_lt_of_le (by linarith only [hτ, hτδ] : 1 - δ < 1 - 2 * τ)
      ((le_max_left _ _).trans (le_max_left _ _))
  have hβc' : βc < 1 :=
    max_lt (max_lt (by linarith only [hτ]) hβ₀) (sub_lt_self _ (by positivity))
  obtain ⟨β, A, W, Q, hβ, hβ', hA, hW, hprod⟩ :=
    comparison_family7 hδ hδ' hC hray hη hη' hT hτ hτδ hβc hβc' hbound
  have hβlo : max (1 - 2 * τ) β₀ ≤ β := (le_max_left _ _).trans hβ
  have hβη : (5 / τ) * (1 - β) ≤ η := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    linarith only [show 1 - η / (5 / τ) ≤ β from (le_max_right _ _).trans hβ]
  let k := (1 - β) / (2 * (2 - β))
  have hk : 0 < k := div_pos (by linarith only [hβ']) (by linarith only [hβ'])
  let R := (shanksFactor 1).re
  have hR : 0 < R := shanksFactor_one_pos.1
  let M₀ := 2 * (((17 * L + 2 * L / (4 * τ)) * A) / τ)
  let Q₀ := max Q (max 2 M₀)
  let c_big := k / (R * W)
  have hc_big : 0 < c_big := by dsimp [c_big]; positivity
  have hlarge : ∀ r : RealRay7, r.Primitive → Q₀ ≤ r.size →
      c_big * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
    intro r hr hQ
    obtain ⟨hsize, hsize'⟩ := max_le_iff.mp hQ
    obtain ⟨hsize₂, hsizeM⟩ := max_le_iff.mp hsize'
    obtain ⟨P, b, hdiff, hbnd, him, hexp, hnn, habsc, hPβ, hP1⟩ := hprod r hr hsize
    have hres : k * r.size ^ (-η) ≤ R * (P 1).re :=
      siegel_residue_lower (Z := shanksZeta) (fun _ => rfl)
        shanksFactor_differentiable shanksFactor_one_pos.2 hτ hτ' hL hf hneg
        hdiff hbnd him hexp hnn habsc hA hsize₂ hsizeM hβlo hβ' hβη hPβ
    have hsizepos := r.size_pos
    apply (mul_le_mul_iff_right₀ (show 0 < R * W * r.size ^ η by positivity)).mp
    calc R * W * r.size ^ η * (c_big * r.size ^ (-ε))
        = k * (r.size ^ η * r.size ^ (-ε)) := by dsimp [c_big]; field_simp
      _ = k * r.size ^ (-η) := by
        rw [← Real.rpow_add hsizepos, show η + -ε = -η by unfold η; ring]
      _ ≤ R * (P 1).re := hres
      _ ≤ R * (W * r.size ^ η * ‖qLFunction r.ξ 1‖) := mul_le_mul_of_nonneg_left hP1 hR.le
      _ = R * W * r.size ^ η * ‖qLFunction r.ξ 1‖ := by ring
  have hnz (r : RealRay7) : qLFunction r.ξ 1 ≠ 0 :=
    r.qLFunction_ne_zero_at_one (qLFunction_differentiableAt hδ hδ' (r.size_pow hC)
      (r.dirBound hray) (by simp; linarith only [hδ])).continuousAt
  obtain ⟨c', hc', hsmall⟩ := OAI.LargePrimeGaps.finite_positive_lower
    (finite_primitive ⌈Q₀⌉₊).toFinset (fun r => ‖qLFunction r.ξ 1‖)
    (fun r _ => norm_pos_iff.mpr (hnz r))
  refine ⟨min c_big c', lt_min hc_big hc', ?_⟩
  intro r hr
  by_cases h : Q₀ ≤ r.size
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg r.size_pos.le _)).trans
      (hlarge r hr h)
  have hn : nrm r.d ≤ ⌈Q₀⌉₊ := by
    have : (nrm r.d : ℝ) ≤ (⌈Q₀⌉₊ : ℝ) := (le_of_not_ge h).trans (Nat.le_ceil Q₀)
    exact_mod_cast this
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos r.one_le_size (neg_nonpos.mpr hε.le)
  exact (mul_le_of_le_one_right (lt_min hc_big hc').le hpow).trans
    ((min_le_right _ _).trans (hsmall r (((finite_primitive ⌈Q₀⌉₊).mem_toFinset).mpr ⟨hr, hn⟩)))

end RealRay7
end Shanks7
end
