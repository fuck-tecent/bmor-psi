import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer020
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part005LogPrice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part031Geometry
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part065Convex
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part079StackBoundApply
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part087Descent
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part112TailResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part113FiniteObstruction

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src194

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}

variable {n m : ℕ} {P Q : MvPolynomial (Vars k) R}

def stretch (l : Fin 2 → ℕ) {k : ℕ} : Vars k → ℕ
  | .inl (.inl i) => l i
  | _ => 1

theorem stretch_pos (hl : ∀ i, 0 < l i) (v : Vars k) : 0 < stretch l v := by
  rcases v with ((i|i)|v)
  · exact hl i
  · exact Nat.one_pos
  · exact Nat.one_pos

def FitsRect (l : Fin 2 → ℕ) (n : ℕ) (P : MvPolynomial (Vars k) R) : Prop :=
  ∀ v, degreeOf v P ≤ n * stretch l v

theorem FitsRect.mono (hp : FitsRect l n P) (hn : n ≤ m) : FitsRect l m P :=
  fun v => (hp v).trans (Nat.mul_le_mul_right _ hn)

theorem FitsRect.mul (hp : FitsRect l n P) (hq : FitsRect l m Q) :
    FitsRect l (n+m) (P*Q) := by
  intro v
  rw [Nat.add_mul]
  exact (degreeOf_mul_le ..).trans (Nat.add_le_add (hp v) (hq v))

theorem FitsRect.sub (hp : FitsRect l n P) (hq : FitsRect l n Q) :
    FitsRect l n (P-Q) :=
  fun v => (degreeOf_sub_le ..).trans (max_le (hp v) (hq v))

theorem FitsRect.support (hp : FitsRect l n P) (hl : ∀ i, 0 < l i) :
    P.support ⊆ rect l k n := by
  intro a ha
  apply mem_rect.mpr
  have h (v : Vars k) := (le_degreeOf_of_mem_support v ha).trans (hp v)
  refine ⟨fun i => ?_,fun i => ?_,?_,fun i => ?_⟩
  · have hv : a (x i) ≤ n*l i := h (x i)
    rw [Nat.mul_comm, Nat.succ_mul]
    exact hv.trans_lt (Nat.lt_add_of_pos_right (hl i))
  · simpa [stretch,y] using h (y i)
  · simpa [stretch,theta] using h theta
  · simpa [stretch,digit] using h (digit i)

theorem fits_zero : FitsRect l n (0 : MvPolynomial (Vars k) R) :=
  fun v => by simp

theorem fits_monomial {a : Vars k →₀ ℕ} (ha : ∀ v, a v ≤ n * stretch l v) :
    FitsRect l n (monomial a (1:R)) := by
  intro v
  rw [degreeOf_le_iff]
  intro b hb
  obtain rfl := mem_singleton.mp (support_monomial_subset hb)
  exact ha v

theorem fits_rectPoly (a : Rect U k r) (hU : ∀ i, U i ≤ l i) :
    FitsRect l (r+1) (rectPoly (R:=R) a) := by
  obtain ⟨hx,hy,hθ,hd⟩ := mem_rect.mp a.property
  apply fits_monomial
  rintro ((i|i)|(_|i))
  · change a.val (x i) ≤ (r+1)*l i
    rw [Nat.mul_comm]
    exact (hx i).le.trans (Nat.mul_le_mul_right _ (hU i))
  · simpa [stretch,y] using (hy i).trans (Nat.le_succ r)
  · simpa [stretch,theta] using hθ.trans (Nat.le_succ r)
  · simpa [stretch,digit] using (hd i).trans (Nat.le_succ r)

theorem degree_digitPoly :
    (digitPoly R (σ:=Vars k) theta digit).totalDegree ≤ k := by
  rcases subsingleton_or_nontrivial R with hR|_
  · rw [Subsingleton.elim (digitPoly R (σ:=Vars k) theta digit) 0]; simp
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul ..).trans ((Nat.add_le_add_right (totalDegree_pow ..) _).trans ?_)
  rw [totalDegree_X,totalDegree_X,mul_one]
  exact i.isLt

theorem fits_digit (hl : ∀ i, 0 < l i) :
    FitsRect l (B*T*k)
      (digitPoly R (σ:=Vars k) theta digit ^ (B*(T-2*J))) := by
  intro v
  refine (degreeOf_le_totalDegree ..).trans ((totalDegree_pow ..).trans ?_)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) degree_digitPoly).trans
    (Nat.le_mul_of_pos_right _ (stretch_pos hl v))

def probeRadius (k B C₀ : ℕ) : ℕ := 20*(B+C₀+1)*(k+1)
def boxRate (k B C₀ : ℕ) : ℕ := probeRadius k B C₀ + B*k + 2

theorem supp₁_width {a : Vars k →₀ ℕ} (ha : a ∈ support₁ l η k B C₀ T) :
    ∀ v, a v ≤ supportWidth l k B C₀ T v := by
  obtain ⟨f,-,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  intro v
  simpa using (f v).isLt

theorem supp₂_width {a : Vars k →₀ ℕ} (ha : a ∈ support₂ l η k B C₀ T) :
    ∀ v, a v ≤ supportWidth l k B C₀ T v := by
  obtain ⟨f,-,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  intro v
  simpa using (f v).isLt

theorem width_le (l : Fin 2 → ℕ) (k B C₀ T : ℕ) (v : Vars k) :
    supportWidth l k B C₀ T v ≤ probeRadius k B C₀ * T * stretch l v := by
  have hs : supportScale l v ≤ (k+1)*stretch l v := by
    rcases v with ((i|i)|(_|i)) <;> simp [supportScale,stretch]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine (Nat.mul_le_mul_left (supportRadius B C₀ T) hs).trans ?_
  unfold supportRadius probeRadius
  exact le_of_eq (by ring)

theorem fits_probe₁ (u : Probe l η k B C₀ T) :
    FitsRect l (boxRate k B C₀*T) (probe₁ (R:=R) u) := by
  rcases u with a|b
  · apply FitsRect.mono (n:=probeRadius k B C₀*T)
    · apply fits_monomial
      exact fun v => (supp₁_width a.property v).trans (width_le ..)
    · exact Nat.mul_le_mul_right _ (by unfold boxRate; omega)
  · exact fits_zero

theorem fits_probe₂ (hl : ∀ i, 0 < l i) (u : Probe l η k B C₀ T) :
    FitsRect l (boxRate k B C₀*T) (probe₂ (R:=R) J u) := by
  rcases u with a|b
  · exact fits_zero
  · have hh : FitsRect l (probeRadius k B C₀*T) (monomial b.val (1:R)) :=
      fits_monomial fun v => (supp₂_width b.property v).trans (width_le ..)
    refine ((fits_digit (J:=J) (T:=T) (B:=B) hl).mul hh).mono ?_
    unfold boxRate
    nlinarith

theorem fits_v (a : Rect U k r) (hU : ∀ i, U i ≤ l i) (hr : r ≤ T) (ht : 0 < T) :
    FitsRect l (boxRate k B C₀*T) (rectPoly (R:=R) a) := by
  refine (fits_rectPoly a hU).mono ?_
  have hh : 2 ≤ boxRate k B C₀ := by unfold boxRate; omega
  exact (show r+1 ≤ 2*T by omega).trans (Nat.mul_le_mul_right _ hh)

end Singmaster.Roots
end

end Src194

section Src195

section
noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

variable {K X : Type} [Field K] [NumberField K] [Finite X]

structure Coherent (H : ColdPrice K) : Prop where
  menu : HeightPrice.Menu H
  product : H.ProductFormulaAt (RingHom.id K)

theorem exists_coherent (K : Type) [Field K] [NumberField K] :
    ∃ H : ColdPrice K, Coherent H := by
  obtain ⟨H, hm, hp⟩ := HeightPrice.exists_price K
  exact ⟨H, hm, hp⟩

section Soft
open Real
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}
  (P : PlanePrice v) {L : Layout Plane X} {s : Finset Plane}
  {a b c ε δ : ℝ} {T U : X → F}

theorem val_add_exp (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : 0 < Flat.width s)
    (hT : P.val L T ≤ ↑a) (hU : P.val L U ≤ ↑b)
    (hc : exp (a / Flat.width s) + exp (b / Flat.width s) ≤ exp (c / Flat.width s)) :
    P.val L (T + U) ≤ ↑c := by
  have h := P.val_sum_le_soft hs hL ![T,U]
  rw [Fin.sum_univ_two] at h
  refine h.trans ?_
  refine le_trans (soft_mono hw.le (d := ![↑a,↑b]) ?_) ?_
  · intro i
    fin_cases i
    · exact hT
    · exact hU
  · rw [← scaleBot_le_scaleBot (inv_pos.mpr hw), ← expBot_le_expBot,
      expBot_soft hw.ne', Fin.sum_univ_two]
    change exp ((Flat.width s)⁻¹ * a) + exp ((Flat.width s)⁻¹ * b) ≤ exp ((Flat.width s)⁻¹ * c)
    simpa only [div_eq_inv_mul] using hc

theorem val_add_small (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : 0 < Flat.width s)
    (hT : P.val L T ≤ ↑a) (hU : P.val L U ≤ ↑(a - δ))
    (hε : Flat.width s * exp (-δ / Flat.width s) ≤ ε) :
    P.val L (T + U) ≤ ↑(a + ε) := by
  refine val_add_exp P hs hL hw hT hU ?_
  rw [add_div, sub_eq_add_neg, add_div, exp_add, exp_add, ← mul_one (exp (a / _))]
  have h : exp (-δ / Flat.width s) ≤ ε / Flat.width s :=
    (le_div_iff₀' hw).mpr hε
  nlinarith only [mul_le_mul_of_nonneg_left
    (show 1 + exp (-δ / Flat.width s) ≤ exp (ε / Flat.width s) by
      linarith only [h, add_one_le_exp (ε / Flat.width s)]) (exp_pos (a / Flat.width s)).le]

end Soft

variable {H : ColdPrice K} {t : ℝ} {v : FinPlace K} (P : H.Sample (RingHom.id K) t v)

lemma av_eq (x : K) : P.av x = v.abv x ^ t := P.av_map x

theorem sample_bound (ht : 0 < t) (L : Layout Plane X) {T : X → K} {a : ℝ}
    (h : ∀ x, v.abv (T x) ≤ Real.exp a) :
    P.price.val L T ≤ H.val L T + ↑(t * a) := by
  rcases eq_or_ne T 0 with rfl|hne
  · simp
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  have : Nonempty X := ⟨y⟩
  obtain ⟨x, hx⟩ := Finite.exists_max (v.abv ∘ T)
  have hpos : 0 < v.abv (T x) := (v.abv.pos hy).trans_le (hx y)
  have hnx : T x ≠ 0 := v.abv.pos_iff.mp hpos
  have hi (i : X) : P.av (((T x)⁻¹ • T) i) ≤ 1 := by
    rw [av_eq, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    exact Real.rpow_le_one (by positivity) ((inv_mul_le_iff₀ hpos).mpr (by
      rw [mul_one]; exact hx i)) ht.le
  have hp := P.upper L hi
  rw [P.price.val_smul, H.val_smul, trivAV_eq_one (inv_ne_zero hnx), logBot_one, zero_add] at hp
  have heq : P.av (T x)⁻¹ ≠ 0 := (P.av.pos (inv_ne_zero hnx)).ne'
  rw [logBot_of_ne_zero heq, map_inv₀, av_eq, Real.log_inv, Real.log_rpow hpos,
    P.price.val_eq_real L hne, H.val_eq_real L hne, ← WithBot.coe_add,
    WithBot.coe_le_coe] at hp
  rw [P.price.val_eq_real L hne, H.val_eq_real L hne, ← WithBot.coe_add, WithBot.coe_le_coe]
  linarith only [hp, mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hpos).mpr (h x)) ht.le]

end Singmaster.Price
end
end

end Src195

section Src196

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

variable {X K : Type} [Field K] [NumberField K] {H : ColdPrice K}

variable {t ε : ℝ}

theorem Coherent.cofinite_sample (hH : Coherent H) [Finite X]
    (L : Layout Plane X) (T : X → K) (hi : ∀ x, IsIntegral ℤ (T x))
    (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v,
      H.val L T ≤ P.price.val L T + ↑ε := by
  rcases eq_or_ne T 0 with rfl|hn
  · exact .of_forall fun v => ⟨(ColdPrice.ProductFormulaAt.sample_nonempty hH.product ht v).some, by simp⟩
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / ε)
  have hn'' : 1 < (n:ℝ) * ε := (div_lt_iff₀ hε).mp hn'
  have hn₀ := (one_div_pos.mpr hε).trans hn'
  have hip : ∀ x, IsIntegral ℤ (tpow T n x) := fun x => IsIntegral.prod _ (fun i _ => hi _)
  filter_upwards [eventually_close H hH.product (L.pow n) hip ht] with v hv
  obtain ⟨P, hp⟩ := hv
  refine ⟨P, ?_⟩
  rw [H.val_tpow, P.price.val_tpow, H.val_eq_real L hn, P.price.val_eq_real L hn,
    ← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_one, ← WithBot.coe_add,
    WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at hp
  rw [H.val_eq_real L hn, P.price.val_eq_real L hn, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact (mul_le_mul_iff_right₀ hn₀).mp (by rw [mul_add]; exact hp.trans (by gcongr))

variable {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
  (L : ∀ i, Layout Plane (Y i)) (T : ∀ i, Y i → 𝓞 K)

private theorem close_list_nz (hH : Coherent H)
    (hn : ∀ i, (algebraMap (𝓞 K) K) ∘ T i ≠ 0) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v, ∀ i,
      H.val (L i) ((algebraMap (𝓞 K) K) ∘ T i) ≤ P.price.val (L i) ((algebraMap (𝓞 K) K) ∘ T i) + ↑ε := by
  let A := fun i => ((algebraMap (𝓞 K) K)) ∘ T i
  have hi : ∀ x, IsIntegral ℤ (tpi A x) :=
    fun x => IsIntegral.prod _ (fun i _ => (T i (x i)).property)
  filter_upwards [hH.cofinite_sample (Layout.pi L) (tpi A) hi ht hε] with v hv
  obtain ⟨P, hp⟩ := hv
  rw [H.val_eq_real _ (tpi_ne_zero hn), P.price.val_eq_real _ (tpi_ne_zero hn),
    H.real_tpi _ hn, P.price.real_tpi _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hp
  let d (i) := H.real (L i) (A i) - P.price.real (L i) (A i)
  have hd (i) : 0 ≤ d i := by
    have hu := P.upper (L i) (T := A i) (fun x => Lift.av_le_one P _)
    rw [H.val_eq_real _ (hn i), P.price.val_eq_real _ (hn i), WithBot.coe_le_coe] at hu
    exact sub_nonneg.mpr hu
  have hd₁ : (∑ i, d i) ≤ ε := by
    unfold d
    rw [Finset.sum_sub_distrib]
    exact sub_le_iff_le_add'.mpr hp
  refine ⟨P, fun i => ?_⟩
  rw [H.val_eq_real _ (hn i), P.price.val_eq_real _ (hn i), ← WithBot.coe_add,
    WithBot.coe_le_coe]
  exact sub_le_iff_le_add'.mp ((Finset.single_le_sum (f := d) (fun i _ => hd i)
    (Finset.mem_univ i)).trans hd₁)

theorem Coherent.cofinite_sample_list (hH : Coherent H)
    (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v, ∀ i,
      H.val (L i) ((algebraMap (𝓞 K) K) ∘ T i) ≤ P.price.val (L i) ((algebraMap (𝓞 K) K) ∘ T i) + ↑ε := by
  classical
  let J := {i // (algebraMap (𝓞 K) K) ∘ T i ≠ 0}
  filter_upwards [close_list_nz (Y := fun j : J => Y j.val)
    (fun j => L j.val) (fun j => T j.val) hH (fun j => j.property) ht hε] with v hv
  obtain ⟨P, hp⟩ := hv
  refine ⟨P, fun i => ?_⟩
  rcases eq_or_ne ((algebraMap (𝓞 K) K) ∘ T i) 0 with hz|hn
  · simp [hz]
  exact hp ⟨i, hn⟩

end Singmaster.Price
end

end Src196

section Src197

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

variable {X K : Type} [Field K] [NumberField K] {H : ColdPrice K}

open Real
variable {F : Type} [Field F] {t : ℝ} {v : FinPlace K} {red : 𝓞 K →+* F}
  {w δ ε : ℝ} {n : ℕ}

lemma exp_tail_le {r : ℝ} (hr : 0 < r) (hd : 0 < δ) (hw : r ≤ w)
    (h : w ^ 2 ≤ ε * δ) : r * exp (-δ / r) ≤ ε := by
  have h₁ : 0 < δ / r := div_pos hd hr
  rw [neg_div, exp_neg, ← div_eq_mul_inv]
  calc
    _ ≤ r / (δ / r) := div_le_div_of_nonneg_left hr.le h₁
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    _ = r ^ 2 / δ := by rw [div_div_eq_mul_div, pow_two]
    _ ≤ ε := (div_le_iff₀ hd).mpr ((pow_le_pow_left₀ hr.le hw 2).trans h)

variable (P : H.Sample (RingHom.id K) t v) (surj : Function.Surjective red)
  (unit : ∀ x, red x ≠ 0 → P.av ((algebraMap (𝓞 K) K) x) = 1)
  (small : ∀ x, red x = 0 → logBot (P.av ((algebraMap (𝓞 K) K) x)) ≤ ↑(-(w * log n) - δ))
  (hw : 0 ≤ w) (hd : 0 < δ) (hε : 0 ≤ ε) (h : w ^ 2 ≤ ε * δ)

include small hw in
private lemma sub_cost [Finite X] {L : Layout Plane X} {s : Finset Plane}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hsw : Flat.width s ≤ w) (hn : Nat.card X ≤ n)
    {T U : X → 𝓞 K} (he : red ∘ T = red ∘ U) :
    P.price.val L (((algebraMap (𝓞 K) K) ∘ T) - ((algebraMap (𝓞 K) K) ∘ U)) ≤ ↑(-δ) := by
  have hlog : log (Nat.card X) ≤ log n := by
    by_cases hz : Nat.card X = 0
    · rw [hz, Nat.cast_zero, log_zero]; exact log_natCast_nonneg _
    exact log_le_log (by positivity) (by exact_mod_cast hn)
  refine le_trans (P.price.val_le_of_entry_le (b := ↑(-(w * log n) - δ)) hs hL ?_) ?_
  · intro x
    rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← map_sub]
    exact small _ (by rw [map_sub, sub_eq_zero]; exact congrFun he x)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith only [mul_le_mul hsw hlog (log_natCast_nonneg _) hw]

include unit small hw hd hε h in
private lemma lift_cost [Finite X] {L : Layout Plane X} {s : Finset Plane}
    {c : ℝ} {T : X → 𝓞 K} (hnz : red ∘ T ≠ 0)
    (hc : (Lift.upperPrice P surj).Cheap L (red ∘ T) c)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hsw : Flat.width s ≤ w) (hn : Nat.card X ≤ n) :
    P.price.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ ↑(c + ε) := by
  obtain ⟨U, he, hu⟩ := hc
  have hu₀ := Lift.val_nonneg P unit L (he.symm ▸ hnz : red ∘ U ≠ 0)
  have h₀ : 0 ≤ c := WithBot.coe_le_coe.mp (hu₀.trans hu)
  have herr := sub_cost P small hw hs hL hsw hn he.symm
  rw [← sub_add_cancel ((algebraMap (𝓞 K) K) ∘ T) ((algebraMap (𝓞 K) K) ∘ U), add_comm]
  rcases (P.price.width_nonneg s hs).eq_or_lt with hz|hp
  · refine le_trans (P.price.val_add_le hs hL _ _) ?_
    rw [← hz, zero_mul, WithBot.coe_zero, add_zero]
    exact max_le (hu.trans (WithBot.coe_le_coe.mpr (le_add_of_nonneg_right hε)))
      (herr.trans (WithBot.coe_le_coe.mpr (by linarith only [hd,h₀,hε])))
  · exact val_add_small P.price hs hL hp hu
      (herr.trans (WithBot.coe_le_coe.mpr (by linarith only [h₀])))
      (exp_tail_le hp hd hsw h)

def Barycentric (R : UpperPrice F) (w : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ {X I J : Type} [Finite X] [Fintype J] {L : Layout I X} {Y : X → F}
    {z : J → I → Plane} {c b : J → ℝ} {S : J → Finset Plane},
    (∀ j, 0 ≤ c j) → (∑ j, c j) = 1 →
    (∀ j, R.Cheap (L.map (z j)) Y (b j)) →
    (∀ j, (S j).Nonempty) → (∀ j, (L.map (z j)).supp ⊆ S j) →
    (∀ j, Flat.width (S j) ≤ w) → Nat.card X ≤ n →
    R.Cheap (L.map (∑ j, c j • z j)) Y ((∑ j, c j * b j) + ε)

def RecoversWire (R : UpperPrice F) (w : ℝ) (n : ℕ) (ε : ℝ)
    (H : ColdPrice K) (red : 𝓞 K →+* F) {X : Type} [Finite X]
    (L : Layout Plane X) (T : X → 𝓞 K) : Prop :=
  ∀ {Y : Type} [Finite Y] [Nonempty Y] {a b : Plane} {c : ℝ} {s : Finset Plane},
    R.Cheap (L.prod (Layout.wire a b Y)) (tmul (red ∘ T) (wire Y F)) c →
    s.Nonempty → L.supp ⊆ s → a ∈ s → b ∈ s →
    Flat.width s ≤ w → Nat.card X * (Nat.card Y)^2 ≤ n →
    H.val L ((algebraMap (𝓞 K) K) ∘ T) + (↑(dist a b * Real.log (Nat.card Y)) : WithBot ℝ) ≤ ↑(c + ε)

structure Simultaneous (R : UpperPrice F) (w : ℝ) (n : ℕ) (ε : ℝ)
    (H : ColdPrice K) (red : 𝓞 K →+* F) {I : Type} {X : I → Type}
    [∀ i, Finite (X i)] (L : ∀ i, Layout Plane (X i)) (T : ∀ i, X i → 𝓞 K) : Prop where
  bary : Barycentric R w n ε
  reduce {Y : Type} [Finite Y] {M : Layout Plane Y} {U : Y → 𝓞 K} {c : ℝ}
    (h : H.val M ((algebraMap (𝓞 K) K) ∘ U) ≤ ↑c) : R.Cheap M (red ∘ U) c
  recover (i : I) : RecoversWire R w n ε H red (L i) (T i)

include unit small hw hd hε h in
private lemma bary_lift : Barycentric (Lift.upperPrice P surj) w n ε := by
  intro X I J _ _ L Y z c b S hc hc₁ hb hs hL hsw hn
  rcases eq_or_ne Y 0 with rfl|hy
  · exact (Lift.upperPrice P surj).zero ..
  choose T hT using fun x => surj (Y x)
  have he : red ∘ T = Y := funext hT
  subst Y
  refine ⟨T, rfl, ?_⟩
  rcases eq_or_ne ((algebraMap (𝓞 K) K) ∘ T) 0 with hz|hz
  · simp [hz]
  rw [P.price.val_eq_real _ hz, WithBot.coe_le_coe]
  refine le_trans ((P.price.convexOn_real L ((algebraMap (𝓞 K) K) ∘ T)).map_sum_le
    (fun i _ => hc i) hc₁ (fun j _ => Set.mem_univ (z j))) ?_
  calc
    _ ≤ ∑ j, c j * (b j + ε) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hc j)
      have hu := lift_cost P surj unit small hw hd hε h hy (hb j) (hs j) (hL j) (hsw j) hn
      rwa [P.price.val_eq_real _ hz, WithBot.coe_le_coe] at hu
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc₁, one_mul]

include unit small hw hd hε h in
private lemma recover_lift [Finite X] {L : Layout Plane X} {T : X → 𝓞 K}
    (hnz : (algebraMap (𝓞 K) K) ∘ T ≠ 0 → red ∘ T ≠ 0)
    (close : H.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ P.price.val L ((algebraMap (𝓞 K) K) ∘ T) + ↑ε) :
    RecoversWire (Lift.upperPrice P surj) w n (ε + ε) H red L T := by
  intro Y _ _ a b c s hc hs hL ha hb hsw hn
  by_cases hz : (algebraMap (𝓞 K) K) ∘ T = 0
  · simp [hz]
  have hwire : tmul (red ∘ T) (wire Y F) ≠ 0 := by
    refine tmul_ne_zero (hnz hz) ?_
    exact Function.ne_iff.mpr ⟨(Classical.ofNonempty, Classical.ofNonempty), by simp [wire]⟩
  have hsup : (L.prod (Layout.wire a b Y)).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hL <|
      (Layout.supp_prod ..).trans <| Set.union_subset
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb)))
  rw [← Lift.comp_wire red, ← Lift.comp_tmul] at hc hwire
  have hv := lift_cost P surj unit small hw hd hε h hwire hc hs hsup hsw
    (by simpa [Nat.card_prod, sq] using hn)
  rw [Lift.comp_tmul, Lift.comp_wire, P.price.val_tmul, price_val_wire] at hv
  refine le_trans (add_le_add close le_rfl) ?_
  rw [add_right_comm, ← add_assoc c, WithBot.coe_add (c + ε) ε]
  exact add_le_add hv le_rfl

include unit small hw hd hε h surj in
private lemma simultaneous_lift {I : Type} {Y : I → Type} [∀ i, Finite (Y i)]
    (L : ∀ i, Layout Plane (Y i)) (T : ∀ i, Y i → 𝓞 K)
    (hnz : ∀ i, (algebraMap (𝓞 K) K) ∘ T i ≠ 0 → red ∘ T i ≠ 0)
    (close : ∀ i, H.val (L i) ((algebraMap (𝓞 K) K) ∘ T i) ≤ P.price.val (L i) ((algebraMap (𝓞 K) K) ∘ T i) + ↑ε) :
    ∃ R, Simultaneous R w n (ε + ε) H red L T := by
  refine ⟨Lift.upperPrice P surj, ?_, ?_, fun i =>
    recover_lift P surj unit small hw hd hε h (hnz i) (close i)⟩
  · intro X J J' _ _ M Y z c b S hc hc₁ hb hs hL hsw hn
    exact (bary_lift P surj unit small hw hd hε h hc hc₁ hb hs hL hsw hn).mono
      (add_le_add le_rfl (le_add_of_nonneg_right hε))
  · intro Z _ M U c hc
    exact ⟨U, rfl, (P.upper M (fun _ => Lift.av_le_one P _)).trans hc⟩

section Transfer

variable {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
  (L : ∀ i, Layout Plane (Y i)) (T : ∀ i, Y i → 𝓞 K)

theorem Coherent.eventually_simultaneous (hH : Coherent H)
    {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p),
      ∃ R, Simultaneous R w (p^D) ε H ρ L T := by
  let t := (w * D + 1) * (Module.finrank ℚ K : ℝ)
  have htemp : 0 < w * D + 1 := by positivity
  have ht : 0 < t := mul_pos htemp (by exact_mod_cast Module.finrank_pos)
  have he : 0 < ε / 2 := by positivity
  have hevent := (hH.cofinite_sample_list L T ht he).and
    (eventually_all.mpr (fun i => eventually_unit_entry (T i)))
  have hall := hevent.filter_mono (comap_cofinite_le fun v => v.resPrime.val)
  have hfin := eventually_comap.mp hall
  rw [Nat.cofinite_eq_atTop] at hfin
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (w ^ 2 / (ε / 2)))
  filter_upwards [hfin, eventually_ge_atTop N] with p hp hpN _ ρ
  have hprime : p.Prime := Fact.out
  have pmem : (p : 𝓞 K) ∈ RingHom.ker ρ := by simp
  have hbot : RingHom.ker ρ ≠ ⊥ := by
    intro heq
    rw [heq, Ideal.mem_bot] at pmem
    exact hprime.ne_zero (by exact_mod_cast pmem)
  let v : FinPlace K := ⟨_, RingHom.ker_isPrime ρ, hbot⟩
  have hres : v.resPrime.val = p := (v.prime_mem_iff _ hprime).mp pmem
  have ker (x) : ρ x = 0 ↔ x ∈ v.asIdeal := Iff.rfl
  obtain ⟨⟨P, hP⟩, hu⟩ := hp v hres
  have hd : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hprime.one_lt)
  have hsq : w ^ 2 ≤ ε / 2 * log p := by
    apply (div_le_iff₀' he).mp
    exact (le_log_iff_exp_le (by exact_mod_cast hprime.pos)).mpr
      (hN.le.trans (by exact_mod_cast hpN))
  have hnz (i) (h : (algebraMap (𝓞 K) K) ∘ T i ≠ 0) : ρ ∘ T i ≠ 0 := by
    obtain ⟨x, hx⟩ := hu i h
    exact Function.ne_iff.mpr ⟨x, (ker _).not.mpr hx⟩
  rw [← add_halves ε]
  refine simultaneous_lift P (ZMod.ringHom_surjective ρ) ?_ ?_ hw hd he.le hsq L T hnz hP
  · intro x hx
    have hv := (v.abv_eq_one_iff x).mpr ((ker x).not.mp hx)
    change P.av ((RingHom.id K) (x : K)) = 1
    rw [P.av_map, hv, Real.one_rpow]
  · intro x hx
    have hdeg : v.e ≤ Module.finrank ℚ K :=
      (Nat.le_mul_of_pos_right _ v.f_pos).trans v.place.deg_le_finrank
    have hh : (w * D + 1) * (1:ℕ) * v.e ≤ t := by
      rw [Nat.cast_one, mul_one]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) htemp.le
    have hsmall := log_av_le H P ht (D := 1) (w := w * D + 1) hh x ((ker x).mp hx)
    rw [hres, pow_one] at hsmall
    rw [Nat.cast_pow, log_pow]
    convert hsmall using 2
    ring

end Transfer

end Singmaster.Price
end

end Src197

section Src198

section
noncomputable section
namespace Singmaster.Price
open OAI.NumberTheory.Transcendence.Tensor

inductive Site | A | L | L' | M | T | T' deriving DecidableEq

instance : Fintype Site :=
  ⟨{.A, .L, .L', .M, .T, .T'}, by intro i; cases i <;> simp⟩

def xy (x y : ℝ) : Plane := !₂[x,y]

@[simp] theorem xy_fst (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy_snd (x y : ℝ) : xy x y 1 = y := rfl

def coords (l G t : ℝ) : Site → Plane
  | .A => xy (-1) 0
  | .L => xy 0 t
  | .L' => xy 0 0
  | .M => xy l t
  | .T => xy (l + G) 0
  | .T' => xy (l + G) t

end Singmaster.Price
end
end

end Src198

section Src199

section
noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real
open scoped Classical

def cut : Fin 4 → Site → Bool
  | 0, .A => true
  | 1, .A | 1, .L | 1, .L' => true
  | 2, .T | 2, .T' => true
  | 3, .A | 3, .L' | 3, .T => true
  | _, _ => false

def common (l G t : ℝ) := 1 + l + G + t

def weight4 (l G t : ℝ) : Fin 4 → ℝ :=
  fun j => ![1,l,G,t] j / common l G t

def endpoint (w : ℝ) : Fin 4 → Bool → Plane
  | 2, true | 0, false | 1, false => xy (w-1) 0
  | 3, false => xy (-1) w
  | _, _ => xy (-1) 0

def place4 (w : ℝ) (j : Fin 4) : Site → Plane := endpoint w j ∘ cut j

lemma dist_xy (x y x' y' : ℝ) :
    dist (xy x y) (xy x' y') = sqrt ((x' - x)^2 + (y' - y)^2) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  simp [xy, Fin.sum_univ_two, Real.dist_eq]

lemma endpoint_dist {w : ℝ} (hw : 0 ≤ w) (j : Fin 4) :
    dist (endpoint w j true) (endpoint w j false) = w := by
  fin_cases j <;> norm_num [endpoint, dist_xy] <;>
    ring_nf <;> exact Real.sqrt_sq hw

lemma common_pos {l G t : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    0 < common l G t := by unfold common; positivity

lemma weight4_nonneg {l G t : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    (j : Fin 4) : 0 ≤ weight4 l G t j := by
  apply div_nonneg _ (common_pos hl hG ht).le
  fin_cases j <;> simp [hl,hG,ht]

lemma weight4_sum {l G t : ℝ} (hw : common l G t ≠ 0) :
    (∑ j, weight4 l G t j) = 1 := by
  simp only [Fin.sum_univ_four,weight4,← add_div]
  exact div_self hw

lemma bary4 {l G t : ℝ} (hw : common l G t ≠ 0) :
    (∑ j, weight4 l G t j • place4 (common l G t) j) = coords l G t := by
  rw [Fin.sum_univ_four]
  funext i
  ext k
  cases i <;> fin_cases k <;>
    simp [coords,weight4,place4,endpoint,cut,PiLp.smul_apply] <;>
    field_simp <;> unfold common <;> ring

variable {F X : Type} [Field F] {L : Layout Site X} {T : X → F}

def CutRank (L : Layout Site X) (T : X → F) (j : Fin 4) (r : ℝ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (B : Matrix I J F)
    (f : X → I × J), (L.map (cut j)).Local ((Layout.atom true I).prod (.atom false J)) f ∧
      (∀ x, T x = B (f x).1 (f x).2) ∧ (B.rank : ℝ) ≤ exp r

variable {j : Fin 4} {r : ℝ} {I J : Type} [Fintype I] [Fintype J]

theorem CutRank.of_matrix (f : X → I) (g : X → J)
    (hf : (L.map (cut j)).At true f) (hg : (L.map (cut j)).At false g)
    {B : Matrix I J F} (he : ∀ x, T x = B (f x) (g x))
    (hb : (B.rank : ℝ) ≤ exp r) : CutRank L T j r := by
  refine ⟨I,J,inferInstance,inferInstance,B,fun x => (f x,g x),?_,he,hb⟩
  intro s x y h
  exact ⟨fun e => hf x y (e ▸ h), fun e => hg x y (e ▸ h)⟩

theorem CutRank.of_transpose (f : X → I) (g : X → J)
    (hf : (L.map (cut j)).At false f) (hg : (L.map (cut j)).At true g)
    {B : Matrix I J F} (he : ∀ x, T x = B (f x) (g x))
    (hb : (B.rank : ℝ) ≤ exp r) : CutRank L T j r := by
  exact CutRank.of_matrix g f hg hf (B := B.transpose) he (by rwa [Matrix.rank_transpose])

variable [Finite X] {R : UpperPrice F}

theorem CutRank.cheap {j : Fin 4} {r w : ℝ}
    (h : CutRank L T j r) (R : UpperPrice F) (hw : 0 ≤ w) :
    R.Cheap (L.map (place4 w j)) T (w * r) := by
  obtain ⟨I,J,_,_,B,f,hf,he,hb⟩ := h
  have hm := R.matrix_of_rank_le (endpoint w j true) (endpoint w j false) hb
  rw [endpoint_dist hw] at hm
  have hl := hf.map (endpoint w j)
  rw [Layout.map_prod, Layout.map_atom, Layout.map_atom] at hl
  rw [place4, Layout.map_comp]
  exact hm.of_pull f hl he

theorem four_cuts {l G t w ε : ℝ} {n : ℕ} {r : Fin 4 → ℝ}
    (hb : Barycentric R w n ε) (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    (hw : common l G t ≤ w) (hn : Nat.card X ≤ n)
    (hr : ∀ j, CutRank L T j (r j)) :
    R.Cheap (L.map (coords l G t)) T
      (r 0 + l * r 1 + G * r 2 + t * r 3 + ε) := by
  have hp := common_pos hl hG ht
  let D := common l G t
  let s (j : Fin 4) : Finset Plane := {endpoint D j true,endpoint D j false}
  have hs (j : Fin 4) : (L.map (place4 D j)).supp ⊆ (s j : Set Plane) := by
    rw [Layout.supp_map]
    rintro _ ⟨i,_,rfl⟩
    simp only [s, place4, Function.comp_apply, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    cases cut j i <;> simp
  have hd (j : Fin 4) : Flat.width (s j) ≤ w := by
    rw [show s j = {endpoint D j true,endpoint D j false} from rfl,
      Flat.Cap.width_pair, endpoint_dist hp.le]
    exact hw
  have ha := hb (L := L) (Y := T) (z := place4 D) (b := fun j => D*r j)
    (weight4_nonneg hl hG ht) (weight4_sum hp.ne')
    (fun j => (hr j).cheap R hp.le) (fun _ => Finset.insert_nonempty ..) hs hd hn
  have he : (∑ j, weight4 l G t j * (D * r j)) =
      r 0 + l * r 1 + G * r 2 + t * r 3 := by
    simp only [weight4,D,← mul_assoc,div_mul_cancel₀ _ hp.ne',Fin.sum_univ_four]
    simp
  rwa [bary4 hp.ne',he] at ha

end Singmaster.Price
end
end

end Src199

section Src200

section
noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat MeasureTheory
open scoped Classical RealInnerProductSpace

variable (l G t : ℝ)

def rect : Finset Plane :=
  {xy 0 t,xy l t,xy (l+G) t,xy (l+G) 0,xy 0 0}

def sites : Finset Plane := insert (xy (-1) 0) (rect l G t)

def tri : Finset Plane := {xy (-1) 0,xy l t,xy (l+G) 0}

@[simp] lemma mem_sites (i : Site) : coords l G t i ∈ sites l G t := by
  cases i <;> simp [sites,rect,coords]

lemma sites_supp {X : Type} (L : Layout Site X) :
    (L.map (coords l G t)).supp ⊆ ↑(sites l G t) := by
  rw [Layout.supp_map]
  rintro _ ⟨i,_,rfl⟩
  exact mem_sites _ _ _ _

@[simp] lemma sites_nonempty : (sites l G t).Nonempty := Finset.insert_nonempty ..

@[simp] lemma rect_nonempty : (rect l G t).Nonempty := Finset.insert_nonempty ..

@[simp] lemma tri_nonempty : (tri l G t).Nonempty := Finset.insert_nonempty ..

lemma inner_xy (x y : ℝ) (v : Plane) : ⟪xy x y,v⟫ = x * v 0 + y * v 1 := by
  simp [xy,PiLp.inner_apply,Fin.sum_univ_two]
  ring

variable {l G t}

private lemma supp_rect (hl : 0 ≤ l) (hG : 0 ≤ G) (t : ℝ) (v : Plane) :
    Cap.support (rect l G t) v =
    Cap.support {xy 0 t,xy 0 0} v + Cap.support {xy (l+G) 0,xy 0 0} v := by
  simp only [rect,Cap.ins (Finset.insert_nonempty ..),Cap.ins (Finset.singleton_nonempty _),
    Cap.support_one,inner_xy,zero_mul,zero_add,add_zero]
  rcases le_total 0 (v 0) with h|h
  · have h1 := mul_nonneg hl h
    have h2 := mul_nonneg hG h
    have h3 := mul_nonneg (add_nonneg hl hG) h
    simp only [add_mul] at *
    grind
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hl h
    have h3 := mul_nonpos_of_nonneg_of_nonpos (add_nonneg hl hG) h
    rw [max_eq_right h3,add_zero]
    grind

private lemma supp_sites (hl : 0 ≤ l) (hG : 0 ≤ G) (t : ℝ) (v : Plane) :
    Cap.support (sites l G t) v =
    Cap.support {xy (-1) 0,xy 0 t,xy 0 0} v +
      Cap.support {xy (l+G) 0,xy 0 0} v := by
  rw [sites,Cap.ins (rect_nonempty ..),supp_rect hl hG]
  simp only [Cap.ins (Finset.insert_nonempty ..),Cap.ins (Finset.singleton_nonempty _),
    Cap.support_one,inner_xy,zero_mul,zero_add,add_zero,neg_one_mul]
  rcases le_total 0 (v 0) with h|h
  · have h3 := mul_nonneg (add_nonneg hl hG) h
    grind
  · have h3 := mul_nonpos_of_nonneg_of_nonpos (add_nonneg hl hG) h
    grind

private lemma width_split {s u v : Finset Plane}
    (h : ∀ g, Cap.support s g = Cap.support u g + Cap.support v g) :
    width s = width u + width v := by
  rw [Cap.width_eq,Cap.width_eq,Cap.width_eq,←mul_add,
    ←integral_add (Cap.integrable _) (Cap.integrable _)]
  exact congrArg _ (integral_congr_ae (.of_forall h))

lemma width_rect (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    width (rect l G t) = l + G + t := by
  rw [width_split (supp_rect hl hG t),Cap.width_pair,Cap.width_pair,
    dist_xy,dist_xy]
  simp [-neg_add_rev,sqrt_sq ht,sqrt_sq (add_nonneg hl hG),add_comm t]

lemma width_sites (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    width (sites l G t) = 1 + l + G + (t + sqrt (1+t^2) - 1) / 2 := by
  rw [width_split (supp_sites hl hG t),Cap.width_triangle,perim3,Cap.width_pair,
    dist_xy,dist_xy,dist_xy,dist_xy]
  simp [-neg_add_rev,sqrt_sq ht,sqrt_sq (add_nonneg hl hG)]
  ring

lemma width_sites_le (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    width (sites l G t) ≤ common l G t := by
  rw [width_sites hl hG ht,common]
  have h : sqrt (1+t^2) ≤ 1+t := (sqrt_le_iff.mpr ⟨by positivity,by linarith⟩)
  linarith only [h]

lemma width_sites_pos (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    0 < width (sites l G t) := by
  rw [width_sites hl hG ht]
  linarith only [hl,hG,ht,sqrt_nonneg (1+t^2)]

lemma dist_AT (hl : 0 ≤ l) (hG : 0 ≤ G) (t : ℝ) :
    dist (coords l G t .A) (coords l G t .T) = 1 + l + G := by
  rw [coords,coords,dist_xy]
  simpa only [sub_self,pow_two (0:ℝ),zero_mul,add_zero,show l+G - -1 = 1+l+G by ring]
    using sqrt_sq (show 0 ≤ 1+l+G by positivity)

lemma dist_AL (l G t : ℝ) :
    dist (coords l G t .A) (coords l G t .L) = sqrt (1+t^2) := by
  simp [coords,dist_xy]

lemma dist_MT (l G t : ℝ) :
    dist (coords l G t .M) (coords l G t .T) = sqrt (G^2+t^2) := by
  simp [coords,dist_xy]

lemma dist_LM (hl : 0 ≤ l) (G t : ℝ) :
    dist (coords l G t .L) (coords l G t .M) = l := by
  simp [coords,dist_xy,sqrt_sq hl]

lemma width_tri (hl : 0 ≤ l) (hG : 0 ≤ G) (t : ℝ) :
    width (tri l G t) =
      (sqrt ((1+l)^2+t^2) + sqrt (G^2+t^2) + (1 + l + G))/2 := by
  change width {coords l G t .A,coords l G t .M,coords l G t .T} = _
  rw [Cap.width_triangle,perim3,dist_comm (coords l G t .T),dist_AT hl hG,dist_MT]
  simp [coords,dist_xy,add_comm l 1]

lemma detour (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hG : 0 ≤ G) (ht : t^2 ≤ 1) :
    1 + l + G + t^2 / 7 ≤ width (tri l G t) := by
  rw [width_tri hl hG]
  have h₁ : 1+l+2*t^2/7 ≤ sqrt ((1+l)^2+t^2) := by
    apply (le_sqrt (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hl' (sq_nonneg t),
      mul_le_mul_of_nonneg_left ht (sq_nonneg t),sq_nonneg t]
  have h₂ : G ≤ sqrt (G^2+t^2) := (le_sqrt hG (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg t))
  linarith only [h₁,h₂]

end Singmaster.Price
end
end

end Src200

section Src201

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open StackBound Real
open scoped Classical

variable {K α D E δ : Type} [Field K]

def maskL {S : Type} (A L M T : S) (α D E δ : Type) :
    Layout S (α × D × E × δ) :=
  (Layout.atom A α).prod ((Layout.atom L D).prod ((Layout.atom M E).prod (.atom T δ)))

def maskCarrier {R : Type} [Zero R] (f : D → α) (g : E → δ) (B : Matrix E D R)
    (x : α × D × E × δ) : R :=
  if x.1 = f x.2.1 ∧ x.2.2.2 = g x.2.2.1 then B x.2.2.1 x.2.1 else 0

def carry (l G t : ℝ) (α D E δ : Type) :=
  maskL (coords l G t .A) (coords l G t .L) (coords l G t .M) (coords l G t .T) α D E δ

def costAt (l G t x d y : ℝ) : ℝ :=
  sqrt (1+t^2)*x + l*d + sqrt (G^2+t^2)*y

variable {l G t x d y : ℝ}

lemma costAt_zero (hG : 0 ≤ G) : costAt l G 0 x d y = x + l*d + G*y := by
  simp [costAt,sqrt_sq hG]

lemma costAt_eq (hl : 0 ≤ l) (G t : ℝ) (α D δ : Type) :
    fee (coords l G t .A) (coords l G t .L) (coords l G t .M) (coords l G t .T) α D δ =
      costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) := by
  rw [fee,dist_AL,dist_MT,dist_LM hl]
  rfl

lemma small_shift {b : ℝ} (hb : 0 < b) (t : ℝ) :
    sqrt (b^2 + t^2) ≤ b + t^2 / (2*b) := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h : 2 * b * (t^2 / (2*b)) = t^2 := mul_div_cancel₀ _ (by positivity)
  nlinarith only [h,sq_nonneg (t^2/(2*b))]

theorem costAt_loss (hG : 0 < G) (hx : 0 ≤ x) (hy : 0 ≤ y) (l t d : ℝ) :
    costAt l G t x d y - costAt l G 0 x d y ≤ t^2 * (x/2 + y/(2*G)) := by
  rw [costAt_zero hG.le]
  have h1 : sqrt (1 + t^2) ≤ 1 + t^2 / 2 := by simpa using small_shift zero_lt_one t
  unfold costAt
  have h2 := mul_le_mul_of_nonneg_right (small_shift hG t) hy
  simp only [div_eq_mul_inv] at h2 ⊢
  linarith only [mul_le_mul_of_nonneg_right h1 hx,h2]

theorem mask_loss {X : ℝ} (hG : 0 < G) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ X) (hy' : y ≤ G/2 * X) (l t d : ℝ) :
    costAt l G t x d y - costAt l G 0 x d y ≤ t^2 * X := by
  refine (costAt_loss hG hx hy l t d).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hy'' : y / (2 * G) ≤ X / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hy'])
  linarith only [hy'',hx',hx]

section
variable (P : PlanePrice (trivAV K)) (A L M T : Plane)

private lemma val_wire_dist (A T : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire A T X) (wire X K) = ↑(dist A T * Real.log (Nat.card X)) := by
  rw [P.val_wire, Flat.Cap.width_pair]

private lemma retrieve [Finite α] [Fintype D] [Fintype E] [Finite δ]
    (mask : D → α) (out : E → δ) (e : Matrix E D K)
    {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (eqi : D ≃ α × I) (eqj : E ≃ δ × J)
    (hi : ∀ x, (eqi x).1 = mask x) (hj : ∀ y, (eqj y).1 = out y) :
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) ≤
      P.val (maskL A L M T α D E δ) (maskCarrier mask out e) +
      ↑(dist A L * Real.log (Nat.card I)) +
      ↑(dist M T * Real.log (Nat.card J)) := by
  rw [← val_wire_dist P, ← val_wire_dist P, ← P.val_tmul, ← P.val_tmul]
  refine P.val_le_of_pull_contract ((Layout.atom L D).prod (.atom M E))
    (fun ((x, y), u, v) =>
     (((mask x, u, v, out y), (eqi x).2, (eqi u).2), (eqj v).2, (eqj y).2))
    (fun _ => 1)
    ?_ (Layout.pure_const ..) (fun _ => trivAV_le_one _) ?_

  · rintro s z z' ⟨⟨hx, hy⟩, hu, hv⟩
    exact ⟨⟨⟨(fun h => congrArg mask (hx h)), hu, hv, (fun h => congrArg out (hy h))⟩,
      (fun h => congrArg (fun u => (eqi u).2) (hx h)),
      (fun h => congrArg (fun u => (eqi u).2) (hu h))⟩,
      (fun h => congrArg (fun v => (eqj v).2) (hv h)),
      (fun h => congrArg (fun v => (eqj v).2) (hy h))⟩
  · rintro ⟨x, y⟩
    rw [Finset.sum_eq_single (x, y)]
    · simp [maskCarrier, wire]
    · rintro ⟨u, v⟩ - h
      simp only [tmul_apply, maskCarrier, wire, ← hi, ← hj, mul_one]
      split
      · rename_i h₀
        split
        · rename_i h₁
          split
          · rename_i h₂
            exact (h (Prod.ext
              (eqi.injective (Prod.ext h₀.1 h₁)).symm
              (eqj.injective (Prod.ext h₀.2.symm h₂)))).elim
          · rw [mul_zero]
        · rw [mul_zero, zero_mul]
      · rw [zero_mul, zero_mul]
    · simp

private lemma val_inj [Finite D] [Nonempty D] [Fintype E]
    {e : Matrix E D K} (he : HasLeftInv e) :
    ↑(dist A T * Real.log (Nat.card D)) ≤
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) := by
  obtain ⟨q, hq⟩ := he
  rw [← val_wire_dist P]
  refine P.val_le_of_pull_contract (.atom T E)
    (fun ((x, _), i) => (x, i))
    (fun ((_, y), i) => q y i)
    (fun _ _ _ h => ⟨h.1.1, h.2⟩)
    (Layout.At.pure (s := T) (fun _ _ h => congrArg₂ q (h.1.2 rfl) (h.2 rfl)))
    (fun _ => trivAV_le_one _) ?_
  rintro ⟨x, y⟩
  simp only [wire]
  rw [eq_comm (a := x), ← Matrix.one_apply, ← hq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private lemma maskFlat [Finite α] [Nonempty α] [Finite D] [Nonempty D]
    [Fintype E] [Finite δ] [Nonempty δ]
    (path : dist A T = dist A L + dist L M + dist M T)
    {mask : D → α} {out : E → δ} {e : Matrix E D K}
    (hmask : Balanced mask) (hout : Balanced out)
    (hcard : Nat.card D = Nat.card E) (he : HasLeftInv e) :
    ↑(fee A L M T α D δ) ≤
    P.val (maskL A L M T α D E δ) (maskCarrier mask out e) := by
  obtain ⟨I, _, _, eqi, hi⟩ := hmask
  obtain ⟨J, _, _, eqj, hj⟩ := hout
  let := Fintype.ofFinite D
  have h := (val_inj P A T he).trans
    (retrieve P A L M T mask out e eqi eqj hi hj)
  suffices hlog : fee A L M T α D δ + dist A L * Real.log (Nat.card I) +
      dist M T * Real.log (Nat.card J) = dist A T * Real.log (Nat.card D) by
    rw [← hlog, WithBot.coe_add, WithBot.coe_add] at h
    simpa only [WithBot.add_le_add_iff_right (WithBot.coe_ne_bot)] using h
  unfold fee
  rw [path, add_mul, add_mul]
  have li : Real.log (Nat.card D) = Real.log (Nat.card α) + Real.log (Nat.card I) := by
    rw [Nat.card_congr eqi, Nat.card_prod, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  have lj : Real.log (Nat.card D) = Real.log (Nat.card δ) + Real.log (Nat.card J) := by
    rw [hcard, Nat.card_congr eqj, Nat.card_prod, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  linear_combination -dist A L * li - dist M T * lj

end

variable (P : PlanePrice (trivAV K)) [Finite α] [Finite D] [Fintype E] [Finite δ]
  {f : D → α} {g : E → δ} {B : Matrix E D K}

lemma mask_upper [Nonempty α] [Nonempty D] [Nonempty δ]
    (A L M T : Plane) (f : D → α) (g : E → δ) (B : Matrix E D K) :
    P.val (maskL A L M T α D E δ) (maskCarrier f g B) ≤ ↑(fee A L M T α D δ) := by
  unfold fee
  rw [WithBot.coe_add, WithBot.coe_add, ← val_wire_dist P,
    ← val_wire_dist P, ← val_wire_dist P, ← P.val_tmul, ← P.val_tmul]
  let := Fintype.ofFinite D
  refine P.val_le_of_pull_contract (.atom M D)
    (fun ((a, x, y, b), z) => (((a,f x),(x,z)),(g y,b)))
    (fun ((_,_,y,_),z) => B y z)
    ?_ (Layout.At.pure (s := M) ?_) (fun _ => trivAV_le_one _) ?_
  · rintro s p q ⟨⟨ha,hx,hy,hb⟩,hz⟩
    exact ⟨⟨⟨ha,fun h => congrArg f (hx h)⟩,hx,hz⟩,fun h => congrArg g (hy h),hb⟩
  · rintro ⟨⟨a,x,y,b⟩,z⟩ ⟨⟨a',x',y',b'⟩,z'⟩ ⟨⟨_,_,hy,_⟩,hz⟩
    exact congrArg₂ B (hy rfl) (hz rfl)
  · rintro ⟨a,x,y,b⟩
    rw [Finset.sum_eq_single x]
    · by_cases ha : a = f x <;> by_cases hb : b = g y <;>
        simp [wire,maskCarrier, ha, hb, Ne.symm]
    · intro z _ hz
      simp [wire,Ne.symm hz]
    · simp

private lemma reflect_min {A b : ℝ} {f : ℝ → ℝ} (hb : 0 ≤ b)
    (hj : ∀ r : ℝ, 0 < r → f 0 ≤ r/(r+1) * f 1 + 1/(r+1) * f (-r))
    (hA : A ≤ f 0) (hB : ∀ r, f (-r) ≤ A + r^2*b) :
    A ≤ f 1 := by
  by_contra! h
  let r := (A - f 1)/(b+1)
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have he : r*b < A - f 1 := by
    have h := div_mul_cancel₀ (A - f 1) (by positivity : b+1 ≠ 0)
    change r * (b + 1) = A - f 1 at h
    nlinarith only [hr,h]
  have h1 := hA.trans (hj r hr)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div 1,←add_div,le_div_iff₀ (by positivity)] at h1
  nlinarith only [h1,hB r,mul_lt_mul_of_pos_left he hr]

private lemma reflect_bound (Z : α × D × E × δ → K) (l G t r : ℝ) (hr : 0 < r) :
    P.real (carry l G 0 α D E δ) Z ≤
      r/(r+1) * P.real (carry l G t α D E δ) Z +
      1/(r+1) * P.real (carry l G (-r*t) α D E δ) Z := by
  have hsum : r/(r+1) + 1/(r+1) = 1 := by rw [←add_div,div_self (by positivity)]
  have h := (P.convexOn_real (maskL (0 : Fin 4) 1 2 3 α D E δ) Z).2
    (Set.mem_univ ![xy (-1) 0,xy 0 t,xy l t,xy (l+G) 0])
    (Set.mem_univ ![xy (-1) 0,xy 0 (-r*t),xy l (-r*t),xy (l+G) 0])
    (by positivity : 0 ≤ r/(r+1)) (by positivity : 0 ≤ 1/(r+1)) hsum
  have hid (z : Plane) : (r/(r+1)) • z + (1/(r+1)) • z = z := by
    rw [← add_smul,hsum,one_smul]
  have hxy (x : ℝ) :
      (r/(r+1)) • xy x t + (1/(r+1)) • xy x (-r*t) = xy x 0 := by
    ext i
    fin_cases i
    · change r / (r + 1) * x + 1 / (r + 1) * x = x
      rw [←add_mul,hsum,one_mul]
    · change r / (r + 1) * t + 1 / (r + 1) * (-r*t) = 0
      field_simp; ring
  simpa [-one_div,-neg_mul,carry,coords,maskL,Layout.map_prod,Layout.map_atom,hid,hxy] using h

theorem mask_lower [Nonempty α] [Nonempty D] [Nonempty δ]
    (hl : 0 ≤ l) (hG : 0 < G) (t : ℝ)
    (hf : StackBound.Balanced f) (hg : StackBound.Balanced g)
    (hc : Nat.card D = Nat.card E) (hr : StackBound.HasLeftInv B) :
    ↑(costAt l G 0 (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ))) ≤
      P.val (carry l G t α D E δ) (maskCarrier f g B) := by
  have path : dist (coords l G 0 .A) (coords l G 0 .T) =
      dist (coords l G 0 .A) (coords l G 0 .L) +
      dist (coords l G 0 .L) (coords l G 0 .M) +
      dist (coords l G 0 .M) (coords l G 0 .T) := by
    simp [dist_AT hl hG.le,dist_AL,dist_LM hl,dist_MT,sqrt_sq hG.le]
  have flat0 := maskFlat P _ _ _ _ path hf hg hc hr
  rw [costAt_eq hl] at flat0
  have hn : maskCarrier f g B ≠ 0 := by
    intro h
    change maskCarrier f g B = 0 at h
    rw [h,P.val_zero] at flat0
    exact WithBot.coe_ne_bot (bot_unique flat0)
  rw [P.val_eq_real _ hn,WithBot.coe_le_coe]
  rw [P.val_eq_real _ (show maskCarrier f g B ≠ 0 from hn),WithBot.coe_le_coe] at flat0
  let x := log (Nat.card α)
  let y := log (Nat.card δ)
  let d := log (Nat.card D)
  have hx : 0 ≤ x := log_natCast_nonneg _
  have hy : 0 ≤ y := log_natCast_nonneg _
  have hmin := reflect_min (A := costAt l G 0 x d y) (b := t^2*(x/2+y/(2*G)))
    (f := fun s => P.real (carry l G (s*t) α D E δ) (maskCarrier f g B))
    (by positivity) (fun r hr => by simpa using reflect_bound P (maskCarrier f g B) l G t r hr)
    (by simpa only [zero_mul] using! flat0)
  rw [← one_mul t]
  apply hmin
  intro r
  have h := mask_upper P (coords l G (-r*t) .A) (coords l G (-r*t) .L)
    (coords l G (-r*t) .M) (coords l G (-r*t) .T) f g B
  rw [P.val_eq_real _ hn,WithBot.coe_le_coe,costAt_eq hl] at h
  refine h.trans ?_
  change costAt l G (-r*t) x d y ≤ costAt l G 0 x d y + r^2 * (t^2 * (x/2+y/(2*G)))
  linarith only [costAt_loss hG hx hy l (-r*t) d]

end Singmaster.Price
end

end Src201
