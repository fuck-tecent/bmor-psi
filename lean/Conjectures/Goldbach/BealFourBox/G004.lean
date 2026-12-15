import Mathlib
import Conjectures.Goldbach.BealFourBox.A001
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B008
import Conjectures.Goldbach.BealFourBox.G000
import Conjectures.Goldbach.BealFourBox.G002
import Conjectures.Goldbach.BealFourBox.G003
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithAdelicDefs
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceJoint
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Gauss.Coefficients
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
def poly (a : Arena A B) (p : PriceAt B) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (w : ν → ℝ) :=
  p.price.real L (a.eval w ∘ P)
variable {P : X → MvPolynomial ν A} {L : Layout Plane X}
structure PowerCoeff (L : Layout Plane X) (P : X → MvPolynomial ν A)
    (ε : ℝ) (n : ℕ) (d : ν →₀ ℕ) : Prop where
  pos : 0 < n
  ne : coeff (tpow P n) d ≠ 0
  le {B : Type} [Field B] {a : Arena A B} {p : PriceAt B} (hg : Good a p) (w) :
    p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) d) - wt d w ≤
      n * poly a p L P w + n * ε
omit [Finite ν] [Finite X] in
theorem int_coeff_pow (hi : ∀ x, P x ∈ intPoly ν A) (n : ℕ) (d : ν →₀ ℕ)
    (x : Fin n → X) : IsIntegral ℤ (coeff (tpow P n) d x) :=
  intPoly_coeff ((intPoly ν A).prod_mem fun _ _ => hi _) _
omit [Finite ν] [Finite X] in
private theorem eval_pow (f : MvPolynomial ν A →+* B) (n : ℕ) :
    f ∘ tpow P n = tpow (f ∘ P) n := by
  funext x; simp [tpow, tpi]
private theorem small_overhead (P : X → MvPolynomial ν A) {c ε : ℝ}
    (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ D : Finset (ν →₀ ℕ),
      (∀ x, (tpow P n x).support ⊆ D) ∧ c * Real.log D.card ≤ n * ε := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite ν
  let m := Finset.univ.sup fun x => (P x).totalDegree
  let k : ℝ := Fintype.card ν
  have hl := (tendsto_log_linear m (by positivity)).const_mul (c*k)
  rw [mul_zero] at hl
  obtain ⟨n,hn,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and (hl.eventually_le_const hε)).exists
  let D := Finset.univ.biUnion fun x => (tpow P n x).support
  refine ⟨n,hn,D,fun x d hd => Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hd⟩, ?_⟩
  rcases D.eq_empty_or_nonempty with hd | hd
  · rw [hd, Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
  have hcard : D.card ≤ (n*m+1)^Fintype.card ν := by
    apply Finsupp.card_le_of_degree_le
    intro d hd
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hd
    calc
      _ ≤ (tpow P n x).totalDegree := MvPolynomial.degree_le_totalDegree hx
      _ ≤ ∑ j, (P (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j : Fin n, m := Finset.sum_le_sum fun j _ =>
        Finset.le_sup (f := fun y => (P y).totalDegree) (Finset.mem_univ (x j))
      _ = _ := by simp
  rw [← mul_div_assoc, mul_assoc, div_le_iff₀' (by positivity)] at hl
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ hc
  unfold k
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hd.card_pos) (by exact_mod_cast hcard)
omit [Finite ν] in
private theorem expand_price (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j))
    (hn : MvPolynomial.eval₂Hom e z ∘ P ≠ 0)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {D : Finset (ν →₀ ℕ)} (hD : ∀ x, (P x).support ⊆ D) :
    ∃ d, coeff P d ≠ 0 ∧
      p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real L (e ∘ coeff P d) - wt d w + Flat.width s * Real.log D.card := by
  have dec : MvPolynomial.eval₂Hom e z ∘ P =
      ∑ d : D, mon d.val z • (e ∘ coeff P d.val) := by
    funext x
    rw [Finset.sum_apply]
    exact expand (hD x) _ _
  rw [dec] at hn
  obtain ⟨d,hne,h⟩ := p.price.exists_term_real hs hL hn
  have hd : e ∘ coeff P d.val ≠ 0 := fun h => hne (by rw [h, smul_zero])
  have hz' : mon d.val z ≠ 0 := fun h => hne (by rw [h, zero_smul])
  rw [← dec, real_smul _ _ hz' hd, Fintype.card_coe,
    mon_radius (f := p.av) (w := -w) hz, Real.log_exp, map_neg] at h
  refine ⟨_, fun hh => hd (by rw [hh]; funext; exact map_zero _), ?_⟩
  rwa [sub_eq_neg_add]
theorem extract_eval (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j))
    (L : Layout Plane X)
    (hne : MvPolynomial.eval₂Hom e z ∘ P ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n d, PowerCoeff L P ε n d ∧
      n * p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real (L.pow n) (e ∘ coeff (tpow P n) d) - wt d w + n * ε := by
  classical
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨n,hn,D,hD,hsmall⟩ := small_overhead P (p.price.width_nonneg _ hs) hε
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨d,hd,h⟩ := expand_price p e z w hz (by rw [eval_pow]; exact tpow_ne_zero hne n)
    hs hL' hD
  rw [eval_pow, real_tpow _ _ hne] at h
  refine ⟨n,d,⟨hn,hd,?_⟩, h.trans (by gcongr)⟩
  have hP : P ≠ 0 := fun h => hne (by rw [h]; funext; exact map_zero _)
  intro B' _ a q hg w'
  have h' := hg.lower w' hs hL' hD hd
  rw [eval_pow, real_tpow _ _ (eval_ne (hg.inj w') hP)] at h'
  exact h'.trans (add_le_add le_rfl hsmall)
variable {a b : Arena A B} {p q : PriceAt B}
theorem Good.extract (hg : Good a p) (L : Layout Plane X)
    (hP : P ≠ 0) (w : ν → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n d, PowerCoeff L P ε n d ∧
      n * poly a p L P w ≤
      p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) d) - wt d w + n * ε :=
  extract_eval p a.emb (a.x w) w (hg.generic.av_x w) L (eval_ne (hg.inj w) hP) hε
theorem Dominates.eval (h : Dominates a p b q) (hg : Good a p) (L : Layout Plane X)
    (hi : ∀ x, P x ∈ intPoly ν A)
    (z : ν → B) (w : ν → ℝ) (hz : ∀ j, q.av (z j) = Real.exp (-w j))
    (hne : MvPolynomial.eval₂Hom b.emb z ∘ P ≠ 0) :
    q.price.real L (MvPolynomial.eval₂Hom b.emb z ∘ P) ≤ poly a p L P w := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,d,e,h₁⟩ := extract_eval _ _ _ _ hz L hne (half_pos hε)
  have h₂ := h (L.pow n) (int_coeff_pow hi n d)
  have h₃ := e.le hg w
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr e.pos)
  linarith only [h₁, h₂, h₃]
theorem Dominates.poly_le (h : Dominates a p b q) (hp : Good a p) (hq : Good b q)
    (L : Layout Plane X) (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) (w : ν → ℝ) :
    poly b q L P w ≤ poly a p L P w :=
  h.eval hp L hi _ _ (hq.generic.av_x w) (eval_ne (hq.inj w) hP)
theorem Good.scale (h : Good a p) {g : ℝ} (hg : 0 < g) :
    Good (a.scale g) (p.scale hg) where
  inj w := h.inj _
  generic := h.generic.scale hg
  lower := by
    classical
    intro ν X _ _ w L s hs hL P D hD d hd
    have hm : (L.map (g • ·)).supp ⊆ (s.image (g • ·) : Set Plane) := by
      rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
    have h' := h.lower (g • w) (hs.image _) hm hD hd
    rw [map_smul, smul_eq_mul, width_scale _ hg.le] at h'
    rw [PriceAt.scale_real, PriceAt.scale_real, Arena.scale_eval, Arena.scale_emb]
    apply le_of_mul_le_mul_left _ hg
    rwa [mul_sub, mul_inv_cancel_left₀ hg.ne', mul_add, mul_inv_cancel_left₀ hg.ne',
      ← mul_assoc]
end OAI.NumberTheory.Beal.Gauss
end
end
end

-- OAI.NumberTheory.Beal.Gauss.TensorTrials
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis
variable {A B ν X : Type} [Field A] [Field B]
    (T : Trial A ν X)
abbrev gears : Fam (MvPolynomial ν A) X :=
  Fam.tpi (fun s => .atom (T.site s) (T.coeff s))
theorem gears_unit : ∃ k, ∀ x, T.gears.coeff x k = 1 := by
  choose k hk using T.unit
  exact ⟨k, fun x => Finset.prod_eq_one (fun s _ => hk s x)⟩
variable [Finite X] (R : Rows X) (r : ℝ)
def listen : View Plane X := T.tap ⊔ R.backs r
omit [Finite X] in
theorem listen_sep : (T.listen R r).Separates := fun _ _ h =>
  T.sep _ _ fun a => (h a).1
def tape : Fam (MvPolynomial ν A) X :=
  (Fam.view _ (T.listen R r)).tmul T.gears
variable {n : ℕ}
def batchTape (s : Finset (Fin n → X)) :=
  (T.tape R r).batch s
theorem tape_ne [Nonempty X] : (T.tape R r).total ≠ 0 := by
  obtain ⟨k,hk⟩ := T.gears_unit
  let x : X := Classical.ofNonempty
  unfold tape
  refine Function.ne_iff.mpr ⟨((T.listen R r).encode x, k), ?_⟩
  rw [Fam.total_view_tmul_encode _ (T.listen_sep R r), hk]
  exact one_ne_zero
theorem batchTape_ne {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    (T.batchTape R r s).total ≠ 0 := by
  obtain ⟨w,hw⟩ := hs
  obtain ⟨k,hk⟩ := T.gears_unit
  unfold batchTape tape
  refine Function.ne_iff.mpr ⟨(fun i => ((T.listen R r).encode (w i), k)), ?_⟩
  rw [Fam.total_batch_encode _ (T.listen_sep R r) w hw (fun _ => k)]
  rw [Finset.prod_eq_one (fun i _ => hk (w i))]
  exact one_ne_zero
theorem tape_coeff_int (x : X) (i) : (T.tape R r).coeff x i ∈ intPoly ν A := by
  refine (intPoly ν A).mul_mem ?_ ((intPoly ν A).prod_mem (fun s _ => T.integral s _ _))
  simp only [Fam.view, Fam.basis]
  split
  · exact (intPoly ν A).one_mem
  · exact (intPoly ν A).zero_mem
theorem tape_int (i) : (T.tape R r).total i ∈ intPoly ν A := by
  let := Fintype.ofFinite X
  rw [Fam.total_apply]
  exact (intPoly ν A).sum_mem fun _ _ => T.tape_coeff_int ..
theorem batchTape_int (s : Finset (Fin n → X)) (i) :
    (T.batchTape R r s).total i ∈ intPoly ν A := by
  rw [Fam.total_apply]
  refine (intPoly ν A).sum_mem fun w _ => ?_
  change ∏ j, (T.tape R r).coeff (w.val j) (i j) ∈ _
  exact (intPoly ν A).prod_mem fun _ _ => T.tape_coeff_int ..
variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)
omit [Finite X] in
theorem gears_gen :
    (∑ s, (T.leg a p w s).atSite (T.site s)).Gen (T.gears.mapCoeff (a.eval w)) := by
  refine (Body.gen_sum fun s => (T.gen_leg a p w s).atSite (T.site s)).reindex
    (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  intro x i
  exact (map_prod (a.eval w) _ _).symm
theorem tape_gen : ((T.body a p w).backed R r).Gen
    ((Fam.view _ (T.listen R r)).tmul (T.gears.mapCoeff (a.eval w))) := by
  rw [Body.backed, body, add_right_comm, ← Body.view_sup]
  exact (Body.view_gen _ _).add (T.gears_gen ..)
variable [Costs]
theorem tape_ord :
    ((T.body a p w).backed R r).ord =
    poly a p (T.tape R r).lay (T.tape R r).total w := by
  rw [Costs.ord_eq (T.tape_gen ..)]
  exact congrArg (p.price.real (T.tape R r).lay)
    (funext fun _ => Fam.total_view_tmul_map T.gears (a.eval w) _)
theorem batchTape_ord (s : Finset (Fin n → X)) :
    (((T.body a p w).backed R r).batch s).ord =
    poly a p (T.batchTape R r s).lay (T.batchTape R r s).total w := by
  rw [Costs.ord_eq ((T.tape_gen ..).batch s)]
  exact congrArg (p.price.real (T.batchTape R r s).lay)
    (funext fun _ => Fam.total_batch_map T.gears (a.eval w) s _)
end OAI.NumberTheory.Beal.Gauss.Trial
end
end
end

-- OAI.NumberTheory.Beal.Gauss.Arch
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {A K ν X : Type} [Field A] [Field K]
    {i : K →+* A}
private theorem pow_opp (m n : ℕ) (h : m ≠ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m = -(z ^ n) := by
  wlog h' : n < m generalizing m n
  · obtain ⟨z,hz,e⟩ := this n m h.symm ((le_of_not_gt h').lt_of_ne h)
    exact ⟨_,hz,by rw [e, neg_neg]⟩
  have hn : 0 < m - n := by omega
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  refine ⟨z, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [← norm_pow, e]; simp
  · rw [← Nat.sub_add_cancel h'.le, pow_add, e, neg_one_mul]
private theorem mon_opp (d e : ν →₀ ℕ) (h : d ≠ e) :
    ∃ g : ν → ℂ, (∀ j, ‖g j‖ = 1) ∧ mon d g = -mon e g := by
  classical
  have : ∃ j, d j ≠ e j := by
    by_contra! hg
    exact h (Finsupp.ext hg)
  obtain ⟨j,hj⟩ := this
  obtain ⟨z,hz,p⟩ := pow_opp _ _ hj
  let g (x : ν) := if x = j then z else 1
  refine ⟨g, fun x => by unfold g; split <;> simp [hz], ?_⟩
  have val (m : ν →₀ ℕ) : mon m g = z ^ m j := by
    rw [mon, Finsupp.prod, Finset.prod_eq_single j]
    · simp [g]
    · intro x _ hx; simp [g, hx]
    · intro h; simp only [Finsupp.mem_support_iff, not_not] at h; simp [h]
  rw [val, val, p]
private theorem cauchy_aux [Fintype X]
    (r : ν → ℝ) (d : ν →₀ ℕ) (s : Finset (ν →₀ ℕ)) (hd : d ∈ s)
    (C : ℝ) (a : (ν →₀ ℕ) → X → ℂ)
    (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
      ∑ x, ‖∑ e ∈ s, mon e z * a e x‖ ≤ C) :
    Real.exp (wt d r) * ∑ x, ‖a d x‖ ≤ C := by
  classical
  induction s using Finset.strongInductionOn generalizing a C with
  | _ s ih =>
  by_cases hs : ∃ e ∈ s, e ≠ d
  · obtain ⟨e,he,hed⟩ := hs
    obtain ⟨g,hg,hge⟩ := mon_opp _ _ hed
    let b (m : ν →₀ ℕ) (x : X) := (mon d g + mon m g) * a m x
    have ng : ‖mon d g‖ = 1 := by simp [mon, Finsupp.prod, norm_prod, hg]
    have nb (x) : ‖b d x‖ = 2 * ‖a d x‖ := by
      unfold b; rw [← two_mul, norm_mul, norm_mul, ng]; norm_num
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [mul_left_comm 2, Finset.mul_sum]
    simp_rw [← nb]
    refine ih _ (Finset.erase_ssubset he) (Finset.mem_erase.mpr ⟨hed.symm,hd⟩) _ _ ?_
    intro z hz
    have hz' (j) : ‖(g*z) j‖ = Real.exp (r j) := by simp [hg, hz]
    rw [two_mul]
    apply le_trans _ (add_le_add (h z hz) (h _ hz'))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have calc1 :
        ∑ m ∈ s.erase e, mon m z * b m x =
          mon d g * ∑ m ∈ s, mon m z * a m x + ∑ m ∈ s, mon m (g*z) * a m x := by
      rw [Finset.sum_erase_eq_sub he, show b e x = 0 by simp [b, hge], mul_zero, sub_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [mon_mul]; dsimp only [b]; ring
    rw [calc1]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul, ng, one_mul])
  · push Not at hs
    have : s = {d} := by ext; simp; exact ⟨hs _, by rintro rfl; exact hd⟩
    subst s
    let z : ν → ℂ := fun j => Real.exp (r j)
    have hz (j) : ‖z j‖ = Real.exp (r j) := by simp [z]
    have nz : ‖mon d z‖ = Real.exp (wt d r) := mon_radius (f := normHom) (x := z) hz d
    simpa [norm_mul, nz, Finset.mul_sum] using h z hz
variable [Fintype X]
def anorm (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :=
  ∑ x, ‖MvPolynomial.eval₂Hom σ z (P x)‖
theorem anorm_nonneg (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :
    0 ≤ anorm σ z P := Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem anorm_tpi {J : Type} [Fintype J] [DecidableEq J] (σ : A →+* ℂ)
    (z : ν → ℂ) (P : J → X → MvPolynomial ν A) :
    anorm σ z (tpi P) = ∏ j, anorm σ z (P j) := by
  unfold anorm
  rw [Fintype.prod_sum]
  simp [tpi, norm_prod]
theorem anorm_tpow (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) (n : ℕ) :
    anorm σ z (tpow P n) = anorm σ z P ^ n := by
  simp [tpow, anorm_tpi]
def PolyArch (i : K →+* A) (P : X → MvPolynomial ν A)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    anorm σ z P ≤ Real.exp (M (σ.comp i))
variable {P : X → MvPolynomial ν A} {r : (K →+* ℂ) → ν → ℝ} {M : (K →+* ℂ) → ℝ}
theorem PolyArch.pow (h : PolyArch i P r M) (n : ℕ) :
    PolyArch i (tpow P n) r (fun σ => n * M σ) := by
  intro σ z hz
  rw [anorm_tpow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (anorm_nonneg ..) (h σ z hz) n
theorem PolyArch.cauchy (h : PolyArch i P r M) (d : ν →₀ ℕ) :
    Arch i (coeff P d) (fun σ => M σ - wt d (r σ)) := by
  classical
  intro σ
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  let s := insert d (Finset.univ.biUnion fun x => (P x).support)
  have hs (x) : (P x).support ⊆ s := fun _ hx => Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩)
  apply cauchy_aux _ d s (Finset.mem_insert_self ..) _ (fun e x => σ (coeff P e x))
  intro z hz
  apply le_trans _ (h σ z hz)
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  rw [expand (hs x), ← Finset.sum_attach s]
  rfl
end OAI.NumberTheory.Beal.Gauss
end
end
end

-- OAI.NumberTheory.Beal.Gauss.PolynomialFormula
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators
structure Params (K ν : Type) [Field K] [NumberField K] where
  V : Finset (FinPlace K)
  t : ℝ
  ht : 0 < t
  w : ν → ℝ
  w₁ : (K →+* ℂ) → ν → ℝ
  w₂ : (K →+* ℂ) → ν → ℝ
  q : ℝ
  hq : 0 ≤ q
variable {K A ν : Type} [Field K] [NumberField K] [Field A]
  {i : K →+* A}
def Params.radius (d : Params K ν) (σ : K →+* ℂ) (j : ν) :=
  (d.w₁ σ j - d.w j + d.q * (d.w₂ σ j - d.w j)) / d.t
abbrev Profile (S : GHZSystem i) (ν : Type) :=
  PriceAt S.B → (ν → ℝ) → ℝ
def PolynomialFormula (S : GHZSystem i) (d : Params K ν)
    (M : (K →+* ℂ) → ℝ) (f : Profile S ν) (c : ℝ) : Prop :=
  ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s => c - f (S.lab s) d.w) ≤
    𝔼 σ, (d.t * M σ + (f S.cold (d.w₁ σ) - c) + d.q * (f S.cold (d.w₂ σ) - c))
variable {S : GHZSystem i} {d : Params K ν} {M : (K →+* ℂ) → ℝ}
variable {f g : Profile S ν} {c b : ℝ}
def Bounded (S : GHZSystem i) (f : Profile S ν) :=
  ∀ v t w, Mean.Bdd (fun s : S.Ω v t => f (S.lab s) w)
theorem PolynomialFormula.transfer (hs : Core S) {n : ℝ} (hn : 0 < n)
    (h : PolynomialFormula S d (fun σ => n * M σ) g b) (hg : Bounded S g) (hf : Bounded S f)
    (hfg : ∀ (p : PriceAt S.B), Good S.arena p → ∀ w,
      g p w - b ≤ n * (f p w - c)) : PolynomialFormula S d M f c := by
  unfold PolynomialFormula at *
  apply le_of_mul_le_mul_left _ hn
  refine le_trans ?_ (h.trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm n, ← Mean.mul]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    apply Mean.mono _ (((Mean.Bdd.const _).sub (hf _ _ _)).smul n)
      ((Mean.Bdd.const _).sub (hg _ _ _))
    intro s
    change n * (c - _) ≤ b - _
    rw [← neg_sub, mul_neg, ← neg_sub (g _ _), neg_le_neg_iff]
    exact hfg _ (hs.good s) _
  · rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ => ?_
    rw [mul_add, mul_add, mul_left_comm n d.t, mul_left_comm n d.q]
    exact add_le_add (add_le_add le_rfl (hfg _ hs.cold_good _))
      (mul_le_mul_of_nonneg_left (hfg _ hs.cold_good _) d.hq)
theorem pf_limit {I : Type} (l : Filter I) [l.NeBot]
    (R : I → (K →+* ℂ) → ℝ) (F : I → Profile S ν) (C : I → ℝ)
    (hR : ∀ σ, Tendsto (fun j => R j σ) l (𝓝 (M σ)))
    (hF : ∀ w, Tendsto (fun j => F j S.cold w) l (𝓝 (f S.cold w)))
    (hv : ∀ v, Tendsto (fun j => S.mean v d.t (fun s => F j (S.lab s) d.w)) l
      (𝓝 (S.mean v d.t (fun s => f (S.lab s) d.w))))
    (hC : Tendsto C l (𝓝 c))
    (h : ∀ᶠ j in l, PolynomialFormula S d (R j) (F j) (C j)) : PolynomialFormula S d M f c := by
  simp only [PolynomialFormula, Mean.sub, Mean.const, Finset.expect] at *
  refine le_of_tendsto_of_tendsto ?_ ?_ h
  · exact tendsto_finsetSum _ fun v _ => (hC.sub (hv v)).const_mul _
  · exact (tendsto_finsetSum _ fun σ _ =>
      (((hR σ).const_mul _).add ((hF _).sub hC)).add (((hF _).sub hC).const_mul _)
      ).const_smul _
theorem pf_eps (R : ℝ → (K →+* ℂ) → ℝ)
    (hR : ∀ σ, Tendsto (fun ε => R ε σ) (𝓝[>] 0) (𝓝 (M σ)))
    (h : ∀ ε, 0 < ε → PolynomialFormula S d (R ε) f (c - ε)) : PolynomialFormula S d M f c := by
  refine pf_limit (𝓝[>] 0) R (fun _ => f) (fun ε => c - ε) hR
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) ?_ ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.const_sub c
  · exact eventually_nhdsWithin_of_forall h
namespace GHZSystem
variable {X : Type} [Finite X]
def monProf (S : GHZSystem i) (L : Layout Plane X)
    (T : X → A) (m : ν →₀ ℕ) : Profile S ν :=
  fun p w => p.price.real L (S.arena.emb ∘ T) - wt m w
def polyProf (S : GHZSystem i) [Finite ν] (L : Layout Plane X)
    (P : X → MvPolynomial ν A) : Profile S ν :=
  fun p => poly S.arena p L P
end GHZSystem
namespace Core
variable (hs : Core S)
include hs
variable {X : Type} {T : X → A} (L : Layout Plane X) (m : ν →₀ ℕ)
    {P : X → MvPolynomial ν A}
theorem bdd_real [Finite X] (T : X → S.B) (v t) :
    Mean.Bdd (fun s : S.Ω v t => (S.lab s).price.real L T) := by
  obtain ⟨_,_,_,hc⟩ := hs.regular v t
  exact Mean.bdd_of_continuous (hc L T)
theorem bounded_mon [Finite X] : Bounded S (S.monProf L T m) :=
  fun v t _ => (hs.bdd_real L _ v t).sub (.const _)
theorem bounded_poly [Finite X] [Finite ν] : Bounded S (S.polyProf L P) :=
  fun v t _ => hs.bdd_real L _ v t
variable [Fintype X]
theorem pf_mon (hne : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (ha : Arch i T (fun σ => M σ - wt m (d.radius σ))) :
    PolynomialFormula S d M (S.monProf L T m) (S.monProf L T m S.cold d.w) := by
  simp only [PolynomialFormula, GHZSystem.monProf, sub_sub_sub_cancel_right]
  apply (hs.pf L hne hi ha _ d.ht).trans_eq
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun σ _ => ?_
  have hr : d.t • d.radius σ = d.w₁ σ - d.w + d.q • (d.w₂ σ - d.w) := by
    funext j; simp [Params.radius, mul_div_cancel₀ _ d.ht.ne']
  rw [mul_sub, ← smul_eq_mul d.t (wt m _), ← map_smul, hr,
    map_add, map_sub, map_smul, map_sub, smul_eq_mul]
  ring
theorem pf_poly [Finite ν] (hne : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    (ha : PolyArch i P d.radius M) :
    PolynomialFormula S d M (S.polyProf L P) (S.polyProf L P S.cold d.w) := by
  apply pf_eps (fun _ => M) (fun _ => tendsto_const_nhds)
  intro ε hε
  obtain ⟨n,m,e,h⟩ := hs.cold_good.extract L hne d.w (half_pos hε)
  refine PolynomialFormula.transfer hs (Nat.cast_pos.mpr e.pos)
    (hs.pf_mon (L.pow n) m e.ne (int_coeff_pow hi n m) ((ha.pow n).cauchy m))
    (hs.bounded_mon _ _) (hs.bounded_poly _) ?_
  intro p hp w
  dsimp only [GHZSystem.monProf, GHZSystem.polyProf]
  linarith only [h, e.le hp w]
end Core
end OAI.NumberTheory.Beal.Gauss
end
end
end

-- OAI.NumberTheory.Beal.Gauss.Mirror
section
section
namespace OAI.NumberTheory.Beal.Gauss
open Cone Body OAI.NumberTheory.ExtendedRiemannHypothesis
variable {X : Type} [Finite X]
theorem slide_view (L : PriceModel) (V : View Plane X)
    (f g : Plane → Plane) (t : ℝ) :
    Slide t (view L (V.map f)) (view L (V.map g))
      (view L (V.map (fun x => (1-t) • f x + t • g x))) := by
  let := V.finite_supp.fintype
  have dec : V = .join (fun a : V.supp => .copy a.val (fun x => V.encode x a)) := by
    refine View.ext fun a x y => ?_
    rw [View.rel_join]
    constructor
    · rintro h ⟨b,_⟩ he
      change a = b at he
      subst b
      exact (V.rel_layout_encode _ _ _).mpr h
    · intro h
      by_cases ha : a ∈ V.supp
      · exact (V.rel_layout_encode _ _ _).mp (h ⟨a,ha⟩ rfl)
      · exact V.rel_of_notMem ha x y
  rw [dec]
  simp only [View.map_join, view_join, View.map_copy]
  exact slide_sum _ fun _ _ => slide_tap ..
variable {A B ν : Type} [Field A] [Field B] [Finite ν] [Costs] [Nonempty X]
variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)
theorem Trial.view_le_price :
    (view p.lab T.tap).cost T.env ≤ T.price a p w :=
  Costs.cost_mono _ (sep_view (fun _ _ => T.sep _ _)) (T.body_sep ..) (Body.le_add ..)
theorem Trial.mirror :
    - (T.scale (-1)).price a p w ≤ T.price a p w := by
  have sl := slide_view p.lab T.tap id ((-1:ℝ) • ·) (1/2)
  have mid : T.tap.map (fun _ => (0 : Plane)) = .copy 0 id := by
    refine View.ext fun z x y => ?_
    rw [View.rel_map, View.rel_copy]
    exact ⟨fun h hz => T.sep _ _ (fun c => h c hz.symm),
      fun h c hz => by rw [show x = y from h hz.symm]; exact T.tap.refl _ _⟩
  rw [View.map_id, show (fun z : Plane => ((1:ℝ)-1/2) • id z + (1/2:ℝ) • ((-1:ℝ) • z)) =
    fun _ => 0 from funext fun _ => by norm_num, mid] at sl
  change Slide _ _ (view _ (T.scale (-1)).tap) (Body.tap _ _ _) at sl
  have h := Costs.cost_slide T.env sl (by constructor <;> norm_num)
    (sep_view (fun _ _ => T.sep _ _))
    (sep_view (fun _ _ => (T.scale (-1)).sep _ _)) (sep_tap _)
  rw [Costs.cost_tap_zero] at h
  refine (neg_le_neg ((T.scale (-1)).view_le_price a p w)).trans
    (le_trans ?_ (T.view_le_price a p w))
  rw [show (T.scale (-1)).env = T.env from rfl]
  linarith only [h]
end OAI.NumberTheory.Beal.Gauss
end
end

-- OAI.NumberTheory.Beal.Gauss.Dominance
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone Filter Topology
variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]
    {i : K →+* A} [Finite ν] [Finite X] (T : Trial A ν X)
def Trial.stage (a : Arena A B) (R : Rows X) (r : ℝ) (p : PriceAt B) (w : ν → ℝ) :=
  ((T.body a p w).backed R r).ord - r * R.base
variable [Costs] [Nonempty X]
theorem Trial.tendsto_stage (a : Arena A B) {R : Rows X} (hR : T.env = R.env)
    (p : PriceAt B) (w : ν → ℝ) :
    Tendsto (fun r => T.stage a R r p w) atTop (𝓝 (T.price a p w)) := by
  rw [price, hR]
  exact Costs.tendsto_cost R (T.body_sep ..)
theorem Dominates.price_le {a b : Arena A B} {p q : PriceAt B} (h : Dominates a p b q)
    (hp : Good a p) (hq : Good b q) (w : ν → ℝ) :
    T.price b q w ≤ T.price a p w := by
  obtain ⟨R,hR⟩ := T.env.rows_exists
  refine le_of_tendsto_of_tendsto' (T.tendsto_stage _ hR.symm ..)
    (T.tendsto_stage _ hR.symm ..) fun r => ?_
  rw [Trial.stage, Trial.stage, T.tape_ord, T.tape_ord]
  exact sub_le_sub_right (h.poly_le hp hq _ (T.tape_ne R r) (T.tape_int R r) _) _
namespace Core
variable {S : GHZSystem i} (hs : Core S)
include hs
theorem cold_hom (w : ν → ℝ) {g : ℝ} (hg : 0 < g) :
    S.coldPrice (T.scale g) (g • w) = g * S.coldPrice T w := by
  have hd : Dominates S.arena S.cold (S.arena.scale g) (S.cold.scale hg) := by
    intro _ _ L T hi
    exact (hs.hom L hi hg).le
  have hd' : Dominates (S.arena.scale g) (S.cold.scale hg) S.arena S.cold := by
    intro _ _ L T hi
    exact (hs.hom L hi hg).ge
  unfold GHZSystem.coldPrice
  rw [le_antisymm (hd'.price_le T (hs.cold_good.scale hg) hs.cold_good w)
    (hd.price_le T hs.cold_good (hs.cold_good.scale hg) w)]
  rw [Trial.price_scale, mul_inv_cancel_left₀ hg.ne']
theorem price_le (w : ν → ℝ) {v t} (s : S.Ω v t) :
    T.price S.arena (S.lab s) w ≤ S.coldPrice T w :=
  Dominates.price_le T (hs.dom s) hs.cold_good (hs.good s) w
theorem bounded_price : Bounded S (T.price S.arena) := fun _ _ w =>
  Mean.Bdd.of_interval (fun s =>
    (neg_le_neg (hs.price_le (T.scale (-1)) w s)).trans (T.mirror ..)) (hs.price_le T w)
omit [Nonempty X] in
theorem bounded_stage (R : Rows X) (r : ℝ) : Bounded S (T.stage S.arena R r) := by
  intro v t w
  simp only [Trial.stage, T.tape_ord]
  exact (hs.bdd_real _ _ _ _).sub (.const _)
theorem tendsto_stage {R : Rows X} (hR : T.env = R.env) (w : ν → ℝ) (v t) :
    Tendsto (fun r => S.mean v t (fun s => T.stage S.arena R r (S.lab s) w))
      atTop (𝓝 (S.mean v t (fun s => T.price S.arena (S.lab s) w))) := by
  obtain ⟨_,_,hr,hc⟩ := hs.regular v t
  refine hr _ ?_ ?_ _ (hs.bounded_price T v t w) (fun _ => T.tendsto_stage _ hR _ _)
  · intro r
    simp only [Trial.stage, T.tape_ord]
    exact (hc _ _).sub continuous_const
  · exact fun _ _ h _ => Costs.stage_antitone R (T.body_sep ..) h
end Core
end OAI.NumberTheory.Beal.Gauss
end
end
end

-- OAI.NumberTheory.Beal.Gauss.Sign
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]
def signed {R : Type} [Neg R] (s : ν → Bool) (z : ν → R) : ν → R :=
  fun j => if s j then -z j else z j
section
variable (s : ν → Bool)
open MvPolynomial
private def reflect : MvPolynomial ν A →+* MvPolynomial ν A :=
  eval₂Hom C (signed s MvPolynomial.X)
private theorem reflect_eval (e : A →+* B) (z : ν → B) (f : MvPolynomial ν A) :
    eval₂Hom e z (reflect s f) = eval₂Hom e (signed s z) f := by
  apply DFunLike.congr_fun (f := (eval₂Hom e z).comp (reflect s)) _ f
  apply MvPolynomial.ringHom_ext
  · simp [reflect]
  · intro j
    cases h : s j <;> simp [reflect, signed, h]
private theorem reflect_twice (P : X → MvPolynomial ν A) :
    reflect s ∘ reflect s ∘ P = P := by
  have : (reflect (A := A) s).comp (reflect s) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · simp [reflect]
    · intro j
      cases h : s j <;> simp [reflect, signed, h]
  funext x
  exact DFunLike.congr_fun this (P x)
private theorem reflect_int {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) :
    reflect s f ∈ intPoly ν A := by
  rw [reflect, expand le_rfl]
  refine (intPoly ν A).sum_mem fun d _ => (intPoly ν A).mul_mem ?_
    (intPoly_C (intPoly_coeff hf _))
  refine (intPoly ν A).prod_mem fun j _ => (intPoly ν A).pow_mem ?_ _
  unfold signed
  split
  · exact (intPoly ν A).neg_mem (intPoly_X _)
  · exact intPoly_X _
variable {P : X → MvPolynomial ν A}
private theorem reflect_ne (hP : P ≠ 0) : reflect s ∘ P ≠ 0 := by
  intro h
  exact hP (by rw [← reflect_twice s P, h]; funext; exact map_zero _)
variable [Finite X] [Finite ν] {a : Arena A B} {p : PriceAt B}
    (hg : Good a p) (L : Layout Plane X) (w : ν → ℝ)
include hg
private theorem reflect_le (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w ≤ poly a p L P w := by
  have e : a.eval w ∘ reflect s ∘ P =
      eval₂Hom a.emb (signed s (a.x w)) ∘ P := funext fun x => reflect_eval s a.emb (a.x w) (P x)
  rw [poly, e]
  have hd : Dominates a p a p := by intro _ _ _ _ _; exact le_rfl
  apply hd.eval hg L hi
  · intro j
    cases h : s j <;> simp [signed, h, hg.generic.av_x]
  · rw [← e]; exact eval_ne (hg.inj _) (reflect_ne s hP)
private theorem reflect_eq (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w = poly a p L P w := by
  apply le_antisymm (reflect_le s hg L w hP hi)
  simpa only [reflect_twice] using reflect_le s hg L w (reflect_ne s hP)
    (fun x => reflect_int s (hi x))
end
variable [Fintype X] {J : Type} [Fintype J] {i : K →+* A}
def SignArch (i : K →+* A) (P : X → MvPolynomial ν A)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) (sign : J → ν → Bool) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    ∏ j, anorm σ (signed (sign j) z) P ≤ Real.exp (Fintype.card J * M (σ.comp i))
theorem Core.pf_sign [Finite ν] [Nonempty J] {S : GHZSystem i} (hs : Core S)
    (L : Layout Plane X) {P : X → MvPolynomial ν A}
    (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    {d : Params K ν} {M} {sign : J → ν → Bool} (ha : SignArch i P d.radius M sign) :
    PolynomialFormula S d M (S.polyProf L P) (S.polyProf L P S.cold d.w) := by
  classical
  let R (j) := reflect (sign j) ∘ P
  let Q := tpi R
  let L' := Layout.pi (fun _ : J => L)
  have harch : PolyArch i Q d.radius (fun σ => Fintype.card J * M σ) := by
    intro σ z hz
    unfold Q
    rw [anorm_tpi]
    simpa only [R, anorm, Function.comp_apply, reflect_eval] using ha σ z hz
  have hne : Q ≠ 0 := by
    have hx (j) := Function.ne_iff.mp (show R j ≠ 0 from reflect_ne _ hP)
    choose x hx using hx
    exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr fun j _ => hx j⟩
  have hmul (p) (hg : Good S.arena p) (w) :
      S.polyProf L' Q p w = Fintype.card J * S.polyProf L P p w := by
    have e : S.arena.eval w ∘ Q = tpi (fun j => S.arena.eval w ∘ R j) := by
      funext x; simp [Q, tpi]
    rw [GHZSystem.polyProf, poly, e,
      p.price.real_tpi _ (fun j => eval_ne (hg.inj _) (reflect_ne (sign j) hP))]
    change ∑ j, poly S.arena p L (reflect (sign j) ∘ P) w = _
    simp [reflect_eq _ hg L w hP hi, GHZSystem.polyProf]
  have hq := hs.pf_poly L' hne
    (fun _ => (intPoly ν A).prod_mem fun _ _ => reflect_int _ (hi _)) harch
  refine hq.transfer hs (by positivity) (hs.bounded_poly _) (hs.bounded_poly _) ?_
  intro p hg w
  rw [hmul p hg, hmul _ hs.cold_good, mul_sub]
end OAI.NumberTheory.Beal.Gauss
end
end
end

-- OAI.NumberTheory.Beal.Gauss.BatchArch
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone
open scoped BigOperators
variable {A K ν X : Type} [Field A] [Field K] {T : Trial A ν X}
    {i : K →+* A} {n : ℕ} {s : Finset (Fin n → X)}
    [Fintype X] [Nonempty X]
private theorem dim_card (T : Trial A ν X) [∀ j, Fintype (T.idx j)] [DecidableEq T.S] :
    (Fintype.card (s × (Fin n → ∀ j, T.idx j)) : ℝ) ≤ Real.exp (n * T.dim) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin,
    dim, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_sum]
  simp_rw [Nat.card_eq_fintype_card]
  have h (j) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
  rw [Real.exp_log (by positivity)]
  simp_rw [Real.exp_log (h _)]
  have hs : Fintype.card s ≤ Fintype.card X ^ n := by
    simpa using Fintype.card_subtype_le (fun x => x ∈ s)
  exact_mod_cast Nat.mul_le_mul_right _ hs
def Typical (s : Finset (Fin n → X)) (ε : ℝ) :=
  ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
    ∑ j, f (w j) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X)
private theorem batch_bound (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    (σ : A →+* ℂ) (z : ν → ℂ) {ε : ℝ} (hs : Typical s ε)
    (b : X → ℝ) (hb : ∀ x k,
      ‖MvPolynomial.eval₂Hom σ z (T.gears.coeff x k)‖ ≤ Real.exp (b x)) :
    anorm σ z (T.batchTape R r s).total ≤
      Real.exp (n * T.dim + n * (1+ε) * 𝔼 x, b x) := by
  classical
  let (j : T.S) := Fintype.ofFinite (T.idx j)
  obtain ⟨k,hk⟩ := T.gears_unit
  have hb0 (x) : 0 ≤ b x := by
    have h := hb x k
    rwa [hk, map_one, norm_one, Real.one_le_exp_iff] at h
  let enc (p : s × (Fin n → ∀ j, T.idx j)) : (T.batchTape R r s).idx :=
    fun j => ((T.listen R r).encode (p.1.val j), p.2 j)
  let D := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ D) :
      ‖MvPolynomial.eval₂Hom σ z ((T.batchTape R r s).total a)‖ = 0 := by
    suffices (T.batchTape R r s).total a = 0 by rw [this, map_zero, norm_zero]
    by_contra h
    obtain ⟨w,hw,he⟩ := Fam.total_batch_ne (V := T.listen R r) T.gears a h
    exact ha (Finset.mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  rw [anorm, ← Finset.sum_subset (Finset.subset_univ D) outside, Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ Real.exp (n*T.dim) from
    le_trans (by exact_mod_cast Finset.card_image_le) (dim_card (s := s) T))
    (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  obtain ⟨⟨⟨w,hw⟩,q⟩,_,rfl⟩ := Finset.mem_image.mp ha
  have e : (T.batchTape R r s).total (enc (⟨w,hw⟩,q)) = ∏ j, T.gears.coeff (w j) (q j) :=
    Fam.total_batch_encode T.gears (T.listen_sep R r) w hw q
  rw [e, map_prod, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb (w j) (q j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.expect_eq_sum_div_card,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact hs w hw b hb0
theorem Arch.batch (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    {J : Type} [Fintype J] {sign : J → ν → Bool} {ρ M}
    (h : T.Arch i ρ M sign) {ε : ℝ} (hε : 0 < ε) (hs : Typical s ε) :
    SignArch i (T.batchTape R r s).total ρ
      (fun σ => n * ((1+ε) * M σ + T.dim)) sign := by
  intro σ z hz
  obtain ⟨b,hb,hm⟩ := h σ z hz
  have hk (j : J) (x) (k) :
      ‖MvPolynomial.eval₂Hom σ (signed (sign j) z) (T.gears.coeff x k)‖ ≤ Real.exp (b j x) := by
    change ‖MvPolynomial.eval₂Hom σ _ (∏ l, T.coeff l (k l) x)‖ ≤ _
    rw [map_prod, norm_prod]
    exact hb j x k
  apply (Finset.prod_le_prod₀ (fun _ _ => anorm_nonneg ..)
    (fun j _ => batch_bound R r _ _ hs (b j) (hk j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.card_mul_expect, Finset.card_univ]
  grw [hm]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Beal.Gauss.Trial
end
end
end

-- OAI.NumberTheory.Beal.Gauss.Limit
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Price OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}
variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}
private lemma kernel [Fintype X] [Fintype Y] (P : FlexPrice S v)
    {L : Layout S X} {M : Layout S Y} {T : X → A} {U : Y → A}
    {f : X × Y → A} (hf : (L.prod M).Pure f)
    (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    P.val M U ≤ P.val L T + soft 0 (fun z => logBot (v (f z))) := by
  have hf' : P.val (L.prod M) f ≤ soft 0 (fun z => logBot (v (f z))) := by
    cases isEmpty_or_nonempty (X × Y) with
    | inl _ =>
      rw [P.val_eq_bot.mpr (Subsingleton.elim f 0)]
      exact bot_le
    | inr _ =>
      obtain ⟨z,hz⟩ := Finite.exists_max (fun z => v (f z))
      rw [P.val_pure hf z hz]
      exact le_soft le_rfl (fun z => logBot (v (f z))) z
  refine le_trans ?_ (add_le_add le_rfl hf')
  rw [← P.val_tmul, funext h]
  exact (P.val_contract_le M L (fun z => T z.2 * f (z.2,z.1))).trans <|
    P.val_le_of_pull ((M.local_snd L).prod ((M.local_snd L).prod (M.local_fst L))) (fun _ => rfl)
private lemma av_limit {u : Ultrafilter I} (m : Model u φ)
    (hb : ∀ x, ∃ b, ∀ᶠ i in u, w i (φ i x) ≤ b) :
    ∃ v : AbsoluteValue A ℝ, ∀ x, Tendsto (fun i => w i (φ i x)) u (𝓝 (v x)) := by
  have ha (x) : ∃ a, Tendsto (fun i => w i (φ i x)) u (𝓝 a) := by
    obtain ⟨b,hb⟩ := hb x
    have he : ∀ᶠ i in u, w i (φ i x) ∈ Set.Icc 0 b :=
      hb.mono fun i hi => ⟨(w i).nonneg _,hi⟩
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (u.map (fun i => w i (φ i x))) (le_principal_iff.mpr he)
    exact ⟨a,ha⟩
  choose f hf using ha
  have fm (x y) : f (x*y) = f x * f y :=
    tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul (hf y))
      ((m.mul x y).mono fun i hi => by simp only [hi,map_mul])
  have f1 : f 1 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
      (m.one.mono fun i hi => by simp only [hi,map_one])
  refine ⟨⟨⟨f,fm⟩,fun x => ge_of_tendsto' (hf x) (fun i => (w i).nonneg _),?_,?_⟩,hf⟩
  · intro x
    change f x = 0 ↔ _
    constructor
    · intro hz
      by_contra h
      rw [← mul_inv_cancel₀ h, fm, hz, zero_mul] at f1
      exact zero_ne_one f1
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (m.zero.mono fun i hi => by simp only [hi,map_zero])
  · intro x y
    apply le_of_tendsto_of_tendsto (hf _) ((hf x).add (hf y))
    filter_upwards [m.add x y] with i hi
    rw [hi]
    exact (w i).add_le _ _
private def flexPrice [l.NeBot] (m : Model l φ)
    (tr : ∀ x, Tendsto (fun i => w i (φ i x)) l (𝓝 (v x)))
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    apply le_of_tendsto_of_tendsto (tr (x+y)) ((tr x).max (tr y))
    filter_upwards [m.add x y] with i hi
    rw [hi]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        apply le_of_tendsto_of_tendsto' ((continuous_logBot.tendsto _).comp (tr (T x))) (hp L T)
        intro i
        exact (P i).entry_le_val L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (m.comp_zero.mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _)
      (((continuous_logBot.tendsto _).comp (tr c)).add (hp L T)) ?_
    filter_upwards [eventually_all.mpr fun x => m.mul c (T x)] with i h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, Function.comp_apply]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    let := Fintype.ofFinite Y
    have h0 : soft 0 (fun z => logBot (v (f z))) ≤ 0 := by
      rw [soft_zero]
      apply Finset.sup_le
      intro z _
      exact (logBot_mono (v.nonneg _) (hv z)).trans logBot_one.le
    refine le_trans ?_ (add_le_of_nonpos_right h0)
    refine le_of_tendsto_of_tendsto (hp M U) ((hp L T).add
      (((continuous_soft le_rfl).tendsto _).comp (tendsto_pi_nhds.mpr
        (fun z => (continuous_logBot.tendsto _).comp (tr (f z)))))) ?_
    filter_upwards [m.pure hf, m.transfer h] with i hi h'
    exact kernel (P i) hi h'
theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (hbdd : ∀ x, ∃ b, ∀ᶠ i in u, w i (φ i x) ≤ b) (P : ∀ i, Price W (w i)) :
    ∃ v, ∃ Q : Price W v, (∀ x, Tendsto (fun i => w i (φ i x)) u (𝓝 (v x))) ∧
      Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  obtain ⟨v,tr⟩ := av_limit m hbdd
  choose d hd using hbdd
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (d (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [eventually_all.mpr fun x => hd (T x)] with i hi
      exact ⟨bot_le, (P i).val_le_of_entry_le hs hL (fun x =>
        (logBot_mono ((w i).nonneg _) (hi x)).trans (hb ⟨x,rfl⟩))⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨v,{
    toFlexPrice := flexPrice m tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, tr, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))
end OAI.NumberTheory.Beal.Gauss
end
end

-- OAI.NumberTheory.Beal.Gauss.Box
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis Cone OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
variable {A B K X : Type} [Field A] [Field B] [Field K] [NumberField K]
structure Box (H : ColdPrice A) (a : Arena A B) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  lab : Ω → PriceAt B
  good (s : Ω) : Good a (lab s)
  upper (s : Ω) {X : Type} [Finite X] (L : Layout Plane X)
      {T : X → A} (hT : ∀ x, IsIntegral ℤ (T x)) :
    (lab s).price.real L (a.emb ∘ T) ≤ H.real L T
  continuous_av (x : B) : Continuous (fun s => (lab s).av x)
  continuous_price {X : Type} [Finite X] (L : Layout Plane X) (T : X → B) :
    Continuous (fun s => (lab s).price.real L T)
instance {H : ColdPrice A} {a : Arena A B} (b : Box H a) : TopologicalSpace b.Ω := b.top
instance {H : ColdPrice A} {a : Arena A B} (b : Box H a) : CompactSpace b.Ω := b.compact
variable {H : ColdPrice A} {a : Arena A B} {i : K →+* A} {t : ℝ} {v : FinPlace K}
def Box.Covers (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  ∀ p : H.Sample i t v,
    ∃ s : b.Ω, (∀ x, (b.lab s).av (a.emb x) = p.av x) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
        (b.lab s).price.real L (a.emb ∘ T) = p.price.real L T
private structure Valid (H : ColdPrice A) (a : Arena A B) (g : B → ℝ)
    (p : PriceAt B) : Prop where
  good : Good a p
  bdd (y : B) : p.av y ≤ g y
  upper {X : Type} [Finite X] (L : Layout Plane X)
    {T : X → A} (hT : ∀ x, IsIntegral ℤ (T x)) :
    p.price.real L (a.emb ∘ T) ≤ H.real L T
private theorem Valid.limit {I : Type} {g : B → ℝ} {p : I → PriceAt B}
    (u : Ultrafilter I) (h : ∀ i, Valid H a g (p i)) :
    ∃ q : PriceAt B, Valid H a g q ∧
      (∀ y, Tendsto (fun i => (p i).av y) u (𝓝 (q.av y))) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → B),
        Tendsto (fun i => (p i).price.real L T) u (𝓝 (q.price.real L T)) := by
  have m : Price.Model (u : Filter I) (fun _ => @id B) := by constructor <;> simp
  obtain ⟨v,Q,hv,hQ⟩ := price_limit m (fun y => ⟨_,Eventually.of_forall (fun i => (h i).bdd y)⟩)
    (fun i => (p i).price)
  have gen (r n) : v (a.var r n) = Real.exp (-r) :=
    tendsto_nhds_unique_of_eventuallyEq (hv _) tendsto_const_nhds
      (Eventually.of_forall (fun i => (h i).good.generic r n))
  let q : PriceAt B := ⟨v,Q,fun x hx => ⟨a.var (-Real.log x) 0,
    by rw [gen,neg_neg,Real.exp_log hx]⟩⟩
  obtain ⟨i₀,_⟩ := (u : Filter I).eventually_true.exists
  refine ⟨q, ⟨⟨(h i₀).good.inj,gen,?_⟩,fun y => le_of_tendsto' (hv _) (fun i => (h i).bdd y),?_⟩,
    hv,hQ.real m⟩
  · intro ν X _ _ w L s hs hL T D hD d hd
    exact le_of_tendsto_of_tendsto' ((hQ.real m L _).sub_const _)
      ((hQ.real m L _).add_const _) (fun i => (h i).good.lower w hs hL hD hd)
  · intro X _ L T hT
    exact le_of_tendsto' (hQ.real m L _) (fun i => (h i).upper _ hT)
private abbrev Code (B : Type) :=
  (B → ℝ) × ((n : ℕ) → Layout Plane (Fin n) → (Fin n → B) → ℝ)
private def code (p : PriceAt B) : Code B :=
  (p.av, fun _ => p.price.real)
private def rd [Finite X] (L : Layout Plane X) (T : X → B) (c : Code B) :=
  c.2 _ (L.comap (Finite.equivFin X).symm) (T ∘ (Finite.equivFin X).symm)
private theorem rd_code [Finite X] (L : Layout Plane X) (T : X → B) (p : PriceAt B) :
    rd L T (code p) = p.price.real L T :=
  p.price.real_comap _ _ _
private theorem existsValidBox (H : ColdPrice A) (a : Arena A B) (g : B → ℝ) :
    ∃ b : Box H a, ∀ p, Valid H a g p → ∃ s : b.Ω, code (b.lab s) = code p := by
  let S := code '' {p | Valid H a g p}
  choose lab h he using fun c : S => c.property
  have cpt : CompactSpace S := by
    constructor
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro u _
    obtain ⟨q,hq,hav,hpr⟩ := Valid.limit u h
    refine ⟨⟨code q, ⟨q,hq,rfl⟩⟩,trivial,?_⟩
    rw [nhds_subtype, ← map_le_iff_le_comap]
    refine Tendsto.congr he ?_
    apply Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr hav
    · exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun L =>
        tendsto_pi_nhds.mpr (hpr L)
  have ccode : Continuous (fun s => code (lab s)) := by simp_rw [he]; fun_prop
  refine ⟨⟨S,lab, fun s => (h s).good, fun s => Valid.upper (h s),
    fun y => (continuous_apply y).comp ccode.fst, ?_⟩, ?_⟩
  · intro X _ L T
    simp_rw [← rd_code]
    exact (show Continuous (rd L T) by unfold rd; fun_prop).comp ccode
  · intro p hp
    exact ⟨⟨code p,⟨p,hp,rfl⟩⟩, he _⟩
private theorem sample_dense [IsAlgClosed A]
    (ht : 0 < t) (p : H.Sample i t v) :
    DenseRange (fun x : Aˣ => Real.log (p.av x)) := by
  obtain ⟨y,hy⟩ := v.place.isNontrivial.exists_abv_gt_one
  let a := i y
  have ha : 1 < p.av a := by rw [p.av_map]; exact Real.one_lt_rpow hy ht
  let b := Real.log (p.av a)
  have sur : Function.Surjective (· * b) :=
    fun x => ⟨_,div_mul_cancel₀ x (Real.log_pos ha).ne'⟩
  apply (sur.denseRange.comp Rat.denseRange_cast
    (continuous_id'.mul continuous_const)).mono
  rintro _ ⟨q,rfl⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a q.den_pos
  have nz : z ≠ 0 := by
    rintro rfl
    rw [← hz, zero_pow q.den_ne_zero, map_zero] at ha
    exact not_lt_of_ge zero_le_one ha
  refine ⟨Units.mk0 (z ^ q.num) (zpow_ne_zero _ nz), ?_⟩
  change Real.log (p.av (z ^ q.num)) = (q : ℝ) * Real.log (p.av a)
  rw [← hz,map_pow,Real.log_pow,map_zpow₀,Real.log_zpow,Rat.cast_def]
  have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]
theorem denominator (x : A) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : A) * x) := by
  simpa only [zsmul_eq_mul] using
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_integral_multiple
private theorem sample_bdd (H : ColdPrice A) (i : K →+* A) (v : FinPlace K)
    (d : ℝ) (x : A) : ∃ c : ℝ, ∀ t, 0 < t → t ≤ d → ∀ p : H.Sample i t v, p.av x ≤ c := by
  obtain ⟨z,hz,h⟩ := denominator x
  have hpos := v.abv.pos (show (z : K) ≠ 0 by exact_mod_cast hz)
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := d)).bddAbove_image
    (f := fun t => (v.abv z ^ t)⁻¹) (by
      simp_rw [Real.rpow_def_of_pos hpos, ← Real.exp_neg]
      fun_prop)
  refine ⟨c,fun t ht htd p => le_trans ?_ (hc ⟨t,⟨ht.le,htd⟩,rfl⟩)⟩
  have hb := abv_le_one_of_isIntegral p.price.ultra h
  rw [map_mul, ← map_intCast i z, p.av_map] at hb
  dsimp only
  rw [← one_div]
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hpos _)).mpr hb
theorem exists_box [IsAlgClosed A]
    (he : Extending a) (H : ColdPrice A) (i : K →+* A) (v : FinPlace K) (d : ℝ) :
    ∃ b : Box H a, ∀ t, 0 < t → t ≤ d → b.Covers i v t := by
  choose f hf using sample_bdd H i v d
  obtain ⟨g,hg⟩ := he f
  obtain ⟨b,hb⟩ := existsValidBox H a g
  refine ⟨b,fun t ht htd p => ?_⟩
  obtain ⟨q,hgood,hbdd,hav,hpr⟩ :=
    hg _ p.price (fun x => hf x t ht htd p) (sample_dense ht p)
  have hq : Valid H a g q := by
    refine ⟨hgood,hbdd,?_⟩
    intro X _ L T hT
    rw [hpr]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    rw [← WithBot.coe_le_coe, ← p.price.val_eq_real _ hn, ← H.val_eq_real _ hn]
    exact p.upper L (fun x => abv_le_one_of_isIntegral p.price.ultra (hT x))
  obtain ⟨s,hs⟩ := hb q hq
  refine ⟨s,fun x => (congrArg (fun c => c.1 (a.emb x)) hs).trans (hav x),?_⟩
  intro X _ L T
  rw [← rd_code,hs,rd_code,hpr]
end OAI.NumberTheory.Beal.Gauss
end
end

-- OAI.NumberTheory.Beal.Gauss.Descent
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators
variable {A K E X : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
private theorem down [Finite X] (i : K →+* A) (T : X → A) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (j : K →+* E) (k : E →+* A) (U : X → E), i = k.comp j ∧ T = k ∘ U := by
  let := i.toAlgebra
  let E := IntermediateField.adjoin K (Set.range T)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsIntegral.isIntegral (R := ℚ) y).tower_top)
  exact ⟨E, inferInstance, NumberField.of_module_finite K _, algebraMap _ _,
    E.val.toRingHom, fun x => ⟨T x, IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩⟩, rfl,rfl⟩
theorem finite_conjugates (a : A) :
    (Set.range (fun σ : A →+* ℂ => σ a)).Finite := by
  obtain ⟨F,_,_,_,k,U,_,h⟩ := down (algebraMap ℚ A) (fun _ : Unit => a)
  apply (Set.finite_range (fun σ : F →+* ℂ => σ (U ()))).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ.comp k, congrArg σ (congrFun h ()).symm⟩
omit [NumberField K] in
theorem exists_arch (i : K →+* A) [Fintype X] (T : X → A) : ∃ M, Arch i T M := by
  choose b hb using fun x => ((finite_conjugates (T x)).image (‖·‖)).bddAbove
  exact ⟨fun _ => ∑ x, b x, fun σ => le_trans (Finset.sum_le_sum fun x _ =>
    hb x ⟨_,⟨σ,rfl⟩,rfl⟩) (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))⟩
private theorem expect_infinite (f : InfinitePlace K → ℝ) :
    (𝔼 σ, f (.mk σ)) = ∑ v, (Place.inf v).weight * f v := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
    ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  exact mul_div_right_comm _ _ _
variable [Fintype X]
private theorem arch_le (j : K →+* E) (k : E →+* A) {U : X → E} (hn : U ≠ 0)
    {M} (h : Arch (k.comp j) (k ∘ U) M) :
    Price.arch U ≤ 𝔼 σ, M σ := by
  rw [Price.arch, ← expect_infinite (fun v => Real.log (Price.archEu v U)), ← Emb.expect_comp j]
  refine Finset.expect_le_expect fun τ _ => ?_
  rw [Real.log_le_iff_le_exp (Price.archEu_pos _ hn)]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq k τ
  refine le_trans ?_ (h σ)
  rw [Price.archEu,finsum_eq_sum_of_fintype]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun y => ‖σ ((k ∘ U) y)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) (norm_nonneg (σ (k (U x))))
private lemma weight_above (i : K →+* E) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl
theorem descend {H : ColdPrice A} (pf : H.ProductFormula)
    (i : K →+* A) (L : Layout Plane X) {T : X → A}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Arch i T M)
    (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∃ p : ∀ v, H.Sample i t v,
      ∑ v ∈ V, v.place.weight * (H.real L T - (p v).price.real L T) ≤ t * 𝔼 σ, M σ := by
  classical
  obtain ⟨E,_,_,j,k,U,rfl,rfl⟩ := down i T
  have inj : Function.Injective
      (fun z : (Σ v : V, FinPlace.Above j v) => z.2.val) := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hun : U ≠ 0 := by rintro rfl; exact hn (funext fun _ => map_zero k)
  have hui (x) := (isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x)).mp (hi x)
  obtain ⟨P,hP⟩ := ColdPrice.ProductFormulaAt.query (pf k) L hun hui inj ht
  rw [Fintype.sum_sigma] at hP
  choose w hw using fun v : V => Finite.exists_max (fun w =>
    (P ⟨v,w⟩).price.real L (k ∘ U))
  let q (v : V) : H.Sample (k.comp j) t v :=
    ⟨(P ⟨v,w v⟩).av, (P ⟨v,w v⟩).price,
      fun x => ((P ⟨v,w v⟩).av_map (j x)).trans (by
        change (w v).val.abv (j x) ^ t = _
        rw [← FinPlace.abv_comap, (w v).property]),
      (P ⟨v,w v⟩).upper⟩
  let p v : H.Sample (k.comp j) t v :=
    if hv : v ∈ V then q ⟨v,hv⟩ else (ColdPrice.ProductFormulaAt.sample_nonempty (pf _) ht v).some
  refine ⟨p, le_trans ?_ (mul_le_mul_of_nonneg_left (arch_le _ _ hun h) ht.le)⟩
  rw [← sub_nonneg, sub_eq_add_neg, add_comm, ← Finset.sum_attach, ← Finset.sum_neg_distrib]
  refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
  rw [← mul_neg, neg_sub, ← weight_above j v, Finset.sum_mul,
    show p v.val = q v from dite_eq_left v.property]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le
end OAI.NumberTheory.Beal.Gauss
end
end

-- OAI.NumberTheory.Beal.Gauss.MeanFormula
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped BigOperators
variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]
  {H : ColdPrice A} {a : Arena A B} {i : K →+* A}
private structure Test (i : K →+* A) where
  X : Type
  [fin : Fintype X]
  L : Layout Plane X
  T : X → A
  ne : T ≠ 0
  int : ∀ x, IsIntegral ℤ (T x)
  M : (K →+* ℂ) → ℝ
  arch : Arch i T M
instance (t : Test i) : Fintype t.X := t.fin
private def unitTest (i : K →+* A) : Test i :=
  ⟨Unit, Layout.atom 0 _, fun _ => 1, fun h => one_ne_zero (congrFun h ()),
    fun _ => isIntegral_one, fun _ => 0, fun _ => by simp⟩
private def Test.prod (r q : Test i) : Test i :=
  ⟨_, r.L.prod q.L, tmul r.T q.T, tmul_ne_zero r.ne q.ne, fun _ => (r.int _).mul (q.int _),
    r.M + q.M, fun σ => by
      simp only [tmul,map_mul,norm_mul,Fintype.sum_prod_type, ← Finset.mul_sum,
        ← Finset.sum_mul,Pi.add_apply,Real.exp_add]
      exact mul_le_mul (r.arch _) (q.arch _) (by positivity) (Real.exp_pos _).le⟩
namespace Box
section
omit [NumberField K]
private def loss (b : Box H a) (r : Test i) (s : b.Ω) : ℝ :=
  H.real r.L r.T - (b.lab s).price.real r.L (a.emb ∘ r.T)
private theorem nonneg (b : Box H a) (r : Test i) (s : b.Ω) : 0 ≤ b.loss r s :=
  sub_nonneg.mpr (b.upper s r.L r.int)
private theorem continuous_loss (b : Box H a) (r : Test i) : Continuous (b.loss r) :=
  continuous_const.sub (b.continuous_price _ _)
private theorem loss_prod (b : Box H a) (r q : Test i) (s : b.Ω) :
    b.loss (r.prod q) s = b.loss r s + b.loss q s := by
  have ne (r : Test i) : a.emb ∘ r.T ≠ 0 := by simpa [funext_iff] using r.ne
  simp only [loss, Test.prod]
  rw [show a.emb ∘ tmul r.T q.T = tmul (a.emb ∘ r.T) (a.emb ∘ q.T)
      from funext fun _ => map_mul _ _ _,
    H.real_tmul _ _ r.ne q.ne, (b.lab s).price.real_tmul _ _ (ne r) (ne q)]
  ring
end
private def Base (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  ∀ (s : b.Ω) (x : K), (b.lab s).av (a.emb (i x)) = v.abv x ^ t
private theorem slice {b : Box H a} {v t} (h : b.Covers i v t) :
    ∃ b' : Box H a, b'.Covers i v t ∧ b'.Base i v t := by
  let S := {s : b.Ω | ∀ x, (b.lab s).av (a.emb (i x)) = v.abv x ^ t}
  have : CompactSpace S := by
    apply isCompact_iff_compactSpace.mp
    apply IsClosed.isCompact
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (b.continuous_av _) continuous_const
  refine ⟨⟨S,b.lab ∘ Subtype.val, fun s => b.good _, fun s => b.upper _,
    fun _ => (b.continuous_av _).comp continuous_subtype_val,
    fun _ _ => (b.continuous_price _ _).comp continuous_subtype_val⟩, ?_, fun s => s.property⟩
  intro p
  obtain ⟨s,ha,hq⟩ := h p
  exact ⟨⟨s,fun x => (ha (i x)).trans (p.av_map x)⟩,ha,hq⟩
end Box
private def charge (t : ℝ) (b : FinPlace K → Box H a) (r : Test i)
    (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :=
  t * (𝔼 σ, r.M σ) - ∑ v ∈ V, v.place.weight * (b v).loss r (s v)
private theorem charge_mono (t : ℝ) (b : FinPlace K → Box H a) (r : Test i)
    {V W : Finset (FinPlace K)} (h : V ⊆ W) (s : ∀ v, (b v).Ω) :
    charge t b r W s ≤ charge t b r V s :=
  sub_le_sub le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h
    fun v _ _ => mul_nonneg v.place.weight_pos.le ((b v).nonneg _ _))
private theorem charge_prod (t : ℝ) (b : FinPlace K → Box H a) (r q : Test i)
    (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :
    charge t b (r.prod q) V s = charge t b r V s + charge t b q V s := by
  simp only [charge, Box.loss_prod, show (r.prod q).M = r.M + q.M from rfl,
    Pi.add_apply, Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib]
  ring
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]
private theorem charge_witness (pf : H.ProductFormula)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t)
    (r : Test i) (V : Finset (FinPlace K)) :
    ∃ s, 0 ≤ charge t b r V s := by
  obtain ⟨p,h⟩ := descend pf i r.L r.ne r.int r.arch V ht
  choose s _ hs using fun v => hb v (p v)
  exact ⟨s,sub_nonneg.mpr (by simpa only [Box.loss, hs])⟩
private def PFMean (i : K →+* A) (t : ℝ) (b : FinPlace K → Box H a)
    (M : ∀ v, Mean (b v).Ω) : Prop :=
  ∀ (r : Test i) (V : Finset (FinPlace K)),
    ∑ v ∈ V, v.place.weight * M v ((b v).loss r) ≤ t * 𝔼 σ, r.M σ
private theorem pf_mean (pf : H.ProductFormula)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t) :
    ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧ PFMean i t b M := by
  classical
  let S := {f | ∃ (r : Test i) (V : Finset (FinPlace K)), f = charge t b r V}
  have hz : 0 ∈ S := ⟨unitTest i,∅,funext fun s => by simp [charge,unitTest]⟩
  have ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ s, h s ≤ f s + g s := by
    rintro _ ⟨r,V,rfl⟩ _ ⟨q,W,rfl⟩
    exact ⟨_,⟨r.prod q,V ∪ W,rfl⟩,fun s => (charge_prod ..).le.trans
      (add_le_add (charge_mono _ _ _ Finset.subset_union_left _)
        (charge_mono _ _ _ Finset.subset_union_right _))⟩
  have hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ s, 0 ≤ f s + ε := by
    rintro _ ⟨r,V,rfl⟩ ε hε
    exact (charge_witness pf ht b hb r V).imp fun _ h => add_nonneg h hε.le
  have hc : ∀ f ∈ S, Mean.Bdd f := by
    rintro _ ⟨r,V,rfl⟩
    exact Mean.bdd_of_continuous (continuous_const.sub
      (continuous_finsetSum _ (fun v _ => continuous_const.mul
        (((b v).continuous_loss _).comp (continuous_apply _)))))
  obtain ⟨n,hn⟩ := Mean.solve S hz ha hw hc
  choose M hr eq using fun v => (n.map (fun s => s v)).exists_regular
  refine ⟨M,hr,fun r V => ?_⟩
  have h := hn _ ⟨r,V,rfl⟩
  unfold charge at h
  rw [n.sub, n.const, n.sum V (fun v s => v.place.weight * (b v).loss r (s v)),
    sub_nonneg] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) h
  rw [eq v _ ((b v).continuous_loss _), n.mul]
  rfl
variable [IsAlgClosed A]
private theorem thermal (pf : H.ProductFormula) (he : Extending a)
    (i : K →+* A) (t : ℝ) :
    ∃ b : FinPlace K → Box H a, ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧
      (0 < t → (∀ v, (b v).Base i v t) ∧ PFMean i t b M) := by
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, 0 < u ∧ (0 < t → t = u) := by
    by_cases h : 0 < t
    · exact ⟨t,h,fun _ => rfl⟩
    exact ⟨1,zero_lt_one,fun ht => (h ht).elim⟩
  choose b₀ hb₀ using fun v => exists_box he H i v u
  choose b hb base using fun v => Box.slice (hb₀ v u hu le_rfl)
  obtain ⟨M,hr,hm⟩ := pf_mean pf hu b hb
  exact ⟨b,M,hr,fun ht => by rw [eq ht]; exact ⟨base,hm⟩⟩
private def Exact (H : ColdPrice A) (a : Arena A B) (p : PriceAt B) :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
    (∀ x, IsIntegral ℤ (T x)) → p.price.real L (a.emb ∘ T) = H.real L T
private theorem cold (pf : H.ProductFormula) (he : Extending a) (i : K →+* A) :
    ∃ p : PriceAt B, Good a p ∧ Exact H a p := by
  obtain ⟨v⟩ : Nonempty (FinPlace K) := by
    obtain ⟨(_ | v),h⟩ := Place.base_surjective (K := K) (some ⟨2,Nat.prime_two⟩)
    · cases h
    exact ⟨v⟩
  choose b hb using fun v => exists_box he H i v 1
  let S (r : Test i) := {s | (b v).loss r s ≤ 0}
  have dir : Directed (· ⊇ ·) S := by
    intro r q
    have h (s) (hs : s ∈ S (r.prod q)) : s ∈ S r ∧ s ∈ S q := by
      simp only [S,Set.mem_ofPred_eq,Box.loss_prod] at hs ⊢
      constructor <;> linarith only [hs,(b v).nonneg r s,(b v).nonneg q s]
    exact ⟨r.prod q,fun s hs => (h s hs).1,fun s hs => (h s hs).2⟩
  have ne (r) : (S r).Nonempty := by
    have small {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) :
        ∃ s, v.place.weight * (b v).loss r s ≤ t * 𝔼 σ, r.M σ := by
      obtain ⟨s,hs⟩ := charge_witness pf ht b (fun u => hb u _ ht hle) r {v}
      exact ⟨s v, by simpa [charge] using hs⟩
    have : Nonempty (b v).Ω := (small zero_lt_one le_rfl).nonempty
    obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((b v).continuous_loss r).continuousOn
    refine ⟨s, nonpos_of_mul_nonpos_right ?_ v.place.weight_pos⟩
    have lim : Tendsto (fun t : ℝ => t * 𝔼 σ, r.M σ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id'.mpr (show (𝓝[>] (0:ℝ)) ≤ _ from nhdsWithin_le_nhds)).mul_const (𝔼 σ, r.M σ)
    apply ge_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨x,hx⟩ := small ht.1 ht.2
    exact (mul_le_mul_of_nonneg_left (hs (Set.mem_univ x)) v.place.weight_pos.le).trans hx
  have cl (r) : IsClosed (S r) := isClosed_le ((b v).continuous_loss _) continuous_const
  let : Nonempty (Test i) := ⟨unitTest i⟩
  obtain ⟨s,hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S dir ne (fun r => (cl r).isCompact) cl
  refine ⟨_,(b v).good s, ?_⟩
  intro X _ L T hi
  rcases eq_or_ne T 0 with rfl | hn
  · rw [show a.emb ∘ (0 : X → A) = 0 from funext (fun _ => map_zero _)]
    simp
  let := Fintype.ofFinite X
  obtain ⟨M,h⟩ := exists_arch i T
  exact le_antisymm ((b v).upper _ _ hi)
    (sub_nonpos.mp (Set.mem_iInter.mp hs ⟨X,L,T,hn,hi,M,h⟩))
omit [IsAlgClosed A] in
private theorem Exact.av {p : PriceAt B} (eq : Exact H a p) (x : A) :
    p.av (a.emb x) = trivAV A x := by
  have one (x : A) (hn : x ≠ 0) (hi : IsIntegral ℤ x) : p.av (a.emb x) = 1 := by
    let L : Layout Plane Unit := .atom 0 _
    have he : logBot (p.av (a.emb x)) = logBot (trivAV A x) := by
      rw [← p.price.val_const L, ← H.val_const L, p.price.val_eq_real _
          (fun e => ((map_ne_zero a.emb).mpr hn) (congrFun e ())),
          H.val_eq_real _ (fun e => hn (congrFun e ()))]
      exact congrArg _ (eq L (fun _ => hi))
    simpa [expBot_logBot (p.av.nonneg _), trivAV_eq_one hn] using congrArg expBot he
  rcases eq_or_ne x 0 with rfl | hn
  · simp
  obtain ⟨d,hd,hi⟩ := denominator x
  have nd : (d : A) ≠ 0 := by exact_mod_cast hd
  have e := one _ (mul_ne_zero nd hn) hi
  rw [map_mul,map_mul,one d nd (isIntegral_intCast _),one_mul] at e
  exact e.trans (trivAV_eq_one hn).symm
theorem core_of_prices [CharZero B] (pf : H.ProductFormula) (he : Extending a) (i : K →+* A) :
    ∃ S : GHZSystem i, Core S := by
  obtain ⟨p,hp,eq⟩ := cold pf he i
  choose b M hr hm using thermal pf he i
  let S : GHZSystem i := {
    B := B
    arena := a
    cold := p
    Ω := fun v t => (b t v).Ω
    lab := fun {v t} => (b t v).lab
    mean := fun v t => M t v
    cold_emb := eq.av
    av_base := fun ht => (hm _ ht).1 _
    generic_cold := hp.generic
    generic_lab := fun {v t} s => ((b t v).good s).generic
  }
  refine ⟨S,hp,fun {v t} => (b t v).good, ?_, ?_, ?_, ?_⟩
  · intro v t s X _ L T hT
    exact ((b t v).upper s L hT).trans (eq L hT).ge
  · intro X _ L T hT g hg
    change (p.scale hg).price.real L (a.emb ∘ T) = p.price.real _ _
    rw [PriceAt.scale_real, eq _ hT, eq _ hT]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    have h := H.hom L T hg
    rw [H.val_eq_real _ hn,H.val_eq_real _ hn, scaleBot_coe,WithBot.coe_eq_coe] at h
    rw [h, inv_mul_cancel_left₀ hg.ne']
  · intro v t
    exact ⟨(b t v).top, (b t v).compact, hr t v, (b t v).continuous_price⟩
  · intro X _ L T hn hi m h V t ht
    change ∑ v ∈ V, v.place.weight * M t v (fun s =>
        p.price.real L (a.emb ∘ T) - ((b t v).lab s).price.real L (a.emb ∘ T)) ≤ _
    rw [eq _ hi]
    exact (hm _ ht).2 ⟨X,L,T,hn,hi,m,h⟩ V
end OAI.NumberTheory.Beal.Gauss
end
end

-- OAI.NumberTheory.Beal.Gauss.Generic
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Set
private theorem generic {X I : Type} [TopologicalSpace X] {f : I → X} (hf : DenseRange f)
    (x : X) :
    ∃ u : Ultrafilter I, Tendsto f u (𝓝 x) ∧
      ∀ s, IsOpen s → Dense s → ∀ᶠ i in u, f i ∈ s := by
  let l : Filter I := {
    sets := {p | ∃ s t, IsOpen s ∧ Dense s ∧ IsOpen t ∧ x ∈ t ∧
      ∀ i, f i ∈ s → f i ∈ t → i ∈ p}
    univ_sets := ⟨univ,univ,isOpen_univ,dense_univ,isOpen_univ,trivial,fun _ _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ h
      exact ⟨s,t,a,b,c,d,fun i hs ht => h (e i hs ht)⟩
    inter_sets := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ ⟨s',t',a',b',c',d',e'⟩
      exact ⟨s ∩ s', t ∩ t', a.inter a', b.inter_of_isOpen_left b' a, c.inter c',
        ⟨d,d'⟩, fun i hs ht => ⟨e i hs.1 ht.1, e' i hs.2 ht.2⟩⟩
  }
  have : l.NeBot := by
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    rintro ⟨s,t,a,b,c,d,e⟩
    obtain ⟨i,ht,hs⟩ := hf.exists_mem_open (c.inter a) (b.inter_open_nonempty _ c ⟨x,d⟩)
    exact e i hs ht
  refine ⟨Ultrafilter.of l, ?_, ?_⟩
  · intro s hs
    rw [mem_map]
    obtain ⟨t,ht,ho,hx⟩ := mem_nhds_iff.mp hs
    exact Ultrafilter.of_le l ⟨univ,t,isOpen_univ,dense_univ,ho,hx,fun _ _ h => ht h⟩
  · intro s ho hd
    exact Ultrafilter.of_le l ⟨s,univ,ho,hd,isOpen_univ,trivial,fun _ h _ => h⟩
variable {ν ι : Type}
private theorem dense_neq {d d' : ν →₀ ℕ} (hne : d ≠ d') (c c' : ℝ)
    {e : ν → ι} (he : Function.Injective e) :
    Dense {x | wt d (x ∘ e) + c ≠ wt d' (x ∘ e) + c'} := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ d' j := by
    by_contra! h
    exact hne (Finsupp.ext h)
  let y : ι → ℝ := fun i => if e j = i then 1 else 0
  have hy (d : ν →₀ ℕ) : wt d (y ∘ e) = d j := by
    simp [wt, y, he.eq_iff, mul_ite, Finsupp.sum_ite_eq]
    intro hz; simp [hz]
  apply dense_iff_inter_open.mpr
  rintro s hs ⟨x,hx⟩
  by_cases h : wt d (x ∘ e) + c = wt d' (x ∘ e) + c'
  · have hlim : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using ((h.smul_const y).const_add x)
    obtain ⟨t,ht,hts⟩ := ((eventually_mem_nhdsWithin).and (hlim.eventually (hs.mem_nhds hx))).exists
    refine ⟨x + t • y,hts,?_⟩
    change wt d (x ∘ e + t • (y ∘ e)) + c ≠ wt d' (x ∘ e + t • (y ∘ e)) + c'
    simp only [map_add,map_smul,hy,smul_eq_mul]
    rw [add_right_comm _ (t * (d j : ℝ)), add_right_comm _ (t * (d' j : ℝ)), h]
    simp [(show 0 < t from ht).ne', hj]
  exact ⟨x,hx,h⟩
variable {A : Type} [Field A] {I : Type}
structure Orthogonal (v : AbsoluteValue A ℝ) (u : Filter I)
    (x : I → ν → A) (w : ν → ℝ) : Prop where
  variable_lim (j : ν) : Tendsto (fun i => v (x i j)) u (𝓝 (Real.exp (w j)))
  mon_lim (d : ν →₀ ℕ) : Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d w)))
  dom (D : Finset (ν →₀ ℕ)) (a : D → A) (d : D)
      (c : ℝ) (hc : c < Real.exp (wt d w) * v (a d)) :
    ∀ᶠ i in u, c < v (∑ t, mon t.val (x i) * a t)
theorem orthogonal_eval (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
    (hd : DenseRange (fun a : Aˣ => Real.log (v a))) (w : ι → ℝ) :
    ∃ u : Ultrafilter (ι → Aˣ),
      ∀ {ν : Type} (e : ν → ι), Function.Injective e →
        Orthogonal v u (fun (i : ι → Aˣ) j => i (e j)) (w ∘ e) := by
  let f (i : ι → Aˣ) (j : ι) := Real.log (v (i j))
  have df : DenseRange f := DenseRange.piMap (fun _ => hd)
  obtain ⟨u,hu,hgen⟩ := generic df w
  refine ⟨u, ?_⟩
  intro ν e he
  let r (x : ι → ℝ) := x ∘ e
  have cr : Continuous r := continuous_pi fun j => continuous_apply _
  let x (i : ι → Aˣ) (j : ν) : A := i (e j)
  have val (i j) : v (x i j) = Real.exp (r (f i) j) :=
    (Real.exp_log (v.pos (i _).ne_zero)).symm
  have hlim (d : ν →₀ ℕ) :
      Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d (r w)))) :=
    (((continuous_wt d).tendsto _).comp ((cr.tendsto w).comp hu)).rexp.congr
      (fun i => (mon_radius (val i) d).symm)
  refine ⟨fun j => ((tendsto_pi_nhds.mp ((cr.tendsto w).comp hu)) j).rexp.congr
    (fun i => (val i j).symm), hlim, ?_⟩
  intro D a d c hc
  let term i (t : D) := mon t.val (x i) * a t
  rcases lt_or_ge c 0 with hneg | hnon
  · exact Eventually.of_forall fun _ => hneg.trans_le (v.nonneg _)
  have low : ∀ᶠ i in u, c < v (term i d) := by
    simp only [term,map_mul]
    exact (((hlim d.val).mul_const (v (a d)))).eventually (lt_mem_nhds hc)
  have dist (t s : D) : ∀ᶠ i in u, t ≠ s → 0 < v (term i t) → v (term i t) ≠ v (term i s) := by
    by_cases h : t = s
    · simp [h]
    let g (t : D) (y : ι → ℝ) := wt t.val (r y) + Real.log (v (a t))
    have cg (t) : Continuous (g t) := ((continuous_wt t.val).comp cr).add continuous_const
    have log (t i) (hp : 0 < v (term i t)) : Real.log (v (term i t)) = g t (f i) := by
      simp only [term,map_mul,mon_radius (val i)] at hp ⊢
      rw [Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'), Real.log_exp]
    filter_upwards [hgen _ (isOpen_ne_fun (cg t) (cg s))
      (dense_neq (Subtype.val_injective.ne h) _ _ he)] with i hi _ hp eq
    apply hi
    rw [← log _ _ hp, eq, log _ _ (eq ▸ hp)]
  have : Nonempty ↥D := ⟨d⟩
  filter_upwards [low,eventually_all.mpr (fun t => eventually_all.mpr (dist t))]
    with i hi hdist
  obtain ⟨t,ht⟩ := Finite.exists_max (fun t => v (term i t))
  have hp : 0 < v (term i t) := (hnon.trans_lt hi).trans_le (ht d)
  change c < v (∑ t, term i t)
  rw [hv.apply_sum_eq_of_lt (term i) v.map_neg (Finset.mem_univ t)
    (fun s _ h => lt_of_le_of_ne (ht s) (hdist t s h.symm hp).symm)]
  exact hi.trans_le (ht d)
end OAI.NumberTheory.Beal.Gauss
end
end

-- OAI.NumberTheory.Beal.Gauss.Interpolate
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Matrix
variable {A : Type} [Field A] {v : AbsoluteValue A ℝ}
section
variable {D : Type} [Fintype D] [DecidableEq D]
private theorem det_row {M : Matrix D D A} (h : IsUnit M.det)
    (d : D) (x : D → A) :
    (M.updateRow d x).det = (∑ k, x k * M⁻¹ k d) * M.det := by
  let c := x ᵥ* M⁻¹
  have hc : ∑ k, c k • M k = x := by
    have h1 : c ᵥ* M = x := by
      unfold c
      rw [vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]
    exact Eq.trans (funext fun _ => Finset.sum_apply _ _ _) h1
  exact (congrArg (fun y => (M.updateRow d y).det) hc.symm).trans
    (M.det_updateRow_sum d c)
private theorem matrix {S : Set (D → A)} {r : D → ℝ} (hr : ∀ d, 0 < r d)
    {C : ℝ} (hb : ∀ x ∈ S, ∀ d, v (x d) ≤ C)
    (h : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ x ∈ S, c < v (∑ k, x k * a k))
    {t : ℝ} (ht : 1 < t) :
    ∃ M : Matrix D D A, (∀ j, M j ∈ S) ∧ IsUnit M.det ∧
      ∀ d j, r d * v (M⁻¹ d j) ≤ t := by
  have seed (s : Finset D) : ∃ M : Matrix D D A, IsUnit M.det ∧ ∀ j ∈ s, M j ∈ S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j s _ ih =>
      obtain ⟨M,hd,hrw⟩ := ih
      obtain ⟨d,hn⟩ : ∃ d, M⁻¹ d j ≠ 0 := by
        by_contra! hz
        have e := congrArg (fun m : Matrix D D A => m j j) (mul_nonsing_inv M hd)
        simp [Matrix.mul_apply,hz] at e
      obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d 0 (mul_pos (hr d) (v.pos hn))
      refine ⟨M.updateRow j x, ?_, ?_⟩
      · rw [det_row hd]
        exact (isUnit_iff_ne_zero.mpr (fun e => hpos.ne' (v.eq_zero.mpr e))).mul hd
      · intro k hk
        by_cases e : k = j
        · rw [e, updateRow_self]
          exact hx
        rw [updateRow_ne e]
        exact hrw _ ((Finset.mem_insert.mp hk).resolve_left e)
  let R := (fun M : Matrix D D A => v M.det) '' {M | ∀ j, M j ∈ S}
  have b : BddAbove R :=
    ⟨_, by rintro _ ⟨M,hM,rfl⟩; exact det_le (fun i => hb _ (hM i))⟩
  have hstart : ∃ a ∈ R, 0 < a := by
    obtain ⟨M,hd,hM⟩ := seed Finset.univ
    exact ⟨_,⟨M, fun j => hM j (Finset.mem_univ _),rfl⟩,v.pos hd.ne_zero⟩
  obtain ⟨a,ha,hpos⟩ := hstart
  have hp : 0 < sSup R := hpos.trans_le (le_csSup b ha)
  obtain ⟨_,⟨M,hM,rfl⟩,hm⟩ := exists_lt_of_lt_csSup ⟨a,ha⟩ (div_lt_self hp ht)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (fun e =>
    ((div_pos hp ht0).trans hm).ne' (v.eq_zero.mpr e))
  refine ⟨M,hM,hd,fun d j => ?_⟩
  by_contra! ht'
  obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d t ht'
  have hle : v (M.updateRow j x).det ≤ sSup R := by
    apply le_csSup b
    refine ⟨_, ?_, rfl⟩
    intro k
    by_cases e : k = j
    · rw [e,updateRow_self]
      exact hx
    rw [updateRow_ne e]
    exact hM k
  rw [det_row hd, map_mul] at hle
  exact ((div_lt_iff₀' ht0).mp hm).not_ge
    ((mul_le_mul_of_nonneg_right hpos.le (v.nonneg _)).trans hle)
end
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {ν I X : Type} {u : Filter I} {x : I → ν → A} {w : ν → ℝ}
theorem Orthogonal.interpolate [Finite X] [u.NeBot]
    (h : Orthogonal v u x w) (p : PlanePrice v)
    {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)} (hD : ∀ z, (P z).support ⊆ D)
    {d} (hd : coeff P d ≠ 0)
    {b : ℝ} (hb : Tendsto (fun i => p.real L (MvPolynomial.eval (x i) ∘ P)) u (𝓝 b)) :
    p.real L (coeff P d) + wt d w ≤ b + Flat.width s * Real.log D.card := by
  classical
  let d' : D := ⟨d, coeff_mem hD hd⟩
  let r (k : D) := Real.exp (wt k.val w)
  let row i (k : D) := mon k.val (x i)
  let T i := MvPolynomial.eval (x i) ∘ P
  obtain ⟨C,hC⟩ := (Set.finite_range r).bddAbove
  have he : ∀ᶠ i in u, ∀ k, v (row i k) ≤ C + 1 :=
    eventually_all.mpr fun k => (h.mon_lim k.val).eventually
      (ge_mem_nhds (lt_of_le_of_lt (hC ⟨k,rfl⟩) (lt_add_one C)))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let S := row '' {i | (∀ k, v (row i k) ≤ C + 1) ∧ p.real L (T i) ≤ b + ε/2}
  have hdom : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ y ∈ S, c < v (∑ k, y k * a k) := by
    intro a d c hc
    obtain ⟨i,⟨h1,h2⟩,h3⟩ := ((he.and
      (hb.eventually (ge_mem_nhds (lt_add_of_pos_right b (half_pos hε))))).and
      (h.dom D a d c hc)).exists
    exact ⟨_,⟨i,⟨h1,h2⟩,rfl⟩,h3⟩
  obtain ⟨M,hM,hdet,hinv⟩ := matrix (fun _ => Real.exp_pos _)
    (by rintro _ ⟨i,⟨h1,_⟩,rfl⟩; exact h1) hdom (Real.one_lt_exp_iff.mpr (half_pos hε))
  choose i hi hr using hM
  have recon : coeff P d = ∑ j, M⁻¹ d' j • T (i j) := by
    funext z
    rw [Finset.sum_apply]
    have hm : (fun j => T (i j) z) = M *ᵥ (fun k => (P z).coeff k.val) := by
      funext j
      rw [mulVec, ← hr j]
      exact expand (hD z) (RingHom.id _) _
    change (P z).coeff d = (M⁻¹ *ᵥ (fun j => T (i j) z)) d'
    rw [hm,mulVec_mulVec,nonsing_inv_mul _ hdet,one_mulVec]
  have bound : p.real L (coeff P d) ≤
      (ε/2 - wt d w + (b + ε/2)) + Flat.width s * Real.log (Fintype.card D) := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hd, recon, WithBot.coe_add]
    refine p.val_sum_le hs hL (fun j => ?_)
    rw [p.val_smul, WithBot.coe_add]
    refine add_le_add ?_ ((p.val_le_real _ _).trans (WithBot.coe_le_coe.mpr (hi j).2))
    rw [← logBot_exp, Real.exp_sub]
    exact logBot_mono (v.nonneg _)
      ((le_div_iff₀' (Real.exp_pos _)).mpr (hinv d' j))
  rw [Fintype.card_coe] at bound
  linarith only [bound]
end OAI.NumberTheory.Beal.Gauss
end
end
