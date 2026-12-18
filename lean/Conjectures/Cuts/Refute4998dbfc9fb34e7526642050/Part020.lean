import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part019

open MvPolynomial

namespace Port322
section Source062
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
variable {v : τ → ℝ}
variable {c : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S} {j : σ → τ}
section
variable {F : Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ : F}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Deg.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Deg.prod fun i _ => (hx i).pow _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.subst_of_coeff
    (hc : ∀ m ∈ f.support, Deg v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Deg.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Deg.finsuppPow m hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.subst (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  refine Deg.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonneg.mpr (hf m hm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Low.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Low.prod fun i _ => (hx i).pow _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.subst_of_coeff
    (hc : ∀ m ∈ f.support, Low v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Low.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Low.finsuppPow m hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.subst (hf : Low w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.subst_of_coeff
    (hc : ∀ m ∈ f.support, High v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  rw [as_sum f, map_sum]
  refine High.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul_low (Low.finsuppPow m hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.subst (hf : High w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  refine High.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).high (sub_neg.mpr (hf m hm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.subst_of_coeff
    (hc : ∀ m ∈ f.support, Homog v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) :=
  Homog.of (Deg.subst_of_coeff (fun m hm => (hc m hm).deg) (fun i => (hx i).deg))
    (Low.subst_of_coeff (fun m hm => (hc m hm).low) (fun i => (hx i).low))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.subst (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) := by
  refine Homog.subst_of_coeff (fun m hm => ?_) hx
  rw [hf m hm, sub_self]
  exact hc _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.eval₂Hom (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (c r)) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.aeval [Algebra R S] (hf : Deg w d f) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, Erdos322Aux.rootAlias04]
    exact Deg.C le_rfl
  · simpa only [aeval_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.rename (hf : Deg w d f) (hj : ∀ i, v (j i) ≤ w i) :
    Deg v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Deg.C le_rfl
  · intro i; rw [rename_X]; exact Deg.X (hj i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.eval₂Hom (hf : Low w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.aeval [Algebra R S] (hf : Low w d f) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, Erdos322Aux.rootAlias04]
    exact Low.C le_rfl
  · simpa only [aeval_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.rename (hf : Low w d f) (hj : ∀ i, w i ≤ v (j i)) :
    Low v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.eval₂Hom (hf : High w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.aeval [Algebra R S] (hf : High w d f) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, Erdos322Aux.rootAlias04]
    exact Low.C le_rfl
  · simpa only [aeval_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.rename (hf : High w d f) (hj : ∀ i, w i ≤ v (j i)) :
    High v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.eval₂Hom (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (c r)) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.aeval [Algebra R S] (hf : Homog w d f) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, Erdos322Aux.rootAlias04]
    exact Homog.C rfl
  · simpa only [aeval_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.rename (hf : Homog w d f) (hj : ∀ i, v (j i) = w i) :
    Homog v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Homog.C rfl
  · intro i; rw [rename_X]; exact Homog.X (hj i)
end OAI.NumberTheory.ABC.Witt
end
end
end Source062
section Source063
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
universe z v u b a
variable {p s : ℕ} {σ : Type z} {τ : Type v} {R : Type u} {ι : Type b} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}
section
open AddMonoidAlgebra
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem single_rees (f : MvPolynomial τ R) :
    (∀ a, Deg w a ((single d f).coeff a)) ↔ Deg w d f := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact Deg.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def rees (w : τ → ℝ) :
    Subring (AddMonoidAlgebra (MvPolynomial τ R) ℝ) := {
  carrier := {F | ∀ a, Deg w a (F.coeff a)}
  zero_mem' := fun _ => Deg.zero
  one_mem' := (single_rees (d := 0) 1).mpr (Deg.one le_rfl)
  , add_mem' hx hy a := (hx a).add (hy a)
  neg_mem' hx a := (hx a).neg
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine Deg.sum fun b _ => ?_
    simpa using (hx b).mul (hy (-b+a)) }
variable [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem mem_witt_subring {A : Type a} [CommRing A] (S : Subring A) (z : W p s A) :
    let _wa := @W.ringData.{a}
    z ∈ (W.map (p := p) (s := s) S.subtype).range ↔ ∀ j, z.slot j ∈ S := by
  intro _wa
  constructor
  · rintro ⟨x,rfl⟩ j; exact (x.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨z.slot j, h j⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem wdeg_iff_rees :
    let _ws := @W.ringData.{max u v}
    WDeg w d x ↔
    W.teich (single d (1 : MvPolynomial τ R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) (rees (R := R) w).subtype).range := by
  intro _ws
  refine Iff.trans ?_ (Iff.symm (mem_witt_subring (p := p) (s := s) (rees (R := R) w) _))
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (single_rees _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.add (hx : WDeg w d x) (hy : WDeg w d y) :
    let _ws := @W.ringData.{max u v}
    WDeg w d (x + y) := by
  intro _ws
  simp only [wdeg_iff_rees] at *
  rw [map_add, mul_add]
  exact add_mem hx hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.neg (hx : WDeg w d x) :
    let _ws := @W.ringData.{max u v}
    WDeg w d (-x) := by
  intro _ws
  simp only [wdeg_iff_rees] at *
  rw [map_neg, mul_neg _ (W.map (singleZeroRingHom (M := ℝ)) x)]
  exact neg_mem hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.mul (hx : WDeg w d x) (hy : WDeg w e y) :
    let _ws := @W.ringData.{max u v}
    WDeg w (d+e) (x * y) := by
  intro _ws
  simp only [wdeg_iff_rees] at *
  have h : single (d+e) (1 : MvPolynomial τ R) = single d 1 * single e 1 := by
    rw [single_mul_single, one_mul]
  rw [map_mul, h, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wlow_iff_wdeg_neg : WLow w d x ↔ WDeg (-w) (-d) x := by
  simp only [WLow, Low, WDeg, Deg, OnSupp, weight_neg, neg_mul, neg_le_neg_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.deg (hx : WHomog w d x) : WDeg w d x := fun j => (hx j).deg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.low (hx : WHomog w d x) : WLow w d x := fun j => (hx j).low
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.of (hx : WDeg w d x) (hl : WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.mono (hx : WDeg w d x) (h : d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.mono (hx : WLow w d x) (h : e ≤ d) : WLow w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.any (hw : ∀ i, 0 ≤ w i) : WLow w 0 x := by
  intro j
  rw [zero_mul]
  exact Low.any hw
variable [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.add (hx : WLow w d x) (hy : WLow w d y) :
    let _ws := @W.ringData.{max u v}
    WLow w d (x + y) := by
  intro _ws
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.add hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.neg (hx : WLow w d x) :
    let _ws := @W.ringData.{max u v}
    WLow w d (-x) := by
  intro _ws
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.mul (hx : WLow w d x) (hy : WLow w e y) :
    let _ws := @W.ringData.{max u v}
    WLow w (d+e) (x * y) := by
  intro _ws
  simp only [wlow_iff_wdeg_neg] at *
  rw [neg_add]
  exact hx.mul hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.add (hx : WHomog w d x) (hy : WHomog w d y) :
    let _ws := @W.ringData.{max u v}
    WHomog w d (x + y) :=
  let _ws := @W.ringData.{max u v}
  WHomog.of (hx.deg.add hy.deg) (hx.low.add hy.low)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.neg (hx : WHomog w d x) :
    let _ws := @W.ringData.{max u v}
    WHomog w d (-x) :=
  let _ws := @W.ringData.{max u v}
  WHomog.of hx.deg.neg hx.low.neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.mul (hx : WHomog w d x) (hy : WHomog w e y) :
    let _ws := @W.ringData.{max u v}
    WHomog w (d+e) (x * y) :=
  let _ws := @W.ringData.{max u v}
  WHomog.of (hx.deg.mul hy.deg) (hx.low.mul hy.low)
variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem prod_aux {M : Type*} [CommMonoid M] {f : ι → M} {c : ι → ℝ}
    {B : ℝ → M → Prop} (hmul : ∀ {x y d e}, B d x → B e y → B (d+e) (x * y))
    (hone : B 0 1) (h : ∀ i ∈ t, B (c i) (f i)) :
    B (∑ i ∈ t, c i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hmul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.zero :
    let _ws := @W.ringData.{max u v}
    WDeg w d (0 : W p s (MvPolynomial τ R)) := by
  intro _ws j; rw [W.slot_zero]; exact Deg.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.sub (hx : WDeg w d x) (hy : WDeg w d y) :
    let _ws := @W.ringData.{max u v}
    WDeg w d (x - y) := by
  intro _ws
  rw [sub_eq_add_neg]; exact hx.add hy.neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.sum (h : ∀ i ∈ t, WDeg w d (z i)) :
    let _ws := @W.ringData.{max u v}
    WDeg w d (∑ i ∈ t, z i) :=
  let _ws := @W.ringData.{max u v}
  Finset.sum_induction _ _ (fun _ _ => WDeg.add) WDeg.zero h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.map_C {x : W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Deg.C le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.one :
    let _ws := @W.ringData.{max u v}
    WDeg w 0 (1 : W p s (MvPolynomial τ R)) := by
  intro _ws
  let _wr := @W.ringData.{u}
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WDeg.map_C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.prod {c : ι → ℝ} (h : ∀ i ∈ t, WDeg w (c i) (z i)) :
    let _ws := @W.ringData.{max u v}
    WDeg w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  let _ws := @W.ringData.{max u v}
  prod_aux WDeg.mul WDeg.one h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.pow (hx : WDeg w d x) (n : ℕ) :
    let _ws := @W.ringData.{max u v}
    WDeg w (n * d) (x ^ n) := by
  intro _ws
  simpa using WDeg.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.zero :
    let _ws := @W.ringData.{max u v}
    WLow w d (0 : W p s (MvPolynomial τ R)) := by
  intro _ws j; rw [W.slot_zero]; exact Low.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.sub (hx : WLow w d x) (hy : WLow w d y) :
    let _ws := @W.ringData.{max u v}
    WLow w d (x - y) := by
  intro _ws
  rw [sub_eq_add_neg]; exact hx.add hy.neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.sum (h : ∀ i ∈ t, WLow w d (z i)) :
    let _ws := @W.ringData.{max u v}
    WLow w d (∑ i ∈ t, z i) :=
  let _ws := @W.ringData.{max u v}
  Finset.sum_induction _ _ (fun _ _ => WLow.add) WLow.zero h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.map_C {x : W p s R} : WLow w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Low.C le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.one :
    let _ws := @W.ringData.{max u v}
    WLow w 0 (1 : W p s (MvPolynomial τ R)) := by
  intro _ws
  let _wr := @W.ringData.{u}
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WLow.map_C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.prod {c : ι → ℝ} (h : ∀ i ∈ t, WLow w (c i) (z i)) :
    let _ws := @W.ringData.{max u v}
    WLow w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  let _ws := @W.ringData.{max u v}
  prod_aux WLow.mul WLow.one h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.pow (hx : WLow w d x) (n : ℕ) :
    let _ws := @W.ringData.{max u v}
    WLow w (n * d) (x ^ n) := by
  intro _ws
  simpa using WLow.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.zero :
    let _ws := @W.ringData.{max u v}
    WHomog w d (0 : W p s (MvPolynomial τ R)) := by
  intro _ws j; rw [W.slot_zero]; exact Homog.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.sub (hx : WHomog w d x) (hy : WHomog w d y) :
    let _ws := @W.ringData.{max u v}
    WHomog w d (x - y) := by
  intro _ws
  rw [sub_eq_add_neg]; exact hx.add hy.neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.sum (h : ∀ i ∈ t, WHomog w d (z i)) :
    let _ws := @W.ringData.{max u v}
    WHomog w d (∑ i ∈ t, z i) :=
  let _ws := @W.ringData.{max u v}
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.map_C {x : W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Homog.C rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.one :
    let _ws := @W.ringData.{max u v}
    WHomog w 0 (1 : W p s (MvPolynomial τ R)) := by
  intro _ws
  let _wr := @W.ringData.{u}
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WHomog.map_C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.prod {c : ι → ℝ} (h : ∀ i ∈ t, WHomog w (c i) (z i)) :
    let _ws := @W.ringData.{max u v}
    WHomog w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  let _ws := @W.ringData.{max u v}
  prod_aux WHomog.mul WHomog.one h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.pow (hx : WHomog w d x) (n : ℕ) :
    let _ws := @W.ringData.{max u v}
    WHomog w (n * d) (x ^ n) := by
  intro _ws
  simpa using WHomog.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.teich {f : MvPolynomial τ R} (hf : Deg w d f) :
    WDeg w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Deg.zero
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.slot_zero [NeZero s] (hx : WDeg w d x) :
    Deg w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.add_weight {w' : τ → ℝ} (hx : WDeg w d x) (hx' : WDeg w' e x) :
    WDeg (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.scaled (hx : WDeg w d x) {c : ℝ} (hc : 0 ≤ c) :
    WDeg (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.teich {f : MvPolynomial τ R} (hf : Low w d f) :
    WLow w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Low.zero
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.slot_zero [NeZero s] (hx : WLow w d x) :
    Low w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.add_weight {w' : τ → ℝ} (hx : WLow w d x) (hx' : WLow w' e x) :
    WLow (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.scaled (hx : WLow w d x) {c : ℝ} (hc : 0 ≤ c) :
    WLow (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.teich {f : MvPolynomial τ R} (hf : Homog w d f) :
    WHomog w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Homog.zero
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.slot_zero [NeZero s] (hx : WHomog w d x) :
    Homog w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.add_weight {w' : τ → ℝ} (hx : WHomog w d x) (hx' : WHomog w' e x) :
    WHomog (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.scaled (hx : WHomog w d x) (c : ℝ) :
    WHomog (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled c
end OAI.NumberTheory.ABC.Witt
end
end
end Source063
section Source064
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
universe z v u b a
variable {p s : ℕ} {σ : Type z} {τ : Type v} {R : Type u} {ι : Type b} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}
namespace WEnergy
variable [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trunc (hx : WEnergy w x) (j : Fin s) :
    WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x) := by
  intro i
  rw [W.slot_trunc]
  refine (hx _).mono ?_
  rw [Fin.val_castLE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (Nat.cast_nonneg _) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_trunc (h : ∀ j : Fin s, WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x)) :
    WEnergy w x :=
  fun j => h j (Fin.last _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add (hx : WEnergy w x) (hy : WEnergy w y) :
    let _ws := @W.ringData.{max u v}
    WEnergy w (x + y) := by
  intro _ws
  refine of_trunc fun j => ?_
  rw [map_add]; exact (hx.trunc j).add (hy.trunc j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neg (hx : WEnergy w x) :
    let _ws := @W.ringData.{max u v}
    WEnergy w (-x) := by
  intro _ws
  refine of_trunc fun j => ?_
  rw [map_neg]; exact (hx.trunc j).neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub (hx : WEnergy w x) (hy : WEnergy w y) :
    let _ws := @W.ringData.{max u v}
    WEnergy w (x - y) := by
  intro _ws
  rw [sub_eq_add_neg]; exact hx.add hy.neg
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_deg_zero (h : WDeg w 0 x) : WEnergy w x :=
  fun j => h.mono (Nat.cast_nonneg j.val) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero :
    let _ws := @W.ringData.{max u v}
    WEnergy w (0 : W p s (MvPolynomial τ R)) :=
  let _ws := @W.ringData.{max u v}
  of_deg_zero WDeg.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_C {x : W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one :
    let _ws := @W.ringData.{max u v}
    WEnergy w (1 : W p s (MvPolynomial τ R)) :=
  let _ws := @W.ringData.{max u v}
  of_deg_zero WDeg.one
variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum (h : ∀ i ∈ t, WEnergy w (z i)) :
    let _ws := @W.ringData.{max u v}
    WEnergy w (∑ i ∈ t, z i) :=
  let _ws := @W.ringData.{max u v}
  Finset.sum_induction _ _ (fun _ _ => add) zero h
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single {i : ℕ} {f : MvPolynomial τ R} (hf : Deg w (i * (p:ℝ)^i) f) :
    WEnergy w (W.single (p := p) (s := s) i f) := by
  intro j; rw [W.slot_single]
  split
  · subst i; exact hf
  · exact Deg.zero
variable [CharP R p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul (hx : WEnergy w x) (hy : WEnergy w y) :
    let _ws := @W.ringData.{max u v}
    WEnergy w (x * y) := by
  intro _ws
  rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [W.single_mul_single]
  apply single
  rw [Nat.cast_add, pow_add, add_mul]
  refine Deg.mul ?_ ?_
  · convert (hx i).pow (p^j.val) using 1
    rw [Nat.cast_pow]
    ring
  · convert (hy j).pow (p^i.val) using 1
    rw [Nat.cast_pow]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod (h : ∀ i ∈ t, WEnergy w (z i)) :
    let _ws := @W.ringData.{max u v}
    WEnergy w (∏ i ∈ t, z i) :=
  let _ws := @W.ringData.{max u v}
  Finset.prod_induction _ _ (fun _ _ => mul) one h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow (hx : WEnergy w x) (n : ℕ) :
    let _ws := @W.ringData.{max u v}
    WEnergy w (x^n) := by
  intro _ws
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx
end WEnergy
end OAI.NumberTheory.ABC.Witt
end
end
end Source064
section Source065
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
universe v b u a
variable {p s : ℕ} {σ : Type v} {τ : Type b} {R : Type u} {S : Type a} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wt_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wt_pos (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 0 < wt p i :=
  pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_wt (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ energy p i :=
  mul_nonneg (Nat.cast_nonneg _) (wt_nonneg p i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaledWt_nonneg (p : ℕ) (hv : ∀ i, 0 ≤ v i) (i : σ × Fin s) :
    0 ≤ scaledWt p v i :=
  mul_nonneg (hv _) (wt_nonneg p i)
section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WDeg.wx_scaled :
    WDeg (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Deg.waeval (hf : Deg v' d f)
    (hx : ∀ i j, Deg w (v' (i, j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.waeval_scaled (hf : Deg (scaledWt p v) d f)
    (hx : ∀ i, WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.waeval_wt (hf : Deg (wt p) d f)
    (hx : ∀ i, WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WLow.wx_scaled :
    WLow (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Low.X le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem WLow.wx :
    WLow (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Low.X le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Low.waeval (hf : Low v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.waeval_scaled (hf : Low (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.waeval_wt (hf : Low (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem High.waeval (hf : High v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    High w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.waeval_scaled (hf : High (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.waeval_wt (hf : High (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem WHomog.wx_scaled :
    WHomog (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Homog.X rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Homog.waeval (hf : Homog v' d f)
    (hx : ∀ i j, Homog w (v' (i, j)) ((x i).slot j)) :
    Homog w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.waeval_scaled (hf : Homog (scaledWt p v) d f)
    (hx : ∀ i, WHomog w (v i) (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.waeval_wt (hf : Homog (wt p) d f)
    (hx : ∀ i, WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem WEnergy.wx :
    WEnergy (energy p) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.waeval_energy (hf : Deg (energy p) d f)
    (hx : ∀ i, WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
end
variable [Fact p.Prime] {f : WP σ s R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Deg.shift (hf : Deg (wt p) d f) (z : σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) := by
  let _ws := @W.ringData.{max u v}
  unfold Witt.shift
  exact hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.shift_scaled (hf : Deg (scaledWt p v) d f)
    (hv : ∀ i, 0 ≤ v i) (z : σ → W p s R) :
    Deg (scaledWt p v) d (Witt.shift z f) := by
  let _ws := @W.ringData.{max u v}
  unfold Witt.shift
  exact hf.waeval_scaled fun _ => (WDeg.map_C.mono (hv _)).add WDeg.wx_scaled
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.shift_energy (hf : Deg (energy p) d f) (z : σ → W p s R) :
    Deg (energy p) d (Witt.shift z f) := by
  let _ws := @W.ringData.{max u v}
  unfold Witt.shift
  exact hf.waeval_energy fun _ => WEnergy.map_C.add WEnergy.wx
end OAI.NumberTheory.ABC.Witt
end
end
end Source065
section Source067
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open MvPolynomial
variable {K V σ : Type*} [Field K] [AddCommGroup V] [Module K V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PerfectOn (b : V →ₗ[K] V →ₗ[K] K) (S : Submodule K V) : Prop :=
  (b.compl₁₂ S.subtype S.subtype).IsPerfPair
namespace PerfectOn
variable {b : V →ₗ[K] V →ₗ[K] K} {S : Submodule K V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma flip (h : PerfectOn b S) : PerfectOn b.flip S :=
  LinearMap.IsPerfPair.flip h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_right [FiniteDimensional K S]
    (h : ∀ x ∈ S, (∀ y ∈ S, b y x = 0) → x = 0) : PerfectOn b S := by
  let f : S →ₗ[K] S →ₗ[K] K := (b.compl₁₂ S.subtype S.subtype).flip
  suffices f.IsPerfPair from LinearMap.IsPerfPair.flip this
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => Subtype.ext ?_
    exact h x x.property fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩
  have hd : Module.finrank K S = Module.finrank K (Module.Dual K S) :=
    (Subspace.dual_finrank_eq (K := K) (V := S)).symm
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) hd).mp hi
  exact LinearMap.IsPerfPair.of_bijective f ⟨hi, hs⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ext_right (h : PerfectOn b S) {x x' : V} (hx : x ∈ S) (hx' : x' ∈ S)
    (e : ∀ y ∈ S, b y x = b y x') : x = x' := by
  let f := b.compl₁₂ S.subtype S.subtype
  let : f.IsPerfPair := h
  have he : (⟨x, hx⟩ : S) = ⟨x', hx'⟩ :=
    (LinearMap.IsPerfPair.bijective_right f).injective (LinearMap.ext fun y => e y y.property)
  exact congrArg Subtype.val he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def response (h : PerfectOn b S) : Module.Dual K V →ₗ[K] V :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  S.subtype.comp (f.flip.toPerfPair.symm.toLinearMap.comp S.dualRestrict)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_response (h : PerfectOn b S) (l : Module.Dual K V) :
    h.response l ∈ S := (show ∀ x : S, (x : V) ∈ S from Subtype.property) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma apply_response (h : PerfectOn b S) (l : Module.Dual K V) {y : V} (hy : y ∈ S) :
    b y (h.response l) = l y :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  f.apply_toPerfPair_flip (S.dualRestrict l) ⟨y, hy⟩
end PerfectOn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma detect_monomial (f : MvPolynomial σ K →ₗ[K] V) {x : MvPolynomial σ K} (h : f x ≠ 0) :
    ∃ m ∈ x.support, f (monomial m 1) ≠ 0 := by
  contrapose! h
  rw [x.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  simpa only [← map_smul, smul_zero, smul_monomial, smul_eq_mul, mul_one] using
    congrArg ((x.coeff m) • ·) (h m hm)
variable {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
variable {M : Type*} [AddCommMonoid M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GradedPair (b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K)
    (w : σ → M) : Prop :=
  ∀ ⦃m n : σ →₀ ℕ⦄, b (monomial m 1) (monomial n 1) ≠ 0 →
    Finsupp.weight w m = Finsupp.weight w n
namespace GradedPair
variable {w : σ → M}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma flip (h : GradedPair b w) : GradedPair b.flip w := fun _ _ h' => (h h').symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma detect_overlap (h : GradedPair b w) {x y : MvPolynomial σ K} (hxy : b x y ≠ 0) :
    ∃ m ∈ x.support, ∃ n ∈ y.support, Finsupp.weight w m = Finsupp.weight w n := by
  obtain ⟨m, hm, h'⟩ := detect_monomial (b.flip y) hxy
  obtain ⟨n, hn, h''⟩ := detect_monomial (b (monomial m 1)) h'
  exact ⟨m, hm, n, hn, h h''⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma detect_support (h : GradedPair b w) {S : Set (σ →₀ ℕ)}
    (hp : PerfectOn b (restrictSupport K S))
    {x : MvPolynomial σ K} (hx : x ∈ restrictSupport K S) {m : σ →₀ ℕ}
    (hm : m ∈ x.support) :
    ∃ n ∈ S, Finsupp.weight w n = Finsupp.weight w m ∧ b (monomial n 1) x ≠ 0 := by
  classical
  let x' := weightedHomogeneousComponent w (Finsupp.weight w m) x
  have hx' : x' ∈ restrictSupport K S := by
    rw [mem_restrictSupport_iff, support_weightedHomogeneousComponent]
    exact Set.Subset.trans (Finset.coe_subset.mpr (Finset.filter_subset ..)) hx
  have hex : ∃ y ∈ restrictSupport K S, b y x' ≠ 0 := by
    by_contra! hc
    have e : x' = 0 := hp.ext_right hx' (Submodule.zero_mem _) fun y hy =>
      (hc y hy).trans (map_zero _).symm
    exact mem_support_iff.mp hm (by
      simpa [x', coeff_weightedHomogeneousComponent] using
        congrArg (fun q => AddMonoidAlgebra.coeff q m) e)
  obtain ⟨y, hy, h'⟩ := hex
  obtain ⟨n, hn, hn'⟩ := detect_monomial (b.flip x') h'
  change b (monomial n 1) x' ≠ 0 at hn'
  obtain ⟨a, ha, hna⟩ := detect_monomial _ hn'
  rw [support_weightedHomogeneousComponent] at ha
  have e := (h hna).trans (Finset.mem_filter.mp ha).2
  refine ⟨n, hy hn, e, fun hc => ?_⟩
  obtain ⟨a', ha', hna'⟩ := detect_monomial (b (monomial n 1)) (x := x' - x)
    (by rw [map_sub, hc, sub_zero]; exact hn')
  exact mem_support_iff.mp ha' (by simp [x', coeff_weightedHomogeneousComponent, ← h hna', e])
end GradedPair
end OAI.NumberTheory.ABC.Polar
end
end
end Source067
section Source068
section
namespace OAI.NumberTheory.ABC.Homogeneous
open MvPolynomial
variable {R S M σ τ : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
variable {w : σ → M} {v : τ → M} {m : M} {f : MvPolynomial σ R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma induction_on_C_add_X
    {motive : (m : M) → (p : MvPolynomial σ R) → IsWeightedHomogeneous w p m → Prop}
    (hf : IsWeightedHomogeneous w f m)
    (zero : ∀ n, motive n 0 (isWeightedHomogeneous_zero R w n))
    (C : ∀ a : R, motive 0 (C a) (isWeightedHomogeneous_C w a))
    (add : ∀ n p q hp hq, motive n p hp → motive n q hq → motive n (p + q) (hp.add hq))
    (mul_X : ∀ n p i hp, motive n p hp →
      motive (n + w i) (p * X i) (hp.mul (isWeightedHomogeneous_X R w i))) :
    motive m f hf := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact zero _
  | add p q hp hq ihp ihq => exact add _ _ _ _ _ ihp ihq
  | monomial d r hr =>
    have hm := isWeightedHomogeneous_monomial w d r hr
    obtain ⟨n, hn, ih⟩ : ∃ n hn, motive n (monomial d r) hn := by
      refine induction_on_monomial (motive := fun p => ∃ n hn, motive n p hn) ?_ ?_ d r
      · exact fun a => ⟨_, _, C a⟩
      · rintro p i ⟨n, hp, H⟩
        exact ⟨_, _, mul_X n p i hp H⟩
    change motive _ _ hm
    generalize monomial d r = p at *
    by_cases hp : p = 0
    · subst p; exact zero _
    obtain rfl := IsWeightedHomogeneous.inj_right hp hm hn
    exact ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smul (hf : IsWeightedHomogeneous w f m) (r : R) :
    IsWeightedHomogeneous w (r • f) m :=
  (weightedHomogeneousSubmodule R w m).smul_mem _ hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma aeval [Algebra R S] (hf : IsWeightedHomogeneous w f m)
    {g : σ → MvPolynomial τ S}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (aeval g f) m := by
  induction hf using induction_on_C_add_X with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | C => rw [aeval_C, Erdos322Aux.rootAlias04]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ _ i _ hp => rw [map_mul, aeval_X]; exact hp.mul (hg i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bind₁ (hf : IsWeightedHomogeneous w f m)
    {g : σ → MvPolynomial τ R}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (bind₁ g f) m :=
  Homogeneous.aeval hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rename (hf : IsWeightedHomogeneous w f m) {g : σ → τ}
    (hg : ∀ i, v (g i) = w i) :
    IsWeightedHomogeneous v (rename g f) m := by
  rw [rename_eq_aeval]
  exact Homogeneous.aeval hf (g := fun i => X (g i)) (fun i =>
    (hg i) ▸ isWeightedHomogeneous_X R v (g i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map (hf : IsWeightedHomogeneous w f m) (g : R →+* S) :
    IsWeightedHomogeneous w (map g f) m := by
  intro d hd
  rw [coeff_map] at hd
  exact hf (fun h => hd (by rw [h, map_zero]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma reweight {N : Type*} [AddCommMonoid N] (hf : IsWeightedHomogeneous w f m)
    (φ : M →+ N) {w' : σ → N} (hw : ∀ i, w' i = φ (w i)) :
    IsWeightedHomogeneous w' f (φ m) := by
  induction hf using induction_on_C_add_X with
  | zero => exact isWeightedHomogeneous_zero ..
  | C => rw [map_zero]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => exact hp.add hq
  | mul_X _ _ i _ hp =>
    rw [map_add, ← hw i]
    exact hp.mul (isWeightedHomogeneous_X ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma neg {T : Type*} [CommRing T] {p : MvPolynomial σ T}
    (hp : IsWeightedHomogeneous w p m) :
    IsWeightedHomogeneous w (-p) m :=
  (weightedHomogeneousSubmodule T w m).neg_mem hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sub {T : Type*} [CommRing T] {p q : MvPolynomial σ T}
    (hp : IsWeightedHomogeneous w p m) (hq : IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (p - q) m :=
  (weightedHomogeneousSubmodule T w m).sub_mem hp hq
end OAI.NumberTheory.ABC.Homogeneous
end
end Source068
section Source069
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Action (σ K : Type*) [Field K] :=
  MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K)
namespace Action
variable {σ K : Type*} [Field K]
open scoped IsMulCommutative in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_of_commute (op : σ → Module.End K (MvPolynomial σ K))
    (h : ∀ i j, Commute (op i) (op j)) : ∃ a : Action σ K, ∀ i, a (X i) = op i := by
  let S := Algebra.adjoin K (Set.range op)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact h i j)
  let f : σ → S := fun i => ⟨op i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨S.val.comp (aeval f), fun i => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl
variable (a : Action σ K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem C_apply (r : K) (x : MvPolynomial σ K) : a (C r) x = r • x := by
  rw [← algebraMap_eq, a.commutes]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pair : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  a.toLinearMap.compr₂ (lcoeff K 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pair_apply (u x : MvPolynomial σ K) : a.pair u x = constantCoeff (a u x) := by rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pair_mul (u v x : MvPolynomial σ K) : a.pair (u * v) x = a.pair u (a v x) := by
  rw [pair_apply, map_mul]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pair_one (x : MvPolynomial σ K) : a.pair 1 x = constantCoeff x := by
  rw [pair_apply, map_one]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Lowers (w : σ → ℝ) : Prop :=
  ∀ (i : σ) {g : MvPolynomial σ K} {d : ℝ}, Homog w d g → Homog w (d - w i) (a (X i) g)
namespace Lowers
variable {a} {w : σ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma homog (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Homog w e u) (hg : Homog w d g) : Homog w (d - e) (a u g) := by
  have hu' : IsWeightedHomogeneous w u e := fun _ h => hu _ (mem_support_iff.mpr h)
  clear hu
  induction hu' using Homogeneous.induction_on_C_add_X generalizing g d with
  | zero => simp [Homog.zero]
  | C => rw [C_apply, sub_zero]; exact hg.smul _
  | add _ _ _ _ _ hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact (hp hg).add (hq hg)
  | mul_X _ _ i _ ih =>
    rw [mul_comm, map_mul, ← sub_sub]
    exact ha i (ih hg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma graded (ha : a.Lowers w) : GradedPair a.pair w := by
  intro m n h
  apply (sub_eq_zero.mp ?_).symm
  by_contra hn
  exact h (by
    rw [pair_apply]
    exact (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).constantCoeff_eq_zero (Ne.symm hn))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Low w e u) (hg : Deg w d g) : Deg w (d - e) (a u g) := by
  rw [u.as_sum, map_sum, LinearMap.sum_apply]
  refine Deg.sum fun m hm => ?_
  rw [g.as_sum, map_sum]
  exact Deg.sum fun n hn =>
    (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).deg.mono
      (sub_le_sub (hg n hn) (hu m hm))
end Lowers
end Action
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weight_induction {P : ℝ → Prop} (d : ℝ)
    (neg : ∀ e, e < 0 → P e)
    (step : ∀ e, 0 ≤ e → (∀ t, t ≤ e - 1 → P t) → P e) : P d := by
  obtain ⟨n, hn⟩ := exists_nat_gt d
  induction n generalizing d with
  | zero => exact neg d (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge d 0 with h | h
    · exact neg d h
    rw [Nat.cast_succ, ← sub_lt_iff_lt_add] at hn
    exact step d h fun t ht => ih t (ht.trans_lt hn)
variable {σ K : Type*} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev through (K : Type*) [Field K] (w : σ → ℝ) (d : ℝ) :=
  restrictSupport K {m | Finsupp.weight w m ≤ d}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Action.Lowers.perfect [Finite σ] {a : Action σ K} {w : σ → ℝ}
    (ha : a.Lowers w) (hw : ∀ i, 1 ≤ w i) {d : ℝ}
    (kernel : ∀ g, Deg w d g → constantCoeff g = 0 → (∀ i, a (X i) g = 0) → g = 0) :
    PerfectOn a.pair (through K w d) := by
  have hw' (i : σ) := lt_of_lt_of_le zero_lt_one (hw i)
  have : Finite ↥({m | Finsupp.weight w m ≤ d} : Set _) := finite_weight_le hw' d
  have : FiniteDimensional K (through K w d) := Module.Finite.of_basis (basisRestrictSupport ..)
  suffices ∀ e ≤ d, ∀ g, Deg w e g → (∀ u, Deg w e u → a.pair u g = 0) → g = 0 from
    PerfectOn.of_right (this d le_rfl)
  intro e
  induction e using weight_induction with
  | neg e he =>
    exact fun _ _ hg _ => ((Low.any fun i => (hw' i).le).high he).eq_zero hg
  | step e he ih =>
    intro hed g hg h
    apply kernel _ (hg.mono hed)
    · rw [← a.pair_one]
      exact h _ (Deg.one he)
    intro i
    refine ih (e - w i) (sub_le_sub_left (hw i) _)
      ((sub_le_self _ (hw' i).le).trans hed) _ (ha.deg (Low.X le_rfl) hg) ?_
    intro u hu
    rw [← a.pair_mul]
    exact h _ (by simpa using hu.mul (Deg.X (le_refl (w i))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma intertwine {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (a : MvPolynomial σ K →ₐ[K] Module.End K V) (b : MvPolynomial σ K →ₐ[K] Module.End K W)
    (f : V →ₗ[K] W) (hf : ∀ i v, f (a (X i) v) = b (X i) (f v)) (u) (v) :
    f (a u v) = b u (f v) := by
  induction u using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [← algebraMap_eq, a.commutes, b.commutes]
    exact map_smul f r v
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, Module.End.mul_apply, ih, hf]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Action.commutes_with (a : Action σ K) (f : Module.End K (MvPolynomial σ K))
    (h : ∀ i x, f (a (X i) x) = a (X i) (f x)) (u x : MvPolynomial σ K) :
    f (a u x) = a u (f x) :=
  intertwine a a f h u x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma GradedPair.apply_response_all {w : σ → ℝ} {d : ℝ}
    {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    (h : GradedPair b w)
    (hp : PerfectOn b (through K w d)) (l : Module.Dual K (MvPolynomial σ K))
    (hvanish : ∀ m, d < Finsupp.weight w m → l (monomial m 1) = 0)
    (y : MvPolynomial σ K) : b y (hp.response l) = l y := by
  by_contra hc
  obtain ⟨m, _, hm⟩ := detect_monomial (b.flip (hp.response l) - l) (x := y) (sub_ne_zero.mpr hc)
  have hm' : b (monomial m 1) (hp.response l) ≠ l (monomial m 1) := sub_ne_zero.mp hm
  rcases le_or_gt (Finsupp.weight w m) d with e | e
  · exact hm' (hp.apply_response _ (Deg.monomial e))
  rw [hvanish m e] at hm'
  obtain ⟨n, hn, h'⟩ := detect_monomial _ hm'
  rw [h h'] at e
  exact e.not_ge (hp.mem_response l hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma PerfectOn.ext_monomial {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d : ℝ} (hp : PerfectOn b (through K w d))
    {g f : MvPolynomial σ K} (hg : Deg w d g) (hf : Deg w d f)
    (h : ∀ m, Finsupp.weight w m ≤ d → b (monomial m 1) g = b (monomial m 1) f) :
    g = f := by
  refine hp.ext_right hg hf fun y hy => ?_
  by_contra hc
  obtain ⟨m, hm, e⟩ := detect_monomial (b.flip g - b.flip f) (x := y) (sub_ne_zero.mpr hc)
  exact sub_ne_zero.mp e (h m (hy hm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma GradedPair.zero_of_deg_lt {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d e : ℝ} (hb : GradedPair b w)
    {u f : MvPolynomial σ K} (hu : Homog w e u) (hf : Deg w d f) (h : d < e) : b u f = 0 := by
  by_contra hc
  obtain ⟨m, hm, n, hn, e'⟩ := hb.detect_overlap hc
  exact h.not_ge (((hu m hm).symm.trans e').le.trans (hf n hn))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Action.Lowers.deg' {a : Action σ K} {w : σ → ℝ} (ha : a.Lowers w) (hw : ∀ i, 0 ≤ w i)
    (u) {d : ℝ} {g} (hg : Deg w d g) : Deg w d (a u g) := by
  simpa using ha.deg (u := u) (Low.any hw) hg
end OAI.NumberTheory.ABC.Polar
end
end
end Source069
end Port322
namespace Port322
section Source043
section
namespace OAI.NumberTheory.ABC.Transport
variable {ι α β : Type} [Fintype ι]
namespace Match
open Function
variable {x y : ι → α} {a : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm (h : Match x y a) : Match y x a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  let E : {i // y i ≠ x (e.symm i)} ≃ {i // x i ≠ y (e i)} :=
    e.symm.subtypeEquiv fun _ => by rw [e.apply_symm_apply]; exact ne_comm
  simpa only [Nat.card_congr E] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map (h : Match x y a) (f : α → β) :
    Match (fun i => f (x i)) (fun i => f (y i)) a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) he⟩
  exact Nat.card_le_card_of_injective _
    (Subtype.impEmbedding _ _ (fun _ => mt (congrArg f))).injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_partial (hx : Injective x) (bad : ι → Prop)
    (hbad : (Nat.card {i // bad i} : ℝ) ≤ a * Fintype.card ι)
    (h : ∀ i, ¬ bad i → ∃ j, y j = x i) : Match x y a := by
  choose f hf using fun i : {i // ¬ bad i} => h i.val i.property
  have inj : Injective f := by
    intro i j he
    apply Subtype.ext
    apply hx
    rw [← hf i, ← hf j, he]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective inj
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) hbad⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro i hne
  by_contra hb
  let j : {i // ¬ bad i} := ⟨i, hb⟩
  apply hne
  change x j.val = y (e j.val)
  rw [he, hf]
end Match
end OAI.NumberTheory.ABC.Transport
end
end Source043
section Source044
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder
variable {G ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G} {h h' ℓ ℓ' : ℝ}
section
variable [Mul G] {P : PacketSys G}
namespace Trip
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (t : Trip P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans (t : Trip P x y h ℓ) (u : Trip P y z h' ℓ') :
    Trip P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reindex (t : Trip P x y h ℓ) (e f : κ ≃ ι) :
    Trip P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Trip P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem batch {x y : ι × κ → G}
    (t : ∀ i, Trip P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)
end Trip
namespace Ride
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (t : Ride P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm (t : Ride P x y h ℓ) : Ride P y x h ℓ :=
  ⟨t.backward, t.forward⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans (t : Ride P x y h ℓ) (u : Ride P y z h' ℓ') :
    Ride P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reindex₂ (t : Ride P x y h ℓ) (e f : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reindex (t : Ride P x y h ℓ) (e : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Ride P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl (P : PacketSys G) (x : ι → G) : Ride P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem batch {x y : ι × κ → G}
    (t : ∀ i, Ride P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩
end Ride
end
section Translation
variable [Semigroup G] {P : PacketSys G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Trip.leftTranslate (t : Trip P x y h ℓ) (g : G) :
    Trip P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ride.leftTranslate (t : Ride P x y h ℓ) (g : G) :
    Ride P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩
end Translation
end OAI.NumberTheory.ABC.Transport
end
end Source044
section Source045
section
namespace OAI.NumberTheory.ABC.Transport
open Fintype
namespace EvenFibers
variable {ι κ τ : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_prod {f : κ → ι} (e : κ ≃ ι × τ) (hef : ∀ j, (e j).1 = f j) :
    EvenFibers f := by
  have h (i : ι) : Nat.card {j // f j = i} = Nat.card τ := by
    let e' : {j // f j = i} ≃ {x : ι × τ // x.1 = i} :=
      e.subtypeEquiv (by intro j; simp only [hef])
    exact Nat.card_congr <| e'.trans <|
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = i)).trans <|
        Equiv.uniqueProd _ _
  exact fun a b => (h a).trans (h b).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equiv (e : κ ≃ ι) : EvenFibers (e : κ → ι) :=
  of_prod (e.trans (Equiv.prodUnique ι Unit).symm) fun _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem id : EvenFibers (id : ι → ι) := equiv (Equiv.refl _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fst : EvenFibers (Prod.fst : ι × κ → ι) :=
  of_prod (Equiv.refl _) fun _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem snd : EvenFibers (Prod.snd : ι × κ → κ) :=
  of_prod (Equiv.prodComm _ _) fun _ => rfl
variable [Fintype ι] [Fintype κ] {f : κ → ι}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_mul (hf : EvenFibers f) (i : ι) :
    card ι * Nat.card {j // f j = i} = card κ := by
  classical
  rw [← card_congr (Equiv.sigmaFiberEquiv f), card_sigma]
  have h (a : ι) : card {j // f j = a} = Nat.card {j // f j = i} := by
    rw [← Nat.card_eq_fintype_card]
    exact hf a i
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_fiber (hf : EvenFibers f) (i : ι) :
    Nat.card {j // f j = i} = card κ / card ι := by
  have : Nonempty ι := ⟨i⟩
  exact Nat.eq_div_of_mul_eq_right card_ne_zero (hf.card_mul i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_prod (hf : EvenFibers f) :
    ∃ e : κ ≃ ι × Fin (card κ / card ι), ∀ j, (e j).1 = f j := by
  classical
  let e (i : ι) : {j // f j = i} ≃ Fin (card κ / card ι) :=
    equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hf.card_fiber])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e), fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dvd (hf : EvenFibers f) : card ι ∣ card κ := by
  obtain ⟨e, -⟩ := hf.exists_prod
  rw [card_congr e, card_prod]
  exact dvd_mul_right _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_of_dvd (h : card ι ∣ card κ) :
    ∃ f : κ → ι, EvenFibers f := by
  obtain ⟨d, hd⟩ := h
  let e : κ ≃ ι × Fin d := equivOfCardEq (by simpa only [card_prod, card_fin] using hd)
  exact ⟨fun j => (e j).1, of_prod e fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp [Fintype τ] {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) :
    EvenFibers (f ∘ g) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  apply of_prod (d.trans ((e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  intro t
  change (e (d t).1).1 = f (g t)
  rw [he, hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_perm {g : κ → ι} (hf : EvenFibers f) (hg : EvenFibers g) :
    ∃ e : Equiv.Perm κ, ∀ j, f j = g (e j) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  refine ⟨e.trans d.symm, fun j => ?_⟩
  rw [← he, ← hd, Equiv.trans_apply, Equiv.apply_symm_apply]
end EvenFibers
end OAI.NumberTheory.ABC.Transport
end
end Source045
section Source046
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Routing (G H : Type) [Mul G] [AddCommMonoid H] [Preorder H] where
  ride {ι : Type} [Fintype ι] (x y : ι → G) (h : H) (ℓ : ℝ) : Prop
  mono {ι : Type} [Fintype ι] {x y : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → h ≤ h' → ℓ ≤ ℓ' → ride x y h' ℓ'
  symm {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ride y x h ℓ
  trans {ι : Type} [Fintype ι] {x y z : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → ride y z h' ℓ' → ride x z (h + h') (ℓ + ℓ')
  reindex {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ∀ e f : κ ≃ ι, ride (x ∘ e) (y ∘ f) h ℓ
  of_match {ι : Type} [Fintype ι] {x y : ι → G} {ℓ : ℝ} :
    Match x y ℓ → ride x y 0 ℓ
  batch {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι × κ → G} {h : H} {ℓ : ℝ} :
    (∀ i, ride (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) → ride x y h ℓ
  leftTranslate {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    (∀ a b c : G, a * b * c = a * (b * c)) → ride x y h ℓ →
      ∀ g : G, ride (g * x ·) (g * y ·) h ℓ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Routing.plain {G : Type} [Mul G] (P : PacketSys G) : Routing G ℝ where
  ride := Ride P
  mono := Ride.mono
  symm := Ride.symm
  trans := Ride.trans
  reindex := Ride.reindex₂
  of_match := Ride.of_match P
  batch := Ride.batch
  leftTranslate assoc := by
    let : Semigroup G := { mul := (· * ·), mul_assoc := assoc }
    exact Ride.leftTranslate
section General
variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Routing.Shuttle (R : Routing G H) (x : ι → G) (y : κ → G) (h : H) (ℓ : ℝ) (D : ℕ) :
    Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      R.ride (x ∘ f) (y ∘ g) h ℓ
variable {R : Routing G H}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Routing.refl (R : Routing G H) (x : ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Routing.pullback (R : Routing G H) {x y : ι → G} (t : R.ride x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : R.ride (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))
namespace Routing.Shuttle
variable {x : ι → G} {y : κ → G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact R.reindex (R.pullback t ha) e d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : R.ride x w h ℓ) :
    Routing.Shuttle R x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_match [Nonempty ι] (R : Routing G H) {w : ι → G}
    (hm : Match x w ℓ) :
    Routing.Shuttle R x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (R.of_match hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl [Nonempty ι] (R : Routing G H) (x : ι → G) :
    Routing.Shuttle R x x 0 0 (Fintype.card ι) :=
  of_ride_self (R.refl x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm (t : Routing.Shuttle R x y h ℓ D) : Routing.Shuttle R y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => R.symm (t.ride hd hg hf)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (t : Routing.Shuttle R x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem enlarge (t : Routing.Shuttle R x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Routing.Shuttle R x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans_same {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' D) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact R.trans (t.ride hd hf ha) (u.ride hd ha hg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))
end Routing.Shuttle
end General
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Routing.Shuttle.leftTranslate {G H ι κ : Type} [Semigroup G]
    [AddCommMonoid H] [Preorder H] [Fintype ι] [Fintype κ]
    {R : Routing G H} {x : ι → G} {y : κ → G} {h : H} {ℓ : ℝ} {D : ℕ}
    (t : Routing.Shuttle R x y h ℓ D) (a : G) :
    Routing.Shuttle R (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.leftTranslate mul_assoc (t.ride hd hf hg) a⟩
variable {G ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}
section
variable [Mul G] {P : PacketSys G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Shuttle.toRouting {x : ι → G} {y : κ → G} (t : Shuttle P x y h ℓ D) :
    Routing.Shuttle (Routing.plain P) x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Routing.Shuttle.toShuttle {x : ι → G} {y : κ → G}
    (t : Routing.Shuttle (Routing.plain P) x y h ℓ D) :
    Transport.Shuttle P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ride.pullback {x y : ι → G} (t : Ride P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride P (x ∘ f) (y ∘ f) h ℓ :=
  (Routing.plain P).pullback t hf
namespace Shuttle
variable {x : ι → G} {y : κ → G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle P x y h ℓ (Fintype.card τ) :=
  (Routing.Shuttle.of_ride (R := Routing.plain P) hf hg t).toShuttle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : Ride P x w h ℓ) :
    Shuttle P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_match [Nonempty ι] (P : PacketSys G) {w : ι → G}
    (hm : Match x w ℓ) :
    Shuttle P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl [Nonempty ι] (P : PacketSys G) (x : ι → G) :
    Shuttle P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm (t : Shuttle P x y h ℓ D) : Shuttle P y x h ℓ D :=
  t.toRouting.symm.toShuttle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (t : Shuttle P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle P x y h' ℓ' D :=
  (t.toRouting.mono hh hl).toShuttle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem enlarge (t : Shuttle P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle P x y h ℓ E :=
  (t.toRouting.enlarge hE hd).toShuttle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans_same {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' D) :
    Shuttle P x z (h + h') (ℓ + ℓ') D :=
  (t.toRouting.trans_same u.toRouting).toShuttle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' E) :
    Shuttle P x z (h + h') (ℓ + ℓ') (D * E) :=
  (t.toRouting.trans u.toRouting).toShuttle
end Shuttle
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Shuttle.leftTranslate [Semigroup G] {P : PacketSys G} {x : ι → G} {y : κ → G}
    (t : Shuttle P x y h ℓ D) (a : G) :
    Shuttle P (a * x ·) (a * y ·) h ℓ D :=
  (t.toRouting.leftTranslate a).toShuttle
end OAI.NumberTheory.ABC.Transport
end
end Source046
end Port322
namespace Port322
section Source191
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
universe uK uL
variable {K : Type uK} {L : Type uL} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place.Infinity
open NumberField.InfinitePlace
variable (v : InfinitePlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equivMathlib :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    (Place.inf v).Completion ≃ₐ[K] v.Completion :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  { __ := (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
    commutes' _ := rfl }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isometry_equivMathlib : letI := @Place.completionNormedField.{uK}; Isometry (equivMathlib v) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  Isometry.of_dist_eq fun _ _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def embedding : letI := @Place.completionNormedField.{uK}; (Place.inf v).Completion →+* ℂ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isometry_embedding : letI := @Place.completionNormedField.{uK}; Isometry (embedding v) :=
  letI := @Place.completionNormedField.{uK}
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma embedding_algebraMap (x : K) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_embedding (x) : letI := @Place.completionNormedField.{uK}; ‖embedding v x‖ = ‖x‖ :=
  letI := @Place.completionNormedField.{uK}
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x
variable {v}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ringEquivReal (hv : v.IsReal) : letI := @Place.completionNormedField.{uK}; (Place.inf v).Completion ≃+* ℝ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_ringEquivReal (hv : v.IsReal) (x) :
    (ringEquivReal hv x : ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isometry_ringEquivReal (hv : v.IsReal) : letI := @Place.completionNormedField.{uK}; Isometry (ringEquivReal hv) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).comp
    (isometry_equivMathlib v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ringEquivComplex (hv : v.IsComplex) : letI := @Place.completionNormedField.{uK}; (Place.inf v).Completion ≃+* ℂ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ringEquivComplex_apply (hv : v.IsComplex) (x) :
    ringEquivComplex hv x = embedding v x := rfl
variable (v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_ofReal :
    letI := @Place.completionNormedField.{uK}
    ∃ f : ℝ →+* (Place.inf v).Completion, ∀ r, embedding v (f r) = r := by
  let _nK := @Place.completionNormedField.{uK}
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom, fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x : ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev completionNormedAlgebra : letI := @Place.completionNormedField.{uK}; NormedAlgebra ℝ (Place.inf v).Completion :=
  letI := @Place.completionNormedField.{uK}
  { toAlgebra := (exists_ofReal v).choose.toAlgebra
    norm_smul_le r x := by
      change ‖(exists_ofReal v).choose r * x‖ ≤ _
      rw [norm_mul, ←norm_embedding, (exists_ofReal v).choose_spec, Complex.norm_real] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma embedding_algebraMap_real (r : ℝ) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.Infinity.completionNormedAlgebra.{uK}
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r
variable {v}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equivReal (hv : v.IsReal) : letI := @Place.completionNormedField.{uK}; letI := @Place.Infinity.completionNormedAlgebra.{uK}; (Place.inf v).Completion ≃ₐ[ℝ] ℝ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.Infinity.completionNormedAlgebra.{uK}
  { __ := ringEquivReal hv
    commutes' x := Complex.ofReal_injective
      ((coe_ringEquivReal hv _).trans (embedding_algebraMap_real v x)) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_equivReal (hv : v.IsReal) (x) :
    (equivReal hv x : ℂ) = embedding v x :=
  coe_ringEquivReal hv x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isometry_equivReal (hv : v.IsReal) : letI := @Place.completionNormedField.{uK}; Isometry (equivReal hv) :=
  letI := @Place.completionNormedField.{uK}
  isometry_ringEquivReal hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_equivReal (hv : v.IsReal) (x) : letI := @Place.completionNormedField.{uK}; ‖equivReal hv x‖ = ‖x‖ :=
  letI := @Place.completionNormedField.{uK}
  (isometry_equivReal hv).norm_map_of_map_zero (map_zero _) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma equivReal_algebraMap (hv : v.IsReal) (x : K) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    equivReal hv (algebraMap K _ x) = InfinitePlace.embedding_of_isReal hv x :=
  Complex.ofReal_injective (by simp [coe_equivReal, embedding_algebraMap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equivComplex (hv : v.IsComplex) : letI := @Place.completionNormedField.{uK}; letI := @Place.Infinity.completionNormedAlgebra.{uK}; (Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.Infinity.completionNormedAlgebra.{uK}
  { __ := ringEquivComplex hv
    commutes' := embedding_algebraMap_real v }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma equivComplex_apply (hv : v.IsComplex) (x) :
    equivComplex hv x = embedding v x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isometry_equivComplex (hv : v.IsComplex) : letI := @Place.completionNormedField.{uK}; Isometry (equivComplex hv) :=
  letI := @Place.completionNormedField.{uK}
  isometry_embedding v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_equivComplex (hv : v.IsComplex) (x) :
    letI := @Place.completionNormedField.{uK}
    ‖equivComplex hv x‖ = ‖x‖ :=
  letI := @Place.completionNormedField.{uK}
  norm_embedding _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma equivComplex_algebraMap (hv : v.IsComplex) (x : K) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    equivComplex hv (algebraMap K _ x) = v.embedding x :=
  embedding_algebraMap _ _
variable (v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finrank : letI := @Place.completionNormedField.{uK}; letI := @Place.Infinity.completionNormedAlgebra.{uK}; Module.finrank ℝ (Place.inf v).Completion = v.mult := by
  let _nK := @Place.completionNormedField.{uK}
  let _rK := @Place.Infinity.completionNormedAlgebra.{uK}
  rw [InfinitePlace.mult]
  split
  · rename_i h; rw [(equivReal h).toLinearEquiv.finrank_eq, Module.finrank_self]
  · rename_i h
    rw [not_isReal_iff_isComplex] at h
    rw [(equivComplex h).toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma completionFinite : letI := @Place.completionNormedField.{uK}; letI := @Place.Infinity.completionNormedAlgebra.{uK}; FiniteDimensional ℝ (Place.inf v).Completion :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.Infinity.completionNormedAlgebra.{uK}
  FiniteDimensional.of_finrank_pos (by rw [finrank]; exact InfinitePlace.mult_pos)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma proper : letI := @Place.completionNormedField.{uK}; ProperSpace (Place.inf v).Completion :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.Infinity.completionNormedAlgebra.{uK}
  letI := @Place.Infinity.completionFinite.{uK}
  FiniteDimensional.proper ℝ _
end Place.Infinity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1
namespace RootI
open NumberField.InfinitePlace
variable (i : RootI K) (v : InfinitePlace K)
include i
section
omit i
variable {A B : Type*} [Field A] [Field B]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ext {i j : RootI A} (h : i.val = j.val) : i = j := by
  cases i
  cases j
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ext_iff {i j : RootI A} : i = j ↔ i.val = j.val :=
  ⟨congrArg RootI.val, ext⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (f : A →+* B) (j : RootI A) : RootI B where
  val := f j.val
  sq := by rw [← map_pow, j.sq, map_neg, map_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_map (f : A →+* B) (j : RootI A) :
    (j.map f).val = f j.val := rfl
end
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isComplex : v.IsComplex := by
  rw [← not_isReal_iff_isComplex]
  intro h
  have hsq := (i.map (embedding_of_isReal h)).sq
  linarith [sq_nonneg (i.map (embedding_of_isReal h)).val]
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mult_eq : v.mult = 2 := mult_isComplex ⟨v, i.isComplex v⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_equiv : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; letI := @Place.Infinity.completionNormedAlgebra.{uK}; ∃ e : (Place.inf v).Completion ≃ₐ[ℝ] ℂ, Isometry e ∧
    e (algebraMap K _ i.val) = Complex.I := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _rK := @Place.Infinity.completionNormedAlgebra.{uK}
  let e := Place.Infinity.equivComplex (i.isComplex v)
  let z := algebraMap K (Place.inf v).Completion i.val
  have he : Isometry e := Place.Infinity.isometry_equivComplex _
  have h : e z ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [z, ← map_pow, i.sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨e, he, h⟩
  · refine ⟨e.trans Complex.conjAe, Complex.conjLIE.isometry.comp he, ?_⟩
    change (starRingEnd ℂ) (e z) = _
    simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def algEquiv : letI := @Place.completionNormedField.{uK}; letI := @Place.Infinity.completionNormedAlgebra.{uK}; (Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.Infinity.completionNormedAlgebra.{uK}
  (i.exists_equiv v).choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equiv : letI := @Place.completionNormedField.{uK}; (Place.inf v).Completion ≃+* ℂ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.Infinity.completionNormedAlgebra.{uK}
  (i.algEquiv v).toRingEquiv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def embedding : K →+* ℂ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  (i.equiv v).toRingHom.comp (algebraMap K _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isometry_equiv : letI := @Place.completionNormedField.{uK}; Isometry (i.equiv v) :=
  letI := @Place.completionNormedField.{uK}
  (i.exists_equiv v).choose_spec.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma embedding_val : i.embedding v i.val = Complex.I :=
  (i.exists_equiv v).choose_spec.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma equiv_algebraMap (x : K) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    i.equiv v (algebraMap K _ x) = i.embedding v x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma equiv_algebraMap_real (x : ℝ) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.Infinity.completionNormedAlgebra.{uK}
    i.equiv v (algebraMap ℝ _ x) = x :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.Infinity.completionNormedAlgebra.{uK}
  (i.algEquiv v).commutes x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma algEquiv_apply (x) :
    i.algEquiv v x = i.equiv v x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_equiv (x) : letI := @Place.completionNormedField.{uK}; ‖i.equiv v x‖ = ‖x‖ :=
  letI := @Place.completionNormedField.{uK}
  (i.isometry_equiv v).norm_map_of_map_zero (map_zero _) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_equiv_symm (x) : letI := @Place.completionNormedField.{uK}; ‖(i.equiv v).symm x‖ = ‖x‖ := by
  let _nK := @Place.completionNormedField.{uK}
  rw [← i.norm_equiv v, RingEquiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_embedding (x) : ‖i.embedding v x‖ = v x := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  rw [← equiv_algebraMap, norm_equiv, Place.norm_algebraMap]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk_embedding : InfinitePlace.mk (i.embedding v) = v :=
  InfinitePlace.ext _ _ (i.norm_embedding v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma embedding_injective : Function.Injective i.embedding :=
  Function.LeftInverse.injective (i.mk_embedding)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma embedding_eq_iff (σ : K →+* ℂ) :
    i.embedding v = σ ↔ InfinitePlace.mk σ = v ∧ σ i.val = Complex.I := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ⟨i.mk_embedding _, i.embedding_val _⟩
  · rintro ⟨h, hs⟩
    rcases InfinitePlace.mk_eq_iff.mp ((i.mk_embedding v).trans h.symm) with e | e
    · exact e
    · rw [←e, ComplexEmbedding.conjugate_coe_eq, i.embedding_val, Complex.conj_I] at hs
      exfalso
      exact (neg_ne_self.mpr Complex.I_ne_zero) hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma embedding_mk (σ : K →+* ℂ) (hσ : σ i.val = Complex.I) :
    i.embedding (.mk σ) = σ :=
  (i.embedding_eq_iff _ _).mpr ⟨rfl, hσ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma embedding_comap (f : K →+* L) (w : InfinitePlace L) :
    i.embedding (w.comap f) = ((i.map f).embedding w).comp f := by
  rw [embedding_eq_iff, ← InfinitePlace.comap_mk, mk_embedding]
  exact ⟨rfl, (i.map f).embedding_val w⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma embedding_map_apply (f : K →+* L) (w : InfinitePlace L) (x : K) :
    (i.map f).embedding w (f x) = i.embedding (w.comap f) x :=
  RingHom.congr_fun (i.embedding_comap f w).symm x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma place_abv (w : Place K) : w.abv i.val = 1 := by
  apply (sq_eq_sq₀ (w.abv.nonneg _) zero_le_one).mp
  rw [← map_pow, i.sq]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma infinitePlace_apply : v i.val = 1 := i.place_abv (.inf v)
end RootI
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source191

end Port322
