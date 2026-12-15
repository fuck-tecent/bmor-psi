import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportPellet
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportWitness

/- PelletShort -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {D A B C : R3} {S T E : Finset R3} {m W U k r : ℕ}

noncomputable def pelletProduct (D A : R3) (a : R3 → R3) (x : R3) : ℂ :=
  ∏ P ∈ FqtPellet.avoid D A, (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D

theorem pelletProduct_norm (h : D ≠ 0) (a : R3 → R3) (x : R3) :
    ‖pelletProduct D A a x‖ ≤ 1 := by
  rw [pelletProduct, ← pelletTerm_prod a x Subset.rfl, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun P _ => pelletTerm_unit A a P x h

theorem pelletSupport (hd : D ≠ 0) (hb : B ≠ 0) {P : R3}
    (hp : P ∈ FqtPellet.avoid D A ∪ FqtPellet.avoid B C) :
    P.Monic ∧ Irreducible P ∧ (P ∣ D ∨ P ∣ B) := by
  rcases mem_union.mp hp with h | h
  · obtain ⟨hm,hi,hp,_⟩ := (pelletAvoid_iff hd).mp h
    exact ⟨hm,hi,Or.inl hp⟩
  · obtain ⟨hm,hi,hp,_⟩ := (pelletAvoid_iff hb).mp h
    exact ⟨hm,hi,Or.inr hp⟩

theorem pelletSupplies (hd : D ≠ 0) (hb : B ≠ 0)
    (hu : (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C) :
    (∀ P ∈ S, P.Monic ∧ Irreducible P) ∧ (∀ P ∈ T, P.Monic ∧ Irreducible P) ∧
    (∀ P ∈ E, Irreducible P) ∧
    (∑ P ∈ T, P.natDegree) ≤ D.natDegree + B.natDegree ∧
    (∑ P ∈ E, P.natDegree) ≤ D.natDegree + B.natDegree := by
  have h (P : R3) (hp : P ∈ (S ∪ T) ∪ E) :=
    pelletSupport hd hb (show P ∈ FqtPellet.avoid D A ∪ FqtPellet.avoid B C by rwa [← hu])
  have ht (P : R3) (hp : P ∈ T) := h P (mem_union_left _ (mem_union_right _ hp))
  have he (P : R3) (hp : P ∈ E) := h P (mem_union_right _ hp)
  refine ⟨?_,fun P hp => ⟨(ht P hp).1, (ht P hp).2.1⟩,fun P hp => (he P hp).2.1,
    witnessUnionDegree hd hb ht,witnessUnionDegree hd hb he⟩
  intro P hp
  obtain ⟨hm,hi,_⟩ := h P (mem_union_left _ (mem_union_left _ hp))
  exact ⟨hm,hi⟩

variable [Fintype (V3 m)]

/-- Short-sum estimate on the original pair of local Pellet products.
The even large primes cost at most one translated zero each. -/
theorem pelletShort
    (hd : D ≠ 0) (hb : B ≠ 0) (hst : Disjoint S T) (he : Disjoint (S ∪ T) E)
    (hu : (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C)
    (hs : ∀ P ∈ S, pelletOne D A B C P Odd)
    (hev : ∀ P ∈ E, pelletOne D A B C P Even)
    (hne : S.Nonempty) (hsw : ∀ P ∈ S, W ≤ P.natDegree)
    (htU : ∀ P ∈ T, P.natDegree ≤ U) (heU : ∀ P ∈ E, U < P.natDegree)
    (hU : 0 < U) (hWU : W ≤ U) (hk : D.natDegree+B.natDegree ≤ k*U)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hl : (∏ P ∈ S,P).natDegree + 6*U + W ≤ 4*m)
    (a b : R3 → R3) (χ : AddChar (V3 m) ℂ) :
    ‖∑ w : V3 m, χ w * (pelletProduct D A a w.val * pelletProduct B C b w.val)‖ *
      3^(m/(4*r*r)/2^(k+1)) ≤ (diffConstant r (k+1)+2*k) * 3^m := by
  obtain ⟨hS,hT,hE,ht,he'⟩ := pelletSupplies hd hb hu
  have hc : E.card ≤ k := by
    apply (Nat.mul_le_mul_right_iff hU).mp
    calc
      _ = ∑ _P ∈ E, U := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := (sum_le_sum (fun P hP => (heU P hP).le)).trans (he'.trans hk)
  have hcop (P : R3) (hp : P ∈ S) (Q : R3) (hq : Q ∈ T) : IsCoprime P Q := by
    refine (hS P hp).2.coprime_iff_not_dvd.mpr fun h => ?_
    have heq := eq_of_monic_of_associated (hS P hp).1 (hT Q hq).1
      ((hS P hp).2.associated_of_dvd (hT Q hq).2 h)
    exact disjoint_left.mp hst hp (heq.symm ▸ hq)
  obtain ⟨c,hc'⟩ := pelletSplit hd hb hst he hu hs hev a b
  let F (P x : R3) := pelletTerm D A a P x * pelletTerm B C b P x
  have hF (P x : R3) : ‖F P x‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pelletTerm_unit A a P x hd)).trans
      (pelletTerm_unit C b P x hb)
  have hp (P : R3) (_ : P ∈ T) (x y : R3) (h : P ∣ x-y) : F P x = F P y :=
    congrArg₂ (· * ·) (pelletTerm_periodic A a hd h) (pelletTerm_periodic C b hb h)
  let f (w : V3 m) := χ w * (pelletProduct D A a w.val * pelletProduct B C b w.val)
  let g (w : V3 m) := χ w * ((∏ P ∈ T, F P w.val) *
    (∏ P ∈ S, (FqtPellet.eta P (w.val+c P) : ℂ)))
  have hf (w : V3 m) : ‖f w‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_mul, χ.norm_apply, one_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pelletProduct_norm hd a _)).trans
      (pelletProduct_norm hb b _)
  have hg (w : V3 m) : ‖g w‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, χ.norm_apply, one_mul, norm_mul, norm_prod, norm_prod]
    refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) fun P _ => hF P _)).trans ?_
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => ?_
    have hq : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; exact ⟨1,rfl⟩
    rw [← FqtPellet.eta_res hq (hS P hP).1 (hS P hP).2, Complex.norm_intCast]
    exact quad_abs_le_one _
  have hd' := pelletDrop E (fun P hP => ⟨hE P hP,(heU P hP).le⟩)
    (by omega : U ≤ m) c f g hf hg (fun w h => congrArg (χ w * ·) (hc' w.val h))
  have hl' := witnessShift hU hWU T htU (ht.trans hk) hcop F
    (fun P _ => hF P) hp χ c hS hne hsw hr hm hw hl
  have he'' : m/(4*r*r)/2^(k+1) ≤ U := by
    obtain ⟨h₁,h₂⟩ := diffFixedExponent hr hm
    exact (Nat.div_le_self _ _).trans (h₁.trans (h₂.trans ((Nat.div_le_self _ _).trans hWU)))
  refine (pelletDrop_bound he'' (by omega) E.card hd' hl').trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num)) _) (by positivity)

end Chowla02

/- PairFiber -/
namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

/-- A cubic step is additive over the field of three elements. -/
theorem pairFiber_char (m : ℕ) (p : R3) (ψ : R3 → ℂ) (hψ₀ : ψ 0 = 1)
    (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v) :
    ∃ χ : AddChar (V3 m) ℂ, ∀ w : V3 m, χ w = ψ (p*w.val^3) := by
  have hadd (u v : R3) : (u+v)^3 = u^3 + v^3 := map_add (frobenius R3 3) u v
  refine ⟨⟨fun w => ψ (p*w.val^3), ?_, ?_⟩, fun _ => rfl⟩
  · simp [hψ₀]
  · intro u v
    rw [Submodule.coe_add, hadd, mul_add, hψ]

variable {mu : R3 → ℤ} {M L a b p x : R3} {m : ℕ}

private theorem pairFiber_core (hmu : IsMobius3 mu) (N : ℕ) (ψ : R3 → ℂ)
    (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v) (hu : ∀ u, ‖ψ u‖ = 1)
    (hm : (M*p).Monic)
    (hc : IsCoprime (M*x+a) (M*p))
    (hz : W (M*p) (M*x+a) ≠ 0)
    (hr : ∃ (z : ℂ) (d : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ u : R3,
      (L*x+b+L*p*u^3).Monic → (L*x+b+L*p*u^3).natDegree = (L*x+b).natDegree →
      (mu (L*x+b+L*p*u^3) : ℂ) = z * ∏ P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p),
        (FqtPellet.eta P (u+d P) : ℂ)^FqtPellet.ord P (W (L*p) (L*x+b)))
    (h₁ : ∀ w : V3 m, (M*(x+p*w.val^3)+a).Monic ∧
      (M*(x+p*w.val^3)+a).natDegree = (M*x+a).natDegree)
    (h₂ : ∀ w : V3 m, (L*(x+p*w.val^3)+b).Monic ∧
      (L*(x+p*w.val^3)+b).natDegree = (L*x+b).natDegree) :
    ∃ (z : ℂ) (χ : AddChar (V3 m) ℂ) (c d : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : V3 m,
      twist N mu M L a b ψ (x+p*w.val^3) = z * (χ w *
        ((∏ P ∈ FqtPellet.avoid (W (M*p) (M*x+a)) (M*p),
          (FqtPellet.eta P (w.val+c P) : ℂ)^FqtPellet.ord P (W (M*p) (M*x+a))) *
         (∏ P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p),
          (FqtPellet.eta P (w.val+d P) : ℂ)^FqtPellet.ord P (W (L*p) (L*x+b))))) := by
  obtain ⟨χ,hχ⟩ := pairFiber_char m p ψ hψ₀ hψ
  obtain ⟨z,c,hz₀,hc₀⟩ := pelletRow hmu hm hc hz
  obtain ⟨y,d,hy₀,hd₀⟩ := hr
  refine ⟨ψ (x-X^N)*z*y, χ, c, d, ?_, ?_⟩
  · rw [norm_mul, norm_mul, hu, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy₀).trans hz₀
  intro w
  have hM : M*(x+p*w.val^3)+a = M*x+a+M*p*w.val^3 := by ring
  have hL : L*(x+p*w.val^3)+b = L*x+b+L*p*w.val^3 := by ring
  have h₁' := h₁ w
  have h₂' := h₂ w
  rw [hM] at h₁'
  rw [hL] at h₂'
  rw [twist, hM, hL, hc₀ _ h₁'.1 h₁'.2, hd₀ _ h₂'.1 h₂'.2, hχ,
    show x+p*w.val^3-X^N = (x-X^N)+p*w.val^3 by ring, hψ]
  ring

/-- The two monic rows share a single additive character on the fiber. -/
theorem pairFiber (hmu : IsMobius3 mu) (N : ℕ) (ψ : R3 → ℂ)
    (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v) (hu : ∀ u, ‖ψ u‖ = 1)
    (hm : (M*p).Monic) (hl : (L*p).Monic)
    (hc : IsCoprime (M*x+a) (M*p)) (he : IsCoprime (L*x+b) (L*p))
    (hz : W (M*p) (M*x+a) ≠ 0) (hy : W (L*p) (L*x+b) ≠ 0)
    (h₁ : ∀ w : V3 m, (M*(x+p*w.val^3)+a).Monic ∧
      (M*(x+p*w.val^3)+a).natDegree = (M*x+a).natDegree)
    (h₂ : ∀ w : V3 m, (L*(x+p*w.val^3)+b).Monic ∧
      (L*(x+p*w.val^3)+b).natDegree = (L*x+b).natDegree) :
    ∃ (z : ℂ) (χ : AddChar (V3 m) ℂ) (c d : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : V3 m,
      twist N mu M L a b ψ (x+p*w.val^3) = z * (χ w *
        ((∏ P ∈ FqtPellet.avoid (W (M*p) (M*x+a)) (M*p),
          (FqtPellet.eta P (w.val+c P) : ℂ)^FqtPellet.ord P (W (M*p) (M*x+a))) *
         (∏ P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p),
          (FqtPellet.eta P (w.val+d P) : ℂ)^FqtPellet.ord P (W (L*p) (L*x+b))))) := by
  exact pairFiber_core hmu N ψ hψ₀ hψ hu hm hc hz (pelletRow hmu hl he hy) h₁ h₂

/-- If the step is the negative of a monic polynomial, replace the parameter
by its negative. The local signs are independent of the parameter. -/
theorem pelletRowNeg (hmu : IsMobius3 mu) {A f : R3}
    (hm : (-A).Monic) (hx : IsCoprime f A) (hd : W A f ≠ 0) :
    ∃ (z : ℂ) (c : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : R3, (f+A*w^3).Monic →
      (f+A*w^3).natDegree = f.natDegree →
      (mu (f+A*w^3) : ℂ) = z * ∏ P ∈ FqtPellet.avoid (W A f) A,
        (FqtPellet.eta P (w+c P) : ℂ)^FqtPellet.ord P (W A f) := by
  have ho : Odd (Fintype.card (ZMod 3)) := by
    rw [ZMod.card]
    exact ⟨1, rfl⟩
  have hW : W (-A) f = - W A f := by
    rw [W, W, map_neg]
    ring
  have hav : FqtPellet.avoid (-(W A f)) (-A) = FqtPellet.avoid (W A f) A := by
    ext P
    simp only [FqtPellet.avoid, mem_sel, mem_primes_iff (neg_ne_zero.mpr hd),
      mem_primes_iff hd, dvd_neg]
  have hord (P : R3) : FqtPellet.ord P (-(W A f)) = FqtPellet.ord P (W A f) := by
    unfold FqtPellet.ord
    apply congrArg Finset.card
    ext k
    simp only [mem_filter, natDegree_neg, dvd_neg]
  obtain ⟨z,c,hz,hc⟩ := pelletRow hmu hm hx.neg_right (by rw [hW]; exact neg_ne_zero.mpr hd)
  simp only [hW,hav,hord] at hc
  let u := ∏ P ∈ FqtPellet.avoid (W A f) A,
    (FqtPellet.eta P (-1) : ℂ)^FqtPellet.ord P (W A f)
  have hp (P : R3) (hP : P ∈ FqtPellet.avoid (W A f) A) : P.Monic ∧ Irreducible P := by
    have h := (mem_primes_iff hd).mp (mem_sel.mp hP).1
    exact ⟨h.1,h.2.1⟩
  refine ⟨z*u, fun P => -c P, ?_, ?_⟩
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hz
    unfold u
    rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => ?_
    obtain ⟨hp₁,hp₂⟩ := hp P hP
    rw [norm_pow, Complex.norm_intCast, ← FqtPellet.eta_res ho hp₁ hp₂]
    exact pow_le_one₀ (abs_nonneg _) (quad_abs_le_one _)
  intro w hw he
  have heq : f + (-A)*(-w)^3 = f + A*w^3 := by ring
  have ht := hc (-w)
  rw [heq] at ht
  unfold u
  rw [ht hw he, mul_assoc, ← prod_mul_distrib]
  apply congrArg (fun v : ℂ => z*v)
  refine prod_congr rfl fun P hP => ?_
  obtain ⟨hp₁,hp₂⟩ := hp P hP
  have hη : FqtPellet.eta P (-w+c P) =
      FqtPellet.eta P (-1) * FqtPellet.eta P (w + -c P) := by
    rw [show -w+c P = -1 * (w + -c P) by ring, ← FqtPellet.eta_res ho hp₁ hp₂,
      FqtPellet.res_mul hp₁, map_mul, FqtPellet.eta_res ho hp₁ hp₂,
      FqtPellet.eta_res ho hp₁ hp₂]
  rw [hη, Int.cast_mul, mul_pow]

/-- The second direction may have leading coefficient minus one. -/
theorem pairFiberSigned (hmu : IsMobius3 mu) (N : ℕ) (ψ : R3 → ℂ)
    (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v) (hu : ∀ u, ‖ψ u‖ = 1)
    (hm : (M*p).Monic) (hl : (-(L*p)).Monic)
    (hc : IsCoprime (M*x+a) (M*p)) (he : IsCoprime (L*x+b) (L*p))
    (hz : W (M*p) (M*x+a) ≠ 0) (hy : W (L*p) (L*x+b) ≠ 0)
    (h₁ : ∀ w : V3 m, (M*(x+p*w.val^3)+a).Monic ∧
      (M*(x+p*w.val^3)+a).natDegree = (M*x+a).natDegree)
    (h₂ : ∀ w : V3 m, (L*(x+p*w.val^3)+b).Monic ∧
      (L*(x+p*w.val^3)+b).natDegree = (L*x+b).natDegree) :
    ∃ (z : ℂ) (χ : AddChar (V3 m) ℂ) (c d : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : V3 m,
      twist N mu M L a b ψ (x+p*w.val^3) = z * (χ w *
        ((∏ P ∈ FqtPellet.avoid (W (M*p) (M*x+a)) (M*p),
          (FqtPellet.eta P (w.val+c P) : ℂ)^FqtPellet.ord P (W (M*p) (M*x+a))) *
         (∏ P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p),
          (FqtPellet.eta P (w.val+d P) : ℂ)^FqtPellet.ord P (W (L*p) (L*x+b))))) := by
  exact pairFiber_core hmu N ψ hψ₀ hψ hu hm hc hz (pelletRowNeg hmu hl he hy) h₁ h₂

end Chowla02

/- PelletDegree -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Charge each large prime to D if possible and otherwise to B. The one
exceptional prime costs at most half the degree parameter. -/
theorem pelletDegree {D B Z Y p₀ : R3} {I J S : Finset R3} {r : ℕ}
    (hd : D ≠ 0) (hb : B ≠ 0) (hz : Z = ∏ P ∈ I,P) (hy : Y = ∏ P ∈ J,P)
    (hi : ∀ P ∈ I, 2*P.natDegree ≤ r) (hj : ∀ P ∈ J, 2*P.natDegree ≤ r)
    (hzD : Z ∣ D) (hyB : Y ∣ B)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ (P ∣ D ∨ P ∣ B))
    (h₀ : p₀.natDegree ≤ r/2) (hl : ∀ P ∈ S, P ≠ p₀ → r/2 < P.natDegree) :
    (∏ P ∈ S,P).natDegree + (Z.natDegree + Y.natDegree) ≤
      D.natDegree + B.natDegree + r/2 := by
  let T := S.erase p₀
  let U := T.filter fun P => P ∣ D
  have hlarge (P : R3) (hp : P ∈ T) : r < 2*P.natDegree := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hp
    have := hl P hm hn
    omega
  have hD : (∑ P ∈ U,P.natDegree) + Z.natDegree ≤ D.natDegree := by
    refine witnessLargeDegree hd hz hi hzD fun P hp => ?_
    obtain ⟨ht,hdiv⟩ := mem_filter.mp hp
    obtain ⟨hmon,hirr,_⟩ := hs P (mem_of_mem_erase ht)
    exact ⟨hmon,hirr,hdiv,hlarge P ht⟩
  have hB : (∑ P ∈ T \ U,P.natDegree) + Y.natDegree ≤ B.natDegree := by
    refine witnessLargeDegree hb hy hj hyB fun P hp => ?_
    obtain ⟨ht,hout⟩ := mem_sdiff.mp hp
    obtain ⟨hmon,hirr,hdiv⟩ := hs P (mem_of_mem_erase ht)
    have hn : ¬P ∣ D := fun h => hout (mem_filter.mpr ⟨ht,h⟩)
    exact ⟨hmon,hirr,hdiv.resolve_left hn,hlarge P ht⟩
  have hsplit : (∑ P ∈ T \ U,P.natDegree) + (∑ P ∈ U,P.natDegree) =
      ∑ P ∈ T,P.natDegree := sum_sdiff (filter_subset _ _)
  have he : (∑ P ∈ S,P.natDegree) ≤ (∑ P ∈ T,P.natDegree) + r/2 := by
    unfold T
    by_cases hp : p₀ ∈ S
    · rw [← add_sum_erase S _ hp]
      omega
    · rw [erase_eq_of_notMem hp]
      exact Nat.le_add_right _ _
  rw [natDegree_prod S _ (fun P hp => (hs P hp).1.ne_zero)]
  omega

end Chowla02

/- PelletPartition -/
namespace Chowla02
open Finset
open scoped Classical

/-- Reserve one small odd prime for S. Put all other small primes into T,
including every common divisor. The remaining primes lie in exactly one
support, so their valuation there splits them between S and E. -/
theorem pelletPartition {D A B C p₀ : R3} {U W : ℕ} (hWU : W ≤ U)
    (h₀ : pelletOne D A B C p₀ Odd) (hlo : W ≤ p₀.natDegree)
    (hhi : p₀.natDegree ≤ U)
    (hdis : ∀ P ∈ FqtPellet.avoid D A, P ∈ FqtPellet.avoid B C → P.natDegree ≤ U) :
    ∃ S T E : Finset R3, Disjoint S T ∧ Disjoint (S ∪ T) E ∧
      (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C ∧
      (∀ P ∈ S, pelletOne D A B C P Odd) ∧
      (∀ P ∈ E, pelletOne D A B C P Even) ∧ S.Nonempty ∧
      (∀ P ∈ S, W ≤ P.natDegree) ∧ (∀ P ∈ T, P.natDegree ≤ U) ∧
      (∀ P ∈ E, U < P.natDegree) ∧ (∀ P ∈ S, P ≠ p₀ → U < P.natDegree) := by
  let R := FqtPellet.avoid D A ∪ FqtPellet.avoid B C
  let S := R.filter fun P =>
    (P.natDegree ≤ U ∧ P = p₀) ∨ (U < P.natDegree ∧ pelletOne D A B C P Odd)
  let T := R.filter fun P => P.natDegree ≤ U ∧ P ≠ p₀
  let E := R \ (S ∪ T)
  have hp₀ : p₀ ∈ S := by
    refine mem_filter.mpr ⟨mem_union.mpr ?_, Or.inl ⟨hhi,rfl⟩⟩
    exact h₀.imp And.left And.left
  have hs (P : R3) (hp : P ∈ S) : P = p₀ ∨ U < P.natDegree ∧ pelletOne D A B C P Odd :=
    (mem_filter.mp hp).2.imp And.right id
  have hst : Disjoint S T := by
    refine disjoint_left.mpr fun P hS hT => ?_
    obtain ⟨hd,hn⟩ := (mem_filter.mp hT).2
    exact (hs P hS).elim hn (fun h => h.1.not_ge hd)
  have hsub : S ∪ T ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
  have hlarge (P : R3) (hp : P ∈ E) : U < P.natDegree := by
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hp
    by_contra! h
    apply hn
    by_cases h₁ : P = p₀
    · exact mem_union.mpr (Or.inl (h₁.symm ▸ hp₀))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hR,h,h₁⟩))
  have heven (P : R3) (hp : P ∈ E) : pelletOne D A B C P Even := by
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hp
    have hl := hlarge P hp
    have hno : ¬ pelletOne D A B C P Odd := fun ho =>
      hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hR, Or.inr ⟨hl,ho⟩⟩)))
    rcases mem_union.mp hR with h | h
    · have h' : P ∉ FqtPellet.avoid B C := fun hb => hl.not_ge (hdis P h hb)
      exact Or.inl ⟨h,h',Nat.not_odd_iff_even.mp fun ho => hno (Or.inl ⟨h,h',ho⟩)⟩
    · have h' : P ∉ FqtPellet.avoid D A := fun hd => hl.not_ge (hdis P hd h)
      exact Or.inr ⟨h,h',Nat.not_odd_iff_even.mp fun ho => hno (Or.inr ⟨h,h',ho⟩)⟩
  refine ⟨S,T,E,hst, disjoint_left.mpr (fun _ h he => (mem_sdiff.mp he).2 h),
    union_sdiff_of_subset hsub, ?_, heven, ⟨p₀,hp₀⟩, ?_,
    fun _ hp => (mem_filter.mp hp).2.1, hlarge, ?_⟩
  · intro P hp
    exact (hs P hp).elim (fun h => h.symm ▸ h₀) And.right
  · intro P hp
    exact (hs P hp).elim (fun h => h.symm ▸ hlo) (fun h => hWU.trans h.1.le)
  · intro P hp hn
    exact ((hs P hp).resolve_left hn).1

end Chowla02

/- SharedBad -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The extra X makes the derivative of the step equal to the cube. -/
theorem sharedBad_shift (M p x a z : R3) :
    W (M*p) (M*(x+p*X*z^3)+a) = W (M*p) (M*x+a) + (M*p)^2*z^3 := by
  simp only [W, hasseDeriv_one, map_add, derivative_mul, derivative_X, jet_derivative_cube]
  ring

theorem sharedBad_degree {p : R3} {u N : ℕ} (hd : p.natDegree + 3*u ≤ N) (z : V3 u) :
    (p*X*z.val^3).degree < ↑N := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hz : z.val = 0
  · simp [hz]
  have ht := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp z.property)
  have hpx := mul_ne_zero hp (X_ne_zero (R := ZMod 3))
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hpx (pow_ne_zero 3 hz)),
    natDegree_mul hpx (pow_ne_zero 3 hz), natDegree_mul hp X_ne_zero, natDegree_X, natDegree_pow]
  omega

/-- Two successful steps give the same residue. Cancellation takes place
in the polynomial ring and uses only the primality of P. -/
theorem sharedBad_unique {P p M x a z y : R3} (hi : Irreducible P) (ha : ¬P ∣ M*p)
    (hz : P ∣ W (M*p) (M*(x+p*X*z^3)+a))
    (hy : P ∣ W (M*p) (M*(x+p*X*y^3)+a)) : AdjoinRoot.mk P z = AdjoinRoot.mk P y := by
  have h := dvd_sub hz hy
  have hc : (z-y)^3 = z^3-y^3 := map_sub (frobenius R3 3) z y
  rw [sharedBad_shift, sharedBad_shift, add_sub_add_left_eq_sub, ← mul_sub, ← hc] at h
  have hq : IsCoprime P ((M*p)^2) := (hi.coprime_iff_not_dvd.mpr ha).pow_right
  exact AdjoinRoot.mk_eq_mk.mpr (hi.prime.dvd_of_dvd_pow (hq.dvd_mul_left_iff.mp h))

theorem sharedBad_local {u : ℕ} [Fintype (V3 u)] {P p M : R3} (a x : R3)
    (hi : Irreducible P) (ha : ¬P ∣ M*p) :
    (univ.filter fun z : V3 u => P ∣ W (M*p) (M*(x+p*X*z.val^3)+a)).card ≤
      3^(u-P.natDegree) := by
  let T := univ.filter fun z : V3 u => P ∣ W (M*p) (M*(x+p*X*z.val^3)+a)
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  refine (card_le_card ?_).trans (moment_box_fiber_card u hi (AdjoinRoot.mk P y.val))
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,sharedBad_unique hi ha (mem_filter.mp hz).2 (mem_filter.mp hy).2⟩

/-- Translation preserves the count of any predicate on a full monic box. -/
theorem sharedBad_translate {S : Finset R3} {N : ℕ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    {v : R3} (hv : v.degree < ↑N) (A : R3 → Prop) :
    (S.filter fun x => A (x+v)).card = (S.filter A).card := by
  have mem (u x : R3) (hu : u.degree < ↑N) (hx : x ∈ S) : x+u ∈ S := by
    obtain ⟨hm,hd⟩ := (hS x).mp hx
    have hlt : u.degree < x.degree := by rwa [degree_eq_natDegree hm.ne_zero, hd]
    exact (hS _).mpr ⟨hm.add_of_left hlt,(natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩
  rw [card_filter,card_filter]
  refine sum_bij (fun x _ => x+v) (fun x hx => mem v x hv hx)
    (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  intro x hx
  exact ⟨x + -v, mem (-v) x (by simpa using hv) hx, by simp⟩

theorem sharedBad (S : Finset R3) {N u : ℕ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) {P p M : R3} (a : R3)
    (hi : Irreducible P) (ha : ¬ P ∣ M*p) (hd : p.natDegree + 3*u ≤ N) :
    (S.filter fun x => P ∣ W (M*p) (M*x+a)).card * 3^(min u P.natDegree) ≤ S.card := by
  let _ := boxFintype u
  let A (x : R3) := P ∣ W (M*p) (M*x+a)
  have hc : (S.filter A).card * 3^u ≤ S.card * 3^(u-P.natDegree) := by
    calc
      _ = ∑ _z : V3 u, (S.filter A).card := by
        rw [sum_const,card_univ,degreeLT_card_three,Nat.nsmul_eq_mul,mul_comm]
      _ = ∑ z : V3 u, (S.filter fun x => A (x+p*X*z.val^3)).card :=
        sum_congr rfl fun z _ => (sharedBad_translate hS (sharedBad_degree hd z) A).symm
      _ = ∑ x ∈ S, (univ.filter fun z : V3 u => A (x+p*X*z.val^3)).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _x ∈ S, 3^(u-P.natDegree) :=
        sum_le_sum fun x _ => sharedBad_local a x hi ha
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]
  apply (Nat.mul_le_mul_right_iff (show 0 < 3^(u-P.natDegree) by positivity)).mp
  rw [mul_assoc, ← pow_add, show min u P.natDegree + (u-P.natDegree) = u by omega]
  exact hc

end Chowla02

/- Local source credit: Chowla02, Task02Product.lean. The proof text is included here. -/
