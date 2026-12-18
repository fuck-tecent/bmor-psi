import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BasePellet

/- Task02Product -/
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

/- Task02AxisShort -/
/- AxisPellet -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l : ℕ} {M L f g p h : R3} {I J : Finset R3}

/-- Only the four witness bands and the two divisibility tests remain.
The first witness is kept away from the determinant, prime by prime. -/
structure FiberWitness (n d e r : ℕ) (M L p f g h : R3) (I J : Finset R3) : Prop where
  left : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r
  right : ∀ P ∈ J, 2*P.natDegree ≤ r
  degree₁ : (∏ P ∈ I,P).natDegree = Window.wideA n d e r
  degree₂ : (∏ P ∈ J,P).natDegree = Window.wideV d e r
  dvd₁ : (∏ P ∈ I,P) ∣ W (M*p) f
  dvd₂ : (∏ P ∈ J,P) ∣ W (L*p) g
  cop : IsCoprime (∏ P ∈ I,P) (W (p*(M*L)) h)

def shortGain (m k l : ℕ) := m/(4*l*l)/2^(k+1)

noncomputable def shortCostConst (k l : ℕ) : ℝ := diffConstant l (k+1)+2*k

theorem shortCostConst_pos (k l : ℕ) : 0 < shortCostConst k l := by
  exact add_pos_of_pos_of_nonneg (diffConstant_pos l (k+1)) (by positivity)

theorem shortGain_le {m W : ℕ} (hl : 0 < l) (hm : 2*m ≤ l*W) :
    shortGain m k l ≤ W := by
  obtain ⟨h₁,h₂⟩ := diffFixedExponent hl hm
  exact (Nat.div_le_self _ _).trans (h₁.trans (h₂.trans (Nat.div_le_self _ _)))

theorem axisPellet (H : Window n d e r) (hr : 100 ≤ r)
    (he : M.natDegree = e) (hL : L.natDegree = d) (hi : Irreducible p)
    (hp : p.natDegree = r) (hf : f.natDegree = n-d) (hg : g.natDegree = n-e)
    (hd : M*g-L*f = h) (hz : W (M*p) f ≠ 0) (hy : W (L*p) g ≠ 0)
    (hw : FiberWitness n d e r M L p f g h I J)
    (hdis : ∀ P ∈ FqtPellet.avoid (W (M*p) f) (M*p),
      P ∈ FqtPellet.avoid (W (L*p) g) (L*p) → P.natDegree ≤ r/2)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hm : 2*Window.m n d e r ≤ l*(r/10))
    [Fintype (V3 (Window.m n d e r))]
    (a b : R3 → R3) (χ : AddChar (V3 (Window.m n d e r)) ℂ) :
    ‖∑ w : V3 (Window.m n d e r), χ w * (pelletProduct (W (M*p) f) (M*p) a w.val *
        pelletProduct (W (L*p) g) (L*p) b w.val)‖ *
      3^shortGain (Window.m n d e r) k l ≤ shortCostConst k l * 3^Window.m n d e r := by
  obtain ⟨P,hP,hact,ho,hnd,hlo,hhi⟩ :=
    witness_active H he hi hp hf hd hz I hw.left hw.degree₁ hw.dvd₁ hw.cop
  have h₀ : pelletOne (W (M*p) f) (M*p) (W (L*p) g) (L*p) P Odd :=
    Or.inl ⟨hact,fun hv => hnd ((pelletAvoid_iff hy).mp hv).2.2.1,by rw [ho]; exact odd_one⟩
  obtain ⟨S,T,E,hst,he',hu,hs,hev,hne,hsw,htU,heU,hlarge⟩ :=
    pelletPartition (by omega : r/10 ≤ r/2) h₀ (by omega) (by omega) hdis
  have hdeg : (W (M*p) f).natDegree + (W (L*p) g).natDegree + 2 ≤ 2*n+2*r := by
    have h₁ := W_natDegree_le (M*p) f
    have h₂ := W_natDegree_le (L*p) g
    have h₃ : (M*p).natDegree ≤ e+r := natDegree_mul_le_of_le he.le hp.le
    have h₄ : (L*p).natDegree ≤ d+r := natDegree_mul_le_of_le hL.le hp.le
    have := H.degree_lt
    omega
  refine pelletShort hz hy hst he' hu hs hev hne hsw htU heU (by omega) (by omega)
    (by omega : (W (M*p) f).natDegree + (W (L*p) g).natDegree ≤ k*(r/2))
    hl hm ?_ ?_ a b χ
  · have := H.budget
    unfold Window.m
    omega
  · have ha (Q : R3) (hq : Q ∈ S) : Q.Monic ∧ Irreducible Q ∧
        (Q ∣ W (M*p) f ∨ Q ∣ W (L*p) g) := by
      apply pelletSupport (A := M*p) (C := L*p) hz hy
      rw [← hu]
      exact mem_union_left _ (mem_union_left _ hq)
    have ht := pelletDegree hz hy rfl rfl (fun Q hq => (hw.left Q hq).2.2.2)
      hw.right hw.dvd₁ hw.dvd₂ ha (by omega : P.natDegree ≤ r/2) hlarge
    rw [hw.degree₁,hw.degree₂,H.wide_total.1,H.witness.2.2.1] at ht
    have h := H.rounding
    unfold Window.Δ at ht
    omega

end Chowla02

/- PairInput -/
namespace Chowla02
open Polynomial

/-- The determinant removes the two fixed common factors. The Wronskian
conditions remove the moving prime, and the degree window keeps every
cubic translate in the original monic stratum. -/
theorem pairInput {n d e r : ℕ} {S : Finset R3} {M L p a b x h : R3}
    (H : Window n d e r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) (hx : x ∈ S)
    (hp : Irreducible p) (hr : p.natDegree = r)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (h₁ : ¬p ∣ W (M*p) (M*x+a)) (h₂ : ¬p ∣ W (L*p) (L*x+b)) :
    IsCoprime (M*x+a) (M*p) ∧ IsCoprime (L*x+b) (L*p) ∧
    (∀ w : V3 (Window.m n d e r), (M*(x+p*w.val^3)+a).Monic ∧
      (M*(x+p*w.val^3)+a).natDegree = (M*x+a).natDegree) ∧
    (∀ w : V3 (Window.m n d e r), (L*(x+p*w.val^3)+b).Monic ∧
      (L*(x+p*w.val^3)+b).natDegree = (L*x+b).natDegree) := by
  have hcop : IsCoprime (L*M) h := by rw [mul_comm]; exact hh
  have hdet : M*b = C (1 : ZMod 3)*L*a+h := by rw [map_one,one_mul,← hab,add_sub_cancel]
  obtain ⟨hM,hL⟩ := arrangement_coprime hcop hdet x
  rw [map_one, one_mul] at hL
  have hc {Q F : R3} (hn : ¬p ∣ W (Q*p) F) : IsCoprime F p := by
    apply IsCoprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hF
    apply hn
    unfold W
    exact dvd_sub ((dvd_mul_left p Q).mul_right _) (hF.mul_left _)
  have hs (w : V3 (Window.m n d e r)) : x+p*w.val^3 ∈ S := by
    obtain ⟨hm,hd⟩ := (hS x).mp hx
    have hlt : (p*w.val^3).degree < x.degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact H.shift_degree hr (mem_degreeLT.mp w.property)
    exact (hS _).mpr ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩
  obtain ⟨_,dM,_,dL⟩ := hf x hx
  refine ⟨hM.mul_right (hc h₁), hL.mul_right (hc h₂), ?_, ?_⟩
  · intro w
    obtain ⟨hm,hd,_⟩ := hf _ (hs w)
    exact ⟨hm,hd.trans dM.symm⟩
  · intro w
    obtain ⟨_,_,hm,hd⟩ := hf _ (hs w)
    exact ⟨hm,hd.trans dL.symm⟩

end Chowla02

/- SharedUnion -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The two active supports intersect only at primes of degree at most U. -/
def NoLargeOverlap (M L a b p x : R3) (U : ℕ) : Prop :=
  ∀ P ∈ FqtPellet.avoid (W (M*p) (M*x+a)) (M*p),
    P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p) → P.natDegree ≤ U

/-- Every large shared prime belongs to the fixed determinant support.
The union bound needs no independence of divisibility events. -/
theorem sharedUnion (S : Finset R3) {N U : ℕ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) {p M L a b h : R3}
    (he : M*b-L*a=h) (hd : p.natDegree + 3*U ≤ N) (hn : W (p*(M*L)) h ≠ 0) :
    (S.filter fun x => W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧
      ¬NoLargeOverlap M L a b p x U).card * 3^U ≤
      (W (p*(M*L)) h).natDegree / (U+1) * S.card := by
  let D := W (p*(M*L)) h
  let T := (FqtPellet.avoid D (M*p)).filter fun P => U+1 ≤ P.natDegree
  let B (P : R3) := S.filter fun x => P ∣ W (M*p) (M*x+a)
  have ht (P : R3) (hp : P ∈ T) :
      P.Monic ∧ Irreducible P ∧ P ∣ D ∧ ¬P ∣ M*p :=
    (pelletAvoid_iff hn).mp (mem_filter.mp hp).1
  have hc : T.card ≤ D.natDegree / (U+1) := by
    have hf : (T.filter fun P => P ∣ D) = T := by
      ext P
      rw [mem_filter]
      exact and_iff_left_of_imp fun hp => (ht P hp).2.2.1
    rw [← hf]
    exact band_prime_card (Nat.succ_pos U) hn
      (fun P hp => ⟨(ht P hp).1,(ht P hp).2.1,(mem_filter.mp hp).2⟩)
  have hb (P : R3) (hp : P ∈ T) : (B P).card * 3^U ≤ S.card := by
    obtain ⟨_,hi,_,ha⟩ := ht P hp
    have hle : U+1 ≤ P.natDegree := (mem_filter.mp hp).2
    simpa only [B, min_eq_left (Nat.le_of_succ_le hle)] using sharedBad S hS a hi ha hd
  have hs : (S.filter fun x => W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧
      ¬NoLargeOverlap M L a b p x U) ⊆ T.biUnion B := by
    intro x hx
    obtain ⟨hxs,h₁,h₂,hnot⟩ := mem_filter.mp hx
    by_contra hxb
    apply hnot
    intro P hm hl
    apply le_of_not_gt
    intro hlarge
    obtain ⟨hpm,hpi,hp,ha⟩ := (pelletAvoid_iff h₁).mp hm
    have hq := ((pelletAvoid_iff h₂).mp hl).2.2.1
    have hdet : M*(L*x+b)-L*(M*x+a) = h := by rw [← he]; ring
    have hdvd : P ∣ D := common_support_dvd hdet hp hq
    have hpt : P ∈ T :=
      mem_filter.mpr ⟨(pelletAvoid_iff hn).mpr ⟨hpm,hpi,hdvd,ha⟩,hlarge⟩
    exact hxb (mem_biUnion.mpr ⟨P,hpt,mem_filter.mpr ⟨hxs,hp⟩⟩)
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

end Chowla02

/- ShortTransfer -/
namespace Chowla02
open Finset
open scoped Classical

/-- Transfer a saving on the nonzero support of the weight. The exceptional
set for an axis may contain points outside the summation set. -/
theorem shortTransfer {X : Type} (I : Finset X) (S : Finset R3)
    (bad : X → Finset R3) (f g : X → R3 → ℂ) {A B C L : ℝ} {u : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hf : ∀ p ∈ I, ∀ x ∈ S, ‖f p x‖ ≤ A) (hg : ∀ p ∈ I, ∀ x ∈ S, ‖g p x‖ ≤ B)
    (he : ∀ p ∈ I, ((bad p).card:ℝ)*3^u ≤ L*S.card)
    (hs : ∀ p ∈ I, ∀ x ∈ S, x ∉ bad p → f p x ≠ 0 → ‖g p x‖*3^u ≤ C*B) :
    (∑ p ∈ I, ∑ x ∈ S, ‖f p x‖*‖g p x‖)*3^u ≤ B*(S.card*(I.card*A*(C+L))) := by
  have hrow (p : X) (hp : p ∈ I) :
      (∑ x ∈ S, ‖f p x‖*‖g p x‖)*3^u ≤ B*(S.card*(A*(C+L))) := by
    have hpoint (x : R3) (hx : x ∈ S) :
        ‖f p x‖*‖g p x‖*3^u ≤ A*(C*B) + (if x ∈ bad p then A*B*3^u else 0) := by
      by_cases h : x ∈ bad p
      · rw [ite_eq_left h]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul (hf p hp x hx) (hg p hp x hx) (norm_nonneg _) ha)
          (by positivity)).trans (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right h, add_zero, mul_assoc]
        by_cases hz : f p x = 0
        · rw [hz, norm_zero, zero_mul]
          positivity
        exact mul_le_mul (hf p hp x hx) (hs p hp x hx h hz) (by positivity) ha
    let T := S.filter fun x => x ∈ bad p
    have hsub : T ⊆ bad p := fun _ hx => (mem_filter.mp hx).2
    have hcost : (T.card:ℝ)*3^u ≤ L*S.card :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
        (by positivity)).trans (he p hp)
    rw [sum_mul]
    refine (sum_le_sum hpoint).trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    calc
      _ = S.card*(A*(C*B)) + ((T.card:ℝ)*3^u)*(A*B) := by unfold T; ring
      _ ≤ S.card*(A*(C*B)) + (L*S.card)*(A*B) := by
        exact add_le_add le_rfl (mul_le_mul hcost le_rfl (mul_nonneg ha hb)
          (mul_nonneg hl (Nat.cast_nonneg _)))
      _ = _ := by ring
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ hrow).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

theorem shortSum_trivial (B : Finset R3) (M L a b p x : R3) {mu : R3 → ℤ}
    (hmu : IsMobius3 mu) {ψ : R3 → ℂ} (hu : ∀ u, ‖ψ u‖ = 1) :
    ‖shortSum mu M L a b ψ B p x‖ ≤ (B.card:ℝ) := by
  unfold shortSum
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans_eq (by rw [nsmul_eq_mul, mul_one])
  intro z _
  rw [norm_mul, norm_mul, hu, one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu _)).trans (mu_bound hmu _)

end Chowla02

/- AxisShort -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l : ℕ} {M L a b p x h : R3} {S I J : Finset R3}
  {mu : R3 → ℤ} {ψ : R3 → ℂ}

def AxisSigns (M L p : R3) : Prop :=
  ((M*p).Monic ∧ ((L*p).Monic ∨ (-(L*p)).Monic)) ∨ ((L*p).Monic ∧ (-(M*p)).Monic)

theorem axisShort (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) (hx : x ∈ S)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hi : Irreducible p) (hp : p.natDegree = r) (hsign : AxisSigns M L p)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (h₁ : ¬p ∣ W (M*p) (M*x+a)) (h₂ : ¬p ∣ W (L*p) (L*x+b))
    (hw : FiberWitness n d e r M L p (M*x+a) (L*x+b) h I J)
    (hdis : NoLargeOverlap M L a b p x (r/2))
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10)) :
    ‖shortSum mu M L a b ψ (basisBox (Window.m n d e r)) p x‖ *
      3^shortGain (Window.m n d e r) k l ≤
        shortCostConst k l * (basisBox (Window.m n d e r)).card := by
  let m := Window.m n d e r
  let _ := boxFintype (Window.m n d e r)
  obtain ⟨hc,he',hf₁,hf₂⟩ := pairInput H hS hx hi hp hab hh hf h₁ h₂
  have hz : W (M*p) (M*x+a) ≠ 0 := fun hz => h₁ (hz.symm ▸ dvd_zero _)
  have hy : W (L*p) (L*x+b) ≠ 0 := fun hy => h₂ (hy.symm ▸ dvd_zero _)
  have hex : ∃ (z : ℂ) (χ : AddChar (V3 m) ℂ) (c d' : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : V3 m,
      twist (n-d-e) mu M L a b ψ (x+p*w.val^3) = z * (χ w *
        (pelletProduct (W (M*p) (M*x+a)) (M*p) c w.val *
         pelletProduct (W (L*p) (L*x+b)) (L*p) d' w.val)) := by
    rcases hsign with ⟨hm,h|h⟩ | ⟨hl',hm'⟩
    · exact pairFiber hmu _ ψ hψ₀ hψ hu hm h hc he' hz hy hf₁ hf₂
    · exact pairFiberSigned hmu _ ψ hψ₀ hψ hu hm h hc he' hz hy hf₁ hf₂
    · obtain ⟨z,χ,d',c,hz₀,hv⟩ := pairFiberSigned hmu (n-d-e) ψ hψ₀ hψ hu
        hl' hm' he' hc hy hz hf₂ hf₁
      refine ⟨z,χ,c,d',hz₀,fun w => ?_⟩
      have heq : twist (n-d-e) mu M L a b ψ (x+p*w.val^3) =
          twist (n-d-e) mu L M b a ψ (x+p*w.val^3) := by
        unfold twist
        rw [mul_right_comm]
      rw [heq, hv]
      exact congrArg (fun y => z * (χ w * y))
        (mul_comm (pelletProduct (W (L*p) (L*x+b)) (L*p) d' w.val)
          (pelletProduct (W (M*p) (M*x+a)) (M*p) c w.val))
  obtain ⟨z,χ,c,d',hz₀,hval⟩ := hex
  have hdet : M*(L*x+b)-L*(M*x+a) = h := by rw [← hab]; ring
  have hs := axisPellet H hr he hL hi hp (hf x hx).2.1 (hf x hx).2.2.2 hdet
    hz hy hw hdis hk hl hn c d' χ
  rw [← shortSum_norm (n-d-e) mu M L a b hψ hu, basisBox_sum, basisBox_card,
    Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hval]
  rw [← mul_sum, norm_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hz₀)
    (by positivity)).trans hs

end Chowla02

/- AxisWeighted -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l : ℕ} {M L a b h : R3} {S I : Finset R3}
  {mu : R3 → ℤ} {ψ : R3 → ℂ}

theorem shortDetDegree {p : R3} (H : Window n d e r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hp : p.natDegree = r) (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e) :
    (W (p*(M*L)) h).natDegree ≤ 2*n+2*r := by
  let x := (X : R3)^(n-d-e)
  have hx : x ∈ S := (hS x).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩
  have ht : h = M*(L*x+b)-L*(M*x+a) := by rw [← hab]; ring
  have hn : h.natDegree ≤ n := by
    rw [ht]
    refine (natDegree_sub_le _ _).trans ?_
    have := H.degree_lt
    apply max_le
    · exact (natDegree_mul_le_of_le he.le (hf x hx).2.2.2.le).trans (by omega)
    · exact (natDegree_mul_le_of_le hL.le (hf x hx).2.1.le).trans (by omega)
  have := H.degree_lt
  exact (axis_det_degree p M L h).trans (by omega)

/-- Transfer the original additive twists on all axes. The weight may be
complex, provided its nonzero support has the stated witnesses. -/
theorem axisWeighted (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (f : R3 → R3 → ℂ) {A : ℝ} (ha : 0 ≤ A) (hw : ∀ p ∈ I, ∀ x ∈ S, ‖f p x‖ ≤ A)
    (hs : ∀ p ∈ I, ∀ x ∈ S, f p x ≠ 0 →
      ¬p ∣ W (M*p) (M*x+a) ∧ ¬p ∣ W (L*p) (L*x+b) ∧
      ∃ Z Y, FiberWitness n d e r M L p (M*x+a) (L*x+b) h Z Y) :
    (∑ p ∈ I, ∑ x ∈ S, ‖f p x‖ *
      ‖shortSum mu M L a b ψ (basisBox (Window.m n d e r)) p x‖) *
        3^shortGain (Window.m n d e r) k l ≤
    (basisBox (Window.m n d e r)).card * (S.card*(I.card*A*(shortCostConst k l+k))) := by
  let bad (p : R3) := S.filter fun x =>
    W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧ ¬NoLargeOverlap M L a b p x (r/2)
  refine shortTransfer I S bad f (shortSum mu M L a b ψ (basisBox (Window.m n d e r)))
    ha (by positivity) (shortCostConst_pos k l).le (by positivity) hw
    (fun p _ x _ => shortSum_trivial _ M L a b p x hmu hu) ?_ ?_
  · intro p hp
    obtain ⟨hir,hpr,_,hph⟩ := hi p hp
    have hb := H.budget
    have hd := sharedUnion S hS hab (by omega : p.natDegree + 3*(r/2) ≤ n-d-e)
      (axis_det_ne_zero hir hph)
    have hc : (W (p*(M*L)) h).natDegree/(r/2+1) ≤ k := by
      have h₀ := (shortDetDegree H hS he hL hpr hab hf).trans hk
      have h₁ := Nat.div_le_div_right (c := r/2+1) (h₀.trans (Nat.mul_le_mul_left k
        (show r/2 ≤ r/2+1 by omega)))
      rwa [Nat.mul_div_cancel _ (by omega : 0 < r/2+1)] at h₁
    have hu' : shortGain (Window.m n d e r) k l ≤ r/2 :=
      (shortGain_le hl hn).trans (by omega)
    have hbound : (bad p).card*3^shortGain (Window.m n d e r) k l ≤ k*S.card :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu')).trans
        (hd.trans (Nat.mul_le_mul_right _ hc))
    exact_mod_cast hbound
  · intro p hp x hx hbad hfx
    obtain ⟨hir,hpr,hmp,_⟩ := hi p hp
    obtain ⟨h₁,h₂,Z,Y,hw'⟩ := hs p hp x hx hfx
    apply axisShort H hr hS hx hmu hψ₀ hψ hu he hL hir hpr hmp hab hh hf
      h₁ h₂ hw' _ hk hl hn
    by_contra hno
    exact hbad (mem_filter.mpr ⟨hx,fun hz => h₁ (hz.symm ▸ dvd_zero _),
      fun hy => h₂ (hy.symm ▸ dvd_zero _), hno⟩)

end Chowla02

/- AxisMixture -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l t : ℕ} {M L p a b h x : R3} {S I : Finset R3} {J : Finset MonicPair3}
  {c : R3 → MonicPair3 → ℂ} {mu : R3 → ℤ} {ψ : R3 → ℂ}

/-- A restriction on the coefficient support only. No reference to the
averaging variable or to a short sum occurs in this predicate. -/
def ShortBands (n d e r : ℕ) (M L p h : R3) (z : MonicPair3) : Prop :=
  ∃ U V : Finset R3, z.1.val = (∏ P ∈ U,P) ∧ z.2.val = (∏ P ∈ V,P) ∧
    (∀ P ∈ U, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r) ∧
    (∀ P ∈ V, 2*P.natDegree ≤ r) ∧
    z.1.val.natDegree = Window.wideA n d e r ∧ z.2.val.natDegree = Window.wideV d e r ∧
    IsCoprime z.1.val (W (p*(M*L)) h)

theorem supportShort (hs : ∀ z ∈ J, c p z ≠ 0 → ShortBands n d e r M L p h z)
    (hf : weight M L a b (goodWeight (pairMixture J c)) p x ≠ 0) :
    ¬p ∣ W (M*p) (M*x+a) ∧ ¬p ∣ W (L*p) (L*x+b) ∧
      ∃ Z Y, FiberWitness n d e r M L p (M*x+a) (L*x+b) h Z Y := by
  unfold weight goodWeight at hf
  split at hf
  · exact False.elim (hf rfl)
  next hn =>
    refine ⟨fun h => hn (.inl h),fun h => hn (.inr h),?_⟩
    unfold pairMixture at hf
    obtain ⟨z,hz,hv⟩ := exists_ne_zero_of_sum_ne_zero hf
    obtain ⟨U,V,h₁,h₂,hU,hV,ha,hb,hc⟩ := hs z hz (left_ne_zero_of_mul hv)
    have hw := right_ne_zero_of_mul hv
    unfold witnessWeight at hw
    split at hw
    · rename_i hd
      rw [h₁,h₂] at hd
      rw [h₁] at ha hc
      rw [h₂] at hb
      exact ⟨U,V,hU,hV,ha,hb,hd.1,hd.2,hc⟩
    · exact False.elim (hw rfl)

/-- Only the joint low frequency estimate and numerical size conditions
remain once the coefficients have the indicated support and amplitude. -/
theorem axis_from_bands [Fintype (V3 (n-d-e))] (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (hmon : ∀ p ∈ I, p.Monic)
    (ht : 6*t + 3 ≤ r)
    (hs : ∀ p ∈ I, ∀ z ∈ J, c p z ≠ 0 → ShortBands n d e r M L p h z)
    {A α ε : ℝ} (wc : BoxControl n r S I M L a b (pairMixture J c) A)
    (hc : ∑ p ∈ I, ∑ z ∈ J, c p z = 1)
    (hdual : ∀ χ : AddChar (V3 (n-d-e)) ℂ,
      (∃ q : R3, q ≠ 0 ∧ q.natDegree ≤ 6*t ∧ ∀ x : V3 (n-d-e),
        (∃ v : R3, v.degree < dualLength r (Window.m n d e r) t ∧ x.val = q*v) → χ x = 1) →
      ‖∑ p ∈ I, ∑ z ∈ J, c p z * dualRemainder p M L a b z χ‖ ≤ α)
    (hsave : (3 : ℝ)^(12*t+4) * (α + ((2*n/r : ℕ) : ℝ) * A)^2 +
        (3 : ℝ)^(r-t) * (I.card * A^2) ≤ ε^2)
    (hbudget : (I.card:ℝ)*A*(shortCostConst k l+k) ≤ ε*3^shortGain (Window.m n d e r) k l) :
    AxisEstimate (n-d-e) S mu M L a b ψ ε := by
  let B := basisBox (Window.m n d e r)
  have hB : B.Nonempty := card_pos.mp (by unfold B; rw [basisBox_card]; positivity)
  refine axis_estimate_of_mixture H ht hS mu ψ B
    (fun p hp => ⟨hmon p hp,(hi p hp).2.1⟩) hB
    (fun z hz => (basisBox_mem _ _).mp hz) wc hc hdual hsave ?_
  have hw (p : R3) (hp : p ∈ I) (x : R3) (hx : x ∈ S) :
      ‖weight M L a b (goodWeight (pairMixture J c)) p x‖ ≤ A :=
    (goodWeight_le (pairMixture J c) p _ _).trans (wc.amp x hx p hp)
  have hu' := axisWeighted H hr hS hmu hψ₀ hψ hu he hL hi hab hh hf hk hl hn
    (weight M L a b (goodWeight (pairMixture J c))) wc.nonneg hw
    (fun p hp _ _ hfx => supportShort (hs p hp) hfx)
  apply le_of_mul_le_mul_right _ (by positivity :
    (0:ℝ) < 3^shortGain (Window.m n d e r) k l)
  refine hu'.trans ?_
  rw [mul_assoc (B.card:ℝ), mul_assoc (S.card:ℝ) ε]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbudget
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Chowla02

/- Task02Budget -/
/- AxisScale -/
namespace Chowla02

/-- Convert a fixed real lower bound on the axis length into uniform
integer budgets for the number of blocks and the moment order. -/
theorem axisScale {η : ℝ} (hη : 0 < η) :
    ∃ (K l n₀ : ℕ), 0 < K ∧ 0 < l ∧ ∀ {n d e r : ℕ}, n₀ ≤ n → Window n d e r →
      η * n / 2000 ≤ (r : ℝ) → 100 ≤ r ∧ 200*n ≤ r*r ∧ 2*n+2*r ≤ K*(r/2) ∧
      2*Window.m n d e r ≤ l*(r/10) ∧ 2*n+2*r ≤ l*(r/10) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2000 / η)
  have hk₀ : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  refine ⟨(2*k+2)*3, (2*k+2)*11, k*(200*k), by positivity, by positivity, ?_⟩
  intro n d e r hn H hr
  have hnr : n ≤ k*r := by
    have h₁ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2000)).mp hr
    have h₂ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hη).mp hk).le (Nat.cast_nonneg r)
    have h : (n : ℝ) ≤ (k : ℝ)*r := by
      apply (mul_le_mul_iff_right₀ hη).mp
      linarith only [h₁,h₂]
    exact_mod_cast h
  have hrk : 200*k ≤ r := Nat.le_of_mul_le_mul_left (hn.trans hnr) hk₀
  have hr₀ : 100 ≤ r := by omega
  have hsq : 200*n ≤ r*r := by
    refine (Nat.mul_le_mul_left 200 hnr).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right r hrk
  have hbase : 2*n+2*r ≤ (2*k+2)*r := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hK : 2*n+2*r ≤ (2*k+2)*3*(r/2) := by
    rw [Nat.mul_assoc]
    exact hbase.trans (Nat.mul_le_mul_left _ (by omega))
  have hl : 2*n+2*r ≤ (2*k+2)*11*(r/10) := by
    rw [Nat.mul_assoc]
    exact hbase.trans (Nat.mul_le_mul_left _ (by omega))
  have hm := H.rounding.2.2.2.2.1
  exact ⟨hr₀,hsq,hK,le_trans (by omega) hl,hl⟩

end Chowla02

/- AxisRate -/
namespace Chowla02

def axisRateDen (k l : ℕ) := 8*(4*l*l*2^(k+1))

theorem axisRateDen_pos (k l : ℕ) (hl : 0 < l) : 0 < axisRateDen k l := by
  unfold axisRateDen
  positivity

/-- The window leaves at least one quarter of the full degree for the
short sum, so two copies of the rounded saving fit into its exponent. -/
theorem axisRate (k l : ℕ) (hl : 0 < l) {n d e r : ℕ} (H : Window n d e r) :
    2*(n/axisRateDen k l) ≤ shortGain (Window.m n d e r) k l := by
  have hm : n ≤ 4 * Window.m n d e r := by
    have := H.budget
    unfold Window.m
    omega
  rw [shortGain, Nat.div_div_eq_div_mul]
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*l*l*2^(k+1))).mpr
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 4)).mp
  calc
    _ = n/axisRateDen k l * axisRateDen k l := by unfold axisRateDen; ring
    _ ≤ n := Nat.div_mul_le_self _ _
    _ ≤ _ := hm

/-- Replacing the integer quotient by the real exponent costs at most a
single factor of three, uniformly in the positive denominator. -/
theorem axisRate_real {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ((3:ℝ)^(n/q))⁻¹ ≤ 3*(3:ℝ)^(-((q:ℝ)⁻¹ * n)) := by
  have hn : n < (n/q + 1)*q :=
    (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (n/q))
  have he : (q:ℝ)⁻¹ * n ≤ ((n/q : ℕ) : ℝ) + 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr
    exact_mod_cast hn.le
  calc
    _ = (3:ℝ)^(-((n/q : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), Real.rpow_natCast]
    _ ≤ (3:ℝ)^(1 + -((q:ℝ)⁻¹ * n)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ) < 3), Real.rpow_one]

end Chowla02

/- AxisEnergy -/
namespace Chowla02

/-- After clearing the common denominator, each part of the spectrum
uses at most one third of the squared target. -/
theorem axisEnergy {n r t v u i : ℕ} {A α : ℝ}
    (hr : 0 < r) (ht1 : 12*t+4+2*u+4*v+4 ≤ r) (ht2 : 2*u+2*v+2 ≤ t)
    (hi : i ≤ 3^r) (hn : 2*n/r ≤ 3^v) (ha : 0 ≤ A) (hal : 0 ≤ α)
    (hA : A*3^r ≤ 3^v) (hα : α*3^r ≤ 3^v) :
    (3:ℝ)^(12*t+4)*(α+((2*n/r:ℕ):ℝ)*A)^2 +
      (3:ℝ)^(r-t)*((i:ℝ)*A^2) ≤ (((3:ℝ)^u)⁻¹)^2 := by
  have hi' : (i:ℝ) ≤ 3^r := by exact_mod_cast hi
  have hn' : ((2*n/r:ℕ):ℝ) ≤ 3^v := by exact_mod_cast hn
  let B := α + ((2*n/r:ℕ):ℝ)*A
  have hb : 0 ≤ B := by unfold B; positivity
  have hB : B*3^r ≤ 3^(v+v+1) := by
    unfold B
    rw [add_mul, mul_assoc, pow_succ, pow_add]
    refine (add_le_add hα (mul_le_mul hn' hA (by positivity) (by positivity))).trans ?_
    have h₁ : (3:ℝ)^v ≤ 3^v * 3^v :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    linarith only [h₁, sq_nonneg ((3:ℝ)^v)]
  have hlow : (3:ℝ)^(12*t+4)*B^2 * (3^u)^2 * (3^r)^2 * 3 ≤ (3^r)^2 := by
    calc
      _ = (3:ℝ)^(12*t+4)*(B*3^r)^2 * (3^u)^2 * 3 := by ring
      _ ≤ (3:ℝ)^(12*t+4)*(3^(v+v+1))^2 * (3^u)^2 * 3 := by
        gcongr
      _ ≤ _ := by
        simp only [← pow_mul, ← pow_add, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hhigh : (3:ℝ)^(r-t)*((i:ℝ)*A^2) * (3^u)^2 * (3^r)^2 * 3 ≤ (3^r)^2 := by
    calc
      _ = (3:ℝ)^(r-t)*(i:ℝ)*(A*3^r)^2*(3^u)^2*3 := by ring
      _ ≤ (3:ℝ)^(r-t)*3^r*(3^v)^2*(3^u)^2*3 := by
        gcongr
      _ ≤ _ := by
        simp only [← pow_mul, ← pow_add, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  change (3:ℝ)^(12*t+4)*B^2 + 3^(r-t)*((i:ℝ)*A^2) ≤ (((3:ℝ)^u)⁻¹)^2
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < (3^r)^2)).mp
  linarith only [hlow, hhigh, sq_nonneg ((3:ℝ)^r)]

end Chowla02

/- AxisNumeric -/
namespace Chowla02
open Finset Polynomial

def mainDen (k l : ℕ) := 2*axisRateDen k l + 10000*k + 1

theorem mainDen_pos (k l : ℕ) : 0 < mainDen k l := by unfold mainDen; omega

variable {k l n d e r u : ℕ}

theorem mainGain (H : Window n d e r) (hk : 2*n+2*r ≤ k*(r/2)) (hl : 0 < l)
    (hu : u = n/mainDen k l) :
    3*u ≤ shortGain (Window.m n d e r) k l ∧ 10000*u ≤ r := by
  have hu' : u*mainDen k l ≤ n := by rw [hu]; exact Nat.div_mul_le_self _ _
  constructor
  · have hi : 2*u ≤ n/axisRateDen k l := by
      apply (Nat.le_div_iff_mul_le (axisRateDen_pos k l hl)).mpr
      rw [show 2*u*axisRateDen k l = u*(2*axisRateDen k l) by ring]
      exact (Nat.mul_le_mul_left u (show 2*axisRateDen k l ≤ mainDen k l by
        unfold mainDen; omega)).trans hu'
    have := axisRate k l hl H
    omega
  · have hr := H.pos
    have hk' : 0 < k := by
      by_contra! hh
      have h : k = 0 := by omega
      rw [h,zero_mul] at hk
      omega
    apply (Nat.mul_le_mul_right_iff hk').mp
    calc
      _ = u*(10000*k) := by ring
      _ ≤ n := (Nat.mul_le_mul_left u (show 10000*k ≤ mainDen k l by
        unfold mainDen; omega)).trans hu'
      _ ≤ k*(r/2) := by omega
      _ ≤ k*r := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ = r*k := Nat.mul_comm _ _

theorem shortToEnergy {A : ℝ} {i m : ℕ}
    (hi : i ≤ 3^r) (h₁ : 3*u ≤ shortGain m k l)
    (ha : 0 ≤ A) (ha' : A*3^r ≤ 3^u)
    (hc : shortCostConst k l + k ≤ 3^u) :
    (i:ℝ)*A*(shortCostConst k l+k) ≤ ((3:ℝ)^u)⁻¹ * 3^shortGain m k l := by
  have hi' : (i:ℝ) ≤ 3^r := by exact_mod_cast hi
  have hcost : 0 ≤ shortCostConst k l + k := by
    exact add_nonneg (shortCostConst_pos k l).le (Nat.cast_nonneg _)
  have hI : (i:ℝ)*A ≤ 3^u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hi' ha).trans ha'
  refine (mul_le_mul hI hc hcost (by positivity)).trans ?_
  rw [← pow_add, ← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 3^u)).mpr
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem mainCost (k l : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      k ≤ 3^(n/mainDen k l) ∧ shortCostConst k l + k ≤ 3^(n/mainDen k l) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (shortCostConst k l + k)
  refine ⟨(L+k)*mainDen k l, ?_⟩
  intro n hn
  have h := (Nat.le_div_iff_mul_le (mainDen_pos k l)).mpr hn
  have h₁ := h.trans (Nat.lt_pow_self (by decide : 1 < 3)).le
  exact ⟨by omega,hL.le.trans (by exact_mod_cast (show L ≤ 3^(n/mainDen k l) by omega))⟩

end Chowla02

/- AxisChange -/
namespace Chowla02
open Finset

variable {N : ℕ} {S : Finset R3} {mu : R3 → ℤ} {M L a b : R3}
    {ψ : R3 → ℂ} {ε : ℝ}

/-- Exchanging the two affine forms also exchanges the two Wronskian inputs
to the weight. The same axes and the same shift box still work. -/
theorem AxisEstimate.swap (H : AxisEstimate N S mu M L a b ψ ε) :
    AxisEstimate N S mu L M b a ψ ε := by
  obtain ⟨I,B,ρ,hB,hd,he,hs⟩ := H
  refine ⟨I,B,fun p y z => ρ p z y,hB,hd,he,?_⟩
  have hw (p x : R3) :
      shortSum mu L M b a ψ B p x = shortSum mu M L a b ψ B p x := by
    unfold shortSum
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp_rw [hw]
  exact hs

theorem AxisEstimate.mono (H : AxisEstimate N S mu M L a b ψ ε)
    {δ : ℝ} (he : 0 ≤ ε) (h : ε ≤ δ) : AxisEstimate N S mu M L a b ψ δ := by
  obtain ⟨I,B,ρ,hB,hd,hcover,hs⟩ := H
  refine ⟨I,B,ρ,hB,hd,hcover.trans ?_,hs.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he h 2) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem Window.swap {n d e r : ℕ} (H : Window n d e r) : Window n e d r := by
  refine ⟨H.pos,?_⟩
  rw [Nat.add_comm e d, min_comm e d]
  exact H.budget

end Chowla02

/- Task02Reduction -/
/- MainEstimate -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The input to the remaining low-frequency problem is independent of
the additive twist in the original correlation and of the Mobius function. -/
def JointData (n d e r u : ℕ) (M L a b h : R3) (S : Finset R3) : Prop :=
  ∃ (I : Finset R3) (J : Finset MonicPair3) (c : R3 → MonicPair3 → ℂ) (A α : ℝ),
    (∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h) ∧
    (∀ p ∈ I, p.Monic) ∧ I.card ≤ 3^r ∧
    (∀ p ∈ I, ∀ z ∈ J, c p z ≠ 0 → ShortBands n d e r M L p h z) ∧
    BoxControl n r S I M L a b (pairMixture J c) A ∧
    (∑ p ∈ I, ∑ z ∈ J, c p z = 1) ∧
    A*3^r ≤ 3^u ∧ 0 ≤ α ∧ α*3^r ≤ 3^u ∧
    ∀ χ : AddChar (V3 (n-d-e)) ℂ,
      (∃ q : R3, q ≠ 0 ∧ q.natDegree ≤ 6*(r/1000) ∧ ∀ x : V3 (n-d-e),
        (∃ v : R3, v.degree < dualLength r (Window.m n d e r) (r/1000) ∧
          x.val = q*v) → χ x = 1) →
      ‖∑ p ∈ I, ∑ z ∈ J, c p z * dualRemainder p M L a b z χ‖ ≤ α

variable {n d e r k l : ℕ} {S : Finset R3} {M L a b h : R3} {mu : R3 → ℤ} {ψ : R3 → ℂ}

theorem mainEstimate (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1) (he : M.natDegree = e) (hL : L.natDegree = d)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (hc₁ : k ≤ 3^(n/mainDen k l))
    (hc₂ : shortCostConst k l + k ≤ 3^(n/mainDen k l))
    (hpos : 1 ≤ n/mainDen k l)
    (hd : JointData n d e r (n/mainDen k l) M L a b h S) :
    AxisEstimate (n-d-e) S mu M L a b ψ
      (3*(3:ℝ)^(-((mainDen k l:ℝ)⁻¹ * n))) := by
  let _ := boxFintype (n-d-e)
  obtain ⟨I,J,c,A,α,hi,hmon,hI,hs,wc,hc,hA,hal,hα,hdual⟩ := hd
  obtain ⟨hgain,hrate⟩ := mainGain H hk hl rfl
  have hdiv : 2*n/r ≤ 3^(n/mainDen k l) := by
    have hb : 2*n ≤ k*r :=
      (show 2*n ≤ k*(r/2) by omega).trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
    exact (Nat.div_le_div_right hb).trans ((Nat.mul_div_cancel _ H.pos).le.trans hc₁)
  have heng := axisEnergy H.pos (t := r/1000) (u := n/mainDen k l)
    (by omega) (by omega) hI hdiv wc.nonneg hal hA hα
  have hbudget := shortToEnergy hI hgain wc.nonneg hA hc₂
  have hae := axis_from_bands H hr hS hmu hψ₀ hψ hu he hL hi hab hh hf hk hl hn hmon
    (by omega : 6*(r/1000)+3 ≤ r) hs wc hc hdual heng hbudget
  exact hae.mono (by positivity) (axisRate_real (mainDen_pos k l) n)

end Chowla02

/- JointSupply -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Remaining uniform joint estimate. Both slopes may be signed, but at
least one is monic. The shorter slope comes first. -/
def JointSupply : Prop :=
  ∀ k l : ℕ, 0 < k → 0 < l → ∃ n₀ : ℕ, ∀ {n d e r : ℕ},
    n₀ ≤ n → Window n d e r → e ≤ d → 100 ≤ r → 200*n ≤ r*r →
    2*n + 2*r ≤ k*(r/2) → 2*n+2*r ≤ l*(r/10) →
    ∀ (S : Finset R3) (M L a b h : R3),
    (∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) →
    M.natDegree = e → L.natDegree = d →
    ((M.Monic ∧ (L.Monic ∨ (-L).Monic)) ∨ (L.Monic ∧ (-M).Monic)) →
    IsCoprime M L → h ≠ 0 → IsCoprime (M*L) h → M*b-L*a=h →
    (∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e) →
    JointData n d e r (n/mainDen k l) M L a b h S

theorem large_of_joint (hs : JointSupply) : LargeAxisBound := by
  intro η hη hη'
  obtain ⟨k,l,n₁,hk,hl,hScale⟩ := axisScale hη
  obtain ⟨n₂,hCost⟩ := mainCost k l
  obtain ⟨n₃,hSupply⟩ := hs k l hk hl
  obtain ⟨n₄,hAxis⟩ := Window.choose_axis hη
  have hq := mainDen_pos k l
  refine ⟨3,(mainDen k l:ℝ)⁻¹,n₁+n₂+n₃+n₄+mainDen k l,by norm_num,by positivity,?_⟩
  intro n d e hn H _ _ _ S hS mu hmu D M a b h lam hlam hne hD hd hM he
    hDM hcop hab hf ψ hψ₀ hψ hu
  obtain ⟨r,hr,_,hrη,_,_⟩ := hAxis n (by omega)
  rw [← hr] at H
  obtain ⟨hr₀,hrn,hK,hml,hL⟩ := hScale (by omega) H hrη
  obtain ⟨hC₁,hC₂⟩ := hCost n (by omega)
  have hpos : 1 ≤ n/mainDen k l := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hsg : (C lam*D).Monic ∨ (-(C lam*D)).Monic := by
    rcases hlam with h₁|h₁
    · left
      rw [h₁,map_one,one_mul]
      exact hD
    · right
      rw [h₁,map_neg,map_one,neg_mul,one_mul,neg_neg]
      exact hD
  have hln : lam ≠ 0 := by rcases hlam with rfl|rfl <;> decide
  have hunit : IsUnit (C lam : R3) := (isUnit_iff_ne_zero.mpr hln).map C
  have hc : IsCoprime M (C lam*D) :=
    (isCoprime_mul_unit_left_right hunit M D).mpr hDM.symm
  have hh : IsCoprime (M*(C lam*D)) h := by
    rw [mul_left_comm, mul_comm M D]
    exact ((isCoprime_mul_unit_left_right hunit h (D*M)).mpr hcop.symm).symm
  have hl' : (C lam*D).natDegree = d := by rw [natDegree_C_mul hln,hd]
  have hdet : M*b-C lam*D*a=h := by rw [hab,add_sub_cancel_left]
  have hn3 : n₃ ≤ n := by omega
  by_cases hle : e ≤ d
  · have hj := hSupply hn3 H hle hr₀ hrn hK hL S M (C lam*D) a b h hS he hl'
      (.inl ⟨hM,hsg⟩) hc hne hh hdet hf
    exact mainEstimate H hr₀ hS hmu hψ₀ hψ hu he hl' hdet hh hf hK hl hml hC₁ hC₂ hpos hj
  · have hdeg : n-d-e = n-e-d := by omega
    have hS' : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-e-d := hdeg ▸ hS
    have hsg' : ((C lam*D).Monic ∧ (M.Monic ∨ (-M).Monic)) ∨
        (M.Monic ∧ (-(C lam*D)).Monic) := by
      rcases hsg with hx | hx
      · exact .inl ⟨hx,.inl hM⟩
      · exact .inr ⟨hM,hx⟩
    have hh' : IsCoprime (C lam*D*M) (-h) := by
      rw [mul_comm _ M, IsCoprime.neg_right_iff]
      exact hh
    have hdet' : C lam*D*a-M*b = -h := by rw [← hdet,neg_sub]
    have hf' (x : R3) (hx : x ∈ S) : (C lam*D*x+b).Monic ∧ (C lam*D*x+b).natDegree = n-e ∧
        (M*x+a).Monic ∧ (M*x+a).natDegree = n-d := by
      obtain ⟨i,j,m,v⟩ := hf x hx
      exact ⟨m,v,i,j⟩
    have hj := hSupply hn3 H.swap (by omega) hr₀ hrn hK hL S (C lam*D) M b a (-h) hS'
      hl' he hsg' hc.symm (neg_ne_zero.mpr hne) hh' hdet' hf'
    have hml' : 2*Window.m n e d r ≤ l*(r/10) := by
      unfold Window.m at hml ⊢
      omega
    rw [hdeg]
    exact (mainEstimate H.swap hr₀ hS' hmu hψ₀ hψ hu hl' he hdet' hh' hf'
      hK hl hml' hC₁ hC₂ hpos hj).swap

theorem task02_of_joint (hs : JointSupply) : Task02 :=
  task02_of_large_axes (large_of_joint hs)

end Chowla02

/- Task02Pool -/
/- PoolWeight -/
namespace Chowla02
open Finset
open scoped Classical

/-- Count pairs separately on each axis, even when the same pair is used
on several axes. -/
def poolTotal (I : Finset R3) (R : R3 → Finset MonicPair3) : ℕ :=
  ∑ p ∈ I, (R p).card

noncomputable def poolCoef (I : Finset R3) (R : R3 → Finset MonicPair3)
    (p : R3) (z : MonicPair3) : ℂ :=
  if z ∈ R p then (poolTotal I R : ℂ)⁻¹ else 0

theorem poolCoef_expand (I : Finset R3) (R : R3 → Finset MonicPair3)
    (F : R3 → MonicPair3 → ℂ) :
    (∑ p ∈ I, ∑ z ∈ I.biUnion R, poolCoef I R p z * F p z) =
      (poolTotal I R : ℂ)⁻¹ * ∑ p ∈ I, ∑ z ∈ R p, F p z := by
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hsub : R p ⊆ I.biUnion R := fun _ hz => mem_biUnion.mpr ⟨p,hp,hz⟩
  calc
    _ = ∑ z ∈ R p, poolCoef I R p z * F p z := by
      symm
      refine sum_subset hsub fun z _ hz => ?_
      rw [poolCoef, ite_eq_right hz, zero_mul]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun z hz => by rw [poolCoef, ite_eq_left hz]

theorem poolCoef_sum (I : Finset R3) (R : R3 → Finset MonicPair3)
    (h : poolTotal I R ≠ 0) :
    ∑ p ∈ I, ∑ z ∈ I.biUnion R, poolCoef I R p z = 1 := by
  have he := poolCoef_expand I R (fun _ _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at he
  rw [he, ← Nat.cast_sum]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h)

theorem poolCoef_norm (I : Finset R3) (R : R3 → Finset MonicPair3)
    (p : R3) (z : MonicPair3) :
    ‖poolCoef I R p z‖ ≤ (poolTotal I R : ℝ)⁻¹ := by
  unfold poolCoef
  split
  · rw [norm_inv, Complex.norm_natCast]
  · rw [norm_zero]
    positivity

theorem poolCoef_mem {I : Finset R3} {R : R3 → Finset MonicPair3}
    {p : R3} {z : MonicPair3} (h : poolCoef I R p z ≠ 0) : z ∈ R p := by
  by_contra hz
  exact h (by rw [poolCoef, ite_eq_right hz])

end Chowla02

/- PoolCount -/
namespace Chowla02

/-- Under half occupancy every factor of the falling factorial is at
least half the pool size. The bound also holds for the empty choice. -/
theorem poolChoose {N t : ℕ} (h : 2*t ≤ N) :
    N^t ≤ (2*(t+1))^t * Nat.choose N t := by
  have hf : t.factorial ≤ (t+1)^t :=
    (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left (Nat.le_succ t) t)
  calc
    _ ≤ (2*(N+1-t))^t := Nat.pow_le_pow_left (by omega) _
    _ = 2^t * (N+1-t)^t := mul_pow _ _ _
    _ ≤ 2^t * N.descFactorial t := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N t)
    _ = 2^t * (t.factorial * N.choose t) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^t * ((t+1)^t * N.choose t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hf)
    _ = _ := by rw [← Nat.mul_assoc, ← mul_pow]

/-- A quantitative supply of products of distinct degree-j primes coprime
to H. The floor in the pool bound and the loss from H are both included. -/
theorem poolGood {j t n : ℕ} {H : R3} (hj : 0 < j) (hh : H ≠ 0)
    (hu : H.natDegree ≤ 10*n) (ht : t ≤ n) (hb : 100*(n+1)*j ≤ 3^j) :
    3^(t*j) ≤ (8*j*(t+1))^t * (goodProducts (primePool3 j) H t).card := by
  let Q := 3^j / (2*j)
  let N := Q - H.natDegree / j
  have hp : 0 < 2*j := by omega
  have hQ : 50*(n+1) ≤ Q := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact (show 50*(n+1)*(2*j) = 100*(n+1)*j by ring).trans_le hb
  have hloss := (Nat.div_le_self H.natDegree j).trans hu
  have hN : 2*t ≤ N := by dsimp only [N]; omega
  have hscale : 3^j ≤ 4*j*N := by
    have hQN : Q+1 ≤ 2*N := by dsimp only [N]; omega
    calc
      _ ≤ (Q+1)*(2*j) := ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self Q)).le
      _ ≤ (2*N)*(2*j) := Nat.mul_le_mul_right _ hQN
      _ = _ := by ring
  have hchoose : N.choose t ≤ (goodProducts (primePool3 j) H t).card :=
    goodProducts_primePool3_lower hj hh t
  calc
    _ = (3^j)^t := by rw [Nat.mul_comm t j, pow_mul]
    _ ≤ (4*j*N)^t := Nat.pow_le_pow_left hscale _
    _ = (4*j)^t * N^t := mul_pow _ _ _
    _ ≤ (4*j)^t * ((2*(t+1))^t * N.choose t) := Nat.mul_le_mul_left _ (poolChoose hN)
    _ = (8*j*(t+1))^t * N.choose t := by
      rw [← Nat.mul_assoc, ← mul_pow, show 4*j*(2*(t+1)) = 8*j*(t+1) by ring]
    _ ≤ _ := Nat.mul_le_mul_left _ hchoose

end Chowla02

/- PoolBand -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Choose t distinct allowed degree-j primes and one allowed degree-q prime. -/
noncomputable def poolBand (j q t : ℕ) (H : R3) : Finset R3 :=
  (goodProducts (primePool3 j) H t ×ˢ goodProducts (primePool3 q) H 1).image
    (fun z => z.1*z.2)

theorem poolBand_spec {j q t : ℕ} {H Z : R3} (hj : j < q) (hz : Z ∈ poolBand j q t H) :
    Z.Monic ∧ Z.natDegree = t*j+q ∧ Squarefree Z ∧ IsCoprime Z H ∧ ¬Z ∣ H ∧
    ∃ S : Finset R3, Z = (∏ P ∈ S,P) ∧
      (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ (P.natDegree = j ∨ P.natDegree = q)) := by
  obtain ⟨⟨A,B⟩,h,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨ham,had,has,hac,_⟩ := goodProducts_spec (primePool3_spec j) ha
  obtain ⟨hbm,hbd,hbs,hbc,hbn⟩ := goodProducts_spec (primePool3_spec q) hb
  have hc : IsCoprime A B :=
    goodProducts_coprime_of_ne hj.ne (primePool3_spec j) (primePool3_spec q) ha hb
  refine ⟨ham.mul hbm, ?_, squarefree_mul_iff.mpr ⟨hc.isRelPrime,has,hbs⟩, hac.mul_left hbc,
    fun hd => hbn (by decide) ((dvd_mul_left B A).trans hd), ?_⟩
  · rw [natDegree_mul ham.ne_zero hbm.ne_zero, had, hbd, one_mul]
  obtain ⟨I,hi,hI⟩ := mem_image.mp (goodProducts_subset _ _ _ ha)
  obtain ⟨J,hj',hJ⟩ := mem_image.mp (goodProducts_subset _ _ _ hb)
  have h₁ (P : R3) (hp : P ∈ I) := primePool3_spec j P (mem_powerset.mp hi hp)
  have h₂ (P : R3) (hp : P ∈ J) := primePool3_spec q P (mem_powerset.mp hj' hp)
  have hd : Disjoint I J := disjoint_left.mpr fun P hpi hpj =>
    hj.ne ((h₁ P hpi).2.2.symm.trans (h₂ P hpj).2.2)
  refine ⟨I ∪ J, ?_, ?_⟩
  · rw [prod_union hd, hI, hJ]
  · intro P hp
    rcases mem_union.mp hp with hpi | hpj
    · obtain ⟨hm,hir,he⟩ := h₁ P hpi
      exact ⟨hm,hir,Or.inl he⟩
    · obtain ⟨hm,hir,he⟩ := h₂ P hpj
      exact ⟨hm,hir,Or.inr he⟩

theorem poolBand_card {j q : ℕ} (hj : j < q) (t : ℕ) (H : R3) :
    (poolBand j q t H).card =
      (goodProducts (primePool3 j) H t).card * (goodProducts (primePool3 q) H 1).card :=
  goodProducts_pair_card hj.ne (primePool3_spec j) (primePool3_spec q)

end Chowla02

/- PoolControl -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

def poolDegree (n d e r : ℕ) := Window.wideA n d e r + Window.wideV d e r

/-- Unnormalized form of the desired bound after choosing the axes and
the finite sets of witnesses. -/
def PoolCancellation (n d e r : ℕ) (M L a b : R3) (I : Finset R3)
    (R : R3 → Finset MonicPair3) : Prop :=
  ∀ χ : AddChar (V3 (n-d-e)) ℂ,
    (∃ q : R3, q ≠ 0 ∧ q.natDegree ≤ 6*(r/1000) ∧ ∀ x : V3 (n-d-e),
      (∃ v : R3, v.degree < dualLength r (Window.m n d e r) (r/1000) ∧
        x.val = q*v) → χ x = 1) →
    ‖∑ p ∈ I, ∑ z ∈ R p, dualRemainder p M L a b z χ‖ ≤ (3:ℝ)^poolDegree n d e r

variable {n d e r j u : ℕ} {I S P Q : Finset R3} {R : R3 → Finset MonicPair3}
  {M L a b h : R3}

theorem poolControl (H : Window n d e r)
    (he : M.natDegree = e) (hL : L.natDegree = d) (hm : M ≠ 0) (hl : L ≠ 0)
    (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hmon : ∀ p ∈ I, p.Monic) (hI : I.card ≤ 3^r)
    (hd : BandFamily (I.biUnion R) P Q j)
    (hs : ∀ p ∈ I, ∀ z ∈ R p, ShortBands n d e r M L p h z ∧
      ¬z.1.val ∣ W (p*(M*L)) h ∧ ¬z.2.val ∣ W (p*(M*L)) h)
    (hsize : 2^((2*n+2*r)/j)*3^(r+poolDegree n d e r) ≤ 3^u*poolTotal I R)
    (hu : PoolCancellation n d e r M L a b I R) :
    JointData n d e r u M L a b h S := by
  let T := poolTotal I R
  let D := poolDegree n d e r
  let B := (T:ℝ)⁻¹ * (3:ℝ)^D
  let A := (2:ℝ)^((2*n+2*r)/j)*B
  have ht : 0 < T := by
    by_contra! h
    have heq : poolTotal I R = 0 := Nat.eq_zero_of_le_zero h
    rw [heq,mul_zero] at hsize
    exact (not_lt_of_ge hsize) (by positivity)
  have hs' (p : R3) (hp : p ∈ I) (z : MonicPair3) (hc : poolCoef I R p z ≠ 0) :=
    hs p hp z (poolCoef_mem hc)
  have hb : 0 ≤ B := by unfold B; positivity
  have hw : BoxControl n r S I M L a b (pairMixture (I.biUnion R) (poolCoef I R)) A := by
    apply boxControl_of_bands H (fun p hp => ⟨hmon p hp,(hi p hp).1,(hi p hp).2.1⟩)
      hd (poolCoef I R) hm hl he hL (sub_eq_iff_eq_add'.mp hab) hf
      (fun p hp z _ hz => (hs' p hp z hz).2) hb
    intro p hp z _
    by_cases hz : poolCoef I R p z = 0
    · rw [hz,norm_zero,zero_mul]
      exact hb
    obtain ⟨_,_,_,_,_,_,hz₁,hz₂,_⟩ := (hs' p hp z hz).1
    rw [hz₁,hz₂]
    exact mul_le_mul_of_nonneg_right (poolCoef_norm I R p z) (by positivity)
  have hA : A*3^r ≤ 3^u := by
    have hx : (2:ℝ)^((2*n+2*r)/j)*3^(r+D) ≤ 3^u*T := by exact_mod_cast hsize
    have ht' : 0 < (T:ℝ) := by positivity
    unfold A B
    rw [show (2:ℝ)^((2*n+2*r)/j)*((T:ℝ)⁻¹*3^D)*3^r =
        ((2:ℝ)^((2*n+2*r)/j)*3^(r+D)) / T by rw [pow_add,div_eq_mul_inv]; ring]
    exact (div_le_iff₀ ht').mpr hx
  have hB : B*3^r ≤ 3^u := by
    refine le_trans ?_ hA
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) (by positivity)
  refine ⟨I,I.biUnion R,poolCoef I R,A,B,hi,hmon,hI,
    fun p hp z _ hz => (hs' p hp z hz).1,hw,poolCoef_sum I R ht.ne',hA,hb,hB,?_⟩
  intro χ hχ
  rw [poolCoef_expand I R (fun p z => dualRemainder p M L a b z χ),
    norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hu χ hχ) (by positivity)

end Chowla02
