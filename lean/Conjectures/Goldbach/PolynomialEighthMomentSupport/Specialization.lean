import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Congruences

-- CSpecial
section
/-! Specialization and separation for reductions at large primes. -/
namespace CE
noncomputable section
open Filter Algebra Subalgebra
open scoped Classical

abbrev Qbar := AlgebraicClosure ℚ

variable {H : Type} [Field H] [CharZero H] [Algebra ℚ H]

theorem toQbar (D : Type) [CommRing D] [Nontrivial D] [Algebra ℚ D] [Algebra.FiniteType ℚ D] :
    Nonempty (D →ₐ[ℚ] Qbar) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal D
  let := Ideal.Quotient.field m
  let : Module.Finite ℚ (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (D ⧸ m)
  let π := (IsAlgClosed.lift : (D ⧸ m) →ₐ[ℚ] Qbar).comp (Ideal.Quotient.mkₐ ℚ m)
  exact ⟨π⟩

omit [CharZero H] in
theorem specialize (A : Subalgebra ℤ H) (hA : A.FG) (x : H) (hx : x ≠ 0) :
    ∃ (D : Subalgebra ℚ H) (_ : A ≤ D.restrictScalars ℤ) (h : x ∈ D) (φ : D →ₐ[ℚ] Qbar), φ ⟨x,h⟩ ≠ 0 := by
  obtain ⟨s,hs⟩ := hA
  let D := Algebra.adjoin ℚ ((insert x (insert x⁻¹ s) : Finset H) : Set H)
  have ha : A ≤ D.restrictScalars ℤ := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro y hy
    exact Algebra.subset_adjoin (R := ℚ) (s := ((insert x (insert x⁻¹ s) : Finset H) : Set H))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))
  have h : x ∈ D := subset_adjoin (Finset.mem_insert_self _ _)
  have hu : IsUnit (⟨x,h⟩ : D) := by
    have hinv : x⁻¹ ∈ D := subset_adjoin (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    apply IsUnit.of_mul_eq_one (⟨_, hinv⟩ : D)
    exact Subtype.ext (mul_inv_cancel₀ hx)
  have hD : D.FG := Subalgebra.fg_adjoin_finset _
  let : Algebra.FiniteType ℚ D := D.fg_iff_finiteType.mp hD
  obtain ⟨π⟩ := toQbar D
  exact ⟨D,ha,h,π,(hu.map π).ne_zero⟩

theorem denom (A : Subalgebra ℤ Qbar) (hA : A.FG) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ x ∈ A, ∃ n : ℕ, IsIntegral ℤ ((m:Qbar)^n * x) := by
  obtain ⟨s,rfl⟩ := hA
  let : Algebra.IsAlgebraic ℤ Qbar := ⟨fun x =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  obtain ⟨m,hm,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ s
  refine ⟨m,hm,fun x hx => ?_⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨1,by simpa only [pow_one,zsmul_eq_mul] using h x hx⟩
  | algebraMap x => exact ⟨0,by rw [pow_zero,one_mul]; exact isIntegral_algebraMap⟩
  | add x y _ _ ih jh =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := jh
    refine ⟨i+j,?_⟩
    rw [pow_add, mul_add, mul_assoc, mul_assoc, mul_left_comm ((m:Qbar)^i) _ x]
    exact (((isIntegral_intCast m).pow j).mul hi).add (((isIntegral_intCast m).pow i).mul hj)
  | mul x y _ _ ih jh =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := jh
    refine ⟨i+j,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact hi.mul hj

theorem large_nonunit (A : Subalgebra ℤ Qbar) (hA : A.FG) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ¬ IsUnit (p:A) := by
  obtain ⟨m,hm,h⟩ := denom A hA
  filter_upwards [eventually_gt_atTop m.natAbs] with p hbig hp hu
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨n,hn⟩ := h _ y.property
  have hpy : (p:Qbar) * (y:Qbar) = 1 := congrArg Subtype.val hy
  have he : ((((m:ℚ)^n / (p:ℚ) : ℚ)) : Qbar) = (m:Qbar)^n * y := by
    push_cast
    rw [div_eq_mul_inv, ← inv_eq_of_mul_eq_one_right hpy]
  rw [← he,isIntegral_ratCast_iff] at hn
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn
  have hz' : (z:ℚ) * p = (m:ℚ)^n := (eq_div_iff (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hz
  have hd : (p:ℤ) ∣ m^n := ⟨z, by rw [mul_comm]; exact_mod_cast hz'.symm⟩
  have hd' := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  have hl : p ∣ m.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr hd')
  exact hbig.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hl)

theorem large_dvd (A : Subalgebra ℤ Qbar) (hA : A.FG) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ m : ℤ, (p:A) ∣ (m:A) → (p:ℤ) ∣ m := by
  filter_upwards [large_nonunit A hA] with p h hp m hd
  let I : Ideal A := Ideal.span {(p:A)}
  have hI : I ≠ ⊤ := by
    exact fun e => h hp (Ideal.span_singleton_eq_top.mp e)
  let : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  apply (CharP.intCast_eq_zero_iff (A ⧸ I) p m).mp
  rw [← map_intCast (Ideal.Quotient.mk I)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)

end
end CE

end

-- CSpan
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]

/-- A nonzero invariant system of homogeneous linear relations over the
algebraic closure contains a nonzero rational relation. -/
theorem relation_descent {A : Type} [CommRing A] (e : I → A)
    (c : I → Qbar) (hc : c ≠ 0)
    (he : ∀ φ : A →+* Qbar, ∑ i, c i * φ (e i) = 0) :
    ∃ q : I → ℚ, q ≠ 0 ∧ ∀ φ : A →+* Qbar, ∑ i, algebraMap ℚ Qbar (q i) * φ (e i) = 0 := by
  let S (b : I → Qbar) := Finset.univ.filter fun i => b i ≠ 0
  have ex : ∃ n, ∃ b : I → Qbar, b ≠ 0 ∧ (∀ φ : A →+* Qbar,
      ∑ i, b i * φ (e i) = 0) ∧ (S b).card = n :=
    ⟨_,c,hc,he,rfl⟩
  obtain ⟨b,hb,hφ,hs⟩ := Nat.find_spec ex
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  let t (i) := b i / b j
  have hj' : t j = 1 := div_self hj
  have ht (φ : A →+* Qbar) : ∑ i, t i * φ (e i) = 0 := by
    simp only [t,div_mul_eq_mul_div,← Finset.sum_div,hφ,zero_div]
  have hinv (σ : Qbar ≃ₐ[ℚ] Qbar) : (fun i => σ (t i) - t i) = 0 := by
    by_contra hn
    let f := fun i => σ (t i) - t i
    have hsub : S f ⊆ S b := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h
      exact (Finset.mem_filter.mp hi).2 (by simp [f,t,h])
    have hsmall : (S f).card < (S b).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,by simp [S,f,hj']⟩)
    have hf (φ : A →+* Qbar) : ∑ i, f i * φ (e i) = 0 := by
      have h := congrArg σ (ht (σ.symm.toRingEquiv.toRingHom.comp φ))
      simp only [map_sum,map_mul,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
        map_zero] at h
      simpa [f,sub_mul,Finset.sum_sub_distrib,ht] using h
    exact hsmall.not_ge (hs.trans_le (Nat.find_min' ex ⟨f,hn,hf,rfl⟩))
  have hr (i : I) : ∃ q : ℚ, algebraMap ℚ Qbar q = t i :=
    IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (k := ℚ) (t i)).mpr
      (fun σ => sub_eq_zero.mp (congrFun (hinv σ) i)))
  choose q hq using hr
  refine ⟨q, ?_, by simpa only [hq] using ht⟩
  intro h
  have h0 := hq j
  simp [h,hj'] at h0

theorem specialize_span {H : Type} [Field H] [Algebra ℚ H] (A : Subalgebra ℤ H) (hA : A.FG)
    (e : I → A) (hi : LinearIndependent ℚ (fun i => (e i : H))) :
    Submodule.span Qbar (Set.range (fun φ : A →+* Qbar => fun i => φ (e i))) = ⊤ := by
  classical
  by_contra ht
  obtain ⟨f,hf,hs⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ht)
  let c : I → Qbar := fun i => f (Pi.single i 1)
  have he (x : I → Qbar) : f x = ∑ i, c i * x i := by
    have h : x = ∑ i, x i • (Pi.single i 1 : I → Qbar) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [h]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm])
  have hc : c ≠ 0 := by
    intro h
    exact hf (LinearMap.ext fun x => by simp [he,h])
  obtain ⟨q,hq,hh⟩ := relation_descent e c hc (by
    intro φ
    rw [← he (fun i => φ (e i))]
    exact hs (Submodule.subset_span (Set.mem_range_self φ)))
  have hne : ∑ i, q i • (e i:H) ≠ 0 := fun hz => hq (funext (Fintype.linearIndependent_iff.mp hi q hz))
  obtain ⟨D,hD,hy,ψ,hψ⟩ := specialize A hA _ hne
  let ι : A →+* D := (Subalgebra.inclusion hD).toRingHom
  apply hψ
  have h : (⟨_,hy⟩ : D) = ∑ i, q i • ι (e i) := by
    apply (show Function.Injective D.val from fun _ _ h => Subtype.ext h)
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [h,map_sum]
  simp only [Algebra.smul_def,map_mul,AlgHom.commutes]
  exact hh (ψ.toRingHom.comp ι)
end
end CE

end

-- CFrob
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {R H I : Type} [CommRing R] [Field H] [Algebra ℚ H] [Fintype I]
variable {P : ℕ → ℕ}

/-- Working modulo an ordinary prime in an arbitrary ring. -/
theorem prime_test {p : ℕ} (hp : p.Prime) (x : R)
    (h : ∀ (K : Type) [CommRing K] [Nontrivial K] [CharP K p]
      (u : R →+* K), u x = 0) : (p:R) ∣ x := by
  rw [← Ideal.mem_span_singleton]
  let J : Ideal R := Ideal.span {(p:R)}
  by_cases he : J = ⊤
  · change x ∈ J
    rw [he]; trivial
  let : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr he
  let : CharP (R ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk J)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h _ (Ideal.Quotient.mk J))

theorem freshman_pow_add (hp : ∀ n, (P n).Prime) {x y : ℕ → R} (hx : Bounded x) (hy : Bounded y) :
    Cong P (fun n => (x n+y n)^P n) (fun n => x n^P n + y n^P n) := by
  obtain ⟨A,ha,h⟩ := hx
  obtain ⟨B,hb,k⟩ := hy
  let D := A ⊔ B
  refine ⟨D,ha.sup hb,?_⟩
  filter_upwards [h,k] with n hx hy
  let a : D := ⟨x n,(show A ≤ D from le_sup_left) hx⟩
  let b : D := ⟨y n,(show B ≤ D from le_sup_right) hy⟩
  have hd : (P n:D) ∣ (a+b)^P n - (a^P n + b^P n) := by
    apply prime_test (hp n)
    intro K _ _ _ u
    let : Fact (P n).Prime := ⟨hp n⟩
    simp only [map_sub,map_pow,map_add,add_pow_char,sub_self]
  obtain ⟨c,hc⟩ := hd
  refine ⟨c,c.2,?_⟩
  simpa [a,b] using congrArg D.val hc

theorem frob_separate (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (e : I → H) (hi : LinearIndependent ℚ e) (c : ℕ → I → ℤ)
    (h : Vanish P (fun n => ∑ i, (c n i:H) * (e i)^(P n))) :
    ∀ᶠ n in atTop, ∀ i, (P n:ℤ) ∣ c n i := by
  obtain ⟨A,ha,h⟩ := h
  let D := A ⊔ Algebra.adjoin ℤ (↑(Finset.univ.image e) : Set H)
  have hd : D.FG := ha.sup (Subalgebra.fg_adjoin_finset _)
  let e' : I → D := fun i => ⟨e i, (show Algebra.adjoin ℤ _ ≤ D from le_sup_right)
    (Algebra.subset_adjoin (Finset.mem_image_of_mem e (Finset.mem_univ i)))⟩
  have hs := specialize_span D hd e' hi
  let W := fun w : I → Qbar => Vanish P (fun n => ∑ i, (c n i:Qbar) * w i ^ P n)
  have hw (w : I → Qbar) : W w := by
    have hh : w ∈ Submodule.span Qbar (Set.range (fun φ : D →+* Qbar => fun i => φ (e' i))) := by
      rw [hs]; trivial
    induction hh using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨φ,rfl⟩ := hu
      let : Algebra.FiniteType ℤ D := D.fg_iff_finiteType.mp hd
      refine ⟨_,Subalgebra.FG.map φ.toIntAlgHom (Algebra.FiniteType.out (R := ℤ)),?_⟩
      filter_upwards [h] with n hn
      obtain ⟨y,hy,hye⟩ := hn
      let y' : D := ⟨y,(show A ≤ D from le_sup_left) hy⟩
      have he : ∑ i, (c n i:D) * (e' i)^P n = (P n:D) * y' := by
        apply Subtype.ext
        simpa [e',y'] using hye
      refine ⟨φ y', ⟨y',by trivial,rfl⟩,?_⟩
      simpa only [map_sum,map_pow,map_mul,map_intCast,map_natCast] using congrArg φ he
    | zero =>
      apply Vanish.of_eq_zero
      exact Eventually.of_forall fun n => by simp [(hp n).ne_zero]
    | add u v _ _ hu hv =>
      apply Cong.vanish _ (Vanish.add hu hv)
      unfold Cong
      simp only [Pi.add_apply,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Vanish.sum _ (fun i n => (c n i:Qbar) * (u i+v i)^P n -
        ((c n i:Qbar)*u i^P n + (c n i:Qbar)*v i^P n)) (fun i _ => ?_)
      have hq := Vanish.mul (freshman_pow_add hp (Bounded.const (u i)) (Bounded.const (v i)))
        (Bounded.int (fun n => c n i))
      simpa only [sub_mul,add_mul, mul_comm] using hq
    | smul a u _ hu =>
      have hq := Vanish.mul hu ((Bounded.const a).pow P)
      simpa only [W,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,
        mul_comm] using hq
  rw [eventually_all]
  intro i
  have hi' : Vanish P (fun n => (c n i:Qbar)) := by
    have hq := hw (Pi.single i 1)
    unfold W at hq
    have he : (fun n => ∑ j, (c n j:Qbar) * ((Pi.single i (1:Qbar) : I → Qbar) j)^P n) =
        fun n => (c n i:Qbar) := by
      funext n
      simp [Pi.single_apply,ite_pow,(hp n).ne_zero]
    rwa [he] at hq
  obtain ⟨B,hb,hq⟩ := hi'
  filter_upwards [ht.eventually (large_dvd B hb),hq] with n hl hn
  apply hl (hp n)
  obtain ⟨y,hy,he⟩ := hn
  refine ⟨⟨y,hy⟩,?_⟩
  apply Subtype.ext
  change B.val (c n i:B) = B.val ((P n:B) * ⟨y,hy⟩)
  rw [map_intCast,map_mul,map_natCast]
  exact he

end
end CE

end

-- CResidue
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {H K I : Type} [Field H] [Algebra ℚ H] [Field K] [Algebra ℚ K] [Fintype I]
variable {v : AbsoluteValue H ℝ} {P : ℕ → ℕ}

def Small (P : ℕ → ℕ) (v : AbsoluteValue H ℝ) (x : ℕ → H) : Prop :=
  ∃ (A : Subalgebra ℤ H) (z : ℕ → H), A.FG ∧ (∀ y ∈ A, v y ≤ 1) ∧
    (∀ᶠ n in atTop, z n ∈ A ∧ v (z n) < 1) ∧ Cong P x z

theorem residue (hv : IsNonarchimedean v)
    (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1) :
    ∃ O : Subalgebra ℚ H, (∀ y, y ∈ O ↔ v y ≤ 1) ∧
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (π : O →ₐ[ℚ] K),
        ∀ x, π x = 0 ↔ v (x:H) < 1 := by
  let O : Subalgebra ℚ H := {
    carrier := {x | v x ≤ 1}, add_mem' := fun {x y} hx hy => (hv x y).trans (max_le hx hy)
    algebraMap_mem' := fun a => by
      by_cases ha : a = 0
      · change v _ ≤ 1; simp [ha]
      exact (hQ a ha).le
    mul_mem' := fun {x y} hx hy => show v (x*y) ≤ 1 by
      rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg y) hx).trans hy }
  let J : Ideal O := {
    carrier := {x | v (x:H) < 1}, add_mem' := fun {x y} hx hy => (hv (x:H) (y:H)).trans_lt (max_lt hx hy)
    zero_mem' := show v ((0:O):H) < 1 by simp
    smul_mem' := fun a b hb => show v ((a:H) * (b:H)) < 1 by
      rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) a.2).trans_lt hb }
  obtain ⟨M,hM,hJM⟩ := J.exists_le_maximal (by
    intro h
    have h1 : (1:O) ∈ J := by rw [h]; trivial
    change v ((1:O):H) < 1 at h1
    simp at h1)
  let := Ideal.Quotient.field M
  refine ⟨O,fun _ => Iff.rfl,O ⧸ M,inferInstance,inferInstance,
    Ideal.Quotient.mkₐ ℚ M,fun x => ?_⟩
  rw [Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun hx => ?_,fun hx => hJM hx⟩
  by_contra! hn
  let z : O := ⟨(x:H)⁻¹,show v (x:H)⁻¹ ≤ 1 by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hn⟩
  have hne : (x:H) ≠ 0 := by intro h; simp [h] at hn; exact one_pos.not_ge hn
  have he : z * x = 1 := Subtype.ext (inv_mul_cancel₀ hne)
  have h1 := M.mul_mem_left z hx
  rw [he] at h1
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)

theorem inv_integral (O : Subalgebra ℚ H) (hO : ∀ y, y ∈ O ↔ v y ≤ 1) :
    ∀ y : H, y ∉ O → y⁻¹ ∈ O := by
  intro y hy
  rw [hO] at hy ⊢
  rw [map_inv₀]
  exact inv_le_one_of_one_le₀ (le_of_not_ge hy)

theorem small_reduce (O : Subalgebra ℚ H) (hO : ∀ y, y ∈ O ↔ v y ≤ 1)
    (π : O →ₐ[ℚ] K) (hπ : ∀ x, π x = 0 ↔ v (x:H) < 1)
    (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (a : I → O) (c : ℕ → I → ℤ)
    (h : Small P v (fun n => ∑ i, (c n i:H) * (a i:H)^P n)) :
    Vanish P (fun n => ∑ i, (c n i:K) * (π (a i))^P n) := by
  obtain ⟨A,z,ha,hao,hz,h⟩ := h
  let e := fun i => (a i:H)
  let B := A ⊔ Algebra.adjoin ℤ (↑(Finset.univ.image e) : Set H)
  have hb : B.FG := ha.sup (Subalgebra.fg_adjoin_finset _)
  have hAB : A ≤ B := le_sup_left
  have hbo : B ≤ O.restrictScalars ℤ := by
    refine sup_le (fun x hx => (hO x).mpr (hao x hx)) (Algebra.adjoin_le ?_)
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (a i).2
  have he (i : I) : (a i:H) ∈ B :=
    (show Algebra.adjoin ℤ _ ≤ B from le_sup_right)
      (Algebra.subset_adjoin (Finset.mem_image_of_mem e (Finset.mem_univ i)))
  obtain ⟨D,hd,hdo,_,hh⟩ := descend O (inv_integral O hO) hp ht _ h B hb hbo (by
    filter_upwards [hz] with n hn
    exact B.sub_mem (B.sum_mem fun i _ => B.mul_mem (B.intCast_mem _) (B.pow_mem (he i) _))
      (hAB hn.1))
  let : Algebra.FiniteType ℤ D := D.fg_iff_finiteType.mp hd
  let φ := π.toRingHom.comp (Subalgebra.inclusion hdo).toRingHom
  refine ⟨_,Subalgebra.FG.map φ.toIntAlgHom (Algebra.FiniteType.out (R := ℤ)),?_⟩
  filter_upwards [hz,hh] with n hn hnn
  obtain ⟨y,hy,heq⟩ := hnn
  let y' : O := ⟨y,hdo hy⟩
  let z' : O := ⟨z n,hbo (hAB hn.1)⟩
  have hh' : ∑ i, (c n i:O) * a i^P n - z' = (P n:O) * y' := by
    apply Subtype.ext
    simpa [y',z'] using heq
  refine ⟨π y',⟨(⟨y,hy⟩ : D),by trivial,rfl⟩,?_⟩
  simpa only [map_sub,map_sum,map_mul,map_pow,map_natCast,map_intCast,
    (hπ z').mpr hn.2,sub_zero] using congrArg π hh'

end
end CE

end

-- CPolar
section
namespace CE
open Filter
noncomputable section
open scoped Classical nonZeroDivisors
variable {H I J : Type} [Field H] [Algebra ℚ H] [Fintype I] [Fintype J]
variable {P : ℕ → ℕ}

theorem integer_basis (e : I → H) :
    ∃ (J : Type) (_ : Fintype J) (b : J → H), LinearIndependent ℚ b ∧
      ∃ a : I → J → ℤ, ∀ i, e i = ∑ j, (a i j : H) * b j := by
  let S := Submodule.span ℤ (Set.range e)
  let : Module.Finite ℤ S := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range e))
  let : CharZero H := ⟨fun _ _ h => Nat.cast_injective (R := ℚ)
    ((algebraMap ℚ H).injective (by simpa using h))⟩
  let B := Module.finBasis ℤ S
  let f : I → S := fun i => ⟨e i,Submodule.subset_span (Set.mem_range_self _)⟩
  have hl := B.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  refine ⟨_,inferInstance,S.subtype ∘ B,hl.localization ℚ ℤ⁰,fun i j => B.repr (f i) j,fun i => ?_⟩
  have h := congrArg S.subtype (B.sum_repr (f i))
  simpa only [Function.comp_apply,map_sum,map_smul,zsmul_eq_mul,Submodule.subtype_apply,f] using h.symm

omit [Algebra ℚ H] [Fintype J] in
theorem pow_sum (hp : ∀ n, (P n).Prime) (s : Finset J) (x : J → H) :
    Cong P (fun n => (∑ j ∈ s, x j) ^ P n) (fun n => ∑ j ∈ s, x j ^ P n) := by
  induction s using Finset.induction_on with
  | empty =>
    apply Vanish.of_eq_zero
    exact Eventually.of_forall fun n => by simp [(hp n).ne_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply (freshman_pow_add hp (Bounded.const (x a)) (Bounded.const (∑ j ∈ s, x j))).trans
    simpa only [Cong,add_sub_add_left_eq_sub] using ih

theorem polar (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (e : I → H) (k : I) (hk : e k ≠ 0) :
    ∃ a : I → ℤ, a k ≠ 0 ∧ ∀ c : ℕ → I → ℤ,
      Vanish P (fun n => ∑ i, (c n i:H) * e i ^ P n) →
      ∀ᶠ n in atTop, (P n : ℤ) ∣ (∑ i, c n i * a i ^ P n) := by
  obtain ⟨J,_,b,hi,A,hA⟩ := integer_basis e
  obtain ⟨j,hj⟩ : ∃ j, A k j ≠ 0 := by
    by_contra! h
    exact hk (by simp [hA,h])
  refine ⟨fun i => A i j,hj,?_⟩
  intro c hc
  let d (n : ℕ) (j : J) := ∑ i, c n i * A i j ^ P n
  have hd : Vanish P (fun n => ∑ j, (d n j:H) * b j ^ P n) := by
    have hs : Cong P (fun n => ∑ i, (c n i:H) * e i ^ P n)
        (fun n => ∑ j, (d n j:H) * b j ^ P n) := by
      have hu := Vanish.sum Finset.univ (fun i n =>
        ((∑ j, (A i j:H)*b j) ^ P n - ∑ j, ((A i j:H)*b j)^P n) * (c n i:H))
        (fun i _ => Vanish.mul (pow_sum hp _ (fun j => (A i j:H)*b j))
          (Bounded.int (fun n => c n i)))
      unfold Cong
      convert hu using 1
      funext n
      simp only [d,hA,Int.cast_sum,Int.cast_mul,Int.cast_pow,mul_pow,Finset.sum_mul,
        sub_mul,Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    exact hs.symm.vanish hc
  exact (frob_separate hp ht b hi d hd).mono fun _ h => h j

def form (P : ℕ → ℕ) (e : I → H) (c : ℕ → I → ℤ) : ℕ → H :=
  fun n => ∑ i, (c n i:H) * (e i)^P n

omit [Algebra ℚ H] in
theorem pivot_cong (hp : ∀ n, (P n).Prime)
    (e : I → H) (a : I → ℤ) (c : ℕ → I → ℤ) (d : H)
    (h : ∀ᶠ n in atTop, (P n : ℤ) ∣ (∑ i, c n i * a i ^ P n)) :
    Cong P (form P e c) (form P (fun i => e i - a i*d) c) := by
  let w := fun i => e i - (a i:H)*d
  have ha := Vanish.sum Finset.univ (fun i n =>
    ((w i + (a i:H)*d)^P n - (w i^P n + ((a i:H)*d)^P n)) * (c n i:H))
    (fun i _ => Vanish.mul (freshman_pow_add hp (Bounded.const (w i)) (Bounded.const ((a i:H)*d)))
      (Bounded.int (fun n => c n i)))
  have hh : Vanish P (fun n => ((∑ i, c n i * a i ^ P n : ℤ):H)) := by
    refine ⟨⊥,Subalgebra.fg_bot,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨b,hb⟩ := hn
    exact ⟨(b:H),Subalgebra.intCast_mem _ _,by rw [hb,Int.cast_mul,Int.cast_natCast]⟩
  have hb := ha.add (hh.mul ((Bounded.const d).pow P))
  unfold Cong form
  convert hb using 1
  funext n
  simp only [w,sub_add_cancel, Int.cast_sum,Int.cast_mul,Int.cast_pow,mul_pow,
    Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end
end CE

end

-- CLift
section
namespace CE
open Filter
noncomputable section
open scoped Classical
variable {H I : Type} [Field H] [Algebra ℚ H] [Fintype I]
variable {P : ℕ → ℕ} {v : AbsoluteValue H ℝ}

omit [Algebra ℚ H] in
theorem Small.congr {y z : ℕ → H} (h : Small P v y) (hc : Cong P z y) :
    Small P v z := by
  obtain ⟨D,g,hd,hdv,hg,h⟩ := h
  exact ⟨D,g,hd,hdv,hg,hc.trans h⟩

omit [Algebra ℚ H] in
theorem Small.change {y z : ℕ → H} {x : H}
    (h : Small P v (fun n => y n * (x⁻¹)^P n)) (hc : Cong P z y) :
    Small P v (fun n => z n * (x⁻¹)^P n) := by
  apply h.congr
  simpa only [Cong,sub_mul] using (Vanish.mul hc ((Bounded.const x⁻¹).pow P))

theorem pivot (hv : IsNonarchimedean v) (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop) (e : I → H)
    (k : I) (hk : e k ≠ 0) (hmax : ∀ i, v (e i) ≤ v (e k)) :
    ∃ w : I → H, w k = 0 ∧ ∀ c : ℕ → I → ℤ,
      Small P v (fun n => form P e c n * (e k)⁻¹ ^ P n) → Cong P (form P e c) (form P w c) := by
  obtain ⟨O,hO,K,_,_,π,hπ⟩ := residue hv hQ
  let b : I → O := fun i => ⟨e i * (e k)⁻¹,(hO _).mpr (by
    rw [map_mul,map_inv₀,← div_eq_mul_inv]
    exact (div_le_one (v.pos hk)).mpr (hmax i))⟩
  have hk' : π (b k) ≠ 0 := by
    rw [show b k = 1 from Subtype.ext (mul_inv_cancel₀ hk),map_one]
    exact one_ne_zero
  obtain ⟨a,ha,h⟩ := polar hp ht (fun i => π (b i)) k hk'
  let d : H := e k / (a k:H)
  have hz : (a k:H) ≠ 0 := by
    have hh := (map_ne_zero_iff (algebraMap ℚ H) (algebraMap ℚ H).injective).mpr
      (show (a k:ℚ) ≠ 0 by exact_mod_cast ha)
    simpa using hh
  refine ⟨fun i => e i - a i*d,sub_eq_zero.mpr (mul_div_cancel₀ _ hz).symm,fun c hsm => ?_⟩
  apply pivot_cong hp
  apply h
  apply small_reduce O hO π hπ hp ht b
  simpa only [form,b,Finset.sum_mul,mul_pow,mul_assoc] using hsm

omit [Algebra ℚ H] in
theorem form_delete (hp : ∀ n, (P n).Prime) (e : I → H) (k : I) (hk : e k = 0)
    (c : ℕ → I → ℤ) :
    form P e c = form P (fun i : {i // i ≠ k} => e i) (fun n i => c n i) := by
  funext n
  unfold form
  have h := Finset.sum_subtype (F := inferInstanceAs (Fintype {i // i ≠ k})) (p := fun i => i ≠ k) (Finset.univ.erase k)
    (fun i => by simp) (fun i => (c n i:H) * (e i)^P n)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ k),hk,zero_pow (hp n).ne_zero,mul_zero,sub_zero] at h
  exact h

/-- Failure of every characteristic-zero candidate produces a finite list of tests
that already rule out every Frobenius combination in the fixed family. -/
theorem finite_obstruction (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (bad : AbsoluteValue H ℝ → H → Prop)
    (hgood : ∀ v x, bad v x → IsNonarchimedean v ∧
      (∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1))
    (hmono : ∀ v x y, bad v x → v x ≤ v y → bad v y)
    (hbad : ∀ x, x ≠ 0 → ∃ v, bad v x) (e : I → H) :
    ∃ s : Finset (AbsoluteValue H ℝ × H), (∀ r ∈ s, r.2 ≠ 0 ∧ bad r.1 r.2) ∧
      ∀ c : ℕ → I → ℤ, (∀ r ∈ s, Small P r.1 (fun n => form P e c n * r.2⁻¹ ^ P n)) →
        Vanish P (form P e c) := by
  generalize hcard : Fintype.card I = d
  induction d using Nat.strong_induction_on generalizing I with
  | ind d ih =>
    by_cases hz : ∀ i, e i = 0
    · refine ⟨∅,by simp,fun c _ => Vanish.of_eq_zero (Eventually.of_forall ?_)⟩
      exact fun n => by simp [form,hz,(hp n).ne_zero]
    push Not at hz
    obtain ⟨j,hj⟩ := hz
    obtain ⟨v,hv⟩ := hbad _ hj
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => v (e i))
      ⟨j,Finset.mem_univ _⟩
    have hu := hk j (Finset.mem_univ _)
    have hk0 : e k ≠ 0 := by
      intro h
      exact (v.pos hj).not_ge (by simpa [h] using hu)
    obtain ⟨hn,hQ⟩ := hgood _ _ hv
    obtain ⟨w,hw,hw'⟩ := pivot hn hQ hp ht e k hk0 fun i => hk i (Finset.mem_univ _)
    let J := {i // i ≠ k}
    have hjd : Fintype.card J < d := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (p := fun i => i ≠ k) (x := k) (not_not.mpr rfl)
    obtain ⟨s,hs,hc⟩ := ih _ hjd (I := J) (fun i => w i) rfl
    refine ⟨insert (v,e k) s,?_,fun c hsm => ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact ⟨hk0,hmono _ _ _ hv hu⟩
      exact hs _ hr
    have he := hw' c (hsm _ (Finset.mem_insert_self _ _))
    rw [form_delete hp w k hw c] at he
    exact he.vanish (hc (fun n i => c n i)
      (fun r hr => (hsm r (Finset.mem_insert_of_mem hr)).change he.symm))

/-- It suffices to realize a nonzero reduction for every finite list of
forbidden pairs.  The list can be chosen before the auxiliary multiplier. -/
theorem lift_tests (hp : ∀ n, (P n).Prime) (ht : Tendsto P atTop atTop)
    (bad : AbsoluteValue H ℝ → H → Prop)
    (hgood : ∀ v x, bad v x → IsNonarchimedean v ∧
      (∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1))
    (hmono : ∀ v x y, bad v x → v x ≤ v y → bad v y)
    (e : I → H)
    (hreal : ∀ s : Finset (AbsoluteValue H ℝ × H), (∀ r ∈ s, r.2 ≠ 0 ∧ bad r.1 r.2) →
      ∃ y : ℕ → H, (¬ Vanish P y) ∧ (∃ c, Cong P y (form P e c)) ∧
        ∀ r ∈ s, Small P r.1 (fun n => y n * r.2⁻¹ ^ P n)) :
    ∃ f : H, f ≠ 0 ∧ ∀ v, ¬ bad v f := by
  by_contra! hh
  obtain ⟨s,hs,hc⟩ := finite_obstruction hp ht bad hgood hmono hh e
  obtain ⟨y,hy,⟨c,hc'⟩,h⟩ := hreal s hs
  exact hy (hc'.vanish (hc c fun r hr => (h r hr).change hc'.symm))

end
end CE

end
