import Conjectures.Oeis.A217785Goal4.Part003

section
open NumberField
open scoped nonZeroDivisors
namespace SunWindow
open SunNewton NumberField MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p n : ℕ} [Fact p.Prime]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxRecDepth 4000 in
lemma count_units (hp : p.Prime) (hp2 : 2 < p) (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (S : Set A) (hs : ∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S)
    (hz : ∀ i ∈ S, x i ∉ Q) :
    p ∣ S.ncard ∨ p ∣ S.ncard+2 := by
  let I := Q.inertia Gal(L/ℚ)
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  have ho (i : A) (hi : i ∉ orbit I b) (hi' : i ∈ S) : p ∣ (orbit I i).ncard := by
    by_cases h : 1-x i ∈ Q
    · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
      obtain ⟨r,hr',hv⟩ := root_order hp2 ha rfl (hr i) hw (hw.pos.mpr h)
      have h0 : r ≠ 0 := by rintro rfl; exact hi ((hb' i).mpr hv)
      obtain ⟨j,hj,hj'⟩ := level_orbit hp2 ha hc x hx hu he hr hr' Q
      have hij : orbit I i = orbit I j := orbit_eq_iff.mpr ((hj' i).mpr hv)
      rw [hij,hj,width,if_neg h0]
      exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
    · exact away hN x he hr i (hz i hi') h
  by_cases h : b ∈ S
  · right
    have hsub : orbit I b ⊆ S := by
      rintro _ ⟨σ,rfl⟩
      exact (hs σ.val b).mpr h
    have hd : p ∣ (S \ orbit I b).ncard := by
      apply SunDeep.count (G := I) (S \ orbit I b) _ (fun i (hi : i ∈ S \ orbit I b) => ho i hi.2 hi.1)
      intro σ i
      have h' : σ • i ∈ orbit I b ↔ i ∈ orbit I b := by
        rw [← orbit_eq_iff,orbit_smul,orbit_eq_iff]
      simp only [Set.mem_sdiff,h',show σ • i ∈ S ↔ i ∈ S from hs σ.val i]
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub,hb,show width p 0 = p-2 from rfl,
      (add_assoc),Nat.sub_add_cancel (by omega : 2 ≤ p)]
    exact dvd_add hd (dvd_refl _)
  · left
    apply SunDeep.count (G := I) S (fun σ i => hs σ.val i)
    intro i hi
    apply ho i _ hi
    rintro ⟨σ,rfl⟩
    exact h ((hs σ.val b).mp hi)
end SunWindow
namespace SunWindow
open SunNewton NumberField MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p n : ℕ} [Fact p.Prime]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxRecDepth 4000 in
lemma count_all (hp : p.Prime) (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (S : Set A) (hs : ∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S)
    (hz : ∀ i ∈ S, x i ∉ Q) :
    p ∣ S.ncard ∨ p ∣ S.ncard+2 := by
  by_cases h : 2 < p
  · exact count_units hp h hN Q hc x hx hu he hr S hs hz
  have hp2 := hp.two_le
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  have hrm : 0 < Q.ramificationIdx ℤ :=
    (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  left
  apply SunDeep.count (G := Q.inertia Gal(L/ℚ)) S (fun σ i => hs σ.val i)
  intro i hi
  by_cases hv : 1-x i ∈ Q
  · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    have hd := hw.pos.mpr hv
    obtain ⟨r,_,hr'⟩ := SunBinary.root_order ha' hrm hp2 ha rfl (hr i) hw hd
    have ho := orbit_order p Q (fun i => 1-x i) (by
      intro σ j;rw [he,smul_sub,smul_one]) i hw
    rw [← hr'] at ho
    apply dvd_trans _ (Nat.dvd_of_mul_dvd_mul_right hd ho)
    by_cases h0 : r = 0
    · rw [width,if_pos h0,Nat.sub_eq_zero_of_le (by omega)]
      exact dvd_zero _
    rw [width,if_neg h0]
    exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
  · exact away hN x he hr i (hz i hi) hv
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof MulAction NumberField
open scoped Classical
open SunBasic

set_option maxRecDepth 4000 in
theorem residue {n p : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (hp : p.Prime) (hN : p ∣ n+1 ∨ p ∣ n+2) (hl : ¬ p ∣ a.leadingCoeff.natAbs) :
    p ∣ a.natDegree ∨ p ∣ a.natDegree+2 := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let A := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,hxi,he,hr,ho⟩ := reciprocal_identified n
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨S,hcard,hroot,hstab⟩ := divisor_set hs (Polynomial.map_dvd _ ha)
  rw [natDegree_map_eq_of_injective Int.cast_injective] at hcard
  have hn (i : A) : i.val ≠ 0 := by
    intro h
    have ht := (mem_rootSet.mp i.prop).2
    rw [h,SunTame.series_values n |>.1] at ht
    exact one_ne_zero ht
  have hz (i : A) (hi : i ∈ S) : x i ∉ Q :=
    misses a hl i.val (hn i) (hroot i hi) (x i) (hxi i)
  have ht := count_all hp hN Q hc x hx hne he hr (↑S : Set A) hstab hz
  rwa [Set.ncard_coe_finset,hcard] at ht
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof
variable {n A B d e : ℕ}
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof
variable {n A B d e : ℕ}
end SunWindow
namespace SunTower
open NumberField SunNewton MulAction
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxRecDepth 4000 in
lemma lift_residue (Q : Ideal (𝓞 L)) [Q.IsMaximal] (x : 𝓞 L) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ x-c ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let q := Q.under (𝓞 M)
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field _
  have htop : Q.inertia Gal(L/M) = ⊤ := by
    let e := IntermediateField.subgroupEquivAlgEquiv I
    apply top_unique
    intro g _
    obtain ⟨σ,rfl⟩ := e.surjective g
    intro y
    exact σ.prop y
  have hs : stabilizer Gal(L/M) Q = ⊤ := top_unique
    (htop ▸ (Ideal.inertia_le_stabilizer (M := Gal(L/M)) Q))
  have hc := Ideal.card_stabilizer_eq_card_inertia_mul_finrank q Q (G := Gal(L/M))
  rw [htop,hs,Subgroup.card_top] at hc
  have he : Q.inertiaDeg (𝓞 M) = 1 :=
    (mul_eq_left₀ (Nat.card_pos (α := Gal(L/M))).ne').mp hc.symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal q Q] at he
  obtain ⟨y,hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).2 (Ideal.Quotient.mk Q x)
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨algebraMap (𝓞 M) (𝓞 L) z,?_,Ideal.Quotient.eq.mp hy.symm⟩
  intro σ
  exact Subtype.ext ((IntermediateField.mem_fixedField_iff I _).mp z.val.prop σ.val σ.prop)
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxRecDepth 4000 in
lemma fixed_dvd (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {b : 𝓞 L}
    (hb : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • b = b) (hd : Exact Q b d) :
    Q.ramificationIdx ℤ ∣ d := by
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  have h : (b : L) ∈ M := by
    apply (IntermediateField.mem_fixedField_iff I _).mpr
    intro σ hσ
    exact congrArg (fun y : 𝓞 L => (y : L)) (hb ⟨σ,hσ⟩)
  let m : M := ⟨b,h⟩
  have hm : IsIntegral ℤ m :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := M) (B := L)).mp b.prop
  exact order_fixed p Q ⟨m,hm⟩ d hd

include p in
set_option maxRecDepth 4000 in
lemma sub_order {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {C : A} {z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) C).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • z = z)
    (hd : Exact Q z d) : w ∣ d := by
  let I := Q.inertia Gal(L/ℚ)
  let B := orbit I C
  choose g hg using (show ∀ x : B, ∃ σ : I, σ • C = x.val from fun x => x.prop)
  let b (x : B) := (g x).val • z
  have he (σ : I) (x : B) : σ.val • b x = b (σ • x) := by
    have ht : ((g (σ • x))⁻¹ * (σ*g x)) • C = C := by
      rw [mul_smul,mul_smul,hg]
      exact inv_smul_eq_iff.mpr (hg (σ • x)).symm
    have hu := h _ ht
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_eq_iff,Subgroup.coe_mul,mul_smul] at hu
    exact hu
  let : Fintype B := Fintype.ofFinite _
  have hv : ∀ x : B, Exact Q (b x) d := fun x => exact_smul _ hd
  have hb : Exact Q (∏ x, b x) (s*d) := by
    have hcard : Fintype.card B = s := by
      rw [← Nat.card_eq_fintype_card]
      exact hsize
    rw [← hcard,← card_univ,← smul_eq_mul,← sum_const]
    exact exact_prod (over_ne p Q) b (fun _ => d) hv univ
  have hi (σ : I) : σ.val • (∏ x, b x) = ∏ x, b x := by
    rw [Finset.smul_prod']
    simp_rw [he]
    exact Equiv.prod_comp (MulAction.toPerm σ : Equiv.Perm B) b
  have hu := fixed_dvd p Q hi hb
  rw [← hidx] at hu
  exact Nat.dvd_of_mul_dvd_mul_left hs hu
end SunTower
namespace SunTower
open NumberField SunNewton MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
set_option maxRecDepth 4000 in
lemma precision {C : A} {v z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) C).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs : 0 < s)
    (hv : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • v = v)
    (hw : Exact Q v w)
    (hz : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • z = z)
    (σ : Q.inertia Gal(L/ℚ)) (h : σ.val • v - v ∈ Q^d) :
    σ.val • z - z ∈ Q^d := by
  have step (k : ℕ) (hd : d ≤ k) (r : ℕ) (hr : d ≤ k+r) (a : 𝓞 L)
      (ha : ∀ τ : Q.inertia Gal(L/ℚ), τ • C = C → τ.val • a = a)
      (hm : a ∈ Q^r) : σ.val • a - a ∈ Q^d := by
    clear hd
    induction k generalizing r a with
    | zero =>
      have hm' := Ideal.pow_le_pow_right (show r ≥ d by omega) hm
      exact (Q^d).sub_mem (SunLift.preserves σ d hm') hm'
    | succ k ih =>
      by_cases h0 : a = 0
      · simp [h0]
      have he := exact_ord Q h0
      have hl : r ≤ ord Q a := by
        by_contra! hl
        exact he.2 (Ideal.pow_le_pow_right hl hm)
      obtain ⟨j,hj⟩ := sub_order (p := p) hsize hidx hs ha he
      have ht := hw.pow (over_ne p Q) j
      rw [mul_comm,← hj] at ht
      obtain ⟨b,hb⟩ := expand ht he.1 (over_ne p Q)
      obtain ⟨c,hc,hbc⟩ := lift_residue Q b
      have hmem : a-c*v^j ∈ Q^(ord Q a+1) := by
        have hm' := Ideal.mul_mem_mul ht.1 hbc
        rw [← pow_succ] at hm'
        convert (Q^(ord Q a+1)).add_mem hb hm' using 1
        ring
      have hh := ih (ord Q a+1) (by omega) (a-c*v^j) (by
        intro τ hτ
        rw [smul_sub,smul_mul',smul_pow',ha τ hτ,hc τ,hv τ hτ]) hmem
      have hv' : (σ.val • v)^j - v^j ∈ Q^d :=
        Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) h
      rw [smul_sub,smul_mul',smul_pow',hc σ] at hh
      convert (Q^d).add_mem hh (Ideal.mul_mem_left _ c hv') using 1
      ring
  exact step d le_rfl 0 (by omega) z hz (by simp)
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Finset Polynomial
open scoped Classical Pointwise
variable {A R : Type} [Fintype A] [CommRing R]

set_option maxRecDepth 4000 in
noncomputable def onRoots (y : A → R) (S : Set A) : R[X] :=
  ∏ i ∈ S.toFinset, (X - C (y i))

set_option maxRecDepth 4000 in
lemma onRoots_eval (y : A → R) (S : Set A) (x : R) :
    (onRoots y S).eval x = ∏ i ∈ S.toFinset, (x-y i) := by
  simp [onRoots,eval_prod]

set_option maxRecDepth 4000 in
lemma onRoots_deriv (y : A → R) {S : Set A} {i : A} (hi : i ∈ S) :
    (derivative (onRoots y S)).eval (y i) = ∏ j ∈ S.toFinset.erase i, (y i-y j) := by
  rw [onRoots,derivative_prod_finset,eval_finsetSum,sum_eq_single i]
  · simp only [derivative_X_sub_C,mul_one,eval_prod,eval_sub,eval_X,eval_C]
  · intro j _ hj
    rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,Set.mem_toFinset.mpr hi⟩),zero_mul]
    simp
  · simp [hi]

set_option maxRecDepth 4000 in
lemma onRoots_map {T : Type} [CommRing T] (f : R →+* T) (y : A → R) (S : Set A) :
    (onRoots y S).map f = onRoots (f ∘ y) S := by
  simp [onRoots,Polynomial.map_prod]

set_option maxRecDepth 4000 in
lemma onRoots_reduction {Q : Ideal R} (y : A → R) {S : Set A} (h : ∀ i ∈ S, y i ∈ Q) :
    (onRoots y S).map (Ideal.Quotient.mk Q) = X^S.ncard := by
  rw [onRoots_map,onRoots,Set.ncard_eq_toFinset_card',← prod_const]
  apply prod_congr rfl
  intro i hi
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr (h i (Set.mem_toFinset.mp hi))]

set_option maxRecDepth 4000 in
lemma eval_error {Q : Ideal R} {d : ℕ} {z : R} (hz : z ∈ Q)
    (F : R[X]) (hf : ∀ k, F.coeff k ∈ Q^d) :
    F.eval z - F.coeff 0 ∈ Q^(d+1) := by
  rw [eval_eq_sum_range,← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos _)),
    pow_zero,mul_one,add_sub_cancel_left]
  apply Ideal.sum_mem
  intro i hi
  rw [pow_succ]
  exact Ideal.mul_mem_mul (hf i) (Ideal.pow_mem_of_mem _ hz i
    (Nat.pos_of_ne_zero (mem_erase.mp hi).1))
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
    [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxRecDepth 4000 in
lemma coeff_move (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (S : Set A) (σ : Q.inertia Gal(L/ℚ)) (k : ℕ) :
    (onRoots y (σ • S)).coeff k = σ.val • (onRoots y S).coeff k := by
  let f := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
  change _ = f _
  rw [← coeff_map,onRoots_map]
  apply congrArg (fun g : Polynomial (𝓞 L) => g.coeff k)
  unfold onRoots
  symm
  apply prod_bij (fun i _ => σ • i)
  · intro i hi
    exact Set.mem_toFinset.mpr (Set.smul_mem_smul_set (Set.mem_toFinset.mp hi))
  · exact fun _ _ _ _ h => MulAction.injective σ h
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Set.mem_toFinset.mp hj
    exact ⟨i,Set.mem_toFinset.mpr hi,rfl⟩
  · intro i _
    rw [he]
    rfl
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
set_option maxRecDepth 4000 in
lemma rounded {S : Set A} {z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*d = Q.ramificationIdx ℤ) (hs : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • S = S → σ.val • z = z)
    (hm : z ∈ Q) : z ∈ Q^d := by
  by_cases hz : z = 0
  · simp [hz]
  have he := exact_ord Q hz
  exact Ideal.pow_le_pow_right (Nat.le_of_dvd (he.pos.mpr hm)
    (sub_order (p := p) hsize hidx hs h he)) he.1

include p in
set_option maxRecDepth 4000 in
lemma inner {S : Set A} (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 0 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S) :
    Exact Q (∏ j ∈ S.toFinset.erase i, (y i-y j)) ((t-1)*w) := by
  let F := onRoots y S - X^t
  have hred : F.map (Ideal.Quotient.mk Q) = 0 := by
    rw [show F = onRoots y S - X^t from rfl,Polynomial.map_sub,Polynomial.map_pow,map_X,
      onRoots_reduction y (fun i hi => (hy i hi).pos.mp hw),ht,sub_self]
  have hc (k : ℕ) : F.coeff k ∈ Q^(t*w) := by
    apply rounded (p := p) hsize hidx hs
    · intro σ hσ
      unfold F
      rw [coeff_sub,smul_sub,← coeff_move y he,hσ,coeff_X_pow]
      simp only [apply_ite (fun z : 𝓞 L => σ.val • z),smul_one,smul_zero]
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← coeff_map,hred,coeff_zero]
  have hd : (derivative F).eval (y i) ∈ Q^(t*w) := by
    rw [eval_eq_sum_range]
    apply Ideal.sum_mem
    intro j _
    rw [coeff_derivative]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hc (j+1)))
  have hx : (t-1)*w+1 ≤ t*w := by
    have heq : (t-1)*w+w=t*w := by rw [← Nat.succ_mul,show (t-1).succ=t by omega]
    omega
  have h0 : (t : 𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp htp
  have hv := (unit h0).mul ((hy i hi).pow (over_ne p Q) (t-1)) (over_ne p Q)
  rw [zero_add] at hv
  have hu := hv.add_hi (Ideal.pow_le_pow_right hx hd)
  rw [← onRoots_deriv y hi]
  unfold F at hu
  rwa [map_sub,derivative_X_pow,eval_sub,eval_mul,eval_C,eval_pow,eval_X,add_sub_cancel] at hu
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxRecDepth 4000 in
lemma exact_prod_on {B R : Type} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] (h0 : P ≠ ⊥) {f : B → R} {g : B → ℕ}
    {s : Finset B} (ha : ∀ i ∈ s, Exact P (f i) (g i)) :
    Exact P (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (ha i (mem_insert_self ..)).mul (ih (fun j hj => ha j (mem_insert_of_mem hj))) h0

include p in
omit [IsGalois ℚ L] [MulAction (Q.inertia Gal(L/ℚ)) A] in
set_option maxRecDepth 4000 in
lemma constant_order {S : Set A} (ht : S.ncard = t)
    (y : A → 𝓞 L) (hy : ∀ i ∈ S, Exact Q (y i) w) :
    Exact Q ((onRoots y S).coeff 0) (t*w) := by
  rw [coeff_zero_eq_eval_zero,onRoots_eval,← ht,Set.ncard_eq_toFinset_card',
    ← smul_eq_mul,← sum_const]
  apply exact_prod_on (over_ne p Q)
  intro i hi
  have hz := hy i (Set.mem_toFinset.mp hi)
  simpa [Exact] using hz

include p in
set_option maxRecDepth 4000 in
lemma neighbor {S D : Set A} (ht : S.ncard = t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S)
    (hD : D ∈ orbit (Q.inertia Gal(L/ℚ)) S) (hni : i ∉ D) :
    ∃ d : ℕ, Exact Q ((onRoots y D).coeff 0 - (onRoots y S).coeff 0) d ∧
      Exact Q (∏ j ∈ D.toFinset, (y i-y j)) d := by
  let F := onRoots y D - onRoots y S
  have heq : F.eval (y i) = ∏ j ∈ D.toFinset, (y i-y j) := by
    unfold F
    rw [eval_sub,onRoots_eval,onRoots_eval,prod_eq_zero (Set.mem_toFinset.mpr hi) (sub_self _),sub_zero]
  have hn : F.eval (y i) ≠ 0 := by
    rw [heq]
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (hinj.ne (by rintro rfl;exact hni (Set.mem_toFinset.mp hj)))
  have hc (k : ℕ) (h : F.coeff 0 ∈ Q^k) (l : ℕ) : F.coeff l ∈ Q^k := by
    obtain ⟨σ,rfl⟩ := hD
    unfold F at h ⊢
    rw [coeff_sub,coeff_move y he S σ] at h ⊢
    have hf (j : ℕ) (τ : Q.inertia Gal(L/ℚ)) (hτ : τ • S = S) :
        τ.val • (onRoots y S).coeff j = (onRoots y S).coeff j := by
      rw [← coeff_move y he,hτ]
    exact precision (p := p) hsize hidx hs (hf 0) (constant_order (p := p) ht y hy) (hf l) σ h
  have hu (k : ℕ) (h : F.coeff 0 ∈ Q^k) :=
    eval_error ((hy i hi).pos.mp hw) F (hc k h)
  have hv : F.coeff 0 ≠ 0 := by
    intro h0
    have hh := exact_ord Q hn
    have ht := hu _ (show F.coeff 0 ∈ Q^(ord Q (F.eval (y i))) by simp [h0])
    rw [h0,sub_zero] at ht
    exact hh.2 ht
  have hd := exact_ord Q hv
  have hz := hd.add_hi (hu _ hd.1)
  rw [add_sub_cancel,heq] at hz
  exact ⟨_,by simpa only [F,coeff_sub] using hd,hz⟩
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise

set_option maxRecDepth 4000 in
lemma matching_prod {B R : Type} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] (h0 : P ≠ ⊥) {f g : B → R}
    {s : Finset B} (ha : ∀ i ∈ s, ∃ d, Exact P (f i) d ∧ Exact P (g i) d) :
    ∃ d, Exact P (∏ i ∈ s, f i) d ∧ Exact P (∏ i ∈ s, g i) d := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    have h := unit (show (1:R) ∉ P from fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
    exact ⟨0,h,h⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    obtain ⟨a,hf,hg⟩ := ha i (mem_insert_self ..)
    obtain ⟨b,hf',hg'⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    exact ⟨_,hf.mul hf' h0,hg.mul hg' h0⟩
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
set_option maxRecDepth 4000 in
lemma outer {S : Set A} (ht : S.ncard = t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S)
    (hB : IsBlock (Q.inertia Gal(L/ℚ)) S) :
    let V := (orbit (Q.inertia Gal(L/ℚ)) S).toFinset.erase S
    ∃ d : ℕ, t*w ∣ d ∧ Exact Q (∏ D ∈ V, ∏ j ∈ D.toFinset, (y i-y j)) d := by
  intro V
  let I := Q.inertia Gal(L/ℚ)
  let b (D : Set A) := (onRoots y D).coeff 0
  have ha (D : Set A) (hD : D ∈ V) :
      ∃ d, Exact Q (b D-b S) d ∧ Exact Q (∏ j ∈ D.toFinset, (y i-y j)) d := by
    obtain ⟨hne,hD⟩ := mem_erase.mp hD
    have hD' := Set.mem_toFinset.mp hD
    apply neighbor (p := p) ht hsize hidx hs hw y hinj he hy hi hD'
    obtain ⟨τ,rfl⟩ := hD'
    rintro ⟨j,hj,hji⟩
    change τ • j = i at hji
    exact hne (hB.smul_eq_of_mem hj (by rw [hji]; exact hi))
  obtain ⟨d,hf,hg⟩ := matching_prod (over_ne p Q) ha
  refine ⟨d,sub_order (p := p) hsize hidx hs ?_ hf,hg⟩
  intro σ hσ
  have hmem (D : Set A) : σ • D ∈ V ↔ D ∈ V := by
    have heq : σ • D = S ↔ D = S := by
      conv_lhs => rhs;rw [← hσ]
      exact (MulAction.injective σ).eq_iff
    simp only [V,mem_erase,ne_eq,heq,Set.mem_toFinset,← orbit_eq_iff,orbit_smul]
  rw [Finset.smul_prod']
  apply prod_bij (fun D _ => σ • D)
  · exact fun D hD => (hmem D).mpr hD
  · exact fun _ _ _ _ h => MulAction.injective σ h
  · intro D hD
    exact ⟨σ⁻¹ • D,(hmem _).mp (by simpa),smul_inv_smul _ _⟩
  · intro D _
    unfold b
    rw [smul_sub,← coeff_move y he,← coeff_move y he S,hσ]
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {A G : Type} [Fintype A] [Group G] [MulAction G A]

set_option maxRecDepth 4000 in
lemma partition (G : Type) [Group G] [MulAction G A] {S : Set A} {i : A}
    (hi : i ∈ S) (hsub : S ⊆ orbit G i) (hb : IsBlock G S) :
    let T := (orbit G S).toFinset
    (↑T : Set (Set A)).PairwiseDisjoint (fun D => D.toFinset) ∧
      (orbit G i).toFinset = T.biUnion (fun D => D.toFinset) := by
  intro T
  constructor
  · intro B hB D hD hne
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hB
    obtain ⟨τ,rfl⟩ := Set.mem_toFinset.mp hD
    apply Finset.disjoint_left.mpr
    exact fun _ h h' => Set.disjoint_left.mp (hb hne) (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp h')
  ext j
  simp only [T,mem_biUnion,Set.mem_toFinset]
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨_,mem_orbit S σ,Set.smul_mem_smul_set hi⟩
  · rintro ⟨D,⟨σ,rfl⟩,⟨k,hk,rfl⟩⟩
    obtain ⟨τ,rfl⟩ := hsub hk
    exact ⟨σ*τ,mul_smul σ τ _⟩

set_option maxRecDepth 4000 in
lemma orbit_sizes {S : Set A} {i : A}
    (hi : i ∈ S) (hsub : S ⊆ orbit G i) (hb : IsBlock G S) :
    (orbit G i).ncard = (orbit G S).ncard * S.ncard := by
  obtain ⟨hd,he⟩ := partition G hi hsub hb
  rw [Set.ncard_eq_toFinset_card',he,card_biUnion hd,
      Set.ncard_eq_toFinset_card' (orbit G S),← smul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro D hD
  obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hD
  exact (Set.ncard_eq_toFinset_card' _).symm.trans (Set.ncard_smul_set _ _)

set_option maxRecDepth 4000 in
lemma orbit_product {S : Set A} {i : A}
    (hi : i ∈ S) (hsub : S ⊆ orbit G i) (hb : IsBlock G S)
    {R : Type} [CommMonoid R] (z : A → R) :
    (∏ j ∈ (orbit G i).toFinset.erase i, z j) =
      (∏ j ∈ S.toFinset.erase i, z j) *
        ∏ D ∈ (orbit G S).toFinset.erase S, ∏ j ∈ D.toFinset, z j := by
  obtain ⟨hd,he⟩ := partition G hi hsub hb
  let T := (orbit G S).toFinset
  let F (D : Set A) := D.toFinset.erase i
  have hd' : (↑T : Set (Set A)).PairwiseDisjoint F := by
    intro D hD B hB hne
    exact (hd hD hB hne).mono (erase_subset _ _) (erase_subset _ _)
  have he' : (orbit G i).toFinset.erase i = T.biUnion F := by
    ext j
    simp only [he,mem_erase,mem_biUnion,F]
    aesop
  have hs : S ∈ T := Set.mem_toFinset.mpr (mem_orbit_self S)
  rw [he',prod_biUnion hd',← mul_prod_erase T _ hs]
  congr 1
  refine prod_congr rfl ?_
  intro D hD
  have hnot : i ∉ D.toFinset := fun h =>
    Finset.disjoint_left.mp (hd (mem_erase.mp hD).2 hs (mem_erase.mp hD).1) h (Set.mem_toFinset.mpr hi)
  unfold F
  rw [erase_eq_of_notMem hnot]
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
set_option maxRecDepth 4000 in
theorem tame_obstruction {S : Set A} (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 1 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S)
    (hsub : S ⊆ orbit (Q.inertia Gal(L/ℚ)) i) (hB : IsBlock (Q.inertia Gal(L/ℚ)) S)
    {d : ℕ} (hd : Exact Q (∏ j ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (y i-y j)) d)
    (hdiv : t*w ∣ d) : False := by
  have hin := inner (p := p) ht htp (by omega) hsize hidx hs hw y he hy hi
  obtain ⟨v,hv,hout⟩ := outer (p := p) ht hsize hidx hs hw y hinj he hy hi hB
  rw [orbit_product hi hsub hB] at hd
  have hsum := hd.unique (hin.mul hout (over_ne p Q))
  rw [hsum] at hdiv
  have h := (Nat.dvd_add_left hv).mp hdiv
  exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos (by omega : 0 < t-1) hw)
    (Nat.mul_lt_mul_of_pos_right (by omega) hw) h
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n : ℕ}

set_option maxRecDepth 4000 in
lemma identity (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (i : A) :
    x i*(x i-1)*(∏ j ∈ univ.erase i, (x i-x j)) = (((n+2)*(n+1) : ℕ) : R) := by
  have hf := SunResidue.sparse_factor hc x hx hu hr
  have he := congrArg (fun f : R[X] => (derivative f).eval (x i)) hf
  have hz : (∏ j, (X-C (x j))).eval (x i) = 0 := by
    rw [eval_prod,prod_eq_zero (mem_univ i)]
    simp
  have hd : (derivative (∏ j, (X-C (x j)))).eval (x i) = ∏ j ∈ univ.erase i, (x i-x j) := by
    simpa [onRoots] using onRoots_deriv x (Set.mem_univ i)
  simp only [derivative_mul,map_add,map_sub,derivative_C,derivative_X_pow,derivative_X,
    eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero,hz,hd,zero_mul,
    mul_one,add_zero,zero_add,show n+2-1 = n+1 by omega] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hu i))
  calc
    _ = x i * ((∏ j ∈ univ.erase i, (x i-x j))*(x i-1)^2) := by ring
    _ = _ := by
      rw [he]
      push_cast
      have h := hr i
      push_cast at h
      linear_combination ((n:R)+2)*h

omit [IsDomain R] in
set_option maxRecDepth 4000 in
lemma flip {P : Ideal R} {r : R} {d : ℕ} (h : Exact P (1-r) d) : Exact P (r-1) d := by
  rw [← neg_sub]
  simp only [Exact,neg_mem_iff]
  exact h
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

include p in
set_option maxRecDepth 4000 in
lemma distant (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hu : ∀ i, x i ≠ 1)
    (i : A) (hw : Exact Q (1-x i) w) :
    let D := univ.filter fun k => ord Q (1-x k) < w
    ∃ d, Q.ramificationIdx ℤ ∣ d ∧ Exact Q (∏ k ∈ D, (x i-x k)) d := by
  intro D
  let f := fun k => ord Q (1-x k)
  have hf (k : A) : Exact Q (1-x k) (f k) := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
  have h0 := over_ne p Q
  refine ⟨∑ k ∈ D, f k,?_,?_⟩
  · have hp' := exact_prod h0 (fun k => 1-x k) f hf D
    apply fixed_dvd p Q _ hp'
    intro σ
    have hmem (k : A) : σ • k ∈ D ↔ k ∈ D := by
      have he' : f (σ • k) = f k := by
        apply (hf _).unique
        rw [show x (σ • k) = σ.val • x k from he _ _]
        simpa only [smul_sub,smul_one] using exact_smul σ (hf k)
      simp only [D,mem_filter,mem_univ,true_and]
      change f (σ • k) < w ↔ f k < w
      rw [he']
    rw [Finset.smul_prod']
    apply prod_bij (fun k _ => σ • k)
    · exact fun k hk => (hmem k).mpr hk
    · exact fun _ _ _ _ h => MulAction.injective σ h
    · intro k hk
      exact ⟨σ⁻¹ • k,(hmem _).mp (by simpa),smul_inv_smul _ _⟩
    · intro k _
      rw [smul_sub,smul_one,show x (σ • k) = σ.val • x k from he _ _]
  · apply exact_prod_on h0
    intro k hk
    have hh : f k < w := (mem_filter.mp hk).2
    have h := (hf k).add_hi ((flip hw).lower hh)
    rwa [show 1-x k+(x i-1) = x i-x k by ring] at h

include p in
omit [IsGalois ℚ L] [Fintype A] [MulAction Gal(L/ℚ) A] in
set_option maxRecDepth 4000 in
lemma near (x : A → 𝓞 L) (hu : ∀ i, x i ≠ 1)
    (i : A) (hw : Exact Q (1-x i) w) (T : Finset A)
    (hT : ∀ k ∈ T, w < ord Q (1-x k)) :
    Exact Q (∏ k ∈ T, (x i-x k)) (T.card*w) := by
  rw [← smul_eq_mul,← sum_const]
  apply exact_prod_on (over_ne p Q)
  intro k hk
  have h := (flip hw).add_hi ((exact_ord Q (sub_ne_zero.mpr (hu k).symm)).lower (hT k hk))
  rwa [show x i-1+(1-x k) = x i-x k by ring] at h
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n a j w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma layer_order (hp : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : 0 < j) (hj' : j < a) (hw : 0 < w)
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (i : A) (hi : Exact Q (1-x i) w)
    (ho : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hf : ∀ k, k ∈ orbit (Q.inertia Gal(L/ℚ)) i ↔ ord Q (1-x k) = w) :
    ∃ d, Exact Q (∏ k ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (x i-x k)) d ∧
      (p-1)*w ∣ d := by
  let D := univ.filter fun k => ord Q (1-x k) < w
  let O := (orbit (Q.inertia Gal(L/ℚ)) i).toFinset
  let T := Dᶜ \ O
  have ho' (k : A) : k ∈ O ↔ ord Q (1-x k) = w := Set.mem_toFinset.trans (hf k)
  have hd' (k : A) : k ∈ D ↔ ord Q (1-x k) < w := by simp [D]
  have hs : O ⊆ Dᶜ := fun k hk => mem_compl.mpr (fun h => (hd' k |>.mp h).ne ((ho' k).mp hk))
  have ht (k : A) (hk : k ∈ T) : w < ord Q (1-x k) := by
    simp only [T,mem_sdiff,mem_compl,ho',hd'] at hk
    omega
  have hcard : T.card+2 = p^j := by
    have hv := count_layers (P := Q) hp ha hc x hx hu hr hj' D (by
      intro k
      rw [hd',width,if_neg hj.ne',← hidx]
      exact (mul_lt_mul_iff_right₀ (Nat.mul_pos (by positivity : 0 < p^j) (by omega : 0 < p-1))).symm)
    have heq := card_sdiff_add_card_eq_card hs
    change T.card+O.card = Dᶜ.card at heq
    rw [card_compl,hc] at heq
    have hO : O.card = p^j*(p-1) := (Set.ncard_eq_toFinset_card' _).symm.trans ho
    rw [pow_succ] at hv
    rw [Nat.mul_sub,mul_one] at hO
    have := Nat.le_mul_of_pos_right (p^j) (by omega : 0 < p)
    omega
  obtain ⟨r,hrd,hD⟩ := distant (p := p) x he hu i hi
  have hT := near (p := p) x hu i hi T ht
  have hiO : i ∈ O := Set.mem_toFinset.mpr (mem_orbit_self _)
  have hprod : univ.erase i = D ∪ (T ∪ O.erase i) := by
    ext k
    by_cases h : k = i
    · subst k
      simp [T,hiO,mem_compl.mp (hs hiO)]
    have := fun (h : k ∈ O) => mem_compl.mp (hs h)
    simp only [mem_erase,mem_univ,mem_union,T,mem_sdiff,mem_compl]
    tauto
  have hdis : Disjoint T (O.erase i) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_erase.mp h').2
  have hdis' : Disjoint D (T ∪ O.erase i) := by
    refine disjoint_left.mpr ?_
    intro k hk hk'
    rcases mem_union.mp hk' with h|h
    · exact mem_compl.mp (mem_sdiff.mp h).1 hk
    · exact mem_compl.mp (hs (mem_erase.mp h).2) hk
  have hne : (∏ k ∈ O.erase i, (x i-x k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hx.ne (mem_erase.mp hk).1.symm)
  have hd := exact_ord Q hne
  refine ⟨_,hd,?_⟩
  have h0 := over_ne p Q
  have hxi : x i ∉ Q := by
    intro h
    have h1 := Q.add_mem (hi.pos.mp hw) h
    rw [sub_add_cancel] at h1
    exact (inferInstance : Q.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have htot := ((unit hxi).mul (flip hi) h0).mul (hD.mul (hT.mul hd h0) h0) h0
  have heq := identity hc x hx hu hr i
  rw [hprod,prod_union hdis',prod_union hdis] at heq
  rw [heq,zero_add] at htot
  have hn := nat_exact (p := p) Q (by positivity : (n+2)*(n+1) ≠ 0)
  have hv := htot.unique hn
  have hq : (p-1)*w ∣ Q.ramificationIdx ℤ := by rw [← hidx,mul_assoc];exact dvd_mul_left _ _
  have h1 := dvd_mul_of_dvd_right hq (((n+2)*(n+1)).factorization p)
  rw [← hv,show w+(r+(T.card*w+_)) = r+((T.card+1)*w+ord Q (∏ k ∈ O.erase i, (x i-x k))) by ring] at h1
  have ht1 : p-1 ∣ T.card+1 := by
    rw [show T.card+1 = p^j-1 by omega]
    exact ⟨_,(geom_sum_mul_of_one_le (by omega : 1 ≤ p) j).symm.trans (mul_comm ..)⟩
  exact (Nat.dvd_add_right (Nat.mul_dvd_mul_right ht1 w)).mp
    ((Nat.dvd_add_right (hq.trans hrd)).mp h1)
end SunTower
namespace SunTower
open Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [ht : IsPretransitive G A]

omit [IsPretransitive G A] [Fintype A] in
set_option maxRecDepth 4000 in
lemma cut {C : Set A} {i : A} (hC : IsBlock G C) (hi : i ∈ C) :
    IsBlock G (C ∩ orbit G i) ∧ (orbit G (C ∩ orbit G i)).ncard = (orbit G C).ncard := by
  refine ⟨hC.inter (.orbit i),?_⟩
  let u (B : Set A) := B ∩ orbit G i
  have he : orbit G (C ∩ orbit G i) = u '' (orbit G C) := by
    ext S
    constructor
    · rintro ⟨σ,rfl⟩
      exact ⟨_,mem_orbit C σ,by simp only [u,Set.smul_set_inter,smul_orbit]⟩
    · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
      exact ⟨σ,by simp only [u,Set.smul_set_inter,smul_orbit]⟩
  rw [he]
  apply Set.InjOn.ncard_image
  rintro _ ⟨σ,rfl⟩ _ ⟨τ,rfl⟩ h
  have hmem : σ • i ∈ u (τ • C) := h ▸ (show σ • i ∈ u (σ • C) from
    ⟨Set.smul_mem_smul_set hi,mem_orbit i σ⟩)
  exact isBlock_iff_smul_eq_smul_of_nonempty.mp hC ⟨_,Set.smul_mem_smul_set hi,hmem.1⟩
end SunTower
namespace SunTower
open SunIndex Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a : ℕ}
end SunTower
namespace SunTower
open SunIndex Finset MulAction
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a : ℕ}
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n a j w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
end SunTower
namespace SunTower
open SunPartitions SunNewton SunDeep Finset SunFamilies SunIndex SunPower
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
end SunTower
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {R A : Type} [CommRing R] [IsDomain R] [Fintype A] {n : ℕ}

set_option maxRecDepth 4000 in
noncomputable def diff (x : A → R) (i : A) : Option A → R
  | none => x i - 1
  | some k => if k = i then x i - 1 else x i - x k

omit [IsDomain R] [Fintype A] in
set_option maxRecDepth 4000 in
lemma diff_ne (x : A → R) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (i : A) (k : Option A) : diff x i k ≠ 0 := by
  cases k with
  | none => exact sub_ne_zero.mpr (hu i)
  | some k =>
    by_cases h : k = i
    · simpa [diff,h] using sub_ne_zero.mpr (hu i)
    · simpa [diff,h] using sub_ne_zero.mpr (hx.ne (Ne.symm h))

omit [IsDomain R] in
set_option maxRecDepth 4000 in
lemma augmented (x : A → R) (i : A) {M : Type} [CommMonoid M] (g : R → M) :
    (∏ k, g (diff x i k)) = g (x i-1)^2 * ∏ k ∈ univ.erase i, g (x i-x k) := by
  rw [Fintype.prod_option,← mul_prod_erase _ _ (mem_univ i),pow_two,← mul_assoc]
  simp only [diff,if_true]
  congr 1
  exact prod_congr rfl (fun k hk => by rw [if_neg (mem_erase.mp hk).1])

set_option maxRecDepth 4000 in
lemma centered (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (i : A)
    (k : ℕ) (hk : 1 ≤ k) :
    (∏ j, (X + C (diff x i j))).coeff k =
      x i ^ (n+2-(k+1)) * ((n+2).choose (k+1) : R) := by
  have h := congrArg (fun f : R[X] => f.comp (X + C (x i))) (SunResidue.sparse_factor hc x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,pow_comp,add_comp] at h
  simp only [← add_sub_assoc] at h
  rw [← mul_prod_erase _ _ (mem_univ i),add_sub_cancel_right] at h
  rw [← coeff_mul_X,augmented x i (fun r => X+C r)]
  simp only [map_sub,map_one,← add_sub_assoc]
  rw [show (X + C (x i) - 1)^2 * (∏ j ∈ univ.erase i, (X + C (x i) - C (x j))) * X =
      X * (∏ j ∈ univ.erase i, (X + C (x i) - C (x j))) * (X + C (x i) - 1)^2 by ring,
      h,coeff_sub,coeff_add,coeff_X_add_C_pow,coeff_C,if_neg (by omega),coeff_C_mul,
      coeff_add,coeff_X,coeff_C]
  simp [show k ≠ 0 by omega]
end SunWild
namespace SunWild
open SunNewton Finset
variable {a l i M k u e : ℕ}

set_option maxRecDepth 4000 in
lemma convex (hl : l < a) (hi : i ≤ a)
    (hu : 2^l ≤ u) (hu' : u ≤ 2^(l+1)) :
    (a-(l+1))*u + 2^(l+1) ≤ (a-i)*u + 2^i ∧
      (u < 2^(l+1) → l+1 < i → (a-(l+1))*u + 2^(l+1) < (a-i)*u + 2^i) := by
  rcases le_or_gt i (l+1) with h|h
  · refine ⟨?_,by omega⟩
    suffices ∀ j, i ≤ j → j ≤ l+1 → (a-j)*u + 2^j ≤ (a-i)*u + 2^i from this _ h le_rfl
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ l)).trans hu
      specialize ih (by omega)
      rw [show a-j = a-(j+1)+1 by omega,add_mul,one_mul] at ih
      rw [pow_succ]
      omega
  have step (j : ℕ) (hj : l+1 ≤ j) (ha : j+1 ≤ a) :
      (a-j)*u + 2^j ≤ (a-(j+1))*u + 2^(j+1) ∧
      (u < 2^(l+1) → (a-j)*u + 2^j < (a-(j+1))*u + 2^(j+1)) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    rw [show a-j = a-(j+1)+1 by omega,add_mul,one_mul,pow_succ 2 j]
    omega
  have hh : l+1 ≤ i := h.le
  clear h
  induction i,hh using Nat.le_induction with
  | base => exact ⟨le_rfl,by omega⟩
  | succ i h ih =>
    have hle := (ih (by omega)).1
    exact ⟨hle.trans (step i h hi).1,fun h' _ => hle.trans_lt ((step i h hi).2 h')⟩

set_option maxRecDepth 4000 in
lemma vertex (ha : (M*(M-1)).factorization 2 = a) (hl : l < a)
    (hk : k+1 ≤ M) (hu : 2^l ≤ u) (hu' : u ≤ 2^(l+1)) (he : 0 < e)
    {v : ℕ} (hv : (k = 0 → a*e ≤ v) ∧
      (0 < k → (M.choose (k+1)).factorization 2 * e ≤ v)) :
    u*((a-(l+1))*e)+(2^(l+1)-1)*e ≤ u*v+k*e ∧
    (u < 2^(l+1) → 2^(l+1)-1 < k → u*((a-(l+1))*e)+(2^(l+1)-1)*e < u*v+k*e) := by
  obtain ⟨i,hi,hk',hv'⟩ : ∃ i ≤ a, 2^i ≤ k+1 ∧ (a-i)*e ≤ v := by
    by_cases h : k = 0
    · exact ⟨0,by omega,by simp,hv.1 h⟩
    obtain ⟨i,hi,hk',hv'⟩ := dominates Nat.prime_two (by omega : 2 ≤ k+1) hk
    rw [ha] at hi hv'
    refine ⟨i,hi,?_,(Nat.mul_le_mul_right _ hv').trans (hv.2 (by omega))⟩
    unfold node at hk'
    split at hk'
    · subst i; simp
    · exact hk'
  have hpos : 0 < 2^(l+1) := by positivity
  have h1 : u*((a-(l+1))*e)+(2^(l+1)-1)*e + e = ((a-(l+1))*u+2^(l+1))*e := by
    rw [add_assoc,← Nat.succ_mul,show Nat.succ (2^(l+1)-1) = 2^(l+1) by omega];ring
  have h2 : (a-i)*u*e ≤ u*v := by rw [mul_right_comm,mul_comm];exact Nat.mul_le_mul_left _ hv'
  have hh := convex hl hi hu hu'
  have h3 := Nat.mul_le_mul_right e hh.1
  rw [add_mul ((a-i)*u)] at h3
  have h4 := Nat.mul_le_mul_right e hk'
  rw [add_mul,one_mul] at h4
  constructor
  · omega
  intro h hlt
  rcases hk'.eq_or_lt with hh'|hh'
  · have hlt' : l+1 < i := lt_of_not_ge fun hn => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      omega
    have h5 := Nat.mul_lt_mul_of_pos_right (hh.2 h hlt') he
    rw [add_mul ((a-i)*u)] at h5
    omega
  have h5 := Nat.mul_lt_mul_of_pos_right hh' he
  rw [add_mul,one_mul] at h5
  omega
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {R A : Type} [CommRing R] [IsDedekindDomain R] [Fintype A]
    {Q : Ideal R} [Q.IsMaximal] {a l M e : ℕ}

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4000 in
lemma closest (h0 : Q ≠ ⊥) (he : 0 < e) (hc : Fintype.card A + 1 = M)
    (ha : (M*(M-1)).factorization 2 = a) (hl : l < a)
    (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact Q (x i) (w i))
    (hlo : ∀ k ≤ Fintype.card A, ∀ v, Exact Q ((∏ i, (X+C (x i))).coeff k) v →
      (k = 0 → a*e ≤ v) ∧ (0 < k → (M.choose (k+1)).factorization 2*e ≤ v))
    (hv : Exact Q ((∏ i, (X+C (x i))).coeff (2^(l+1)-1)) ((a-(l+1))*e))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ 2^l*w i < e) :
    Fintype.card A - s.card + 1 = 2^(l+1) ∧
    (∑ i ∈ s, w i) = (a-(l+1))*e ∧ (∀ i ∈ s, 2^(l+1)*w i ≤ e) := by
  have hM : 2 ≤ M := by
    by_contra! hh
    rw [show M = 1 by omega] at ha
    simp at ha
    omega
  have ht : 2^(l+1) ≤ M := by
    simpa only [node,if_neg (Nat.succ_ne_zero l)] using
      (node_le Nat.prime_two hM (by rw [ha];omega : l+1 ≤ _))
  have hv' := threshold_exact h0 x w hw s hs
  have ht' := threshold_bound h0 x w hw s hs (by omega : 2^(l+1)-1 ≤ Fintype.card A) hv
  have hu : 2^l < 2^(l+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc' := vertex ha hl (by omega : Fintype.card A - s.card + 1 ≤ M) le_rfl hu.le he
    (hlo _ (Nat.sub_le _ _) _ hv')
  have hcard : Fintype.card A - s.card = 2^(l+1)-1 := by
    rcases lt_trichotomy (Fintype.card A - s.card) (2^(l+1)-1) with h|h|h
    · exact (hc'.1.not_gt (ht'.2 h)).elim
    · exact h
    · exact (ht'.1.not_gt (hc'.2 hu h)).elim
  rw [hcard] at hv'
  have heq := hv'.unique hv
  refine ⟨by omega,heq,?_⟩
  let t := univ.filter (fun i => 2^(l+1)*w i < e)
  have htf (i : A) : i ∈ t ↔ 2^(l+1)*w i < e := by simp [t]
  have hv'' := threshold_exact h0 x w hw t htf
  have hle := (vertex ha hl (by omega : Fintype.card A - t.card + 1 ≤ M) hu.le le_rfl he
    (hlo _ (Nat.sub_le _ _) _ hv'')).1
  rw [← heq,← hcard,scaled_cost,scaled_cost] at hle
  intro i hi
  by_contra! h
  apply hle.not_gt
  apply sum_lt_sum
  · intro k _
    split_ifs with hh hh' hh'
    · exact le_rfl
    · exact ((htf _).mp hh).le
    · exact le_of_not_gt (mt (htf _).mpr hh)
    · exact le_rfl
  · exact ⟨i,mem_univ i,by rw [if_pos hi,if_neg (mt (htf i).mp (by omega))];exact h⟩
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A L : Type} [Fintype A] [Field L] [NumberField L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {r : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A : Type} {i : A} {e l : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A L : Type} [Fintype A] [Field L] [NumberField L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    [MulAction (Q.inertia Gal(L/ℚ)) A] {n a w h l e r d : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A]
    {i r : A} {s t : ℕ} {C S : Set A}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction Polynomial
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    [MulAction (Q.inertia Gal(L/ℚ)) A] {n a w h l j e : ℕ}
end SunWild
namespace SunWild
open SunIndex
end SunWild
namespace SunWild
open SunIndex Finset
open scoped Classical
variable {a b k : ℕ} {ι : Type}
end SunWild
namespace SunWild
open SunPartitions SunNewton SunDeep Finset SunFamilies SunIndex SunPower
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
end SunWild
namespace SunSimple
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] {Q : Ideal R} {p m e w : ℕ} {x u v : R}

set_option maxRecDepth 4000 in
lemma mem_mul {r s : ℕ} (hu : u ∈ Q^r) (hv : v ∈ Q^s) :
    u*v ∈ Q^(r+s) := by rw [pow_add];exact Ideal.mul_mem_mul hu hv

set_option maxRecDepth 4000 in
lemma mem_pow (hu : u ∈ Q^w) (k : ℕ) : u^k ∈ Q^(k*w) := by
  rw [mul_comm,pow_mul]
  exact Ideal.pow_mem_pow hu k

set_option maxRecDepth 4000 in
lemma linear (x : R) (hu : u ∈ Q^w) (m : ℕ) :
    (x+u)^m-x^m-(m:R)*x^(m-1)*u ∈ Q^(2*w) := by
  by_cases hm : 2 ≤ m
  · rw [← taylor x u hm]
    apply Ideal.sum_mem
    intro k hk
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (mem_Icc.mp hk).1) (mem_pow hu k)))
  · interval_cases m <;> simp

set_option maxRecDepth 4000 in
lemma raise (hp : p.Prime) (he : (p:R) ∈ Q^e) (hu : u ∈ Q^w) :
    ((u+1)^p-1)-(u^p+p*u) ∈ Q^(e+2*w) := by
  obtain ⟨c,hc⟩ := expansion_p hp u
  rw [hc,show u^p+(p:R)*u*(1+u*c)-(u^p+p*u) = p*(u^2*c) by ring]
  exact mem_mul he (Ideal.mul_mem_right _ _ (mem_pow hu 2))

set_option maxRecDepth 4000 in
lemma raise_error (hp : p.Prime) (he : (p:R) ∈ Q^e) (hw : p*w = e)
    (h : u-v ∈ Q^(2*w)) : u^p-v^p ∈ Q^(e+2*w) := by
  let z := u-v
  have hz : z ∈ Q^(2*w) := h
  have hsum := taylor v z hp.two_le
  have hs : (∑ k ∈ Icc 2 p, z^k*v^(p-k)*(p.choose k : R)) ∈ Q^(e+2*w) := by
    apply Ideal.sum_mem
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
    rcases hk'.eq_or_lt with h'|h'
    · subst k
      have hle : e+2*w ≤ p*(2*w) := by
        rw [mul_left_comm,hw]
        have := Nat.mul_le_mul_right w hp.two_le
        omega
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right hle (mem_pow hz p)))
    obtain ⟨b,hb⟩ := hp.dvd_choose_self (by omega) h'
    rw [hb,Nat.cast_mul,mul_comm _ ((p:R)*(b:R))]
    refine mem_mul (Ideal.mul_mem_right _ _ he) (Ideal.mul_mem_right _ _ ?_)
    exact Ideal.pow_mem_of_mem _ hz k (by omega)
  rw [hsum,show v+z=u by unfold z;ring] at hs
  have hl := mem_mul (Ideal.mul_mem_right (v^(p-1)) _ he) hz
  simpa using (Q^(e+2*w)).add_mem hs hl
end SunSimple
namespace SunSimple
open SunTower SunNewton Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w : ℕ} {x y a : R}

set_option maxRecDepth 4000 in
lemma cancel (h0 : Q ≠ ⊥) (hx : Exact Q x e) (h : x*y ∈ Q^(e+w)) : y ∈ Q^w := by
  by_cases hy : y = 0
  · simp [hy]
  have hd := exact_ord Q hy
  apply hd.lower
  by_contra! hn
  exact (hx.mul hd h0).2 (Ideal.pow_le_pow_right (by omega : e+ord Q y+1 ≤ e+w) h)

omit [IsDedekindDomain R] [Q.IsMaximal] in
set_option maxRecDepth 4000 in
lemma linear_x (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) : (m:R)*(x-a)-a*y ∈ Q^(2*w) := by
  have h := linear a hu m
  rw [add_sub_cancel] at h
  have hh := (Q^(2*w)).add_mem h ha
  have h1 := Ideal.mul_mem_left _ (-a) hh
  have h2 := Ideal.mul_mem_left _ (-(m:R)*(x-a)) ha
  convert (Q^(2*w)).add_mem h1 h2 using 1
  rw [hy]
  have he : a^m = a*a^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
  linear_combination ((m:R)*(x-a))*he

set_option maxRecDepth 4000 in
lemma formula_left (h0 : Q ≠ ⊥) (hp : p.Prime) (he : (p:R) ∈ Q^e) (hw : p*w = e)
    (hm : 0 < m) (hm' : (m:R) ∉ Q) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : x*((y+1)^p-1) = p*m*(x-1)) :
    a*y^p - (p:R)*(a-1)*(m-y) ∈ Q^(e+2*w) := by
  let J := Q^(e+2*w)
  have ht := linear_x hm hu ha hy
  have ht' : (m:R)*(x-a)-x*y ∈ Q^(2*w) := by
    have h := mem_mul hu hy'
    rw [← two_mul] at h
    convert (Q^(2*w)).sub_mem ht h using 1
    ring
  have hr := Ideal.mul_mem_left _ x (raise hp he hy')
  rw [mul_sub, hx] at hr
  have h1 : x*y^p-(p:R)*m*(a-1) ∈ J := by
    convert J.sub_mem (mem_mul he ht') hr using 1
    ring
  have hpow := mem_pow hy' p
  rw [hw] at hpow
  apply cancel (w := e+2*w) h0 (unit hm')
  rw [zero_add]
  convert J.sub_mem (Ideal.mul_mem_left _ ((m:R)-y) h1) (mem_mul hpow ht') using 1
  ring

omit [IsDedekindDomain R] [Q.IsMaximal] in
set_option maxRecDepth 4000 in
lemma formula_right (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : (y+1)^p-1 = p*m*(x-1)) :
    y^p - (p:R)*(a-1)*(m+y) ∈ Q^(e+2*w) := by
  have ht := linear_x hm hu ha hy
  have hr := raise hp he hy'
  rw [hx] at hr
  convert (Q^(e+2*w)).sub_mem (mem_mul he ht) hr using 1
  ring
end SunSimple
namespace SunSimple
open SunTower SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p e w : ℕ} {x y u v b d c m ε : R}

set_option maxRecDepth 4000 in
lemma compare (h0 : Q ≠ ⊥) (hp : p.Prime) (he : Exact Q (p:R) e) (hw : p*w = e)
    (hm : m ∉ Q) (hε : ε ∉ Q) (hu : u ∉ Q) (hd : d ∉ Q)
    (hx : Exact Q x w) (hw' : 0 < w)
    (h1 : u*x^p-p*b*(m+ε*x) ∈ Q^(e+2*w))
    (h2 : v*y^p-p*d*(m+ε*y) ∈ Q^(e+2*w))
    (hc : y-c*x ∈ Q^(2*w))
    (hfix : v*c^p*b-u*d ∈ Q → v*c^p*b-u*d ∈ Q^e) : v*b-u*d ∈ Q := by
  let J := Q^(e+2*w)
  let K := Q^(2*w)
  let D := v*c^p*b-u*d
  have hpow := raise_error hp he.1 hw hc
  rw [mul_pow] at hpow
  have hlin : D*m+ε*((v*c^p*b)*x-(u*d)*y) ∈ K := by
    apply cancel h0 he
    have h := J.sub_mem (J.sub_mem (Ideal.mul_mem_left _ u h2)
      (Ideal.mul_mem_left _ (v*c^p) h1)) (Ideal.mul_mem_left _ (u*v) hpow)
    convert h using 1
    unfold D
    ring
  have hd' : D ∈ Q := by
    have hx' := hx.pos.mp hw'
    have hy : y ∈ Q := by
      have ht := Ideal.pow_le_pow_right (show 1 ≤ 2*w by omega) hc
      rw [pow_one] at ht
      simpa using Q.add_mem ht (Ideal.mul_mem_left Q c hx')
    have ht := Ideal.pow_le_pow_right (show 1 ≤ 2*w by omega) hlin
    rw [pow_one] at ht
    have h' := Q.sub_mem ht (Ideal.mul_mem_left Q ε (Q.sub_mem
      (Ideal.mul_mem_left Q (v*c^p*b) hx') (Ideal.mul_mem_left Q (u*d) hy)))
    rw [add_sub_cancel_right] at h'
    exact (Ideal.IsPrime.mem_or_mem inferInstance h').resolve_right hm
  have hD : D ∈ K := Ideal.pow_le_pow_right
    (by rw [← hw];exact Nat.mul_le_mul_right _ hp.two_le : 2*w ≤ e) (hfix hd')
  have hlast : ε*(u*d)*(1-c)*x ∈ K := by
    have h3 := K.sub_mem hlin (Ideal.mul_mem_right (m+ε*x) K hD)
    convert K.add_mem h3 (Ideal.mul_mem_left K (ε*(u*d)) hc) using 1
    unfold D
    ring
  have hε' : ε*(u*d) ∉ Q := fun h => (Ideal.IsPrime.mem_or_mem inferInstance
    ((Ideal.IsPrime.mem_or_mem inferInstance h).resolve_left hε)).elim hu hd
  have hcx : (1-c)*x ∈ Q^(w+w) := by
    rw [mul_assoc] at hlast
    apply cancel h0 (unit hε')
    rw [zero_add,← two_mul];exact hlast
  rw [mul_comm] at hcx
  have h1c : 1-c ∈ Q := by
    have ht := Ideal.pow_le_pow_right (show 1 ≤ w from hw') (cancel h0 hx hcx)
    simpa using ht
  have hh := Ideal.mem_of_dvd Q (sub_dvd_pow_sub_pow 1 c p) h1c
  rw [one_pow] at hh
  convert Q.add_mem hd' (Ideal.mul_mem_left Q (v*b) hh) using 1
  ring
end SunSimple
namespace SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m e w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

include p in
set_option maxRecDepth 4000 in
lemma fixed_high (h : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • x = x)
    (hx : x ∈ Q) : x ∈ Q^(Q.ramificationIdx ℤ) := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  exact hv.lower (Nat.le_of_dvd (hv.pos.mpr hx) (fixed_dvd p Q h hv))

set_option maxRecDepth 4000 in
lemma point_order (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hx : x ∈ Q) : x ∈ Q^w := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  exact hv.lower (Nat.le_of_dvd (hv.pos.mpr hx) (sub_order (p := p) hs hidx hp.out.pos h hv))

set_option maxRecDepth 4000 in
lemma ratio (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q x w) (hy : Exact Q y w) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ y-c*x ∈ Q^(2*w) := by
  obtain ⟨b,hb⟩ := expand hx hy.1 (over_ne p Q)
  obtain ⟨c,hc,hbc⟩ := lift_residue Q b
  refine ⟨c,hc,?_⟩
  have hmem : y-c*x ∈ Q^(w+1) := by
    have hm := Ideal.mul_mem_mul hx.1 hbc
    rw [← pow_succ] at hm
    convert (Q^(w+1)).add_mem hb hm using 1
    ring
  by_cases h0 : y-c*x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  obtain ⟨d,hd⟩ := sub_order (p := p) hs hidx hp.out.pos (by
    intro σ hσ
    rw [smul_sub,smul_mul',h σ hσ,h' σ hσ,hc σ]) hv
  have hlt : w < ord Q (y-c*x) :=
    lt_of_not_ge (fun hn => hv.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hn) hmem))
  have hd' : 2 ≤ d := by
    by_contra! hn
    have := Nat.mul_le_mul_left w (by omega : d ≤ 1)
    omega
  apply hv.lower
  rw [hd,mul_comm 2]
  exact Nat.mul_le_mul_left _ hd'

set_option maxRecDepth 4000 in
lemma constant (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hy : x^m-1 ∈ Q) :
    ∃ a : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • a = a) ∧ x-a ∈ Q^w ∧
      a^m-1 ∈ Q^(2*w) := by
  obtain ⟨a,ha,hxa⟩ := lift_residue Q x
  refine ⟨a,ha,point_order hs hidx (fun σ hσ => by rw [smul_sub,h σ hσ,ha σ]) hxa,?_⟩
  have hm : a^m-1 ∈ Q := by
    have h1 := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow x a m) hxa
    simpa using Q.sub_mem hy h1
  apply Ideal.pow_le_pow_right (show 2*w ≤ Q.ramificationIdx ℤ from
    hidx ▸ Nat.mul_le_mul_right w hp.out.two_le)
  exact fixed_high (p := p) (by intro σ;rw [smul_sub,smul_pow',smul_one,ha σ]) hm
end SunSimple
namespace SunSimple
open SunTower SunNewton NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {n p m : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {x : 𝓞 L}

omit [NumberField L] hp in
set_option maxRecDepth 4000 in
lemma equations (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    (n+1 = p*m → x*((x^m-1+1)^p-1) = p*m*(x-1)) ∧
    (n+2 = p*m → (x^m-1+1)^p-1 = p*m*(x-1)) := by
  constructor <;> intro h <;> rw [sub_add_cancel,← pow_mul,mul_comm m,← h,← Nat.cast_mul,← h]
  · rw [mul_sub,← pow_succ',hr];ring
  · rw [hr];push_cast;ring

set_option maxRecDepth 4000 in
lemma uniform (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) (hx' : 1-x ∉ Q) :
    ∃ w, 0 < w ∧ p*w = Q.ramificationIdx ℤ ∧ Exact Q (x^m-1) w := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have hxi : x-1 ∉ Q := fun h => hx' (by simpa using Q.neg_mem h)
  have ht := ((ram_exact (p := p) Q).mul
    (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)) h0).mul (unit hxi) h0
  rw [add_zero,add_zero] at ht
  have hv : Exact Q ((x^m)^p-1) e := by
    rcases hN with h|h
    · rw [← (equations hr).1 h,sub_add_cancel] at ht
      exact (ht.div (unit hx) h0).2
    rw [← (equations hr).2 h,sub_add_cancel] at ht
    exact ht
  have hd := exact_ord Q (show x^m-1 ≠ 0 from fun h =>
    hv.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self]))
  have hpos : 0 < e := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hw : 0 < ord Q (x^m-1) := by
    apply hd.pos.mpr
    obtain ⟨c,hc⟩ := expansion_p hp.out (x^m-1)
    rw [sub_add_cancel] at hc
    apply hQ.isPrime.mem_of_pow_mem p
    have hh := hv.pos.mp hpos
    rw [hc] at hh
    exact (Q.add_mem_iff_left (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ ((under_nat (p := p) Q).mpr (dvd_refl p))))).mp hh
  refine ⟨_,hw,?_,hd⟩
  rcases raise_step (p := p) (rfl : Q.ramificationIdx ℤ = e) hd hw hv with h|h|h <;>
    change p*ord Q (x^m-1) = e <;> omega
end SunSimple
namespace SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p n m : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma twins (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) (hj : x j ∉ Q) (hj' : 1-x j ∉ Q)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hfix : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ • j = j) :
    x i-x j ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  obtain ⟨w,hw,hidx,hx⟩ := uniform hm hN (hr i) hi hi'
  obtain ⟨w',_,hidx',hy⟩ := uniform hm hN (hr j) hj hj'
  have hh := Nat.eq_of_mul_eq_mul_left hp.out.pos (hidx.trans hidx'.symm)
  subst w'
  have hmQ : (m:𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hxi (σ : I) (h : σ • i = i) : σ.val • x i = x i := by rw [← he,h]
  have hxj (σ : I) (h : σ • i = i) : σ.val • x j = x j := by rw [← he,hfix σ h]
  obtain ⟨a,ha,hia,ha'⟩ := constant hs hidx hxi (hx.pos.mp hw)
  obtain ⟨b,hb,hjb,hb'⟩ := constant hs hidx hxj (hy.pos.mp hw)
  obtain ⟨c,hc,hc'⟩ := ratio hs hidx (fun σ h => by rw [smul_sub,smul_pow',hxi σ h,smul_one])
    (fun σ h => by rw [smul_sub,smul_pow',hxj σ h,smul_one]) hx hy
  have hia' : x i-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hia
  have hjb' : x j-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hjb
  have hau : a ∉ Q := fun h => hi (by simpa using Q.add_mem hia' h)
  have hbu : b-1 ∉ Q := fun h => hj' (by simpa using Q.neg_mem (Q.add_mem hjb' h))
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h0 := over_ne p Q
  have hp' := ram_exact (p := p) Q
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have h2 := formula_left h0 hp.out hp'.1 hidx hm' hmQ hia ha' rfl hx.1 ((equations (hr i)).1 hn)
      have h3 := formula_left h0 hp.out hp'.1 hidx hm' hmQ hjb hb' rfl hy.1 ((equations (hr j)).1 hn)
      have h4 := SunSimple.compare (ε := -1) (v := b) (b := a-1) h0 hp.out hp' hidx hmQ (by simpa using h1) hau
        hbu hx hw (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h3)
        hc' (fixed_high (p := p) (fun σ => by
          simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      convert h4 using 1
      ring
    · have h2 := formula_right hp.out hp'.1 hm' hia ha' rfl hx.1 ((equations (hr i)).2 hn)
      have h3 := formula_right hp.out hp'.1 hm' hjb hb' rfl hy.1 ((equations (hr j)).2 hn)
      have h4 := SunSimple.compare (ε := 1) (v := 1) (b := a-1) h0 hp.out hp' hidx hmQ h1 h1
        hbu hx hw (by simpa using h2) (by simpa using h3) hc'
        (fixed_high (p := p) (fun σ => by simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      simpa using h4
  convert Q.sub_mem (Q.add_mem hia' hab) hjb' using 1
  ring
end SunSimple
namespace SunSimple
open SunResidue
open NumberField SunBlocks MulAction Polynomial Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 900000 in
omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma peripheral {n p m : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∀ i, (orbit I i).ncard = p → x i ∉ Q ∧ 1-x i ∉ Q ∧
      ∀ j, x i-x j ∈ Q → j ∈ orbit I i := by
  intro I
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hmQ : (m : 𝓞 L) ∉ Q := by
    intro h
    have h' : (m : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver Q _ (m : ℤ)).mpr (by simpa using h)
    exact hm (by exact_mod_cast Ideal.mem_span_singleton.mp h')
  have hpf : (p : F) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ
  have hmf : (m : F) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hmQ
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hx1 hr
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  intro i hi
  have hn (k : A) (hk : r k = 0) : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
    have ht := congrArg f (hr k)
    rw [map_pow,map_sub,map_mul,show f (x k) = 0 from hk,zero_pow (by omega),mul_zero,
      zero_sub,eq_neg_iff_add_eq_zero,zero_add] at ht
    exact Ideal.Quotient.eq_zero_iff_mem.mp ht
  have hi0 : r i ≠ 0 := by
    intro h0
    have hs : (orbit I i).Subsingleton := by
      have hz (k : A) (hk : k ∈ orbit I i) : i = k := by
        obtain ⟨σ,rfl⟩ := hk
        exact hx (unique_zero Q (Nat.succ_pos n) (hn i h0) _ _
          (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          (Ideal.Quotient.eq_zero_iff_mem.mp ((hinv σ i).trans h0)) (hr i) (hr _))
      exact fun _ h _ h' => (hz _ h).symm.trans (hz _ h')
    have hh := Set.ncard_le_one_iff_subsingleton.mpr hs
    omega
  let T := univ.filter fun j => r j = r i
  have hsub : (orbit I i).toFinset ⊆ T := by
    intro j hj
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    exact mem_filter.mpr ⟨mem_univ _,hinv σ i⟩
  rw [Set.ncard_eq_toFinset_card'] at hi
  have hle := card_le_card hsub
  have hv : eval (r i) (∏ j, (X - C (r j))) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  change (∏ j, (X - C (r j))) * _ = _ at hd
  have ht := congrArg (eval (r i)) hd
  rw [eval_mul,hv,zero_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
    eval_pow,eval_X,eval_one] at ht
  have hr' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hi0)))
  have hcard : T.card = if r i = 1 then p-2 else p := cluster_card hp2 hmf r hd (r i) hi0 hr'
  have h1 : r i ≠ 1 := by intro h;rw [if_pos h] at hcard;omega
  rw [if_neg h1] at hcard
  refine ⟨mt Ideal.Quotient.eq_zero_iff_mem.mpr hi0,?_,?_⟩
  · intro h
    have hh := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr h
    rw [map_sub,map_one,sub_eq_zero] at hh
    exact h1 hh.symm
  intro j hj
  apply Set.mem_toFinset.mp
  rw [eq_of_subset_of_card_le hsub (by omega)]
  exact mem_filter.mpr ⟨mem_univ _,(Ideal.Quotient.eq.mpr hj).symm⟩
end SunSimple
namespace SunSimple
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p : ℕ} {a : A}

set_option maxRecDepth 4000 in
lemma one_point (hp : p.Prime) {C : Set A} (hC : IsBlock G C)
    (hc : (orbit G C).ncard = p) {i : A} (hi : i ∈ C) (ho : (orbit G i).ncard = p)
    {j : A} (hj : j ∈ C) (hij : j ∈ orbit G i) : i = j := by
  obtain ⟨hb,he⟩ := cut hC hi
  have hi' : i ∈ C ∩ orbit G i := ⟨hi,mem_orbit_self _⟩
  have h := orbit_sizes hi' Set.inter_subset_right hb
  rw [he,hc,ho] at h
  have h1 : (C ∩ orbit G i).ncard = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one];exact h.symm)
  exact Set.ncard_le_one_iff_subsingleton.mp h1.le hi' ⟨hj,hij⟩

set_option maxRecDepth 4000 in
lemma fixed_block (hp : p.Prime) (hp2 : 2 < p) (ha : (orbit G a).ncard = p-2)
    (hor : ∀ i ∉ orbit G a, (orbit G i).ncard = 1 ∨ (orbit G i).ncard = p)
    (htwin : ∀ i j : A, (orbit G i).ncard = p → (orbit G j).ncard = p →
      (∀ σ : G, σ • i = i → σ • j = j) → j ∈ orbit G i)
    {C : Set A} (hC : IsBlock G C) (hb : 1 < C.ncard)
    {i : A} (hi : i ∈ C) (hi' : i ∉ orbit G a) : (orbit G C).ncard = 1 := by
  have hd := orbit_dvd hC hi
  rcases hor i hi' with ho|ho
  · exact Nat.eq_one_of_dvd_one (ho ▸ hd)
  rw [ho] at hd
  refine ((Nat.dvd_prime hp).mp hd).resolve_right (fun he => ?_)
  have hj (j : A) (hj : j ∈ C) : i = j := by
    have hd' := orbit_dvd hC hj
    rw [he] at hd'
    have hne : j ∉ orbit G a := by
      intro h
      rw [orbit_eq_iff.mpr h,ha] at hd'
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd'
    have ho' := (hor j hne).resolve_left (fun h => hp.not_dvd_one (h ▸ hd'))
    apply one_point hp hC he hi ho hj
    apply htwin i j ho ho'
    intro σ h
    have hσ := hC.smul_eq_of_mem hi (by rw [h];exact hi)
    have hmem : σ • j ∈ C := hσ ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj)
    exact (one_point hp hC he hj ho' hmem (mem_orbit j σ)).symm
  exact hb.not_ge (Set.ncard_le_one_iff_subsingleton.mpr
    (fun j h k h' => (hj j h).symm.trans (hj k h')))
end SunSimple
namespace SunSimple
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] [ht : IsPretransitive G A]
    {p : ℕ} {a : A}

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4000 in
lemma force (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I a).ncard = p-2) (hc : p-2 < Nat.card A) (hn : ¬p ∣ Nat.card A)
    (hor : ∀ i ∉ orbit I a, (orbit I i).ncard = 1 ∨ (orbit I i).ncard = p)
    (hu : ∀ i j : A, (orbit I i).ncard = 1 → (orbit I j).ncard = 1 → i = j)
    (htwin : ∀ i j : A, (orbit I i).ncard = p → (orbit I j).ncard = p →
      (∀ σ : I, σ • i = i → σ • j = j) → j ∈ orbit I i)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hfixed := fun {C : Set A} (hC : IsBlock G C) (hb' : 1 < C.ncard) {i : A}
    (hi : i ∈ C) (hi' : i ∉ orbit I a) =>
      fixed_block hp (by omega) ha hor htwin hC.subgroup hb' hi hi'
  have all (T : Set A) (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : a ∈ T := by
    have hst := hfixed hT hb' hi hi'
    by_contra hnT
    have hdis (j : A) (hj : j ∈ T) : j ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact hnT ((stable hst σ _).mp hj)
    have hz : ∃ z ∈ T, (orbit I z).ncard = 1 := by
      by_contra! hh
      have hd : p ∣ T.ncard := count T (stable hst)
        (fun j hj => (hor j (hdis j hj)).resolve_left (hh j hj))
      exact hn (hd.trans (hT.ncard_dvd_card ⟨i,hi⟩))
    obtain ⟨z,hz,hz'⟩ := hz
    have hrest (j : A) (hj : j ∉ orbit I a) (hj' : j ≠ z) : (orbit I j).ncard = p :=
      (hor j hj).resolve_left (fun h => hj' (hu j z h hz'))
    have hd : p ∣ (T \ {z}).ncard := by
      refine count _ ?_ (fun j hj => hrest j (hdis j hj.1) hj.2)
      intro σ j
      have hσ : σ • z = z := Set.ncard_le_one_iff_subsingleton.mp hz'.le
        (mem_orbit _ _) (mem_orbit_self _)
      have hf : σ • j = z ↔ j = z := by
        conv_lhs => rhs;rw [← hσ]
        exact (MulAction.injective σ).eq_iff
      simp only [Set.mem_sdiff,stable hst,Set.mem_singleton_iff,hf]
    have hcard := Set.ncard_sdiff_singleton_add_one hz
    have hlarge : p-2 < T.ncard := by
      have := Nat.le_of_dvd (by omega : 0 < (T \ {z}).ncard) hd
      omega
    obtain ⟨g,hg⟩ := ht.exists_smul_eq z a
    let C := g • T
    have hC : IsBlock G C := hT.translate g
    have haC : a ∈ C := ⟨z,hz,hg⟩
    have hzC : z ∉ C := fun h => hnT ((hT.smul_eq_of_nonempty ⟨z,h,hz⟩) ▸ haC)
    have hct : C.ncard = T.ncard := Set.ncard_smul_set _ _
    have hne : ¬ C ⊆ orbit I a := fun h => hlarge.not_ge
      (hct ▸ (Set.ncard_le_ncard h).trans ha.le)
    obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hne
    have hst' := hfixed hC (by omega) hj hj'
    have hd' := main_orbit (by omega : 2 < p) ha haC hst'
      (fun k hk h => hrest k h (fun h' => hzC (h' ▸ hk)))
    have h3 : p ∣ 3 := by
      rw [show 3 = C.ncard+2 - (T \ {z}).ncard by omega]
      exact Nat.dvd_sub hd' hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 h3
  have hx : ∃ i, i ∉ orbit I a := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ] at ha
    omega
  obtain ⟨i,hi⟩ := hx
  obtain ⟨T,hT,hiT,hcard⟩ := translate_to hB hb i
  have hbt : 1 < T.ncard := by omega
  have hst := hfixed hT hbt hiT hi
  have hat := all T hT hbt hiT hi
  have htall : T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    by_cases hj : j ∈ orbit I a
    · obtain ⟨σ,rfl⟩ := hj
      exact (stable hst σ a).mpr hat
    obtain ⟨g,hg⟩ := ht.exists_smul_eq i j
    have hj' : j ∈ g • T := ⟨i,hiT,hg⟩
    have hg' := all _ (hT.translate g) (by rw [Set.ncard_smul_set];exact hbt) hj' hj
    exact (hT.smul_eq_of_nonempty ⟨a,hg',hat⟩) ▸ hj'
  rw [htall,Set.ncard_univ] at hcard
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ];exact hcard.le)
end SunSimple
namespace SunSimple
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem primitive {n p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : ¬p ∣ m)
    (hN : n+1 = p*m ∨ n+2 = p*m) (hlt : p-2 < n)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  change Irreducible f at hi
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  obtain ⟨a,ha,_,hor⟩ := SunResidue.clusters hp2 Q hm hN hc x hx he hr ho
  have hd : ¬p ∣ n := by
    intro hd
    rcases hN with h|h
    · exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp (h ▸ dvd_mul_right p m))
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp2
        ((Nat.dvd_add_right hd).mp (h ▸ dvd_mul_right p m))
  have hzero (i : A) (hi : (orbit I i).ncard = 1) : x i ∈ Q := by
    have hne : i ∉ orbit I a := by
      intro h'
      rw [orbit_eq_iff.mpr h',ha] at hi
      omega
    exact ((hor i hne).resolve_right (fun h' => hp.ne_one (h'.symm.trans hi))).1
  have huniq (i j : A) (hi : (orbit I i).ncard = 1) (hj : (orbit I j).ncard = 1) : i = j := by
    have hi' := hzero i hi
    have hn' : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      have h1 := Ideal.pow_mem_of_mem Q hi' (n+2) (by omega)
      rw [hr] at h1
      have h2 := Q.sub_mem (Ideal.mul_mem_left Q (((n+1 : ℕ) : 𝓞 L)+1) hi') h1
      rwa [sub_sub_cancel] at h2
    exact hx (SunBlocks.unique_zero Q (Nat.succ_pos n) hn' _ _ hi' (hzero j hj) (hr i) (hr j))
  have hf := peripheral hp2 Q hm hN hc x hx he hr ho
  refine hnt (Or.inr (force I hp hp3 ha (by rwa [hnat]) (by rwa [hnat])
    (fun i hi => (hor i hi).imp_left And.right) huniq ?_ hblock hb))
  intro i j hi hj ht
  obtain ⟨hi0,hi1,hi2⟩ := hf i hi
  obtain ⟨hj0,hj1,_⟩ := hf j hj
  exact hi2 j (twins hm hN x (fun σ k => he σ.val k) hr i j hi0 hi1 hj0 hj1 hi ht)
end SunSimple
open SunResultantProof
namespace SunTrace
open Polynomial
variable {K : Type*} [Field K]

set_option maxRecDepth 4000 in
theorem coeff_one_prod (s : Multiset K) (hn : ∀ z ∈ s, z ≠ 0) :
    ((s.map fun z => X-C z).prod : K[X]).coeff 1 =
      ((s.map fun z => X-C z).prod : K[X]).coeff 0 *
        (s.map fun z => -z⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons z s ih =>
    have hz := hn z (Multiset.mem_cons_self _ _)
    have hs := ih (fun x hx => hn x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [mul_coeff_one, mul_coeff_zero]
    simp only [coeff_sub, coeff_X_one, coeff_C, one_ne_zero, ↓reduceIte, sub_zero,
      coeff_X_zero, zero_sub]
    rw [hs]
    have hh : -z * -z⁻¹ = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ hz]
    linear_combination -(((s.map fun z => X-C z).prod : K[X]).coeff 0) * hh

set_option maxRecDepth 4000 in
theorem coeff_one_trace {f : K[X]} (hf : f.Splits) (hn : ∀ z ∈ f.roots, z ≠ 0) :
    f.coeff 1 = f.coeff 0 * (f.roots.map fun z => -z⁻¹).sum := by
  conv_lhs => rw [hf.eq_prod_roots]
  conv_rhs => lhs; rw [hf.eq_prod_roots]
  rw [coeff_C_mul, coeff_C_mul, coeff_one_prod _ hn, mul_assoc]
end SunTrace
namespace SunTrace
open Polynomial OeisA217785

set_option maxRecDepth 4000 in
theorem root_bound (n : ℕ) (z : ℂ) (hz : aeval z (polyS n) = 0) :
    1 < ‖z‖^(n+1) * (2*(n:ℝ)+3) := by
  have heval : ((polyS n).map (Int.castRingHom ℂ)).eval z = 0 := by
    simpa [aeval_def, eval_map] using hz
  have hs := congrArg (eval z) (series_sparse ℂ n)
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X, eval_C, heval, mul_zero] at hs
  have he : (1:ℂ) = ((n:ℂ)+2)*z^(n+1) - ((n:ℂ)+1)*z^(n+2) := by linear_combination -hs
  have hc (k : ℕ) : ‖((n:ℂ)+k)‖ = (n:ℝ)+k := by
    rw [← Nat.cast_add, Complex.norm_natCast, Nat.cast_add]
  have hle := norm_sub_le (((n:ℂ)+2)*z^(n+1)) (((n:ℂ)+1)*z^(n+2))
  rw [← he, norm_one, norm_mul, norm_mul, norm_pow, norm_pow,
    show ‖(n:ℂ)+2‖ = (n:ℝ)+2 by simpa using hc 2,
    show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by simpa using hc 1, pow_succ ‖z‖ (n+1)] at hle
  have hu := SunResultantProof.root_norm_lt_one n z hz
  have hpos : 0 < ‖z‖^(n+1) := by
    by_contra! h
    have h0 := le_antisymm h (by positivity)
    norm_num [h0] at hle
  have ht := mul_lt_mul_of_pos_left hu
    (mul_pos (show (0:ℝ) < n+1 by positivity) hpos)
  nlinarith

set_option maxRecDepth 4000 in
def T (a : ℤ[X]) : ℤ :=
  a.coeff 0 * a.nextCoeff - a.leadingCoeff * a.coeff 1

set_option maxRecDepth 4000 in
theorem trace_sums {K : Type} [Field K] (s : Multiset K) :
    s.sum + (s.map fun z => -z⁻¹).sum = - (s.map fun z => z⁻¹-z).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linear_combination ih

set_option maxRecDepth 4000 in
theorem complex_trace_eq {K : Type} [Field K] {f : K[X]} (hf : f.Splits) (hn : ∀ z ∈ f.roots, z ≠ 0) :
    f.coeff 0 * f.nextCoeff - f.leadingCoeff * f.coeff 1 =
      (f.coeff 0 * f.leadingCoeff) * (f.roots.map fun z => z⁻¹-z).sum := by
  rw [hf.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff, coeff_one_trace hf hn]
  have h := trace_sums f.roots
  linear_combination -f.coeff 0 * f.leadingCoeff * h

set_option maxRecDepth 4000 in
theorem real_trace_term_le {z : ℂ} (hz : z ≠ 0) (hr : ‖z‖ ≤ 1) :
    |(z⁻¹-z).re| ≤ ‖z‖⁻¹-‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : 0 < ‖z‖^2 := by positivity
  rw [Complex.sub_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have he : z.re / ‖z‖^2 - z.re = z.re * ((1-‖z‖^2)/‖z‖^2) := by
    field_simp
  have hn : 0 ≤ (1-‖z‖^2)/‖z‖^2 := by
    apply div_nonneg _ hsq.le
    nlinarith [sq_nonneg (1-‖z‖), mul_nonneg hp.le (sub_nonneg.mpr hr)]
  rw [he, abs_mul, abs_of_nonneg hn]
  calc
    _ ≤ ‖z‖ * ((1-‖z‖^2)/‖z‖^2) := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) hn
    _ = _ := by field_simp

set_option maxRecDepth 4000 in
theorem real_sum (s : Multiset ℂ) (f : ℂ → ℂ) :
    ((s.map f).sum).re = (s.map (fun z => (f z).re)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih]

set_option maxRecDepth 4000 in
theorem abs_real_sum_le (s : Multiset ℂ) (f b : ℂ → ℝ)
    (h : ∀ z ∈ s, |f z| ≤ b z) : |(s.map f).sum| ≤ (s.map b).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h z (Multiset.mem_cons_self _ _))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))))

set_option maxRecDepth 4000 in
theorem norm_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih]

set_option maxRecDepth 4000 in
theorem trace_setup {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    ∃ s : Multiset ℂ,
      (∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ 1 < ‖z‖^(n+1)*(2*(n:ℝ)+3)) ∧
      (a.leadingCoeff.natAbs : ℝ) * (s.map norm).prod = 1 ∧
      ((T a).natAbs : ℝ) ≤ (a.leadingCoeff.natAbs : ℝ) *
        (s.map fun z => ‖z‖⁻¹-‖z‖).sum := by
  obtain ⟨b,hb⟩ := ha
  let j := Int.castRingHom ℂ
  let f := a.map j
  have hs : f.Splits := IsAlgClosed.splits _
  have hc : (polyS n).coeff 0 = 1 := by simpa using series_coeff ℤ n 0
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one
    ⟨b.coeff 0, by simpa [hb, coeff_mul] using hc.symm⟩
  have hu : |(a.coeff 0 : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp hunit with h|h <;> simp [h]
  have hzero : ∀ z ∈ f.roots, aeval z (polyS n) = 0 := by
    intro z hz
    have he := (mem_roots'.mp hz).2
    have hav : aeval z a = 0 := by simpa [f,j,IsRoot.def,eval_map,aeval_def] using he
    simp [hb,hav]
  have hroot z (hz : z ∈ f.roots) : 1 < ‖z‖^(n+1)*(2*(n:ℝ)+3) :=
    root_bound n z (hzero z hz)
  have hnonzero z (hz : z ∈ f.roots) : z ≠ 0 := by
    intro h
    have hh := hroot z hz
    norm_num [h, pow_succ] at hh
  have hless z (hz : z ∈ f.roots) : ‖z‖ < 1 :=
    SunResultantProof.root_norm_lt_one n z (hzero z hz)
  have hm i : f.coeff i = (a.coeff i : ℂ) := by exact coeff_map ..
  have hl : f.leadingCoeff = (a.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective Int.cast_injective a
  have ht : f.nextCoeff = (a.nextCoeff : ℂ) := by
    unfold nextCoeff
    rw [natDegree_map_eq_of_injective Int.cast_injective]
    split <;> simp [hm]
  have habs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine ⟨f.roots, fun z hz => ⟨norm_pos_iff.mpr (hnonzero z hz),hless z hz,hroot z hz⟩, ?_, ?_⟩
  · have he := congrArg norm hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
    have h0 : ‖(a.coeff 0 : ℂ)‖ = 1 := by
      rcases Int.isUnit_iff.mp hunit with h|h <;> simp [h]
    rw [hm, h0, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hl,
      Complex.norm_intCast, habs, norm_prod] at he
    exact he.symm
  · have he := congrArg Complex.re (complex_trace_eq hs hnonzero)
    rw [ht, hl, hm, hm] at he
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, mul_zero, zero_mul, sub_zero, zero_add] at he
    rw [real_sum] at he
    have he' : (T a : ℝ) = ((a.coeff 0 : ℝ)*a.leadingCoeff) *
        (f.roots.map fun z => (z⁻¹-z).re).sum := by
      rw [← he, T, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    rw [← habs, he', abs_mul, abs_mul, hu, one_mul, habs]
    exact mul_le_mul_of_nonneg_left
      (abs_real_sum_le _ _ _ (fun z hz => real_trace_term_le (hnonzero z hz) (hless z hz).le))
      (by positivity)

set_option maxRecDepth 4000 in
theorem norm_prod_bounds (s : Multiset ℂ)
    (h : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ 1) :
    0 < (s.map norm).prod ∧ (s.map norm).prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    obtain ⟨h1,h2⟩ := h z (Multiset.mem_cons_self _ _)
    obtain ⟨h3,h4⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    exact ⟨mul_pos h1 h3, mul_le_one₀ h2 h3.le h4⟩

set_option maxRecDepth 4000 in
theorem radial_add {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hr1 : r ≤ 1) (ht1 : t ≤ 1) :
    (r⁻¹-r)+(t⁻¹-t) ≤ (r*t)⁻¹-r*t := by
  have hir : 1 ≤ r⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hr).2 (by simpa using hr1)
  have hit : 1 ≤ t⁻¹ := by rw [← one_div]; exact (le_div_iff₀ ht).2 (by simpa using ht1)
  have hh : (1-r)*(1-t) ≤ (r⁻¹-1)*(t⁻¹-1) := by
    by_cases! hr0 : r⁻¹-1 < 1-r
    · have hr2 : r⁻¹ + r < 2 := by linarith
      have h := mul_lt_mul_of_pos_right hr2 hr
      rw [add_mul, inv_mul_cancel₀ hr.ne'] at h
      nlinarith [sq_nonneg (r-1)]
    · by_cases! ht0 : t⁻¹-1 < 1-t
      · have ht2 : t⁻¹ + t < 2 := by linarith
        have h := mul_lt_mul_of_pos_right ht2 ht
        rw [add_mul, inv_mul_cancel₀ ht.ne'] at h
        nlinarith [sq_nonneg (t-1)]
      · exact mul_le_mul hr0 ht0 (by linarith) (by linarith)
  rw [mul_inv_rev, mul_comm t⁻¹ r⁻¹]
  nlinarith only [hh]

set_option maxRecDepth 4000 in
theorem radial_sum_le_product (s : Multiset ℂ)
    (h : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ 1) :
    (s.map fun z => ‖z‖⁻¹-‖z‖).sum ≤ (s.map norm).prod⁻¹-(s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs x (hx : x ∈ s) := h x (Multiset.mem_cons_of_mem hx)
    have hp := norm_prod_bounds s hs
    exact (add_le_add_right (ih hs) _).trans (radial_add hz.1 hp.1 hz.2 hp.2)

set_option maxRecDepth 4000 in
theorem trace_natAbs_le {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    (T a).natAbs ≤ a.leadingCoeff.natAbs^2-1 := by
  obtain ⟨s, hs, hprod, hbound⟩ := trace_setup ha
  let A := (a.leadingCoeff.natAbs : ℝ)
  let P := (s.map norm).prod
  have hr := radial_sum_le_product s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le⟩)
  have hpp : 0 < P := (norm_prod_bounds s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le⟩)).1
  have hAp : P⁻¹ = A := by
    apply (mul_eq_one_iff_inv_eq₀ hpp.ne').1
    rw [mul_comm]
    exact hprod
  have h := hbound.trans (mul_le_mul_of_nonneg_left hr (show 0 ≤ A by positivity))
  change ((T a).natAbs : ℝ) ≤ A*(P⁻¹-P) at h
  rw [hAp, mul_sub, hprod, ← sq] at h
  have hh : ((T a).natAbs : ℝ)+1 ≤ A^2 := by linarith
  have hnat : (T a).natAbs+1 ≤ a.leadingCoeff.natAbs^2 := by dsimp [A] at hh; exact_mod_cast hh
  omega

set_option maxRecDepth 4000 in
theorem radial_log {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hc : r⁻¹ ≤ C) :
    r⁻¹-r ≤ (1+C)*(-Real.log r) := by
  have hl := Real.log_le_sub_one_of_pos hr
  have hn : 0 ≤ 1 + r⁻¹ := by positivity
  calc
    r⁻¹-r = (1+r⁻¹)*(1-r) := by field_simp; ring
    _ ≤ (1+C)*(-Real.log r) := by
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [inv_pos.mpr hr])

set_option maxRecDepth 4000 in
theorem radial_sum_le_log (s : Multiset ℂ) (C : ℝ)
    (h : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ ‖z‖⁻¹ ≤ C) :
    (s.map fun z => ‖z‖⁻¹-‖z‖).sum ≤ (1+C)*(-Real.log (s.map norm).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs x (hx : x ∈ s) := h x (Multiset.mem_cons_of_mem hx)
    have ht := (norm_prod_bounds s (fun z hz => ⟨(hs z hz).1,(hs z hz).2.1⟩)).1
    rw [Real.log_mul hz.1.ne' ht.ne']
    have hh := add_le_add (radial_log hz.1 hz.2.1 hz.2.2) (ih hs)
    linarith only [hh]

set_option maxRecDepth 4000 in
theorem trace_natAbs_le_log {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (C : ℝ) (hC : 0 < C) (hsize : (C⁻¹)^(n+1)*(2*(n:ℝ)+3) ≤ 1) :
    ((T a).natAbs : ℝ) ≤ (1+C)*(a.leadingCoeff.natAbs : ℝ)*Real.log a.leadingCoeff.natAbs := by
  obtain ⟨s, hs, hprod, hbound⟩ := trace_setup ha
  let A := (a.leadingCoeff.natAbs : ℝ)
  let P := (s.map norm).prod
  have hrad z (hz : z ∈ s) : ‖z‖⁻¹ ≤ C := by
    have hh := hs z hz
    have hl : C⁻¹ ≤ ‖z‖ := by
      by_contra! h
      have h' := pow_le_pow_left₀ (norm_nonneg z) h.le (n+1)
      have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*(n:ℝ)+3 by positivity)
      exact (not_le_of_gt hh.2.2) (h''.trans hsize)
    simpa using inv_anti₀ (inv_pos.mpr hC) hl
  have hr := radial_sum_le_log s C (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le, hrad z hz⟩)
  have hpp : 0 < P := (norm_prod_bounds s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le⟩)).1
  have hAp : P⁻¹ = A := by
    apply (mul_eq_one_iff_inv_eq₀ hpp.ne').1
    rw [mul_comm]
    exact hprod
  have hl : -Real.log P = Real.log A := by rw [← hAp, Real.log_inv]
  have h := hbound.trans (mul_le_mul_of_nonneg_left hr (show 0 ≤ A by positivity))
  change ((T a).natAbs : ℝ) ≤ A*((1+C)*(-Real.log P)) at h
  rw [hl, mul_left_comm, ← mul_assoc] at h
  exact h

set_option maxRecDepth 4000 in
theorem nextCoeff_mul_int (a b : ℤ[X]) :
    (a*b).nextCoeff = a.nextCoeff*b.leadingCoeff + a.leadingCoeff*b.nextCoeff := by
  rw [← coeff_one_reverse, reverse_mul_of_domain, mul_coeff_one,
    coeff_one_reverse, coeff_one_reverse, coeff_zero_reverse, coeff_zero_reverse, add_comm]

set_option maxRecDepth 4000 in
theorem trace_mul (a b : ℤ[X]) :
    SunTrace.T (a*b) =
      (b.coeff 0*b.leadingCoeff)*SunTrace.T a +
      (a.coeff 0*a.leadingCoeff)*SunTrace.T b := by
  simp only [SunTrace.T, mul_coeff_zero, nextCoeff_mul_int, leadingCoeff_mul, mul_coeff_one]
  ring

set_option maxRecDepth 4000 in
theorem nextCoeff_sun {n : ℕ} (hn : 0 < n) : (polyS n).nextCoeff = n := by
  unfold nextCoeff
  rw [SunResultantProof.sunDegree, if_neg (by omega : n ≠ 0)]
  have hh := series_coeff ℤ n (n-1)
  rw [show Int.castRingHom ℤ = RingHom.id ℤ by ext i; simp, map_id,
    if_pos (by omega : n-1≤n)] at hh
  have he : ((n-1 : ℕ) : ℤ)+1=n := by omega
  rwa [he] at hh

set_option maxRecDepth 4000 in
theorem trace_sun {n : ℕ} (hn : 0 < n) : SunTrace.T (polyS n) = -((n:ℤ)+2) := by
  have hc (k : ℕ) (hk : k ≤ n) : (polyS n).coeff k = (k:ℤ)+1 := by
    have h := series_coeff ℤ n k
    rw [show Int.castRingHom ℤ = RingHom.id ℤ by ext i; simp, map_id, if_pos hk] at h
    exact h
  rw [SunTrace.T, hc 0 (Nat.zero_le _), hc 1 hn, nextCoeff_sun hn, leadingCoeff,
    SunResultantProof.sunDegree, hc n le_rfl]
  push_cast
  ring
end SunTrace
namespace SunTrace
open Polynomial NumberField
open scoped Classical
variable {A L : Type} [Field L] [NumberField L]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
lemma data (a : ℤ[X]) (ha : a ≠ 0) (s : Finset A) (hc : s.card = a.natDegree)
    (z : A → L) (hz : Function.Injective z) (hz' : ∀ i : A, z i ≠ 0)
    (h : ∀ i ∈ s, aeval (z i) (a.map (Int.castRingHom ℚ)) = 0)
    (x : A → 𝓞 L) (hxi : ∀ i, (x i : L) = (z i)⁻¹) :
    ∃ y : A → 𝓞 L, (∀ i ∈ s, x i*y i = a.leadingCoeff) ∧
      (T a : 𝓞 L) = (a.coeff 0 : 𝓞 L)*∑ i ∈ s, ((a.leadingCoeff : 𝓞 L)*x i-y i) := by
  have he (i : A) (hi : i ∈ s) : aeval (z i) a = 0 := by
    have hh := h i hi
    rwa [aeval_def,eval₂_map,show (algebraMap ℚ L).comp (Int.castRingHom ℚ) =
      Int.castRingHom L by ext;simp] at hh
  let f := a.map (Int.castRingHom L)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr ha
  have hd : f.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hh : s.val.map z = f.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Multiset.Nodup.map hz s.nodup)).mpr
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hu
      apply (mem_roots hf).mpr
      simpa [IsRoot.def,f,eval_map,aeval_def] using he i hi
    · rw [Multiset.card_map,← Finset.card_def,hc,← hd]
      exact card_roots' _
  have hsp : f.Splits := splits_iff_card_roots.mpr (by
    rw [← hh,Multiset.card_map,← Finset.card_def,hc,hd])
  have hn : ∀ r ∈ f.roots, r ≠ 0 := by
    rw [← hh]
    intro r hr
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hr
    exact hz' i
  have hval : ∀ i : A, ∃ y : 𝓞 L, (y : L) = if i ∈ s then a.leadingCoeff * z i else 0 := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨⟨_,isIntegral_leadingCoeff_smul a (z i) (he i hi)⟩,by simp [hi,Algebra.smul_def]⟩
    exact ⟨0,by simp [hi]⟩
  choose y hy0 using hval
  have hy (i : A) (hi : i ∈ s) := (hy0 i).trans (if_pos hi)
  refine ⟨y,fun i hi => ?_,?_⟩
  · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul,map_intCast]
    change (x i : L)*(y i : L) = _
    rw [hxi,hy i hi,mul_left_comm,inv_mul_cancel₀ (hz' i),mul_one]
  have hnext : f.nextCoeff = (a.nextCoeff : L) := by
    unfold nextCoeff
    rw [hd]
    split <;> simp [f,coeff_map]
  have ht := complex_trace_eq hsp hn
  have hlead : f.leadingCoeff = (a.leadingCoeff : L) :=
    leadingCoeff_map_of_injective Int.cast_injective a
  have hcoeff (k) : f.coeff k = (a.coeff k : L) := coeff_map ..
  rw [hcoeff,hnext,hlead,hcoeff,← hh,Multiset.map_map] at ht
  apply FaithfulSMul.algebraMap_injective (𝓞 L) L
  rw [map_intCast,map_mul,map_intCast,map_sum,T,Int.cast_sub,Int.cast_mul,Int.cast_mul,ht,mul_assoc]
  congr 1
  change (a.leadingCoeff : L) * (∑ i ∈ s, ((z i)⁻¹-z i)) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sub,map_mul,map_intCast]
  change _ = (a.leadingCoeff : L)*(x i : L)-(y i : L)
  rw [hxi,hy i hi,mul_sub]
end SunTrace
namespace SunTrace
open MulAction Finset
open scoped Classical
variable {G A K : Type} [Group G] [Fintype A] [MulAction G A] [Field K]
  {p : ℕ} [CharP K p]

set_option maxRecDepth 4000 in
lemma orbit_sum (s : Set A) (u : A → K)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hu : ∀ (σ : G) (i : A), u (σ • i) = u i)
    (hc : ∀ i ∈ s, u i ≠ 0 → p ∣ (orbit G i).ncard) :
    ∑ i ∈ s.toFinset, u i = 0 := by
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    have h0 : ∑ i ∈ (orbit G a).toFinset, u i = 0 := by
      rw [sum_congr rfl (g := fun _ => u a) (by
        intro i hi
        obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hi
        exact hu σ a),sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card']
      by_cases hh : u a = 0
      · rw [hh,mul_zero]
      rw [(CharP.cast_eq_zero_iff K p _).mpr (hc a ha hh),zero_mul]
    have hs : (orbit G a).toFinset ⊆ s.toFinset := by simpa using hsub
    rw [← sum_sdiff hs,h0,add_zero]
    refine Eq.trans (sum_congr ?_ (fun i _ => rfl)) (ih _ (Set.ncard_lt_ncard hlt) ?_ (fun i hi => hc i hi.1))
    · ext;simp
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff,orbit_smul,orbit_eq_iff]
    simp only [Set.mem_sdiff,hinv,h]
end SunTrace

end
