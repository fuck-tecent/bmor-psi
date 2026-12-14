import Mathlib

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardLocalFactors
open Polynomial Finset
open scoped Polynomial Classical

noncomputable def coeffPoly {K : Type*} [Field K] {m : ℕ} (a : Fin m → K) : K[X] :=
  ((degreeLTEquiv K m).symm a).val

theorem coeffPoly_eq_sum {K : Type*} [Field K] {m : ℕ} (a : Fin m → K) :
    coeffPoly a = ∑ i : Fin m, C (a i) * X ^ (i : ℕ) := by
  simp only [C_mul_X_pow_eq_monomial]
  rfl

private lemma mul_mem_lt_iff {K : Type*} [Field K] (m : ℕ) {h : K[X]} (hh : h ≠ 0) (g : K[X]) :
    h*g ∈ degreeLT K m ↔ g ∈ degreeLT K (m - h.natDegree) := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [mem_degreeLT, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hh hg),
      ← natDegree_lt_iff_degree_lt hg, natDegree_mul hh hg]
    omega

private noncomputable def multiplesEquiv {K : Type*} [Field K] (m : ℕ) {h : K[X]} (hh : h ≠ 0) :
    degreeLT K (m - h.natDegree) ≃ {a : Fin m → K // h ∣ coeffPoly a} := by
  let M (g : degreeLT K (m - h.natDegree)) : degreeLT K m :=
    ⟨h * g.val, (mul_mem_lt_iff m hh g.val).mpr g.property⟩
  let f (g : degreeLT K (m - h.natDegree)) : {a : Fin m → K // h ∣ coeffPoly a} :=
    ⟨degreeLTEquiv K m (M g), by
      unfold coeffPoly
      rw [LinearEquiv.symm_apply_apply]
      exact dvd_mul_right _ _⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro g₁ g₂ he
    have hvec : degreeLTEquiv K m (M g₁) = degreeLTEquiv K m (M g₂) := congrArg Subtype.val he
    have hprod : h * g₁.val = h * g₂.val := congrArg Subtype.val ((degreeLTEquiv K m).injective hvec)
    exact Subtype.ext (mul_left_cancel₀ hh hprod)
  · rintro ⟨a,ha⟩
    obtain ⟨g,hg⟩ := ha
    have hdeg : h * g ∈ degreeLT K m := hg ▸ ((degreeLTEquiv K m).symm a).property
    let G : degreeLT K (m - h.natDegree) := ⟨g,(mul_mem_lt_iff m hh g).mp hdeg⟩
    refine ⟨G, Subtype.ext ?_⟩
    change degreeLTEquiv K m (M G) = a
    apply (degreeLTEquiv K m).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext hg.symm

theorem card_divisible_vectors {K : Type*} [Field K] [Fintype K] (m : ℕ) (h : K[X]) (hh : h ≠ 0) :
    ((univ : Finset (Fin m → K)).filter (fun a => h ∣ coeffPoly a)).card =
      (Fintype.card K) ^ (m - h.natDegree) := by
  classical
  let e := (degreeLTEquiv K (m - h.natDegree)).symm.toEquiv.trans (multiplesEquiv m hh)
  simpa only [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] using (Fintype.card_congr e).symm

theorem monic_divisible_mod_p (p : ℕ) [Fact p.Prime] (m : ℕ) (h : (ZMod p)[X]) (hh : h.Monic) :
    ((univ : Finset (Fin m → ZMod p)).filter (fun a => h ∣ coeffPoly a)).card =
      p ^ (m - min m h.natDegree) := by
  rw [card_divisible_vectors m h hh.ne_zero, ZMod.card]
  congr 1
  omega

theorem divisible_iff_zero_vector {K : Type*} [Field K] {m : ℕ} {h : K[X]}
    (hh : h ≠ 0) (hm : m ≤ h.natDegree) (a : Fin m → K) : h ∣ coeffPoly a ↔ a = 0 := by
  constructor
  · rintro ⟨g, hg⟩
    have hprod : h * g ∈ degreeLT K m := hg ▸ ((degreeLTEquiv K m).symm a).property
    have htrunc := mem_degreeLT.mp ((mul_mem_lt_iff m hh g).mp hprod)
    have hz : g = 0 := by
      by_contra hg0
      have hl := (natDegree_lt_iff_degree_lt hg0).mpr htrunc
      omega
    have hzero : coeffPoly a = 0 := by simpa only [hz, mul_zero] using hg
    apply (degreeLTEquiv K m).symm.injective
    rw [map_zero]
    exact Subtype.ext hzero
  · rintro rfl
    simp [coeffPoly]

theorem card_vanishing_on {K : Type*} [Field K] [Fintype K] (m : ℕ) (T : Finset K) :
    ((univ : Finset (Fin m → K)).filter (fun a => ∀ r ∈ T, (coeffPoly a).eval r = 0)).card =
      (Fintype.card K) ^ (m - T.card) := by
  classical
  let h : K[X] := ∏ r ∈ T, (X - C r)
  have h0 : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => X_sub_C_ne_zero r
  have ht : h.natDegree = T.card := by
    simpa only [h, natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] using
      (natDegree_prod_of_monic (s := T) (f := fun r => X - C r) (fun r _ => monic_X_sub_C r))
  have he : ((univ : Finset (Fin m → K)).filter (fun a => ∀ r ∈ T, (coeffPoly a).eval r = 0)) =
      univ.filter (fun a => h ∣ coeffPoly a) := by
    apply filter_congr
    intro a _
    constructor
    · intro ha
      refine Finset.prod_dvd_of_coprime (fun r _ s _ hrs => ?_) (fun r hr => dvd_iff_isRoot.mpr (ha r hr))
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hrs).isUnit
    · intro ha r hr
      exact dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem (fun r => X - C r) hr).trans ha)
  rw [he, card_divisible_vectors m h h0, ht]

theorem card_two_roots {K : Type*} [Field K] [Fintype K] (m : ℕ) {r s : K} (hrs : r ≠ s) :
    ((univ : Finset (Fin m → K)).filter (fun a => (coeffPoly a).eval r = 0 ∧ (coeffPoly a).eval s = 0)).card =
      (Fintype.card K) ^ (m - 2) := by
  classical
  let h : K[X] := (X - C r) * (X - C s)
  have h0 : h ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) (X_sub_C_ne_zero s)
  have hdeg : h.natDegree = 2 := by
    simp only [h, natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero s), natDegree_X_sub_C]
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hrs).isUnit
  have hfilter : ((univ : Finset (Fin m → K)).filter (fun a => (coeffPoly a).eval r = 0 ∧ (coeffPoly a).eval s = 0)) =
      univ.filter (fun a => h ∣ coeffPoly a) := by
    apply filter_congr
    intro a _
    change (IsRoot (coeffPoly a) r ∧ IsRoot (coeffPoly a) s) ↔ h ∣ coeffPoly a
    rw [← dvd_iff_isRoot, ← dvd_iff_isRoot]
    exact ⟨fun ha => hcop.mul_dvd ha.1 ha.2, fun ha =>
      ⟨(dvd_mul_right _ _).trans ha,(dvd_mul_left _ _).trans ha⟩⟩
  rw [hfilter, card_divisible_vectors m h h0, hdeg]

theorem two_root_count_mod_p (p : ℕ) [Fact p.Prime] (m : ℕ) {r s : ZMod p} (hrs : r ≠ s) :
    ((univ : Finset (Fin m → ZMod p)).filter (fun a => (coeffPoly a).eval r = 0 ∧ (coeffPoly a).eval s = 0)).card =
      p ^ (m - 2) := by
  have h := card_two_roots (K := ZMod p) m hrs
  rw [ZMod.card] at h
  convert! h using 1
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and]

end MaynardLocalFactors

namespace MaynardLocalDensity
open Polynomial Finset MaynardLocalFactors UniqueFactorizationMonoid
open scoped Polynomial Classical

noncomputable def badVectors {K : Type*} [Field K] [Fintype K] (m : ℕ) (f : K[X]) : Finset (Fin m → K) :=
  univ.filter fun a => ∃ h : K[X], Irreducible h ∧ h ∣ f ∧ h ∣ coeffPoly a

private theorem union_overlap {ι α : Type*} [DecidableEq α] (I : Finset ι) (A : ι → Finset α)
    (u : ℕ) (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (A i ∩ A j).card ≤ u) :
    (∑ i ∈ I, (A i).card) ≤ (I.biUnion A).card + I.card^2 * u := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have ho : ∀ j ∈ I, (A i ∩ A j).card ≤ u := fun j hj =>
      h i (mem_insert_self i I) j (mem_insert_of_mem hj) (fun he => hi (he ▸ hj))
    have hrec := ih (fun b hb c hc => h b (mem_insert_of_mem hb) c (mem_insert_of_mem hc))
    have hsub : A i ∩ I.biUnion A ⊆ I.biUnion (fun j => A i ∩ A j) := by
      intro a ha
      obtain ⟨hai,hau⟩ := mem_inter.mp ha
      obtain ⟨j,hj,haj⟩ := mem_biUnion.mp hau
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hai,haj⟩⟩
    have hov : (A i ∩ I.biUnion A).card ≤ I.card * u := by
      calc
        _ ≤ _ := card_le_card hsub
        _ ≤ ∑ j ∈ I, (A i ∩ A j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ I, u := sum_le_sum ho
        _ = _ := by simp
    have hU := card_union_add_card_inter (A i) (I.biUnion A)
    rw [sum_insert hi, biUnion_insert, card_insert_of_notMem hi]
    nlinarith

private theorem factors_card_le {K : Type*} [Field K] (f : K[X]) :
    (normalizedFactors f).toFinset.card ≤ f.natDegree := by
  classical
  have haux : ∀ (L : Multiset K[X]), (∀ h ∈ L, 1 ≤ h.natDegree) → L.card ≤ (L.map natDegree).sum := by
    intro L
    induction L using Multiset.induction_on with
    | empty => simp
    | cons h L ih =>
      intro hpos
      have hn := hpos h (Multiset.mem_cons_self ..)
      have ht := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  exact (Multiset.toFinset_card_le _).trans ((haux _
    (fun h hh => (irreducible_of_normalized_factor h hh).natDegree_pos)).trans_eq
    (sum_natDegree_normalizedFactors f))

noncomputable def rootEvent {K : Type*} [Field K] [Fintype K] (m : ℕ) (r : K) : Finset (Fin m → K) :=
  univ.filter fun a => (coeffPoly a).eval r = 0

private theorem root_card {K : Type*} [Field K] [Fintype K] (m : ℕ) (r : K) :
    (rootEvent m r).card = (Fintype.card K)^(m-1) := by
  classical
  simpa [rootEvent] using card_vanishing_on m ({r} : Finset K)

private theorem two_root_card {K : Type*} [Field K] [Fintype K] (m : ℕ) {r s : K} (hrs : r ≠ s) :
    (rootEvent m r ∩ rootEvent m s).card = (Fintype.card K)^(m-2) := by
  classical
  have hs : rootEvent m r ∩ rootEvent m s =
    univ.filter (fun a : Fin m → K => (coeffPoly a).eval r = 0 ∧ (coeffPoly a).eval s = 0) := by
    ext a
    simp [rootEvent]
  rw [hs, card_two_roots m hrs]

noncomputable def distinctRoots {K : Type*} [Field K] (f : K[X]) : Finset K := f.roots.toFinset

private theorem root_union_subset {K : Type*} [Field K] [Fintype K] {f : K[X]} (m : ℕ) :
    (distinctRoots f).biUnion (rootEvent m) ⊆ badVectors m f := by
  classical
  intro a ha
  obtain ⟨r,hr,ha⟩ := mem_biUnion.mp ha
  have hroot := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
  exact mem_filter.mpr ⟨mem_univ _, X - C r, irreducible_X_sub_C r, dvd_iff_isRoot.mpr hroot,
    dvd_iff_isRoot.mpr (mem_filter.mp ha).2⟩

private theorem lower_comparison {K : Type*} [Field K] [Fintype K] (m : ℕ) (f : K[X]) :
    (distinctRoots f).card * (Fintype.card K)^(m-1) ≤
      (badVectors m f).card + f.natDegree^2 * (Fintype.card K)^(m-2) := by
  classical
  let R := distinctRoots f
  have hO := union_overlap R (rootEvent m) ((Fintype.card K)^(m-2))
    (fun _ _ _ _ h => (two_root_card m h).le)
  have hcard : R.card ≤ f.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
  calc
    _ = ∑ r ∈ R, (rootEvent m r).card := by simp [R,root_card]
    _ ≤ _ := hO
    _ ≤ _ := Nat.add_le_add (card_le_card (root_union_subset m))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 2))

private theorem upper_comparison {K : Type*} [Field K] [Fintype K] (m : ℕ) {f : K[X]} (hf : f ≠ 0) :
    (badVectors m f).card ≤ (distinctRoots f).card * (Fintype.card K)^(m-1) +
      f.natDegree * (Fintype.card K)^(m-2) := by
  classical
  let R := distinctRoots f
  let H := (normalizedFactors f).toFinset.filter (fun h => 2 ≤ h.natDegree)
  let A (h : K[X]) := (univ : Finset (Fin m → K)).filter (fun a => h ∣ coeffPoly a)
  have hsub : badVectors m f ⊆ R.biUnion (rootEvent m) ∪ H.biUnion A := by
    intro a ha
    obtain ⟨h,hirr,hf',hga⟩ := (mem_filter.mp ha).2
    obtain ⟨u,hu,hsim⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hf'
    obtain ⟨hui,hum,huf⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hu
    have hug : u ∣ coeffPoly a := hsim.symm.dvd.trans hga
    by_cases hdeg : 2 ≤ u.natDegree
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hu,hdeg⟩,
        mem_filter.mpr ⟨mem_univ _,hug⟩⟩)
    · have h1 : u.natDegree = 1 := by have := hui.natDegree_pos; omega
      let r := -(u.coeff 0)
      have hx : u = X - C r := by simpa only [r, map_neg, sub_neg_eq_add] using hum.eq_X_add_C h1
      rw [hx] at huf hug
      exact mem_union_left _ (mem_biUnion.mpr ⟨r,Multiset.mem_toFinset.mpr ((mem_roots hf).mpr (dvd_iff_isRoot.mp huf)),
        mem_filter.mpr ⟨mem_univ _,dvd_iff_isRoot.mp hug⟩⟩)
  have hhigh (h : K[X]) (hh : h ∈ H) : (A h).card ≤ (Fintype.card K)^(m-2) := by
    obtain ⟨hmem,h2⟩ := mem_filter.mp hh
    have hi := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hmem)
    dsimp only [A]
    rw [card_divisible_vectors m h hi.1.ne_zero]
    exact Nat.pow_le_pow_right (Fintype.card_pos : 0 < Fintype.card K) (by omega)
  have hhc : H.card ≤ f.natDegree := (card_le_card (filter_subset _ _)).trans (factors_card_le f)
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le (R.biUnion (rootEvent m)) (H.biUnion A)
    _ ≤ (∑ r ∈ R, (rootEvent m r).card) + ∑ h ∈ H, (A h).card := Nat.add_le_add card_biUnion_le card_biUnion_le
    _ ≤ (∑ r ∈ R, (rootEvent m r).card) + ∑ _h ∈ H, (Fintype.card K)^(m-2) :=
      Nat.add_le_add_left (sum_le_sum hhigh) _
    _ = R.card * (Fintype.card K)^(m-1) + H.card * (Fintype.card K)^(m-2) := by simp [root_card]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hhc) _

theorem local_density_comparisons {K : Type*} [Field K] [Fintype K] (m : ℕ) {f : K[X]} (hf : f ≠ 0) :
    ((distinctRoots f).card * (Fintype.card K)^(m-1) ≤
      (badVectors m f).card + f.natDegree^2 * (Fintype.card K)^(m-2)) ∧
    ((badVectors m f).card ≤ (distinctRoots f).card * (Fintype.card K)^(m-1) +
      f.natDegree * (Fintype.card K)^(m-2)) := ⟨lower_comparison m f, upper_comparison m hf⟩

theorem local_density_error (p : ℕ) [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) (hf : f.Monic) :
    |((badVectors m f).card : ℝ) - ((distinctRoots f).card : ℝ) * (p : ℝ)^(m-1)| ≤
      ((f.natDegree : ℝ) + (f.natDegree : ℝ)^2) * (p : ℝ)^(m-2) := by
  obtain ⟨hl,hu⟩ := local_density_comparisons m hf.ne_zero
  rw [ZMod.card] at hl hu
  have L : ((distinctRoots f).card : ℝ) * (p : ℝ)^(m-1) ≤ ((badVectors m f).card : ℝ) + (f.natDegree : ℝ)^2 * (p : ℝ)^(m-2) := by exact_mod_cast hl
  have U : ((badVectors m f).card : ℝ) ≤ ((distinctRoots f).card : ℝ) * (p : ℝ)^(m-1) + (f.natDegree : ℝ) * (p : ℝ)^(m-2) := by exact_mod_cast hu
  have hn : (0 : ℝ) ≤ (f.natDegree : ℝ) * (p : ℝ)^(m-2) := by positivity
  have hs : (0 : ℝ) ≤ (f.natDegree : ℝ)^2 * (p : ℝ)^(m-2) := by positivity
  rw [add_mul, abs_le]
  constructor <;> linarith

end MaynardLocalDensity
