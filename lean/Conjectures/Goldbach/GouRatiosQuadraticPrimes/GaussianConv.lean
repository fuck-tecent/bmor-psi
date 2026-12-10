import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.GaussianArith

/-!
# Gaussian Möbius, von Mangoldt, and Dirichlet convolution identities

Unique factorization on canonical first-quadrant Gaussian integers `Q1`,
giving:
1. The Dirichlet inverse `M_k(s) * L_k(s) = 1` on `Re s > 1`, yielding a uniform
   lower bound `1 / 4 ≤ ‖L_k(2 + iv)‖` independent of `k` and `v`.
2. The logarithmic derivative series `-L_k'(s) / L_k(s) = ∑'_{w : Q1} Λ_F(w) ξ_k(w) (Nw)^(-s)`
   on `Re s > 1`, and a uniform bound on `Re s ≥ 2`.
3. The quadratic-prime identification `lambdaQ1 ⟨n, 1⟩ = vonMangoldt (n^2 + 1)` for `n ≥ 2`.
-/

namespace GouQuadPrimes

open Complex Filter Topology
open scoped Classical

/-- Canonical identity element in `Q1`. -/
def oneQ1 : Q1 := ⟨1, ⟨by decide, by decide⟩⟩

/-- Canonical multiplication on `Q1`, normalizing the product back into `Q1`. -/
def mulQ1 (x y : Q1) : Q1 :=
  ⟨normQ1 (x.1 * y.1), normQ1_isQ1 (mul_ne_zero (isQ1_ne_zero x.2) (isQ1_ne_zero y.2))⟩

lemma normQ1_one : normQ1 1 = 1 := normQ1_eq_self oneQ1.2

lemma normQ1_associated_mul (x y : Q1) : Associated (mulQ1 x y).1 (x.1 * y.1) :=
  normQ1_associated (mul_ne_zero (isQ1_ne_zero x.2) (isQ1_ne_zero y.2))

lemma mulQ1_norm (x y : Q1) : (mulQ1 x y).1.norm = x.1.norm * y.1.norm := by
  obtain ⟨u, hu⟩ := normQ1_associated_mul x y
  have h1 := congrArg Zsqrtd.norm hu
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, (isUnit_iff_norm_eq_one _).mp u.isUnit, mul_one] at h1
  exact h1

lemma mulQ1_natAbs_norm (x y : Q1) :
    (mulQ1 x y).1.norm.natAbs = x.1.norm.natAbs * y.1.norm.natAbs := by
  have h := mulQ1_norm x y
  have h1 : ((mulQ1 x y).1.norm.natAbs : ℤ) = (x.1.norm.natAbs : ℤ) * (y.1.norm.natAbs : ℤ) := by
    rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
      GaussianInt.abs_natCast_norm, h]
  exact_mod_cast h1

lemma xiChar_mulQ1 (k : ℕ) (x y : Q1) :
    xiChar k (mulQ1 x y).1 = xiChar k x.1 * xiChar k y.1 := by
  obtain ⟨u, hu⟩ := (normQ1_associated_mul x y).symm
  rw [← hu, mul_comm, xiChar_unit_mul k u.isUnit, xiChar_mul]

lemma mulQ1_comm (x y : Q1) : mulQ1 x y = mulQ1 y x := by
  apply Subtype.ext
  exact isQ1_eq_of_associated (mulQ1 x y).2 (mulQ1 y x).2
    ((normQ1_associated_mul x y).trans (by rw [mul_comm]; exact (normQ1_associated_mul y x).symm))

lemma mulQ1_assoc (x y z : Q1) : mulQ1 (mulQ1 x y) z = mulQ1 x (mulQ1 y z) := by
  apply Subtype.ext
  have h1 : Associated (mulQ1 (mulQ1 x y) z).1 (x.1 * y.1 * z.1) :=
    (normQ1_associated_mul (mulQ1 x y) z).trans
      ((normQ1_associated_mul x y).mul_right z.1)
  have h2 : Associated (mulQ1 x (mulQ1 y z)).1 (x.1 * (y.1 * z.1)) :=
    (normQ1_associated_mul x (mulQ1 y z)).trans
      ((normQ1_associated_mul y z).mul_left x.1)
  exact isQ1_eq_of_associated (mulQ1 (mulQ1 x y) z).2 (mulQ1 x (mulQ1 y z)).2
    (h1.trans (by rw [mul_assoc]; exact h2.symm))

lemma oneQ1_mulQ1 (x : Q1) : mulQ1 oneQ1 x = x := by
  apply Subtype.ext
  simpa [mulQ1, oneQ1] using normQ1_eq_self x.2

lemma mulQ1_oneQ1 (x : Q1) : mulQ1 x oneQ1 = x := by
  rw [mulQ1_comm, oneQ1_mulQ1]

lemma mulQ1_left_cancel {x y₁ y₂ : Q1} (h : mulQ1 x y₁ = mulQ1 x y₂) : y₁ = y₂ := by
  have hass : Associated (x.1 * y₁.1) (x.1 * y₂.1) :=
    (normQ1_associated_mul x y₁).symm.trans (by rw [h]; exact normQ1_associated_mul x y₂)
  obtain ⟨u, hu⟩ := hass
  have heq : y₁.1 * (u : GaussianInt) = y₂.1 := by
    apply mul_left_cancel₀ (isQ1_ne_zero x.2)
    simpa [mul_assoc] using hu
  exact Subtype.ext (isQ1_eq_of_associated y₁.2 y₂.2 ⟨u, heq⟩)

/-- Explicit finite box of `Q1` points with `1 ≤ re ≤ M` and `0 ≤ im ≤ M`. -/
def boxQ1 (M : ℕ) : Finset Q1 :=
  ((Finset.Icc (1 : ℤ) (M : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (M : ℤ))).attach.map
    ⟨fun p => ⟨⟨p.1.1, p.1.2⟩, by
        have h := Finset.mem_product.mp p.2
        exact ⟨(Finset.mem_Icc.mp h.1).1, (Finset.mem_Icc.mp h.2).1⟩⟩,
     by
       intro p₁ p₂ h
       apply Subtype.ext
       have h' := congrArg Subtype.val h
       exact Prod.ext (congrArg Zsqrtd.re h') (congrArg Zsqrtd.im h')⟩

lemma mem_boxQ1_of_norm_le {M : ℕ} {w : Q1} (hM : w.1.norm ≤ (M : ℤ)) : w ∈ boxQ1 M := by
  have hre_le : w.1.re ≤ (M : ℤ) := by
    have hsq : w.1.re ^ 2 ≤ (M : ℤ) := by
      rw [norm_gaussian_eq] at hM; nlinarith [sq_nonneg w.1.im]
    nlinarith [w.2.1]
  have him_le : w.1.im ≤ (M : ℤ) := by
    have hsq : w.1.im ^ 2 ≤ (M : ℤ) := by
      rw [norm_gaussian_eq] at hM; nlinarith [sq_nonneg w.1.re]
    nlinarith [w.2.2]
  simp only [boxQ1, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and,
    Subtype.exists]
  refine ⟨(w.1.re, w.1.im), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨w.2.1, hre_le⟩,
      Finset.mem_Icc.mpr ⟨w.2.2, him_le⟩⟩
  · apply Subtype.ext; ext <;> rfl

/-- Finite set of `Q1` divisors of `z : Q1`. -/
noncomputable def divisorsQ1 (z : Q1) : Finset Q1 :=
  (boxQ1 z.1.norm.natAbs).filter (fun d => d.1 ∣ z.1)

lemma mem_divisorsQ1 {z d : Q1} : d ∈ divisorsQ1 z ↔ d.1 ∣ z.1 := by
  simp only [divisorsQ1, Finset.mem_filter, and_iff_right_iff_imp]
  intro hd
  obtain ⟨r, hr⟩ := hd
  have hr0 : r ≠ 0 := by rintro rfl; exact isQ1_ne_zero z.2 (by simpa using hr)
  have hnorm_le : d.1.norm ≤ z.1.norm := by
    have h1 := congrArg Zsqrtd.norm hr
    rw [Zsqrtd.norm_mul] at h1
    have hrn : 1 ≤ r.norm := GaussianInt.norm_pos.mpr hr0
    have hdn : 0 ≤ d.1.norm := GaussianInt.norm_nonneg d.1
    nlinarith
  apply mem_boxQ1_of_norm_le
  rwa [GaussianInt.abs_natCast_norm]

/-- Canonical quotient of `z` by a divisor `d` in `Q1`. -/
noncomputable def quotQ1 (z d : Q1) : Q1 :=
  if h : d.1 ∣ z.1 then
    ⟨normQ1 (Classical.choose h),
      normQ1_isQ1 (by
        intro h0
        apply isQ1_ne_zero z.2
        rw [Classical.choose_spec h, h0, mul_zero])⟩
  else oneQ1

lemma mulQ1_quotQ1 {z d : Q1} (hd : d.1 ∣ z.1) : mulQ1 d (quotQ1 z d) = z := by
  have hspec := Classical.choose_spec hd
  set r := Classical.choose hd
  have hr0 : r ≠ 0 := by intro h0; apply isQ1_ne_zero z.2; rw [hspec, h0, mul_zero]
  have hq : (quotQ1 z d).1 = normQ1 r := by simp [quotQ1, hd, r]
  apply Subtype.ext
  have hass : Associated (mulQ1 d (quotQ1 z d)).1 z.1 :=
    (normQ1_associated_mul d _).trans
      (by rw [hq, hspec]; exact (normQ1_associated hr0).mul_left d.1)
  exact isQ1_eq_of_associated (mulQ1 d (quotQ1 z d)).2 z.2 hass

/-- Dirichlet convolution on `Q1` for absolutely summable series. -/
lemma tsum_mul_tsum_Q1 {f g : Q1 → ℂ}
    (hf : Summable (fun w : Q1 => ‖f w‖)) (hg : Summable (fun w : Q1 => ‖g w‖)) :
    (∑' d : Q1, f d) * (∑' q : Q1, g q) =
      ∑' z : Q1, ∑ d ∈ divisorsQ1 z, f d * g (quotQ1 z d) := by
  have hprod_norm : Summable (fun p : Q1 × Q1 => ‖f p.1 * g p.2‖) := by
    simpa [norm_mul] using hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : Q1 × Q1 => f p.1 * g p.2) := hprod_norm.of_norm
  rw [hf.of_norm.tsum_mul_tsum hg.of_norm hprod]
  let φ : Q1 × Q1 → Q1 := fun p => mulQ1 p.1 p.2
  have hsig_sum : Summable (fun x : Σ z : Q1, { p : Q1 × Q1 // φ p = z } => f x.2.1.1 * g x.2.1.2) :=
    (Equiv.summable_iff (Equiv.sigmaFiberEquiv φ)).mpr hprod
  rw [← Equiv.tsum_eq (Equiv.sigmaFiberEquiv φ)]
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [hsig_sum.tsum_sigma' (fun z => hprod.comp_injective Subtype.val_injective)]
  refine tsum_congr (fun z => ?_)
  let e : { p : Q1 × Q1 // φ p = z } ≃ { d : Q1 // d ∈ divisorsQ1 z } :=
    { toFun := fun p => ⟨p.1.1, mem_divisorsQ1.mpr (by
        obtain ⟨u, hu⟩ := normQ1_associated_mul p.1.1 p.1.2
        have hp : mulQ1 p.1.1 p.1.2 = z := p.2
        rw [hp] at hu
        exact ⟨p.1.2.1 * (u⁻¹ : GaussianIntˣ).1, by
          have := congrArg (· * (u⁻¹ : GaussianIntˣ).1) hu
          simpa [mul_assoc] using this⟩)⟩
      invFun := fun d => ⟨(d.1, quotQ1 z d.1), mulQ1_quotQ1 (mem_divisorsQ1.mp d.2)⟩
      left_inv := by
        rintro ⟨⟨d, q⟩, hp⟩
        apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp
          apply mulQ1_left_cancel (x := d)
          have hp' : mulQ1 d q = z := hp
          rw [hp']
          have hd : d.1 ∣ z.1 := by
            obtain ⟨u, hu⟩ := normQ1_associated_mul d q
            rw [hp'] at hu
            exact ⟨q.1 * (u⁻¹ : GaussianIntˣ).1, by
              have := congrArg (· * (u⁻¹ : GaussianIntˣ).1) hu
              simpa [mul_assoc] using this⟩
          exact mulQ1_quotQ1 hd
      right_inv := by rintro ⟨d, hd⟩; rfl }
  rw [← Equiv.tsum_eq e.symm, tsum_fintype, ← Finset.sum_coe_sort (divisorsQ1 z)]
  rfl

/-- Canonical multiset of irreducible `Q1` factors of `z : Q1`. -/
noncomputable def pfacQ1 (z : Q1) : Multiset Q1 :=
  (UniqueFactorizationMonoid.factors z.1).attach.map (fun p =>
    ⟨normQ1 p.1, normQ1_isQ1 (UniqueFactorizationMonoid.irreducible_of_factor p.1 p.2).ne_zero⟩)

lemma pfacQ1_irreducible {z π : Q1} (hπ : π ∈ pfacQ1 z) : Irreducible π.1 := by
  simp only [pfacQ1, Multiset.mem_map, Multiset.mem_attach, true_and, Subtype.exists] at hπ
  obtain ⟨p, hp, rfl⟩ := hπ
  have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp
  exact ((normQ1_associated hirr.ne_zero).symm.irreducible_iff).mp hirr

private lemma multiset_prod_associated_of_rel {s t : Multiset GaussianInt}
    (h : Multiset.Rel Associated s t) : Associated s.prod t.prod := by
  induction h with
  | zero => exact Associated.refl 1
  | cons hab _ ih =>
    simpa only [Multiset.prod_cons] using Associated.mul_mul hab ih

lemma pfacQ1_prod_associated (z : Q1) :
    Associated ((pfacQ1 z).map Subtype.val).prod z.1 := by
  have hmap : (pfacQ1 z).map Subtype.val =
      (UniqueFactorizationMonoid.factors z.1).attach.map (fun p => normQ1 p.1) := by
    simp [pfacQ1, Multiset.map_map]
  rw [hmap]
  have hrel : Multiset.Rel Associated
      ((UniqueFactorizationMonoid.factors z.1).attach.map (fun p => normQ1 p.1))
      ((UniqueFactorizationMonoid.factors z.1).attach.map Subtype.val) := by
    rw [Multiset.rel_map]
    refine Multiset.rel_refl_of_refl_on (fun p _ => ?_)
    exact normQ1_associated (UniqueFactorizationMonoid.irreducible_of_factor p.1 p.2).ne_zero
  have hprod_rel : Associated
      (((UniqueFactorizationMonoid.factors z.1).attach.map (fun p => normQ1 p.1)).prod)
      ((UniqueFactorizationMonoid.factors z.1).prod) := by
    simpa [Multiset.attach_map_val] using multiset_prod_associated_of_rel hrel
  exact hprod_rel.trans (UniqueFactorizationMonoid.factors_prod (isQ1_ne_zero z.2))

private lemma map_val_prod_ne_zero (M : Multiset Q1) : (M.map Subtype.val).prod ≠ 0 :=
  Multiset.prod_ne_zero (by
    intro h0
    simp only [Multiset.mem_map] at h0
    obtain ⟨w, _, hw⟩ := h0
    exact isQ1_ne_zero w.2 hw)

/-- Product of a multiset of `Q1` elements normalized back into `Q1`. -/
def prodQ1 (M : Multiset Q1) : Q1 :=
  ⟨normQ1 (M.map Subtype.val).prod, normQ1_isQ1 (map_val_prod_ne_zero M)⟩

lemma prodQ1_pfacQ1 (z : Q1) : prodQ1 (pfacQ1 z) = z :=
  Subtype.ext (isQ1_eq_of_associated (prodQ1 (pfacQ1 z)).2 z.2
    ((normQ1_associated (map_val_prod_ne_zero _)).trans (pfacQ1_prod_associated z)))

lemma pfacQ1_eq_of_associated_prod {M : Multiset Q1} (hM : ∀ π ∈ M, Irreducible π.1) {z : Q1}
    (hass : Associated (M.map Subtype.val).prod z.1) : pfacQ1 z = M := by
  have huniq := UniqueFactorizationMonoid.factors_unique (f := (pfacQ1 z).map Subtype.val)
    (g := M.map Subtype.val)
    (by intro p hp; simp only [Multiset.mem_map] at hp; obtain ⟨π, hπ, rfl⟩ := hp; exact pfacQ1_irreducible hπ)
    (by intro p hp; simp only [Multiset.mem_map] at hp; obtain ⟨π, hπ, rfl⟩ := hp; exact hM π hπ)
    ((pfacQ1_prod_associated z).trans hass.symm)
  rw [Multiset.rel_map] at huniq
  have heq : Multiset.Rel Eq (pfacQ1 z) M :=
    huniq.mono (fun x _ y _ hxy => Subtype.ext (isQ1_eq_of_associated x.2 y.2 hxy))
  exact Multiset.rel_eq.mp heq

lemma pfacQ1_prodQ1 {M : Multiset Q1} (hM : ∀ π ∈ M, Irreducible π.1) :
    pfacQ1 (prodQ1 M) = M :=
  pfacQ1_eq_of_associated_prod hM (normQ1_associated (map_val_prod_ne_zero M)).symm

lemma pfacQ1_oneQ1 : pfacQ1 oneQ1 = 0 :=
  pfacQ1_eq_of_associated_prod (M := 0) (by simp) (by simp [oneQ1])

lemma pfacQ1_mulQ1 (x y : Q1) : pfacQ1 (mulQ1 x y) = pfacQ1 x + pfacQ1 y := by
  refine pfacQ1_eq_of_associated_prod (fun π hπ => ?_) ?_
  · rcases Multiset.mem_add.mp hπ with h | h <;> exact pfacQ1_irreducible h
  · rw [Multiset.map_add, Multiset.prod_add]
    exact (Associated.mul_mul (pfacQ1_prod_associated x) (pfacQ1_prod_associated y)).trans
      (normQ1_associated_mul x y).symm

lemma pfacQ1_le_iff_dvd {d z : Q1} : pfacQ1 d ≤ pfacQ1 z ↔ d.1 ∣ z.1 := by
  constructor
  · intro hle
    obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
    have hR_irr : ∀ π ∈ R, Irreducible π.1 := fun π hπ =>
      pfacQ1_irreducible (hR ▸ Multiset.mem_add.mpr (Or.inr hπ))
    have hmul : mulQ1 d (prodQ1 R) = z := by
      have hp : pfacQ1 (mulQ1 d (prodQ1 R)) = pfacQ1 z := by
        rw [pfacQ1_mulQ1, pfacQ1_prodQ1 hR_irr, ← hR]
      rw [← prodQ1_pfacQ1 (mulQ1 d (prodQ1 R)), hp, prodQ1_pfacQ1]
    obtain ⟨u, hu⟩ := normQ1_associated_mul d (prodQ1 R)
    rw [hmul] at hu
    exact ⟨(prodQ1 R).1 * (u⁻¹ : GaussianIntˣ).1, by
      have := congrArg (· * (u⁻¹ : GaussianIntˣ).1) hu
      simpa [mul_assoc] using this⟩
  · intro hd
    have hmul := mulQ1_quotQ1 hd
    rw [← hmul, pfacQ1_mulQ1]
    exact Multiset.le_add_right _ _

/-- Gaussian Möbius function on `Q1`. -/
noncomputable def muQ1 (w : Q1) : ℂ :=
  if (pfacQ1 w).Nodup then (-1 : ℂ) ^ (pfacQ1 w).card else 0

lemma norm_muQ1_le (w : Q1) : ‖muQ1 w‖ ≤ 1 := by
  unfold muQ1
  split_ifs <;> simp

lemma sum_divisorsQ1_muQ1 (z : Q1) :
    ∑ d ∈ divisorsQ1 z, muQ1 d = if z = oneQ1 then 1 else 0 := by
  let S := (pfacQ1 z).toFinset
  have hfilt : ∑ d ∈ divisorsQ1 z, muQ1 d =
      ∑ d ∈ (divisorsQ1 z).filter (fun d => (pfacQ1 d).Nodup), (-1 : ℂ) ^ (pfacQ1 d).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold muQ1; split_ifs <;> rfl
  have hbij : ∑ d ∈ (divisorsQ1 z).filter (fun d => (pfacQ1 d).Nodup), (-1 : ℂ) ^ (pfacQ1 d).card =
      ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card := by
    refine Finset.sum_nbij'
      (fun d => (pfacQ1 d).toFinset)
      (fun T => prodQ1 T.val) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_powerset]
      intro π hπ
      exact Multiset.mem_toFinset.mpr
        (Multiset.mem_of_le (pfacQ1_le_iff_dvd.mpr (mem_divisorsQ1.mp (Finset.mem_filter.mp hd).1))
          (Multiset.mem_toFinset.mp hπ))
    · intro T hT
      have hT_sub : T ⊆ S := Finset.mem_powerset.mp hT
      have hT_irr : ∀ π ∈ T.val, Irreducible π.1 := fun π hπ =>
        pfacQ1_irreducible (Multiset.mem_toFinset.mp (hT_sub hπ))
      rw [Finset.mem_filter, mem_divisorsQ1, ← pfacQ1_le_iff_dvd, pfacQ1_prodQ1 hT_irr]
      refine ⟨Multiset.le_iff_count.mpr fun π => ?_, T.nodup⟩
      by_cases hπ : π ∈ T
      · have h1 : Multiset.count π T.val = 1 := Multiset.count_eq_one_of_mem T.nodup hπ
        have h2 : 1 ≤ Multiset.count π (pfacQ1 z) :=
          Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hT_sub hπ))
        omega
      · rw [Multiset.count_eq_zero.mpr hπ]; exact Nat.zero_le _
    · intro d hd
      have hnd : (pfacQ1 d).Nodup := (Finset.mem_filter.mp hd).2
      have hval : (pfacQ1 d).toFinset.val = pfacQ1 d := Multiset.toFinset_val _ |>.trans (Multiset.dedup_eq_self.mpr hnd)
      rw [hval, prodQ1_pfacQ1]
    · intro T hT
      have hT_sub : T ⊆ S := Finset.mem_powerset.mp hT
      have hT_irr : ∀ π ∈ T.val, Irreducible π.1 := fun π hπ =>
        pfacQ1_irreducible (Multiset.mem_toFinset.mp (hT_sub hπ))
      rw [pfacQ1_prodQ1 hT_irr]
      ext π; simp
    · intro d hd
      have hnd : (pfacQ1 d).Nodup := (Finset.mem_filter.mp hd).2
      have hcard : (pfacQ1 d).toFinset.card = (pfacQ1 d).card := by
        rw [Finset.card_def, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
      rw [hcard]
  have hpow : ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card = if S = ∅ then 1 else 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro A hA B hB hAB
          have hAn : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
          have hBn : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          simpa [Finset.erase_insert hAn, Finset.erase_insert hBn] using congrArg (Finset.erase · a) hAB)]
        have hshift : ∑ T ∈ s.powerset, (-1 : ℂ) ^ (insert a T).card =
            -∑ T ∈ s.powerset, (-1 : ℂ) ^ T.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTn : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem hTn, pow_succ]; ring
        rw [hshift, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · rw [Finset.disjoint_left]
        intro T hT hT2
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
        exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))
  have hS_iff : S = ∅ ↔ z = oneQ1 := by
    constructor
    · intro h
      have h0 : pfacQ1 z = 0 := Multiset.toFinset_eq_empty.mp h
      rw [← prodQ1_pfacQ1 z, h0, ← pfacQ1_oneQ1, prodQ1_pfacQ1]
    · rintro rfl; simp [S, pfacQ1_oneQ1]
  rw [hfilt, hbij, hpow, if_congr hS_iff rfl rfl]

/-- Gaussian ideal von Mangoldt function on `Q1`. -/
noncomputable def lambdaQ1 (w : Q1) : ℝ :=
  if (pfacQ1 w).toFinset.card = 1 then
    ∑ π ∈ (pfacQ1 w).toFinset, Real.log ((π.1.norm.natAbs : ℕ) : ℝ)
  else 0

lemma lambdaQ1_nonneg (w : Q1) : 0 ≤ lambdaQ1 w := by
  unfold lambdaQ1
  split_ifs
  · refine Finset.sum_nonneg fun π _ => Real.log_nonneg ?_
    exact_mod_cast isQ1_natAbs_norm_pos π.2
  · exact le_rfl

lemma natAbs_norm_prodQ1 (M : Multiset Q1) :
    (prodQ1 M).1.norm.natAbs = (M.map (fun w => w.1.norm.natAbs)).prod := by
  have hmul : ∀ N : Multiset Q1,
      ((N.map Subtype.val).prod).norm = (N.map (fun w => w.1.norm)).prod := by
    intro N
    induction N using Multiset.induction_on with
    | empty => simp [Zsqrtd.norm_one]
    | cons a s ih => simp [Zsqrtd.norm_mul, ih]
  have hcast_prod : ∀ N : Multiset Q1,
      Nat.cast (R := ℤ) (N.map (fun w => w.1.norm.natAbs)).prod =
        (N.map (fun w => w.1.norm)).prod := by
    intro N
    induction N using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        Nat.cast_mul, GaussianInt.abs_natCast_norm, ih]
  have hass : Associated (prodQ1 M).1 (M.map Subtype.val).prod :=
    normQ1_associated (map_val_prod_ne_zero M)
  obtain ⟨u, hu⟩ := hass
  have h1 := congrArg Zsqrtd.norm hu
  rw [Zsqrtd.norm_mul, (isUnit_iff_norm_eq_one _).mp u.isUnit, mul_one, hmul M] at h1
  have hcast : Nat.cast (R := ℤ) (prodQ1 M).1.norm.natAbs =
      Nat.cast (R := ℤ) (M.map (fun w => w.1.norm.natAbs)).prod := by
    rw [GaussianInt.abs_natCast_norm, h1, ← hcast_prod M]
  exact Int.ofNat.inj hcast

lemma real_log_natAbs_norm_eq_sum_pfacQ1 (z : Q1) :
    Real.log ((z.1.norm.natAbs : ℕ) : ℝ) =
      ∑ π ∈ (pfacQ1 z).toFinset,
        ((pfacQ1 z).count π : ℝ) * Real.log ((π.1.norm.natAbs : ℕ) : ℝ) := by
  have hnorm : ((z.1.norm.natAbs : ℕ) : ℝ) =
      ((pfacQ1 z).map (fun π => ((π.1.norm.natAbs : ℕ) : ℝ))).prod := by
    have h1 := natAbs_norm_prodQ1 (pfacQ1 z)
    rw [prodQ1_pfacQ1] at h1
    rw [h1]
    induction (pfacQ1 z) using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [hnorm]
  have hpos : ∀ π ∈ pfacQ1 z, ((π.1.norm.natAbs : ℕ) : ℝ) ≠ 0 := fun π _ => by
    exact_mod_cast (isQ1_natAbs_norm_pos π.2).ne'
  have hlog : Real.log (((pfacQ1 z).map (fun π => ((π.1.norm.natAbs : ℕ) : ℝ))).prod) =
      ((pfacQ1 z).map (fun π => Real.log ((π.1.norm.natAbs : ℕ) : ℝ))).sum := by
    induction (pfacQ1 z) using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      have ha0 : ((a.1.norm.natAbs : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (isQ1_natAbs_norm_pos a.2).ne'
      have hs0 : (s.map (fun π => ((π.1.norm.natAbs : ℕ) : ℝ))).prod ≠ 0 := by
        refine Multiset.prod_ne_zero ?_
        simp only [Multiset.mem_map, not_exists, not_and]
        intro π _ h; exact (by exact_mod_cast (isQ1_natAbs_norm_pos π.2).ne' : ((π.1.norm.natAbs : ℕ) : ℝ) ≠ 0) h
      rw [Real.log_mul ha0 hs0, ih]
  rw [hlog]
  have hsum_toFinset : ∀ (M : Multiset Q1) (f : Q1 → ℝ),
      (M.map f).sum = ∑ π ∈ M.toFinset, (M.count π : ℝ) * f π := by
    intro M f
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.toFinset_cons]
      by_cases ha : a ∈ s.toFinset
      · rw [Finset.insert_eq_of_mem ha, ih]
        rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
        have hrest : ∑ x ∈ s.toFinset.erase a, ((Multiset.count x (a ::ₘ s) : ℕ) : ℝ) * f x =
            ∑ x ∈ s.toFinset.erase a, ((Multiset.count x s : ℕ) : ℝ) * f x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hrest, Multiset.count_cons_self]
        push_cast; ring
      · rw [Finset.sum_insert ha, ih]
        have ha_cnt : Multiset.count a s = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
        have hrest : ∑ x ∈ s.toFinset, ((Multiset.count x (a ::ₘ s) : ℕ) : ℝ) * f x =
            ∑ x ∈ s.toFinset, ((Multiset.count x s : ℕ) : ℝ) * f x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          rw [Multiset.count_cons_of_ne hne]
        rw [hrest, Multiset.count_cons_self, ha_cnt]
        push_cast; ring
  exact hsum_toFinset (pfacQ1 z) (fun π => Real.log ((π.1.norm.natAbs : ℕ) : ℝ))

lemma sum_divisorsQ1_lambdaQ1 (z : Q1) :
    ∑ d ∈ divisorsQ1 z, lambdaQ1 d = Real.log ((z.1.norm.natAbs : ℕ) : ℝ) := by
  let S := (pfacQ1 z).toFinset
  let idx := S.sigma (fun π => Finset.Icc 1 ((pfacQ1 z).count π))
  have hfilt : ∑ d ∈ divisorsQ1 z, lambdaQ1 d =
      ∑ d ∈ (divisorsQ1 z).filter (fun d => (pfacQ1 d).toFinset.card = 1), lambdaQ1 d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold lambdaQ1; split_ifs <;> rfl
  have hbij : ∑ p ∈ idx, Real.log ((p.1.1.norm.natAbs : ℕ) : ℝ) =
      ∑ d ∈ (divisorsQ1 z).filter (fun d => (pfacQ1 d).toFinset.card = 1), lambdaQ1 d := by
    refine Finset.sum_nbij (fun p => prodQ1 (Multiset.replicate p.2 p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hπS, he⟩
      have hπmem : p.1 ∈ pfacQ1 z := Multiset.mem_toFinset.mp hπS
      have hπirr : Irreducible p.1.1 := pfacQ1_irreducible hπmem
      have hrep_irr : ∀ q ∈ Multiset.replicate p.2 p.1, Irreducible q.1 := by
        intro q hq; rw [Multiset.eq_of_mem_replicate hq]; exact hπirr
      have hpf : pfacQ1 (prodQ1 (Multiset.replicate p.2 p.1)) = Multiset.replicate p.2 p.1 :=
        pfacQ1_prodQ1 hrep_irr
      have he1 : 1 ≤ p.2 := (Finset.mem_Icc.mp he).1
      have he2 : p.2 ≤ (pfacQ1 z).count p.1 := (Finset.mem_Icc.mp he).2
      rw [Finset.mem_filter, mem_divisorsQ1, ← pfacQ1_le_iff_dvd, hpf]
      refine ⟨Multiset.le_iff_count.mpr fun q => ?_, ?_⟩
      · by_cases hq : q = p.1
        · subst hq; simpa using he2
        · rw [Multiset.count_replicate, if_neg (Ne.symm hq)]; exact Nat.zero_le _
      · have htf : (Multiset.replicate p.2 p.1).toFinset = {p.1} := by
          ext q; simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
        rw [htf, Finset.card_singleton]
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨h1S, he1⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨h2S, he2⟩
      have hpf1 : pfacQ1 (prodQ1 (Multiset.replicate p₁.2 p₁.1)) = Multiset.replicate p₁.2 p₁.1 :=
        pfacQ1_prodQ1 (fun q hq => by rw [Multiset.eq_of_mem_replicate hq]; exact pfacQ1_irreducible (Multiset.mem_toFinset.mp h1S))
      have hpf2 : pfacQ1 (prodQ1 (Multiset.replicate p₂.2 p₂.1)) = Multiset.replicate p₂.2 p₂.1 :=
        pfacQ1_prodQ1 (fun q hq => by rw [Multiset.eq_of_mem_replicate hq]; exact pfacQ1_irreducible (Multiset.mem_toFinset.mp h2S))
      have hrep : Multiset.replicate p₁.2 p₁.1 = Multiset.replicate p₂.2 p₂.1 := by
        dsimp only at heq
        rw [← hpf1, ← hpf2, heq]
      have hcard : p₁.2 = p₂.2 := by simpa using congrArg Multiset.card hrep
      have hmem : p₁.1 ∈ Multiset.replicate p₂.2 p₂.1 := by
        rw [← hrep]; exact Multiset.mem_replicate.mpr ⟨by have := (Finset.mem_Icc.mp he1).1; omega, rfl⟩
      have hf : p₁.1 = p₂.1 := (Multiset.mem_replicate.mp hmem).2
      cases p₁; cases p₂; simp only at hf hcard; subst hf; subst hcard; rfl
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdv, hcard1⟩
      obtain ⟨π, hπ_eq⟩ := Finset.card_eq_one.mp hcard1
      have hπd : π ∈ pfacQ1 d := Multiset.mem_toFinset.mp (by rw [hπ_eq]; exact Finset.mem_singleton_self π)
      have hle : pfacQ1 d ≤ pfacQ1 z := pfacQ1_le_iff_dvd.mpr (mem_divisorsQ1.mp hdv)
      have hπz : π ∈ S := Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle hπd)
      set e := (pfacQ1 d).count π
      have he1 : 1 ≤ e := Multiset.count_pos.mpr hπd
      have he2 : e ≤ (pfacQ1 z).count π := Multiset.le_iff_count.mp hle π
      refine ⟨⟨π, e⟩, Finset.mem_sigma.mpr ⟨hπz, Finset.mem_Icc.mpr ⟨he1, he2⟩⟩, ?_⟩
      have hpf_eq : pfacQ1 d = Multiset.replicate e π := by
        ext q
        by_cases hq : q = π
        · subst hq; simp [e]
        · have hqnot : q ∉ pfacQ1 d := by
            intro hq'; have : q ∈ (pfacQ1 d).toFinset := Multiset.mem_toFinset.mpr hq'
            rw [hπ_eq, Finset.mem_singleton] at this; exact hq this
          rw [Multiset.count_eq_zero.mpr hqnot, Multiset.count_replicate, if_neg (Ne.symm hq)]
      dsimp only
      rw [← hpf_eq, prodQ1_pfacQ1]
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hπS, he⟩
      have hpf : pfacQ1 (prodQ1 (Multiset.replicate p.2 p.1)) = Multiset.replicate p.2 p.1 :=
        pfacQ1_prodQ1 (fun q hq => by rw [Multiset.eq_of_mem_replicate hq]; exact pfacQ1_irreducible (Multiset.mem_toFinset.mp hπS))
      have htf : (Multiset.replicate p.2 p.1).toFinset = {p.1} := by
        ext q; simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
        have := (Finset.mem_Icc.mp he).1
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      simp [lambdaQ1, hpf, htf]
  rw [hfilt, ← hbij, real_log_natAbs_norm_eq_sum_pfacQ1]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]

lemma lambdaQ1_le_log (w : Q1) : lambdaQ1 w ≤ Real.log ((w.1.norm.natAbs : ℕ) : ℝ) := by
  rw [← sum_divisorsQ1_lambdaQ1 w]
  exact Finset.single_le_sum (fun d _ => lambdaQ1_nonneg d) (mem_divisorsQ1.mpr dvd_rfl)

/-- Dirichlet inverse identity on `Re s > 1`: `M_k(s) * L_k(s) = 1`. -/
lemma inv_mul_L_eq_one {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' d : Q1, muQ1 d * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) * L k s = 1 := by
  have hL_sum := hasSum_L_Q1 hL hk hs
  rw [← hL_sum.tsum_eq]
  have hf_norm : Summable (fun d : Q1 =>
      ‖muQ1 d * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) (summable_Q1_rpow_neg hs)
    have hpos : (0 : ℝ) < ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
    rw [norm_mul, norm_mul, norm_xiChar (isQ1_ne_zero d.2), mul_one,
      show ((d.1.norm.natAbs : ℕ) : ℂ) = (((d.1.norm.natAbs : ℕ) : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    calc
      ‖muQ1 d‖ * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)
        ≤ 1 * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (norm_muQ1_le d) (Real.rpow_nonneg hpos.le _)
      _ = ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) := one_mul _
  have hg_norm : Summable (fun q : Q1 =>
      ‖xiChar k q.1 * ((q.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) (summable_Q1_rpow_neg hs)
    have hpos : (0 : ℝ) < ((q.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos q.2
    rw [norm_mul, norm_xiChar (isQ1_ne_zero q.2), one_mul,
      show ((q.1.norm.natAbs : ℕ) : ℂ) = (((q.1.norm.natAbs : ℕ) : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  rw [tsum_mul_tsum_Q1 hf_norm hg_norm]
  have hinner : ∀ z : Q1,
      ∑ d ∈ divisorsQ1 z,
        (muQ1 d * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) *
        (xiChar k (quotQ1 z d).1 * (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s)) =
      if z = oneQ1 then 1 else 0 := by
    intro z
    have hterm : ∀ d ∈ divisorsQ1 z,
        (muQ1 d * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) *
        (xiChar k (quotQ1 z d).1 * (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s)) =
        muQ1 d * (xiChar k z.1 * ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) := by
      intro d hd
      have hmul := mulQ1_quotQ1 (mem_divisorsQ1.mp hd)
      have hxi : xiChar k d.1 * xiChar k (quotQ1 z d).1 = xiChar k z.1 := by
        rw [← xiChar_mulQ1, hmul]
      have hnm : ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s) *
          (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s) = ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-s) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ← Complex.ofReal_mul, ← Nat.cast_mul, Complex.ofReal_natCast]
        have hnat := mulQ1_natAbs_norm d (quotQ1 z d)
        rw [hmul] at hnat
        rw [hnat]
      calc
        (muQ1 d * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) *
            (xiChar k (quotQ1 z d).1 * (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s))
          = muQ1 d * ((xiChar k d.1 * xiChar k (quotQ1 z d).1) *
              (((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s) * (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s))) := by
              ring
        _ = muQ1 d * (xiChar k z.1 * ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) := by rw [hxi, hnm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_divisorsQ1_muQ1]
    split_ifs with hz
    · subst hz
      have hnorm1 : oneQ1.1.norm.natAbs = 1 := by decide
      have hxi1 : xiChar k oneQ1.1 = 1 := by simp [xiChar, oneQ1]
      simp [hnorm1, hxi1]
    · simp
  simp_rw [hinner]
  rw [tsum_ite_eq]

lemma L_ne_zero_of_one_lt_re {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs : 1 < s.re) : L k s ≠ 0 := by
  intro h0
  have h1 := inv_mul_L_eq_one hL hk hs
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

lemma norm_L_ge_of_two_le_re {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs : 2 ≤ s.re) : (1 / 4 : ℝ) ≤ ‖L k s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hinv := inv_mul_L_eq_one hL hk hs1
  have hM_le : ‖∑' d : Q1, muQ1 d * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖ ≤ 4 := by
    have hsum : Summable (fun d : Q1 => ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
      summable_Q1_rpow_neg (by norm_num)
    calc
      ‖∑' d : Q1, muQ1 d * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖
        ≤ ∑' d : Q1, ‖muQ1 d * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hsum)
      _ ≤ ∑' d : Q1, ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
          refine Summable.tsum_le_tsum (fun d => ?_) ?_ hsum
          · have hpos : (0 : ℝ) < ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
            have hge1 : (1 : ℝ) ≤ ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
            rw [norm_mul, norm_mul, norm_xiChar (isQ1_ne_zero d.2), mul_one,
              show ((d.1.norm.natAbs : ℕ) : ℂ) = (((d.1.norm.natAbs : ℕ) : ℝ) : ℂ) by simp,
              Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
            calc
              ‖muQ1 d‖ * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)
                ≤ 1 * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
                  mul_le_mul (norm_muQ1_le d)
                    (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith))
                    (Real.rpow_nonneg hpos.le _) zero_le_one
              _ = ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ)) := one_mul _
          · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hsum
            have hpos : (0 : ℝ) < ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
            have hge1 : (1 : ℝ) ≤ ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
            rw [norm_mul, norm_mul, norm_xiChar (isQ1_ne_zero d.2), mul_one,
              show ((d.1.norm.natAbs : ℕ) : ℂ) = (((d.1.norm.natAbs : ℕ) : ℝ) : ℂ) by simp,
              Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
            calc
              ‖muQ1 d‖ * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)
                ≤ 1 * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
                  mul_le_mul (norm_muQ1_le d)
                    (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith))
                    (Real.rpow_nonneg hpos.le _) zero_le_one
              _ = ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ)) := one_mul _
      _ ≤ (1 + 1 / ((2 : ℝ) - 1)) ^ 2 := tsum_Q1_rpow_neg_le (by norm_num)
      _ = 4 := by norm_num
    · have hpos : (0 : ℝ) < ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
      have hge1 : (1 : ℝ) ≤ ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
      rw [norm_mul, norm_mul, norm_xiChar (isQ1_ne_zero d.2), mul_one,
        show ((d.1.norm.natAbs : ℕ) : ℂ) = (((d.1.norm.natAbs : ℕ) : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
      calc
        ‖muQ1 d‖ * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)
          ≤ 1 * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
            mul_le_mul (norm_muQ1_le d)
              (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith))
              (Real.rpow_nonneg hpos.le _) zero_le_one
        _ = ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ)) := one_mul _
  have h1 : (1 : ℝ) = ‖∑' d : Q1, muQ1 d * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖ *
      ‖L k s‖ := by
    rw [← norm_mul, hinv, norm_one]
  nlinarith [norm_nonneg (L k s)]

/-- Dirichlet series for `-L_k'(s) / L_k(s)` on `Re s > 1`. -/
lemma hasSum_neg_logDeriv_L_Q1 {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun d : Q1 => (lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s))
      (-(deriv (L k) s / L k s)) := by
  set δ : ℝ := (s.re - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hσ : 1 < s.re - δ := by dsimp [δ]; linarith
  have hf_norm : Summable (fun d : Q1 =>
      ‖(lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
      ((summable_Q1_rpow_neg hσ).mul_left (1 / δ))
    have hpos : (0 : ℝ) < ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lambdaQ1_nonneg d),
      norm_xiChar (isQ1_ne_zero d.2), mul_one,
      show ((d.1.norm.natAbs : ℕ) : ℂ) = (((d.1.norm.natAbs : ℕ) : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    have hlog : Real.log ((d.1.norm.natAbs : ℕ) : ℝ) ≤
        (1 / δ) * ((d.1.norm.natAbs : ℕ) : ℝ) ^ δ := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)
      rw [Real.log_rpow hpos] at h
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    calc
      lambdaQ1 d * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)
        ≤ ((1 / δ) * ((d.1.norm.natAbs : ℕ) : ℝ) ^ δ) *
            ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right ((lambdaQ1_le_log d).trans hlog) (Real.rpow_nonneg hpos.le _)
      _ = (1 / δ) * (((d.1.norm.natAbs : ℕ) : ℝ) ^ δ * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)) := by
          ring
      _ = (1 / δ) * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(s.re - δ)) := by
          rw [← Real.rpow_add hpos]; congr 2; ring
  have hg_norm : Summable (fun q : Q1 =>
      ‖xiChar k q.1 * ((q.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) (summable_Q1_rpow_neg hs)
    have hpos : (0 : ℝ) < ((q.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos q.2
    rw [norm_mul, norm_xiChar (isQ1_ne_zero q.2), one_mul,
      show ((q.1.norm.natAbs : ℕ) : ℂ) = (((q.1.norm.natAbs : ℕ) : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  have hconv : (∑' d : Q1, (lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) *
      L k s = -deriv (L k) s := by
    rw [← (hasSum_L_Q1 hL hk hs).tsum_eq, tsum_mul_tsum_Q1 hf_norm hg_norm]
    have hinner : ∀ z : Q1,
        ∑ d ∈ divisorsQ1 z,
          ((lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) *
          (xiChar k (quotQ1 z d).1 * (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s)) =
        (Real.log ((z.1.norm.natAbs : ℕ) : ℝ) : ℂ) *
          xiChar k z.1 * ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-s) := by
      intro z
      have hterm : ∀ d ∈ divisorsQ1 z,
          ((lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) *
          (xiChar k (quotQ1 z d).1 * (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s)) =
          (lambdaQ1 d : ℂ) * (xiChar k z.1 * ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) := by
        intro d hd
        have hmul := mulQ1_quotQ1 (mem_divisorsQ1.mp hd)
        have hxi : xiChar k d.1 * xiChar k (quotQ1 z d).1 = xiChar k z.1 := by
          rw [← xiChar_mulQ1, hmul]
        have hnm : ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s) *
            (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s) = ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-s) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            ← Complex.ofReal_mul, ← Nat.cast_mul, Complex.ofReal_natCast]
          have hnat := mulQ1_natAbs_norm d (quotQ1 z d)
          rw [hmul] at hnat
          rw [hnat]
        calc
          ((lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) *
              (xiChar k (quotQ1 z d).1 * (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s))
            = (lambdaQ1 d : ℂ) * ((xiChar k d.1 * xiChar k (quotQ1 z d).1) *
                (((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s) * (((quotQ1 z d).1.norm.natAbs : ℕ) : ℂ) ^ (-s))) := by
                ring
          _ = (lambdaQ1 d : ℂ) * (xiChar k z.1 * ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) := by rw [hxi, hnm]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsumR : (∑ d ∈ divisorsQ1 z, (lambdaQ1 d : ℂ)) =
          (Real.log ((z.1.norm.natAbs : ℕ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, sum_divisorsQ1_lambdaQ1]
      rw [hsumR]; ring
    simp_rw [hinner]
    have hd := (hasDerivAt_L_Q1 hL hk hs).neg
    simpa [neg_neg] using hd.tsum_eq
  have hne := L_ne_zero_of_one_lt_re hL hk hs
  have heq : ∑' d : Q1, (lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s) =
      -(deriv (L k) s / L k s) := by
    rw [← neg_div, eq_div_iff hne]
    exact hconv
  rw [← heq]
  exact hf_norm.of_norm.hasSum

lemma norm_logDeriv_L_le_of_two_le_re {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs : 2 ≤ s.re) : ‖deriv (L k) s / L k s‖ ≤ 18 := by
  have hs1 : 1 < s.re := by linarith
  have hsum := hasSum_neg_logDeriv_L_Q1 hL hk hs1
  have hmaj : Summable (fun d : Q1 => (2 : ℝ) * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_Q1_rpow_neg (by norm_num)).mul_left 2
  have hle : ∀ d : Q1,
      ‖(lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖ ≤
      (2 : ℝ) * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro d
    have hpos : (0 : ℝ) < ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
    have hge1 : (1 : ℝ) ≤ ((d.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos d.2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lambdaQ1_nonneg d),
      norm_xiChar (isQ1_ne_zero d.2), mul_one,
      show ((d.1.norm.natAbs : ℕ) : ℂ) = (((d.1.norm.natAbs : ℕ) : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    have hlog : Real.log ((d.1.norm.natAbs : ℕ) : ℝ) ≤
        2 * ((d.1.norm.natAbs : ℕ) : ℝ) ^ ((1 / 2 : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 2 : ℝ))
      rw [Real.log_rpow hpos] at h
      linarith
    have hrp : ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) ≤
        ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    calc
      lambdaQ1 d * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)
        ≤ (2 * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
            ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
          mul_le_mul ((lambdaQ1_le_log d).trans hlog) hrp (Real.rpow_nonneg hpos.le _) (by positivity)
      _ = 2 * (((d.1.norm.natAbs : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(2 : ℝ))) := by ring
      _ = 2 * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hpos]; congr 2; norm_num
  have hnorm_sum : Summable (fun d : Q1 =>
      ‖(lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hmaj
  calc
    ‖deriv (L k) s / L k s‖ = ‖-(deriv (L k) s / L k s)‖ := (norm_neg _).symm
    _ = ‖∑' d : Q1, (lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖ := by
        rw [hsum.tsum_eq]
    _ ≤ ∑' d : Q1, ‖(lambdaQ1 d : ℂ) * xiChar k d.1 * ((d.1.norm.natAbs : ℕ) : ℂ) ^ (-s)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' d : Q1, (2 : ℝ) * ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        hnorm_sum.tsum_le_tsum hle hmaj
    _ = 2 * ∑' d : Q1, ((d.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
    _ ≤ 2 * (1 + 1 / ((3 / 2 : ℝ) - 1)) ^ 2 := by
        gcongr; exact tsum_Q1_rpow_neg_le (by norm_num)
    _ = 18 := by norm_num

private lemma prime_dvd_list_prod {α : Type*} [CommRing α] {π : α} (hπ : Prime π) :
    ∀ {l : List α}, π ∣ l.prod → ∃ x ∈ l, π ∣ x := by
  intro l
  induction l with
  | nil =>
    intro h; exfalso; exact hπ.not_unit (isUnit_of_dvd_one h)
  | cons a t ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hπ.dvd_or_dvd h with ha | ht
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨x, hx, hxd⟩ := ih ht
      exact ⟨x, List.mem_cons_of_mem _ hx, hxd⟩

/-- Norm of an irreducible Gaussian integer is either a rational prime `p` or `p^2`. -/
lemma norm_irreducible_gaussian {π : GaussianInt} (hπ : Irreducible π) :
    ∃ p : ℕ, Nat.Prime p ∧ (π.norm.natAbs = p ∨ π.norm.natAbs = p ^ 2) := by
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hm_ge2 : 2 ≤ π.norm.natAbs := by
    have hpos : 0 < π.norm := GaussianInt.norm_pos.mpr hπ0
    have hne1 : π.norm ≠ 1 := fun h => hπ.not_isUnit ((isUnit_iff_norm_eq_one π).mpr h)
    omega
  have hm_ne0 : π.norm.natAbs ≠ 0 := by omega
  have hprod : (π.norm.natAbs.primeFactorsList.map (fun q : ℕ => (q : GaussianInt))).prod =
      (π.norm.natAbs : GaussianInt) := by
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hm_ne0]
  have hdvd_m : π ∣ (π.norm.natAbs : GaussianInt) := by
    refine ⟨star π, ?_⟩
    have hcast : ((π.norm.natAbs : ℕ) : GaussianInt) = (π.norm : GaussianInt) := by
      rw [← Int.cast_natCast, GaussianInt.abs_natCast_norm]
    rw [hcast, Zsqrtd.norm_eq_mul_conj]
  rw [← hprod] at hdvd_m
  have hprime : Prime π := hπ.prime
  obtain ⟨x, hx_mem, hx_dvd⟩ := prime_dvd_list_prod hprime hdvd_m
  obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hx_mem
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp_mem
  have hdvd_norm : π.norm.natAbs ∣ p ^ 2 := by
    obtain ⟨r, hr⟩ := hx_dvd
    have hn := congrArg Zsqrtd.norm hr
    rw [Zsqrtd.norm_mul] at hn
    have hpn : ((p : GaussianInt).norm) = (p : ℤ) ^ 2 := by
      rw [norm_gaussian_eq]; simp
    rw [hpn] at hn
    have hnat : p ^ 2 = π.norm.natAbs * r.norm.natAbs := by
      have : ((p ^ 2 : ℕ) : ℤ) = (π.norm.natAbs : ℤ) * (r.norm.natAbs : ℤ) := by
        rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm]
        exact_mod_cast hn
      exact_mod_cast this
    exact ⟨r.norm.natAbs, hnat⟩
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_norm
  refine ⟨p, hp, ?_⟩
  interval_cases k
  · simp at hk_eq; omega
  · left; simpa using hk_eq
  · right; exact hk_eq

/-- Identification of the ideal von Mangoldt weight on `n + i` (`n ≥ 2`) with `Λ(n^2 + 1)`. -/
lemma lambdaQ1_sq_add_one (n : ℕ) (hn : 2 ≤ n) :
    lambdaQ1 ⟨⟨(n : ℤ), 1⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩ = ArithmeticFunction.vonMangoldt (n ^ 2 + 1) := by
  let z : Q1 := ⟨⟨(n : ℤ), 1⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
  change lambdaQ1 z = ArithmeticFunction.vonMangoldt (n ^ 2 + 1)
  have hz_norm : z.1.norm.natAbs = n ^ 2 + 1 := by
    have h : z.1.norm = ((n ^ 2 + 1 : ℕ) : ℤ) := by
      change (⟨(n : ℤ), 1⟩ : GaussianInt).norm = _
      rw [norm_gaussian_eq]; push_cast; ring
    have h2 : (z.1.norm.natAbs : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) := by
      rw [GaussianInt.abs_natCast_norm, h]
    exact_mod_cast h2
  have hfac_prime : ∀ π ∈ pfacQ1 z, Nat.Prime π.1.norm.natAbs := by
    intro π hπ
    have hirr : Irreducible π.1 := pfacQ1_irreducible hπ
    obtain ⟨p, hp, hcase⟩ := norm_irreducible_gaussian hirr
    rcases hcase with h1 | h2
    · rwa [h1]
    · exfalso
      have hdvd_z : π.1 ∣ z.1 := by
        have hle : pfacQ1 π ≤ pfacQ1 z := by
          have hπ_pf : pfacQ1 π = {π} := pfacQ1_eq_of_associated_prod
            (M := {π}) (fun q hq => by rw [Multiset.mem_singleton.mp hq]; exact hirr) (by simp)
          rw [hπ_pf, Multiset.singleton_le]; exact hπ
        exact pfacQ1_le_iff_dvd.mp hle
      -- Show `(p : GaussianInt) ∣ π.1`, hence `(p : GaussianInt) ∣ ⟨n, 1⟩`, contradicting `p ≥ 2`!
      have hpdvd_z : (p : GaussianInt) ∣ z.1 := by
        have hm_ne0 : π.1.norm.natAbs ≠ 0 := by rw [h2]; exact pow_ne_zero 2 hp.ne_zero
        have hprod : (π.1.norm.natAbs.primeFactorsList.map (fun q : ℕ => (q : GaussianInt))).prod =
            (π.1.norm.natAbs : GaussianInt) := by
          rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hm_ne0]
        have hdvd_m : π.1 ∣ (π.1.norm.natAbs : GaussianInt) := by
          refine ⟨star π.1, ?_⟩
          have hcast : ((π.1.norm.natAbs : ℕ) : GaussianInt) = (π.1.norm : GaussianInt) := by
            rw [← Int.cast_natCast, GaussianInt.abs_natCast_norm]
          rw [hcast, Zsqrtd.norm_eq_mul_conj]
        rw [← hprod] at hdvd_m
        obtain ⟨x, hx_mem, hx_dvd⟩ := prime_dvd_list_prod hirr.prime hdvd_m
        obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hx_mem
        have hq_eq_p : q = p := by
          have hqdvd : q ∣ p ^ 2 := by rw [← h2]; exact Nat.dvd_of_mem_primeFactorsList hq_mem
          have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactorsList hq_mem
          exact (Nat.prime_dvd_prime_iff_eq hqprime hp).mp (hqprime.dvd_of_dvd_pow hqdvd)
        rcases hq_eq_p with rfl
        obtain ⟨r, hr⟩ := hx_dvd
        have hnr : r.norm.natAbs = 1 := by
          have hn1 := congrArg Zsqrtd.norm hr
          rw [Zsqrtd.norm_mul] at hn1
          have hpn : ((q : GaussianInt).norm) = (q : ℤ) ^ 2 := by rw [norm_gaussian_eq]; simp
          rw [hpn] at hn1
          have hnat : q ^ 2 = q ^ 2 * r.norm.natAbs := by
            have hcast : ((q ^ 2 : ℕ) : ℤ) = (π.1.norm.natAbs : ℤ) * (r.norm.natAbs : ℤ) := by
              rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm]
              exact_mod_cast hn1
            rw [h2] at hcast
            exact Int.ofNat.inj hcast
          have hpos : 0 < q ^ 2 := pow_pos hp.pos 2
          nlinarith
        have hunit : IsUnit r := (isUnit_iff_norm_eq_one r).mpr (by
          have := GaussianInt.abs_natCast_norm r; omega)
        obtain ⟨u, hu⟩ := hunit
        have hπ_dvd_p : (q : GaussianInt) ∣ π.1 := by
          refine ⟨(u⁻¹ : GaussianIntˣ).1, ?_⟩
          rw [hr, ← hu, mul_assoc, Units.mul_inv, mul_one]
        exact hπ_dvd_p.trans hdvd_z
      obtain ⟨w, hw⟩ := hpdvd_z
      have him : (1 : ℤ) = (p : ℤ) * w.im := by
        have h1 := congrArg Zsqrtd.im hw
        simpa [z] using h1
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      have : (p : ℤ) ∣ 1 := ⟨w.im, him⟩
      have := Int.le_of_dvd zero_lt_one this
      linarith
  by_cases hcard : (pfacQ1 z).toFinset.card = 1
  · obtain ⟨π, hπ_eq⟩ := Finset.card_eq_one.mp hcard
    have hπmem : π ∈ pfacQ1 z := Multiset.mem_toFinset.mp (by rw [hπ_eq]; exact Finset.mem_singleton_self π)
    have hp : Nat.Prime π.1.norm.natAbs := hfac_prime π hπmem
    set e := (pfacQ1 z).count π
    have he1 : 1 ≤ e := Multiset.count_pos.mpr hπmem
    have hpf_eq : pfacQ1 z = Multiset.replicate e π := by
      ext q
      by_cases hq : q = π
      · subst hq; simp [e]
      · have hqnot : q ∉ pfacQ1 z := by
          intro hq'; have : q ∈ (pfacQ1 z).toFinset := Multiset.mem_toFinset.mpr hq'
          rw [hπ_eq, Finset.mem_singleton] at this; exact hq this
        rw [Multiset.count_eq_zero.mpr hqnot, Multiset.count_replicate, if_neg (Ne.symm hq)]
    have hpow : n ^ 2 + 1 = π.1.norm.natAbs ^ e := by
      rw [← hz_norm, ← prodQ1_pfacQ1 z, hpf_eq, natAbs_norm_prodQ1]
      simp
    rw [hpow, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp [lambdaQ1, hcard, hπ_eq]
  · simp only [lambdaQ1, hcard, ↓reduceIte]
    symm
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
    rintro ⟨p, e, hp_nat, he_pos, hpe⟩
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp_nat
    have hodd : p ≠ 2 := by
      rintro rfl
      have hge5 : 5 ≤ 2 ^ e := by rw [hpe]; nlinarith
      have he3 : 2 ≤ e := by
        by_contra hlt; interval_cases e <;> norm_num at hge5
      have hdvd4 : 4 ∣ n ^ 2 + 1 := by
        rw [← hpe]
        exact dvd_trans (by norm_num : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 he3)
      have hmod : (n ^ 2 + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd4
      have hsq : (n ^ 2 + 1) % 4 = ((n % 4) ^ 2 + 1) % 4 := by
        simp [Nat.add_mod, Nat.pow_mod]
      have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases this with h | h | h | h <;> (rw [h] at hsq; omega)
    have hne0 : (pfacQ1 z).toFinset.card ≠ 0 := by
      intro h0
      have hpf0 : pfacQ1 z = 0 := Multiset.toFinset_eq_empty.mp (Finset.card_eq_zero.mp h0)
      have hz1 : z = oneQ1 := by rw [← prodQ1_pfacQ1 z, hpf0, ← pfacQ1_oneQ1, prodQ1_pfacQ1]
      have : z.1.norm.natAbs = 1 := by rw [hz1]; decide
      rw [hz_norm] at this; nlinarith
    have hge2 : 1 < (pfacQ1 z).toFinset.card := by omega
    obtain ⟨π₁, hπ₁S, π₂, hπ₂S, hne⟩ := Finset.one_lt_card.mp hge2
    have hπ₁ : π₁ ∈ pfacQ1 z := Multiset.mem_toFinset.mp hπ₁S
    have hπ₂ : π₂ ∈ pfacQ1 z := Multiset.mem_toFinset.mp hπ₂S
    have hp1 : π₁.1.norm.natAbs = p := by
      have hpr := hfac_prime π₁ hπ₁
      have hdvd : π₁.1.norm.natAbs ∣ p ^ e := by
        rw [hpe, ← hz_norm]
        have hle : pfacQ1 π₁ ≤ pfacQ1 z := by
          have : pfacQ1 π₁ = {π₁} := pfacQ1_eq_of_associated_prod (M := {π₁})
            (fun q hq => by rw [Multiset.mem_singleton.mp hq]; exact pfacQ1_irreducible hπ₁) (by simp)
          rw [this, Multiset.singleton_le]; exact hπ₁
        obtain ⟨r, hr⟩ := pfacQ1_le_iff_dvd.mp hle
        have hn1 := congrArg Zsqrtd.norm hr
        rw [Zsqrtd.norm_mul] at hn1
        refine ⟨r.norm.natAbs, ?_⟩
        have : (z.1.norm.natAbs : ℤ) = (π₁.1.norm.natAbs : ℤ) * (r.norm.natAbs : ℤ) := by
          rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
            GaussianInt.abs_natCast_norm, hn1]
        exact_mod_cast this
      exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hdvd)
    have hp2 : π₂.1.norm.natAbs = p := by
      have hpr := hfac_prime π₂ hπ₂
      have hdvd : π₂.1.norm.natAbs ∣ p ^ e := by
        rw [hpe, ← hz_norm]
        have hle : pfacQ1 π₂ ≤ pfacQ1 z := by
          have : pfacQ1 π₂ = {π₂} := pfacQ1_eq_of_associated_prod (M := {π₂})
            (fun q hq => by rw [Multiset.mem_singleton.mp hq]; exact pfacQ1_irreducible hπ₂) (by simp)
          rw [this, Multiset.singleton_le]; exact hπ₂
        obtain ⟨r, hr⟩ := pfacQ1_le_iff_dvd.mp hle
        have hn1 := congrArg Zsqrtd.norm hr
        rw [Zsqrtd.norm_mul] at hn1
        refine ⟨r.norm.natAbs, ?_⟩
        have : (z.1.norm.natAbs : ℤ) = (π₂.1.norm.natAbs : ℤ) * (r.norm.natAbs : ℤ) := by
          rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
            GaussianInt.abs_natCast_norm, hn1]
        exact_mod_cast this
      exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hdvd)
    have hmul1 : π₁.1 * star π₁.1 = (p : GaussianInt) := by
      have hcast : ((p : ℕ) : GaussianInt) = (π₁.1.norm : GaussianInt) := by
        rw [← hp1, ← Int.cast_natCast, GaussianInt.abs_natCast_norm]
      rw [hcast, Zsqrtd.norm_eq_mul_conj]
    have hdvd_p2 : π₂.1 ∣ (p : GaussianInt) := by
      refine ⟨star π₂.1, ?_⟩
      have hcast : ((p : ℕ) : GaussianInt) = (π₂.1.norm : GaussianInt) := by
        rw [← hp2, ← Int.cast_natCast, GaussianInt.abs_natCast_norm]
      rw [hcast, Zsqrtd.norm_eq_mul_conj]
    rw [← hmul1] at hdvd_p2
    have hnot_dvd : ¬ (π₂.1 ∣ π₁.1) := by
      intro hd
      obtain ⟨r, hr⟩ := hd
      have hrn : r.norm.natAbs = 1 := by
        have hn1 := congrArg Zsqrtd.norm hr
        rw [Zsqrtd.norm_mul] at hn1
        have hnat : p = p * r.norm.natAbs := by
          have hcast : (π₁.1.norm.natAbs : ℤ) = (π₂.1.norm.natAbs : ℤ) * (r.norm.natAbs : ℤ) := by
            rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
              GaussianInt.abs_natCast_norm, hn1]
          rw [hp1, hp2] at hcast
          exact Int.ofNat.inj hcast
        have := hp.pos; nlinarith
      have hunit : IsUnit r := (isUnit_iff_norm_eq_one r).mpr (by
        have := GaussianInt.abs_natCast_norm r; omega)
      exact hne (Subtype.ext (isQ1_eq_of_associated π₂.2 π₁.2 ⟨hunit.unit, hr.symm⟩)).symm
    have hπ₂_dvd_star : π₂.1 ∣ star π₁.1 :=
      ((pfacQ1_irreducible hπ₂).prime.dvd_or_dvd hdvd_p2).resolve_left hnot_dvd
    have hass_star : Associated π₂.1 (star π₁.1) := by
      obtain ⟨r, hr⟩ := hπ₂_dvd_star
      have hns : (star π₁.1).norm.natAbs = p := by
        have : (star π₁.1).norm = π₁.1.norm := by rw [norm_gaussian_eq, norm_gaussian_eq]; simp
        rw [this, hp1]
      have hrn : r.norm.natAbs = 1 := by
        have hn1 := congrArg Zsqrtd.norm hr
        rw [Zsqrtd.norm_mul] at hn1
        have hnat : p = p * r.norm.natAbs := by
          have hcast : ((star π₁.1).norm.natAbs : ℤ) = (π₂.1.norm.natAbs : ℤ) * (r.norm.natAbs : ℤ) := by
            rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
              GaussianInt.abs_natCast_norm, hn1]
          rw [hns, hp2] at hcast
          exact Int.ofNat.inj hcast
        have := hp.pos; nlinarith
      have hunit : IsUnit r := (isUnit_iff_norm_eq_one r).mpr (by
        have := GaussianInt.abs_natCast_norm r; omega)
      exact ⟨hunit.unit, hr.symm⟩
    have hdvd_z1 : π₁.1 ∣ z.1 := pfacQ1_le_iff_dvd.mp (by
      have : pfacQ1 π₁ = {π₁} := pfacQ1_eq_of_associated_prod (M := {π₁})
        (fun q hq => by rw [Multiset.mem_singleton.mp hq]; exact pfacQ1_irreducible hπ₁) (by simp)
      rw [this, Multiset.singleton_le]; exact hπ₁)
    have hdvd_z2 : π₂.1 ∣ z.1 := pfacQ1_le_iff_dvd.mp (by
      have : pfacQ1 π₂ = {π₂} := pfacQ1_eq_of_associated_prod (M := {π₂})
        (fun q hq => by rw [Multiset.mem_singleton.mp hq]; exact pfacQ1_irreducible hπ₂) (by simp)
      rw [this, Multiset.singleton_le]; exact hπ₂)
    have hstar_dvd_z : star π₁.1 ∣ z.1 := hass_star.dvd_iff_dvd_left.mp hdvd_z2
    have hπ₁_dvd_starz : π₁.1 ∣ star z.1 := by
      obtain ⟨r, hr⟩ := hstar_dvd_z
      refine ⟨star r, ?_⟩
      simpa [star_mul, star_star, mul_comm] using congrArg star hr
    have hπ₁_dvd_2i : π₁.1 ∣ (⟨0, 2⟩ : GaussianInt) := by
      have hsub : z.1 - star z.1 = ⟨0, 2⟩ := by ext <;> simp [z]
      rw [← hsub]
      exact dvd_sub hdvd_z1 hπ₁_dvd_starz
    obtain ⟨r, hr⟩ := hπ₁_dvd_2i
    have hn2i := congrArg Zsqrtd.norm hr
    rw [Zsqrtd.norm_mul] at hn2i
    have h4 : p ∣ 4 := by
      refine ⟨r.norm.natAbs, ?_⟩
      have h2in : (⟨0, 2⟩ : GaussianInt).norm = 4 := by rw [norm_gaussian_eq]; norm_num
      rw [h2in] at hn2i
      have : (4 : ℤ) = (p : ℤ) * (r.norm.natAbs : ℤ) := by
        rw [← hp1, GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm, hn2i]
      exact_mod_cast this
    have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_2)

end GouQuadPrimes

