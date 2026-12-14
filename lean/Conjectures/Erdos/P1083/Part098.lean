import Mathlib
import Conjectures.Erdos.P1083.Part076
import Conjectures.Erdos.P1083.Part095
import Conjectures.Erdos.P1083.Part096

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackD.Profiles.PairSelection
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
variable {d : ℕ}
private theorem pairLine_real {m : ℕ} (p q : Pt m) (hpq : p ≠ q) :
    IsRealLine (affineSpan ℝ {p, q}) := by
  dsimp [IsRealLine]
  rw [direction_affineSpan, vectorSpan_pair]
  apply finrank_span_singleton
  intro h
  exact hpq (vsub_eq_zero_iff_eq.mp h)
set_option maxHeartbeats 500000 in
theorem pair_selection_lightlines (m : ℕ) (hST : STRichLines m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Finset (Pt m)) (H hmax : ℝ), 2 ≤ H → 0 ≤ hmax →
      (∀ ℓ : AffineSubspace ℝ (Pt m), IsRealLine ℓ → (occ Q ℓ : ℝ) ≤ hmax) →
        (((Q ×ˢ Q).filter (fun pq => pq.1 ≠ pq.2 ∧
            H < (occ Q (affineSpan ℝ {pq.1, pq.2}) : ℝ))).card : ℝ) ≤
          C * ((Q.card : ℝ) ^ 2 / H + Q.card * hmax) := by
  obtain ⟨C, hC, hcore⟩ := flatslice_core m hST
  refine ⟨C, hC, ?_⟩
  intro Q H hmax hH hhmax hocc
  let line (pq : Pt m × Pt m) : AffineSubspace ℝ (Pt m) := affineSpan ℝ {pq.1, pq.2}
  let R : Finset (Pt m × Pt m) := (Q ×ˢ Q).filter (fun pq =>
    pq.1 ≠ pq.2 ∧ H < (occ Q (line pq) : ℝ))
  let L : Finset (AffineSubspace ℝ (Pt m)) := R.image line
  let fiber (ℓ : AffineSubspace ℝ (Pt m)) : Finset (Pt m × Pt m) :=
    R.filter (fun pq => line pq = ℓ)
  have hreal : ∀ ℓ ∈ L, IsRealLine ℓ := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨pq, hpq, hline⟩
    subst ℓ
    have hpair := (Finset.mem_filter.mp hpq).2
    exact pairLine_real pq.1 pq.2 hpair.1
  have hrich : ∀ ℓ ∈ L, H < (occ Q ℓ : ℝ) := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨pq, hpq, hline⟩
    subst ℓ
    exact (Finset.mem_filter.mp hpq).2.2
  have hlineData : ∀ ℓ ∈ L, IsRealLine ℓ ∧ (occ Q ℓ : ℝ) ≤ hmax := by
    intro ℓ hℓ
    exact ⟨hreal ℓ hℓ, hocc ℓ (hreal ℓ hℓ)⟩
  have hweighted := hcore Q (fun _ => (1 : ℝ)) 1 H hmax L
    (by intro q hq; simp) hH hhmax hlineData
  have hfilter : L.filter (fun ℓ => H ≤ (occ Q ℓ : ℝ)) = L := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact h.1
    · intro hℓ
      exact ⟨hℓ, (hrich ℓ hℓ).le⟩
  have hlinesum :
      (∑ ℓ ∈ L, (occ Q ℓ : ℝ) ^ 2) ≤
        C * ((Q.card : ℝ) ^ 2 / H + Q.card * hmax) := by
    rw [hfilter] at hweighted
    simpa [occ] using hweighted
  have hsumfiber : (∑ ℓ ∈ L, ((fiber ℓ).card : ℝ)) = (R.card : ℝ) := by
    have hfilterSum :
        (∑ pq ∈ R with line pq ∈ L, (1 : ℝ)) = (R.card : ℝ) := by
      calc
        (∑ pq ∈ R with line pq ∈ L, (1 : ℝ)) = ∑ pq ∈ R, (1 : ℝ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro pq hpq
          have hpqL : line pq ∈ L := Finset.mem_image.mpr ⟨pq, hpq, rfl⟩
          simp [hpqL]
        _ = (R.card : ℝ) := by simp
    calc
      (∑ ℓ ∈ L, ((fiber ℓ).card : ℝ)) =
          ∑ ℓ ∈ L, ∑ pq ∈ fiber ℓ, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro ℓ hℓ
            simp [fiber]
      _ = ∑ pq ∈ R with line pq ∈ L, (1 : ℝ) :=
            Finset.sum_fiberwise_eq_sum_filter R L line (fun _ => (1 : ℝ))
      _ = (R.card : ℝ) := hfilterSum
  have hfiber_sub (ℓ : AffineSubspace ℝ (Pt m)) :
      fiber ℓ ⊆ (Q.filter (· ∈ ℓ)) ×ˢ (Q.filter (· ∈ ℓ)) := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hpqR, hline⟩
    rcases Finset.mem_filter.mp hpqR with ⟨hpqProd, _⟩
    rcases Finset.mem_product.mp hpqProd with ⟨hp, hq⟩
    have hpℓ : pq.1 ∈ ℓ := by
      rw [← hline]
      exact by simpa [line] using (left_mem_affineSpan_pair ℝ pq.1 pq.2)
    have hqℓ : pq.2 ∈ ℓ := by
      rw [← hline]
      exact by simpa [line] using (right_mem_affineSpan_pair ℝ pq.1 pq.2)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp, hpℓ⟩,
      Finset.mem_filter.mpr ⟨hq, hqℓ⟩⟩
  have hcardfiber (ℓ : AffineSubspace ℝ (Pt m)) :
      ((fiber ℓ).card : ℝ) ≤ (occ Q ℓ : ℝ) ^ 2 := by
    have hn := Finset.card_le_card (hfiber_sub ℓ)
    have hn' : (fiber ℓ).card ≤ (occ Q ℓ) ^ 2 := by
      have hnprod : (fiber ℓ).card ≤ (Q.filter (· ∈ ℓ)).card * (Q.filter (· ∈ ℓ)).card := by
        simpa using hn
      calc
        (fiber ℓ).card ≤ (Q.filter (· ∈ ℓ)).card * (Q.filter (· ∈ ℓ)).card := hnprod
        _ = (occ Q ℓ) ^ 2 := by simp [occ, pow_two]
    exact_mod_cast hn'
  have hpair_count :
      (R.card : ℝ) ≤ ∑ ℓ ∈ L, (occ Q ℓ : ℝ) ^ 2 := by
    rw [← hsumfiber]
    exact Finset.sum_le_sum (fun ℓ hℓ => hcardfiber ℓ)
  have hresult := hpair_count.trans hlinesum
  simpa [R, line] using hresult
private theorem pairSelection_toC_injective {d : ℕ} : Function.Injective (toC (d := d)) := by
  intro x y h
  ext i
  exact Complex.ofReal_injective (congrFun h i)
private theorem pairSelection_core_empty_of_isolated_zero {d : ℕ} (hd : 1 ≤ d)
    (core : Finset (Pt d)) (hcore : CoreIsolated core 0) : core = ∅ := by
  classical
  obtain ⟨F, hFdegree, hFisolated⟩ := hcore
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let i : Fin d := ⟨0, hd⟩
  have hP := hFisolated x hx
  have hspan_le : Ideal.span F ≤ pointIdeal (toC x) := hP.1.2
  have hFzero : ∀ f ∈ F, f = 0 := by
    intro f hf
    have hdegree : f.totalDegree = 0 := Nat.eq_zero_of_le_zero (hFdegree f hf)
    have hconstant : f = MvPolynomial.C (f.coeff 0) :=
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hdegree
    have hfpoint : f ∈ pointIdeal (toC x) := hspan_le (Ideal.subset_span hf)
    have heval : MvPolynomial.eval (toC x) f = 0 := by simpa [pointIdeal] using hfpoint
    rw [hconstant] at heval
    have hcoeff : f.coeff 0 = 0 := by simpa using heval
    rw [hconstant, hcoeff]
    simp
  have hspan : Ideal.span F = ⊥ := by
    apply le_antisymm
    · exact Ideal.span_le.mpr hFzero
    · exact bot_le
  have hPbot := hP
  rw [hspan, Ideal.minimalPrimes_eq_subsingleton_self] at hPbot
  have hpointbot : pointIdeal (toC x) = ⊥ := by simpa using hPbot
  have hvar : MvPolynomial.X i - MvPolynomial.C (toC x i) ∈ pointIdeal (toC x) := by
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have : y = toC x := Set.mem_singleton_iff.mp hy
    subst y
    simp
  have hvarzero : MvPolynomial.X i - MvPolynomial.C (toC x i) = 0 := by
    have h := hvar
    rw [hpointbot] at h
    exact Ideal.mem_bot.mp h
  let y : Point d := Function.update (toC x) i (toC x i + 1)
  have heval := congrArg (MvPolynomial.eval y) hvarzero
  have : (1 : ℂ) = 0 := by simpa [y, i] using heval
  exact one_ne_zero this
private def pairSelectionShift {n : ℕ} (a : Point n) : Poly n →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i)
private theorem pairSelectionShift_comp {n : ℕ} (a : Point n) :
    (pairSelectionShift a).comp (pairSelectionShift (-a)) = AlgHom.id ℂ (Poly n) ∧
      (pairSelectionShift (-a)).comp (pairSelectionShift a) = AlgHom.id ℂ (Poly n) := by
  constructor <;> ext i <;> simp [pairSelectionShift, add_assoc]
private theorem pairSelectionShift_surjective {n : ℕ} (a : Point n) :
    Function.Surjective (pairSelectionShift a) := by
  intro f
  refine ⟨pairSelectionShift (-a) f, ?_⟩
  have h := (pairSelectionShift_comp a).1
  exact congrArg (fun g : Poly n →ₐ[ℂ] Poly n => g f) h
private theorem pairSelectionShift_injective {n : ℕ} (a : Point n) :
  Function.Injective (pairSelectionShift a) := by
  intro f g h
  have h' := congrArg (fun z : Poly n => pairSelectionShift (-a) z) h
  have hf : pairSelectionShift (-a) (pairSelectionShift a f) = f := by
    simpa using congrArg (fun e : Poly n →ₐ[ℂ] Poly n => e f) (pairSelectionShift_comp a).2
  have hg : pairSelectionShift (-a) (pairSelectionShift a g) = g := by
    simpa using congrArg (fun e : Poly n →ₐ[ℂ] Poly n => e g) (pairSelectionShift_comp a).2
  calc
    f = pairSelectionShift (-a) (pairSelectionShift a f) := hf.symm
    _ = pairSelectionShift (-a) (pairSelectionShift a g) := h'
    _ = g := hg
private theorem pairSelectionShift_monomial_degree {n : ℕ} (a : Point n)
    (s : Fin n →₀ ℕ) (c : ℂ) :
    (pairSelectionShift a (MvPolynomial.monomial s c)).totalDegree ≤ s.sum fun _ e => e := by
  classical
  by_cases hc : c = 0
  · simp [pairSelectionShift, hc]
  · have hbase (i : Fin n) :
        (MvPolynomial.X i + MvPolynomial.C (a i)).totalDegree ≤ 1 := by
      calc
        _ ≤ max (MvPolynomial.X i).totalDegree (MvPolynomial.C (a i)).totalDegree :=
          MvPolynomial.totalDegree_add _ _
        _ ≤ 1 := by simp
    have hprod :
        (s.prod fun i e =>
          (MvPolynomial.X i + MvPolynomial.C (a i)) ^ e).totalDegree ≤
            s.sum fun _ e => e := by
      change (∏ i ∈ s.support,
        (MvPolynomial.X i + MvPolynomial.C (a i)) ^ s i).totalDegree ≤ _
      calc
        _ ≤ ∑ i ∈ s.support,
              ((MvPolynomial.X i + MvPolynomial.C (a i)) ^ s i).totalDegree :=
            MvPolynomial.totalDegree_finsetProd s.support _
        _ ≤ ∑ i ∈ s.support, s i := by
          apply Finset.sum_le_sum
          intro i hi
          calc
            _ ≤ s i * (MvPolynomial.X i + MvPolynomial.C (a i)).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
            _ ≤ s i * 1 := Nat.mul_le_mul_left _ (hbase i)
            _ = s i := Nat.mul_one _
        _ = s.sum fun _ e => e := rfl
    change (pairSelectionShift a (MvPolynomial.monomial s c)).totalDegree ≤ _
    rw [pairSelectionShift, MvPolynomial.aeval_monomial]
    calc
      _ ≤ (algebraMap ℂ (Poly n) c).totalDegree +
            (s.prod fun i e =>
              (MvPolynomial.X i + MvPolynomial.C (a i)) ^ e).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ s.sum fun _ e => e := by simpa using hprod
private theorem pairSelectionShift_totalDegree {n : ℕ} (a : Point n) (f : Poly n) :
    (pairSelectionShift a f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  calc
    (pairSelectionShift a (MvPolynomial.monomial s (f.coeff s))).totalDegree ≤
        s.sum fun _ e => e := pairSelectionShift_monomial_degree a s _
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hs
private theorem pairSelectionShift_pointIdeal_map {n : ℕ} (a x : Point n) :
    (pointIdeal x).map (pairSelectionShift a).toRingHom = pointIdeal (x - a) := by
  have hsurj := pairSelectionShift_surjective a
  have hcomap : (pointIdeal (x - a)).comap (pairSelectionShift a).toRingHom = pointIdeal x := by
    ext f
    rw [Ideal.mem_comap]
    change (pairSelectionShift a f) ∈ MvPolynomial.vanishingIdeal ℂ {x - a} ↔
      f ∈ MvPolynomial.vanishingIdeal ℂ {x}
    rw [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
    have heval : MvPolynomial.aeval (x - a) (pairSelectionShift a f) =
        MvPolynomial.aeval x f := by
      have hmap : (MvPolynomial.aeval (x - a)).comp (pairSelectionShift a) =
          MvPolynomial.aeval x := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [pairSelectionShift, sub_add_cancel]
      exact congrArg (fun g : Poly n →ₐ[ℂ] ℂ => g f) hmap
    constructor
    · intro hf
      have h := hf (x - a) (by simp)
      rw [heval] at h
      intro y hy
      have hyx : y = x := by simpa using hy
      subst y
      exact h
    · intro hf y hy
      have hyx : y = x - a := by simpa using hy
      subst y
      have h := hf x (by simp)
      rw [heval]
      exact h
  rw [← hcomap]
  exact Ideal.map_comap_of_surjective _ hsurj _
private theorem pairSelectionShift_isolated {n : ℕ} (a x : Point n)
    (F : Set (Poly n)) (hF : pointIdeal x ∈ (Ideal.span F).minimalPrimes) :
    pointIdeal (x - a) ∈ (Ideal.span (pairSelectionShift a '' F)).minimalPrimes := by
  let φ := pairSelectionShift a
  have hsurj : Function.Surjective φ := pairSelectionShift_surjective a
  have hinj : Function.Injective φ := pairSelectionShift_injective a
  have hker : RingHom.ker (φ : Poly n →+* Poly n) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hinj
  have hmap :
      pointIdeal (x - a) ∈ ((Ideal.span F).map (φ : Poly n →+* Poly n)).minimalPrimes := by
    rw [Ideal.minimalPrimes_map_of_surjective
      (f := (φ : Poly n →+* Poly n)) hsurj (Ideal.span F), hker, sup_bot_eq]
    exact ⟨pointIdeal x, hF, pairSelectionShift_pointIdeal_map a x⟩
  simpa [φ, Ideal.map_span] using hmap
theorem pair_selection_core (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (core : Finset (Pt d)) (L : ℕ), CoreIsolated core L →
      ∀ (p : Pt d) (Cf : ProjectiveFamily.Family d), IsDirectionalFamily Cf →
        ((core.filter (fun q => DirIn Cf p q)).card : ℝ) ≤
          C * (ProjectiveFamily.degree Cf : ℝ) * (L : ℝ) ^ 2 := by
  refine ⟨1, by norm_num, ?_⟩
  intro core L hcore p Cf hCf
  let selected : Finset (Pt d) := core.filter (fun q => DirIn Cf p q)
  by_cases hLzero : L = 0
  · have hcore0 : CoreIsolated core 0 := by simpa [hLzero] using hcore
    have hcoreEmpty := pairSelection_core_empty_of_isolated_zero (by omega) core hcore0
    simp [selected, hcoreEmpty, hLzero]
  · have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hLzero
    obtain ⟨F, hFdegree, hFisolated⟩ := hcore
    let onCurve (γ : ProjectiveVariety d) (q : Pt d) : Prop :=
      ∃ h : toC q ≠ toC p, radialProjection (toC p) (toC q) h ∈ γ.points
    let curvePoints (γ : ProjectiveVariety d) : Finset (Pt d) :=
      core.filter (onCurve γ)
    have hcurveBound (γ : ProjectiveVariety d) (hγ : γ ∈ Cf) :
        ((curvePoints γ).card : ℝ) ≤ (γ.degree : ℝ) * (L : ℝ) ^ 2 := by
      by_cases hnonempty : (curvePoints γ).Nonempty
      · obtain ⟨q, hq⟩ := hnonempty
        have hqmem := Finset.mem_filter.mp hq
        obtain ⟨hqcore, ⟨hqp, hproj⟩⟩ := hqmem
        have hγdata := hCf γ hγ
        have hγirr : γ.IsIrreducible := hγdata.1
        have hγdim : γ.dimension = 1 := hγdata.2.1
        have hγpts : γ.points.Nonempty := ⟨radialProjection (toC p) (toC q) hqp, hproj⟩
        let cone : AffineVariety d := γ.affineCone
        have hconeDim : cone.dimension = 2 := by
          rw [ProjectiveVariety.dimension_cone γ hγpts, hγdim]
        have hconePure : cone.IsPure 2 := by
          intro W
          have hWmin : W.val ∈ cone.ideal.minimalPrimes := W.property
          have hconeIrr : cone.ideal.IsPrime := hγirr
          have hWeq : W.val = cone.ideal := le_antisymm
            (hWmin.2 ⟨hconeIrr, le_rfl⟩ hWmin.1.2) hWmin.1.2
          have hWvar : W.variety = cone := AffineVariety.ext hWeq
          rw [hWvar]
          exact hconeDim
        let E : Set (Poly d) := pairSelectionShift (toC p) '' F
        have hEdegree : ∀ f ∈ E, f.totalDegree ≤ L := by
          intro f hf
          rcases (Set.mem_image (pairSelectionShift (toC p)) F f).mp hf with ⟨g, hg, rfl⟩
          exact (pairSelectionShift_totalDegree (toC p) g).trans (hFdegree g hg)
        let translated : Finset (Point d) :=
          (curvePoints γ).image (fun q => toC q - toC p)
        have htranslatedCard : translated.card = (curvePoints γ).card := by
          apply Finset.card_image_iff.mpr
          intro q hq r hr hqr
          apply pairSelection_toC_injective
          have hqr' := congrArg (fun z : Point d => z + toC p) hqr
          simpa using hqr'
        have htranslatedIso : ∀ z ∈ translated,
            pointIdeal z ∈ (cone.ideal ⊔ Ideal.span E).minimalPrimes := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
          have hqmem := Finset.mem_filter.mp hq
          obtain ⟨hqcore, ⟨hqp, hproj⟩⟩ := hqmem
          have hprojective :
              Projectivization.mk ℂ (toC q - toC p) (sub_ne_zero.mpr hqp) ∈ γ.points := by
            simpa [radialProjection] using hproj
          have hconePoint : toC q - toC p ∈ cone.points :=
            (ProjectiveVariety.mem_points_mk_iff γ (toC q - toC p) _).mp hprojective
          have hshifted := pairSelectionShift_isolated (toC p) (toC q) F
            (hFisolated q hqcore)
          have hpointShifted :
              pointIdeal (toC q - toC p) ∈ (Ideal.span E).minimalPrimes := by
            simpa [E] using hshifted
          have hconeLe : cone.ideal ≤ pointIdeal (toC q - toC p) := by
            intro f hf
            rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_iff]
            intro y hy
            have hy' : y = toC q - toC p := by simpa using hy
            subst y
            exact hconePoint f hf
          exact dprofiles2_minimal_of_intermediate (Ideal.span E)
            (cone.ideal ⊔ Ideal.span E) (pointIdeal (toC q - toC p))
            le_sup_right (sup_le hconeLe hpointShifted.1.2) hpointShifted
        have hbezout := TrackA.fa_bezout_relative_points cone 2 hconePure E L hL
          hEdegree translated htranslatedIso
        have hconeDegree : cone.degree = γ.degree := ProjectiveVariety.degree_cone γ
        have htranslatedBound :
            ((curvePoints γ).card : ℚ) ≤ γ.degree * (L : ℚ) ^ 2 := by
          rw [← htranslatedCard, ← hconeDegree]
          exact hbezout
        exact_mod_cast htranslatedBound
      · have hcardzero : (curvePoints γ).card = 0 := by
          have hempty : curvePoints γ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
          simp [hempty]
        have hγdata := hCf γ hγ
        have hγirr : γ.IsIrreducible := hγdata.1
        have hdegLower : 1 ≤ γ.degree := by
          rw [← ProjectiveVariety.degree_cone γ]
          exact AffineVariety.one_le_degree γ.affineCone hγirr.ne_top
        have hdegNonneg : 0 ≤ (γ.degree : ℝ) := by
          exact_mod_cast (le_trans (by norm_num : (0 : ℚ) ≤ 1) hdegLower)
        rw [hcardzero]
        exact_mod_cast (mul_nonneg hdegNonneg (sq_nonneg (L : ℝ)))
    have hselectedCover : selected ⊆ Cf.biUnion curvePoints := by
      intro q hq
      have hqmem := Finset.mem_filter.mp hq
      obtain ⟨hqcore, hDir⟩ := hqmem
      rcases hDir with ⟨hqp, hfamily⟩
      rcases Set.mem_iUnion.mp hfamily with ⟨γ, hγfamily⟩
      rcases Set.mem_iUnion.mp hγfamily with ⟨hγ, hγpoint⟩
      exact Finset.mem_biUnion.mpr ⟨γ, hγ,
        Finset.mem_filter.mpr ⟨hqcore, ⟨hqp, hγpoint⟩⟩⟩
    have hselectedBound :
        (selected.card : ℝ) ≤ ∑ γ ∈ Cf, ((curvePoints γ).card : ℝ) := by
      calc
        (selected.card : ℝ) ≤ ((Cf.biUnion curvePoints).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hselectedCover
        _ ≤ ((∑ γ ∈ Cf, (curvePoints γ).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        _ = ∑ γ ∈ Cf, ((curvePoints γ).card : ℝ) := by simp
    have hsumBound :
        (∑ γ ∈ Cf, ((curvePoints γ).card : ℝ)) ≤
          ∑ γ ∈ Cf, (γ.degree : ℝ) * (L : ℝ) ^ 2 :=
      Finset.sum_le_sum fun γ hγ => hcurveBound γ hγ
    calc
      (selected.card : ℝ) ≤ ∑ γ ∈ Cf, ((curvePoints γ).card : ℝ) := hselectedBound
      _ ≤ ∑ γ ∈ Cf, (γ.degree : ℝ) * (L : ℝ) ^ 2 := hsumBound
      _ = (ProjectiveFamily.degree Cf : ℝ) * (L : ℝ) ^ 2 := by
        rw [← Finset.sum_mul]
        simp [ProjectiveFamily.degree]
      _ = 1 * (ProjectiveFamily.degree Cf : ℝ) * (L : ℝ) ^ 2 := by ring
      _ = _ := by rfl
private def pairSelectionRestrictLine {d : ℕ} (q r : Pt d) :
    Poly d →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun i =>
    Polynomial.C (toC q i) + Polynomial.X * Polynomial.C (toC r i - toC q i)
private theorem pairSelection_realLine_isRealFlat {d : ℕ} (Y : AffineVariety d)
    (hline : IsLine Y) (q r : Pt d) (hqr : q ≠ r)
    (hq : toC q ∈ Y) (hr : toC r ∈ Y) : IsRealFlat Y := by
  classical
  rcases hline with ⟨a, v, hv, hYpoints⟩
  let Lc : AffineSubspace ℂ (Point d) := AffineSubspace.mk' a (ℂ ∙ v)
  have hY_Lc : Y.points = (Lc : Set (Point d)) := by
    ext z
    rw [hYpoints]
    change (∃ t : ℂ, z = a + t • v) ↔ z ∈ Lc
    rw [AffineSubspace.mem_mk']
    constructor
    · rintro ⟨t, rfl⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨t, by simp⟩
    · intro hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have ht' : z - a = t • v := by simpa using ht.symm
      calc
        z = (z - a) + a := by abel
        _ = t • v + a := by rw [ht']
        _ = a + t • v := by abel
  have hqLc : toC q ∈ Lc := by
    change toC q ∈ Y.points at hq
    rw [hY_Lc] at hq
    exact hq
  have hrLc : toC r ∈ Lc := by
    change toC r ∈ Y.points at hr
    rw [hY_Lc] at hr
    exact hr
  have hqrC : toC q ≠ toC r := by
    intro h
    exact hqr (pairSelection_toC_injective h)
  have hlineLe : affineSpan ℂ ({toC q, toC r} : Set (Point d)) ≤ Lc :=
    affineSpan_pair_le_of_mem_of_mem hqLc hrLc
  have hdirLine : Module.finrank ℂ
      (affineSpan ℂ ({toC q, toC r} : Set (Point d))).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    apply finrank_span_singleton
    intro hz
    exact hqrC (sub_eq_zero.mp hz)
  have hdirLc : Module.finrank ℂ Lc.direction = 1 := by
    dsimp [Lc]
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton hv
  have hdirEq :
      (affineSpan ℂ ({toC q, toC r} : Set (Point d))).direction = Lc.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hlineLe)
      (by rw [hdirLine, hdirLc])
  have hlineEq : affineSpan ℂ ({toC q, toC r} : Set (Point d)) = Lc :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirEq
      ⟨toC q, left_mem_affineSpan_pair ℂ (toC q) (toC r)⟩ hlineLe
  have hYline : Y.points =
      (affineSpan ℂ ({toC q, toC r} : Set (Point d)) : Set (Point d)) := by
    rw [hY_Lc, hlineEq]
  let F : AffineSubspace ℝ (Pt d) := affineSpan ℝ ({q, r} : Set (Pt d))
  let T : Set (Point d) := toC '' (F : Set (Pt d))
  have hF_nonempty : (F : Set (Pt d)).Nonempty := by
    exact ⟨q, left_mem_affineSpan_pair ℝ q r⟩
  have hTsubset : T ⊆ Y.points := by
    intro z hz
    rcases (Set.mem_image toC (F : Set (Pt d)) z).mp hz with ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ :=
      (mem_affineSpan_pair_iff_exists_lineMap_eq (p := x) (p₁ := q) (p₂ := r)).mp hx
    have hcoord : toC x = AffineMap.lineMap (toC q) (toC r) (t : ℂ) := by
      rw [← ht]
      ext i
      simp [AffineMap.lineMap_apply_module', toC]
    rw [hYline]
    rw [hcoord]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hEval (t : ℂ) (f : Poly d) :
      Polynomial.eval t (pairSelectionRestrictLine q r f) =
        MvPolynomial.eval (fun i => toC q i + t * (toC r i - toC q i)) f := by
    change Polynomial.aeval t (pairSelectionRestrictLine q r f) = _
    have hmap : (Polynomial.aeval t).comp (pairSelectionRestrictLine q r) =
        MvPolynomial.aeval (fun i => toC q i + t * (toC r i - toC q i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [pairSelectionRestrictLine]
    exact congrArg (fun φ : Poly d →ₐ[ℂ] ℂ => φ f) hmap
  have hcoordLine (t : ℂ) :
      AffineMap.lineMap (toC q) (toC r) t =
        (fun i => toC q i + t * (toC r i - toC q i)) := by
    ext i
    simp [AffineMap.lineMap_apply_module', sub_eq_add_neg]
    ring
  have hvanishing : MvPolynomial.vanishingIdeal ℂ T = Y.ideal := by
    apply le_antisymm
    · intro f hf
      rw [← AffineVariety.vanishingIdeal_points Y]
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have hzline : z ∈ affineSpan ℂ ({toC q, toC r} : Set (Point d)) := by
        simpa [hYline] using hz
      obtain ⟨t, ht⟩ :=
        (mem_affineSpan_pair_iff_exists_lineMap_eq
          (p := z) (p₁ := toC q) (p₂ := toC r)).mp hzline
      have hroots : Set.Infinite {t : ℂ | Polynomial.IsRoot (pairSelectionRestrictLine q r f) t} := by
        apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
        intro z hz
        rcases hz with ⟨t, rfl⟩
        have hxT : toC (AffineMap.lineMap q r t) ∈ T :=
          Set.mem_image_of_mem toC (AffineMap.lineMap_mem_affineSpan_pair t q r)
        have hvan := MvPolynomial.mem_vanishingIdeal_iff.mp hf _ hxT
        have hcoordReal : toC (AffineMap.lineMap q r t) =
            fun i => toC q i + (t : ℂ) * (toC r i - toC q i) := by
          ext i
          simp [AffineMap.lineMap_apply_module', toC]
          push_cast
          ring
        change Polynomial.eval (t : ℂ) (pairSelectionRestrictLine q r f) = 0
        rw [hEval]
        simpa [hcoordReal] using hvan
      have hzero : pairSelectionRestrictLine q r f = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _ hroots
      have hEvalZero := hEval t f
      rw [hzero] at hEvalZero
      have hvec : MvPolynomial.eval (fun i => toC q i + t * (toC r i - toC q i)) f = 0 := by
        simpa using hEvalZero.symm
      have hz' : z = (fun i => toC q i + t * (toC r i - toC q i)) := by
        calc
          z = AffineMap.lineMap (toC q) (toC r) t := ht.symm
          _ = _ := hcoordLine t
      rw [hz']
      have hzEval : MvPolynomial.eval (fun i => toC q i + t * (toC r i - toC q i)) f = 0 := hvec
      exact hzEval
    · intro f hf
      rw [← AffineVariety.vanishingIdeal_points Y] at hf
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hf ⊢
      intro z hz
      exact hf z (hTsubset hz)
  have hclosure : AffineVariety.closure T = Y := by
    apply AffineVariety.ext
    exact hvanishing
  exact ⟨F, hF_nonempty, by simpa [T, hclosure]⟩
private theorem pairSelection_localCarrier_exists {d : ℕ} {P : Finset (Pt d)}
    {θ ξ K : ℝ} (X : Piece d) (q : Pt d) (hq : q ∈ X.pts)
    (hX : PieceGood P θ ξ K X) (j : ℕ) (hj : j ≤ d) :
    ∃ Z, X.path.IsCarrier j Z ∧ toC q ∈ Z := by
  have hsysPoint : X.path.system j ≤ pointIdeal (toC q) := by
    apply Ideal.span_le.mpr
    rintro f ⟨i, hi, rfl⟩
    change X.path.cut i ∈ MvPolynomial.vanishingIdeal ℂ {toC q}
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    have hzx : z = toC q := Set.mem_singleton_iff.mp hz
    subst z
    exact hX.vanish q hq i
  letI : (pointIdeal (toC q)).IsPrime := (pointIdeal_isMaximal (toC q)).isPrime
  obtain ⟨I, hI, hIle⟩ := Ideal.exists_minimalPrimes_le hsysPoint
  let Z : AffineVariety d := ⟨I, hI.isPrime.isRadical⟩
  refine ⟨Z, ?_, ?_⟩
  · change I ∈ (X.path.system j).minimalPrimes
    exact hI
  · change toC q ∈ MvPolynomial.zeroLocus ℂ I
    intro f hf
    have hfp : f ∈ pointIdeal (toC q) := hIle hf
    have hvan : f ∈ MvPolynomial.vanishingIdeal ℂ {toC q} := by
      simpa [pointIdeal] using hfp
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hvan (toC q) (by simp)
private theorem pairSelection_eScale_filter_formula {d j : ℕ} (B s : ℝ) (t : Fin d → ℝ) :
    eScale B s t j =
      B ^ (Finset.univ.filter (fun i : Fin d => i.val < j)).card *
        Real.exp ((∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), t i) * s) := by
  unfold eScale cutScale testDeg
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_const, Real.exp_sum, Finset.sum_mul]
theorem pair_selection_terminal (d : ℕ) (hd : 3 ≤ d) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ ε > 0, ∃ θ₁ > 0, ∃ η > 0, ∃ ξ₀ > 0, ∃ s₁ : ℝ, ∃ N₀ : ℕ,
      ∀ (P : Finset (Pt d)) (Q : Partition d) (δ ξ K s₀ : ℝ), N₀ ≤ P.card →
        cfgM P ≤ η * cfgA P → RealFlatCap P c₀ → 0 < ξ → ξ ≤ ξ₀ → 1 ≤ K → s₁ ≤ s₀ →
        Q.Good P δ θ₁ ξ K s₀ →
        ∀ Cf : Pt d → ProjectiveFamily.Family d,
          (∀ p ∈ P, IsDirectionalFamily (Cf p) ∧
            (ProjectiveFamily.degree (Cf p) : ℝ) ≤ η * cfgN P / cfgA P) →
        ∃ τ : Pt d → Option (AffineVariety d), TerminalAssignment Q ε τ ∧
          (((P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
              ∃ Y, τ pq.2 = some Y ∧ ProjectsInto (Cf pq.1) pq.1 Y)).card : ℝ) ≤
            ε * cfgN P ^ 2 := by
  intro ε hε
  obtain ⟨ηgeo, hηgeo, Ngeo, hgeo⟩ := geo_terminal d hd c₀ hc₀ ε hε
  obtain ⟨c, Cd, hc, hCd, hbudget⟩ := prof_budget d hd
  let θbud : ℝ := c / 8
  have hθbud : 0 < θbud := by dsimp [θbud]; positivity
  obtain ⟨θB, hθB, ξB, hξB, sB, hbudget⟩ := hbudget θbud hθbud 1 (by norm_num)
  let θout : ℝ := min θB (min (ε / 8) (c / 8))
  have hθout : 0 < θout := by dsimp [θout]; positivity
  have hθoutB : θout ≤ θB := by
    dsimp [θout]
    exact min_le_left _ _
  let sOut : ℝ := max sB 0
  let m : ℕ := Nat.ceil (ε⁻¹)
  let Nout : ℕ := max Ngeo (m ^ d)
  refine ⟨θout, hθout, ηgeo, hηgeo, ξB, hξB, sOut, Nout, ?_⟩
  intro P Q δ ξ K s₀ hN hM hcap hξ hξB hK hs₀ hQ Cf hCf
  have hNgeo : Ngeo ≤ P.card := le_trans (le_max_left _ _) hN
  have hmN : m ^ d ≤ P.card := le_trans (le_max_right _ _) hN
  have hmcast : ε⁻¹ ≤ (m : ℝ) := by
    dsimp [m]
    exact Nat.le_ceil _
  have hmpos : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := by omega
    rw [hm0] at hmcast
    have : 0 < ε⁻¹ := by positivity
    linarith
  have hBpow : cfgB P ^ d = cfgN P := by
    dsimp [cfgB, cfgN]
    have hPnonneg : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPnonneg]
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hpow : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp
    rw [hpow, Real.rpow_one]
  have hmPow : (m : ℝ) ^ d ≤ cfgB P ^ d := by
    rw [hBpow]
    change (m ^ d : ℝ) ≤ (P.card : ℝ)
    exact_mod_cast hmN
  have hBnonneg : 0 ≤ cfgB P := by dsimp [cfgB]; positivity
  have hBLower : (m : ℝ) ≤ cfgB P :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hBnonneg (by omega : d ≠ 0)).mp hmPow
  have hεB : 1 ≤ ε * cfgB P := by
    calc
      1 = ε * ε⁻¹ := by field_simp
      _ ≤ ε * cfgB P := mul_le_mul_of_nonneg_left (hmcast.trans hBLower) hε.le
  have hBge : 1 ≤ cfgB P := by
    have hmOne : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
    exact hmOne.trans hBLower
  have hcandidateOfPiece (q : Pt d) (X : Piece d) (hX : X ∈ Q.pieces)
      (hq : q ∈ X.pts) :
      ∃ XY : Piece d × AffineVariety d, XY.1 ∈ Q.pieces ∧ q ∈ XY.1.pts ∧
        XY.1.path.IsCarrier (d - 1) XY.2 ∧ toC q ∈ XY.2 := by
    obtain ⟨Z, hZ, hZq⟩ := pairSelection_localCarrier_exists X q hq
      (hQ.pieces_good X hX).1 (d - 1) (by omega)
    exact ⟨(X, Z), hX, hq, hZ, hZq⟩
  let candidate (q : Pt d) : Prop :=
    ∃ XY : Piece d × AffineVariety d, XY.1 ∈ Q.pieces ∧ q ∈ XY.1.pts ∧
      XY.1.path.IsCarrier (d - 1) XY.2 ∧ toC q ∈ XY.2
  let chosen (q : Pt d) : Option (Piece d × AffineVariety d) :=
    if h : candidate q then some (Classical.choose h) else none
  have hchosenSpec (q : Pt d) (XY : Piece d × AffineVariety d)
      (hch : chosen q = some XY) :
      XY.1 ∈ Q.pieces ∧ q ∈ XY.1.pts ∧
        XY.1.path.IsCarrier (d - 1) XY.2 ∧ toC q ∈ XY.2 := by
    unfold chosen at hch
    split at hch
    · rename_i hcand
      have heq : Classical.choose hcand = XY := Option.some.inj hch
      subst XY
      exact Classical.choose_spec hcand
    · simp at hch
  let τ : Pt d → Option (AffineVariety d) := fun q =>
    match chosen q with
    | none => none
    | some XY => if IsLine XY.2 ∧ ¬ IsRealFlat XY.2 then none else some XY.2
  have hτWitness (q : Pt d) (Y : AffineVariety d) (hτ : τ q = some Y) :
      ∃ XY : Piece d × AffineVariety d, chosen q = some XY ∧ XY.2 = Y ∧
        XY.1 ∈ Q.pieces ∧ q ∈ XY.1.pts ∧
        XY.1.path.IsCarrier (d - 1) XY.2 ∧ toC q ∈ XY.2 ∧
        ¬ (IsLine XY.2 ∧ ¬ IsRealFlat XY.2) := by
    cases hch : chosen q with
    | none => simp [τ, hch] at hτ
    | some XY =>
      by_cases hbad : IsLine XY.2 ∧ ¬ IsRealFlat XY.2
      · simp [τ, hch, hbad] at hτ
      · have hY : XY.2 = Y := by
          simp [τ, hch, hbad] at hτ
          exact hτ
        subst Y
        rcases hchosenSpec q XY hch with ⟨hX, hq, hcarrier, hmem⟩
        exact ⟨XY, rfl, rfl, hX, hq, hcarrier, hmem, hbad⟩
  have hτNonbad (q : Pt d) (Y : AffineVariety d) (hτ : τ q = some Y) :
      ¬ (IsLine Y ∧ ¬ IsRealFlat Y) := by
    obtain ⟨XY, _, rfl, _, _, _, _, hbad⟩ := hτWitness q Y hτ
    exact hbad
  have hτCarrierFor (q : Pt d) (Y : AffineVariety d) (hτ : τ q = some Y) :
      ∃ X ∈ Q.pieces, q ∈ X.pts ∧ X.path.IsCarrier (d - 1) Y ∧ toC q ∈ Y := by
    obtain ⟨XY, _, hY, hX, hq, hcarrier, hmem, _⟩ := hτWitness q Y hτ
    subst Y
    exact ⟨XY.1, hX, hq, hcarrier, hmem⟩
  let assigned : Finset (Pt d) := P.filter (fun q => τ q ≠ none)
  let carriers : Finset (AffineVariety d) :=
    assigned.image (fun q => (τ q).getD (AffineVariety.empty : AffineVariety d))
  let S : AffineVariety d → Finset (Pt d) := fun Y => P.filter (fun q => τ q = some Y)
  have hcarrierMem (Y : AffineVariety d) (hY : Y ∈ carriers) :
      ∃ q ∈ P, τ q = some Y := by
    rcases Finset.mem_image.mp hY with ⟨q, hq, hEq⟩
    have hSome : τ q ≠ none := (Finset.mem_filter.mp hq).2
    cases hτ : τ q with
    | none => contradiction
    | some Z =>
      have hZ : Z = Y := by simpa [hτ] using hEq
      have hτY : τ q = some Y := by
        rw [hτ]
        exact congrArg some hZ
      exact ⟨q, (Finset.mem_filter.mp hq).1, hτY⟩
  have hYmem (q : Pt d) (hq : q ∈ P) (Y : AffineVariety d) (hτ : τ q = some Y) :
      Y ∈ carriers := by
    apply Finset.mem_image.mpr
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, ?_⟩
    · simp [hτ]
    · simpa [hτ]
  have hAssignment : Assignment P carriers S := by
    refine ⟨?_, ?_, ?_⟩
    · intro Y hY q hq
      exact (Finset.mem_filter.mp hq).1
    · intro Y hY q hq
      have hτ : τ q = some Y := (Finset.mem_filter.mp hq).2
      obtain ⟨X, hX, hqX, hcarrier, hmem⟩ := hτCarrierFor q Y hτ
      exact hmem
    · intro Y hY Z hZ hYZ
      apply Finset.disjoint_left.mpr
      intro q hqY hqZ
      have hτY : τ q = some Y := (Finset.mem_filter.mp hqY).2
      have hτZ : τ q = some Z := (Finset.mem_filter.mp hqZ).2
      have : Y = Z := by simpa [hτY] using hτZ
      exact hYZ this
  have hcarriersCurve : ∀ Y ∈ carriers, IsCurve Y := by
    intro Y hY
    obtain ⟨q, hqP, hτ⟩ := hcarrierMem Y hY
    obtain ⟨X, hX, hqX, hcarrier, hmem⟩ := hτCarrierFor q Y hτ
    have hPiece := (hQ.pieces_good X hX).1
    have hPure := prof_partition_pure X q hqX (hPiece.vanish q hqX)
      (hPiece.proper q hqX) (d - 1) (by omega) Y ⟨hcarrier, hmem⟩
    exact ⟨hPure.1, by omega⟩
  have hUnassignedBound (X : Piece d) (hX : X ∈ Q.pieces) :
      ((X.pts.filter (fun q => τ q = none)).card : ℝ) ≤ ε * X.pts.card := by
    have hPiece := (hQ.pieces_good X hX).1
    have hPieceWidth := (hQ.pieces_good X hX).2
    have hWidthNonneg : 0 ≤ X.width := by
      exact le_trans (le_max_right sB 0) (le_trans hs₀ hPieceWidth)
    have hWidthBudget : sB ≤ X.width := le_trans (le_max_left sB 0) (le_trans hs₀ hPieceWidth)
    have hPieceBudget : PieceGood P θB ξ K X :=
      dprofiles2_pieceGood_mono P X hθoutB hWidthNonneg hPiece
    have hBud := hbudget P X ξ K hξ hξB hK hPieceBudget hWidthBudget
    obtain ⟨hTimeAbs, _, hLast, _⟩ := hBud.1
    let last : Fin d := ⟨d - 1, by omega⟩
    let early : Finset (Fin d) := Finset.univ.filter (fun i => i.val < d - 1)
    have hEarlyCard : early.card ≤ d - 1 := by
      have hinj : Function.Injective
          (fun i : {i : Fin d // i ∈ early} =>
            (⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩ : Fin (d - 1))) := by
        intro i j hij
        have hval : i.1.val = j.1.val := by
          exact congrArg (fun k : Fin (d - 1) => k.val) hij
        exact Subtype.ext (Fin.ext hval)
      have hle := Fintype.card_le_of_injective _ hinj
      simpa using hle
    have hUnion : early ∪ {last} = (Finset.univ : Finset (Fin d)) := by
      ext i
      by_cases hi : i.val < d - 1
      · simp [early, hi]
      · have hlast : i = last := Fin.ext (by simp [last]; omega)
        simp [early, hi, hlast]
    have hDisjoint : Disjoint early ({last} : Finset (Fin d)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hl
      have hiLast : i = last := Finset.mem_singleton.mp hl
      subst i
      have hiLt := (Finset.mem_filter.mp hi).2
      simp [last] at hiLt
    have hSumSplit : (∑ i : Fin d, X.path.time i) =
        (∑ i ∈ early, X.path.time i) + X.path.time last := by
      rw [← hUnion, Finset.sum_union hDisjoint]
      simp
    have hLast' : c ≤ X.path.time last := by simpa [last] using hLast
    have hEarlyBound : (∑ i ∈ early, X.path.time i) ≤ θbud - c := by
      have hTotal := (abs_le.mp hTimeAbs).2
      rw [hSumSplit] at hTotal
      linarith
    let carriersX := dprofiles2ComponentsMeeting (X.path.system (d - 1)) X.pts
    have hcarriersX : ∀ Z ∈ carriersX,
        X.path.IsCarrier (d - 1) Z ∧ ∃ x ∈ X.pts, toC x ∈ Z := by
      intro Z hZ
      have hZ' : Z ∈ dprofiles2ComponentFamily (X.path.system (d - 1)) ∧
          ∃ x ∈ X.pts, toC x ∈ Z := by
        simpa [carriersX, dprofiles2ComponentsMeeting] using hZ
      exact ⟨(dprofiles2_mem_componentFamily _ Z).mp hZ'.1, hZ'.2⟩
    obtain ⟨hdegreeX, _⟩ := hBud.2.1 (d - 1) (by omega) carriersX hcarriersX
    let badLines := carriersX.filter (fun Z => IsLine Z ∧ ¬ IsRealFlat Z)
    have hlinePointCard (Z : AffineVariety d) (hZ : Z ∈ badLines) :
        (X.pts.filter (fun q => toC q ∈ Z)).card ≤ 1 := by
      apply Finset.card_le_one_iff_subsingleton_coe.mpr
      refine ⟨fun q r => ?_⟩
      apply Subtype.ext
      have hq := Finset.mem_filter.mp q.2
      have hr := Finset.mem_filter.mp r.2
      by_contra hqr
      have hZbad := (Finset.mem_filter.mp hZ).2
      exact hZbad.2 (pairSelection_realLine_isRealFlat Z hZbad.1 q.1 r.1 hqr hq.2 hr.2)
    have hdegreeNonneg (Z : AffineVariety d) (hZ : Z ∈ carriersX) :
        0 ≤ (Z.degree : ℝ) := by
      have hirr := (hcarriersX Z hZ).1.isPrime
      have hdeg := AffineVariety.one_le_degree Z hirr.ne_top
      exact_mod_cast (le_trans (by norm_num : (0 : ℚ) ≤ 1) hdeg)
    have hbadDegreeLe :
        ∑ Z ∈ badLines, (Z.degree : ℝ) ≤ ∑ Z ∈ carriersX, (Z.degree : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (by
          intro Z hZ hnot
          exact hdegreeNonneg Z hZ)
    have hbadCardLeDegree :
        (badLines.card : ℝ) ≤ ∑ Z ∈ badLines, (Z.degree : ℝ) := by
      calc
        (badLines.card : ℝ) = ∑ Z ∈ badLines, (1 : ℝ) := by simp
        _ ≤ ∑ Z ∈ badLines, (Z.degree : ℝ) :=
          Finset.sum_le_sum (by
            intro Z hZ
            have hdata := hcarriersX Z ((Finset.mem_filter.mp hZ).1)
            have hdegree := AffineVariety.one_le_degree Z hdata.1.isPrime.ne_top
            exact_mod_cast hdegree)
    have hUnassignedSubset : X.pts.filter (fun q => τ q = none) ⊆
        badLines.biUnion (fun Z => X.pts.filter (fun q => toC q ∈ Z)) := by
      intro q hq
      have hqX := (Finset.mem_filter.mp hq).1
      have hτnone := (Finset.mem_filter.mp hq).2
      have hCand : candidate q := hcandidateOfPiece q X hX hqX
      have hChosen : chosen q = some (Classical.choose hCand) := by
        simp [chosen, hCand]
      have hbad : IsLine (Classical.choose hCand).2 ∧
          ¬ IsRealFlat (Classical.choose hCand).2 := by
        unfold τ at hτnone
        rw [hChosen] at hτnone
        by_cases hbad : IsLine (Classical.choose hCand).2 ∧
            ¬ IsRealFlat (Classical.choose hCand).2
        · exact hbad
        · simp [hbad] at hτnone
      rcases Classical.choose_spec hCand with ⟨hXYpiece, hqXY, hcarrier, hmem⟩
      have hXYeq : (Classical.choose hCand).1 = X := by
        by_contra hne
        have hdis := hQ.pieces_disjoint hXYpiece hX hne
        exact Finset.disjoint_left.mp hdis hqXY hqX
      rw [hXYeq] at hcarrier
      have hZfam : (Classical.choose hCand).2 ∈
          dprofiles2ComponentFamily (X.path.system (d - 1)) := by
        apply (dprofiles2_mem_componentFamily _ (Classical.choose hCand).2).mpr
        change ((Classical.choose hCand).2).ideal ∈ (X.path.system (d - 1)).minimalPrimes
        exact hcarrier
      have hZmeet : ∃ x ∈ X.pts, toC x ∈ (Classical.choose hCand).2 := ⟨q, hqX, hmem⟩
      have hZA : (Classical.choose hCand).2 ∈ carriersX := by
        simp [carriersX, dprofiles2ComponentsMeeting, hZfam, hZmeet]
      have hZbad : (Classical.choose hCand).2 ∈ badLines :=
        Finset.mem_filter.mpr ⟨hZA, hbad⟩
      exact Finset.mem_biUnion.mpr ⟨(Classical.choose hCand).2, hZbad,
        Finset.mem_filter.mpr ⟨hqX, hmem⟩⟩
    have hUnassignedCard :
        ((X.pts.filter (fun q => τ q = none)).card : ℝ) ≤ (badLines.card : ℝ) := by
      calc
        ((X.pts.filter (fun q => τ q = none)).card : ℝ) ≤
            ((badLines.biUnion (fun Z => X.pts.filter (fun q => toC q ∈ Z))).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hUnassignedSubset
        _ ≤ ((∑ Z ∈ badLines, (X.pts.filter (fun q => toC q ∈ Z)).card : ℕ) : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
        _ = ∑ Z ∈ badLines, ((X.pts.filter (fun q => toC q ∈ Z)).card : ℝ) := by simp
        _ ≤ ∑ Z ∈ badLines, (1 : ℝ) :=
              Finset.sum_le_sum (by intro Z hZ; exact_mod_cast hlinePointCard Z hZ)
        _ = (badLines.card : ℝ) := by simp
    have htotalDegree := hUnassignedCard.trans (hbadCardLeDegree.trans
      (hbadDegreeLe.trans hdegreeX))
    have hsumEarly :
        (∑ i ∈ early, X.path.time i) ≤ θbud - c := hEarlyBound
    have hscale := pairSelection_eScale_filter_formula (B := cfgB P) (s := X.width)
      (t := X.path.time) (j := d - 1)
    have hscale' : eScale (cfgB P) X.width X.path.time (d - 1) =
        cfgB P ^ early.card * Real.exp ((∑ i ∈ early, X.path.time i) * X.width) := by
      simpa [early] using hscale
    have hcardEarly : early.card ≤ d - 1 := by
      have hinj : Function.Injective
          (fun i : {i : Fin d // i ∈ early} =>
            (⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩ : Fin (d - 1))) := by
        intro i j hij
        have hval : i.1.val = j.1.val := by
          have h := congrArg (fun k : Fin (d - 1) => k.val) hij
          simpa using h
        exact Subtype.ext (Fin.ext hval)
      have hle := Fintype.card_le_of_injective _ hinj
      simpa using hle
    have hpowEarly : cfgB P ^ early.card ≤ cfgB P ^ (d - 1) :=
      pow_le_pow_right₀ hBge hcardEarly
    have hsumExp :
        Real.exp ((∑ i ∈ early, X.path.time i) * X.width) *
            Real.exp (θbud * X.width) ≤
          Real.exp ((2 * θbud - c) * X.width) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcoef : (∑ i ∈ early, X.path.time i) + θbud ≤ 2 * θbud - c := by
        linarith
      have h := mul_le_mul_of_nonneg_right hcoef hWidthNonneg
      calc
        (∑ i ∈ early, X.path.time i) * X.width + θbud * X.width =
            ((∑ i ∈ early, X.path.time i) + θbud) * X.width := by ring
        _ ≤ (2 * θbud - c) * X.width := h
    have hscaleBound :
        eScale (cfgB P) X.width X.path.time (d - 1) * Real.exp (θbud * X.width) ≤
          cfgB P ^ (d - 1) * Real.exp ((2 * θbud - c) * X.width) := by
      rw [hscale']
      calc
        cfgB P ^ early.card *
            Real.exp ((∑ i ∈ early, X.path.time i) * X.width) *
              Real.exp (θbud * X.width) ≤
            cfgB P ^ early.card * Real.exp ((2 * θbud - c) * X.width) := by
              calc
                _ = cfgB P ^ early.card *
                    (Real.exp ((∑ i ∈ early, X.path.time i) * X.width) *
                      Real.exp (θbud * X.width)) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hsumExp (by positivity)
        _ ≤ cfgB P ^ (d - 1) * Real.exp ((2 * θbud - c) * X.width) := by
              exact mul_le_mul_of_nonneg_right hpowEarly (Real.exp_nonneg _)
    have hthetaCoeff : 2 * θbud + θout ≤ c := by
      dsimp [θbud]
      have hθoutc : θout ≤ c / 8 := by
        dsimp [θout]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      nlinarith only [hc, hθoutc]
    have hExpFinal : Real.exp ((2 * θbud - c) * X.width) ≤ Real.exp (-θout * X.width) := by
      apply Real.exp_le_exp.mpr
      have hcoef : 2 * θbud - c ≤ -θout := by linarith only [hthetaCoeff]
      exact mul_le_mul_of_nonneg_right hcoef hWidthNonneg
    have hpowBudget : cfgB P ^ (d - 1) ≤ ε * cfgB P ^ d := by
      calc
        cfgB P ^ (d - 1) = cfgB P ^ (d - 1) * 1 := by simp
        _ ≤ cfgB P ^ (d - 1) * (ε * cfgB P) :=
          mul_le_mul_of_nonneg_left hεB (by positivity)
        _ = ε * cfgB P ^ d := by
          calc
            cfgB P ^ (d - 1) * (ε * cfgB P) =
                ε * (cfgB P ^ (d - 1) * cfgB P) := by ring
            _ = ε * cfgB P ^ ((d - 1) + 1) := by rw [pow_succ]
            _ = ε * cfgB P ^ d := by
              rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hscaleN :
        eScale (cfgB P) X.width X.path.time (d - 1) * Real.exp (θbud * X.width) ≤
          ε * cfgN P * Real.exp (-θout * X.width) := by
      calc
        _ ≤ cfgB P ^ (d - 1) * Real.exp ((2 * θbud - c) * X.width) := hscaleBound
        _ ≤ cfgB P ^ (d - 1) * Real.exp (-θout * X.width) :=
          mul_le_mul_of_nonneg_left hExpFinal (by positivity)
        _ ≤ ε * cfgB P ^ d * Real.exp (-θout * X.width) :=
          mul_le_mul_of_nonneg_right hpowBudget (Real.exp_nonneg _)
        _ = ε * cfgN P * Real.exp (-θout * X.width) := by rw [hBpow]
    calc
      ((X.pts.filter (fun q => τ q = none)).card : ℝ) ≤
          eScale (cfgB P) X.width X.path.time (d - 1) * Real.exp (θbud * X.width) := htotalDegree
      _ ≤ ε * cfgN P * Real.exp (-θout * X.width) := hscaleN
      _ ≤ ε * X.pts.card := by
        have hsize := hPiece.size
        have hmul := mul_le_mul_of_nonneg_left hsize hε.le
        calc
          ε * cfgN P * Real.exp (-θout * X.width) =
              ε * (cfgN P * Real.exp (-θout * X.width)) := by ring
          _ ≤ ε * X.pts.card := by simpa [mul_assoc] using hmul
  have hTerminal : TerminalAssignment Q ε τ := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX q hq Y hτ
      obtain ⟨X', hX', hq', hcarrier, hmem⟩ := hτCarrierFor q Y hτ
      by_cases hEq : X' = X
      · subst X'
        exact ⟨hcarrier, hmem⟩
      · have hdis := hQ.pieces_disjoint hX' hX hEq
        exact False.elim ((Finset.disjoint_left.mp hdis) hq' hq)
    · intro q Y hτ hline
      by_contra hreal
      exact hτNonbad q Y hτ ⟨hline, hreal⟩
    · intro X hX
      exact hUnassignedBound X hX
  have hgeoPairs := hgeo P hNgeo hM hcap Cf hCf carriers S hAssignment hcarriersCurve
    (by
      intro Y hY hline
      obtain ⟨q, hq, hτ⟩ := hcarrierMem Y hY
      exact hTerminal.realLines q Y hτ hline)
  have hpairSet :
      (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
        ∃ Y, τ pq.2 = some Y ∧ ProjectsInto (Cf pq.1) pq.1 Y) =
      terminalPairs P Cf carriers S := by
    ext pq
    rcases pq with ⟨p, q⟩
    simp only [terminalPairs, terminalPairsSel, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases h with ⟨hpq, hrest⟩
      rcases hpq with ⟨hp, hq⟩
      rcases hrest with ⟨hne, hex⟩
      rcases hex with ⟨Y, hτ, hproj⟩
      refine ⟨⟨hp, hq⟩, ⟨hne, Y, hYmem q hq Y hτ, trivial,
        Finset.mem_filter.mpr ⟨hq, hτ⟩, hproj⟩⟩
    · intro h
      rcases h with ⟨hpq, hrest⟩
      rcases hpq with ⟨hp, hq⟩
      rcases hrest with ⟨hne, hex⟩
      rcases hex with ⟨Y, hY, hrest⟩
      rcases hrest with ⟨_, hqS, hproj⟩
      have hτ : τ q = some Y := (Finset.mem_filter.mp hqS).2
      exact ⟨⟨hp, hq⟩, ⟨hne, Y, hτ, hproj⟩⟩
  refine ⟨τ, hTerminal, ?_⟩
  rw [hpairSet]
  exact hgeoPairs
set_option maxHeartbeats 1000000 in
theorem prof_pair_selection (d : ℕ) (hd : 3 ≤ d) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ ρ > 0, ∀ θ > 0, ∀ ξ > 0, ∀ K ≥ 1, ∀ s₀ : ℝ, ∃ η > 0, ∃ N₀ : ℕ,
      ∀ P : Finset (Pt d), N₀ ≤ P.card → cfgM P ≤ η * cfgA P → RealFlatCap P c₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∀ Cf : Pt d → ProjectiveFamily.Family d,
        (∀ p ∈ P, IsDirectionalFamily (Cf p) ∧
          (ProjectiveFamily.degree (Cf p) : ℝ) ≤ δ * cfgN P / cfgA P) →
        (1 - η) * cfgN P * (cfgN P - 1) ≤ ((coveredPairs P Cf).card : ℝ) →
        ∃ (Q : Partition d) (τ : Pt d → Option (AffineVariety d))
          (plx ply : Finset (Piece d)) (t : Fin d → ℝ),
          Q.Good P δ θ ξ K s₀ ∧ TerminalAssignment Q θ τ ∧
          plx ⊆ Q.pieces ∧ ply ⊆ Q.pieces ∧ plx.Nonempty ∧ ply.Nonempty ∧
          (∀ X ∈ plx ∪ ply, ∀ i, |X.path.time i - t i| ≤ ρ) ∧
          WindowVariant P δ ρ plx ply ∧
          (1 / 2 - ρ) * (poolPts plx).card * (poolPts ply).card ≤
            (((poolPts plx ×ˢ poolPts ply).filter (fun pq =>
              SelectedIncidence P Cf τ ρ pq.1 pq.2)).card : ℝ) := by
  intro ρ hρ θ hθ ξ hξ K hK s₀
  obtain ⟨a, ha, hfinite⟩ := pair_selection_finite d ρ hρ
  obtain ⟨C, hC, hcore⟩ := pair_selection_core d hd
  let ε : ℝ := min (a / 16) (θ / 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεa : ε ≤ a / 16 := min_le_left _ _
  have hεθ : ε ≤ θ := (min_le_right _ _).trans (by linarith)
  obtain ⟨θt, hθt, ηt, hηt, ξt, hξt, st, Nt, hterminal⟩ :=
    pair_selection_terminal d hd c₀ hc₀ ε hε
  let θp : ℝ := min θ (min θt (min (1 / 8) (1 / (128 * (C + 1)))))
  let ξp : ℝ := min ξ ξt
  let sp : ℝ := max s₀ (max st 1)
  have hθp : 0 < θp := by dsimp [θp]; positivity
  have hξp : 0 < ξp := by dsimp [ξp]; positivity
  have hθpθ : θp ≤ θ := min_le_left _ _
  have hθpt : θp ≤ θt := (min_le_right _ _).trans (min_le_left _ _)
  have hθp8 : θp ≤ 1 / 8 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hθpC : θp ≤ 1 / (128 * (C + 1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hξpx : ξp ≤ ξ := min_le_left _ _
  have hξpt : ξp ≤ ξt := min_le_right _ _
  have hsp1 : 1 ≤ sp := (le_max_right _ _).trans (le_max_right _ _)
  have hspt : st ≤ sp := (le_max_left _ _).trans (le_max_right _ _)
  have hsp0 : s₀ ≤ sp := le_max_left _ _
  obtain ⟨ηp, hηp, Np, hpartition⟩ := prof_partition d hd θp hθp ξp hξp K hK sp
  obtain ⟨CL, hCL, hlight⟩ := pair_selection_lightlines d (ci_st_rich d)
  obtain ⟨Nl, hthreshold⟩ := pair_selection_light_threshold d (by omega) ρ c₀ CL ε
    hρ hc₀ hCL hε
  let η : ℝ := min ηp (min ηt (min (a / 16) (1 / 64)))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηp' : η ≤ ηp := min_le_left _ _
  have hηt' : η ≤ ηt := (min_le_right _ _).trans (min_le_left _ _)
  have hηa : η ≤ a / 16 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη64 : η ≤ 1 / 64 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let N₀ : ℕ := max Np (max Nt (max Nl (max 64 (Nat.ceil (16 / a)))))
  refine ⟨η, hη, N₀, ?_⟩
  intro P hN₀ hM hcap δ hδ hδη Cf hCf hcover
  have hNp : Np ≤ P.card := (le_max_left _ _).trans hN₀
  have hNt : Nt ≤ P.card := ((le_max_left _ _).trans (le_max_right _ _)).trans hN₀
  have hNl : Nl ≤ P.card :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN₀
  have hN64 : 64 ≤ P.card :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN₀
  have hNceil : Nat.ceil (16 / a) ≤ P.card :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN₀
  have hN1 : 1 ≤ P.card := by omega
  have hNpos : 0 < cfgN P := by unfold cfgN; exact_mod_cast (by omega : 0 < P.card)
  have hN0 : 0 ≤ cfgN P := hNpos.le
  have hA0 : 0 ≤ cfgA P := by unfold cfgA; positivity
  have hNlarge : 64 ≤ cfgN P := by
    change (64 : ℝ) ≤ (P.card : ℝ)
    exact_mod_cast hN64
  have hNtail : cfgN P ≤ a / 16 * cfgN P ^ 2 := by
    have ht : 16 / a ≤ cfgN P :=
      (Nat.le_ceil _).trans (by
        change (Nat.ceil (16 / a) : ℝ) ≤ (P.card : ℝ)
        exact_mod_cast hNceil)
    have hm := (div_le_iff₀ ha).mp ht
    have hm' := mul_le_mul_of_nonneg_right hm hN0
    nlinarith
  have hMpart : cfgM P ≤ ηp * cfgA P :=
    hM.trans (mul_le_mul_of_nonneg_right hηp' hA0)
  obtain ⟨Q, hQ⟩ := hpartition P hNp hMpart δ hδ.le (hδη.trans hηp')
  have hcover' : (1 - η) * (P.card : ℝ) * ((P.card : ℝ) - 1) ≤
      (((P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
        (DirIn (Cf pq.1) pq.1 pq.2 ∨ DirIn (Cf pq.2) pq.2 pq.1))).card : ℝ) := by
    simpa only [cfgN, coveredPairs] using hcover
  have hfib : ∀ p ∈ Q.core,
      ((Q.core.filter (fun q => DirIn (Cf p) p q)).card : ℝ) ≤ C * θp * cfgN P := by
    intro p hp
    obtain ⟨hdir, hdeg⟩ := hCf p (hQ.core_subset hp)
    calc
      _ ≤ C * (ProjectiveFamily.degree (Cf p) : ℝ) * (Q.coreDeg : ℝ) ^ 2 :=
        hcore Q.core Q.coreDeg hQ.core_isolated p (Cf p) hdir
      _ ≤ C * (δ * cfgN P / cfgA P) * (Q.coreDeg : ℝ) ^ 2 := by gcongr
      _ = C * (δ * cfgN P / cfgA P * (Q.coreDeg : ℝ) ^ 2) := by ring
      _ ≤ C * (θp * cfgN P) := mul_le_mul_of_nonneg_left hQ.core_degree hC.le
      _ = _ := by ring
  have hcoreCount := pair_selection_core_count P Q.core hQ.core_subset
    (fun p q => DirIn (Cf p) p q) (C * θp * cfgN P) η hη.le hN1 (by
      convert hcover' using 1 <;> congr 2 <;> ext pq <;>
        simp only [Finset.mem_filter, Finset.mem_product]) (by
      intro p hp
      convert hfib p hp using 1 <;> congr 2 <;> ext q <;>
        simp only [Finset.mem_filter])
  have hcoreN : (Q.core.card : ℝ) ≤ cfgN P := by
    change (Q.core.card : ℝ) ≤ (P.card : ℝ)
    exact_mod_cast Finset.card_le_card hQ.core_subset
  have hcoreSmall : (Q.core.card : ℝ) ≤ cfgN P / 4 :=
    pair_selection_small_core (cfgN P) Q.core.card C θp η hNlarge (Nat.cast_nonneg _)
      hcoreN hC hθp hθpC hη64 (by simpa only [cfgN] using hcoreCount)
  have hpoolCard : ((poolPts Q.pieces).card : ℝ) =
      ∑ X ∈ Q.pieces, (X.pts.card : ℝ) := by
    dsimp [poolPts]
    exact_mod_cast Finset.card_biUnion hQ.pieces_disjoint
  have hretained : cfgN P / 2 ≤ (poolPts Q.pieces).card := by
    have hdis := hQ.discard
    rw [← hpoolCard] at hdis
    have hsmall := mul_le_mul_of_nonneg_right hθp8 hN0
    linarith only [hdis, hsmall, hcoreSmall]
  have hQt : Q.Good P δ θt ξp K sp := pair_selection_good_mono P Q δ θp θt ξp ξp
    K sp sp hθpt le_rfl le_rfl (by linarith) hQ
  have hMt : cfgM P ≤ ηt * cfgA P :=
    hM.trans (mul_le_mul_of_nonneg_right hηt' hA0)
  have hCft : ∀ p ∈ P, IsDirectionalFamily (Cf p) ∧
      (ProjectiveFamily.degree (Cf p) : ℝ) ≤ ηt * cfgN P / cfgA P := by
    intro p hp
    refine ⟨(hCf p hp).1, (hCf p hp).2.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hδη.trans hηt') hN0) hA0
  obtain ⟨τ, hτ, hT⟩ := hterminal P Q δ ξp K sp hNt hMt hcap hξp hξpt hK hspt hQt Cf hCft
  obtain ⟨hH, htail⟩ := hthreshold P hNl
  have hlineCap : ∀ ℓ : AffineSubspace ℝ (Pt d), IsRealLine ℓ →
      (occ P ℓ : ℝ) ≤ cfgN P * cfgB P ^ (-c₀) := by
    intro ℓ hℓ
    apply hcap ℓ
    intro htop
    change Module.finrank ℝ ℓ.direction = 1 at hℓ
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace,
      Fintype.card_fin] at hℓ
    omega
  have hB0 : 0 ≤ cfgB P := by unfold cfgB; positivity
  have hL := hlight P (cfgB P ^ ρ) (cfgN P * cfgB P ^ (-c₀)) hH
    (mul_nonneg hN0 (Real.rpow_nonneg hB0 _)) hlineCap
  have hLsmall : (((P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
      cfgB P ^ ρ < (occ P (affineSpan ℝ {pq.1, pq.2}) : ℝ))).card : ℝ) ≤ ε * cfgN P ^ 2 := by
    calc
      _ ≤ CL * ((P.card : ℝ) ^ 2 / cfgB P ^ ρ +
          P.card * (cfgN P * cfgB P ^ (-c₀))) := hL
      _ = (CL * (1 / cfgB P ^ ρ + cfgB P ^ (-c₀))) * cfgN P ^ 2 := by
        unfold cfgN; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htail (sq_nonneg _)
  have hdeleted := pair_selection_delete_count P (fun p q => DirIn (Cf p) p q)
    (fun p q => ∃ Y, τ q = some Y ∧ ProjectsInto (Cf p) p Y)
    (fun p q => cfgB P ^ ρ < (occ P (affineSpan ℝ {p, q}) : ℝ))
    η ε ε hη.le hN1 (by
      convert hcover' using 1 <;> congr 2 <;> ext pq <;>
        simp only [Finset.mem_filter, Finset.mem_product]) (by
      convert hT using 1 <;> congr 2 <;> ext pq <;>
        simp only [Finset.mem_filter, Finset.mem_product]) (by
      convert hLsmall using 1 <;> congr 2 <;> ext pq <;>
        simp only [Finset.mem_filter, Finset.mem_product])
  have hselected : (((P ×ˢ P).filter (fun pq =>
      ¬ SelectedIncidence P Cf τ ρ pq.1 pq.2 ∧
      ¬ SelectedIncidence P Cf τ ρ pq.2 pq.1)).card : ℝ) ≤
        (η + 2 * ε + 2 * ε) * cfgN P ^ 2 + cfgN P := by
    simpa [SelectedIncidence, not_exists, not_and, not_lt, cfgN] using hdeleted
  have hmissing : (((P ×ˢ P).filter (fun pq =>
      ¬ SelectedIncidence P Cf τ ρ pq.1 pq.2 ∧
      ¬ SelectedIncidence P Cf τ ρ pq.2 pq.1)).card : ℝ) ≤ a * cfgN P ^ 2 := by
    have hcoef : η + 2 * ε + 2 * ε ≤ 5 * a / 16 := by linarith
    have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (cfgN P))
    have hr : (a / 16) * cfgN P ^ 2 ≤ (11 * a / 16) * cfgN P ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith
    nlinarith only [hselected, hm, hNtail, hr]
  obtain ⟨plx, ply, t, hx, hy, hxn, hyn, hclose, hwindow, hdense⟩ :=
    hfinite P Q δ θp ξp K sp (SelectedIncidence P Cf τ ρ) hNpos hδ
      (hδη.trans (hηa.trans (by linarith))) (by linarith) hsp1 hQ hretained hmissing
  refine ⟨Q, τ, plx, ply, t, ?_, ?_, hx, hy, hxn, hyn, hclose, hwindow, hdense⟩
  · exact pair_selection_good_mono P Q δ θp θ ξp ξ K sp s₀ hθpθ hξpx hsp0
      (by linarith) hQ
  · refine { hτ with unassigned := ?_ }
    intro X hX
    exact (hτ.unassigned X hX).trans
      (mul_le_mul_of_nonneg_right hεθ (Nat.cast_nonneg _))
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackE.DepthProfile
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
structure SeparatedProfileSequence {d : ℕ} (regime : Regime d) where
  source : ℕ → TrackD.Piece d
  target : ℕ → TrackD.Piece d
  base_good : ∀ i, TrackD.PieceGood (regime.P i) 1 1 1 (source i) ∧
    TrackD.PieceGood (regime.P i) 1 1 1 (target i)
  good : ∀ θ : ℝ, 0 < θ → ∀ ξ : ℝ, 0 < ξ → ∀ K : ℝ, 1 ≤ K →
    ∀ᶠ i in atTop, TrackD.PieceGood (regime.P i) θ ξ K (source i) ∧
      TrackD.PieceGood (regime.P i) θ ξ K (target i)
  width_pos : ∀ i, 0 < (source i).width ∧ 0 < (target i).width
  source_grows : Tendsto (fun i => (source i).width) atTop atTop
  target_grows : Tendsto (fun i => (target i).width) atTop atTop
  source_small : Framework.LittleO (fun i => (source i).width)
    (fun i => Real.log (regime.B i))
  target_small : Framework.LittleO (fun i => (target i).width)
    (fun i => Real.log (regime.B i))
  separated : Tendsto (fun i => (source i).width / (target i).width) atTop (𝓝 0) ∨
    Tendsto (fun i => (target i).width / (source i).width) atTop (𝓝 0)
  times_close : ∀ t, Tendsto (fun i => (source i).path.time t - (target i).path.time t)
    atTop (𝓝 0)
namespace SeparatedProfileSequence
def comp {d : ℕ} {regime : Regime d} (S : SeparatedProfileSequence regime)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : SeparatedProfileSequence (regime.comp φ hφ) := by
  refine {
    source := fun i => S.source (φ i)
    target := fun i => S.target (φ i)
    base_good := fun i => S.base_good (φ i)
    good := ?_
    width_pos := fun i => S.width_pos (φ i)
    source_grows := S.source_grows.comp hφ.tendsto_atTop
    target_grows := S.target_grows.comp hφ.tendsto_atTop
    source_small := S.source_small.comp_tendsto hφ.tendsto_atTop
    target_small := S.target_small.comp_tendsto hφ.tendsto_atTop
    separated := ?_
    times_close := fun t => (S.times_close t).comp hφ.tendsto_atTop }
  · intro θ hθ ξ hξ K hK
    exact hφ.tendsto_atTop.eventually (S.good θ hθ ξ hξ K hK)
  · rcases S.separated with h | h
    · exact Or.inl (h.comp hφ.tendsto_atTop)
    · exact Or.inr (h.comp hφ.tendsto_atTop)
end SeparatedProfileSequence
structure LimitingSeparatedProfile {d : ℕ} (regime : Regime d) where
  sequence : SeparatedProfileSequence regime
  b : Fin d → ℝ
  source_limit : Framework.ProfileConverges (fun i => (sequence.source i).path.time) b
  target_limit : Framework.ProfileConverges (fun i => (sequence.target i).path.time) b
  sorted : Monotone b
  sum_zero : ∑ t, b t = 0
  balance : ∃ c : ℝ, 0 < c ∧
    b ⟨0, by have := regime.dimension_ge_three; omega⟩ ≤ -c ∧
    c ≤ b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩ ∧
    b ⟨0, by have := regime.dimension_ge_three; omega⟩ +
      b ⟨1, by have := regime.dimension_ge_three; omega⟩ ≤ -c
theorem separated_profile_limits {d : ℕ} {regime : Regime d}
    (S : SeparatedProfileSequence regime) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (T : LimitingSeparatedProfile (regime.comp φ hφ)),
      T.sequence = S.comp φ hφ := by
  have hd := regime.dimension_ge_three
  have hbounded : ∀ᶠ i in atTop, ∀ t, -1 ≤ (S.target i).path.time t ∧
      (S.target i).path.time t ≤ 2 := Eventually.of_forall fun i t => by
    have h := (S.base_good i).2.time_range t
    exact ⟨h.1, by linarith [h.2]⟩
  obtain ⟨φ, hφ, b, htarget⟩ := Framework.exists_profile_subsequence
    (fun i => (S.target i).path.time) (-1) 2 hbounded
  have hsource : Framework.ProfileConverges (fun i => (S.source (φ i)).path.time) b := by
    intro t
    have h := ((S.times_close t).comp hφ.tendsto_atTop).add (htarget t)
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using h
  have hmono : Monotone b := by
    intro t u htu
    exact le_of_tendsto_of_tendsto (htarget t) (htarget u)
      (Eventually.of_forall fun i => (S.base_good (φ i)).2.mono htu)
  have hsum : Tendsto (fun i => ∑ t, (S.target (φ i)).path.time t) atTop (𝓝 (∑ t, b t)) :=
    tendsto_finsetSum Finset.univ (fun t _ => htarget t)
  have hsumBound : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, |∑ t, (S.target (φ i)).path.time t| ≤ ε := by
    intro ε hε
    obtain ⟨θ, hθ, ξ₀, hξ₀, s₀, hbudget⟩ := TrackD.prof_budget_sum d hd ε hε
    have hξ : 0 < ξ₀ / 2 := by positivity
    have heventual : ∀ᶠ i in atTop, |∑ t, (S.target i).path.time t| ≤ ε := by
      filter_upwards [S.good θ hθ (ξ₀ / 2) hξ 1 le_rfl,
        S.target_grows.eventually_ge_atTop s₀] with i hi hwidth
      exact hbudget (regime.P i) (S.target i) (ξ₀ / 2) 1 hξ (by linarith)
        le_rfl hi.2 hwidth
    exact hφ.tendsto_atTop.eventually heventual
  have hsumZero : ∑ t, b t = 0 := by
    by_contra hne
    have hpos : 0 < |∑ t, b t| := abs_pos.mpr hne
    have h := le_of_tendsto hsum.abs (hsumBound (|∑ t, b t| / 2) (by positivity))
    linarith
  obtain ⟨c, Cd, hc, hCd, hbudgets⟩ := TrackD.prof_budget d hd
  obtain ⟨θ, hθ, ξ₀, hξ₀, s₀, hbudget⟩ := hbudgets 1 (by norm_num) 1 (by norm_num)
  have hξ : 0 < ξ₀ / 2 := by positivity
  let t₀ : Fin d := ⟨0, by omega⟩
  let t₁ : Fin d := ⟨1, by omega⟩
  let tlast : Fin d := ⟨d - 1, by omega⟩
  have hmargins : ∀ᶠ i in atTop,
      (S.target (φ i)).path.time t₀ ≤ -c ∧ c ≤ (S.target (φ i)).path.time tlast ∧
        (S.target (φ i)).path.time t₀ + (S.target (φ i)).path.time t₁ ≤ -c := by
    have heventual : ∀ᶠ i in atTop,
        (S.target i).path.time t₀ ≤ -c ∧ c ≤ (S.target i).path.time tlast ∧
          (S.target i).path.time t₀ + (S.target i).path.time t₁ ≤ -c := by
      filter_upwards [S.good θ hθ (ξ₀ / 2) hξ 1 le_rfl,
        S.target_grows.eventually_ge_atTop s₀] with i hi hwidth
      have h := hbudget (regime.P i) (S.target i) (ξ₀ / 2) 1 hξ (by linarith)
        le_rfl hi.2 hwidth
      exact ⟨h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩
    exact hφ.tendsto_atTop.eventually heventual
  have hfirst : b t₀ ≤ -c :=
    le_of_tendsto (htarget t₀) (hmargins.mono fun i hi => hi.1)
  have hlast : c ≤ b tlast :=
    ge_of_tendsto (htarget tlast) (hmargins.mono fun i hi => hi.2.1)
  have hpair : b t₀ + b t₁ ≤ -c :=
    le_of_tendsto ((htarget t₀).add (htarget t₁)) (hmargins.mono fun i hi => hi.2.2)
  let T : LimitingSeparatedProfile (regime.comp φ hφ) := {
    sequence := S.comp φ hφ
    b := b
    source_limit := hsource
    target_limit := htarget
    sorted := hmono
    sum_zero := hsumZero
    balance := ⟨c, hc, hfirst, hlast, hpair⟩ }
  exact ⟨φ, hφ, T, rfl⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.DepthDataCore
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators
noncomputable section
theorem profile_toC_injective {d : ℕ} : Function.Injective (TrackD.toC (d := d)) := by
  intro x y h
  ext t
  exact Complex.ofReal_injective (congrFun h t)
open Classical in
theorem profile_sample_size {d : ℕ} {regime : Regime d}
    (X : ℕ → TrackD.Piece d)
    (hsub : ∀ i, (X i).pts ⊆ regime.P i) (hwidth : ∀ i, 0 < (X i).width)
    (hsize : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      regime.N i * Real.exp (-ε * (X i).width) ≤ ((X i).pts.card : ℝ)) :
    Framework.ExpEquivalent (fun _ => Unit)
      (fun i _ => (((X i).pts.image TrackD.toC).card : ℝ))
      (fun i _ => regime.N i) (fun i => (X i).width) := by
  have hcard : ∀ i, ((X i).pts.image TrackD.toC).card = (X i).pts.card :=
    fun i => Finset.card_image_of_injective _ profile_toC_injective
  constructor
  · intro ε hε
    filter_upwards [hsize ε hε] with i hi
    intro u
    simpa only [hcard i] using hi
  · intro ε hε
    exact Eventually.of_forall fun i u => by
      have hN : (((X i).pts.image TrackD.toC).card : ℝ) ≤ regime.N i := by
        rw [hcard i]
        change ((X i).pts.card : ℝ) ≤ ((regime.P i).card : ℝ)
        exact_mod_cast Finset.card_le_card (hsub i)
      have he : 1 ≤ Real.exp (ε * (X i).width) :=
        Real.one_le_exp_iff.mpr (mul_nonneg hε.le (hwidth i).le)
      exact hN.trans (by simpa using mul_le_mul_of_nonneg_left he (regime.N_pos i).le)
open Classical in
theorem separated_depth_data_core {d : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) (j : ℕ) (hj₀ : 1 ≤ j) (hjd : j < d)
    (owner : ℕ → RPoint d → AffineVariety d)
    (howner : ∀ i, TrackD.CarrierAssignment {S.sequence.target i} j (owner i)) :
    ∃ D : TrackA.SeparatedDepthData regime j,
      (D.s = (fun i => (S.sequence.target i).width) ∧
        D.v = (fun i => (S.sequence.source i).width) ∧ D.b = S.b ∧
        ∀ i,
          D.centers i = (S.sequence.source i).pts.image TrackD.toC ∧
          D.targets i = (S.sequence.target i).pts.image TrackD.toC ∧
          D.carriers i = (D.targets i).image (D.owner i) ∧
          (∀ q ∈ (S.sequence.target i).pts,
            (S.sequence.target i).path.IsCarrier j (D.owner i (TrackD.toC q))) ∧
          D.pathEquations i =
            (Finset.univ.filter (fun t : Fin d => t.val < j)).image
              (S.sequence.target i).path.cut) ∧
      ∀ i q, q ∈ (S.sequence.target i).pts → D.owner i (TrackD.toC q) = owner i q := by
  classical
  let own : ℕ → Point d → AffineVariety d := fun i =>
    Function.extend TrackD.toC (owner i) (fun _ => AffineVariety.whole)
  have hown : ∀ i q, own i (TrackD.toC q) = owner i q :=
    fun i q => profile_toC_injective.extend_apply (owner i) (fun _ => AffineVariety.whole) q
  let centers := fun i => (S.sequence.source i).pts.image TrackD.toC
  let targets := fun i => (S.sequence.target i).pts.image TrackD.toC
  let carriers := fun i => (targets i).image (own i)
  let equations := fun i =>
    (Finset.univ.filter (fun t : Fin d => t.val < j)).image (S.sequence.target i).path.cut
  have hphysical : ∀ i q, q ∈ (S.sequence.target i).pts →
      (S.sequence.target i).path.IsCarrier j (own i (TrackD.toC q)) ∧
        TrackD.toC q ∈ own i (TrackD.toC q) := by
    intro i q hq
    rw [hown]
    exact howner i (S.sequence.target i) (Finset.mem_singleton_self _) q hq
  have hspan : ∀ i, Ideal.span (equations i : Set (Poly d)) =
      (S.sequence.target i).path.system j := by
    intro i
    have hset : (equations i : Set (Poly d)) =
        {f | ∃ t : Fin d, t.val < j ∧ (S.sequence.target i).path.cut t = f} := by
      ext f
      simp [equations]
    change Ideal.span (equations i : Set (Poly d)) = Ideal.span _
    rw [hset]
  have hpure : ∀ i, AffineFamily.IsPure (carriers i) (d - j) := by
    intro i Y hY
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    have hgood := (S.sequence.base_good i).2
    exact TrackD.prof_partition_pure (S.sequence.target i) x hx
      (hgood.vanish x hx) (hgood.proper x hx) j hjd.le
      (own i (TrackD.toC x)) (hphysical i x hx)
  have hcomponent : ∀ i Y, Y ∈ carriers i →
      Y.IsComponentOf (Ideal.span (equations i : Set (Poly d))) := by
    intro i Y hY
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [hspan i]
    exact (hphysical i x hx).1
  have hdegree : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      ∀ f ∈ equations i, (f.totalDegree : ℝ) ≤
        regime.B i * Real.exp (C * (S.sequence.target i).width) := by
    refine ⟨3, by norm_num, Eventually.of_forall ?_⟩
    intro i f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
    have hgood := (S.sequence.base_good i).2
    have htest : (((S.sequence.target i).path.cut t).totalDegree : ℝ) ≤
        regime.B i * Real.exp (((S.sequence.target i).path.time t + 1) *
          (S.sequence.target i).width) := by
      simpa only [TrackD.testDeg, TrackD.cfgB, Regime.B, Regime.N] using hgood.degree t
    apply htest.trans
    apply mul_le_mul_of_nonneg_left _ (regime.B_pos i).le
    apply Real.exp_le_exp.mpr
    have htime := (hgood.time_range t).2
    have hw := (S.sequence.width_pos i).2
    nlinarith
  have hsourceSize := profile_sample_size (regime := regime) S.sequence.source
    (fun i => (S.sequence.base_good i).1.subset)
    (fun i => (S.sequence.width_pos i).1) (fun ε hε => by
      filter_upwards [S.sequence.good ε hε 1 (by norm_num) 1 le_rfl] with i hi
      exact hi.1.size)
  have htargetSize := profile_sample_size (regime := regime) S.sequence.target
    (fun i => (S.sequence.base_good i).2.subset)
    (fun i => (S.sequence.width_pos i).2) (fun ε hε => by
      filter_upwards [S.sequence.good ε hε 1 (by norm_num) 1 le_rfl] with i hi
      exact hi.2.size)
  let D : TrackA.SeparatedDepthData regime j := {
    j_pos := hj₀
    j_lt := hjd
    s := fun i => (S.sequence.target i).width
    v := fun i => (S.sequence.source i).width
    s_grows := S.sequence.target_grows
    v_grows := S.sequence.source_grows
    s_small := S.sequence.target_small
    v_small := S.sequence.source_small
    separated := S.sequence.separated
    b := S.b
    b_sorted := S.sorted
    b_sum := S.sum_zero
    centers := centers
    targets := targets
    centers_subsample := fun i => Finset.image_subset_image (S.sequence.base_good i).1.subset
    targets_subsample := fun i => Finset.image_subset_image (S.sequence.base_good i).2.subset
    carriers := carriers
    carrier_pure := hpure
    owner := own
    owner_member := fun i q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩
    owner_contains := by
      intro i q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact (hphysical i x hx).2
    pathEquations := equations
    path_component := hcomponent
    path_degree := hdegree
    source_size := hsourceSize
    target_size := htargetSize }
  refine ⟨D, ⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · intro i
    exact ⟨rfl, rfl, rfl, fun q hq => (hphysical i q hq).1, rfl⟩
  · intro i q hq
    exact hown i q
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.InitialNoCapture
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators
noncomputable section
theorem initial_test_degree {d : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) (q : ℕ) :
    ∀ᶠ i in atTop, (q : ℝ) ≤
      TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.source i).width (-2) := by
  let C : ℝ := (q : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog : Tendsto (fun i => Real.log (regime.B i)) atTop atTop :=
    Real.tendsto_log_atTop.comp regime.B_tendsto
  filter_upwards [S.sequence.source_small.def (show (0 : ℝ) < (1 / 4 : ℝ) by norm_num),
    hlog.eventually_ge_atTop (max (2 * Real.log C) 0)] with i hi hbound
  have hlog₀ : 0 ≤ Real.log (regime.B i) := (le_max_right _ _).trans hbound
  have hlogC : 2 * Real.log C ≤ Real.log (regime.B i) := (le_max_left _ _).trans hbound
  have hsmall : (S.sequence.source i).width ≤ (1 / 4 : ℝ) * Real.log (regime.B i) := by
    simpa only [Real.norm_eq_abs, abs_of_pos (S.sequence.width_pos i).1,
      abs_of_nonneg hlog₀] using hi
  calc
    (q : ℝ) ≤ C := by dsimp [C]; linarith
    _ = Real.exp (Real.log C) := (Real.exp_log hC).symm
    _ ≤ Real.exp (Real.log (regime.B i) + (-2) * (S.sequence.source i).width) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [Real.exp_add, Real.exp_log (regime.B_pos i)]
      rfl
theorem initial_carrier_ideal {d : ℕ} (path : TrackD.CutPath d) (Z : AffineVariety d)
    (hZ : path.IsCarrier 0 Z) : Z.ideal = ⊥ := by
  have hsystem : path.system 0 = ⊥ := by simp [TrackD.CutPath.system]
  have h := hZ
  change Z.ideal ∈ (path.system 0).minimalPrimes at h
  rw [hsystem, Ideal.minimalPrimes_eq_subsingleton_self] at h
  exact Set.mem_singleton_iff.mp h
open Classical in
theorem source_initial_no_capture {d : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) (q : ℕ) :
    Framework.UniformLittleO
      (fun _ => {f : Poly d // f ≠ 0 ∧ f.totalDegree ≤ q})
      (fun i f => ((((S.sequence.source i).pts.image TrackD.toC).filter
        (fun p => MvPolynomial.eval p f.val = 0)).card : ℝ))
      (fun i _ => (((S.sequence.source i).pts.image TrackD.toC).card : ℝ)) := by
  classical
  intro ε hε
  filter_upwards [S.sequence.good ε hε (1 / 2) (by norm_num) 1 le_rfl,
    initial_test_degree S (q + 1)] with i hi htest
  intro f
  have hon : TrackD.OnPlateau (S.sequence.source i).path.time 0 (1 / 2) (-2) := by
    intro t
    constructor
    · intro h
      omega
    · intro h
      have hrange := (S.sequence.base_good i).1.time_range t
      linarith [hrange.1]
  have htest₁ : 1 ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
      (S.sequence.source i).width (-2) := by
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q + 1)
    exact hq.trans htest
  have hdegree : (f.val.totalDegree : ℝ) ≤
      TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.source i).width (-2) := by
    have hf : f.val.totalDegree ≤ q + 1 := f.property.2.trans (by omega)
    have hfReal : (f.val.totalDegree : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hf
    exact hfReal.trans htest
  have hcap := hi.1.noCapture 0 (by have := regime.dimension_ge_three; omega) (-2)
    hon htest₁ f.val (by simpa only [one_mul] using hdegree)
  have hsubset : (S.sequence.source i).pts.filter
      (fun x => MvPolynomial.eval (TrackD.toC x) f.val = 0) ⊆
        (S.sequence.source i).path.captured 0 (S.sequence.source i).pts f.val := by
    intro x hx
    obtain ⟨hx, heval⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx, heval, ?_⟩
    intro Z hZ
    rw [initial_carrier_ideal _ Z hZ.1]
    simpa only [Ideal.mem_bot] using f.property.1
  have hfilter : (((S.sequence.source i).pts.image TrackD.toC).filter
      (fun p => MvPolynomial.eval p f.val = 0)) =
        ((S.sequence.source i).pts.filter
          (fun x => MvPolynomial.eval (TrackD.toC x) f.val = 0)).image TrackD.toC := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, heval⟩
      exact ⟨x, ⟨hx, heval⟩, rfl⟩
    · rintro ⟨x, ⟨hx, heval⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, heval⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), hfilter,
    Finset.card_image_of_injective _ profile_toC_injective,
    Finset.card_image_of_injective _ profile_toC_injective]
  have hcount : (((S.sequence.source i).pts.filter
      (fun x => MvPolynomial.eval (TrackD.toC x) f.val = 0)).card : ℝ) ≤
      (((S.sequence.source i).path.captured 0 (S.sequence.source i).pts f.val).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  exact hcount.trans hcap
open Classical in
theorem proper_flat_test {d : ℕ} (a : TrackA.ProperFlat d) :
    ∃ f : Poly d, f ≠ 0 ∧ f.totalDegree ≤ 1 ∧
      ∀ p : Point d, p - a.val.1 ∈ a.val.2 → MvPolynomial.eval p f = 0 := by
  classical
  have htop : a.val.2 ≠ ⊤ := by
    intro h
    have heq : Module.finrank ℂ a.val.2 = d := by rw [h, finrank_top]; simp [Point]
    have hdim := a.property
    omega
  have hex : ∃ v : Point d, v ∉ a.val.2 := by
    by_contra h
    push Not at h
    exact htop (top_unique (fun v _ => h v))
  obtain ⟨v, hv⟩ := hex
  obtain ⟨lam, hlam, hmap⟩ := a.val.2.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let f := TrackD.covectorPoly lam a.val.1
  have hf : f ≠ 0 := by
    intro hf
    have heval : MvPolynomial.eval (a.val.1 + v) f = 0 := by rw [hf]; simp
    have hzero : lam v = 0 := by
      simpa only [f, TrackD.eval_covectorPoly, add_sub_cancel_left] using heval
    simpa [hzero] using hlam
  refine ⟨f, hf, TrackD.covectorPoly_degree_le_one _ _, ?_⟩
  intro p hp
  change MvPolynomial.eval p (TrackD.covectorPoly lam a.val.1) = 0
  rw [TrackD.eval_covectorPoly]
  have hm : lam (p - a.val.1) ∈ a.val.2.map lam := Submodule.mem_map.mpr ⟨_, hp, rfl⟩
  simpa only [hmap, Submodule.mem_bot] using hm
open Classical in
theorem uniform_flat_cap_of_initial {d j : ℕ} {regime : Regime d}
    (D : TrackA.SeparatedDepthData regime j) (h : D.InitialNoCapture) : D.UniformFlatCap := by
  classical
  choose f hf hdegree hvanish using proper_flat_test (d := d)
  intro ε hε
  filter_upwards [h 1 ε hε] with i hi
  intro a
  have hpoly := hi ⟨f a, hf a, hdegree a⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  have hsub : (D.centers i).filter (fun p => p - a.val.1 ∈ a.val.2) ⊆
      (D.centers i).filter (fun p => MvPolynomial.eval p (f a) = 0) := by
    intro p hp
    obtain ⟨hp, hflat⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, hvanish a p hflat⟩
  have hbound : (((D.centers i).filter (fun p => MvPolynomial.eval p (f a) = 0)).card : ℝ) ≤
      ε * ((D.centers i).card : ℝ) := by
    rw [abs_of_nonneg (show (0 : ℝ) ≤
      (((D.centers i).filter (fun p => MvPolynomial.eval p (f a) = 0)).card : ℝ) from
        Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ ((D.centers i).card : ℝ) from Nat.cast_nonneg _)] at hpoly
    exact hpoly
  have hcount : (((D.centers i).filter (fun p => p - a.val.1 ∈ a.val.2)).card : ℝ) ≤
      (((D.centers i).filter (fun p => MvPolynomial.eval p (f a) = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcount.trans hbound
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.ProfileBudgets
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
theorem cut_scale_product_le {d : ℕ} (I : Finset (Fin d))
    (B s δ : ℝ) (hB : 0 ≤ B) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (t b : Fin d → ℝ) (ht : ∀ x ∈ I, t x ≤ b x + δ) :
    (∏ x ∈ I, TrackD.cutScale B s t x) ≤
      (∏ x ∈ I, B * Real.exp (b x * s)) * Real.exp ((d : ℝ) * δ * s) := by
  have hterm (x : Fin d) (hx : x ∈ I) :
      TrackD.cutScale B s t x ≤ B * Real.exp (b x * s) * Real.exp (δ * s) := by
    change B * Real.exp (t x * s) ≤ _
    calc
      B * Real.exp (t x * s) ≤ B * Real.exp ((b x + δ) * s) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (ht x hx) hs)) hB
      _ = _ := by rw [add_mul, Real.exp_add]; ring
  have hprod := Finset.prod_le_prod₀
    (fun x (_ : x ∈ I) => mul_nonneg hB (Real.exp_pos _).le) hterm
  have hcard : (I.card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show I.card ≤ d by simpa using Finset.card_le_univ I)
  have he : Real.exp ((I.card : ℝ) * δ * s) ≤ Real.exp ((d : ℝ) * δ * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard hδ) hs)
  have hnonneg : 0 ≤ ∏ x ∈ I, B * Real.exp (b x * s) :=
    Finset.prod_nonneg (fun x _ => mul_nonneg hB (Real.exp_pos _).le)
  calc
    _ ≤ ∏ x ∈ I, (B * Real.exp (b x * s) * Real.exp (δ * s)) := hprod
    _ = (∏ x ∈ I, B * Real.exp (b x * s)) *
        Real.exp ((I.card : ℝ) * δ * s) := by
      rw [Finset.prod_mul_distrib]
      simp [Real.exp_nat_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left he hnonneg
theorem assigned_mass_le_covered {d j : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) (D : TrackA.SeparatedDepthData regime j)
    (htargets : ∀ i, D.targets i = (S.sequence.target i).pts.image TrackD.toC)
    (i : ℕ) (J : AffineFamily.Family d) :
    D.submass i J ≤ (((S.sequence.target i).pts.filter
      (fun x => ∃ Y ∈ J, TrackD.toC x ∈ Y)).card : ℝ) := by
  rw [submass_eq_assigned_card, htargets i, Finset.filter_image]
  rw [Finset.card_image_of_injective _ profile_toC_injective]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, howner⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx, D.owner i (TrackD.toC x), howner,
    D.owner_contains i (TrackD.toC x) (by rw [htargets i]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
theorem profile_depth_budgets_core {d j : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) (D : TrackA.SeparatedDepthData regime j)
    (hs : D.s = fun i => (S.sequence.target i).width) (hb : D.b = S.b)
    (htargets : ∀ i, D.targets i = (S.sequence.target i).pts.image TrackD.toC)
    (hcarriers : ∀ i, D.carriers i = (D.targets i).image (D.owner i))
    (hcarrier : ∀ i q, q ∈ (S.sequence.target i).pts →
      (S.sequence.target i).path.IsCarrier j (D.owner i (TrackD.toC q))) :
    D.DegreeBudgets := by
  have hd := regime.dimension_ge_three
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hphysical (i : ℕ) (J : AffineFamily.Family d) (hJ : J ⊆ D.carriers i) :
      ∀ Y ∈ J, (S.sequence.target i).path.IsCarrier j Y ∧
        ∃ x ∈ (S.sequence.target i).pts, TrackD.toC x ∈ Y := by
    intro Y hY
    have hY' := hJ hY
    rw [hcarriers i] at hY'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY'
    rw [htargets i] at hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨hcarrier i x hx, x, hx,
      D.owner_contains i (TrackD.toC x) (by rw [htargets i]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
  have hdegrees (i : ℕ) (J : AffineFamily.Family d) (hJ : J ⊆ D.carriers i) :
      0 ≤ (AffineFamily.degree J : ℝ) := by
    change 0 ≤ ((∑ Y ∈ J, Y.degree : ℚ) : ℝ)
    apply Rat.cast_nonneg.mpr
    apply Finset.sum_nonneg
    intro Y hY
    have hirr := (D.carrier_pure i Y (hJ hY)).1
    change 0 ≤ OAI.QuarticPowerFree.affineDegree Y.ideal
    exact le_trans (by norm_num : (0 : ℚ) ≤ 1)
      (OAI.QuarticPowerFree.one_le_affineDegree Y.ideal hirr.ne_top)
  have hbudgets : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (AffineFamily.degree (D.carriers i) : ℝ) ≤ D.degreeBudget i * Real.exp (ε * D.s i) ∧
      ∀ J : AffineFamily.Family d, J ⊆ D.carriers i →
        D.submass i J ≤ (AffineFamily.degree J : ℝ) * D.tailBudget i * Real.exp (ε * D.s i) := by
    intro ε hε
    let δ : ℝ := ε / (2 * (d : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδd : (d : ℝ) * δ = ε / 2 := by dsimp [δ]; field_simp
    obtain ⟨θ, hθ, hbezout⟩ := TrackD.prof_budget_bezout d hd (ε / 2) (by positivity)
    have htimes : ∀ᶠ i in atTop, ∀ t, (S.sequence.target i).path.time t ≤ S.b t + δ := by
      apply eventually_all.mpr
      intro t
      exact (S.target_limit t).eventually (eventually_le_nhds (by linarith : S.b t < S.b t + δ))
    filter_upwards [S.sequence.good θ hθ 1 (by norm_num) 1 le_rfl, htimes] with i hi ht
    have hwidth := (S.sequence.width_pos i).2.le
    have hpre := cut_scale_product_le (Finset.univ.filter (fun t : Fin d => t.val < j))
      (regime.B i) (D.s i) δ (regime.B_pos i).le (by simpa only [hs] using hwidth)
      hδ.le (S.sequence.target i).path.time D.b (fun t _ => by simpa only [hb] using ht t)
    have htail := cut_scale_product_le (Finset.univ.filter (fun t : Fin d => j ≤ t.val))
      (regime.B i) (D.s i) δ (regime.B_pos i).le (by simpa only [hs] using hwidth)
      hδ.le (S.sequence.target i).path.time D.b (fun t _ => by simpa only [hb] using ht t)
    have hpre' : TrackD.eScale (TrackD.cfgB (regime.P i)) (S.sequence.target i).width
        (S.sequence.target i).path.time j ≤ D.degreeBudget i * Real.exp (ε / 2 * D.s i) := by
      simpa only [TrackD.eScale, TrackD.cfgB, Regime.B, Regime.N, hs, hδd,
        TrackA.SeparatedDepthData.degreeBudget, TrackA.SeparatedDepthData.cutDegree] using hpre
    have htail' : TrackD.tailScale (TrackD.cfgB (regime.P i)) (S.sequence.target i).width
        (S.sequence.target i).path.time j ≤ D.tailBudget i * Real.exp (ε / 2 * D.s i) := by
      simpa only [TrackD.tailScale, TrackD.cfgB, Regime.B, Regime.N, hs, hδd,
        TrackA.SeparatedDepthData.tailBudget, TrackA.SeparatedDepthData.cutDegree] using htail
    have hcombine (a : ℝ) : a * Real.exp (ε / 2 * D.s i) * Real.exp (ε / 2 * D.s i) =
        a * Real.exp (ε * D.s i) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    constructor
    · have h := (hbezout (regime.P i) (S.sequence.target i) 1 1 hi.2 hwidth j D.j_lt.le
        (D.carriers i) (hphysical i _ le_rfl)).1
      have h' : (AffineFamily.degree (D.carriers i) : ℝ) ≤
          TrackD.eScale (TrackD.cfgB (regime.P i)) (S.sequence.target i).width
            (S.sequence.target i).path.time j * Real.exp (ε / 2 * D.s i) := by
        simpa only [AffineFamily.degree, Rat.cast_sum, hs] using h
      exact h'.trans ((mul_le_mul_of_nonneg_right hpre' (Real.exp_pos _).le).trans_eq (hcombine _))
    · intro J hJ
      have h := (hbezout (regime.P i) (S.sequence.target i) 1 1 hi.2 hwidth j D.j_lt.le
        J (hphysical i J hJ)).2
      have h' : D.submass i J ≤ (AffineFamily.degree J : ℝ) *
          TrackD.tailScale (TrackD.cfgB (regime.P i)) (S.sequence.target i).width
            (S.sequence.target i).path.time j * Real.exp (ε / 2 * D.s i) := by
        exact (assigned_mass_le_covered S D htargets i J).trans
          (by simpa only [AffineFamily.degree, Rat.cast_sum, hs] using h)
      calc
        D.submass i J ≤ _ := h'
        _ ≤ (AffineFamily.degree J : ℝ) * (D.tailBudget i * Real.exp (ε / 2 * D.s i)) *
            Real.exp (ε / 2 * D.s i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail' (hdegrees i J hJ))
            (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc, hcombine]
  constructor
  · intro ε hε
    filter_upwards [hbudgets ε hε] with i hi u
    exact hi.1
  · intro ε hε
    filter_upwards [hbudgets ε hε] with i hi J
    exact hi.2 J.val J.property
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.NarrowInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
def sourceEquations {d : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) (i : ℕ) : Finset (Poly d) :=
  Finset.univ.image (S.sequence.source i).path.cut
def sourceIsolationDegree {d : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) (i : ℕ) : ℕ :=
  max 1 ⌈regime.B i * Real.exp (3 * (S.sequence.source i).width)⌉₊
theorem source_path_isolation {d : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) :
    ∀ i, 1 ≤ sourceIsolationDegree S i ∧
      (∀ f ∈ sourceEquations S i, f.totalDegree ≤ sourceIsolationDegree S i) ∧
      TrackA.IsolatedPoints (sourceEquations S i : Set (Poly d))
        ((S.sequence.source i).pts.image TrackD.toC) := by
  intro i
  have hgood := (S.sequence.base_good i).1
  have hw_pos := (S.sequence.width_pos i).1
  have hB_pos := regime.B_pos i
  refine ⟨le_max_left 1 _, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hf
    have hdeg := hgood.degree t
    have htime := (hgood.time_range t).2
    have hscale : TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.source i).width
        ((S.sequence.source i).path.time t + 1) ≤
        regime.B i * Real.exp (3 * (S.sequence.source i).width) := by
      change regime.B i * Real.exp (((S.sequence.source i).path.time t + 1) *
        (S.sequence.source i).width) ≤ regime.B i * Real.exp (3 * (S.sequence.source i).width)
      apply mul_le_mul_of_nonneg_left _ hB_pos.le
      apply Real.exp_le_exp.mpr
      nlinarith [htime, hw_pos]
    have htotal : ((S.sequence.source i).path.cut t).totalDegree ≤
        ⌈regime.B i * Real.exp (3 * (S.sequence.source i).width)⌉₊ := by
      exact_mod_cast (hdeg.trans hscale).trans (Nat.le_ceil _)
    exact htotal.trans (le_max_right 1 _)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    let top : AffineVariety d := AffineVariety.whole
    have hsys0 : (S.sequence.source i).path.system 0 = ⊥ := by simp [TrackD.CutPath.system]
    have htopIdeal : top.ideal = ⊥ := by
      dsimp [top, AffineVariety.whole, AffineVariety.ofIdeal]
      exact Ideal.radical_bot_of_isReduced
    have htopCarrier : (S.sequence.source i).path.IsCarrier 0 top := by
      change top.ideal ∈ ((S.sequence.source i).path.system 0).minimalPrimes
      rw [hsys0, htopIdeal]
      rw [Ideal.minimalPrimes_eq_subsingleton_self]
      simp
    have htopPoint : TrackD.toC x ∈ top := by
      change TrackD.toC x ∈ top.points
      simp [top, AffineVariety.whole, AffineVariety.ofIdeal, AffineVariety.points]
    have hZ : top ∈ (S.sequence.source i).path.localCarriers 0 (TrackD.toC x) :=
      ⟨htopCarrier, htopPoint⟩
    have hmin := TrackD.dprofiles2_final_point_minimal (regime.P i) (S.sequence.source i)
      1 1 1 hgood x hx 0 (by omega) top hZ
    rw [htopIdeal, bot_sup_eq] at hmin
    have heq_range : Set.range (TrackD.dprofiles2TailCut (j := 0) (S.sequence.source i).path (by omega)) =
        (sourceEquations S i : Set (Poly d)) := by
      ext f
      simp only [Set.mem_range, sourceEquations, Finset.coe_image, Finset.coe_univ,
        Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨⟨t.val, by omega⟩, ?_⟩
        dsimp [TrackD.dprofiles2TailCut]
        congr 1
        ext
        simp
      · rintro ⟨t, rfl⟩
        refine ⟨⟨t.val, by omega⟩, ?_⟩
        dsimp [TrackD.dprofiles2TailCut]
        congr 1
        ext
        simp
    rw [heq_range] at hmin
    exact hmin
theorem source_isolation_expUpper {d : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime)
    (hnarrow : Tendsto
      (fun i => (S.sequence.source i).width / (S.sequence.target i).width)
      atTop (𝓝 0)) :
    Framework.ExpUpper (fun _ => Unit)
      (fun i _ => (sourceIsolationDegree S i : ℝ)) (fun i _ => regime.B i)
      (fun i => (S.sequence.target i).width) := by
  intro ε hε
  have hinv : Tendsto (fun i => ((S.sequence.target i).width)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp S.sequence.target_grows
  have hlog2_div : Tendsto (fun i => Real.log 2 / (S.sequence.target i).width) atTop (𝓝 0) := by
    have hmul := hinv.const_mul (Real.log 2)
    simp only [mul_zero] at hmul
    have heq : (fun i => Real.log 2 / (S.sequence.target i).width) =
        (fun i => Real.log 2 * ((S.sequence.target i).width)⁻¹) := by
      ext i; ring
    rw [heq]
    exact hmul
  have hratio : Tendsto (fun i => 3 * ((S.sequence.source i).width / (S.sequence.target i).width))
      atTop (𝓝 0) := by
    have hmul := hnarrow.const_mul 3
    simpa only [mul_zero] using hmul
  have hsum_tendsto : Tendsto (fun i =>
      3 * ((S.sequence.source i).width / (S.sequence.target i).width) +
        Real.log 2 / (S.sequence.target i).width) atTop (𝓝 0) := by
    have hsum := hratio.add hlog2_div
    simpa only [add_zero] using hsum
  have hsmall := hsum_tendsto.eventually (gt_mem_nhds hε)
  have hB_ge_one : ∀ᶠ i in atTop, 1 ≤ regime.B i :=
    regime.B_tendsto.eventually_ge_atTop 1
  filter_upwards [hsmall, hB_ge_one] with i hi hB u
  have hw_pos : 0 < (S.sequence.target i).width := (S.sequence.width_pos i).2
  have hv_pos : 0 < (S.sequence.source i).width := (S.sequence.width_pos i).1
  have hB_pos : 0 < regime.B i := regime.B_pos i
  have hX_pos : 1 ≤ regime.B i * Real.exp (3 * (S.sequence.source i).width) := by
    have hexp : 1 ≤ Real.exp (3 * (S.sequence.source i).width) := by
      apply Real.one_le_exp_iff.mpr
      nlinarith [hv_pos]
    nlinarith [hB, hexp]
  have hceil : (⌈regime.B i * Real.exp (3 * (S.sequence.source i).width)⌉₊ : ℝ) ≤
      2 * (regime.B i * Real.exp (3 * (S.sequence.source i).width)) := by
    have hle := Nat.ceil_lt_add_one (by linarith [hX_pos] : 0 ≤ regime.B i * Real.exp (3 * (S.sequence.source i).width))
    linarith [hX_pos]
  have hdeg_le : (sourceIsolationDegree S i : ℝ) ≤
      2 * (regime.B i * Real.exp (3 * (S.sequence.source i).width)) := by
    dsimp [sourceIsolationDegree]
    rw [Nat.cast_max, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ 2 * (regime.B i * Real.exp (3 * (S.sequence.source i).width)) := by
      linarith [hX_pos]
    exact max_le h1 hceil
  have hsum_le : 3 * (S.sequence.source i).width + Real.log 2 ≤
      ε * (S.sequence.target i).width := by
    have hmult := mul_lt_mul_of_pos_right hi hw_pos
    have hcancel : (3 * ((S.sequence.source i).width / (S.sequence.target i).width) +
        Real.log 2 / (S.sequence.target i).width) * (S.sequence.target i).width =
        3 * (S.sequence.source i).width + Real.log 2 := by
      field_simp
    rw [hcancel] at hmult
    exact hmult.le
  calc
    (sourceIsolationDegree S i : ℝ) ≤ 2 * (regime.B i * Real.exp (3 * (S.sequence.source i).width)) :=
      hdeg_le
    _ = regime.B i * (2 * Real.exp (3 * (S.sequence.source i).width)) := by ring
    _ = regime.B i * Real.exp (Real.log 2 + 3 * (S.sequence.source i).width) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ regime.B i * Real.exp (ε * (S.sequence.target i).width) := by
      apply mul_le_mul_of_nonneg_left _ hB_pos.le
      apply Real.exp_le_exp.mpr
      linarith [hsum_le]
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FirstCutInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
theorem target_singleton_pool_good {d : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) (θ ξ ρ : ℝ)
    (hθ : 0 < θ) (hξ : 0 < ξ) (hρ : 0 < ρ) :
    ∀ᶠ i in atTop, TrackD.PoolGood (regime.P i) θ ξ 1 ρ
      {S.sequence.target i} (S.sequence.target i).width S.b := by
  have hclose : ∀ t : Fin d, ∀ᶠ i in atTop,
      |(S.sequence.target i).path.time t - S.b t| ≤ ρ := by
    intro t
    have hlim := S.target_limit t
    have hnhds : {x : ℝ | |x - S.b t| ≤ ρ} ∈ 𝓝 (S.b t) := by
      rw [Metric.mem_nhds_iff]
      refine ⟨ρ, hρ, fun y hy => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      exact hy.le
    exact hlim hnhds
  have hall : ∀ᶠ i in atTop, ∀ t : Fin d,
      |(S.sequence.target i).path.time t - S.b t| ≤ ρ := by
    rw [eventually_all]
    exact hclose
  filter_upwards [S.sequence.good θ hθ ξ hξ 1 le_rfl, hall] with i hgood hclose_all
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have hX_eq : X = S.sequence.target i := Finset.mem_singleton.mp hX
    subst hX_eq
    exact hgood.2
  · intro X hX
    have hX_eq : X = S.sequence.target i := Finset.mem_singleton.mp hX
    subst hX_eq
    rfl
  · intro X hX t
    have hX_eq : X = S.sequence.target i := Finset.mem_singleton.mp hX
    subst hX_eq
    exact hclose_all t
  · simp only [Finset.card_singleton, Nat.cast_one]
    have hw : 0 < (S.sequence.target i).width := (S.sequence.width_pos i).2
    have hexp : 0 ≤ θ * (S.sequence.target i).width := by positivity
    exact Real.one_le_exp hexp
  · intro X hX Y hY hXY
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hX hY
    subst hX
    subst hY
    exact (hXY rfl).elim
theorem target_test_degree_one {d : ℕ} {regime : Regime d}
    (S : LimitingSeparatedProfile regime) (b : ℝ) :
    ∀ᶠ i in atTop, 1 ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
      (S.sequence.target i).width b := by
  by_cases hb : b = 0
  · subst hb
    filter_upwards [regime.B_tendsto.eventually_ge_atTop 1] with i hB
    change 1 ≤ regime.B i * Real.exp (0 * (S.sequence.target i).width)
    rw [zero_mul, Real.exp_zero, mul_one]
    exact hB
  · have hbpos : 0 < |b| := abs_pos.mpr hb
    let ε : ℝ := 1 / (2 * |b|)
    have hε : 0 < ε := by positivity
    have hlog : Tendsto (fun i => Real.log (regime.B i)) atTop atTop :=
      Real.tendsto_log_atTop.comp regime.B_tendsto
    filter_upwards [S.sequence.target_small.def hε, hlog.eventually_ge_atTop 0] with i hi hlog₀
    have hwidth_pos : 0 < (S.sequence.target i).width := (S.sequence.width_pos i).2
    have hsmall : (S.sequence.target i).width ≤ ε * Real.log (regime.B i) := by
      simpa only [Real.norm_eq_abs, abs_of_pos hwidth_pos, abs_of_nonneg hlog₀] using hi
    have hscale : |b| * (S.sequence.target i).width ≤ (1 / 2 : ℝ) * Real.log (regime.B i) := by
      calc
        |b| * (S.sequence.target i).width ≤ |b| * (ε * Real.log (regime.B i)) :=
          mul_le_mul_of_nonneg_left hsmall (abs_nonneg b)
        _ = (|b| * (1 / (2 * |b|))) * Real.log (regime.B i) := by ring
        _ = (1 / 2 : ℝ) * Real.log (regime.B i) := by
          have hne : |b| ≠ 0 := hbpos.ne'
          have : |b| * (1 / (2 * |b|)) = (1 / 2 : ℝ) := by
            field_simp
          rw [this]
    have hbs : - ((1 / 2 : ℝ) * Real.log (regime.B i)) ≤ b * (S.sequence.target i).width := by
      have hle : - (|b| * (S.sequence.target i).width) ≤ b * (S.sequence.target i).width := by
        have : -|b| ≤ b := by linarith [neg_le_abs b]
        nlinarith [hwidth_pos]
      linarith
    have hsum : 0 ≤ Real.log (regime.B i) + b * (S.sequence.target i).width := by
      linarith
    change 1 ≤ regime.B i * Real.exp (b * (S.sequence.target i).width)
    have hBpos : 0 < regime.B i := regime.B_pos i
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log (regime.B i) + b * (S.sequence.target i).width) :=
        Real.exp_le_exp.mpr hsum
      _ = regime.B i * Real.exp (b * (S.sequence.target i).width) := by
        rw [Real.exp_add, Real.exp_log hBpos]
theorem descendant_equations_vanish {d : ℕ} (X : TrackD.Piece d)
    (r j : ℕ) (hrj : r ≤ j) (q : RPoint d) (hq : q ∈ X.pts)
    (Y : AffineVariety d) (hY : X.path.IsCarrier j Y) (hqY : TrackD.toC q ∈ Y)
    (F : Finset (Poly d))
    (hF : ∀ Z, TrackD.PoolCarrier {X} r Z → ∀ f ∈ F, f ∈ Z.ideal) :
    ∀ f ∈ F, f ∈ Y.ideal := by
  classical
  have hsystem : X.path.system r ≤ X.path.system j := by
    apply Ideal.span_mono
    intro f hf
    rcases hf with ⟨i, hir, rfl⟩
    exact ⟨i, lt_of_lt_of_le hir hrj, rfl⟩
  have hYmin : Y.ideal ∈ (X.path.system j).minimalPrimes := hY
  letI : Y.ideal.IsPrime := hYmin.isPrime
  have hprefix : X.path.system r ≤ Y.ideal := hsystem.trans hYmin.le
  obtain ⟨Q, hQ, hQY⟩ := Ideal.exists_minimalPrimes_le hprefix
  let Z : AffineVariety d := ⟨Q, hQ.isPrime.isRadical⟩
  have hqZ : TrackD.toC q ∈ Z := by
    change TrackD.toC q ∈ MvPolynomial.zeroLocus ℂ Q
    apply MvPolynomial.zeroLocus_anti_mono hQY
    exact hqY
  have hpool : TrackD.PoolCarrier {X} r Z := by
    refine ⟨X, by simp, ?_, q, hq, hqZ⟩
    change Q ∈ (X.path.system r).minimalPrimes
    exact hQ
  intro f hf
  exact hQY (hF Z hpool f hf)
def FirstCutCertificate {d j : ℕ} {regime : Regime d}
    (D : TrackA.SeparatedDepthData regime j) (ε θ : ℝ) (i : ℕ)
    (F : Finset (Poly d)) (bad : Finset (Point d)) : Prop :=
  bad ⊆ D.targets i ∧ (bad.card : ℝ) ≤ θ * (D.targets i).card ∧
    (∀ f ∈ F, (f.totalDegree : ℝ) ≤ D.firstRate i * Real.exp (ε * D.s i)) ∧
    (∀ Y ∈ D.carriers i,
      Y.Subvariety (AffineVariety.ofIdeal (Ideal.span (F : Set (Poly d))))) ∧
    ∀ q ∈ D.targets i, q ∉ bad →
      (AffineVariety.ofIdeal (Ideal.span (F : Set (Poly d)))).IsSmoothAt q ∧
      (AffineVariety.ofIdeal (Ideal.span (F : Set (Poly d)))).localDimension q < d
theorem first_cut_of_fixed_precision {d j : ℕ} {regime : Regime d}
    (D : TrackA.SeparatedDepthData regime j)
    (hcert : ∀ ε > 0, ∀ θ > 0, ∀ᶠ i in atTop,
      ∃ F bad, FirstCutCertificate D ε θ i F bad) : D.FirstCutInput := by
  classical
  let Q : ℕ → ℕ → Prop := fun h i =>
    ∃ F bad, FirstCutCertificate D (1 / ((h : ℝ) + 1)) (1 / ((h : ℝ) + 1)) i F bad
  have hQ (h : ℕ) : ∀ᶠ i in atTop, Q h i := by
    have heps : (0 : ℝ) < 1 / ((h : ℝ) + 1) := by positivity
    simpa [Q] using hcert _ heps _ heps
  obtain ⟨a, hmono, hagrows, hchosen⟩ := Framework.exists_slow_diagonal Q hQ
  have hgood : ∀ᶠ i in atTop, Q (a i) i := by
    filter_upwards [hchosen] with i hi
    exact hi (a i) le_rfl
  let E : ℕ → Finset (Poly d) := fun i =>
    if hi : Q (a i) i then Classical.choose hi else ∅
  let bad : ℕ → Finset (Point d) := fun i =>
    if hi : Q (a i) i then Classical.choose (Classical.choose_spec hi) else D.targets i
  have hcertificate (i : ℕ) (hi : Q (a i) i) :
      FirstCutCertificate D (1 / ((a i : ℝ) + 1)) (1 / ((a i : ℝ) + 1)) i (E i) (bad i) := by
    simpa only [E, bad, dif_pos hi] using Classical.choose_spec (Classical.choose_spec hi)
  refine ⟨E, bad, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : Q (a i) i
    · exact (hcertificate i hi).1
    · simp [bad, hi]
  · have htargetPos : ∀ᶠ i in atTop, 0 < ((D.targets i).card : ℝ) := by
      filter_upwards [D.target_size.1 1 (by norm_num)] with i hi
      have hpos : (0 : ℝ) < regime.N i * Real.exp (-1 * D.s i) :=
        mul_pos (regime.N_pos i) (Real.exp_pos _)
      have hcard : (0 : ℝ) < (D.targets i).card := lt_of_lt_of_le hpos (hi ())
      exact_mod_cast hcard
    have hratioBound : ∀ᶠ i in atTop,
        0 ≤ ((bad i).card : ℝ) / (D.targets i).card ∧
          ((bad i).card : ℝ) / (D.targets i).card ≤ 1 / ((a i : ℝ) + 1) := by
      filter_upwards [hgood, htargetPos] with i hi hpos
      have hbound := (hcertificate i hi).2.1
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hbound)
    have hsmall : Tendsto (fun i => (1 : ℝ) / ((a i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hagrows
    have hratio : Tendsto (fun i => ((bad i).card : ℝ) / (D.targets i).card)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      apply squeeze_zero'
        (Eventually.of_forall fun i => abs_nonneg _)
        (hratioBound.mono fun i hi => by
          calc
            |((bad i).card : ℝ) / (D.targets i).card| =
                ((bad i).card : ℝ) / (D.targets i).card := abs_of_nonneg hi.1
            _ ≤ 1 / ((a i : ℝ) + 1) := hi.2)
      exact hsmall
    have htargetNe : ∀ᶠ i in atTop, ((D.targets i).card : ℝ) ≠ 0 := by
      filter_upwards [htargetPos] with i hi
      exact ne_of_gt hi
    exact (Framework.littleO_iff_ratio htargetNe).mpr hratio
  · intro ε hε
    have hsmall : ∀ᶠ i in atTop, 1 / ((a i : ℝ) + 1) < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hagrows).eventually (Iio_mem_nhds hε)
    filter_upwards [hgood, hsmall, D.s_grows.eventually_gt_atTop 0] with i hi hεi hs
    intro f
    have hdeg := (hcertificate i hi).2.2.1 f.val f.property
    have hs' : 0 ≤ D.s i := hs.le
    have hexp : Real.exp (1 / ((a i : ℝ) + 1) * D.s i) ≤ Real.exp (ε * D.s i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hεi.le hs')
    calc
      (f.val.totalDegree : ℝ) ≤ D.firstRate i * Real.exp (1 / ((a i : ℝ) + 1) * D.s i) := hdeg
      _ ≤ D.firstRate i * Real.exp (ε * D.s i) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (regime.B_pos i).le (Real.exp_pos _).le)
  · intro i Y hY
    by_cases hi : Q (a i) i
    · exact (hcertificate i hi).2.2.2.1 Y hY
    · change (Ideal.span (E i : Set (Poly d))).radical ≤ Y.ideal
      simp [E, hi]
  · filter_upwards [hgood] with i hi
    intro q hq hqbad
    exact (hcertificate i hi).2.2.2.2 q hq hqbad
end
end DistinctDistances.SparseCones
end
