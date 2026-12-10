import Mathlib
import Conjectures.Goldbach.GrhProgressionError

namespace SoundararajanHarperBV

open Complex Finset
open scoped BigOperators Classical

noncomputable def smoothCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) (n : ℕ) : ℂ :=
  if 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ≤ Y then χ (n : ZMod q) else 0

noncomputable def smoothPrimes (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter Nat.Prime

noncomputable def smoothL {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ smoothPrimes Y, (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)))⁻¹

/-! ### 1. Zero and norm properties of `smoothCoeff` -/

theorem smoothCoeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) :
    smoothCoeff χ Y 0 = 0 := by
  simp [smoothCoeff]

theorem norm_smoothCoeff_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (Y n : ℕ) :
    ‖smoothCoeff χ Y n‖ ≤ 1 := by
  unfold smoothCoeff
  split_ifs
  · exact χ.norm_le_one _
  · simp

/-! ### Helper lemmas for Euler factors -/

private lemma norm_eulerTerm_le {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (s : ℂ) :
    ‖χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ ≤ (p : ℝ) ^ (-s.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  calc
    ‖χ (p : ZMod q)‖ * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    _ = (p : ℝ) ^ (-s.re) := one_mul _

private lemma norm_eulerTerm_lt_one {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    ‖χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ < 1 := by
  calc
    ‖χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ ≤ (p : ℝ) ^ (-s.re) := norm_eulerTerm_le χ hp s
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)

private lemma one_sub_eulerTerm_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)) ≠ 0 := by
  intro h
  have h1 : χ (p : ZMod q) * ((p : ℂ) ^ (-s)) = 1 := (sub_eq_zero.mp h).symm
  have hlt := norm_eulerTerm_lt_one χ hp hs
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma hasDerivAt_one_sub_eulerTerm {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ}
    (hp : p.Prime) (s : ℂ) :
    HasDerivAt (fun z : ℂ => 1 - χ (p : ZMod q) * ((p : ℂ) ^ (-z)))
      (χ (p : ZMod q) * ((p : ℂ) ^ (-s)) * (Real.log (p : ℝ) : ℂ)) s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : HasDerivAt (fun z : ℂ => (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s := by
    simpa [Function.comp_def] using
      (HasDerivAt.const_cpow (c := (p : ℂ)) (hasDerivAt_id s).neg (Or.inl hp0))
  have hmul : HasDerivAt (fun z : ℂ => χ (p : ZMod q) * ((p : ℂ) ^ (-z)))
      (χ (p : ZMod q) * ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1))) s :=
    hpow.const_mul (χ (p : ZMod q))
  have hsub := (hasDerivAt_const s (1 : ℂ)).sub hmul
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  convert hsub using 1
  rw [hlog]
  ring

private lemma hasDerivAt_eulerFactor {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-z)))⁻¹)
      (-(χ (p : ZMod q) * ((p : ℂ) ^ (-s)) * (Real.log (p : ℝ) : ℂ)) /
        (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s))) ^ 2) s :=
  (hasDerivAt_one_sub_eulerTerm χ hp s).inv (one_sub_eulerTerm_ne_zero χ hp hs)

/-! ### 2. Nonvanishing and differentiability of `smoothL` on `Re s > 0` -/

theorem smoothL_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) {s : ℂ} (hs : 0 < s.re) :
    smoothL χ Y s ≠ 0 := by
  unfold smoothL
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact inv_ne_zero (one_sub_eulerTerm_ne_zero χ (Finset.mem_filter.mp hp).2 hs)

theorem smoothL_differentiableAt {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    DifferentiableAt ℂ (smoothL χ Y) s := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      DifferentiableAt ℂ (fun z => ∏ p ∈ S, (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-z)))⁻¹) s := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [differentiableAt_const]
    | @insert p S hpS ih =>
      intro hS
      have hp : p.Prime := hS p (Finset.mem_insert_self p S)
      have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      have hfn : (fun z : ℂ => ∏ r ∈ insert p S, (1 - χ (r : ZMod q) * ((r : ℂ) ^ (-z)))⁻¹) =
          fun z : ℂ => (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-z)))⁻¹ *
            ∏ r ∈ S, (1 - χ (r : ZMod q) * ((r : ℂ) ^ (-z)))⁻¹ := by
        funext z
        exact Finset.prod_insert hpS
      rw [hfn]
      exact (hasDerivAt_eulerFactor χ hp hs).differentiableAt.mul (ih hS')
  exact hgen (smoothPrimes Y) (fun p hp => (Finset.mem_filter.mp hp).2)

theorem smoothL_continuousOn {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) :
    ContinuousOn (smoothL χ Y) {s : ℂ | 0 < s.re} := by
  intro s hs
  exact (smoothL_differentiableAt χ Y hs).continuousAt.continuousWithinAt

/-! ### 3. Absolute convergence and Euler product for `Re s > 1` -/

private noncomputable def setSmoothCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (n : ℕ) : ℂ :=
  if 1 ≤ n ∧ n.primeFactors ⊆ S then χ (n : ZMod q) else 0

private lemma norm_setSmoothCoeff_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (n : ℕ) :
    ‖setSmoothCoeff χ S n‖ ≤ 1 := by
  unfold setSmoothCoeff
  split_ifs
  · exact χ.norm_le_one _
  · simp

private lemma summable_norm_setSmoothCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖LSeries.term (setSmoothCoeff χ S) s n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.summable_nat_rpow_inv.mpr hs)
  by_cases hn : n = 0
  · subst hn
    simp only [LSeries.term, ↓reduceIte, norm_zero, Nat.cast_zero, inv_nonneg]
    exact Real.rpow_nonneg le_rfl _
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos hpos, div_eq_mul_inv]
    calc
      ‖setSmoothCoeff χ S n‖ * ((n : ℝ) ^ s.re)⁻¹
          ≤ 1 * ((n : ℝ) ^ s.re)⁻¹ :=
            mul_le_mul_of_nonneg_right (norm_setSmoothCoeff_le_one χ S n)
              (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      _ = ((n : ℝ) ^ s.re)⁻¹ := one_mul _

private lemma smoothCoeff_eq_setSmoothCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) :
    smoothCoeff χ Y = setSmoothCoeff χ (smoothPrimes Y) := by
  funext n
  unfold smoothCoeff setSmoothCoeff
  have hiff : (1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ≤ Y) ↔
      (1 ≤ n ∧ n.primeFactors ⊆ smoothPrimes Y) := by
    constructor
    · rintro ⟨hn, hle⟩
      refine ⟨hn, fun p hp => ?_⟩
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hle p hp⟩, hpr⟩
    · rintro ⟨hn, hsub⟩
      exact ⟨hn, fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hp)).1).2⟩
  rw [if_congr hiff rfl rfl]

theorem summable_norm_smoothCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun n => ‖LSeries.term (smoothCoeff χ Y) s n‖) := by
  rw [smoothCoeff_eq_setSmoothCoeff]
  exact summable_norm_setSmoothCoeff χ (smoothPrimes Y) hs

private lemma natCast_mul_cpow (a b : ℕ) (s : ℂ) :
    ((a * b : ℕ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
  rw [Nat.cast_mul]
  simpa only [Complex.ofReal_natCast] using
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) s

private lemma natCast_pow_cpow (p k : ℕ) (s : ℂ) :
    ((p ^ k : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, natCast_mul_cpow, ih, pow_succ]

private lemma LSeries_setSmoothCoeff_eq_prod {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {s : ℂ} (hs : 1 < s.re) :
    LSeries (setSmoothCoeff χ S) s =
      ∏ p ∈ S, (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)))⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, LSeries]
    rw [tsum_eq_single 1]
    · simp [LSeries.term, setSmoothCoeff]
    · intro n hn1
      by_cases hn0 : n = 0
      · subst hn0
        simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn0, setSmoothCoeff]
        split_ifs with hcond
        · exfalso
          have hne : n.primeFactors.Nonempty := by
            refine ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, hn0⟩⟩
          rcases hne with ⟨r, hr⟩
          exact Finset.notMem_empty r (hcond.2 hr)
        · simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hpS, ← ih hS']
    have hs0 : 0 < s.re := by linarith
    have hlt : ‖χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ < 1 := norm_eulerTerm_lt_one χ hp hs0
    have hgeom : (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)))⁻¹ =
        ∑' k : ℕ, (χ (p : ZMod q) * ((p : ℂ) ^ (-s))) ^ k :=
      (tsum_geometric_of_norm_lt_one hlt).symm
    rw [hgeom, LSeries, LSeries]
    set f : ℕ → ℂ := fun k => (χ (p : ZMod q) * ((p : ℂ) ^ (-s))) ^ k
    set g : ℕ → ℂ := fun m => LSeries.term (setSmoothCoeff χ S) s m
    set h : ℕ → ℂ := fun n => LSeries.term (setSmoothCoeff χ (insert p S)) s n
    have hf_norm : Summable (fun k : ℕ => ‖f k‖) := by
      have : (fun k : ℕ => ‖f k‖) = fun k : ℕ => ‖χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ ^ k := by
        funext k
        simp [f]
      rw [this]
      exact summable_geometric_of_lt_one (norm_nonneg _) hlt
    have hg_norm : Summable (fun m : ℕ => ‖g m‖) := summable_norm_setSmoothCoeff χ S hs
    have hprod_norm : Summable (fun x : ℕ × ℕ => ‖f x.1 * g x.2‖) := by
      simpa only [norm_mul] using
        Summable.mul_of_nonneg hf_norm hg_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [Summable.tsum_mul_tsum hf_norm.of_norm hg_norm.of_norm hprod_norm.of_norm]
    let A : Set (ℕ × ℕ) := {x | 1 ≤ x.2 ∧ x.2.primeFactors ⊆ S}
    let B : Set ℕ := {n | 1 ≤ n ∧ n.primeFactors ⊆ insert p S}
    have hA_supp : Function.support (fun x : ℕ × ℕ => f x.1 * g x.2) ⊆ A := by
      intro x hx
      by_contra hxA
      apply hx
      have hgx : g x.2 = 0 := by
        by_cases hm0 : x.2 = 0
        · simp [g, hm0, LSeries.term]
        · rw [show g x.2 = LSeries.term (setSmoothCoeff χ S) s x.2 from rfl,
            LSeries.term_of_ne_zero hm0, setSmoothCoeff]
          split_ifs with hcond
          · exact (hxA hcond).elim
          · simp
      simp [hgx]
    have hB_supp : Function.support h ⊆ B := by
      intro n hn
      by_contra hnB
      apply hn
      by_cases hn0 : n = 0
      · simp [h, hn0, LSeries.term]
      · rw [show h n = LSeries.term (setSmoothCoeff χ (insert p S)) s n from rfl,
          LSeries.term_of_ne_zero hn0, setSmoothCoeff]
        split_ifs with hcond
        · exact (hnB hcond).elim
        · simp
    let e : A ≃ B :=
      { toFun := fun x =>
          ⟨p ^ x.1.1 * x.1.2, by
            have hx2_pos : 0 < x.1.2 := Nat.lt_of_lt_of_le Nat.zero_lt_one x.2.1
            refine ⟨Nat.mul_pos (pow_pos hp.pos x.1.1) hx2_pos, ?_⟩
            intro r hr
            have hr_mul := (Nat.primeFactors_mul (pow_ne_zero x.1.1 hp.ne_zero)
              hx2_pos.ne').subset hr
            rcases Finset.mem_union.mp hr_mul with hrp | hrm
            · have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hrp
              have hr_dvd : r ∣ p := hr_pr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hrp)
              have hr_eq : r = p := (hp.eq_one_or_self_of_dvd r hr_dvd).resolve_left hr_pr.ne_one
              subst hr_eq
              exact Finset.mem_insert_self r S
            · exact Finset.mem_insert_of_mem (x.2.2 hrm)⟩
        invFun := fun y =>
          ⟨(y.1.factorization p, y.1 / p ^ (y.1.factorization p)), by
            have hy0 : y.1 ≠ 0 := by have := y.2.1; omega
            have hdvd : p ^ (y.1.factorization p) ∣ y.1 := Nat.ordProj_dvd y.1 p
            have hmul : p ^ (y.1.factorization p) * (y.1 / p ^ (y.1.factorization p)) = y.1 :=
              Nat.mul_div_cancel' hdvd
            have hm0 : y.1 / p ^ (y.1.factorization p) ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hmul
              exact hy0 hmul.symm
            refine ⟨Nat.pos_of_ne_zero hm0, ?_⟩
            intro r hr
            have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
            have hr_dvd_m : r ∣ y.1 / p ^ (y.1.factorization p) := Nat.dvd_of_mem_primeFactors hr
            have hr_dvd_y : r ∣ y.1 := dvd_trans hr_dvd_m (Nat.div_dvd_of_dvd hdvd)
            have hr_mem : r ∈ insert p S :=
              y.2.2 (Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_y, hy0⟩)
            rcases Finset.mem_insert.mp hr_mem with rfl | hrS
            · exfalso
              exact (Nat.not_dvd_ordCompl hp hy0) hr_dvd_m
            · exact hrS⟩
        left_inv := fun x => by
          apply Subtype.ext
          rcases x with ⟨⟨k, m⟩, hm1, hmS⟩
          dsimp only at hm1 hmS
          have hm0 : m ≠ 0 := by omega
          have hndvd : ¬ p ∣ m := by
            intro hd
            have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hm0⟩
            exact hpS (hmS hpm)
          have hmf : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
          have hfac : (p ^ k * m).factorization p = k := by
            rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_eq_same, hmf, add_zero]
          ext
          · exact hfac
          · simp only [hfac]
            exact Nat.mul_div_cancel_left m (pow_pos hp.pos k)
        right_inv := fun y => by
          apply Subtype.ext
          exact Nat.mul_div_cancel' (Nat.ordProj_dvd y.1 p) }
    rw [← tsum_subtype_eq_of_support_subset hB_supp, ← tsum_subtype_eq_of_support_subset hA_supp,
      ← e.tsum_eq]
    refine tsum_congr fun x => ?_
    rcases x with ⟨⟨k, m⟩, hm1, hmS⟩
    dsimp only at hm1 hmS
    have hm0 : m ≠ 0 := by omega
    have hn0 : p ^ k * m ≠ 0 := mul_ne_zero (pow_ne_zero k hp.ne_zero) hm0
    have hn_mem : 1 ≤ p ^ k * m ∧ (p ^ k * m).primeFactors ⊆ insert p S := (e ⟨(k, m), hm1, hmS⟩).2
    show h (p ^ k * m) = f k * g m
    simp only [h, f, g, LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hm0, setSmoothCoeff,
      hn_mem, hm1, hmS, and_self, ↓reduceIte]
    rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, natCast_mul_cpow, natCast_pow_cpow,
      Complex.cpow_neg, mul_pow, inv_pow]
    ring

theorem LSeries_smoothCoeff_eq_smoothL {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (smoothCoeff χ Y) s = smoothL χ Y s := by
  rw [smoothCoeff_eq_setSmoothCoeff]
  exact LSeries_setSmoothCoeff_eq_prod χ (smoothPrimes Y)
    (fun p hp => (Finset.mem_filter.mp hp).2) hs

/-! ### 4. Uniform bound on `Re s ≥ 3/2` -/

theorem norm_smoothL_right_le :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (Y : ℕ) (s : ℂ),
      3 / 2 ≤ s.re → ‖smoothL χ Y s‖ ≤ c := by
  have hsum32 : Summable (fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine ⟨max 1 (∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹), le_max_left _ _, ?_⟩
  intro q χ Y s hs
  have hs1 : 1 < s.re := by linarith
  rw [← LSeries_smoothCoeff_eq_smoothL χ Y hs1, LSeries]
  refine le_trans (norm_tsum_le_tsum_norm (summable_norm_smoothCoeff χ Y hs1)) ?_
  refine le_trans ?_ (le_max_right _ _)
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_smoothCoeff χ Y hs1) hsum32
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos hpos, div_eq_mul_inv]
    calc
      ‖smoothCoeff χ Y n‖ * ((n : ℝ) ^ s.re)⁻¹
          ≤ 1 * ((n : ℝ) ^ s.re)⁻¹ :=
            mul_le_mul_of_nonneg_right (norm_smoothCoeff_le_one χ Y n)
              (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      _ = ((n : ℝ) ^ s.re)⁻¹ := one_mul _
      _ ≤ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hpos) _)
              (Real.rpow_le_rpow_of_exponent_le h1n hs)

/-! ### 5. Logarithmic derivative of `smoothL` compared to twisted von Mangoldt sum -/

private lemma neg_logDeriv_smoothL_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    -logDeriv (smoothL χ Y) s =
      ∑ p ∈ smoothPrimes Y,
        (χ (p : ZMod q) * ((p : ℂ) ^ (-s)) * (Real.log (p : ℝ) : ℂ)) /
          (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s))) := by
  let F : ℕ → ℂ → ℂ := fun p z => (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-z)))⁻¹
  have hProd : smoothL χ Y = ∏ p ∈ smoothPrimes Y, F p := by
    funext z
    rw [Finset.prod_apply]
    rfl
  rw [hProd, logDeriv_prod (f := F)
    (fun p (hp : p ∈ smoothPrimes Y) =>
      inv_ne_zero (one_sub_eulerTerm_ne_zero χ (Finset.mem_filter.mp hp).2 hs))
    (fun p (hp : p ∈ smoothPrimes Y) =>
      (hasDerivAt_eulerFactor χ (Finset.mem_filter.mp hp).2 hs).differentiableAt),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hd := hasDerivAt_eulerFactor χ hpr hs
  have hne : 1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)) ≠ 0 := one_sub_eulerTerm_ne_zero χ hpr hs
  change -logDeriv (fun z : ℂ => (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-z)))⁻¹) s = _
  rw [logDeriv_apply, hd.deriv]
  field_simp [hne]

private lemma filter_prime_range_eq_smoothPrimes (Y : ℕ) :
    (Finset.range (Y + 1)).filter Nat.Prime = smoothPrimes Y := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, smoothPrimes, Finset.mem_Icc]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.one_lt.le, Nat.lt_succ_iff.mp hlt⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨Nat.lt_succ_iff.mpr hle, hp⟩

private lemma summable_log_div_rpow (η : ℝ) (hη : 0 < η) :
    Summable (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 + 4 * η)) := by
  have hdom : Summable (fun n : ℕ => (2 * η)⁻¹ * ((n : ℝ) ^ (1 + 2 * η))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
  · by_cases hn : n = 0
    · subst hn
      simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, Real.log_zero, zero_div]
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (Real.rpow_nonneg le_rfl _))
    · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h2η : 0 < 2 * η := by linarith
      have hlog : Real.log (n : ℝ) ≤ (2 * η)⁻¹ * (n : ℝ) ^ (2 * η) := by
        have h1 : Real.log ((n : ℝ) ^ (2 * η)) ≤ (n : ℝ) ^ (2 * η) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos _)
        have h2 : (2 * η) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (2 * η) := by
          rw [← Real.log_rpow hpos]
          linarith
        exact (le_inv_mul_iff₀ h2η).mpr h2
      have hadd : (n : ℝ) ^ (1 + 4 * η) = (n : ℝ) ^ (2 * η) * (n : ℝ) ^ (1 + 2 * η) := by
        rw [← Real.rpow_add hpos]
        congr 1
        ring
      rw [hadd]
      have hpow1 : 0 < (n : ℝ) ^ (2 * η) := Real.rpow_pos_of_pos hpos _
      have hpow2 : 0 < (n : ℝ) ^ (1 + 2 * η) := Real.rpow_pos_of_pos hpos _
      calc
        Real.log (n : ℝ) / ((n : ℝ) ^ (2 * η) * (n : ℝ) ^ (1 + 2 * η))
            ≤ ((2 * η)⁻¹ * (n : ℝ) ^ (2 * η)) / ((n : ℝ) ^ (2 * η) * (n : ℝ) ^ (1 + 2 * η)) :=
              div_le_div_of_nonneg_right hlog (mul_pos hpow1 hpow2).le
        _ = (2 * η)⁻¹ * ((n : ℝ) ^ (1 + 2 * η))⁻¹ := by
              field_simp [hpow1.ne', hpow2.ne']

private lemma sum_Icc_two_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Y : ℕ) :
    ∑ k ∈ Finset.Icc 2 Y, r ^ k ≤ r ^ 2 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  by_cases hY : 2 ≤ Y
  · have hbij : ∑ k ∈ Finset.Icc 2 Y, r ^ k = ∑ j ∈ Finset.range (Y - 1), r ^ (j + 2) := by
      refine Finset.sum_nbij (fun k => k - 2) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Nat.add_sub_cancel j 2⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have : k - 2 + 2 = k := by omega
        rw [this]
    rw [hbij]
    have hfac : ∑ j ∈ Finset.range (Y - 1), r ^ (j + 2) =
        r ^ 2 * ∑ j ∈ Finset.range (Y - 1), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, mul_comm]
    rw [hfac, geom_sum_eq hr1.ne]
    have hgeom : (r ^ (Y - 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      rw [show (r ^ (Y - 1) - 1) / (r - 1) = (1 - r ^ (Y - 1)) / (1 - r) by
        rw [← neg_div_neg_eq]; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (Y - 1)]) h1r.le
    calc
      r ^ 2 * ((r ^ (Y - 1) - 1) / (r - 1))
          ≤ r ^ 2 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (sq_nonneg r)
      _ = r ^ 2 / (1 - r) := by ring
  · have hemp : Finset.Icc 2 Y = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (sq_nonneg r) h1r.le

private lemma sum_image_le_of_nonneg' {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (g : β → ℝ) (hg : ∀ b ∈ s.image f, 0 ≤ g b) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.image_insert, Finset.sum_insert has]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      have hga : 0 ≤ g (f a) := hg (f a) (by rw [Finset.image_insert]; exact Finset.mem_insert_self _ _)
      have ih' := ih (fun b hb => hg b (by rw [Finset.image_insert]; exact Finset.mem_insert_of_mem hb))
      linarith
    · rw [Finset.sum_insert hmem]
      have ih' := ih (fun b hb => hg b (by rw [Finset.image_insert]; exact Finset.mem_insert_of_mem hb))
      linarith

theorem neg_logDeriv_smoothL_sub_vonMangoldt_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (Y : ℕ) (s : ℂ),
      1 / 2 + 2 * η ≤ s.re →
      ‖(-logDeriv (smoothL χ Y) s) -
          ∑ n ∈ Finset.range (Y + 1),
            (GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s))‖ ≤ C := by
  have h2pow_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := sub_pos.mpr h2pow_lt
  set c₀ : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hdenom_pos
  have hsum : Summable (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 + 4 * η)) :=
    summable_log_div_rpow η hη
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ Real.log (n : ℝ) / (n : ℝ) ^ (1 + 4 * η) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  set S₀ : ℝ := ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (1 + 4 * η)
  have hS₀_nonneg : 0 ≤ S₀ := tsum_nonneg hterm_nonneg
  refine ⟨1 + 2 * c₀ * S₀, by positivity, ?_⟩
  intro q χ Y s hs
  have hs0 : 0 < s.re := by linarith
  have hs_half : 1 / 2 ≤ s.re := by linarith
  -- Split the range sum into primes (= smoothPrimes Y) and non-primes
  have hsplit_vm :
      ∑ n ∈ Finset.range (Y + 1),
          (GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s)) =
        (∑ p ∈ smoothPrimes Y,
          χ (p : ZMod q) * ((p : ℂ) ^ (-s)) * (Real.log (p : ℝ) : ℂ)) +
        (∑ n ∈ (Finset.range (Y + 1)).filter (fun n => ¬ n.Prime),
          (GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Y + 1)) Nat.Prime,
      filter_prime_range_eq_smoothPrimes Y]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    simp only [GoldbachSmoothing.twistedCoefficient, Pi.mul_apply,
      ArithmeticFunction.vonMangoldt_apply_prime hpr]
    ring
  -- Express -logDeriv(smoothL) as prime sum + higher-order Euler tail
  have hsplit_ld :
      -logDeriv (smoothL χ Y) s =
        (∑ p ∈ smoothPrimes Y,
          χ (p : ZMod q) * ((p : ℂ) ^ (-s)) * (Real.log (p : ℝ) : ℂ)) +
        (∑ p ∈ smoothPrimes Y,
          (χ (p : ZMod q) * ((p : ℂ) ^ (-s))) ^ 2 * (Real.log (p : ℝ) : ℂ) /
            (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)))) := by
    rw [neg_logDeriv_smoothL_eq χ Y hs0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne := one_sub_eulerTerm_ne_zero χ (Finset.mem_filter.mp hp).2 hs0
    field_simp [hne]
    ring
  have hdiff :
      (-logDeriv (smoothL χ Y) s) -
          ∑ n ∈ Finset.range (Y + 1),
            (GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s)) =
        (∑ p ∈ smoothPrimes Y,
          (χ (p : ZMod q) * ((p : ℂ) ^ (-s))) ^ 2 * (Real.log (p : ℝ) : ℂ) /
            (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)))) -
        (∑ n ∈ (Finset.range (Y + 1)).filter (fun n => ¬ n.Prime),
          (GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s))) := by
    rw [hsplit_ld, hsplit_vm]
    ring
  rw [hdiff]
  -- Helper bound per prime p
  have hp_bound : ∀ p ∈ smoothPrimes Y,
      Real.log (p : ℝ) * (((p : ℝ) ^ (-s.re)) ^ 2 / (1 - (p : ℝ) ^ (-s.re))) ≤
        c₀ * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + 4 * η)) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp_two : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hp_one : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have hr_le_two : (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc
        (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp_one (by linarith)
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp_two (by norm_num)
    have h1r_ge : 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 - (p : ℝ) ^ (-s.re) := by linarith
    have hinv_le : (1 - (p : ℝ) ^ (-s.re))⁻¹ ≤ c₀ :=
      inv_anti₀ hdenom_pos h1r_ge
    have hsq_le : ((p : ℝ) ^ (-s.re)) ^ 2 ≤ ((p : ℝ) ^ (1 + 4 * η))⁻¹ := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_neg hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hp_one (by push_cast; linarith)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_one
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      Real.log (p : ℝ) * (((p : ℝ) ^ (-s.re)) ^ 2 * (1 - (p : ℝ) ^ (-s.re))⁻¹)
          ≤ Real.log (p : ℝ) * (((p : ℝ) ^ (1 + 4 * η))⁻¹ * c₀) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsq_le hinv_le (inv_nonneg.mpr (by linarith))
                (inv_nonneg.mpr (Real.rpow_nonneg hp_pos.le _))) hlog_nn
      _ = c₀ * (Real.log (p : ℝ) * ((p : ℝ) ^ (1 + 4 * η))⁻¹) := by ring
  -- Piece A: Euler tail bound
  have hPieceA :
      ‖∑ p ∈ smoothPrimes Y,
          (χ (p : ZMod q) * ((p : ℂ) ^ (-s))) ^ 2 * (Real.log (p : ℝ) : ℂ) /
            (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)))‖ ≤ c₀ * S₀ := by
    refine le_trans (norm_sum_le _ _) ?_
    calc
      ∑ p ∈ smoothPrimes Y,
          ‖(χ (p : ZMod q) * ((p : ℂ) ^ (-s))) ^ 2 * (Real.log (p : ℝ) : ℂ) /
              (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)))‖
          ≤ ∑ p ∈ smoothPrimes Y,
              c₀ * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + 4 * η)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpr : p.Prime := (Finset.mem_filter.mp hp).2
            have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
            have hz_le : ‖χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ ≤ (p : ℝ) ^ (-s.re) :=
              norm_eulerTerm_le χ hpr s
            have hr_lt : (p : ℝ) ^ (-s.re) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (neg_lt_zero.mpr hs0)
            have h1r_pos : 0 < 1 - (p : ℝ) ^ (-s.re) := sub_pos.mpr hr_lt
            have hden_ge : 1 - (p : ℝ) ^ (-s.re) ≤
                ‖1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ := by
              calc
                1 - (p : ℝ) ^ (-s.re)
                    ≤ ‖(1 : ℂ)‖ - ‖χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ := by
                      rw [norm_one]; linarith
                _ ≤ ‖1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ := norm_sub_norm_le _ _
            rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.log_nonneg hp_one)]
            calc
              ‖χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖ ^ 2 * Real.log (p : ℝ) /
                  ‖1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s))‖
                  ≤ ((p : ℝ) ^ (-s.re)) ^ 2 * Real.log (p : ℝ) / (1 - (p : ℝ) ^ (-s.re)) := by
                    refine div_le_div₀ (by positivity) ?_ h1r_pos hden_ge
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (norm_nonneg _) hz_le 2) (Real.log_nonneg hp_one)
              _ = Real.log (p : ℝ) * (((p : ℝ) ^ (-s.re)) ^ 2 / (1 - (p : ℝ) ^ (-s.re))) := by
                    ring
              _ ≤ c₀ * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + 4 * η)) := hp_bound p hp
      _ = c₀ * ∑ p ∈ smoothPrimes Y, Real.log (p : ℝ) / (p : ℝ) ^ (1 + 4 * η) := by
            rw [Finset.mul_sum]
      _ ≤ c₀ * S₀ :=
            mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun n _ => hterm_nonneg n)) hc₀_pos.le
  -- Piece B: Non-prime von Mangoldt terms (proper prime powers p^k <= Y with k >= 2)
  have hPieceB :
      ‖∑ n ∈ (Finset.range (Y + 1)).filter (fun n => ¬ n.Prime),
          (GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s))‖ ≤ c₀ * S₀ := by
    refine le_trans (norm_sum_le _ _) ?_
    set S_pp : Finset ℕ := (Finset.range (Y + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
    have hfilt :
        ∑ n ∈ (Finset.range (Y + 1)).filter (fun n => ¬ n.Prime),
            ‖(GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s))‖ =
          ∑ n ∈ S_pp,
            ‖(GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s))‖ := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro n hn
        simp only [S_pp, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, hn.2.2⟩
      · intro n hn hnot
        simp only [Finset.mem_filter] at hn
        simp only [S_pp, Finset.mem_filter, not_and] at hnot
        have hnotpp : ¬ IsPrimePow n := fun hpp => hnot hn.1 hpp hn.2
        have hvm0 : ArithmeticFunction.vonMangoldt n = 0 := by
          simp [ArithmeticFunction.vonMangoldt_apply, hnotpp]
        simp [GoldbachSmoothing.twistedCoefficient, hvm0]
    rw [hfilt]
    set g : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re)
    have hle_g :
        ∑ n ∈ S_pp, ‖(GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s))‖ ≤
          ∑ n ∈ S_pp, g n := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hpp : IsPrimePow n := (Finset.mem_filter.mp hn).2.1
      have hpos : 0 < n := hpp.pos
      simp only [g, GoldbachSmoothing.twistedCoefficient, Pi.mul_apply, norm_mul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
      calc
        ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re)
            ≤ 1 * ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) := by
              gcongr
              exact χ.norm_le_one _
        _ = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) := by ring
    have hsub_img : S_pp ⊆ (smoothPrimes Y ×ˢ Finset.Icc 2 Y).image (fun x : ℕ × ℕ => x.1 ^ x.2) := by
      intro n hn
      simp only [S_pp, Finset.mem_filter, Finset.mem_range] at hn
      rcases hn with ⟨hnY, hpp, hnotp⟩
      have hnle : n ≤ Y := Nat.lt_succ_iff.mp hnY
      rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hkpos, hpk⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hpk
        exact hnotp (hpk ▸ hp)
      have hp_le : p ≤ Y := by
        calc
          p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
          _ = n := hpk
          _ ≤ Y := hnle
      have hk_le : k ≤ Y := by
        calc
          k ≤ 2 ^ k := Nat.lt_two_pow_self.le
          _ ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ = n := hpk
          _ ≤ Y := hnle
      refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, hpk⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp_le⟩, hp⟩
      · exact Finset.mem_Icc.mpr ⟨hk2, hk_le⟩
    have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    calc
      ∑ n ∈ S_pp, ‖(GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s))‖
          ≤ ∑ n ∈ S_pp, g n := hle_g
      _ ≤ ∑ n ∈ (smoothPrimes Y ×ˢ Finset.Icc 2 Y).image (fun x : ℕ × ℕ => x.1 ^ x.2), g n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun n _ _ => hg_nn n)
      _ ≤ ∑ x ∈ smoothPrimes Y ×ˢ Finset.Icc 2 Y, g (x.1 ^ x.2) :=
            sum_image_le_of_nonneg' _ _ _ (fun b _ => hg_nn b)
      _ = ∑ p ∈ smoothPrimes Y, ∑ k ∈ Finset.Icc 2 Y, g (p ^ k) := Finset.sum_product _ _ _
      _ ≤ ∑ p ∈ smoothPrimes Y, c₀ * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + 4 * η)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpr : p.Prime := (Finset.mem_filter.mp hp).2
            have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
            have hr0 : 0 ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg p) _
            have hr1 : (p : ℝ) ^ (-s.re) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (neg_lt_zero.mpr hs0)
            have hinner :
                ∑ k ∈ Finset.Icc 2 Y, g (p ^ k) =
                  Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 Y, ((p : ℝ) ^ (-s.re)) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk0 : k ≠ 0 := by
                have := (Finset.mem_Icc.mp hk).1
                omega
              simp only [g, ArithmeticFunction.vonMangoldt_apply_pow hk0,
                ArithmeticFunction.vonMangoldt_apply_prime hpr]
              congr 1
              rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p),
                mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
            rw [hinner]
            calc
              Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 Y, ((p : ℝ) ^ (-s.re)) ^ k
                  ≤ Real.log (p : ℝ) * (((p : ℝ) ^ (-s.re)) ^ 2 / (1 - (p : ℝ) ^ (-s.re))) :=
                    mul_le_mul_of_nonneg_left (sum_Icc_two_pow_le hr0 hr1 Y) (Real.log_nonneg hp_one)
              _ ≤ c₀ * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + 4 * η)) := hp_bound p hp
      _ = c₀ * ∑ p ∈ smoothPrimes Y, Real.log (p : ℝ) / (p : ℝ) ^ (1 + 4 * η) := by
            rw [Finset.mul_sum]
      _ ≤ c₀ * S₀ :=
            mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun n _ => hterm_nonneg n)) hc₀_pos.le
  calc
    ‖(∑ p ∈ smoothPrimes Y,
          (χ (p : ZMod q) * ((p : ℂ) ^ (-s))) ^ 2 * (Real.log (p : ℝ) : ℂ) /
            (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)))) -
        (∑ n ∈ (Finset.range (Y + 1)).filter (fun n => ¬ n.Prime),
          (GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s)))‖
        ≤ ‖∑ p ∈ smoothPrimes Y,
            (χ (p : ZMod q) * ((p : ℂ) ^ (-s))) ^ 2 * (Real.log (p : ℝ) : ℂ) /
              (1 - χ (p : ZMod q) * ((p : ℂ) ^ (-s)))‖ +
          ‖∑ n ∈ (Finset.range (Y + 1)).filter (fun n => ¬ n.Prime),
            (GoldbachSmoothing.twistedCoefficient χ n) * ((n : ℂ) ^ (-s))‖ := norm_sub_le _ _
    _ ≤ c₀ * S₀ + c₀ * S₀ := add_le_add hPieceA hPieceB
    _ ≤ 1 + 2 * c₀ * S₀ := by linarith

end SoundararajanHarperBV
