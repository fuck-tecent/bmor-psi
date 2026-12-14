import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open scoped BigOperators

private lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hsg : 0 ≤ g a := ha0.trans hag
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag ih' hs0 hsg

private lemma prod_weight_sum_eq_one {P : Finset ℕ} {μ : ℕ → ℝ} (hsum : ∑ p ∈ P, μ p = 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ x : ι → ↥P, ∏ i : ι, μ (x i).val = 1 := by
  have h1 : (∑ x : ι → ↥P, ∏ i : ι, μ (x i).val) = ∏ _i : ι, ∑ p : ↥P, μ p.val :=
    (Fintype.prod_sum (fun (_ : ι) (p : ↥P) => μ p.val)).symm
  rw [h1]
  have h2 : ∑ p : ↥P, μ p.val = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := P) (f := μ), hsum]
  rw [h2]
  simp

private lemma two_pow_length_le_list_prod (L : List ℕ) (hL : ∀ p ∈ L, 2 ≤ p) :
    2 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    have ha : 2 ≤ a := hL a (by simp)
    have hl : 2 ^ l.length ≤ l.prod := ih (fun p hp => hL p (by simp [hp]))
    exact Nat.mul_le_mul ha hl

private lemma prime_divisors_card_le_floor_log2 {k : ℕ} {M : ℝ}
    (hk : 0 < k) (hM2 : 2 ≤ M) (hkM : (k : ℝ) ≤ M) :
    k.primeFactors.card ≤ ⌊Real.log M / Real.log 2⌋₊ := by
  have hcard_le : k.primeFactors.card ≤ k.primeFactorsList.length := by
    have hsub : k.primeFactors ⊆ k.primeFactorsList.toFinset := by
      intro p hp
      rw [List.mem_toFinset, Nat.mem_primeFactorsList hk.ne']
      exact ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1⟩
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  have h2pow : 2 ^ k.primeFactors.card ≤ k := by
    calc 2 ^ k.primeFactors.card
        ≤ 2 ^ k.primeFactorsList.length := Nat.pow_le_pow_right (by norm_num) hcard_le
      _ ≤ k.primeFactorsList.prod :=
          two_pow_length_le_list_prod _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
      _ = k := Nat.prod_primeFactorsList hk.ne'
  have h2powR : (2 : ℝ) ^ k.primeFactors.card ≤ M := by
    calc ((2 : ℝ) ^ k.primeFactors.card)
        = ((2 ^ k.primeFactors.card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (k : ℝ) := by exact_mod_cast h2pow
      _ ≤ M := hkM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  rw [Nat.le_floor_iff (div_nonneg hlogM hlog2.le), le_div_iff₀ hlog2]
  have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k.primeFactors.card) h2powR
  rwa [Real.log_pow] at hlog_le

private lemma exists_col_subset_linearIndependent {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ)
    (hdet : Matrix.det B ≠ 0) (S : Finset (Fin r)) :
    ∃ J : Finset (Fin r), J.card = S.card ∧
      LinearIndependent ℚ (fun j : ↥J => (fun i : ↥S => (B i.val j.val : ℚ))) := by
  classical
  let Bq : Matrix (Fin r) (Fin r) ℚ := B.map (Int.cast : ℤ → ℚ)
  have hdetq : Bq.det ≠ 0 := by
    have hmap : Bq.det = (B.det : ℚ) := by
      simpa [Bq] using ((Int.castRingHom ℚ).map_det B).symm
    rw [hmap]
    exact Int.cast_ne_zero.mpr hdet
  let col : Fin r → (↥S → ℚ) := fun j i => Bq i.val j
  have hspan : Submodule.span ℚ (Set.range col) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let vExt : Fin r → ℚ := fun i => if h : i ∈ S then v ⟨i, h⟩ else 0
    have hunit : IsUnit Bq.det := isUnit_iff_ne_zero.mpr hdetq
    let w : Fin r → ℚ := Bq⁻¹.mulVec vExt
    have hmul : Bq.mulVec w = vExt := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hlin : ∑ j : Fin r, w j • col j = v := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
      have hi := congr_fun hmul i.val
      simp only [Matrix.mulVec, dotProduct, vExt, i.property, ↓reduceDIte] at hi
      simpa [mul_comm] using hi
    rw [← hlin]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℚ (Set.range col)
  have hs_fin : s.Finite := (Set.finite_range col).subset hs_sub
  letI : Fintype ↥s := hs_fin.fintype
  have hchoose : ∀ x : ↥s, ∃ j : Fin r, col j = x.val := fun x => hs_sub x.property
  choose φ hφ using hchoose
  let J : Finset (Fin r) := Finset.univ.image φ
  have hliJ : LinearIndependent ℚ (fun j : ↥J => col j.val) := by
    let e : ↥J ≃ ↥s :=
      { toFun := fun j =>
          ⟨col j.val, by
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp j.property
            rw [← hx, hφ x]
            exact x.property⟩
        invFun := fun x => ⟨φ x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
        left_inv := fun j => by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp j.property
          apply Subtype.ext
          have heq : (⟨col j.val, by rw [← hx, hφ x]; exact x.property⟩ : ↥s) = x := by
            apply Subtype.ext
            show col j.val = x.val
            rw [← hx, hφ x]
          change φ ⟨col j.val, _⟩ = j.val
          rw [heq, hx]
        right_inv := fun x => Subtype.ext (hφ x) }
    have hcomp : (fun j : ↥J => col j.val) = (fun x : ↥s => x.val) ∘ e := rfl
    rw [hcomp]
    exact hs_li.comp e e.injective
  have hspanJ : Submodule.span ℚ (Set.range (fun j : ↥J => col j.val)) = ⊤ := by
    rw [← hspan, ← hs_span]
    congr 1
    ext v
    simp only [Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
      rw [hφ x]
      exact x.property
    · intro hv
      refine ⟨φ ⟨v, hv⟩, Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩, hφ ⟨v, hv⟩⟩
  let b : Module.Basis ↥J ℚ (↥S → ℚ) := Module.Basis.mk hliJ (le_of_eq hspanJ.symm)
  have hcard : J.card = S.card := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at h1
    exact h1.symm
  exact ⟨J, hcard, hliJ⟩

theorem Conjectures.Erdos.EpsOai007RandomPrimeRank : (letI := Classical.propDecidable;
∀ (P : Finset ℕ) (μ : ℕ → ℝ) (α M : ℝ) (r : ℕ),
  P.Nonempty → (∀ p ∈ P, Nat.Prime p) →
  (∀ p ∈ P, 0 ≤ μ p) → Finset.sum P μ = 1 → 0 ≤ α → (∀ p ∈ P, μ p ≤ α) →
  1 ≤ r → 2 ≤ M →
  ∀ (B : Matrix (Fin r) (Fin r) ℤ) (f : (Fin r → ℕ) → (Fin r → ℤ)),
    Matrix.det B ≠ 0 →
    (∀ (y y' : Fin r → ℕ), (∀ i : Fin r, y i ∈ P) → (∀ i : Fin r, y' i ∈ P) →
      ∀ i : Fin r, |(Finset.sum Finset.univ (fun j : Fin r =>
        B i j * ((y j : ℤ) - (y' j : ℤ))) : ℝ)| ≤ M) →
    Finset.sum (Finset.univ : Finset (Fin r → ↥P)) (fun c =>
      Finset.sum (Finset.univ : Finset (Fin r → ↥P)) (fun y =>
        if ∀ i : Fin r, ((c i).val : ℤ) ∣
            (Finset.sum Finset.univ (fun j : Fin r => B i j * ((y j).val : ℤ)) +
              f (fun j => (c j).val) i)
        then (Finset.prod Finset.univ (fun i : Fin r => μ (c i).val * μ (y i).val))
        else 0)) ≤
      (α * (1 + (⌊Real.log M / Real.log 2⌋₊ : ℝ))) ^ ((r : ℝ) / 2)) := by
  intro P μ α M r _ hPprime hμ0 hμ1 hα0 hμα _ hM2 B f hdet hMbound
  have hdet' : Matrix.det B ≠ 0 := by convert hdet
  classical
  let W : (Fin r → ↥P) → ℝ := fun x => ∏ i : Fin r, μ (x i).val
  have hW0 : ∀ x, 0 ≤ W x := fun x => Finset.prod_nonneg fun i _ => hμ0 _ (x i).property
  have hWsum : ∑ x : Fin r → ↥P, W x = 1 := prod_weight_sum_eq_one hμ1
  let E : (Fin r → ↥P) → (Fin r → ↥P) → Prop := fun c y =>
    ∀ i : Fin r, ((c i).val : ℤ) ∣
      (∑ j : Fin r, B i j * ((y j).val : ℤ) + f (fun j => (c j).val) i)
  let g : (Fin r → ↥P) → ℝ := fun c =>
    ∑ y : Fin r → ↥P, if E c y then W y else 0
  let LHS : ℝ := ∑ c : Fin r → ↥P, W c * g c
  have hLHS_eq :
      (Finset.sum (Finset.univ : Finset (Fin r → ↥P)) fun c =>
        Finset.sum (Finset.univ : Finset (Fin r → ↥P)) fun y =>
          if E c y then (Finset.prod Finset.univ fun i : Fin r => μ (c i).val * μ (y i).val)
          else 0) = LHS := by
    dsimp only [LHS, g]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · dsimp only [W]; rw [Finset.prod_mul_distrib]
    · ring
  -- Step 1: Cauchy-Schwarz on c with probability weights W c
  have hCS : LHS ^ 2 ≤ ∑ c : Fin r → ↥P, W c * (g c) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r → ↥P))
      (fun c => Real.sqrt (W c)) (fun c => Real.sqrt (W c) * g c)
    have h1 : (∑ c : Fin r → ↥P, Real.sqrt (W c) * (Real.sqrt (W c) * g c)) = LHS := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hW0 c)]
    have h2 : (∑ c : Fin r → ↥P, Real.sqrt (W c) ^ 2) = 1 := by
      rw [← hWsum]
      refine Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hW0 c)
    have h3 : (∑ c : Fin r → ↥P, (Real.sqrt (W c) * g c) ^ 2) =
        ∑ c : Fin r → ↥P, W c * (g c) ^ 2 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_pow, Real.sq_sqrt (hW0 c)]
    rw [h1, h2, h3, one_mul] at hcs
    exact hcs
  -- Step 2: Expand (g c)^2 and eliminate f(c) by subtracting E c y and E c y'
  let D : (Fin r → ↥P) → (Fin r → ↥P) → Fin r → ℤ := fun y y' i =>
    ∑ j : Fin r, B i j * (((y j).val : ℤ) - ((y' j).val : ℤ))
  have hquad :
      ∑ c : Fin r → ↥P, W c * (g c) ^ 2 ≤
      ∑ y : Fin r → ↥P, W y * ∑ y' : Fin r → ↥P, W y' *
        ∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0 := by
    have hexp : ∀ c : Fin r → ↥P,
        W c * (g c) ^ 2 ≤
        ∑ y : Fin r → ↥P, ∑ y' : Fin r → ↥P,
          if (∀ i : Fin r, ((c i).val : ℤ) ∣ D y y' i) then W c * (W y * W y') else 0 := by
      intro c
      have hsq : (g c) ^ 2 = ∑ y : Fin r → ↥P, ∑ y' : Fin r → ↥P,
          if E c y ∧ E c y' then W y * W y' else 0 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        by_cases hy : E c y <;> by_cases hy' : E c y' <;> simp [hy, hy']
      rw [hsq, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y' _ => ?_
      by_cases hE : E c y ∧ E c y'
      · have hD : ∀ i : Fin r, ((c i).val : ℤ) ∣ D y y' i := by
          intro i
          have hsub := dvd_sub (hE.1 i) (hE.2 i)
          have heq : (∑ j : Fin r, B i j * ((y j).val : ℤ) + f (fun j => (c j).val) i) -
              (∑ j : Fin r, B i j * ((y' j).val : ℤ) + f (fun j => (c j).val) i) = D y y' i := by
            dsimp only [D]
            rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rwa [heq] at hsub
        simp [hE, hD]
      · simp only [hE, ↓reduceIte, mul_zero]
        split_ifs
        · exact mul_nonneg (hW0 c) (mul_nonneg (hW0 y) (hW0 y'))
        · exact le_rfl
    calc ∑ c : Fin r → ↥P, W c * (g c) ^ 2
        ≤ ∑ c : Fin r → ↥P, ∑ y : Fin r → ↥P, ∑ y' : Fin r → ↥P,
            if (∀ i : Fin r, ((c i).val : ℤ) ∣ D y y' i) then W c * (W y * W y') else 0 :=
          Finset.sum_le_sum fun c _ => hexp c
      _ = ∑ y : Fin r → ↥P, ∑ y' : Fin r → ↥P, ∑ c : Fin r → ↥P,
            if (∀ i : Fin r, ((c i).val : ℤ) ∣ D y y' i) then W c * (W y * W y') else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y : Fin r → ↥P, W y * ∑ y' : Fin r → ↥P, W y' *
            ∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          have hfac :
              (∑ c : Fin r → ↥P,
                if (∀ i : Fin r, ((c i).val : ℤ) ∣ D y y' i) then W c else 0) =
              ∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0 := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : ∀ i : Fin r, ((c i).val : ℤ) ∣ D y y' i
            · simp only [hc, ↓reduceIte, W, implies_true]
            · simp only [hc, ↓reduceIte]
              push Not at hc
              obtain ⟨i₀, hi₀⟩ := hc
              exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
          rw [← hfac, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> ring
  -- Step 3: Per-coordinate prime divisor bound
  let K : ℕ := ⌊Real.log M / Real.log 2⌋₊
  have hcoord : ∀ y y' i,
      (∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0) ≤
        if D y y' i = 0 then 1 else α * (K : ℝ) := by
    intro y y' i
    by_cases h0 : D y y' i = 0
    · simp only [h0, dvd_zero, ↓reduceIte]
      rw [Finset.univ_eq_attach, Finset.sum_attach (s := P) (f := μ), hμ1]
    · simp only [h0, ↓reduceIte]
      let k : ℕ := (D y y' i).natAbs
      have hkpos : 0 < k := Int.natAbs_pos.mpr h0
      have hkM : (k : ℝ) ≤ M := by
        have hcast : (k : ℝ) = |(D y y' i : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hcast]
        have hb := hMbound (fun j => (y j).val) (fun j => (y' j).val)
          (fun j => (y j).property) (fun j => (y' j).property) i
        simpa [D] using hb
      have hcardK : k.primeFactors.card ≤ K :=
        prime_divisors_card_le_floor_log2 hkpos hM2 hkM
      let F : Finset ℕ := P.filter (fun p : ℕ => ((p : ℤ) ∣ D y y' i))
      have hFsub : F ⊆ k.primeFactors := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        rw [Nat.mem_primeFactors]
        refine ⟨hPprime p hp'.1, ?_, hkpos.ne'⟩
        exact Int.natCast_dvd.mp hp'.2
      have hsum_eq : (∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0) =
          ∑ p ∈ F, μ p := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (s := P)
          (f := fun p : ℕ => if ((p : ℤ) ∣ D y y' i) then μ p else 0), Finset.sum_filter]
      rw [hsum_eq]
      calc ∑ p ∈ F, μ p
          ≤ ∑ _p ∈ F, α := Finset.sum_le_sum fun p hp => hμα p (Finset.mem_filter.mp hp).1
        _ = (F.card : ℝ) * α := by simp
        _ ≤ (K : ℝ) * α := by
            have hle : F.card ≤ K := (Finset.card_le_card hFsub).trans hcardK
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hα0
        _ = α * (K : ℝ) := mul_comm _ _
  -- Step 4: For fixed y and subset S ⊆ Fin r, linear independence bounds fiber weight by α ^ S.card
  have hfiber : ∀ (y : Fin r → ↥P) (S : Finset (Fin r)),
      (∑ y' ∈ (Finset.univ : Finset (Fin r → ↥P)).filter (fun y' => ∀ i ∈ S, D y y' i = 0),
        W y') ≤ α ^ S.card := by
    intro y S
    obtain ⟨J, hJcard, hJli⟩ := exists_col_subset_linearIndependent B hdet' S
    let Fib := (Finset.univ : Finset (Fin r → ↥P)).filter (fun y' => ∀ i ∈ S, D y y' i = 0)
    let res : (Fin r → ↥P) → (↥Jᶜ → ↥P) := fun y' j => y' j.val
    have hres_inj : Set.InjOn res (Fib : Set (Fin r → ↥P)) := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      have hout : ∀ j : Fin r, j ∉ J → y₁ j = y₂ j := by
        intro j hj
        have hmem : j ∈ Jᶜ := Finset.mem_compl.mpr hj
        exact congr_fun hEq ⟨j, hmem⟩
      have hsum0 : ∑ j : ↥J, (((y₁ j.val).val : ℚ) - ((y₂ j.val).val : ℚ)) •
          (fun i : ↥S => (B i.val j.val : ℚ)) = 0 := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hDsub : D y y₂ i.val - D y y₁ i.val = 0 := by
          rw [h2 i.val i.property, h1 i.val i.property, sub_self]
        have hDfull : ∑ j : Fin r, (B i.val j : ℚ) * (((y₁ j).val : ℚ) - ((y₂ j).val : ℚ)) = 0 := by
          have hZ : ∑ j : Fin r, B i.val j * (((y₁ j).val : ℤ) - ((y₂ j).val : ℤ)) = 0 := by
            have heq : ∑ j : Fin r, B i.val j * (((y₁ j).val : ℤ) - ((y₂ j).val : ℤ)) =
                D y y₂ i.val - D y y₁ i.val := by
              dsimp only [D]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [heq, hDsub]
          have hQ := congr_arg (Int.cast : ℤ → ℚ) hZ
          push_cast at hQ
          exact hQ
        rw [← hDfull]
        have hsplit : ∑ j : Fin r, (B i.val j : ℚ) * (((y₁ j).val : ℚ) - ((y₂ j).val : ℚ)) =
            ∑ j ∈ J, (B i.val j : ℚ) * (((y₁ j).val : ℚ) - ((y₂ j).val : ℚ)) := by
          refine (Finset.sum_subset (Finset.subset_univ J) ?_).symm
          intro j _ hj
          rw [hout j hj, sub_self, mul_zero]
        rw [hsplit, Finset.univ_eq_attach, Finset.sum_attach (s := J)
          (f := fun j => (((y₁ j).val : ℚ) - ((y₂ j).val : ℚ)) * (B i.val j : ℚ))]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hcoeff0 := Fintype.linearIndependent_iff.mp hJli
        (fun j : ↥J => ((y₁ j.val).val : ℚ) - ((y₂ j.val).val : ℚ)) hsum0
      funext j
      by_cases hj : j ∈ J
      · have hqj := hcoeff0 ⟨j, hj⟩
        have hnat : (y₁ j).val = (y₂ j).val := by
          have : ((y₁ j).val : ℚ) = ((y₂ j).val : ℚ) := sub_eq_zero.mp hqj
          exact_mod_cast this
        exact Subtype.ext hnat
      · exact hout j hj
    calc ∑ y' ∈ Fib, W y'
        ≤ ∑ y' ∈ Fib, α ^ J.card * ∏ j : ↥Jᶜ, μ (res y' j).val := by
          refine Finset.sum_le_sum fun y' _ => ?_
          dsimp only [W, res]
          have hpart : (∏ i : Fin r, μ (y' i).val) =
              (∏ i ∈ J, μ (y' i).val) * (∏ i ∈ Jᶜ, μ (y' i).val) :=
            (Finset.prod_mul_prod_compl J (fun i => μ (y' i).val)).symm
          rw [hpart]
          have hJle : ∏ i ∈ J, μ (y' i).val ≤ α ^ J.card := by
            calc ∏ i ∈ J, μ (y' i).val
                ≤ ∏ _i ∈ J, α := prod_le_prod_real J _ _ (fun i _ => hμ0 _ (y' i).property)
                    (fun i _ => hμα _ (y' i).property)
              _ = α ^ J.card := by simp
          have hcompl_eq : ∏ i ∈ Jᶜ, μ (y' i).val = ∏ j : ↥Jᶜ, μ (y' j.val).val := by
            rw [Finset.univ_eq_attach, Finset.prod_attach (s := Jᶜ) (f := fun i => μ (y' i).val)]
          rw [hcompl_eq]
          exact mul_le_mul_of_nonneg_right hJle
            (Finset.prod_nonneg fun j _ => hμ0 _ (y' j.val).property)
      _ = α ^ J.card * ∑ y' ∈ Fib, ∏ j : ↥Jᶜ, μ (res y' j).val := by rw [← Finset.mul_sum]
      _ = α ^ J.card * ∑ z ∈ Fib.image res, ∏ j : ↥Jᶜ, μ (z j).val := by
          rw [Finset.sum_image hres_inj]
      _ ≤ α ^ J.card * ∑ z : ↥Jᶜ → ↥P, ∏ j : ↥Jᶜ, μ (z j).val := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0 _)
          exact Finset.sum_le_univ_sum_of_nonneg fun z =>
            Finset.prod_nonneg fun j _ => hμ0 _ (z j).property
      _ = α ^ S.card := by rw [prod_weight_sum_eq_one hμ1, mul_one, hJcard]
  -- Step 5: Combine via zero-set partition S ⊆ Fin r
  have hinner : ∀ y : Fin r → ↥P,
      (∑ y' : Fin r → ↥P, W y' *
        ∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0) ≤
      (α * (1 + (K : ℝ))) ^ r := by
    intro y
    let term : (Fin r → ↥P) → Finset (Fin r) → ℝ := fun y' S =>
      if (∀ i ∈ S, D y y' i = 0) ∧ (∀ i ∉ S, D y y' i ≠ 0)
      then W y' * (α * (K : ℝ)) ^ (r - S.card) else 0
    have hpt : ∀ y' : Fin r → ↥P,
        W y' * (∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0) ≤
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, term y' S := by
      intro y'
      let S₀ : Finset (Fin r) := Finset.univ.filter (fun i => D y y' i = 0)
      have hS₀_mem : S₀ ∈ (Finset.univ : Finset (Fin r)).powerset :=
        Finset.mem_powerset.mpr (Finset.subset_univ _)
      have hS₀_cond : (∀ i ∈ S₀, D y y' i = 0) ∧ (∀ i ∉ S₀, D y y' i ≠ 0) := by
        constructor
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i hi; intro h0; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have hprod_le :
          (∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0) ≤
          (α * (K : ℝ)) ^ (r - S₀.card) := by
        calc (∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0)
            ≤ ∏ i : Fin r, (if D y y' i = 0 then (1 : ℝ) else α * (K : ℝ)) := by
              refine prod_le_prod_real Finset.univ _ _
                (fun i _ => Finset.sum_nonneg fun p _ => ?_)
                (fun i _ => hcoord y y' i)
              split_ifs <;> [exact hμ0 _ p.property; exact le_rfl]
          _ = (∏ i ∈ S₀, (if D y y' i = 0 then (1 : ℝ) else α * (K : ℝ))) *
              (∏ i ∈ S₀ᶜ, (if D y y' i = 0 then (1 : ℝ) else α * (K : ℝ))) :=
              (Finset.prod_mul_prod_compl S₀ _).symm
          _ = 1 * (α * (K : ℝ)) ^ S₀ᶜ.card := by
              congr 1
              · refine Finset.prod_eq_one fun i hi => by simp [hS₀_cond.1 i hi]
              · have : ∀ i ∈ S₀ᶜ, (if D y y' i = 0 then (1 : ℝ) else α * (K : ℝ)) = α * (K : ℝ) := by
                  intro i hi; simp [hS₀_cond.2 i (Finset.mem_compl.mp hi)]
                rw [Finset.prod_congr rfl this, Finset.prod_const]
          _ = (α * (K : ℝ)) ^ (r - S₀.card) := by
              rw [one_mul, Finset.card_compl, Fintype.card_fin]
      calc W y' * (∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0)
          ≤ W y' * (α * (K : ℝ)) ^ (r - S₀.card) := mul_le_mul_of_nonneg_left hprod_le (hW0 y')
        _ = term y' S₀ := by dsimp only [term]; rw [if_pos hS₀_cond]
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, term y' S := by
            refine Finset.single_le_sum (f := term y') (fun S _ => ?_) hS₀_mem
            dsimp only [term]
            split_ifs
            · exact mul_nonneg (hW0 y') (pow_nonneg (mul_nonneg hα0 (Nat.cast_nonneg _)) _)
            · exact le_rfl
    calc (∑ y' : Fin r → ↥P, W y' *
            ∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0)
        ≤ ∑ y' : Fin r → ↥P, ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, term y' S :=
          Finset.sum_le_sum fun y' _ => hpt y'
      _ = ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ y' : Fin r → ↥P, term y' S :=
          Finset.sum_comm
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
            (∑ y' ∈ (Finset.univ : Finset (Fin r → ↥P)).filter (fun y' => ∀ i ∈ S, D y y' i = 0),
              W y') * (α * (K : ℝ)) ^ (r - S.card) := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_le_sum fun y' _ => ?_
          dsimp only [term]
          by_cases h1 : ∀ i ∈ S, D y y' i = 0
          · by_cases h2 : ∀ i ∉ S, D y y' i ≠ 0
            · rw [if_pos ⟨h1, h2⟩, if_pos h1]
            · rw [if_neg (fun h => h2 h.2), if_pos h1]
              exact mul_nonneg (hW0 y') (pow_nonneg (mul_nonneg hα0 (Nat.cast_nonneg _)) _)
          · rw [if_neg (fun h => h1 h.1), if_neg h1]
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
            α ^ S.card * (α * (K : ℝ)) ^ (r - S.card) := by
          refine Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_right (hfiber y S)
              (pow_nonneg (mul_nonneg hα0 (Nat.cast_nonneg _)) _)
      _ = (α + α * (K : ℝ)) ^ r := by
          have hbin : (α + α * (K : ℝ)) ^ r =
              ∏ _i : Fin r, (α + α * (K : ℝ)) := by simp
          rw [hbin, Finset.prod_add]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hcard : (Finset.univ \ S).card = r - S.card := by
            rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl, Fintype.card_fin]
          simp [Finset.prod_const, hcard]
      _ = (α * (1 + (K : ℝ))) ^ r := by ring
  -- Step 6: Finish via square root / rpow
  have hLHS_sq : LHS ^ 2 ≤ (α * (1 + (K : ℝ))) ^ r := by
    calc LHS ^ 2
        ≤ ∑ c : Fin r → ↥P, W c * (g c) ^ 2 := hCS
      _ ≤ ∑ y : Fin r → ↥P, W y * ∑ y' : Fin r → ↥P, W y' *
            ∏ i : Fin r, ∑ p : ↥P, if ((p.val : ℤ) ∣ D y y' i) then μ p.val else 0 := hquad
      _ ≤ ∑ y : Fin r → ↥P, W y * (α * (1 + (K : ℝ))) ^ r :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hinner y) (hW0 y)
      _ = (∑ y : Fin r → ↥P, W y) * (α * (1 + (K : ℝ))) ^ r := by rw [← Finset.sum_mul]
      _ = (α * (1 + (K : ℝ))) ^ r := by rw [hWsum, one_mul]
  have hbase_nonneg : 0 ≤ α * (1 + (K : ℝ)) := mul_nonneg hα0 (by positivity)
  have hrhs_eq : Real.sqrt ((α * (1 + (K : ℝ))) ^ r) = (α * (1 + (K : ℝ))) ^ ((r : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg]
    congr 1; ring
  have hfinal : LHS ≤ (α * (1 + (K : ℝ))) ^ ((r : ℝ) / 2) := by
    rw [← hrhs_eq]
    exact Real.le_sqrt_of_sq_le hLHS_sq
  refine le_trans (le_of_eq ?_) hfinal
  rw [← hLHS_eq]
  refine Finset.sum_congr (by ext x; simp) fun c _ =>
    Finset.sum_congr (by ext y; simp) fun y _ => ?_
  by_cases hE : E c y
  · simp [E, hE]
  · simp [E, hE]
