import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleCore
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothNumbers
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothDensity
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingPrep
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingAux

/-!
# Minor-Arc Auxiliary Lemmas for Wooley (1992)

Provides the four self-contained building blocks for the smooth Weyl sum
minor-arc `L^∞` bound (Brüdern-Wooley / Vaughan method):
1. Dirichlet's approximation theorem (`dirichlet_approx`).
2. Bound on `k`-th power solutions among units modulo `q'` (`card_pow_mod_eq_coprime_le`).
3. Spacing / multiplicity bound for `α * (v * d)^k` modulo 1 (`minorArc_spacing_card_le`).
4. 1D periodic Sobolev-Gallagher inequality and weighted smooth moment bounds
   (`sobolev_gallagher_periodic_sum`, `weighted_smoothMeanValue_le`,
   `discrete_sum_weightedSmooth_le`).
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

open scoped BigOperators
open MeasureTheory Finset

/-! ## Section 1: Distance to Nearest Integer and Dirichlet Approximation -/

/-- Distance from a real number `x` to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

theorem distToInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distToInt x ≤ |x - (n : ℝ)| := by
  by_cases h : n = round x
  · rw [h]; rfl
  · have h1 : (1 : ℝ) ≤ |((round x : ℤ) - n : ℝ)| := by
      have hne : round x - n ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have := Int.one_le_abs hne
      exact_mod_cast this
    have htri : |((round x : ℤ) - n : ℝ)| ≤ |x - (round x : ℝ)| + |x - (n : ℝ)| := by
      have heq : ((round x : ℤ) - n : ℝ) = (x - (n : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [heq]
      calc |(x - (n : ℝ)) - (x - (round x : ℝ))|
          ≤ |x - (n : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
        _ = |x - (round x : ℝ)| + |x - (n : ℝ)| := add_comm _ _
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    dsimp only [distToInt]
    linarith

theorem distToInt_le_abs (x : ℝ) : distToInt x ≤ |x| := by
  simpa using distToInt_le_abs_sub_int x 0

theorem distToInt_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distToInt x = |x| := by
  apply le_antisymm (distToInt_le_abs x)
  set n : ℤ := round x
  by_cases hn : n = 0
  · simp [distToInt, n, hn]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have htri : |(n : ℝ)| - |x| ≤ |x - (n : ℝ)| := by
      have hsub := abs_sub_abs_le_abs_sub (n : ℝ) x
      rw [abs_sub_comm] at hsub
      exact hsub
    have : |x| ≤ |x - (n : ℝ)| := by linarith
    exact this

theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · calc distToInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distToInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distToInt x := abs_neg _
  · calc distToInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distToInt_le_abs_sub_int x (-round (-x))
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distToInt (-x) := abs_neg _

theorem distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + (m : ℝ)) = distToInt x := by
  apply le_antisymm
  · calc distToInt (x + (m : ℝ))
        ≤ |(x + (m : ℝ)) - ((round x + m : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int (x + (m : ℝ)) (round x + m)
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
      _ = distToInt x := rfl
  · calc distToInt x
        ≤ |x - ((round (x + (m : ℝ)) - m : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int x (round (x + (m : ℝ)) - m)
      _ = |(x + (m : ℝ)) - (round (x + (m : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distToInt (x + (m : ℝ)) := rfl

theorem distToInt_add_le (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  calc distToInt (x + y)
      ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
        distToInt_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
    _ = distToInt x + distToInt y := rfl

theorem distToInt_sub_le (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y := by
  rw [sub_eq_add_neg, ← distToInt_neg y]
  exact distToInt_add_le x (-y)

/-- Dirichlet's approximation theorem: for any `α : ℝ` and `Q ≥ 1`, there exist
`1 ≤ q ≤ Q` and `a : ℤ` with `Nat.Coprime a.natAbs q` and `|q * α - a| ≤ 1 / Q`. -/
theorem dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  -- Map each j ∈ [0, Q] to bucket ⌊Q * fract(j * α)⌋ ∈ [0, Q - 1]
  let bucket : ℕ → ℕ := fun j => Nat.floor ((Q : ℝ) * Int.fract ((j : ℝ) * α))
  have hmaps : Set.MapsTo bucket (Finset.range (Q + 1) : Set ℕ) (Finset.range Q : Set ℕ) := by
    intro j _
    simp only [Finset.mem_coe, Finset.mem_range]
    have hf0 : 0 ≤ Int.fract ((j : ℝ) * α) := Int.fract_nonneg _
    have hf1 : Int.fract ((j : ℝ) * α) < 1 := Int.fract_lt_one _
    have hlt : (Q : ℝ) * Int.fract ((j : ℝ) * α) < (Q : ℝ) := by nlinarith
    exact (Nat.floor_lt (mul_nonneg hQ_pos.le hf0)).mpr hlt
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, hbeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hj₁ hj₂
  -- WLOG j₁ < j₂
  have hex : ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ i₂ ≤ Q ∧ bucket i₁ = bucket i₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j₁, j₂, hlt, by omega, hbeq⟩
    · exact ⟨j₂, j₁, hgt, by omega, hbeq.symm⟩
  obtain ⟨i₁, i₂, hi_lt, hi₂_le, hbi⟩ := hex
  set q0 : ℕ := i₂ - i₁
  have hq0_pos : 1 ≤ q0 := by omega
  have hq0_le : q0 ≤ Q := by omega
  set a0 : ℤ := ⌊(i₂ : ℝ) * α⌋ - ⌊(i₁ : ℝ) * α⌋
  have hdiff : |(q0 : ℝ) * α - (a0 : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hq0_cast : (q0 : ℝ) = (i₂ : ℝ) - (i₁ : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hi_lt)]
    have heq : (q0 : ℝ) * α - (a0 : ℝ) =
        Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α) := by
      rw [hq0_cast, Int.fract, Int.fract]
      dsimp only [a0]
      push_cast
      ring
    rw [heq]
    have h1_lo : (bucket i₁ : ℝ) ≤ (Q : ℝ) * Int.fract ((i₁ : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
    have h1_hi : (Q : ℝ) * Int.fract ((i₁ : ℝ) * α) < (bucket i₁ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2_lo : (bucket i₂ : ℝ) ≤ (Q : ℝ) * Int.fract ((i₂ : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
    have h2_hi : (Q : ℝ) * Int.fract ((i₂ : ℝ) * α) < (bucket i₂ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hbi] at h1_lo h1_hi
    have hmul : |(Q : ℝ) * (Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α))| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hQ_pos] at hmul
    rwa [le_div_iff₀' hQ_pos]
  -- Reduce a0 / q0 to lowest terms
  set g : ℕ := Nat.gcd a0.natAbs q0
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right a0.natAbs (by omega)
  have hg_dvd_q : g ∣ q0 := Nat.gcd_dvd_right _ _
  have hg_dvd_a : (g : ℤ) ∣ a0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  set q : ℕ := q0 / g
  set a : ℤ := a0 / (g : ℤ)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) hg_pos
  have hq_le : q ≤ Q := le_trans (Nat.div_le_self q0 g) hq0_le
  have ha_natAbs : a.natAbs = a0.natAbs / g := by
    have h1 : (g : ℤ) * a = a0 := Int.mul_ediv_cancel' hg_dvd_a
    have h2 : g * a.natAbs = a0.natAbs := by
      have := congrArg Int.natAbs h1
      simpa [Int.natAbs_mul] using this
    exact Nat.eq_div_of_mul_eq_right (by omega : g ≠ 0) h2
  have hcop : Nat.Coprime a.natAbs q := by
    rw [ha_natAbs]
    exact Nat.coprime_div_gcd_div_gcd (by omega : 0 < g)
  have hbound : |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hq_mul : (g : ℝ) * (q : ℝ) = (q0 : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hg_dvd_q
    have ha_mul : (g : ℝ) * (a : ℝ) = (a0 : ℝ) := by
      exact_mod_cast Int.mul_ediv_cancel' hg_dvd_a
    have hsc : (g : ℝ) * |(q : ℝ) * α - (a : ℝ)| = |(q0 : ℝ) * α - (a0 : ℝ)| := by
      rw [← abs_of_pos hg_posR, ← abs_mul]
      congr 1
      calc (g : ℝ) * ((q : ℝ) * α - (a : ℝ))
          = ((g : ℝ) * (q : ℝ)) * α - (g : ℝ) * (a : ℝ) := by ring
        _ = (q0 : ℝ) * α - (a0 : ℝ) := by rw [hq_mul, ha_mul]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    nlinarith [abs_nonneg ((q : ℝ) * α - (a : ℝ))]
  exact ⟨q, a, hq_pos, hq_le, hcop, hbound⟩

/-! ## Section 2: `k`-th Power Solutions Among Units Modulo `q'` -/

/-- Bound on `k`-th roots of unity in `(ZMod q)ˣ` for any `q ≥ 1`:
at most `(2 * k ^ 2) ^ ω(q)`. -/
theorem card_kthRootsUnits_le (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    have : NeZero q := ⟨by omega⟩
    (kthRootsUnits k q).card ≤ (2 * k ^ 2) ^ q.primeFactors.card := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    dsimp only
    have : NeZero q := ⟨by omega⟩
    by_cases hq1 : q = 1
    · subst hq1
      simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero]
      calc (kthRootsUnits k 1).card ≤ Fintype.card (ZMod 1)ˣ := Finset.card_le_univ _
        _ = 1 := Fintype.card_eq_one_iff.mpr ⟨1, fun u => Subsingleton.elim u 1⟩
    · have hq_gt : 1 < q := by omega
      let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq_gt.ne'
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      let e := q.factorization p
      have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have he_ne : e ≠ 0 := by omega
      let pe := p ^ e
      let q' := q / pe
      have hpe_dvd : pe ∣ q := Nat.ordProj_dvd q p
      have hq_eq : pe * q' = q := Nat.mul_div_cancel' hpe_dvd
      have hpe_pos : 1 ≤ pe := Nat.one_le_pow e p hp.pos
      have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) hpe_pos
      have hq'_lt : q' < q :=
        Nat.div_lt_self (by omega) (lt_of_lt_of_le hp.one_lt (Nat.le_self_pow he_ne p))
      have hcop : Nat.Coprime pe q' := by
        have hnot : ¬ (p ∣ q') := by
          intro hd
          have h1 : p ^ (e + 1) ∣ q := by
            rw [pow_succ, ← hq_eq]
            exact Nat.mul_dvd_mul_left pe hd
          have h2 : e + 1 ≤ q.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left e
      have hpf : q.primeFactors.card = q'.primeFactors.card + 1 := by
        have hpf_eq : q.primeFactors = insert p q'.primeFactors := by
          rw [← hq_eq, Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_pow p he_ne,
            hp.primeFactors]
          simp
        have hp_not : p ∉ q'.primeFactors := by
          intro hmem
          have hd := (Nat.mem_primeFactors.mp hmem).2.1
          have hcp : Nat.Coprime p q' := hcop.coprime_dvd_left (dvd_pow_self p he_ne)
          exact hp.ne_one (Nat.dvd_one.mp (Nat.dvd_gcd dvd_rfl hd |>.trans (by rw [hcp])))
        rw [hpf_eq, Finset.card_insert_of_notMem hp_not]
      have : NeZero pe := ⟨by omega⟩
      have : NeZero q' := ⟨by omega⟩
      have : NeZero (pe * q') := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
      have hcongr : ∀ {m n : ℕ} [NeZero m] [NeZero n], m = n →
          (kthRootsUnits k m).card = (kthRootsUnits k n).card := by
        intro m n _ _ h; subst h; rfl
      have hmul : (kthRootsUnits k q).card =
          (kthRootsUnits k pe).card * (kthRootsUnits k q').card := by
        rw [hcongr hq_eq.symm]
        exact card_kthRootsUnits_mul hcop
      have h1 : (kthRootsUnits k pe).card ≤ 2 * k ^ 2 := card_kthRootsUnits_prime_pow hp e k hk
      have h2 : (kthRootsUnits k q').card ≤ (2 * k ^ 2) ^ q'.primeFactors.card :=
        ih q' hq'_lt hq'_pos
      rw [hmul, hpf, pow_succ']
      exact Nat.mul_le_mul h1 h2

/-- Number of residues `r ∈ Finset.range q'` coprime to `q'` satisfying `r^k ≡ c (mod q')`
is at most `(2 * k ^ 2) ^ ω(q')`. -/
theorem card_pow_mod_eq_coprime_le (k q' : ℕ) (hk : 1 ≤ k) (hq' : 1 ≤ q') (c : ZMod q') :
    ((Finset.range q').filter (fun r => Nat.Coprime r q' ∧ (r : ZMod q') ^ k = c)).card ≤
      (2 * k ^ 2) ^ q'.primeFactors.card := by
  have : NeZero q' := ⟨by omega⟩
  set S := (Finset.range q').filter (fun r => Nat.Coprime r q' ∧ (r : ZMod q') ^ k = c)
  by_cases hne : S.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have hr0' := Finset.mem_filter.mp hr0
    let u0 : (ZMod q')ˣ := ZMod.unitOfCoprime r0 hr0'.2.1
    have hu0_val : (u0 : ZMod q') = (r0 : ZMod q') := ZMod.coe_unitOfCoprime r0 hr0'.2.1
    let f : ℕ → (ZMod q')ˣ := fun r =>
      if h : Nat.Coprime r q' then ZMod.unitOfCoprime r h * u0⁻¹ else 1
    have hf_maps : Set.MapsTo f (S : Set ℕ) (kthRootsUnits k q' : Set (ZMod q')ˣ) := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      simp only [Finset.mem_coe, f]
      split_ifs with hcop
      · rw [kthRootsUnits, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply Units.ext
        push_cast
        rw [mul_pow, ZMod.coe_unitOfCoprime, hr'.2.2, ← hr0'.2.2, ← hu0_val]
        have : (u0 : ZMod q') ^ k * ((u0⁻¹ : (ZMod q')ˣ) : ZMod q') ^ k =
            (((u0 * u0⁻¹ : (ZMod q')ˣ) : ZMod q') ^ k) := by
          rw [← mul_pow]; push_cast; rfl
        rw [this, mul_inv_cancel, Units.val_one, one_pow]
      · exact (hcop hr'.2.1).elim
    have hf_inj : Set.InjOn f (S : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := Finset.mem_filter.mp hr₁
      have h2 := Finset.mem_filter.mp hr₂
      simp only [f] at heq
      split_ifs at heq with hc1 hc2
      · have hu : ZMod.unitOfCoprime r₁ hc1 = ZMod.unitOfCoprime r₂ hc2 :=
          mul_right_cancel heq
        have hz : (r₁ : ZMod q') = (r₂ : ZMod q') := by
          have := congrArg Units.val hu
          simpa [ZMod.coe_unitOfCoprime] using this
        have hmod := (ZMod.natCast_eq_natCast_iff r₁ r₂ q').mp hz
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp h1.1),
          Nat.mod_eq_of_lt (Finset.mem_range.mp h2.1)] at hmod
        exact hmod
      · exact (hc2 h2.2.1).elim
      · exact (hc1 h1.2.1).elim
      · exact (hc1 h1.2.1).elim
    exact (Finset.card_le_card_of_injOn f hf_maps hf_inj).trans (card_kthRootsUnits_le k q' hk hq')
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ## Section 3: Spacing / Multiplicity Bound for `α * (v * d)^k` Modulo 1 -/

/-- Number of integers in `(A, B]` congruent to `r` mod `q'` is at most `1 + (B - A) / q'`. -/
theorem card_Ioc_mod_le (A B q' r : ℕ) (_hq' : 1 ≤ q') :
    ((Finset.Ioc A B).filter (fun v => v % q' = r)).card ≤ 1 + (B - A) / q' := by
  by_cases hne : ((Finset.Ioc A B).filter (fun v => v % q' = r)).Nonempty
  · set T := (Finset.Ioc A B).filter (fun v => v % q' = r)
    let v0 := T.min' hne
    have hv0_mem : v0 ∈ T := Finset.min'_mem T hne
    have hv0_Ioc := (Finset.mem_filter.mp hv0_mem).1
    have hv0_mod := (Finset.mem_filter.mp hv0_mem).2
    have hv0_gt : A < v0 := (Finset.mem_Ioc.mp hv0_Ioc).1
    have hmaps : Set.MapsTo (fun v => (v - v0) / q') (T : Set ℕ)
        (Finset.range (1 + (B - A) / q') : Set ℕ) := by
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_range]
      have hv_le : v ≤ B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1).2
      have hv_ge : v0 ≤ v := Finset.min'_le T v hv
      have hsub : v - v0 ≤ B - A := by omega
      have hdiv : (v - v0) / q' ≤ (B - A) / q' := Nat.div_le_div_right hsub
      omega
    have hinj : Set.InjOn (fun v => (v - v0) / q') (T : Set ℕ) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1_ge : v0 ≤ v₁ := Finset.min'_le T v₁ hv₁
      have h2_ge : v0 ≤ v₂ := Finset.min'_le T v₂ hv₂
      have h1_mod : v₁ % q' = v0 % q' := by rw [(Finset.mem_filter.mp hv₁).2, hv0_mod]
      have h2_mod : v₂ % q' = v0 % q' := by rw [(Finset.mem_filter.mp hv₂).2, hv0_mod]
      have hd1 : q' ∣ v₁ - v0 := (Nat.modEq_iff_dvd' h1_ge).mp h1_mod.symm
      have hd2 : q' ∣ v₂ - v0 := (Nat.modEq_iff_dvd' h2_ge).mp h2_mod.symm
      have he1 : v₁ - v0 = q' * ((v₁ - v0) / q') := (Nat.mul_div_cancel' hd1).symm
      have he2 : v₂ - v0 = q' * ((v₂ - v0) / q') := (Nat.mul_div_cancel' hd2).symm
      have hmul : q' * ((v₁ - v0) / q') = q' * ((v₂ - v0) / q') := congrArg (q' * ·) heq
      omega
    calc T.card ≤ (Finset.range (1 + (B - A) / q')).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = 1 + (B - A) / q' := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Key spacing / multiplicity bound for `α * (v * d)^k` modulo 1:
if `gcd(a, q) = 1`, `1 ≤ q`, `|q α - a| ≤ 1 / (2 (M R)^k)`, and either `q > M R`
or `|q α - a| > M / P^k`, then for `ξ = (1/4) * min(q⁻¹, (P / M)^(-k))` and any `γ : ℝ`,
at most `2 * (2 * k^2)^ω(q) * d^k` integers `v ∈ (M/d, MR/d]` with `gcd(v, q) = 1`
satisfy `‖α * (v * d)^k - γ‖ ≤ ξ / 2`. -/
theorem minorArc_spacing_card_le
    {k P M R d q : ℕ} {a : ℤ} {α γ : ℝ}
    (hk : 2 ≤ k) (hM : 1 ≤ M) (hMP : M ≤ P) (hR : 1 ≤ R) (hd1 : 1 ≤ d) (_hdM : d ≤ M)
    (hq : 1 ≤ q) (hcop_aq : Nat.Coprime a.natAbs q)
    (happrox : |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (2 * ((M * R : ℕ) : ℝ) ^ k))
    (hminor : M * R < q ∨ (M : ℝ) / (P : ℝ) ^ k < |(q : ℝ) * α - (a : ℝ)|) :
    let ξ : ℝ := (1 / 4) * min ((q : ℝ)⁻¹) (((M : ℝ) / (P : ℝ)) ^ k)
    ((Finset.Ioc (M / d) (M * R / d)).filter (fun v =>
      Nat.Coprime v q ∧ distToInt (α * ((v * d : ℕ) : ℝ) ^ k - γ) ≤ ξ / 2)).card ≤
      2 * (2 * k ^ 2) ^ q.primeFactors.card * d ^ k := by
  intro ξ
  set S := (Finset.Ioc (M / d) (M * R / d)).filter (fun v =>
    Nat.Coprime v q ∧ distToInt (α * ((v * d : ℕ) : ℝ) ^ k - γ) ≤ ξ / 2)
  by_cases hne : S.Nonempty
  · obtain ⟨v0, hv0⟩ := hne
    have hv0_f := Finset.mem_filter.mp hv0
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hMR_pos : (0 : ℝ) < ((M * R : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM hR
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (le_trans hM hMP)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hξ_le_q : ξ ≤ 1 / (4 * (q : ℝ)) := by
      dsimp only [ξ]
      have h1 : min ((q : ℝ)⁻¹) (((M : ℝ) / (P : ℝ)) ^ k) ≤ (q : ℝ)⁻¹ := min_le_left _ _
      calc (1 / 4) * min ((q : ℝ)⁻¹) (((M : ℝ) / (P : ℝ)) ^ k)
          ≤ (1 / 4) * (q : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 1 / (4 * (q : ℝ)) := by ring
    have hξ_le_MP : ξ ≤ (1 / 4) * (((M : ℝ) / (P : ℝ)) ^ k) := by
      dsimp only [ξ]
      have h1 : min ((q : ℝ)⁻¹) (((M : ℝ) / (P : ℝ)) ^ k) ≤ ((M : ℝ) / (P : ℝ)) ^ k :=
        min_le_right _ _
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    set β : ℝ := α - (a : ℝ) / (q : ℝ)
    have hβ_le : |β| ≤ 1 / (2 * (q : ℝ) * ((M * R : ℕ) : ℝ) ^ k) := by
      have h1 : |(q : ℝ) * β| = |(q : ℝ) * α - (a : ℝ)| := by
        congr 1; dsimp only [β]; field_simp [hq_pos.ne']
      rw [abs_mul, abs_of_pos hq_pos] at h1
      have h2 : (q : ℝ) * |β| ≤ 1 / (2 * ((M * R : ℕ) : ℝ) ^ k) := by linarith
      rw [le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (q : ℝ) * ((M * R : ℕ) : ℝ) ^ k)]
      have h3 := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * ((M * R : ℕ) : ℝ) ^ k)).mp h2
      linarith
    -- Define q' = q / gcd(q, d^k)
    set g : ℕ := Nat.gcd q (d ^ k)
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left (d ^ k) (by omega)
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_left _ _
    have hg_dvd_dk : g ∣ d ^ k := Nat.gcd_dvd_right _ _
    have hg_le_dk : g ≤ d ^ k := Nat.le_of_dvd (pow_pos (by omega) k) hg_dvd_dk
    set q' : ℕ := q / g
    have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) hg_pos
    have hq'_mul : q' * g = q := Nat.div_mul_cancel hg_dvd_q
    have hq'_dvd : q' ∣ q := ⟨g, hq'_mul.symm⟩
    have hpf_le : q'.primeFactors.card ≤ q.primeFactors.card :=
      Finset.card_le_card (Nat.primeFactors_mono hq'_dvd (by omega))
    -- Key divisibility: for any v₁, v₂ ∈ S, q ∣ d^k * (v₁^k - v₂^k) (as integers)
    have hdvd_pair : ∀ v₁ ∈ S, ∀ v₂ ∈ S,
        (q : ℤ) ∣ ((d ^ k : ℕ) : ℤ) * (((v₁ ^ k : ℕ) : ℤ) - ((v₂ ^ k : ℕ) : ℤ)) := by
      intro v₁ hv₁ v₂ hv₂
      have h1 := (Finset.mem_filter.mp hv₁).2.2
      have h2 := (Finset.mem_filter.mp hv₂).2.2
      have hdist : distToInt (α * (((v₁ * d : ℕ) : ℝ) ^ k - ((v₂ * d : ℕ) : ℝ) ^ k)) ≤ ξ := by
        have hsub : α * (((v₁ * d : ℕ) : ℝ) ^ k - ((v₂ * d : ℕ) : ℝ) ^ k) =
            (α * ((v₁ * d : ℕ) : ℝ) ^ k - γ) - (α * ((v₂ * d : ℕ) : ℝ) ^ k - γ) := by ring
        rw [hsub]
        exact (distToInt_sub_le _ _).trans (by linarith)
      have hv1_le : v₁ * d ≤ M * R := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv₁).1).2
        calc v₁ * d ≤ (M * R / d) * d := Nat.mul_le_mul_right d this
          _ ≤ M * R := Nat.div_mul_le_self (M * R) d
      have hv2_le : v₂ * d ≤ M * R := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv₂).1).2
        calc v₂ * d ≤ (M * R / d) * d := Nat.mul_le_mul_right d this
          _ ≤ M * R := Nat.div_mul_le_self (M * R) d
      have hdiff_le : |((v₁ * d : ℕ) : ℝ) ^ k - ((v₂ * d : ℕ) : ℝ) ^ k| ≤
          ((M * R : ℕ) : ℝ) ^ k := by
        have ha1 : (0 : ℝ) ≤ ((v₁ * d : ℕ) : ℝ) ^ k := by positivity
        have ha2 : (0 : ℝ) ≤ ((v₂ * d : ℕ) : ℝ) ^ k := by positivity
        have hb1 : ((v₁ * d : ℕ) : ℝ) ^ k ≤ ((M * R : ℕ) : ℝ) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv1_le) k
        have hb2 : ((v₂ * d : ℕ) : ℝ) ^ k ≤ ((M * R : ℕ) : ℝ) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv2_le) k
        rw [abs_le]; constructor <;> linarith
      have hβ_term : |β * (((v₁ * d : ℕ) : ℝ) ^ k - ((v₂ * d : ℕ) : ℝ) ^ k)| ≤
          1 / (2 * (q : ℝ)) := by
        rw [abs_mul]
        calc |β| * |((v₁ * d : ℕ) : ℝ) ^ k - ((v₂ * d : ℕ) : ℝ) ^ k|
            ≤ (1 / (2 * (q : ℝ) * ((M * R : ℕ) : ℝ) ^ k)) * ((M * R : ℕ) : ℝ) ^ k :=
              mul_le_mul hβ_le hdiff_le (abs_nonneg _) (by positivity)
          _ = 1 / (2 * (q : ℝ)) := by field_simp [hq_pos.ne', (pow_pos hMR_pos k).ne']
      set D : ℤ := ((d ^ k : ℕ) : ℤ) * (((v₁ ^ k : ℕ) : ℤ) - ((v₂ ^ k : ℕ) : ℤ))
      have hD_cast : (D : ℝ) = ((v₁ * d : ℕ) : ℝ) ^ k - ((v₂ * d : ℕ) : ℝ) ^ k := by
        dsimp only [D]; push_cast; ring
      have hrat_dist : distToInt ((a : ℝ) * (D : ℝ) / (q : ℝ)) < 1 / (q : ℝ) := by
        have hsplit : (a : ℝ) * (D : ℝ) / (q : ℝ) =
            α * (D : ℝ) - β * (D : ℝ) := by
          dsimp only [β]; field_simp [hq_pos.ne']; ring
        rw [hsplit]
        calc distToInt (α * (D : ℝ) - β * (D : ℝ))
            ≤ distToInt (α * (D : ℝ)) + distToInt (β * (D : ℝ)) := distToInt_sub_le _ _
          _ ≤ ξ + |β * (D : ℝ)| := add_le_add (by rwa [← hD_cast] at hdist) (distToInt_le_abs _)
          _ ≤ 1 / (4 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by
              exact add_le_add hξ_le_q (by rwa [← hD_cast] at hβ_term)
          _ = 3 / (4 * (q : ℝ)) := by ring
          _ < 1 / (q : ℝ) := by
              rw [div_lt_div_iff₀ (by positivity) hq_pos]
              linarith
      -- A multiple of 1/q with distToInt < 1/q must be an integer
      set m : ℤ := round ((a : ℝ) * (D : ℝ) / (q : ℝ))
      have hm_lt : |(a : ℝ) * (D : ℝ) / (q : ℝ) - (m : ℝ)| < 1 / (q : ℝ) := hrat_dist
      have hint_lt : |(a * D - m * (q : ℤ) : ℤ)| < (1 : ℤ) := by
        have h1 : |((a * D - m * (q : ℤ) : ℤ) : ℝ)| < 1 := by
          have heq : ((a * D - m * (q : ℤ) : ℤ) : ℝ) =
              (q : ℝ) * ((a : ℝ) * (D : ℝ) / (q : ℝ) - (m : ℝ)) := by
            push_cast; field_simp [hq_pos.ne']
          rw [heq, abs_mul, abs_of_pos hq_pos]
          calc (q : ℝ) * |(a : ℝ) * (D : ℝ) / (q : ℝ) - (m : ℝ)|
              < (q : ℝ) * (1 / (q : ℝ)) := mul_lt_mul_of_pos_left hm_lt hq_pos
            _ = 1 := by field_simp [hq_pos.ne']
        exact_mod_cast h1
      have hzero : a * D - m * (q : ℤ) = 0 := Int.abs_lt_one_iff.mp hint_lt
      have hq_dvd_aD : (q : ℤ) ∣ a * D := ⟨m, by linarith⟩
      have hcop_int : IsCoprime (q : ℤ) a := by
        have h1 : Nat.Coprime q a.natAbs := hcop_aq.symm
        have h2 : IsCoprime (q : ℤ) (a.natAbs : ℤ) := Nat.isCoprime_iff_coprime.mpr h1
        rcases Int.natAbs_eq a with hpos | hneg
        · rwa [← hpos] at h2
        · rw [show a = -(a.natAbs : ℤ) by omega]
          exact h2.neg_right
      exact hcop_int.dvd_of_dvd_mul_left hq_dvd_aD
    -- Hence every v ∈ S maps to a residue r ∈ range q' with gcd(r, q') = 1 and r^k = v0^k in ZMod q'
    set Rset := (Finset.range q').filter (fun r =>
      Nat.Coprime r q' ∧ (r : ZMod q') ^ k = (v0 : ZMod q') ^ k)
    have hmaps_R : ∀ v ∈ S, v % q' ∈ Rset := by
      intro v hv
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt v (by omega)), ?_, ?_⟩
      · have hcop_vq : Nat.Coprime v q := (Finset.mem_filter.mp hv).2.1
        have hcop_vq' : Nat.Coprime v q' := hcop_vq.coprime_dvd_right hq'_dvd
        unfold Nat.Coprime
        rw [← Nat.gcd_rec q' v, Nat.gcd_comm]
        exact hcop_vq'
      · have hd := hdvd_pair v hv v0 hv0
        -- From q = q' * g ∣ d^k * (v^k - v0^k) and gcd(q', d^k / g) = 1, deduce q' ∣ v^k - v0^k
        have hcop_q' : Nat.Coprime q' (d ^ k / g) :=
          Nat.coprime_div_gcd_div_gcd (by omega : 0 < g)
        have hd_cancel : (q' : ℤ) ∣ (((d ^ k / g : ℕ) : ℤ) * (((v ^ k : ℕ) : ℤ) - ((v0 ^ k : ℕ) : ℤ))) := by
          obtain ⟨t, ht⟩ := hd
          refine ⟨t, ?_⟩
          have h1 : (q : ℤ) = (g : ℤ) * (q' : ℤ) := by exact_mod_cast (by rw [mul_comm]; exact hq'_mul.symm)
          have h2 : ((d ^ k : ℕ) : ℤ) = (g : ℤ) * ((d ^ k / g : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' hg_dvd_dk).symm
          have h3 : (g : ℤ) * (((d ^ k / g : ℕ) : ℤ) * (((v ^ k : ℕ) : ℤ) - ((v0 ^ k : ℕ) : ℤ))) =
              (g : ℤ) * ((q' : ℤ) * t) := by
            calc (g : ℤ) * (((d ^ k / g : ℕ) : ℤ) * (((v ^ k : ℕ) : ℤ) - ((v0 ^ k : ℕ) : ℤ)))
                = ((g : ℤ) * ((d ^ k / g : ℕ) : ℤ)) * (((v ^ k : ℕ) : ℤ) - ((v0 ^ k : ℕ) : ℤ)) := by ring
              _ = ((d ^ k : ℕ) : ℤ) * (((v ^ k : ℕ) : ℤ) - ((v0 ^ k : ℕ) : ℤ)) := by rw [← h2]
              _ = (q : ℤ) * t := ht
              _ = ((g : ℤ) * (q' : ℤ)) * t := by rw [h1]
              _ = (g : ℤ) * ((q' : ℤ) * t) := by ring
          exact mul_left_cancel₀ (by exact_mod_cast (by omega : g ≠ 0)) h3
        have hq'_dvd_diff : (q' : ℤ) ∣ (((v ^ k : ℕ) : ℤ) - ((v0 ^ k : ℕ) : ℤ)) :=
          (Nat.isCoprime_iff_coprime.mpr hcop_q').dvd_of_dvd_mul_left hd_cancel
        have hzeq : ((v ^ k : ℕ) : ZMod q') = ((v0 ^ k : ℕ) : ZMod q') := by
          rw [← Int.cast_natCast (R := ZMod q') (v ^ k), ← Int.cast_natCast (R := ZMod q') (v0 ^ k)]
          exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by
            simpa [Int.dvd_neg] using hq'_dvd_diff.neg_right)
        have hmod_cast : ((v % q' : ℕ) : ZMod q') = (v : ZMod q') := ZMod.natCast_mod v q'
        rw [hmod_cast]
        simpa [Nat.cast_pow] using hzeq
    -- Bound each fiber S_r = {v ∈ S | v % q' = r} by 2 * d^k
    have hfiber : ∀ r ∈ Rset, (S.filter (fun v => v % q' = r)).card ≤ 2 * d ^ k := by
      intro r _
      set Fr := S.filter (fun v => v % q' = r)
      rcases hminor with hq_big | hβ_big
      · -- Case A: q > M * R
        have hsub : Fr ⊆ (Finset.Ioc (M / d) (M * R / d)).filter (fun v => v % q' = r) := by
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          exact ⟨(Finset.mem_filter.mp hv.1).1, hv.2⟩
        have h1 := (Finset.card_le_card hsub).trans (card_Ioc_mod_le (M / d) (M * R / d) q' r hq'_pos)
        have hdiv_le : (M * R / d - M / d) / q' ≤ d ^ k := by
          have hnum : M * R / d - M / d ≤ M * R / d := Nat.sub_le _ _
          have h2 : M * R / d ≤ q' * d ^ k := by
            have h3 : M * R < q' * g := by rwa [hq'_mul]
            have h4 : M * R / d ≤ M * R := Nat.div_le_self _ _
            calc M * R / d ≤ M * R := h4
              _ ≤ q' * g := le_of_lt h3
              _ ≤ q' * d ^ k := Nat.mul_le_mul_left q' hg_le_dk
          exact (Nat.div_le_div_right hnum).trans (Nat.div_le_of_le_mul h2)
        have hd_pow_pos : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
        omega
      · -- Case B: |q α - a| > M / P^k
        by_cases hFr_ne : Fr.Nonempty
        · let vmin := Fr.min' hFr_ne
          have hvmin_mem : vmin ∈ Fr := Finset.min'_mem Fr hFr_ne
          have hvmin_S : vmin ∈ S := (Finset.mem_filter.mp hvmin_mem).1
          have hvmin_mod : vmin % q' = r := (Finset.mem_filter.mp hvmin_mem).2
          have hvmin_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hvmin_S).1
          have hβ_lo : (M : ℝ) / ((q : ℝ) * (P : ℝ) ^ k) < |β| := by
            have h1 : |(q : ℝ) * β| = |(q : ℝ) * α - (a : ℝ)| := by
              congr 1; dsimp only [β]; field_simp [hq_pos.ne']
            rw [abs_mul, abs_of_pos hq_pos] at h1
            rw [div_lt_iff₀' (by positivity : (0 : ℝ) < (q : ℝ) * (P : ℝ) ^ k)]
            have h2 := (div_lt_iff₀ (pow_pos hP_pos k)).mp hβ_big
            rw [← h1] at h2
            nlinarith
          -- Show every v ∈ Fr satisfies (v - vmin) ≤ q / d (hence (v - vmin) / q' ≤ d^k)
          have hdiff_bd : ∀ v ∈ Fr, v - vmin ≤ q := by
            intro v hv
            have hv_S : v ∈ S := (Finset.mem_filter.mp hv).1
            have hv_ge : vmin ≤ v := Finset.min'_le Fr v hv
            by_cases hveq : v = vmin
            · omega
            · have hv_gt : vmin < v := by omega
              have h1 := (Finset.mem_filter.mp hv_S).2.2
              have h2 := (Finset.mem_filter.mp hvmin_S).2.2
              have hdist : distToInt (α * (((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k)) ≤ ξ := by
                have hsub : α * (((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k) =
                    (α * ((v * d : ℕ) : ℝ) ^ k - γ) - (α * ((vmin * d : ℕ) : ℝ) ^ k - γ) := by ring
                rw [hsub]
                exact (distToInt_sub_le _ _).trans (by linarith)
              -- Since q ∣ d^k * (v^k - vmin^k), a * d^k * (v^k - vmin^k) / q is an integer
              obtain ⟨t, ht⟩ := hdvd_pair v hv_S vmin hvmin_S
              have hrat_int : (a : ℝ) * (((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k) / (q : ℝ) =
                  ((a * t : ℤ) : ℝ) := by
                have hD : ((d ^ k : ℕ) : ℝ) * (((v ^ k : ℕ) : ℝ) - ((vmin ^ k : ℕ) : ℝ)) =
                    (q : ℝ) * (t : ℝ) := by
                  have := congrArg (Int.cast (R := ℝ)) ht
                  simpa using this
                have hmul_eq : ((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k =
                    ((d ^ k : ℕ) : ℝ) * (((v ^ k : ℕ) : ℝ) - ((vmin ^ k : ℕ) : ℝ)) := by
                  push_cast; ring
                rw [hmul_eq, hD]
                push_cast
                field_simp [hq_pos.ne']
              have hdist_β : distToInt (β * (((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k)) ≤ ξ := by
                have hsplit : α * (((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k) =
                    β * (((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k) + ((a * t : ℤ) : ℝ) := by
                  rw [← hrat_int]; dsimp only [β]; field_simp [hq_pos.ne']; ring
                rw [hsplit, distToInt_add_int] at hdist
                exact hdist
              -- Also |β * ((v*d)^k - (vmin*d)^k)| ≤ 1 / (2 * q) ≤ 1/2
              have hv_le : v * d ≤ M * R := by
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv_S).1).2
                exact (Nat.mul_le_mul_right d this).trans (Nat.div_mul_le_self (M * R) d)
              have hvmin_le : vmin * d ≤ M * R :=
                (Nat.mul_le_mul_right d hvmin_Ioc.2).trans (Nat.div_mul_le_self (M * R) d)
              have hdiff_nn : (0 : ℝ) ≤ ((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k := by
                have : vmin * d ≤ v * d := Nat.mul_le_mul_right d hv_ge
                have := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast this : ((vmin * d : ℕ) : ℝ) ≤ ((v * d : ℕ) : ℝ)) k
                linarith
              have hdiff_le_MR : ((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k ≤
                  ((M * R : ℕ) : ℝ) ^ k := by
                have h1 : ((v * d : ℕ) : ℝ) ^ k ≤ ((M * R : ℕ) : ℝ) ^ k :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv_le) k
                have h2 : (0 : ℝ) ≤ ((vmin * d : ℕ) : ℝ) ^ k := by positivity
                linarith
              have hβ_abs_le_half : |β * (((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k)| ≤ 1 / 2 := by
                rw [abs_mul, abs_of_nonneg hdiff_nn]
                calc |β| * (((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k)
                    ≤ (1 / (2 * (q : ℝ) * ((M * R : ℕ) : ℝ) ^ k)) * ((M * R : ℕ) : ℝ) ^ k :=
                      mul_le_mul hβ_le hdiff_le_MR hdiff_nn (by positivity)
                  _ = 1 / (2 * (q : ℝ)) := by field_simp [hq_pos.ne', (pow_pos hMR_pos k).ne']
                  _ ≤ 1 / 2 := by
                      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
                      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                      linarith
              rw [distToInt_eq_abs_of_le_half hβ_abs_le_half, abs_mul, abs_of_nonneg hdiff_nn] at hdist_β
              -- Lower bound (v*d)^k - (vmin*d)^k ≥ ((v - vmin)*d) * M^(k-1)
              have hvmin_d_ge : M ≤ vmin * d := by
                have hlt : M / d < vmin := hvmin_Ioc.1
                have h1 : M < (M / d + 1) * d := by
                  have := Nat.lt_div_mul_add (by omega : 0 < d) (a := M)
                  linarith [Nat.add_mul (M / d) 1 d]
                have h2 : (M / d + 1) * d ≤ vmin * d := Nat.mul_le_mul_right d (by omega)
                omega
              have hpow_lb : (((v - vmin : ℕ) : ℝ) * (d : ℝ)) * (M : ℝ) ^ (k - 1) ≤
                  ((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k := by
                have hgeom : ∀ (a b : ℕ), b ≤ a →
                    (a - b) * b ^ (k - 1) ≤ a ^ k - b ^ k := by
                  intro a b hba
                  have hfac : a ^ k - b ^ k = (a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
                    zify [hba, pow_le_pow_left' hba k]
                    rw [mul_comm, geom_sum₂_mul]
                  rw [hfac]
                  apply Nat.mul_le_mul_left
                  have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
                  calc b ^ (k - 1) = a ^ 0 * b ^ (k - 1 - 0) := by simp
                    _ ≤ ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) :=
                      Finset.single_le_sum (f := fun i => a ^ i * b ^ (k - 1 - i))
                        (fun _ _ => Nat.zero_le _) h0mem
                have hnat := hgeom (v * d) (vmin * d) (Nat.mul_le_mul_right d hv_ge)
                have h1 : (v - vmin) * d * M ^ (k - 1) ≤ (v * d) ^ k - (vmin * d) ^ k := by
                  calc (v - vmin) * d * M ^ (k - 1)
                      = (v * d - vmin * d) * M ^ (k - 1) := by rw [Nat.sub_mul]
                    _ ≤ (v * d - vmin * d) * (vmin * d) ^ (k - 1) :=
                      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hvmin_d_ge (k - 1))
                    _ ≤ (v * d) ^ k - (vmin * d) ^ k := hnat
                have hcast : (((v - vmin) * d * M ^ (k - 1) : ℕ) : ℝ) ≤
                    (((v * d) ^ k - (vmin * d) ^ k : ℕ) : ℝ) := by exact_mod_cast h1
                rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.mul_le_mul_right d hv_ge) k)] at hcast
                simpa [Nat.cast_mul, Nat.cast_pow] using hcast
              -- Combine with |β| > M / (q * P^k) and ξ ≤ (1/4) * (M / P)^k
              have hMk_eq : (M : ℝ) * (M : ℝ) ^ (k - 1) = (M : ℝ) ^ k := by
                have hk1 : k - 1 + 1 = k := by omega
                rw [← pow_succ', hk1]
              have hprod_lt : (((v - vmin : ℕ) : ℝ) * (d : ℝ)) *
                  ((M : ℝ) ^ k / ((q : ℝ) * (P : ℝ) ^ k)) < ξ := by
                have hdiff_pos : (0 : ℝ) < ((v - vmin : ℕ) : ℝ) * (d : ℝ) * (M : ℝ) ^ (k - 1) := by
                  have h1 : (0 : ℝ) < ((v - vmin : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v - vmin)
                  have h2 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
                  positivity
                calc (((v - vmin : ℕ) : ℝ) * (d : ℝ)) *
                      ((M : ℝ) ^ k / ((q : ℝ) * (P : ℝ) ^ k))
                    = ((M : ℝ) / ((q : ℝ) * (P : ℝ) ^ k)) *
                        ((((v - vmin : ℕ) : ℝ) * (d : ℝ)) * (M : ℝ) ^ (k - 1)) := by
                        rw [← hMk_eq]; ring
                  _ < |β| * ((((v - vmin : ℕ) : ℝ) * (d : ℝ)) * (M : ℝ) ^ (k - 1)) :=
                        mul_lt_mul_of_pos_right hβ_lo hdiff_pos
                  _ ≤ |β| * (((v * d : ℕ) : ℝ) ^ k - ((vmin * d : ℕ) : ℝ) ^ k) :=
                        mul_le_mul_of_nonneg_left hpow_lb (abs_nonneg _)
                  _ ≤ ξ := hdist_β
              have hMP_pos : (0 : ℝ) < (M : ℝ) ^ k / (P : ℝ) ^ k := by positivity
              have hlt_q : (((v - vmin : ℕ) : ℝ) * (d : ℝ)) / (q : ℝ) < 1 / 4 := by
                have h1 : (((v - vmin : ℕ) : ℝ) * (d : ℝ)) / (q : ℝ) *
                    ((M : ℝ) ^ k / (P : ℝ) ^ k) < (1 / 4) * ((M : ℝ) ^ k / (P : ℝ) ^ k) := by
                  have hl : (((v - vmin : ℕ) : ℝ) * (d : ℝ)) / (q : ℝ) *
                      ((M : ℝ) ^ k / (P : ℝ) ^ k) =
                      (((v - vmin : ℕ) : ℝ) * (d : ℝ)) *
                        ((M : ℝ) ^ k / ((q : ℝ) * (P : ℝ) ^ k)) := by ring
                  have hr : (1 / 4) * ((M : ℝ) ^ k / (P : ℝ) ^ k) =
                      (1 / 4) * (((M : ℝ) / (P : ℝ)) ^ k) := by rw [div_pow]
                  rw [hl, hr]
                  exact hprod_lt.trans_le hξ_le_MP
                exact lt_of_mul_lt_mul_right h1 hMP_pos.le
              have hvd_lt : ((v - vmin : ℕ) : ℝ) * (d : ℝ) < (q : ℝ) := by
                have h1 := (div_lt_iff₀ hq_pos).mp hlt_q
                linarith
              have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
              have hv_lt : ((v - vmin : ℕ) : ℝ) < (q : ℝ) := by
                have h1 : ((v - vmin : ℕ) : ℝ) ≤ ((v - vmin : ℕ) : ℝ) * (d : ℝ) := by
                  nlinarith [Nat.cast_nonneg (α := ℝ) (v - vmin)]
                linarith
              have hv_lt_nat : v - vmin < q := by exact_mod_cast hv_lt
              omega
          have hd_pow_pos : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
          have hmaps_Fr : Set.MapsTo (fun v => (v - vmin) / q') (Fr : Set ℕ)
              (Finset.range (1 + d ^ k) : Set ℕ) := by
            intro v hv
            simp only [Finset.mem_coe, Finset.mem_range]
            have h1 : (v - vmin) / q' ≤ q / q' := Nat.div_le_div_right (hdiff_bd v hv)
            have h2 : q / q' = g := by
              rw [← hq'_mul, Nat.mul_div_cancel_left g (by omega)]
            omega
          have hinj_Fr : Set.InjOn (fun v => (v - vmin) / q') (Fr : Set ℕ) := by
            intro v₁ hv₁ v₂ hv₂ heq
            have h1_ge : vmin ≤ v₁ := Finset.min'_le Fr v₁ hv₁
            have h2_ge : vmin ≤ v₂ := Finset.min'_le Fr v₂ hv₂
            have h1_mod : v₁ % q' = vmin % q' := by rw [(Finset.mem_filter.mp hv₁).2, hvmin_mod]
            have h2_mod : v₂ % q' = vmin % q' := by rw [(Finset.mem_filter.mp hv₂).2, hvmin_mod]
            have hd1' : q' ∣ v₁ - vmin := (Nat.modEq_iff_dvd' h1_ge).mp h1_mod.symm
            have hd2' : q' ∣ v₂ - vmin := (Nat.modEq_iff_dvd' h2_ge).mp h2_mod.symm
            have he1 : v₁ - vmin = q' * ((v₁ - vmin) / q') := (Nat.mul_div_cancel' hd1').symm
            have he2 : v₂ - vmin = q' * ((v₂ - vmin) / q') := (Nat.mul_div_cancel' hd2').symm
            have hmul : q' * ((v₁ - vmin) / q') = q' * ((v₂ - vmin) / q') := congrArg (q' * ·) heq
            omega
          have hcard_Fr : Fr.card ≤ 1 + d ^ k := by
            calc Fr.card ≤ (Finset.range (1 + d ^ k)).card :=
                  Finset.card_le_card_of_injOn _ hmaps_Fr hinj_Fr
              _ = 1 + d ^ k := Finset.card_range _
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hFr_ne, Finset.card_empty]
          exact Nat.zero_le _
    -- Sum fiber bounds over r ∈ Rset
    have hRcard : Rset.card ≤ (2 * k ^ 2) ^ q.primeFactors.card :=
      (card_pow_mod_eq_coprime_le k q' (by omega) hq'_pos ((v0 : ZMod q') ^ k)).trans
        (Nat.pow_le_pow_right (by positivity) hpf_le)
    calc S.card = ∑ r ∈ Rset, (S.filter (fun v => v % q' = r)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps_R
      _ ≤ ∑ _r ∈ Rset, (2 * d ^ k) := Finset.sum_le_sum hfiber
      _ = Rset.card * (2 * d ^ k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * k ^ 2) ^ q.primeFactors.card * (2 * d ^ k) :=
          Nat.mul_le_mul_right _ hRcard
      _ = 2 * (2 * k ^ 2) ^ q.primeFactors.card * d ^ k := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ## Section 4: 1D Periodic Sobolev-Gallagher Inequality and Weighted Smooth Moments -/

/-- Single-point 1D Sobolev-Gallagher inequality: for a `C¹` function `F : ℝ → ℝ`
and any `δ > 0`, `F(x0)` is bounded by its average over `[x0 - δ, x0 + δ]` plus
the `L¹` integral of `|F'|` over `[x0 - δ, x0 + δ]`. -/
theorem sobolev_gallagher_single
    {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hF'_cont : Continuous F')
    (x0 : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    F x0 ≤ (1 / (2 * δ)) * (∫ x in (x0 - δ)..(x0 + δ), F x) +
      ∫ x in (x0 - δ)..(x0 + δ), |F' x| := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hF_int : IntervalIntegrable F volume (x0 - δ) (x0 + δ) :=
    hF_cont.intervalIntegrable _ _
  have hF'_abs_int : IntervalIntegrable (fun t => |F' t|) volume (x0 - δ) (x0 + δ) :=
    hF'_cont.abs.intervalIntegrable _ _
  have hpt : ∀ y ∈ Set.Icc (x0 - δ) (x0 + δ),
      F x0 ≤ F y + ∫ t in (x0 - δ)..(x0 + δ), |F' t| := by
    intro y hy
    have hftc : (∫ t in y..x0, F' t) = F x0 - F y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
        (hF'_cont.intervalIntegrable y x0)
    have habs_le : |∫ t in y..x0, F' t| ≤ ∫ t in (x0 - δ)..(x0 + δ), |F' t| := by
      rcases le_total y x0 with hyx | hxy
      · calc |∫ t in y..x0, F' t|
            ≤ ∫ t in y..x0, |F' t| := by
              simpa [Real.norm_eq_abs] using
                intervalIntegral.norm_integral_le_integral_norm (f := F') hyx
          _ ≤ ∫ t in (x0 - δ)..(x0 + δ), |F' t| := by
              have h1 : (∫ t in (x0 - δ)..(x0 + δ), |F' t|) =
                  (∫ t in (x0 - δ)..y, |F' t|) + (∫ t in y..x0, |F' t|) +
                    (∫ t in x0..(x0 + δ), |F' t|) := by
                rw [intervalIntegral.integral_add_adjacent_intervals
                    (hF'_cont.abs.intervalIntegrable _ _) (hF'_cont.abs.intervalIntegrable _ _),
                  intervalIntegral.integral_add_adjacent_intervals
                    (hF'_cont.abs.intervalIntegrable _ _) (hF'_cont.abs.intervalIntegrable _ _)]
              have ha : 0 ≤ ∫ t in (x0 - δ)..y, |F' t| :=
                intervalIntegral.integral_nonneg hy.1 (fun _ _ => abs_nonneg _)
              have hb : 0 ≤ ∫ t in x0..(x0 + δ), |F' t| :=
                intervalIntegral.integral_nonneg (by linarith) (fun _ _ => abs_nonneg _)
              linarith
      · rw [intervalIntegral.integral_symm x0 y, abs_neg]
        calc |∫ t in x0..y, F' t|
            ≤ ∫ t in x0..y, |F' t| := by
              simpa [Real.norm_eq_abs] using
                intervalIntegral.norm_integral_le_integral_norm (f := F') hxy
          _ ≤ ∫ t in (x0 - δ)..(x0 + δ), |F' t| := by
              have h1 : (∫ t in (x0 - δ)..(x0 + δ), |F' t|) =
                  (∫ t in (x0 - δ)..x0, |F' t|) + (∫ t in x0..y, |F' t|) +
                    (∫ t in y..(x0 + δ), |F' t|) := by
                rw [intervalIntegral.integral_add_adjacent_intervals
                    (hF'_cont.abs.intervalIntegrable _ _) (hF'_cont.abs.intervalIntegrable _ _),
                  intervalIntegral.integral_add_adjacent_intervals
                    (hF'_cont.abs.intervalIntegrable _ _) (hF'_cont.abs.intervalIntegrable _ _)]
              have ha : 0 ≤ ∫ t in (x0 - δ)..x0, |F' t| :=
                intervalIntegral.integral_nonneg (by linarith) (fun _ _ => abs_nonneg _)
              have hb : 0 ≤ ∫ t in y..(x0 + δ), |F' t| :=
                intervalIntegral.integral_nonneg hy.2 (fun _ _ => abs_nonneg _)
              linarith
    have hle := le_abs_self (F x0 - F y)
    rw [← hftc] at hle
    linarith
  have hmono : (∫ _y in (x0 - δ)..(x0 + δ), F x0) ≤
      ∫ y in (x0 - δ)..(x0 + δ), (F y + ∫ t in (x0 - δ)..(x0 + δ), |F' t|) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact intervalIntegrable_const
    · exact hF_int.add intervalIntegrable_const
    · exact hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hF_int intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : (x0 + δ) - (x0 - δ) = 2 * δ := by ring
  rw [hlen] at hmono
  have h2δ : 0 < 2 * δ := by linarith
  have hdiv : F x0 ≤ ((∫ y in (x0 - δ)..(x0 + δ), F y) +
      2 * δ * ∫ t in (x0 - δ)..(x0 + δ), |F' t|) / (2 * δ) := by
    rw [le_div_iff₀ h2δ]
    linarith
  calc F x0 ≤ ((∫ y in (x0 - δ)..(x0 + δ), F y) +
        2 * δ * ∫ t in (x0 - δ)..(x0 + δ), |F' t|) / (2 * δ) := hdiv
    _ = (1 / (2 * δ)) * (∫ x in (x0 - δ)..(x0 + δ), F x) +
        ∫ x in (x0 - δ)..(x0 + δ), |F' x| := by field_simp [h2δ.ne']

/-- Periodic Sobolev-Gallagher bound for a finite sum of well-spaced points modulo 1.
If every `ξ/2`-ball modulo 1 contains at most `K` points `pts i` (`i ∈ I`), then
`∑_{i ∈ I} F(pts i) ≤ K * ((2 / ξ) ∫₀¹ F + ∫₀¹ |F'|)`. -/
theorem sobolev_gallagher_periodic_sum {ι : Type*}
    {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hF'_cont : Continuous F')
    (hF_per : ∀ x, F (x + 1) = F x) (hF'_per : ∀ x, F' (x + 1) = F' x)
    (hF_nn : ∀ x, 0 ≤ F x)
    (I : Finset ι) (pts : ι → ℝ) {ξ : ℝ} (hξ_pos : 0 < ξ) (hξ_le : ξ ≤ 1 / 2)
    {K : ℕ} (hmult : ∀ γ : ℝ, (I.filter (fun i => distToInt (pts i - γ) ≤ ξ / 2)).card ≤ K) :
    ∑ i ∈ I, F (pts i) ≤
      (K : ℝ) * ((2 / ξ) * (∫ x in (0 : ℝ)..1, F x) + ∫ x in (0 : ℝ)..1, |F' x|) := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  set δ : ℝ := ξ / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 / 2 := by dsimp only [δ]; linarith
  set G : ℝ → ℝ := fun x => (2 / ξ) * F x + |F' x|
  have hG_cont : Continuous G := by
    dsimp only [G]
    exact (continuous_const.mul hF_cont).add hF'_cont.abs
  have hG_nn : ∀ x, 0 ≤ G x := by
    intro x; dsimp only [G]
    exact add_nonneg (mul_nonneg (by positivity) (hF_nn x)) (abs_nonneg _)
  have hG_per : Function.Periodic G 1 := by
    intro x; dsimp only [G]; rw [hF_per x, hF'_per x]
  -- Indicator function for the δ-ball around pts i modulo 1
  let ind : ι → ℝ → ℝ := fun i x => if distToInt (x - pts i) ≤ δ then 1 else 0
  have hind_meas : ∀ i, Measurable (ind i) := by
    intro i
    dsimp only [ind]
    have hdist_cont : Continuous distToInt := by
      rw [continuous_iff_continuousAt]
      intro x
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, ?_⟩
      intro y hy
      rw [Real.dist_eq] at hy ⊢
      have h1 : distToInt y ≤ distToInt x + distToInt (y - x) := by
        have hy_eq : y = x + (y - x) := by ring
        conv_lhs => rw [hy_eq]
        exact distToInt_add_le x (y - x)
      have h2 : distToInt x ≤ distToInt y + distToInt (x - y) := by
        have hx_eq : x = y + (x - y) := by ring
        conv_lhs => rw [hx_eq]
        exact distToInt_add_le y (x - y)
      have h3 : distToInt (y - x) ≤ |y - x| := distToInt_le_abs _
      have h4 : distToInt (x - y) ≤ |y - x| := by
        rw [← abs_neg, neg_sub]; exact distToInt_le_abs _
      rw [abs_lt]; constructor <;> linarith
    have hcont_d : Measurable (fun x : ℝ => distToInt (x - pts i)) :=
      (hdist_cont.comp (continuous_id.sub continuous_const)).measurable
    exact Measurable.ite (measurableSet_le hcont_d measurable_const) measurable_const measurable_const
  have hGind_int : ∀ i a b, IntervalIntegrable (fun x => G x * ind i x) volume a b := by
    intro i a b
    have hbound : ∀ x, ‖G x * ind i x‖ ≤ ‖G x‖ := by
      intro x
      dsimp only [ind]
      by_cases h : distToInt (x - pts i) ≤ δ <;> simp [h]
    exact (hG_cont.intervalIntegrable a b).mono_fun
      (hG_cont.measurable.mul (hind_meas i)).aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  -- For each i, F(pts i) ≤ ∫_{0..1} G(x) * ind i x dx
  have hterm : ∀ i ∈ I, F (pts i) ≤ ∫ x in (0 : ℝ)..1, G x * ind i x := by
    intro i _
    have h1 := sobolev_gallagher_single hF hF'_cont (pts i) hδ_pos
    have h2δ : 1 / (2 * δ) = 2 / ξ := by dsimp only [δ]; field_simp [hξ_pos.ne']; ring
    rw [h2δ] at h1
    have hG_eq : (2 / ξ) * (∫ x in (pts i - δ)..(pts i + δ), F x) +
        (∫ x in (pts i - δ)..(pts i + δ), |F' x|) =
        ∫ x in (pts i - δ)..(pts i + δ), G x := by
      dsimp only [G]
      rw [intervalIntegral.integral_add
          ((hF_cont.intervalIntegrable _ _).const_mul (2 / ξ))
          (hF'_cont.abs.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    rw [hG_eq] at h1
    have hmid : (∫ x in (pts i - δ)..(pts i + δ), G x) =
        ∫ x in (pts i - δ)..(pts i + δ), G x * ind i x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have habs : |x - pts i| ≤ δ := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have hdist : distToInt (x - pts i) ≤ δ := (distToInt_le_abs _).trans habs
      dsimp only [ind]
      simp [hdist]
    have hwide : (∫ x in (pts i - δ)..(pts i + δ), G x * ind i x) ≤
        ∫ x in (pts i - 1 / 2)..(pts i + 1 / 2), G x * ind i x := by
      have hsplit : (∫ x in (pts i - 1 / 2)..(pts i + 1 / 2), G x * ind i x) =
          (∫ x in (pts i - 1 / 2)..(pts i - δ), G x * ind i x) +
          (∫ x in (pts i - δ)..(pts i + δ), G x * ind i x) +
          (∫ x in (pts i + δ)..(pts i + 1 / 2), G x * ind i x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hGind_int i _ _) (hGind_int i _ _),
          intervalIntegral.integral_add_adjacent_intervals (hGind_int i _ _) (hGind_int i _ _)]
      have hnn_gi : ∀ x, 0 ≤ G x * ind i x := by
        intro x; apply mul_nonneg (hG_nn x)
        dsimp only [ind]; split_ifs <;> norm_num
      have ha : 0 ≤ ∫ x in (pts i - 1 / 2)..(pts i - δ), G x * ind i x :=
        intervalIntegral.integral_nonneg (by linarith) (fun x _ => hnn_gi x)
      have hb : 0 ≤ ∫ x in (pts i + δ)..(pts i + 1 / 2), G x * ind i x :=
        intervalIntegral.integral_nonneg (by linarith) (fun x _ => hnn_gi x)
      linarith
    have hper_gi : Function.Periodic (fun x => G x * ind i x) 1 := by
      intro x
      have h1' : G (x + 1) = G x := hG_per x
      have h2' : ind i (x + 1) = ind i x := by
        dsimp only [ind]
        have : x + 1 - pts i = (x - pts i) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [this, distToInt_add_int]
      dsimp only
      rw [h1', h2']
    have hshift : (∫ x in (pts i - 1 / 2)..(pts i + 1 / 2), G x * ind i x) =
        ∫ x in (0 : ℝ)..1, G x * ind i x := by
      have h := hper_gi.intervalIntegral_add_eq (pts i - 1 / 2) 0
      have heq1 : pts i - 1 / 2 + 1 = pts i + 1 / 2 := by ring
      have heq2 : (0 : ℝ) + 1 = 1 := by ring
      rwa [heq1, heq2] at h
    linarith
  -- Sum over i ∈ I
  have hsum_le : ∑ i ∈ I, F (pts i) ≤ ∫ x in (0 : ℝ)..1, ∑ i ∈ I, G x * ind i x := by
    calc ∑ i ∈ I, F (pts i)
        ≤ ∑ i ∈ I, ∫ x in (0 : ℝ)..1, G x * ind i x := Finset.sum_le_sum hterm
      _ = ∫ x in (0 : ℝ)..1, ∑ i ∈ I, G x * ind i x :=
          (intervalIntegral_finset_sum I (fun i x => G x * ind i x)
            (fun i _ => hGind_int i 0 1)).symm
  have hpt_sum : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∑ i ∈ I, G x * ind i x) ≤ (K : ℝ) * G x := by
    intro x _
    rw [← Finset.mul_sum]
    have hind_sum : (∑ i ∈ I, ind i x) ≤ (K : ℝ) := by
      have hle_filter : (∑ i ∈ I, ind i x) ≤
          ((I.filter (fun i => distToInt (pts i - x) ≤ ξ / 2)).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro i _
        dsimp only [ind]
        split_ifs with h1 h2
        · simp
        · exfalso; apply h2
          have hneg : distToInt (pts i - x) = distToInt (x - pts i) := by
            rw [← distToInt_neg, neg_sub]
          rw [hneg]
          dsimp only [δ] at h1
          linarith
        · simp
        · simp
      exact hle_filter.trans (by exact_mod_cast hmult x)
    calc G x * (∑ i ∈ I, ind i x) ≤ G x * (K : ℝ) := mul_le_mul_of_nonneg_left hind_sum (hG_nn x)
      _ = (K : ℝ) * G x := mul_comm _ _
  have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ I, G x * ind i x) volume 0 1 := by
    have hfun : (fun x => ∑ i ∈ I, G x * ind i x) = ∑ i ∈ I, (fun x => G x * ind i x) := by
      ext x; simp
    rw [hfun]
    exact IntervalIntegrable.sum I (fun i _ => hGind_int i 0 1)
  have hint_le : (∫ x in (0 : ℝ)..1, ∑ i ∈ I, G x * ind i x) ≤
      ∫ x in (0 : ℝ)..1, (K : ℝ) * G x :=
    intervalIntegral.integral_mono_on (by norm_num) hsum_int
      ((continuous_const.mul hG_cont).intervalIntegrable 0 1) hpt_sum
  have hG_int : (∫ x in (0 : ℝ)..1, (K : ℝ) * G x) =
      (K : ℝ) * ((2 / ξ) * (∫ x in (0 : ℝ)..1, F x) + ∫ x in (0 : ℝ)..1, |F' x|) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    dsimp only [G]
    rw [intervalIntegral.integral_add
        ((hF_cont.intervalIntegrable 0 1).const_mul (2 / ξ))
        (hF'_cont.abs.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul]
  linarith

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Weighted smooth Weyl sum moment bound: for any `S ⊆ smoothSet X R` and weights
`c : ℕ → ℂ` with `‖c n‖ ≤ 1` on `S`, the `2u`-th moment is bounded by `smoothMeanValue k u X R`. -/
theorem weighted_smoothMeanValue_le (k u X R : ℕ) (S : Finset ℕ) (hS : S ⊆ smoothSet X R)
    (c : ℕ → ℂ) (hc : ∀ n ∈ S, ‖c n‖ ≤ 1) :
    (∫ β in (0 : ℝ)..1, ‖∑ n ∈ S, c n * eAdd (β * ((n ^ k : ℕ) : ℝ))‖ ^ (2 * u)) ≤
      smoothMeanValue k u X R := by
  -- Express any weighted 2u-th moment via Parseval orthogonality as a sum over pairs of u-tuples
  have hparseval : ∀ (T : Finset ℕ) (w : ℕ → ℂ),
      Complex.ofReal (∫ β in (0 : ℝ)..1, ‖∑ n ∈ T, w n * eAdd (β * ((n ^ k : ℕ) : ℝ))‖ ^ (2 * u)) =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin u => T),
          ∑ y ∈ Fintype.piFinset (fun _ : Fin u => T),
            if (∑ i : Fin u, (x i) ^ k) = (∑ i : Fin u, (y i) ^ k) then
              (∏ i : Fin u, w (x i)) * starRingEnd ℂ (∏ i : Fin u, w (y i))
            else 0 := by
    intro T w
    let g : ℝ → ℂ := fun β => ∑ n ∈ T, w n * eAdd (β * ((n ^ k : ℕ) : ℝ))
    have hnorm_eq : ∀ β : ℝ, (‖g β‖ ^ (2 * u) : ℂ) = (g β) ^ u * starRingEnd ℂ ((g β) ^ u) := by
      intro β
      have h1 : (‖g β‖ ^ 2 : ℂ) = g β * starRingEnd ℂ (g β) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      calc (‖g β‖ ^ (2 * u) : ℂ) = ((‖g β‖ ^ 2) ^ u : ℂ) := by rw [pow_mul]
        _ = (g β * starRingEnd ℂ (g β)) ^ u := by rw [← h1]
        _ = (g β) ^ u * starRingEnd ℂ ((g β) ^ u) := by rw [mul_pow, map_pow]
    have hpow_expand : ∀ β : ℝ, (g β) ^ u =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin u => T),
          (∏ i : Fin u, w (x i)) * eAdd (β * (((∑ i : Fin u, (x i) ^ k : ℕ) : ℝ))) := by
      intro β
      have hprod : (g β) ^ u =
          ∏ _i : Fin u, ∑ n ∈ T, w n * eAdd (β * ((n ^ k : ℕ) : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, Finset.prod_univ_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.prod_mul_distrib]
      congr 1
      have heAdd_prod : ∀ (s : Finset (Fin u)) (f : Fin u → ℝ),
          (∏ i ∈ s, eAdd (f i)) = eAdd (∑ i ∈ s, f i) := by
        intro s f
        induction s using Finset.induction with
        | empty => simp [eAdd_zero]
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, eAdd_add, ih]
      rw [heAdd_prod]
      congr 1
      rw [Nat.cast_sum, Finset.mul_sum]
    have hprod_expand : ∀ β : ℝ, (‖g β‖ ^ (2 * u) : ℂ) =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin u => T),
          ∑ y ∈ Fintype.piFinset (fun _ : Fin u => T),
            (∏ i : Fin u, w (x i)) * starRingEnd ℂ (∏ i : Fin u, w (y i)) *
              eAdd (β * ((((∑ i : Fin u, (x i) ^ k : ℕ) : ℤ) - ((∑ i : Fin u, (y i) ^ k : ℕ) : ℤ) : ℤ) : ℝ)) := by
      intro β
      rw [hnorm_eq, hpow_expand β, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [map_mul]
      have hconj : starRingEnd ℂ (eAdd (β * ((∑ i : Fin u, (y i) ^ k : ℕ) : ℝ))) =
          eAdd (-(β * ((∑ i : Fin u, (y i) ^ k : ℕ) : ℝ))) := (eAdd_neg _).symm
      rw [hconj]
      have hmul : eAdd (β * ((∑ i : Fin u, (x i) ^ k : ℕ) : ℝ)) *
          eAdd (-(β * ((∑ i : Fin u, (y i) ^ k : ℕ) : ℝ))) =
          eAdd (β * ((((∑ i : Fin u, (x i) ^ k : ℕ) : ℤ) - ((∑ i : Fin u, (y i) ^ k : ℕ) : ℤ) : ℤ) : ℝ)) := by
        rw [← eAdd_add]; congr 1; push_cast; ring
      calc (∏ i : Fin u, w (x i)) * eAdd (β * ((∑ i : Fin u, (x i) ^ k : ℕ) : ℝ)) *
            (starRingEnd ℂ (∏ i : Fin u, w (y i)) *
              eAdd (-(β * ((∑ i : Fin u, (y i) ^ k : ℕ) : ℝ))))
          = (∏ i : Fin u, w (x i)) * starRingEnd ℂ (∏ i : Fin u, w (y i)) *
              (eAdd (β * ((∑ i : Fin u, (x i) ^ k : ℕ) : ℝ)) *
                eAdd (-(β * ((∑ i : Fin u, (y i) ^ k : ℕ) : ℝ)))) := by ring
        _ = _ := by rw [hmul]
    have hcomp : Complex.ofReal (∫ β in (0 : ℝ)..1, ‖g β‖ ^ (2 * u)) =
        ∫ β in (0 : ℝ)..1, (‖g β‖ ^ (2 * u) : ℂ) := by
      have hg_cont : Continuous (fun β : ℝ => ‖g β‖ ^ (2 * u)) := by
        have h1 : Continuous g :=
          continuous_sum_finset _ _ (fun n _ => continuous_const.mul (continuous_eAdd_mul _))
        exact (h1.norm).pow (2 * u)
      simpa [Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 1)).symm
    change Complex.ofReal (∫ β in (0 : ℝ)..1, ‖g β‖ ^ (2 * u)) = _
    rw [hcomp]
    simp_rw [hprod_expand]
    rw [intervalIntegral_finset_sum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [intervalIntegral_finset_sum]
      · apply Finset.sum_congr rfl
        intro y _
        rw [intervalIntegral.integral_const_mul, integral_eAdd_int]
        have hiff : (((∑ i : Fin u, (x i) ^ k : ℕ) : ℤ) - ((∑ i : Fin u, (y i) ^ k : ℕ) : ℤ) = 0) ↔
            (∑ i : Fin u, (x i) ^ k) = (∑ i : Fin u, (y i) ^ k) := by omega
        by_cases h : (∑ i : Fin u, (x i) ^ k) = (∑ i : Fin u, (y i) ^ k)
        · have heq0 : (((∑ i : Fin u, (x i) ^ k : ℕ) : ℤ) - ((∑ i : Fin u, (y i) ^ k : ℕ) : ℤ)) = 0 :=
            hiff.mpr h
          rw [ite_eq_left_iff.mpr (fun hn => (hn heq0).elim),
            ite_eq_left_iff.mpr (fun hn => (hn h).elim), mul_one]
        · have hne0 : (((∑ i : Fin u, (x i) ^ k : ℕ) : ℤ) - ((∑ i : Fin u, (y i) ^ k : ℕ) : ℤ)) ≠ 0 :=
            fun h' => h (hiff.mp h')
          rw [ite_eq_right_iff.mpr (fun h' => (hne0 h').elim),
            ite_eq_right_iff.mpr (fun h' => (h h').elim), mul_zero]
      · intro y _
        exact (continuous_const.mul (continuous_eAdd_mul _)).intervalIntegrable 0 1
    · intro x _
      have hcont_x : Continuous (fun β : ℝ => ∑ y ∈ Fintype.piFinset (fun _ : Fin u => T),
          (∏ i : Fin u, w (x i)) * starRingEnd ℂ (∏ i : Fin u, w (y i)) *
            eAdd (β * ((((∑ i : Fin u, (x i) ^ k : ℕ) : ℤ) - ((∑ i : Fin u, (y i) ^ k : ℕ) : ℤ) : ℤ) : ℝ))) :=
        continuous_sum_finset _ _ (fun y _ => continuous_const.mul (continuous_eAdd_mul _))
      exact hcont_x.intervalIntegrable 0 1
  -- Apply hparseval to (S, c) and to (smoothSet X R, 1)
  have hL := congrArg Complex.re (hparseval S c)
  have hR := congrArg Complex.re (hparseval (smoothSet X R) (fun _ => 1))
  rw [Complex.ofReal_re] at hL hR
  have hR_eq : smoothMeanValue k u X R =
      ∫ β in (0 : ℝ)..1, ‖∑ n ∈ smoothSet X R, (1 : ℂ) * eAdd (β * ((n ^ k : ℕ) : ℝ))‖ ^ (2 * u) := by
    unfold smoothMeanValue smoothWeylSum
    congr 1; ext β; congr 2; apply Finset.sum_congr rfl; intro n _; rw [one_mul]
  rw [hL, hR_eq, hR]
  simp only [Complex.re_sum]
  have hsub_pi : Fintype.piFinset (fun _ : Fin u => S) ⊆
      Fintype.piFinset (fun _ : Fin u => smoothSet X R) := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    exact fun i => hS (hx i)
  have hterm_le : ∀ x ∈ Fintype.piFinset (fun _ : Fin u => S),
      (∑ y ∈ Fintype.piFinset (fun _ : Fin u => S),
        (if (∑ i : Fin u, (x i) ^ k) = (∑ i : Fin u, (y i) ^ k) then
          (∏ i : Fin u, c (x i)) * starRingEnd ℂ (∏ i : Fin u, c (y i)) else 0).re) ≤
      (∑ y ∈ Fintype.piFinset (fun _ : Fin u => smoothSet X R),
        (if (∑ i : Fin u, (x i) ^ k) = (∑ i : Fin u, (y i) ^ k) then
          (∏ _i : Fin u, (1 : ℂ)) * starRingEnd ℂ (∏ _i : Fin u, (1 : ℂ)) else 0).re) := by
    intro x hx
    have hx' : ∀ i : Fin u, x i ∈ S := (Fintype.mem_piFinset.mp hx)
    have h1 : (∑ y ∈ Fintype.piFinset (fun _ : Fin u => S),
        (if (∑ i : Fin u, (x i) ^ k) = (∑ i : Fin u, (y i) ^ k) then
          (∏ i : Fin u, c (x i)) * starRingEnd ℂ (∏ i : Fin u, c (y i)) else 0).re) ≤
        ∑ y ∈ Fintype.piFinset (fun _ : Fin u => S),
        (if (∑ i : Fin u, (x i) ^ k) = (∑ i : Fin u, (y i) ^ k) then
          (∏ _i : Fin u, (1 : ℂ)) * starRingEnd ℂ (∏ _i : Fin u, (1 : ℂ)) else 0).re := by
      apply Finset.sum_le_sum
      intro y hy
      have hy' : ∀ i : Fin u, y i ∈ S := (Fintype.mem_piFinset.mp hy)
      split_ifs
      · simp only [Finset.prod_const_one, map_one, mul_one, Complex.one_re]
        calc ((∏ i : Fin u, c (x i)) * starRingEnd ℂ (∏ i : Fin u, c (y i))).re
            ≤ ‖(∏ i : Fin u, c (x i)) * starRingEnd ℂ (∏ i : Fin u, c (y i))‖ :=
              Complex.re_le_norm _
          _ = ‖∏ i : Fin u, c (x i)‖ * ‖∏ i : Fin u, c (y i)‖ := by
              rw [norm_mul, Complex.norm_conj]
          _ ≤ 1 * 1 := by
              have hprod_le : ∀ (f : Fin u → ℂ), (∀ i, ‖f i‖ ≤ 1) → ‖∏ i : Fin u, f i‖ ≤ 1 := by
                intro f hf
                rw [norm_prod]
                have h : ∀ s : Finset (Fin u), ∏ i ∈ s, ‖f i‖ ≤ 1 := by
                  intro s
                  induction s using Finset.induction with
                  | empty => simp
                  | insert a t ha ih =>
                    rw [Finset.prod_insert ha]
                    calc ‖f a‖ * ∏ i ∈ t, ‖f i‖
                        ≤ 1 * 1 := mul_le_mul (hf a) ih
                          (Finset.prod_nonneg (fun i _ => norm_nonneg _)) (by norm_num)
                      _ = 1 := one_mul 1
                exact h Finset.univ
              exact mul_le_mul (hprod_le (fun i => c (x i)) (fun i => hc (x i) (hx' i)))
                (hprod_le (fun i => c (y i)) (fun i => hc (y i) (hy' i)))
                (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      · simp
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_pi (fun y _ _ => by
      split_ifs <;> simp))
  exact (Finset.sum_le_sum hterm_le).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_pi
    (fun x _ _ => Finset.sum_nonneg (fun y _ => by split_ifs <;> simp)))

/-- Discrete-to-integral moment bound for a weighted smooth Weyl sum over well-spaced
frequencies modulo 1. Combines `sobolev_gallagher_periodic_sum` and
`weighted_smoothMeanValue_le` via the elementary pointwise inequality
`a^(2u - 1) * b ≤ a^(2u) + b^(2u)`. -/
theorem discrete_sum_weightedSmooth_le {ι : Type*}
    (k u X R : ℕ) (hu : 1 ≤ u) (hX : 1 ≤ X)
    (S : Finset ℕ) (hS : S ⊆ smoothSet X R)
    (c : ℕ → ℂ) (hc : ∀ n ∈ S, ‖c n‖ ≤ 1)
    (I : Finset ι) (pts : ι → ℝ) {ξ : ℝ} (hξ_pos : 0 < ξ) (hξ_le : ξ ≤ 1 / 2)
    {K : ℕ} (hmult : ∀ γ : ℝ, (I.filter (fun i => distToInt (pts i - γ) ≤ ξ / 2)).card ≤ K) :
    ∑ i ∈ I, ‖∑ n ∈ S, c n * eAdd (pts i * ((n ^ k : ℕ) : ℝ))‖ ^ (2 * u) ≤
      (K : ℝ) * (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R := by
  let h : ℝ → ℂ := fun β => ∑ n ∈ S, c n * eAdd (β * ((n ^ k : ℕ) : ℝ))
  let h' : ℝ → ℂ := fun β => ∑ n ∈ S, c n * (((2 * Real.pi * ((n ^ k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
    eAdd (β * ((n ^ k : ℕ) : ℝ))
  have hh_deriv : ∀ β : ℝ, HasDerivAt h (h' β) β := by
    intro β
    dsimp only [h, h']
    have hterm : ∀ n ∈ S, HasDerivAt (fun t : ℝ => c n * eAdd (t * ((n ^ k : ℕ) : ℝ)))
        (c n * (((2 * Real.pi * ((n ^ k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          eAdd (β * ((n ^ k : ℕ) : ℝ))) β := by
      intro n _
      have hexp : ∀ t : ℝ, eAdd (t * ((n ^ k : ℕ) : ℝ)) =
          Complex.exp ((((2 * Real.pi * ((n ^ k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
        intro t; unfold eAdd; congr 1; push_cast; ring
      simp_rw [hexp]
      have h1 : HasDerivAt (fun t : ℝ =>
          (((2 * Real.pi * ((n ^ k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ))
          ((((2 * Real.pi * ((n ^ k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * 1) β :=
        (Complex.ofRealCLM.hasDerivAt).const_mul _
      rw [mul_one] at h1
      have h2 := h1.cexp
      have h3 := h2.const_mul (c n)
      convert h3 using 1; ring
    convert HasDerivAt.sum hterm using 1
    ext t; simp [Finset.sum_apply]
  have hh'_cont : Continuous h' :=
    continuous_sum_finset _ _ (fun n _ => continuous_const.mul (continuous_eAdd_mul _))
  have hh_cont : Continuous h :=
    continuous_sum_finset _ _ (fun n _ => continuous_const.mul (continuous_eAdd_mul _))
  let F : ℝ → ℝ := fun β => ‖h β‖ ^ (2 * u)
  let F' : ℝ → ℝ := fun β => (u : ℝ) * ((h β).re ^ 2 + (h β).im ^ 2) ^ (u - 1) *
    (2 * (h β).re * (h' β).re + 2 * (h β).im * (h' β).im)
  have hF_eq : ∀ β : ℝ, F β = ((h β).re ^ 2 + (h β).im ^ 2) ^ u := by
    intro β
    dsimp only [F]
    have h1 : ‖h β‖ ^ 2 = (h β).re ^ 2 + (h β).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [pow_mul, h1]
  have hF_deriv : ∀ β : ℝ, HasDerivAt F (F' β) β := by
    intro β
    have hre : HasDerivAt (fun t => (h t).re) (h' β).re β :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt β (hh_deriv β)
    have him : HasDerivAt (fun t => (h t).im) (h' β).im β :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt β (hh_deriv β)
    have hsq : HasDerivAt (fun t => (h t).re ^ 2 + (h t).im ^ 2)
        (2 * (h β).re * (h' β).re + 2 * (h β).im * (h' β).im) β := by
      have h1 := hre.pow 2
      have h2 := him.pow 2
      have h3 := h1.add h2
      convert h3 using 1; ring
    have hpow := hsq.pow u
    have hfun : F = fun t => ((h t).re ^ 2 + (h t).im ^ 2) ^ u := funext hF_eq
    rw [hfun]
    exact hpow
  have hF'_cont : Continuous F' := by
    dsimp only [F']
    have hre : Continuous (fun β => (h β).re) := Complex.continuous_re.comp hh_cont
    have him : Continuous (fun β => (h β).im) := Complex.continuous_im.comp hh_cont
    have hre' : Continuous (fun β => (h' β).re) := Complex.continuous_re.comp hh'_cont
    have him' : Continuous (fun β => (h' β).im) := Complex.continuous_im.comp hh'_cont
    fun_prop
  have hper_h : ∀ β, h (β + 1) = h β := by
    intro β
    dsimp only [h]
    apply Finset.sum_congr rfl
    intro n _
    have : (β + 1) * ((n ^ k : ℕ) : ℝ) = β * ((n ^ k : ℕ) : ℝ) + ((n ^ k : ℤ) : ℝ) := by
      push_cast; ring
    rw [this, eAdd_add_int]
  have hper_h' : ∀ β, h' (β + 1) = h' β := by
    intro β
    dsimp only [h']
    apply Finset.sum_congr rfl
    intro n _
    have : (β + 1) * ((n ^ k : ℕ) : ℝ) = β * ((n ^ k : ℕ) : ℝ) + ((n ^ k : ℤ) : ℝ) := by
      push_cast; ring
    rw [this, eAdd_add_int]
  have hF_per : ∀ β, F (β + 1) = F β := fun β => by dsimp only [F]; rw [hper_h β]
  have hF'_per : ∀ β, F' (β + 1) = F' β := fun β => by dsimp only [F']; rw [hper_h β, hper_h' β]
  have hF_nn : ∀ β, 0 ≤ F β := fun β => by dsimp only [F]; positivity
  -- Apply periodic Sobolev-Gallagher
  have hsg := sobolev_gallagher_periodic_sum hF_deriv hF'_cont hF_per hF'_per hF_nn
    I pts hξ_pos hξ_le hmult
  -- Bound ∫₀¹ F(β) dβ ≤ smoothMeanValue k u X R
  have hint_F : (∫ β in (0 : ℝ)..1, F β) ≤ smoothMeanValue k u X R :=
    weighted_smoothMeanValue_le k u X R S hS c hc
  -- Bound ∫₀¹ |F'(β)| dβ ≤ 8 * π * u * X^k * smoothMeanValue k u X R
  set L : ℝ := 2 * Real.pi * (X : ℝ) ^ k
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hF'_pt : ∀ β : ℝ, |F' β| ≤
      2 * (u : ℝ) * L * (‖h β‖ ^ (2 * u) + (‖h' β‖ / L) ^ (2 * u)) := by
    intro β
    have hnorm_sq : (h β).re ^ 2 + (h β).im ^ 2 = ‖h β‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hcs : |2 * (h β).re * (h' β).re + 2 * (h β).im * (h' β).im| ≤
        2 * ‖h β‖ * ‖h' β‖ := by
      have hsq_le : (2 * (h β).re * (h' β).re + 2 * (h β).im * (h' β).im) ^ 2 ≤
          (2 * ‖h β‖ * ‖h' β‖) ^ 2 := by
        have h1 : ‖h β‖ ^ 2 = (h β).re ^ 2 + (h β).im ^ 2 := hnorm_sq.symm
        have h2 : ‖h' β‖ ^ 2 = (h' β).re ^ 2 + (h' β).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have h3 : (2 * ‖h β‖ * ‖h' β‖) ^ 2 = 4 * ‖h β‖ ^ 2 * ‖h' β‖ ^ 2 := by ring
        rw [h3, h1, h2]
        nlinarith [sq_nonneg ((h β).re * (h' β).im - (h β).im * (h' β).re)]
      exact abs_le_of_sq_le_sq hsq_le (by positivity)
    have hF'_le : |F' β| ≤ 2 * (u : ℝ) * ‖h β‖ ^ (2 * u - 1) * ‖h' β‖ := by
      dsimp only [F']
      rw [hnorm_sq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg u),
        abs_of_nonneg (by positivity : 0 ≤ (‖h β‖ ^ 2) ^ (u - 1))]
      have hpow : (‖h β‖ ^ 2) ^ (u - 1) * ‖h β‖ = ‖h β‖ ^ (2 * u - 1) := by
        rw [← pow_mul, ← pow_succ]
        congr 1; omega
      calc (u : ℝ) * (‖h β‖ ^ 2) ^ (u - 1) *
            |2 * (h β).re * (h' β).re + 2 * (h β).im * (h' β).im|
          ≤ (u : ℝ) * (‖h β‖ ^ 2) ^ (u - 1) * (2 * ‖h β‖ * ‖h' β‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 2 * (u : ℝ) * ((‖h β‖ ^ 2) ^ (u - 1) * ‖h β‖) * ‖h' β‖ := by ring
        _ = 2 * (u : ℝ) * ‖h β‖ ^ (2 * u - 1) * ‖h' β‖ := by rw [hpow]
    -- Elementary bound a^(2u - 1) * b ≤ a^(2u) + b^(2u)
    have hyoung : ‖h β‖ ^ (2 * u - 1) * (‖h' β‖ / L) ≤ ‖h β‖ ^ (2 * u) + (‖h' β‖ / L) ^ (2 * u) := by
      have ha : 0 ≤ ‖h β‖ := norm_nonneg _
      have hb : 0 ≤ ‖h' β‖ / L := div_nonneg (norm_nonneg _) hL_pos.le
      have h2u : 2 * u - 1 + 1 = 2 * u := by omega
      rcases le_total ‖h β‖ (‖h' β‖ / L) with hab | hba
      · calc ‖h β‖ ^ (2 * u - 1) * (‖h' β‖ / L)
            ≤ (‖h' β‖ / L) ^ (2 * u - 1) * (‖h' β‖ / L) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) hb
          _ = (‖h' β‖ / L) ^ (2 * u) := by rw [← pow_succ, h2u]
          _ ≤ ‖h β‖ ^ (2 * u) + (‖h' β‖ / L) ^ (2 * u) := le_add_of_nonneg_left (by positivity)
      · calc ‖h β‖ ^ (2 * u - 1) * (‖h' β‖ / L)
            ≤ ‖h β‖ ^ (2 * u - 1) * ‖h β‖ :=
              mul_le_mul_of_nonneg_left hba (by positivity)
          _ = ‖h β‖ ^ (2 * u) := by rw [← pow_succ, h2u]
          _ ≤ ‖h β‖ ^ (2 * u) + (‖h' β‖ / L) ^ (2 * u) := le_add_of_nonneg_right (by positivity)
    calc |F' β| ≤ 2 * (u : ℝ) * ‖h β‖ ^ (2 * u - 1) * ‖h' β‖ := hF'_le
      _ = 2 * (u : ℝ) * L * (‖h β‖ ^ (2 * u - 1) * (‖h' β‖ / L)) := by
          field_simp [hL_pos.ne']
      _ ≤ 2 * (u : ℝ) * L * (‖h β‖ ^ (2 * u) + (‖h' β‖ / L) ^ (2 * u)) :=
          mul_le_mul_of_nonneg_left hyoung (by positivity)
  -- Express h'(β) / L as a weighted smooth Weyl sum with coefficients of norm ≤ 1
  let c' : ℕ → ℂ := fun n => c n * ((((n : ℝ) / (X : ℝ)) ^ k : ℝ) : ℂ) * Complex.I
  have hc'_le : ∀ n ∈ S, ‖c' n‖ ≤ 1 := by
    intro n hn
    have hn_le : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS hn)).1).2
    have hratio : (n : ℝ) / (X : ℝ) ≤ 1 := (div_le_one hX_pos).mpr (by exact_mod_cast hn_le)
    have hratio_nn : 0 ≤ (n : ℝ) / (X : ℝ) := div_nonneg (Nat.cast_nonneg _) hX_pos.le
    dsimp only [c']
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hratio_nn k)]
    calc ‖c n‖ * ((n : ℝ) / (X : ℝ)) ^ k
        ≤ 1 * 1 := mul_le_mul (hc n hn) (pow_le_one₀ hratio_nn hratio) (pow_nonneg hratio_nn k) (by norm_num)
      _ = 1 := one_mul 1
  have hh'_div : ∀ β : ℝ, ‖h' β‖ / L = ‖∑ n ∈ S, c' n * eAdd (β * ((n ^ k : ℕ) : ℝ))‖ := by
    intro β
    have hsum_eq : ∑ n ∈ S, c' n * eAdd (β * ((n ^ k : ℕ) : ℝ)) = ((L : ℂ)⁻¹) * h' β := by
      dsimp only [h', c']
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      have hcast : ((((n : ℝ) / (X : ℝ)) ^ k : ℝ) : ℂ) =
          (L : ℂ)⁻¹ * (((2 * Real.pi * ((n ^ k : ℕ) : ℝ) : ℝ) : ℂ)) := by
        dsimp only [L]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
        push_cast
        rw [div_pow]
        field_simp [hpi, hXc]
      rw [hcast]; ring
    rw [hsum_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
    ring
  have hint_h' : (∫ β in (0 : ℝ)..1, (‖h' β‖ / L) ^ (2 * u)) ≤ smoothMeanValue k u X R := by
    simp_rw [hh'_div]
    exact weighted_smoothMeanValue_le k u X R S hS c' hc'_le
  have hint_F' : (∫ β in (0 : ℝ)..1, |F' β|) ≤
      8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k * smoothMeanValue k u X R := by
    have hcont_rhs : Continuous (fun β : ℝ =>
        2 * (u : ℝ) * L * (‖h β‖ ^ (2 * u) + (‖h' β‖ / L) ^ (2 * u))) := by
      have h1 : Continuous (fun β => ‖h β‖ ^ (2 * u)) := hh_cont.norm.pow (2 * u)
      have h2 : Continuous (fun β => (‖h' β‖ / L) ^ (2 * u)) :=
        (hh'_cont.norm.div_const L).pow (2 * u)
      exact continuous_const.mul (h1.add h2)
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hF'_cont.abs.intervalIntegrable (μ := volume) 0 1)
      (hcont_rhs.intervalIntegrable (μ := volume) 0 1)
      (fun β _ => hF'_pt β)
    have h1_int : IntervalIntegrable (fun β : ℝ => ‖h β‖ ^ (2 * u)) volume 0 1 :=
      (hh_cont.norm.pow (2 * u)).intervalIntegrable 0 1
    have h2_int : IntervalIntegrable (fun β : ℝ => (‖h' β‖ / L) ^ (2 * u)) volume 0 1 :=
      ((hh'_cont.norm.div_const L).pow (2 * u)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1_int h2_int] at hmono
    have hsum2 : (∫ β in (0 : ℝ)..1, ‖h β‖ ^ (2 * u)) +
        (∫ β in (0 : ℝ)..1, (‖h' β‖ / L) ^ (2 * u)) ≤ 2 * smoothMeanValue k u X R := by
      linarith
    calc (∫ β in (0 : ℝ)..1, |F' β|)
        ≤ 2 * (u : ℝ) * L * ((∫ β in (0 : ℝ)..1, ‖h β‖ ^ (2 * u)) +
            (∫ β in (0 : ℝ)..1, (‖h' β‖ / L) ^ (2 * u))) := hmono
      _ ≤ 2 * (u : ℝ) * L * (2 * smoothMeanValue k u X R) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k * smoothMeanValue k u X R := by
          dsimp only [L]; ring
  calc ∑ i ∈ I, ‖∑ n ∈ S, c n * eAdd (pts i * ((n ^ k : ℕ) : ℝ))‖ ^ (2 * u)
      = ∑ i ∈ I, F (pts i) := rfl
    _ ≤ (K : ℝ) * ((2 / ξ) * (∫ x in (0 : ℝ)..1, F x) + ∫ x in (0 : ℝ)..1, |F' x|) := hsg
    _ ≤ (K : ℝ) * ((2 / ξ) * smoothMeanValue k u X R +
          8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k * smoothMeanValue k u X R) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
        exact add_le_add (mul_le_mul_of_nonneg_left hint_F (by positivity)) hint_F'
    _ = (K : ℝ) * (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R := by
        ring

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
