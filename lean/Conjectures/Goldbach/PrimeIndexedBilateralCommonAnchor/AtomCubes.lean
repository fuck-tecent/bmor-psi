import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.AtomBase
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Forms
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.U3Phase
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.WingReduction
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Transfer

open Finset

namespace BilateralAnchor

private theorem cube8_vertex_prod {L : ℕ} [NeZero L] (f : ZMod L → ℝ) :
    cube8 f = ∑ v : PairCube L, ∏ i : Vertex, f (zAt i v) := by
  unfold cube8
  conv_rhs =>
    rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  rw [sq, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [derivStep, Fintype.prod_prod_type, Fintype.prod_bool, zAt, quadForm,
    Bool.false_eq_true, ite_true, ite_false, add_zero]
  rw [add_right_comm x k h, add_right_comm y k h]
  ring

private theorem cube8_band_slab {H L : ℕ} [NeZero L] (f : ℕ → ℝ) :
    cube8 (onBand H L f) = ∑ v ∈ slab H (2*H) L, ∏ i : Vertex, f (zAt i v).val := by
  rw [cube8_vertex_prod, slab, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split
  next h =>
    exact prod_congr rfl fun i _ => ite_eq_left (h i)
  next h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Expand the cyclic cube on the band into a sum of joint atom moments. -/
theorem cube8_atoms {H L : ℕ} [NeZero L] (S : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) :
    cube8 (onBand H L (fun n => ∑ U ∈ S, c U * atomTerm U n)) =
      ∑ A ∈ Fintype.piFinset (fun _ : Vertex => S), (∏ i : Vertex, c (A i)) *
        (∑ v ∈ slab H (2*H) L, ∏ i : Vertex, atomTerm (A i) (zAt i v).val) := by
  rw [cube8_band_slab]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_univ_sum (fun _ : Vertex => S)
    (fun i U => c U * atomTerm U (zAt i v).val)]
  exact sum_congr rfl fun A _ => prod_mul_distrib

end BilateralAnchor

open Finset

namespace BilateralAnchor
noncomputable section

private def atomPrice (p : ℕ) : ℝ := Real.sqrt p * (4 / (p : ℝ)^2)

private theorem atomPrice_nonneg (p : ℕ) : 0 ≤ atomPrice p := by
  unfold atomPrice
  positivity

private def atomPrimitive (p : ℕ) : ℝ := -(Real.sqrt ((p : ℝ) - 1))⁻¹

private theorem atomPrice_le (p : ℕ) (hp : 2 ≤ p) :
    atomPrice p ≤ 8 * (atomPrimitive (p+1) - atomPrimitive p) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let a := Real.sqrt p
  let b := Real.sqrt ((p : ℝ) - 1)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a^2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hb2 : b^2 = (p : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hd : (a-b)*(a+b) = 1 := by nlinarith only [ha2, hb2]
  have h : b ≤ 2*a^2*(a-b) := by
    apply le_of_mul_le_mul_right _ (add_pos ha hb)
    rw [mul_assoc, hd]
    nlinarith only [mul_le_mul_of_nonneg_right hab ha.le, ha2, hb2]
  unfold atomPrice atomPrimitive
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  change a * (4 / (p : ℝ)^2) ≤ 8 * (-a⁻¹ - -b⁻¹)
  rw [← ha2]
  field_simp
  linarith only [h]

private theorem sum_atomPrice (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, atomPrice p ≤ 8 := by
  let n := P.sup id + 2
  have hn : 2 ≤ n := Nat.le_add_left _ _
  have hsub : P ⊆ Ico 2 n := by
    intro p h
    have hl : p ≤ P.sup id := le_sup (f := id) h
    exact mem_Ico.mpr ⟨(hp p h).two_le, by unfold n; omega⟩
  calc
    _ ≤ ∑ p ∈ Ico 2 n, atomPrice p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => atomPrice_nonneg p)
    _ ≤ ∑ p ∈ Ico 2 n, 8 * (atomPrimitive (p+1) - atomPrimitive p) :=
      sum_le_sum fun p h => atomPrice_le p (mem_Ico.mp h).1
    _ ≤ 8 := by
      rw [← mul_sum, sum_Ico_sub atomPrimitive hn]
      have h : atomPrimitive n ≤ 0 := by
        unfold atomPrimitive
        exact neg_nonpos.mpr (by positivity)
      rw [show atomPrimitive 2 = -1 by norm_num [atomPrimitive]]
      linarith

private def atomCharge (p : ℕ) (s : Finset Vertex) : ℝ :=
  if s = ∅ then 1 else atomPrice p

private theorem atomCharge_nonneg (p : ℕ) (s : Finset Vertex) : 0 ≤ atomCharge p s := by
  unfold atomCharge
  split
  · exact zero_le_one
  · exact atomPrice_nonneg p

private theorem sum_atomCharge (p : ℕ) :
    ∑ s : Finset Vertex, atomCharge p s ≤ Real.exp (256 * atomPrice p) := by
  calc
    _ ≤ ∑ s : Finset Vertex, (atomPrice p + if s = ∅ then 1 else 0) := by
      apply sum_le_sum
      intro s _
      by_cases h : s = ∅
      · simpa [atomCharge, h] using atomPrice_nonneg p
      · simp [atomCharge, h]
    _ = 256 * atomPrice p + 1 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset]
      norm_num [Vertex, Fintype.card_prod]
    _ ≤ _ := Real.add_one_le_exp _

private theorem atomCharge_euler (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ f : P → Finset Vertex, ∏ p : P, atomCharge p (f p)) ≤ Real.exp 10000 := by
  calc
    _ = ∏ p : P, ∑ s : Finset Vertex, atomCharge p s :=
      (Fintype.prod_sum (κ := fun _ : P => Finset Vertex) (fun p s => atomCharge p s)).symm
    _ ≤ ∏ p : P, Real.exp (256 * atomPrice p) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun s _ => atomCharge_nonneg p s)
        (fun p _ => sum_atomCharge p)
    _ ≤ Real.exp 10000 := by
      rw [← Real.exp_sum, ← mul_sum, sum_coe_sort P atomPrice]
      exact Real.exp_le_exp.mpr (by linarith only [sum_atomPrice P hp])

private theorem atomCharge_prod (P : Finset ℕ) (A : Vertex → Finset ℕ)
    (hu : used A ⊆ P) :
    (∏ p ∈ used A, atomPrice p) = ∏ p : P, atomCharge p (factors A p) := by
  rw [prod_coe_sort P (fun p => atomCharge p (factors A p))]
  refine prod_congr_of_eq_on_inter (fun p h h' => (h' (hu h)).elim) ?_ ?_
  · intro p _ h
    have he : factors A p = ∅ := by
      ext i
      simp only [factors, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun hi => h (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
    simp [atomCharge, he]
  · intro p h _
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp h
    have he : factors A p ≠ ∅ :=
      Finset.Nonempty.ne_empty ⟨i, mem_filter.mpr ⟨hi, hpi⟩⟩
    simp [atomCharge, he]

/-- Charge the square root of the threshold to the union of the prime sets,
then sum over the possible sets of vertices at each prime separately. -/
theorem atom_euler (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (S : Finset (Finset ℕ)) (hs : S ⊆ P.powerset) (T : ℝ) (hT : 1 ≤ T)
    (hlarge : ∀ s ∈ S, T ≤ ∏ p ∈ s, (p : ℝ)) :
    Real.sqrt T * (∑ A ∈ Fintype.piFinset (fun _ : Vertex => S),
      ∏ p ∈ used A, (4 / (p : ℝ)^2)) ≤ Real.exp 10000 := by
  classical
  let E := Fintype.piFinset (fun _ : Vertex => S)
  let F := fun (A : Vertex → Finset ℕ) (p : P) => factors A p
  let W := fun f : P → Finset Vertex => ∏ p : P, atomCharge p (f p)
  have hsub (A : Vertex → Finset ℕ) (ha : A ∈ E) (i : Vertex) : A i ⊆ P :=
    mem_powerset.mp (hs ((Fintype.mem_piFinset.mp ha) i))
  have hinj : Set.InjOn F ↑E := by
    intro A ha B hb he
    funext i
    ext p
    by_cases h : p ∈ P
    · have hh := congrArg (fun s : Finset Vertex => i ∈ s) (congrFun he ⟨p, h⟩)
      simpa [F, factors] using hh
    · exact iff_of_false (fun ha' => h (hsub A ha i ha')) (fun hb' => h (hsub B hb i hb'))
  have hweight (A : Vertex → Finset ℕ) (ha : A ∈ E) :
      Real.sqrt T * (∏ p ∈ used A, (4 / (p : ℝ)^2)) ≤ W (F A) := by
    have hu : used A ⊆ P := by
      intro p h
      obtain ⟨i, _, hpi⟩ := mem_biUnion.mp h
      exact hsub A ha i hpi
    let i : Vertex := (false, false, false)
    have hi : A i ⊆ used A := fun _ h => mem_biUnion.mpr ⟨i, mem_univ _, h⟩
    have hm : T ≤ ∏ p ∈ used A, (p : ℝ) := by
      refine (hlarge _ (Fintype.mem_piFinset.mp ha i)).trans
        (prod_le_prod_of_subset_of_one_le₀ hi (fun _ _ => by positivity) ?_)
      exact fun p h _ => by exact_mod_cast (hp p (hu h)).one_lt.le
    have h0 : 0 < T := zero_lt_one.trans_le hT
    calc
      _ ≤ Real.sqrt (∏ p ∈ used A, (p : ℝ)) * ∏ p ∈ used A, (4 / (p : ℝ)^2) :=
        mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt_iff' h0).mpr hm)
          (prod_nonneg fun _ _ => by positivity)
      _ = ∏ p ∈ used A, atomPrice p := by
        rw [Real.sqrt_prod _ (fun _ _ => by positivity), ← prod_mul_distrib]
        rfl
      _ = W (F A) := atomCharge_prod P A hu
  rw [mul_sum]
  calc
    _ ≤ ∑ A ∈ E, W (F A) := sum_le_sum hweight
    _ = ∑ f ∈ E.image F, W f := (sum_image hinj).symm
    _ ≤ ∑ f, W f := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun f _ _ => prod_nonneg fun p _ => atomCharge_nonneg p (f p))
    _ ≤ _ := atomCharge_euler P hp

end
end BilateralAnchor

open Finset
namespace BilateralAnchor

theorem large_cube_bound {H L R k : ℕ} [NeZero L] (hl : 10 * H < L) (hR : 3 ≤ R)
    (S : Finset (Finset ℕ)) (hs : S ⊆ atomSets R k)
    (T : ℝ) (hT : 1 ≤ T) (hlarge : ∀ U ∈ S, T ≤ ∏ p ∈ U, (p : ℝ))
    (X : ℝ) (hx : scaleM R ≤ X) :
    cube8 (onBand H L (fun n => ∑ U ∈ S, atomCoeff R k U * atomTerm U n)) ≤
      X^16 * ((L : ℝ)^4 * Real.exp 10000 / Real.sqrt T +
        24 * ((R : ℝ)^k)^16 * (L : ℝ)^3) := by
  let E := Fintype.piFinset (fun _ : Vertex => S)
  let B := fun A : Vertex → Finset ℕ => ∏ p ∈ used A, 4 / (p : ℝ)^2
  let Y := (R : ℝ)^k
  have h0 : 0 ≤ scaleM R := zero_le_one.trans (scaleM_bound R hR).1
  have hX := h0.trans hx
  have ht : 0 < Real.sqrt T := Real.sqrt_pos.mpr (zero_lt_one.trans_le hT)
  have hP : ∀ p ∈ primesTo R, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hsub : S ⊆ (primesTo R).powerset := fun _ h => (mem_filter.mp (hs h)).1
  have heuler : ∑ A ∈ E, B A ≤ Real.exp 10000 / Real.sqrt T :=
    (le_div_iff₀' ht).mpr (atom_euler _ hP S hsub T hT hlarge)
  have hcard : (E.card : ℝ) ≤ Y^8 := by
    have hh : S.card ≤ R^k := (card_le_card hs).trans (subset_bound R k hR)
    have h : E.card ≤ (R^k)^8 := by
      simp only [E, Fintype.card_piFinset, prod_const, card_univ,
        show Fintype.card Vertex = 8 by decide]
      exact Nat.pow_le_pow_left hh _
    unfold Y
    exact_mod_cast h
  have hB (A : Vertex → Finset ℕ) : 0 ≤ B A := prod_nonneg fun _ _ => by positivity
  rw [cube8_atoms]
  calc
    _ ≤ ∑ A ∈ E, X^16 * ((L : ℝ)^4 * B A + 24 * Y^8 * (L : ℝ)^3) := by
      refine sum_le_sum fun A ha => ?_
      have hm := Fintype.mem_piFinset.mp ha
      have hp : ∀ p ∈ used A, p.Prime := by
        intro p h
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
        exact hP p (mem_powerset.mp (hsub (hm i)) hi)
      have hd : (↑(∏ p ∈ used A, p) : ℝ) ≤ Y^8 := by
        have hd' : ∏ p ∈ used A, p ≤ (R^k)^8 := by
          refine used_bound A hp (R^k) fun i => ?_
          refine (prod_le_pow_card _ (fun p => p) R ?_).trans
            (Nat.pow_le_pow_right (by omega : 0 < R) (mem_filter.mp (hs (hm i))).2)
          intro p h
          exact (mem_Icc.mp (mem_filter.mp (mem_powerset.mp (hsub (hm i)) h)).1).2
        unfold Y
        exact_mod_cast hd'
      have hc : |∏ i : Vertex, atomCoeff R k (A i)| ≤ X^16 := by
        rw [abs_prod]
        calc
          _ ≤ ∏ _i : Vertex, X^2 := by
            refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
            exact (atomCoeff_bound R k (hs (hm i))).trans (pow_le_pow_left₀ h0 hx _)
          _ = X^16 := by
            rw [prod_const, card_univ, show Fintype.card Vertex = 8 by decide, ← pow_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul hc ((atom_pattern_bound hl A hp).trans ?_) (abs_nonneg _)
        (by positivity)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity))
    _ = X^16 * ((L : ℝ)^4 * (∑ A ∈ E, B A) +
          E.card * (24 * Y^8 * (L : ℝ)^3)) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ X^16 * ((L : ℝ)^4 * (Real.exp 10000 / Real.sqrt T) +
          Y^8 * (24 * Y^8 * (L : ℝ)^3)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left heuler (by positivity))
        (mul_le_mul_of_nonneg_right hcard (by positivity))) (by positivity)
    _ = _ := by unfold Y; ring

end BilateralAnchor

open Filter

namespace BilateralAnchor

/-- The Euler product term loses nine fewer powers of the logarithm than
the threshold supplies. For the boundary term one power of the height
absorbs the entire cost of truncation. -/
theorem atomGrowth : ∀ᶠ N : ℕ in atTop,
    let X := Real.log N
    let R := expCut N
    let k := 8 * ⌊X ^ (1 / 10 : ℝ)⌋₊
    X^25 * X^16 * ((11 * (H N : ℝ))^4 * Real.exp 10000 / Real.sqrt (X^100) +
      24 * ((R : ℝ)^k)^16 * (11 * (H N : ℝ))^3) ≤ (H N : ℝ)^4 := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [scale_bounds, expCut_bounds_strong,
    ht.eventually_ge_atTop (2 * 11^4 * Real.exp 10000),
    scale_tendsto.eventually_ge_atTop (48 * 11^3)] with N hs he hbig hconst
  let X := Real.log N
  let R := expCut N
  let k := 8 * ⌊X ^ (1 / 10 : ℝ)⌋₊
  let T := arcScale N
  obtain ⟨_, _, _, hx, hxt, _, hbt, _, _, _, hH, _⟩ := hs
  obtain ⟨hR, _, hc⟩ := he
  change 1 ≤ X at hx
  change X ≤ T at hxt
  change T^99 ≤ (H N : ℝ) at hH
  change 2 * 11^4 * Real.exp 10000 ≤ X at hbig
  change 48 * 11^3 ≤ T at hconst
  change 100000 * ((R : ℝ)^k * R) * X^3 ≤ Real.exp (X^(1/4 : ℝ) / 10) at hc
  have hx0 := zero_lt_one.trans_le hx
  have ht1 := hx.trans hxt
  have ht0 := hx0.trans_le hxt
  have hr : (1 : ℝ) ≤ R := by
    exact_mod_cast (show 1 ≤ expCut N by omega)
  have hrt : (R : ℝ)^k ≤ T := by
    calc
      _ = 1 * ((R : ℝ)^k * 1) * 1 := by ring
      _ ≤ 100000 * ((R : ℝ)^k * R) * X^3 :=
        mul_le_mul (mul_le_mul (by norm_num)
          (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity) (by norm_num))
          (one_le_pow₀ hx) zero_le_one (by positivity)
      _ ≤ Real.exp (X^(1/4 : ℝ) / 10) := hc
      _ ≤ arcBudget N := Real.exp_le_exp.mpr (div_le_self (by positivity) (by norm_num))
      _ ≤ _ := hbt
  have hfirst : X^25 * X^16 * ((11 * (H N : ℝ))^4 * Real.exp 10000 /
      Real.sqrt (X^100)) ≤ (H N : ℝ)^4 / 2 := by
    have h9 : 2 * 11^4 * Real.exp 10000 ≤ X^9 :=
      hbig.trans (le_self_pow₀ hx (by norm_num))
    rw [show X^100 = (X^50)^2 by ring, Real.sqrt_sq (by positivity),
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ = (2 * 11^4 * Real.exp 10000) * ((H N : ℝ)^4 / 2 * X^41) := by ring
      _ ≤ X^9 * ((H N : ℝ)^4 / 2 * X^41) :=
        mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = _ := by ring
  have hsecond : X^25 * X^16 * (24 * ((R : ℝ)^k)^16 * (11 * (H N : ℝ))^3) ≤
      (H N : ℝ)^4 / 2 := by
    have h : 48 * 11^3 * X^41 * ((R : ℝ)^k)^16 ≤ (H N : ℝ) := by
      calc
        _ ≤ T * T^41 * T^16 := by gcongr
        _ = T^58 := by ring
        _ ≤ T^99 := pow_le_pow_right₀ ht1 (by norm_num)
        _ ≤ _ := hH
    calc
      _ = (48 * 11^3 * X^41 * ((R : ℝ)^k)^16) * ((H N : ℝ)^3 / 2) := by ring
      _ ≤ (H N : ℝ) * ((H N : ℝ)^3 / 2) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  change X^25 * X^16 * ((11 * (H N : ℝ))^4 * Real.exp 10000 / Real.sqrt (X^100) +
    24 * ((R : ℝ)^k)^16 * (11 * (H N : ℝ))^3) ≤ (H N : ℝ)^4
  rw [mul_add]
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

end BilateralAnchor

open Filter Finset

namespace BilateralAnchor

noncomputable def atomSmall (R k : ℕ) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ U ∈ (atomSets R k).filter (fun U : Finset ℕ => (∏ p ∈ U, (p : ℝ)) ≤ T),
    atomCoeff R k U * atomTerm U n

theorem atomSmall_kernel {R k h L : ℕ} [Fact L.Prime] (hL : 25 * h < L)
    (T : ℝ) (ht : 1 ≤ T) :
    kernelMass (onBand h L (atomSmall R k T)) ≤
      T^2 * (scaleM R)^2 * (2 + 2 * Real.log L) := by
  have hl := Real.log_natCast_nonneg L
  let S := (atomSets R k).filter (fun U : Finset ℕ => (∏ p ∈ U, (p : ℝ)) ≤ T)
  have hs : S ⊆ (primesTo R).powerset := fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).1
  have hsmall (U : Finset ℕ) (hu : U ∈ S) : (∏ p ∈ U, (p : ℝ)) ≤ T := (mem_filter.mp hu).2
  have hc (U : Finset ℕ) (hu : U ∈ S) : |atomCoeff R k U| ≤ (scaleM R)^2 :=
    atomCoeff_bound R k (mem_filter.mp hu).1
  exact atomKernel_le S hs T ht hsmall (atomCoeff R k) _ (sq_nonneg _) hc
    (2 + 2 * Real.log L) (by positivity) (kernel_divisor_sharp h L hL)

theorem atom_wing_kernel (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (L : ℕ) [Fact L.Prime], 25 * H N < L → L ≤ 50 * H N →
      ∀ J : ℕ → ℝ, (∀ t, 0 ≤ J t) →
        (Real.log N)^206 * (∑ t ∈ range (N / H N + 1), J t) ≤ N →
      let k := 8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊
      2 * kernelMass (onBand (H N) L (atomSmall (expCut N) k ((Real.log N)^100))) *
        (∑ t ∈ range (N / H N + 1), J t) * L * (Real.log N)^2 ≤
          ε * N * (H N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_height, expCut_three, cap_expCut, ht.eventually_ge_atTop 1,
    eventually_ge_atTop 50, ht.eventually_ge_atTop (600 / ε)]
    with N hN hR hcap hX hn hlarge
  intro L _ hL hL' J hJ hsum
  let R := expCut N
  let k := 8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊
  let A := ∑ t ∈ range (N / H N + 1), J t
  have hA : 0 ≤ A := sum_nonneg fun t _ => hJ t
  have hH : H N ≤ N := by have := hN.1; omega
  have hlog : Real.log L ≤ 2 * Real.log N := by
    have hl : (L : ℝ) ≤ (N : ℝ)^2 := by
      exact_mod_cast (show L ≤ N^2 from hL'.trans (by rw [sq]; exact Nat.mul_le_mul hn hH))
    exact (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos L)) hl).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hscale : scaleM R ≤ Real.log N := (le_max_right _ _).trans_eq hcap
  have hs : 0 ≤ scaleM R := zero_le_one.trans (scaleM_bound R hR).1
  have hK : kernelMass (onBand (H N) L (atomSmall R k ((Real.log N)^100))) ≤
      ((Real.log N)^100)^2 * (Real.log N)^2 * (6 * Real.log N) := by
    refine (atomSmall_kernel hL _ (one_le_pow₀ hX)).trans ?_
    have hl := Real.log_natCast_nonneg L
    gcongr
    linarith
  have hle : (L : ℝ) ≤ 50 * (H N : ℝ) := by exact_mod_cast hL'
  have herr : 600 * (Real.log N)^205 ≤ ε * (Real.log N)^206 := by
    calc
      _ ≤ (Real.log N * ε) * (Real.log N)^205 :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hlarge) (by positivity)
      _ = _ := by ring
  change 2 * kernelMass (onBand (H N) L (atomSmall R k ((Real.log N)^100))) * A *
    L * (Real.log N)^2 ≤ _
  calc
    _ ≤ 2 * (((Real.log N)^100)^2 * (Real.log N)^2 * (6 * Real.log N)) * A *
        (50 * (H N : ℝ)) * (Real.log N)^2 := by gcongr
    _ = 600 * (Real.log N)^205 * A * (H N : ℝ) := by ring
    _ ≤ (ε * (Real.log N)^206) * A * (H N : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right herr hA) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc ε ((Real.log N)^206) A]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hε.le) (Nat.cast_nonneg _)

end BilateralAnchor

open Filter

namespace BilateralAnchor

theorem log_power_le_arcBudget (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (Real.log N)^k ≤ arcBudget N := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually hsmall] with N hN h
  have hl := Real.log_nonneg hN
  have hp := zero_lt_one.trans_le hN
  have hs : Real.log (Real.log N) ≤ 1 / ((k : ℝ) + 1) * (Real.log N) ^ (1 / 4 : ℝ) := by
    simpa only [Real.norm_of_nonneg hl, Real.norm_of_nonneg
      (Real.rpow_nonneg hp.le (1 / 4 : ℝ))] using h
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at hs
  unfold arcBudget
  apply (Real.log_le_log_iff (pow_pos hp _) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_exp]
  linarith only [hs, hl]

theorem log_overhead_small (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let M := longCut N
      let k := longDepth N
      (Real.log N)^206 * overhead N (H N) M (M^k : ℕ) (N / H N + 1 : ℕ) (Real.log N)
        C (arcWidth N) (scaleM M) ((M : ℝ)^3 / 2^k) (arcRadius N) ≤ (N : ℝ) / 2 := by
  filter_upwards [overhead_small C, log_power_le_arcBudget 206] with N ho hp
  let M := longCut N
  let k := longDepth N
  let E := overhead N (H N) M (M^k : ℕ) (N / H N + 1 : ℕ) (Real.log N)
    C (arcWidth N) (scaleM M) ((M : ℝ)^3 / 2^k) (arcRadius N)
  rcases le_total 0 E with h | h
  · exact (mul_le_mul_of_nonneg_right hp h).trans ho
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (Real.log N)^206) h).trans
      (by positivity)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

theorem atom_tail_cube :
    ∀ᶠ N : ℕ in atTop,
      let k := 8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊
      let f := truncWeight (expCut N) k
      let g := atomSmall (expCut N) k ((Real.log N)^100)
      (Real.log N)^25 * cube8 (onBand (H N) (N+1) (fun n => f n - g n)) ≤ (H N : ℝ)^4 := by
  filter_upwards [atomGrowth, eventually_height, expCut_three, cap_expCut] with N hg hh hR hc
  let R := expCut N
  let X := Real.log N
  let k := 8 * ⌊X^(1/10 : ℝ)⌋₊
  let T := X^100
  let P := 11 * H N
  have hP : 10 * H N < P := by unfold P; have := hh.2.2; omega
  have : NeZero P := ⟨by omega⟩
  have hX : scaleM R ≤ X := (le_max_right _ _).trans hc.le
  have hT : 1 ≤ T := one_le_pow₀ ((scaleM_bound R hR).1.trans hX)
  let S := (atomSets R k).filter (fun U : Finset ℕ => ¬ (∏ p ∈ U, (p : ℝ)) ≤ T)
  have eq : (fun n => truncWeight R k n - atomSmall R k T n) =
      (fun n => ∑ U ∈ S, atomCoeff R k U * atomTerm U n) := by
    funext n
    rw [truncWeight_expand, atomSmall, sub_eq_iff_eq_add', sum_filter_add_sum_filter_not]
  dsimp only
  rw [cube8_change_modulus _ _ P (by have := hh.1; omega) hP, eq]
  have he := large_cube_bound (k := k) (R := R) hP hR S (filter_subset _ _) T hT
    (fun U hu => le_of_not_ge (mem_filter.mp (show U ∈ (atomSets R k).filter (fun U : Finset ℕ => ¬ (∏ p ∈ U, (p : ℝ)) ≤ T) from hu)).2) X hX
  refine (mul_le_mul_of_nonneg_left he (by have := Real.log_natCast_nonneg N; positivity)).trans ?_
  rw [← mul_assoc, show (P : ℝ) = 11 * (H N : ℝ) by unfold P; norm_cast]
  exact hg

end BilateralAnchor

open Filter Finset
namespace BilateralAnchor

theorem atom_pass (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let k := 8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊
      let f := truncWeight (expCut N) k
      ∀ (a b : ℕ → ℝ), (∀ x ≤ N, |a x| ≤ Real.log N) → (∀ x ≤ N, |b x| ≤ Real.log N) →
      |boxSum N f a b b - boxSum N (atomSmall (expCut N) k ((Real.log N)^100)) a b b| ≤
        ε * (N : ℝ) * H N := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [atom_tail_cube, eventually_height,
    ht.eventually_ge_atTop (4096 / ε ^ 8), ht.eventually_ge_atTop (1 / ε)]
    with N hq hh h1 h2
  let X := Real.log N
  let k := 8 * ⌊X ^ (1/10 : ℝ)⌋₊
  let f := truncWeight (expCut N) k
  let g := atomSmall (expCut N) k (X^100)
  have hX : 0 < X := lt_of_lt_of_le (by positivity) h2
  dsimp only
  intro a b ha hb
  · rw [show boxSum N f a b b - boxSum N g a b b =
        boxSum N (fun v => f v - g v) a b b by simp only [boxSum, sub_mul, sum_sub_distrib]]
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
    refine (boxSum_step N hh.1 _ a b b _ ha hb hb).trans ?_
    let C := cube8 (onBand (H N) (N+1) (fun v => f v - g v))
    have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h1' : 4096 ≤ X * ε ^ 8 := (div_le_iff₀ (by positivity)).mp h1
    calc
      _ ≤ X * ε ^ 8 * (N : ℝ)^8 * (H N : ℝ)^4 * X^24 * C := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1' (by positivity))
            (by positivity)) (by positivity)) hC
      _ = (ε^8 * (N : ℝ)^8 * (H N : ℝ)^4) * (X^25 * C) := by ring
      _ ≤ (ε^8 * (N : ℝ)^8 * (H N : ℝ)^4) * (H N : ℝ)^4 :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by ring

end BilateralAnchor

namespace BilateralAnchor
open Filter Finset

/-- Only a positive proportion of blocks in the middle third are needed.
The prime phase sums in this condition have no reflected factor. -/
def LogWing : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∃ (L : ℕ) (_ : Fact L.Prime), 25 * H N < L ∧ L ≤ 50 * H N ∧
      ∃ S ⊆ range (N / H N + 1), c * (N : ℝ) ≤ (S.card : ℝ) * H N ∧
        (∀ t ∈ S, N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) ∧
        ∀ t ∈ S, ∀ r : ZMod L, Far (longCut N) (longDepth N) r (arcRadius N) →
          ‖ZMod.dft (fun z => (wing N L t w z : ℂ)) r‖ ≤ H N / (4 * (Real.log N)^206)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem log_wing_reduction {C : ℝ} (hc : 0 < C) (hms : WindowMS C) (hgood : LogWing) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N → c * (N : ℝ) * (H N : ℝ) ≤ total N := by
  obtain ⟨c, hpos, ht⟩ := hgood
  let ε := c / 128
  have hε : 0 < ε := by unfold ε; positivity
  suffices h : ∀ᶠ N : ℕ in atTop, Even N → c / 16 * (N : ℝ) * (H N : ℝ) ≤ total N by
    obtain ⟨n, hn⟩ := eventually_atTop.mp h
    exact ⟨c/16, by positivity, max 4 n, le_max_left .., fun N hN => hn N (by omega)⟩
  filter_upwards [ht, wing_mass hc hms hpos, wing_pass ε hε, atom_wing_kernel ε hε, atom_pass ε hε, wing_sizes,
    log_overhead_small C, scale_bounds, eventually_height, scale_tendsto.eventually_gt_atTop 0,
    cap_longCut scaleM_log, expCut_three]
    with N hg hm hp hk htail hsize ho hb hh ht' hcap hR
  intro he
  obtain ⟨L, hprime, hL, hu, S, hs, hsc, hrow, hfreq⟩ := hg he
  obtain ⟨a, ha, ha', hmass⟩ := hm he L hL hu S hs hsc hrow
  obtain ⟨-, hj, hj', -, -, -, -, -, -, hd, -, -, -, hcard⟩ := hb
  let M := longCut N
  let R := expCut N
  let B := (Real.log N)^206
  let F := fun _ : ℕ => (H N : ℝ) / (4 * B)
  let A := roughWeight M
  let g := roughWeight R
  let f := atomSmall R (8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊) ((Real.log N)^100)
  have hX : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by have := hh.2.1; omega))
  have hB : 0 < B := pow_pos hX 206
  have hF : ∀ t, 0 ≤ F t := fun _ => by unfold F; positivity
  have hM : 3 ≤ M := hsize.1.1
  have hδ : 0 < arcRadius N := div_pos (pow_pos ht' _) (Nat.cast_pos.mpr hh.2.2)
  have hsumF : B * (∑ t ∈ range (N / H N + 1), F t) ≤ (N : ℝ) / 2 := by
    simp only [F, sum_const, card_range, nsmul_eq_mul]
    rw [show B * (((N / H N + 1 : ℕ) : ℝ) * ((H N : ℝ) / (4 * B))) =
        ((N / H N + 1 : ℕ) : ℝ) * (H N : ℝ) / 4 by field_simp]
    linarith only [hcard]
  obtain ⟨J, hJ, hsum, hdf⟩ :=
    wing_minor_bound N L M (longDepth N) (arcWidth N) hu hh.1 hh.2.2 he hM hd hj hj' C hc hms
      (arcRadius N) hδ F hF a (fun u h₁ h₂ => hfreq _ (ha' u h₁ h₂).1)
  have hsumJ : B * (∑ t ∈ range (N / H N + 1), J t) ≤ (N : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsum hB.le).trans ?_
    rw [mul_add]
    exact (add_le_add hsumF ho).trans_eq (by ring)
  have hw : ∀ x ≤ N, |w x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (w_nonneg _)]
    unfold w
    split
    next h => exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hx)
    next => exact Real.log_natCast_nonneg _
  have hA : ∀ x ≤ N, |A x| ≤ Real.log N := by
    intro x _
    rw [abs_of_nonneg (roughWeight_nonneg hM x)]
    unfold roughWeight
    split
    · exact (le_max_right _ _).trans hcap.le
    · exact Real.log_natCast_nonneg _
  have haX : ∀ x ≤ N, |a x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (ha x).1]
    exact (ha x).2.trans ((le_abs_self _).trans (hw x hx))
  have h₁ := (abs_le.mp (hp a w haX hw).1).1
  have h₂ := (abs_le.mp (hp a w haX hw).2).1
  have ht₁ := (abs_le.mp (htail a w haX hw)).1
  have ht₂ := (abs_le.mp (htail a A haX hA)).2
  have h₃ := (abs_le.mp ((wing_compare N L M hL hh.1 hh.2.2 a f haX hM hcap
    J hJ hdf).trans (hk L hL hu J hJ hsumJ))).1
  have h₄ := (abs_le.mp (hp a A haX hA).2).2
  have hmodel : c / 8 * (N : ℝ) * H N ≤ boxSum N g a A A := by
    calc
      _ = c / 4 * (N : ℝ) * ((H N : ℝ) / 2) := by ring
      _ ≤ (∑ u ∈ rows N, a u) * ((H N : ℝ)/2) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun u hu' => ?_
        by_cases hzero : a u = 0
        · simp [hzero]
        have hx : 12 * H N ≤ N - u := by
          obtain ⟨-, hr⟩ := mem_Icc.mp hu'
          have := hh.1
          omega
        obtain ⟨-, h2, h3⟩ := ha' u hu' hzero
        have hm' := wing_sieve (N-u) (H N) M R hx h2 h3 hsize.1 hR hsize.2
        refine (mul_le_mul_of_nonneg_left hm' (ha u).1).trans_eq ?_
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by unfold g A; ring
  have hle := dominated_box N a ha
  have hz : 0 ≤ c * (N : ℝ) * H N := by positivity
  dsimp only [g, A, R, M, f, ε] at hmodel h₁ h₂ h₃ h₄ ht₁ ht₂
  linarith only [hmodel, h₁, h₂, h₃, h₄, ht₁, ht₂, hle, hz]

end BilateralAnchor
