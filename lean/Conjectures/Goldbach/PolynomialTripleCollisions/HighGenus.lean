import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.BLFourModels
import Conjectures.Goldbach.PolynomialTripleCollisions.CurveTools

-- BLJacRegular
section
noncomputable section
namespace BLJacRegular
open BLFour
open BLPlaceAbs (reg van na)
variable {F H : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field H] [Algebra F H]
    [Algebra ℚ H] {P : Place F H} {D : Derivation ℚ H H} {t z : H}

def Generated (P : Place F H) : Prop :=
  ∃ A : Subalgebra F H, A.FG ∧ A ≤ P.O ∧
    ∀ x, P.Reg x → ∃ b ∈ A, P.ord b = 0 ∧ b ≠ 0 ∧ x*b ∈ A

theorem extremal (h : Generated P)
    (hc : ∀ a : F, D (algebraMap F H a) = 0) (hz : D z = 1) :
    ∃ y : H, P.Reg y ∧ 0 < BLPlaceAbs.abs P (D y) ∧
      ∀ x, P.Reg x → BLPlaceAbs.abs P (D x) ≤ BLPlaceAbs.abs P (D y) := by
  classical
  let v := BLPlaceAbs.abs P
  obtain ⟨A,⟨S,he⟩,ha,hl⟩ := h
  obtain ⟨w,hw,hd⟩ : ∃ w, P.Reg w ∧ D w ≠ 0 := by
    by_cases hr : P.Reg z
    · exact ⟨z,hr,by rw [hz]; exact one_ne_zero⟩
    have hn : z ≠ 0 := by intro h; simp [h] at hz
    refine ⟨z⁻¹, P.reg_inv_iff.mpr (le_of_not_ge hr),?_⟩
    rw [D.leibniz_inv, hz, smul_eq_mul, mul_one]
    exact neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hn))
  obtain ⟨y,hy,hm⟩ := Finset.exists_max_image (insert w S) (fun u => v (D u))
    ⟨w,Finset.mem_insert_self ..⟩
  have hy' : P.Reg y := by
    rcases Finset.mem_insert.mp hy with h | h
    · exact h ▸ hw
    apply ha
    rw [←he]
    exact Algebra.subset_adjoin h
  have hy₀ := (v.pos hd).trans_le (hm w (Finset.mem_insert_self ..))
  refine ⟨y,hy',hy₀,?_⟩
  have hau (u : H) (hu : u ∈ A) : v (D u) ≤ v (D y) := by
    rw [←he] at hu
    have hu' (u : H) (hu : u ∈ Algebra.adjoin F (S : Set H)) : v u ≤ 1 := by
      rw [he] at hu
      exact (reg P _).mpr (ha hu)
    induction hu using Algebra.adjoin_induction with
    | mem x hx => exact hm x (Finset.mem_insert_of_mem hx)
    | algebraMap a => rw [hc, map_zero]; exact hy₀.le
    | add a b _ _ ia ib => rw [map_add]; exact (na P _ _).trans (sup_le ia ib)
    | mul a b ha hb ia ib =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      refine (na P _ _).trans (sup_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.nonneg _) (hu' a ha)).trans ib
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.nonneg _) (hu' b hb)).trans ia
  intro x hx
  obtain ⟨b,hb,hbo,hbn,hbx⟩ := hl _ hx
  have hbu : v b = 1 := (BLPlaceAbs.unit_iff P _).mpr ⟨hbn,hbo⟩
  calc
    _ = v (b * D x) := by rw [map_mul, hbu, one_mul]
    _ = v (D (x*b) - x * D b) := by rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring_nf
    _ ≤ _ := by
      apply BLJacElliptic.diff_bound v (na P) (hau _ hbx)
      rw [map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) ((reg P x).mpr hx)).trans (hau _ hb)

variable [IsCurve F H] [PlaceTheory F]

theorem uniformizer_max (h : Generated P)
    (hc : ∀ a : F, D (algebraMap F H a) = 0) (hz : D z = 1) (ht : P.ord t = 1) :
    D t ≠ 0 ∧ ∀ x, P.Reg x → BLPlaceAbs.abs P (D x) ≤ BLPlaceAbs.abs P (D t) := by
  let v := BLPlaceAbs.abs P
  obtain ⟨y,hy,hy₀,hm⟩ := extremal h hc hz
  let b := y - algebraMap F H (P.res y)
  have hb : P.Van b := P.van_sub_res hy
  have hdb : D b = D y := by simp [b,hc]
  have hbn : b ≠ 0 := by
    intro he
    rw [←hdb,he,map_zero,map_zero] at hy₀
    exact lt_irrefl _ hy₀
  have htn : t ≠ 0 := P.ne_zero_of_ord_ne (by rw [ht]; decide)
  have hbr : P.Reg (b/t) := by
    rw [P.reg_div_iff hbn htn, ht]
    exact (P.van_iff hbn).mp hb
  have he : v (D y) ≤ v (D t) := by
    by_contra! h'
    have hv : v t < 1 := (van P t).mpr (Or.inr (by rw [ht]; decide))
    have hlt : v (D (t*(b/t))) < v (D y) := by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      refine (na P _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul]
        exact (mul_le_mul_of_nonneg_left (hm _ hbr) (v.nonneg _)).trans_lt
          ((mul_lt_mul_of_pos_right hv hy₀).trans_eq (one_mul _))
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.nonneg _) ((reg P _).mpr hbr)).trans_lt h'
    rw [mul_div_cancel₀ _ htn, hdb] at hlt
    exact lt_irrefl _ hlt
  refine ⟨?_,fun x hx => (hm x hx).trans he⟩
  intro e
  rw [e,map_zero] at he
  exact hy₀.not_ge he

def localD (D : Derivation ℚ H H) (t : H) := (D t)⁻¹ • D

theorem local_regular (h : Generated P) (hc : ∀ a : F, D (algebraMap F H a) = 0)
    (hz : D z = 1) (ht : P.ord t = 1) :
    localD D t t = 1 ∧ ∀ x, P.Reg x → P.Reg (localD D t x) := by
  obtain ⟨hn,hm⟩ := uniformizer_max h hc hz ht
  constructor
  · change (D t)⁻¹ * D t = 1
    exact inv_mul_cancel₀ hn
  intro x hx
  change P.Reg ((D t)⁻¹ * D x)
  rw [← reg, map_mul, map_inv₀, mul_comm, ←div_eq_mul_inv, div_le_one ((BLPlaceAbs.abs P).pos hn)]
  exact hm x hx

open BLFour.FunctionField

omit [Algebra ℚ H] [PlaceTheory F] in
theorem generated (P : Place F H) : Generated P := by
  obtain ⟨t,ht⟩ := P.exists_ord_one
  have hn := P.nonconstant_of_ord_ne (show P.ord t ≠ 0 by omega)
  obtain ⟨A,_,_,hft,hA⟩ := chart hn
  have ht' : P.Reg t := by unfold Place.Reg; omega
  refine ⟨A,A.fg_iff_finiteType.mpr hft,hA.le_O ht',?_⟩
  obtain ⟨m,rfl⟩ := hA.surj ht'
  intro x hx
  obtain ⟨z,d,he⟩ := m.exists_primeCompl_mul_eq_of_integer x ((reg_at m).mp hx)
  have hnv : ¬ (atPrime m).Van (algebraMap A H d.val) :=
    fun hv => d.property ((van_in m _).mp hv)
  have ho : (atPrime m).ord (algebraMap A H d.val) = 0 :=
    le_antisymm (le_of_not_gt (fun h => hnv (Or.inr h))) (reg_in m _)
  refine ⟨algebraMap A H d.val,d.val.property,ho,fun e => hnv (Or.inl e),?_⟩
  rw [he]
  exact z.property

omit [PlaceTheory F] [IsCurve F H] in
theorem order_step [CharZero H] (hreg : ∀ x, P.Reg x → P.Reg (D x))
    (ht : P.ord t = 1) (hdt : D t = 1) {x : H} (hx : P.ord x ≠ 0) :
    D x ≠ 0 ∧ P.ord (D x) = P.ord x - 1 := by
  let n := P.ord x
  have htn : t ≠ 0 := P.ne_zero_of_ord_ne (by rw [ht]; decide)
  have hxn := P.ne_zero_of_ord_ne hx
  let u := x / t ^ n
  have hu : u ≠ 0 := div_ne_zero hxn (zpow_ne_zero _ htn)
  have huo : P.ord u = 0 := by
    rw [show u = x / t^n from rfl, P.ord_div hxn (zpow_ne_zero _ htn),
      P.ord_zpow, ht, mul_one]
    exact sub_self _
  have hu' := hreg u (show P.Reg u from huo.ge)
  have hn : (n : H) ≠ 0 := by exact_mod_cast hx
  have hno : P.ord (n : H) = 0 := by simpa using P.ord_algebraMap (n : F)
  have hlead : u * ((n:H) * t^(n-1)) ≠ 0 :=
    mul_ne_zero hu (mul_ne_zero hn (zpow_ne_zero _ htn))
  have horder : P.ord (u * ((n:H) * t^(n-1))) = n-1 := by
    rw [P.ord_mul hu (mul_ne_zero hn (zpow_ne_zero _ htn)), huo, zero_add,
      P.ord_mul hn (zpow_ne_zero _ htn), hno, zero_add, P.ord_zpow, ht, mul_one]
  have he : D x = u * ((n:H)*t^(n-1)) + t^n * D u := by
    have eq : u*t^n = x := div_mul_cancel₀ _ (zpow_ne_zero _ htn)
    have hh := congrArg D eq
    rw [D.leibniz,D.leibniz_zpow,hdt,zsmul_eq_mul,smul_eq_mul,smul_eq_mul,
      smul_eq_mul] at hh
    rw [← hh]
    ring
  rw [he]
  by_cases hz : D u = 0
  · rw [hz,mul_zero,add_zero]
    exact ⟨hlead,horder⟩
  have hlt : P.ord (u*((n:H)*t^(n-1))) < P.ord (t^n * D u) := by
    rw [horder,P.ord_mul (zpow_ne_zero _ htn) hz,P.ord_zpow,ht,mul_one]
    unfold Place.Reg at hu'
    omega
  exact ⟨P.add_ne_zero_of_ord_ne hlt.ne, (P.ord_add_of_lt hlead hlt).trans horder⟩

end BLJacRegular
end
end

-- BLCanonical
section
namespace BLCanonical

open BLFour Filter
open scoped Classical
noncomputable section

variable {F H : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field H] [Algebra F H]
    [IsCurve F H] [FunctionFieldTheory F] {z : H}

def excess (z : H) (a : Option F) : Divisor F H :=
  fiberDiv z a - ∑ P ∈ (fiberDiv z a).support, Finsupp.single P 1

theorem deg_excess (hz : Nonconstant F z) (a : Option F) :
    deg (excess z a) = (fdeg F z : ℤ) - (fiber z a).ncard := by
  rw [excess, map_sub, map_sum, deg_fiberDiv, ← hz.fiberDiv_support, Set.ncard_coe_finset]
  simp

theorem excess_apply (hz : Nonconstant F z) (a : Option F) (P : Place F H) :
    excess z a P = if P.value z = a then fiberDiv z a P - 1 else 0 := by
  have hm : P ∈ (fiberDiv z a).support ↔ P.value z = a := by
    rw [← Finset.mem_coe, hz.fiberDiv_support]
    rfl
  rw [excess, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  by_cases hp : P.value z = a
  · rw [if_pos hp, Finset.sum_eq_single_of_mem P (hm.mpr hp), Finsupp.single_eq_same]
    exact fun Q _ hq => Finsupp.single_eq_of_ne hq.symm
  · have hn := mt hm.mp hp
    rw [if_neg hp, Finsupp.notMem_support_iff.mp hn, Finset.sum_eq_zero, sub_zero]
    exact fun Q hq => Finsupp.single_eq_of_ne (fun he => hn (he.symm ▸ hq))

theorem total_excess (hz : Nonconstant F z) :
    ∃ D : Divisor F H, 2 * (fdeg F z : ℤ) + 2 * (genus F H : ℤ) - 2 ≤ deg D ∧
      ∀ P : Place F H, D P = fiberDiv z (P.value z) P - 1 := by
  obtain ⟨s, hs⟩ := hurwitz hz
  have hf := eventually_cofinite.mp (generic_fiber hz)
  let t := s ∪ insert (none : Option F) (hf.toFinset.image some)
  refine ⟨∑ a ∈ t, excess z a, ?_, ?_⟩
  · rw [map_sum]
    simp only [deg_excess hz]
    refine hs.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show s ⊆ t from Finset.subset_union_left) ?_)
    intro a _ _
    exact sub_nonneg.mpr (Int.ofNat_le.mpr (hz.ncard_fiber_le a))
  · intro P
    rw [Finsupp.finsetSum_apply]
    by_cases hp : P.value z ∈ t
    · rw [Finset.sum_eq_single_of_mem _ hp, excess_apply hz, if_pos rfl]
      exact fun a _ ha => by rw [excess_apply hz, if_neg ha.symm]
    · rw [Finset.sum_eq_zero (fun a ha => by
        rw [excess_apply hz, if_neg (show P.value z ≠ a from fun h => hp (h.symm ▸ ha))])]
      have hpos : 0 < fiberDiv z (P.value z) P := hz.fiberDiv_pos.mpr rfl
      have hle : fiberDiv z (P.value z) P ≤ 1 := by
        cases e : P.value z with
        | none => exact (hp (by simp [t,e])).elim
        | some b =>
          apply (hz.ncard_fiber_eq_iff (some b)).mp
          by_contra h
          apply hp
          rw [e]
          exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨b, hf.mem_toFinset.mpr h, rfl⟩))
      omega

theorem exists_canonical (hz : Nonconstant F z) :
    ∃ K : Divisor F H, 2 * (genus F H : ℤ) - 2 ≤ deg K ∧
      (∀ P : Place F H, P.Reg z → K P = P.ord (z - algebraMap F H (P.res z)) - 1) ∧
      (∀ P : Place F H, ¬ P.Reg z → K P = P.ord z - 1) := by
  obtain ⟨D, hd, he⟩ := total_excess hz
  refine ⟨D - (poles F z + poles F z), ?_, ?_, ?_⟩
  · rw [map_sub, map_add, deg_poles]
    omega
  · intro P hp
    rw [Finsupp.sub_apply, Finsupp.add_apply, he, P.value_eq_some hp, fiberDiv_some,
      Finsupp.add_apply, poles_apply_eq_zero.mpr hp, divs_apply]
    simp
  · intro P hp
    have hn : P.ord z < 0 := lt_of_not_ge hp
    rw [Finsupp.sub_apply, Finsupp.add_apply, he, P.value_eq_none_iff.mpr hn, fiberDiv,
      poles_apply_of_neg hn]
    omega

end
end BLCanonical
end

-- BLJacSections
section
noncomputable section
namespace BLJacSections
open BLFour BLJacIteration BLJacRegular
variable {F H : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field H]
    [Algebra F H] [Algebra ℚ H] [CharZero H] [IsCurve F H] [FunctionFieldTheory F]

structure Data (F H : Type) [Field F] [Field H] [Algebra F H] [Algebra ℚ H] where
  D : Derivation ℚ H H
  z : H
  K : Divisor F H
  known : ∀ a : F, D (algebraMap F H a) = 0
  active : D z = 1
  positive : 2 ≤ deg K
  plane : ∀ P : Place F H, P.Reg z → K P = P.ord (z - algebraMap F H (P.res z)) - 1
  infinity : ∀ P : Place F H, ¬ P.Reg z → K P = P.ord z - 1

omit [CharZero H] in
theorem data_exists (D : Derivation ℚ H H) (z : H)
    (hc : ∀ a : F, D (algebraMap F H a) = 0) (hz : D z = 1)
    (hg : 2 ≤ genus F H) : ∃ C : Data F H, C.D = D := by
  have hnc : Nonconstant F z := by
    rintro ⟨a,rfl⟩
    rw [hc] at hz
    exact zero_ne_one hz
  obtain ⟨K,hK,hp,hi⟩ := BLCanonical.exists_canonical hnc
  exact ⟨⟨D,z,K,hc,hz,by omega,hp,hi⟩,rfl⟩

namespace Data
variable (C : Data F H) (P : Place F H)

def t (P : Place F H) := P.exists_ord_one.choose

omit [CharZero F] [IsAlgClosed F] [CharZero H] [Algebra ℚ H] [IsCurve F H]
    [FunctionFieldTheory F] in
theorem t_order : P.ord (t P) = 1 := P.exists_ord_one.choose_spec

def g := (C.D (t P))⁻¹
def B := localD C.D (t P)
def A (q : ℕ) := space (q • C.K)

omit [CharZero F] [IsAlgClosed F] [CharZero H] [IsCurve F H] [FunctionFieldTheory F] in
theorem z_ne : Nonconstant F C.z := by
  rintro ⟨a,h⟩
  have he := C.known a
  rw [h,C.active] at he
  exact one_ne_zero he

omit [CharZero H] in
theorem g_ne : C.g P ≠ 0 :=
  inv_ne_zero (uniformizer_max (generated P) C.known C.active (t_order P)).1

omit [CharZero H] in
theorem Bt : C.B P (t P) = 1 :=
  (local_regular (generated P) C.known C.active (t_order P)).1

omit [CharZero H] in
theorem Breg : ∀ y, P.Reg y → P.Reg (C.B P y) :=
  (local_regular (generated P) C.known C.active (t_order P)).2

omit [CharZero F] [IsAlgClosed F] [CharZero H] [IsCurve F H] [FunctionFieldTheory F] in
theorem B_eq (x : H) : C.B P x = C.g P * C.D x := rfl

theorem g_order : P.ord (C.g P) = C.K P := by
  by_cases h : P.Reg C.z
  · have hv := P.van_sub_res h
    have he := (P.van_iff (sub_ne_zero.mpr (C.z_ne.ne _))).mp hv
    have hs := (order_step (C.Breg P) (t_order P) (C.Bt P) he.ne').2
    rw [C.B_eq, map_sub, C.known, C.active, sub_zero, mul_one] at hs
    exact hs.trans (C.plane P h).symm
  · have he : P.ord C.z < 0 := lt_of_not_ge h
    have hs := (order_step (C.Breg P) (t_order P) (C.Bt P) he.ne).2
    rw [C.B_eq, C.active, mul_one] at hs
    exact hs.trans (C.infinity P h).symm

theorem order (q : ℕ) {x : H} (hx : x ≠ 0) :
    P.ord (C.g P ^ q * x) = (q • C.K) P + P.ord x := by
  rw [P.ord_mul (pow_ne_zero _ (C.g_ne P)) hx, P.ord_pow, C.g_order,
    Finsupp.smul_apply,nsmul_eq_mul]

theorem chart_regular (q : ℕ) (x : H) :
    x ∈ C.A q ↔ ∀ p : Place F H, BLPlaceAbs.abs p (C.g p ^ q * x) ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [A,mem_space hx]
  simp only [BLPlaceAbs.reg, Place.Reg, C.order _ _ hx, neg_le_iff_add_nonneg, add_comm]

theorem chart_finite (q : ℕ) (x : H) (hx : x ≠ 0) :
    {p : Place F H | BLPlaceAbs.abs p (C.g p ^ q * x) < 1}.Finite := by
  apply ((q • C.K + divs F x).support.finite_toSet).subset
  intro p hp
  have hu := ((p.van_iff (mul_ne_zero (pow_ne_zero q (C.g_ne p)) hx)).mp
    ((BLPlaceAbs.van _ _).mp hp))
  rw [C.order _ _ hx] at hu
  rw [Finset.mem_coe,Finsupp.mem_support_iff,Finsupp.add_apply,divs_apply]
  exact hu.ne'

def charts : Charts F H (Place F H) C.A where
  v := BLPlaceAbs.abs
  g := C.g
  na := BLPlaceAbs.na
  trivial := BLPlaceAbs.trivial
  regular := C.chart_regular
  support := C.chart_finite
  finite := fun _ => space_finite _

theorem covers : Covers C.charts C.D := by
  have := nonempty_place (K := F) H
  apply BLPlaceAbs.covers _ _ (fun _ => rfl)
  intro p
  exact ⟨t p,show 0 ≤ p.ord (t p) by rw [t_order]; decide, C.Bt p⟩

theorem divide_local (q : ℕ) {x y : H} (hx : x ∈ C.A q) (hy : P.ord y = 1) :
    C.D y ≠ 0 ∧ P.Reg (x / (C.D y)^q) := by
  obtain ⟨hn,ho⟩ := order_step (C.Breg P) (t_order P) (C.Bt P)
    (show P.ord y ≠ 0 by omega)
  rw [C.B_eq] at hn ho
  have hdy := right_ne_zero_of_mul hn
  rw [P.ord_mul (C.g_ne _) hdy,C.g_order,hy,sub_self] at ho
  refine ⟨hdy,?_⟩
  by_cases h : x = 0
  · simp [h]
  rw [P.reg_div_iff h (pow_ne_zero _ hdy),P.ord_pow]
  have hr := (mem_space h).mp hx P
  rw [Finsupp.smul_apply,nsmul_eq_mul] at hr
  rw [show P.ord (C.D y) = -C.K P by omega, mul_neg]
  exact hr

end Data
end BLJacSections
end
end

-- BLTriangular
section
namespace BLTriangular
open Finset

theorem det_unit {K : Type*} [Field K] {a : ℕ} (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (M : Matrix (Fin a) (Fin a) K)
    (hb : ∀ i j, v (M i j) ≤ 1) (hd : ∀ i, v (M i i) = 1)
    (ho : ∀ i j, i < j → v (M i j) < 1) : v M.det = 1 := by
  classical
  let t := fun σ : Equiv.Perm (Fin a) => Equiv.Perm.sign σ • ∏ i, M (σ i) i
  have he : v (t 1) = 1 := by simp [t, map_prod, hd]
  have hs (σ : Equiv.Perm (Fin a)) (hσ : σ ≠ 1) : v (t σ) < v (t 1) := by
    obtain ⟨i, hi⟩ : ∃ i, σ i < i := by
      by_contra! h
      have hall := (sum_eq_sum_iff_of_le (s := univ)
        (fun i _ => show i.val ≤ (σ i).val from h i)).mp
        (Equiv.sum_comp σ Fin.val).symm
      exact hσ (Equiv.ext fun i => Fin.ext (hall i (mem_univ i)).symm)
    rw [he]
    unfold t
    rw [v.map_units_int_smul, map_prod, ← mul_prod_erase _ _ (mem_univ i)]
    exact (mul_le_of_le_one_right (v.nonneg _) (prod_le_one₀
      (fun _ _ => v.nonneg _) (fun _ _ => hb _ _))).trans_lt (ho _ _ hi)
  rw [Matrix.det_apply]
  exact (hv.apply_sum_eq_of_lt t v.map_neg (mem_univ 1) (fun σ _ => hs σ)).trans he

end BLTriangular
end

-- BLJacFree
section
noncomputable section
namespace BLJacSections.Data
open BLFour BLJacIteration BLJacRegular BLJacWronskian
variable {F H : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field H]
    [Algebra F H] [Algebra ℚ H] [CharZero H] [IsCurve F H] [FunctionFieldTheory F]
    (C : Data F H) (P : Place F H) {q a : ℕ}

theorem iterate_order {x : H} (hx : x ≠ 0) (i : ℕ) (hi : (i:ℤ) ≤ P.ord x) :
    iterate (C.B P) i x ≠ 0 ∧ P.ord (iterate (C.B P) i x) = P.ord x - i := by
  induction i with
  | zero => exact ⟨hx,by simp [iterate]⟩
  | succ i ih =>
    obtain ⟨_,ho⟩ := ih (by omega)
    obtain ⟨hn,he⟩ := order_step (C.Breg P) (t_order P) (C.Bt P)
      (show P.ord (iterate (C.B P) i x) ≠ 0 by omega)
    exact ⟨hn,he.trans (by omega)⟩

theorem iter_small {x : H} (hx : x ∈ C.A q) (i : ℕ) :
    BLPlaceAbs.abs P (iterate (C.B P) i (C.g P ^ q * x)) ≤ 1 := by
  induction i with
  | zero => exact (C.chart_regular _ _).mp hx P
  | succ i ih => exact (BLPlaceAbs.reg P _).mpr (C.Breg P _ ((BLPlaceAbs.reg P _).mp ih))

theorem wr_subspace (q a : ℕ) : wrSpace C.D a (C.A q) ≤ C.A (weight a q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  apply (C.chart_regular _ _).mpr
  intro p
  rw [← canonical_change C.D (C.B p) _ (C.B_eq p)]
  simpa [wr] using det_bound (BLPlaceAbs.abs p) (BLPlaceAbs.na p)
    (Matrix.of fun i j : Fin a => iterate (C.B p) i.val (C.g p ^ q * f j))
    (fun _ => 1) (fun i j => C.iter_small p (hf j) i.val)

theorem wr_is_unit (f : Fin a → H) (hf : ∀ i, f i ∈ C.A q)
    (hn : ∀ i, f i ≠ 0) (ho : ∀ i, P.ord (C.g P ^ q * f i) = (i.val:ℤ)) :
    BLPlaceAbs.abs P (C.g P ^ (weight a q) * wr C.D f) = 1 := by
  rw [← canonical_change C.D (C.B P) _ (C.B_eq P)]
  unfold wr
  have hi (i j : Fin a) (hij : i.val ≤ j.val) :=
    C.iterate_order P (mul_ne_zero (pow_ne_zero q (C.g_ne P)) (hn j)) i.val
      (by rw [ho]; exact_mod_cast hij)
  apply BLTriangular.det_unit _ (BLPlaceAbs.na P) _ (fun i j => C.iter_small P (hf j) i.val)
  · intro i
    obtain ⟨hn',he⟩ := hi i i le_rfl
    exact (BLPlaceAbs.unit_iff P _).mpr ⟨hn',he.trans (by rw [ho, sub_self])⟩
  · intro i j hij
    obtain ⟨_,he⟩ := hi i j hij.le
    rw [BLPlaceAbs.van]
    exact Or.inr (by rw [he,ho]; exact sub_pos.mpr (Int.ofNat_lt.mpr hij : (i.val:ℤ) < j.val))

def JetOrders (q a : ℕ) :=
  ∀ p : Place F H, ∀ i : Fin a, ∃ x ∈ C.A q, x ≠ 0 ∧ p.ord (C.g p ^ q * x) = (i.val : ℤ)

theorem free_sections (ha : 0 < a) (hj : C.JetOrders q a) : C.charts.Free q (C.A q) := by
  refine ⟨le_rfl,?_⟩
  intro p
  obtain ⟨x,hx,hn,he⟩ := hj p ⟨0,ha⟩
  exact ⟨x,hx,(BLPlaceAbs.unit_iff _ _).mpr ⟨mul_ne_zero (pow_ne_zero _ (C.g_ne p)) hn,
    by change p.ord (C.g p ^ q * x) = 0; simpa using he⟩⟩

theorem free_wr (hj : C.JetOrders q a) :
    C.charts.Free (weight a q) (wrSpace C.D a (C.A q)) := by
  refine ⟨C.wr_subspace q a,?_⟩
  intro p
  choose f hf hn ho using hj p
  refine ⟨wr C.D f,?_,C.wr_is_unit p f hf hn ho⟩
  exact Submodule.subset_span
    (show wr C.D f ∈ wrSet C.D a (C.A q) from ⟨f,hf,rfl⟩)

theorem eventually_jets :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, C.JetOrders (4*k) (2*k) := by
  obtain ⟨m,h⟩ := section_high (K := F) H
  refine ⟨m.toNat,?_⟩
  intro k hk p i
  let E := Finsupp.single p (i.val : ℤ)
  let B := (4*k) • C.K
  have hd : m ≤ deg (B-E) := by
    rw [map_sub, show deg E = (i.val:ℤ) from deg_single p _]
    unfold B
    rw [map_nsmul,nsmul_eq_mul]
    have he := mul_le_mul_of_nonneg_left C.positive (Int.natCast_nonneg (4*k))
    have hi := i.isLt
    omega
  obtain ⟨x,hx,hn,ho⟩ := h _ hd p
  have hE : 0 ≤ E := Finsupp.single_nonneg.mpr (by omega)
  refine ⟨x,space_mono (sub_le_self B hE) hx,hn,?_⟩
  rw [C.order _ _ hn,ho,Finsupp.sub_apply,show E p = (i.val:ℤ) from Finsupp.single_eq_same]
  unfold B
  ring

omit [CharZero F] [IsAlgClosed F] [CharZero H] in
theorem eventually_rank :
    ∃ k₀ : ℕ, ∀ n ≥ 4*k₀,
      Module.finrank F (C.A n) + genus F H = n*(deg C.K).toNat + 1 := by
  obtain ⟨m,h⟩ := rr_high (K := F) H
  refine ⟨m.toNat,?_⟩
  intro n hn
  have hd : m ≤ deg (n • C.K) := by
    rw [map_nsmul,nsmul_eq_mul]
    have he := mul_le_mul_of_nonneg_left C.positive (Int.natCast_nonneg n)
    omega
  have he := h _ hd
  rw [map_nsmul,nsmul_eq_mul] at he
  change ell (n • C.K) + genus F H = _
  zify
  rw [Int.toNat_of_nonneg (by have := C.positive; omega : 0 ≤ deg C.K)]
  omega

theorem pencils : ∃ k₀, Pencils C.D C.A k₀ := by
  have := nonempty_place (K := F) H
  obtain ⟨m,hm⟩ := C.eventually_rank
  obtain ⟨n,hn⟩ := C.eventually_jets
  refine ⟨m+n+1,C.charts.pencils C.D C.known (genus F H) (deg C.K).toNat _ (by omega)
    (fun j hj => hm j (by omega)) ?_ ?_⟩
  · exact fun k hk => C.free_sections (by omega) (hn k (by omega))
  · exact fun k hk => C.free_wr (hn k (by omega))

end BLJacSections.Data
end
end

-- BLJacAffine
section
noncomputable section
namespace BLJacSections.Data
open BLFour BLFour.FunctionField BLJacInitial IsDedekindDomain
variable {F H : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field H]
    [Algebra F H] [Algebra ℚ H] [CharZero H] [IsCurve F H] [FunctionFieldTheory F]
    (C : Data F H) {u : H} {B : Subalgebra F H}

omit [CharZero H] [Algebra ℚ H] [IsCurve F H] [FunctionFieldTheory F] in
theorem chart_integral (ha : Chart u B) (y : B) : (y:H) ∈ chartRing F u :=
  ha.integral (show u ∈ lineRing F u from Algebra.self_mem_adjoin_singleton F u) y.property

omit [CharZero H] [Algebra ℚ H] [IsCurve F H] [FunctionFieldTheory F] in
theorem local_parameter [IsDedekindDomain B] [IsFractionRing B H]
    (m : HeightOneSpectrum B) : ∃ y : B, (atPrime m).ord (y:H) = 1 := by
  let P := atPrime m
  obtain ⟨w,hw⟩ := P.exists_ord_one
  have hr : P.Reg w := by unfold Place.Reg; omega
  obtain ⟨y,d,he⟩ := m.exists_primeCompl_mul_eq_of_integer w ((reg_at m).mp hr)
  have hnv : ¬ P.Van (algebraMap B H d.val) :=
    fun hv => d.property ((van_in m _).mp hv)
  have ho : P.ord (algebraMap B H d.val) = 0 :=
    le_antisymm (le_of_not_gt (fun h => hnv (Or.inr h))) (reg_in m _)
  have hn : algebraMap B H d.val ≠ 0 := fun e => hnv (Or.inl e)
  refine ⟨y,?_⟩
  change P.ord (algebraMap B H y) = 1
  rw [←he, P.ord_mul (P.ne_zero_of_ord_ne (by omega : P.ord w ≠ 0)) hn,ho,add_zero,hw]

theorem affine (hu : Nonconstant F u) (q : ℕ) {x : H} (hx : x ∈ C.A q) :
    x ∈ moduleOfPowers F C.D u q := by
  obtain ⟨B,_,_,_,ha⟩ := chart hu
  let M := moduleOfPowers F C.D u q
  let I : Ideal B :=
    { carrier := {y | (y:H)*x ∈ M}
      zero_mem' := by simp, add_mem' := by
        intro a b h₁ h₂
        change ((a:H)+(b:H))*x ∈ M
        rw [add_mul]
        exact M.add_mem h₁ h₂
      smul_mem' := by
        intro a b hb
        change ((a:H)*(b:H))*x ∈ M
        rw [mul_assoc]
        exact M.smul_mem (⟨(a:H),chart_integral ha a⟩ : chartRing F u) hb }
  have hi : I = ⊤ := by
    by_contra h
    obtain ⟨J,hJ,hij⟩ := Ideal.exists_le_maximal I h
    let m : HeightOneSpectrum B :=
      ⟨J,hJ.isPrime,Ring.ne_bot_of_isMaximal_of_not_isField hJ ha.not_field⟩
    obtain ⟨y,hy⟩ := local_parameter m
    obtain ⟨hd,hr⟩ := C.divide_local (atPrime m) q hx hy
    obtain ⟨a,d,he⟩ := m.exists_primeCompl_mul_eq_of_integer _ ((reg_at m).mp hr)
    have hM : C.D (y:H) ^ q ∈ M := Submodule.subset_span ⟨_,chart_integral ha y,rfl⟩
    have hM' : (a:H) * C.D (y:H)^q ∈ M :=
      M.smul_mem (⟨(a:H),chart_integral ha a⟩ : chartRing F u) hM
    apply d.property
    apply hij
    change algebraMap B H d.val * x ∈ M
    have eq : algebraMap B H d.val * x = algebraMap B H a * C.D (y:H)^q := by
      rw [←he]
      field_simp
    rw [eq]
    exact hM'
  have h : (1:B) ∈ I := by rw [hi]; trivial
  change (1:H)*x ∈ M at h
  rwa [one_mul] at h

theorem in_charts (q : ℕ) : InCharts C.D C.z q (C.A q) :=
  fun _ hx => ⟨C.affine C.z_ne q hx,C.affine C.z_ne.inv q hx⟩

end BLJacSections.Data
end
end

-- BLHighGenus
section
namespace BLHighGenus
open BLFour BLRowDeriv BLRowCert
noncomputable section

variable {F H J σ : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Field H] [CharZero H] [Algebra F H] [Algebra ℚ H] [IsCurve F H]

theorem strong (D : Derivation ℚ H H) (z : H)
    (hc : ∀ a : F, D (algebraMap F H a) = 0) (hz : D z = 1)
    (hg : 2 ≤ genus F H) : BLHighCert.Strong F D := by
  have := functionFieldTheory F
  obtain ⟨C,hD⟩ := BLJacSections.data_exists D z hc hz hg
  obtain ⟨k,hk⟩ := C.pencils
  rw [← hD]
  exact BLHighCert.strong C.charts hk C.covers C.z (C.in_charts _) (C.in_charts _)

theorem available [Fintype J] [DecidableEq J] (x : σ → H) (j : J → σ)
    (hz : IsTranscendenceBasis F (x ∘ j)) (hj : Fintype.card J = 1)
    (hg : 2 ≤ genus F H) : Available x j hz := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let D := (partialD hz i).restrictScalars ℚ
  refine BLHighCert.to_available (x := x) (j := j) (hz := hz) (D := D) hj i (fun _ => rfl) ?_
  refine strong (F := F) D ((x ∘ j) i) ?_ ?_ hg
  · exact fun a => (partialD hz i).map_algebraMap a
  · change partialD hz i ((x ∘ j) i) = 1
    rw [partial_apply,ite_eq_left rfl]

end
end BLHighGenus
end
