import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part000
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part001

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

open Filter Asymptotics
open scoped ArithmeticFunction.sigma Topology

noncomputable def solutionsBelow (x : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 ⌊x⌋₊).product (Finset.Icc 1 ⌊x⌋₊)).filter fun (a, b) =>
    (↑(a + b) : ℝ) ≤ x ∧ σ 1 a + σ 1 b = σ 1 (a + b)

noncomputable abbrev S (x : ℝ) : ℝ := (solutionsBelow x).card

def Plane.Sextuple.toPrimes (p : Plane.Sextuple) : PrimeTuple :=
  ⟨p.p1.toNat, p.p2.toNat, p.p3.toNat, p.p4.toNat, p.p5.toNat, p.p6.toNat⟩

def Plane.Sextuple.CoordinatesNonnegative (p : Plane.Sextuple) : Prop :=
  0 ≤ p.p1 ∧ 0 ≤ p.p2 ∧ 0 ≤ p.p3 ∧ 0 ≤ p.p4 ∧ 0 ≤ p.p5 ∧ 0 ≤ p.p6

theorem Plane.point_toPrimes_equations (a b c n m : ℤ)
    (h : (Plane.point a b c n m).CoordinatesNonnegative) :
    (Plane.point a b c n m).toPrimes.LiEquations := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  let s := (Plane.point a b c n m).toPrimes
  change s.LiEquations
  have hp :
      15 * (s.p1 : ℤ) * (s.p2 : ℤ) + 31 * (s.p3 : ℤ) * (s.p4 : ℤ) =
        508 * (s.p5 : ℤ) * (s.p6 : ℤ) := by
    simpa only [s, Plane.Sextuple.toPrimes, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
      Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h4, Int.toNat_of_nonneg h5,
      Int.toNat_of_nonneg h6] using Plane.point_product a b c n m
  have hs :
      15 * ((s.p1 : ℤ) + (s.p2 : ℤ)) + 31 * ((s.p3 : ℤ) + (s.p4 : ℤ)) =
        508 * ((s.p5 : ℤ) + (s.p6 : ℤ)) + 462 := by
    simpa only [s, Plane.Sextuple.toPrimes, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
      Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h4, Int.toNat_of_nonneg h5,
      Int.toNat_of_nonneg h6] using Plane.point_sum a b c n m
  constructor
  · exact_mod_cast hp
  · exact_mod_cast hs

def PrimeTuple.IsRealizedBelow (s : PrimeTuple) (x : ℝ) : Prop :=
  s.IsOrderedFresh ∧ (↑(1828800 * s.p5 * s.p6 : ℕ) : ℝ) ≤ x ∧
    ∃ a b c n m : ℤ, (Plane.point a b c n m).CoordinatesNonnegative ∧
      (Plane.point a b c n m).toPrimes = s

theorem realized_equations {s : PrimeTuple} {x : ℝ} (h : s.IsRealizedBelow x) : s.LiEquations := by
  obtain ⟨a, b, c, n, m, hn, hs⟩ := h.2.2
  rw [← hs]
  exact Plane.point_toPrimes_equations a b c n m hn

theorem solution_mem_of_realized {s : PrimeTuple} {x : ℝ} (h : s.IsRealizedBelow x) :
    s.solution ∈ solutionsBelow x := by
  classical
  have he := realized_equations h
  obtain ⟨ha, hb⟩ := PrimeTuple.solution_positive h.1
  have hper := h.2.1
  rw [← PrimeTuple.solution_perimeter he] at hper
  have ha' : (s.solution.1 : ℝ) ≤ x := by
    push_cast at hper
    have : (0 : ℝ) ≤ (s.solution.2 : ℝ) := Nat.cast_nonneg _
    linarith only [hper, this]
  have hb' : (s.solution.2 : ℝ) ≤ x := by
    push_cast at hper
    have : (0 : ℝ) ≤ (s.solution.1 : ℝ) := Nat.cast_nonneg _
    linarith only [hper, this]
  unfold solutionsBelow
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨ha, Nat.le_floor ha'⟩, Finset.mem_Icc.mpr ⟨hb, Nat.le_floor hb'⟩⟩,
    hper, PrimeTuple.solution_sigma h.1 he⟩

theorem card_le_count {F : Finset PrimeTuple} {x : ℝ}
    (hF : ∀ s ∈ F, s.IsRealizedBelow x) : (F.card : ℝ) ≤ S x := by
  have hcard : F.card ≤ (solutionsBelow x).card :=
    Finset.card_le_card_of_injOn PrimeTuple.solution
      (fun s hs => solution_mem_of_realized (hF s hs))
      (fun s hs t ht hst => PrimeTuple.solution_injOn
        ⟨(hF s hs).1, realized_equations (hF s hs)⟩
        ⟨(hF t ht).1, realized_equations (hF t ht)⟩ hst)
  exact_mod_cast hcard

def PlaneCountLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∃ F : Finset PrimeTuple, (∀ s ∈ F, s.IsRealizedBelow x) ∧ c * x * Real.log x ≤ F.card

theorem eventually_arbitrary_linear_lower_bound (h : PlaneCountLowerBound) (M : ℝ) :
    ∀ᶠ x : ℝ in atTop, M * x ≤ S x := by
  obtain ⟨c, hc, hl⟩ := h
  have hlog : ∀ᶠ x : ℝ in atTop, M / c ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (M / c))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlog, hl] with x hxp hxl hxs
  obtain ⟨F, hf, hcard⟩ := hxs
  have hM : M ≤ Real.log x * c := (div_le_iff₀ hc).mp hxl
  calc
    M * x ≤ (Real.log x * c) * x := mul_le_mul_of_nonneg_right hM hxp.le
    _ = c * x * Real.log x := by ring
    _ ≤ F.card := hcard
    _ ≤ S x := card_le_count hf

theorem not_linear_asymptotic_of_plane_count (h : PlaneCountLowerBound) :
    ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) := by
  rintro ⟨c, hc, he⟩
  have hx : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  have hne : ∀ᶠ x : ℝ in atTop, c * x ≠ 0 := hx.mono fun _ hx' => (mul_pos hc hx').ne'
  have hlim := (isEquivalent_iff_tendsto_one hne).mp he
  have hup : ∀ᶠ x : ℝ in atTop, S x / (c * x) < 2 :=
    (tendsto_order.1 hlim).2 2 (by norm_num)
  obtain ⟨x, hxp, hxup, hxlo⟩ := (hx.and (hup.and
    (eventually_arbitrary_linear_lower_bound h (2 * c)))).exists
  have hlt := (div_lt_iff₀ (mul_pos hc hxp)).mp hxup
  exact (not_lt_of_ge hxlo) (by simpa only [mul_assoc] using hlt)

end Jsp000881

end

section
namespace Jsp000881

open Filter Asymptotics
open scoped BigOperators Topology

theorem sum_card_le_card_biUnion_add_sq {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (F : ι → Finset α)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ((F i) ∩ (F j)).card ≤ 1) :
    (∑ i ∈ I, (F i).card) ≤ (I.biUnion F).card + I.card ^ 2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hsub : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ((F a) ∩ (F b)).card ≤ 1 :=
      fun a ha b hb hab => h a (Finset.mem_insert_of_mem ha)
        b (Finset.mem_insert_of_mem hb) hab
    have hinter : ((F i) ∩ (I.biUnion F)).card ≤ I.card := by
      have hcover : (F i) ∩ (I.biUnion F) ⊆ I.biUnion (fun j => F i ∩ F j) := by
        intro a ha
        obtain ⟨hai, haU⟩ := Finset.mem_inter.mp ha
        obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp haU
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hai, haj⟩⟩
      refine (Finset.card_le_card hcover).trans ?_
      simpa using Finset.card_biUnion_le_card_mul I (fun j => F i ∩ F j) 1
        (fun j hj => h i (Finset.mem_insert_self i I) j
          (Finset.mem_insert_of_mem hj) (fun he => hi (he.symm ▸ hj)))
    have hstep := Finset.card_union_add_card_inter (F i) (I.biUnion F)
    have hsq : I.card ^ 2 + I.card ≤ (I.card + 1) ^ 2 := by
      rw [add_sq, mul_one, one_pow]
      omega
    rw [Finset.sum_insert hi, Finset.biUnion_insert, Finset.card_insert_of_notMem hi]
    have hsum := ih hsub
    omega

abbrev PlaneIndex := ℤ × ℤ × ℤ

def sextupleOn (θ : PlaneIndex) (nm : ℤ × ℤ) : Plane.Sextuple :=
  Plane.point θ.1 θ.2.1 θ.2.2 nm.1 nm.2

def ComesFrom (θ : PlaneIndex) (s : PrimeTuple) : Prop :=
  ∃ nm : ℤ × ℤ, (sextupleOn θ nm).CoordinatesNonnegative ∧ (sextupleOn θ nm).toPrimes = s

theorem toPrimes_inj {u v : Plane.Sextuple}
    (hu : u.CoordinatesNonnegative) (hv : v.CoordinatesNonnegative)
    (he : u.toPrimes = v.toPrimes) : u = v := by
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := hu
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := hv
  have h1 := congrArg (fun s : PrimeTuple => (s.p1 : ℤ)) he
  have h2 := congrArg (fun s : PrimeTuple => (s.p2 : ℤ)) he
  have h3 := congrArg (fun s : PrimeTuple => (s.p3 : ℤ)) he
  have h4 := congrArg (fun s : PrimeTuple => (s.p4 : ℤ)) he
  have h5 := congrArg (fun s : PrimeTuple => (s.p5 : ℤ)) he
  have h6 := congrArg (fun s : PrimeTuple => (s.p6 : ℤ)) he
  simp only [Plane.Sextuple.toPrimes, Int.toNat_of_nonneg hu1, Int.toNat_of_nonneg hu2,
    Int.toNat_of_nonneg hu3, Int.toNat_of_nonneg hu4, Int.toNat_of_nonneg hu5,
    Int.toNat_of_nonneg hu6, Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2,
    Int.toNat_of_nonneg hv3, Int.toNat_of_nonneg hv4, Int.toNat_of_nonneg hv5,
    Int.toNat_of_nonneg hv6] at h1 h2 h3 h4 h5 h6
  cases u
  cases v
  congr <;> assumption

private theorem ComesFrom.eq_of_common {θ θ' : PlaneIndex} {s t : PrimeTuple} (hne : θ ≠ θ')
    (hs : ComesFrom θ s) (hs' : ComesFrom θ' s)
    (ht : ComesFrom θ t) (ht' : ComesFrom θ' t) : s = t := by
  obtain ⟨u, hu, hus⟩ := hs
  obtain ⟨u', hu', hus'⟩ := hs'
  obtain ⟨v, hv, hvt⟩ := ht
  obtain ⟨v', hv', hvt'⟩ := ht'
  have he := toPrimes_inj hu hu' (hus.trans hus'.symm)
  have hf := toPrimes_inj hv hv' (hvt.trans hvt'.symm)
  have huu : (u.1, u.2) = (u'.1, u'.2) := Plane.lattice_coordinates_of_eq he
  have hvv : (v.1, v.2) = (v'.1, v'.2) := Plane.lattice_coordinates_of_eq hf
  have huu' : u = u' := huu
  have hvv' : v = v' := hvv
  subst u'
  subst v'
  have hθ : (θ.1, θ.2.1, θ.2.2) ≠ (θ'.1, θ'.2.1, θ'.2.2) := hne
  have huv : u = v := Plane.distinct_planes_at_most_one hθ he hf
  subst v
  exact hus.symm.trans hvt

theorem sum_plane_counts_le_union_add_sq (I : Finset PlaneIndex)
    (F : PlaneIndex → Finset PrimeTuple)
    (hF : ∀ i ∈ I, ∀ s ∈ F i, ComesFrom i s) :
    (∑ i ∈ I, (F i).card) ≤ (I.biUnion F).card + I.card ^ 2 := by
  apply sum_card_le_card_biUnion_add_sq
  intro i hi j hj hne
  apply Finset.card_le_one.mpr
  intro s hs t ht
  obtain ⟨hsi, hsj⟩ := Finset.mem_inter.mp hs
  obtain ⟨hti, htj⟩ := Finset.mem_inter.mp ht
  exact ComesFrom.eq_of_common hne (hF i hi s hsi) (hF j hj s hsj)
    (hF i hi t hti) (hF j hj t htj)

theorem sum_plane_counts_le_S_add_sq (I : Finset PlaneIndex)
    (F : PlaneIndex → Finset PrimeTuple) (x : ℝ)
    (h : ∀ i ∈ I, ∀ s ∈ F i, ComesFrom i s ∧ s.IsRealizedBelow x) :
    (∑ i ∈ I, ((F i).card : ℝ)) ≤ S x + (I.card : ℝ) ^ 2 := by
  have hfinite := sum_plane_counts_le_union_add_sq I F (fun i hi s hs => (h i hi s hs).1)
  have hreal : (∑ i ∈ I, ((F i).card : ℝ)) ≤
      ((I.biUnion F).card : ℝ) + (I.card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum]
    exact_mod_cast hfinite
  have hunion : ((I.biUnion F).card : ℝ) ≤ S x := by
    apply card_le_count
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hs
    exact (h i hi s hsi).2
  exact hreal.trans (add_le_add hunion le_rfl)

end Jsp000881

end

section
open Filter Asymptotics
open scoped ArithmeticFunction.sigma

namespace Jsp000881

noncomputable def originalCount (x : ℝ) : ℝ := by
  classical
  let pairs := (Finset.Icc 1 ⌊x⌋₊).product (Finset.Icc 1 ⌊x⌋₊)
  exact ↑(pairs.filter fun (a, b) =>
    (a : ℝ) + (b : ℝ) ≤ x ∧ σ 1 a + σ 1 b = σ 1 (a + b)).card

theorem originalCount_eq_S : originalCount = S := by
  funext x
  simp only [originalCount, S, solutionsBelow, Nat.cast_add]

def OriginalQuestion : Prop :=
  ∃ c : ℝ, 0 < c ∧ originalCount ~[atTop] (fun x : ℝ => c * x)

theorem originalQuestion_iff :
    OriginalQuestion ↔ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) := by
  unfold OriginalQuestion
  rw [originalCount_eq_S]

end Jsp000881

end
