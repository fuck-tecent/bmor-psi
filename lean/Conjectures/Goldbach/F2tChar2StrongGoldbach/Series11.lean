import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series03
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series08
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series09
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series10
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted for this bundle from SuperPolyChar2.Part63AxisFibers. See entry for licenses and changes.
section Part63AxisFibers
namespace SuperPolyChar2.Part63

open Polynomial GoldbachF2tExp2CorrAux.Part27a1 SuperPolyChar2.Part32a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem axisD_reconstruction (p t F : K[X]) :
    (axisDet p t)^2 * F = p * (axisD t F)^2 + t * (axisD p F)^2 := by
  have hd : axisDet p t = axisD p t := (axisD_eq p t).symm
  rw [hd]
  unfold axisD
  simp only [← derivative_eq_split1K_sq, derivative_mul]
  have hz : p * t * derivative F + p * t * derivative F = 0 := add_self_polyK _
  linear_combination -hz

set_option maxHeartbeats 4000000 in
theorem axisD_pair_injective_of_det {p t : K[X]} (hΔ : axisDet p t ≠ 0) :
    Function.Injective (fun F : K[X] => (axisD p F, axisD t F)) := by
  intro F G h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  apply mul_left_cancel₀ (pow_ne_zero 2 hΔ)
  rw [axisD_reconstruction, axisD_reconstruction, h₁, h₂]

set_option maxHeartbeats 4000000 in
theorem axisD_pair_injective {p t : K[X]} (hp : p.Monic) (hp' : Irreducible p)
    (ht : t.Monic) (ht' : Irreducible t) (hne : p ≠ t) :
    Function.Injective (fun F : K[X] => (axisD p F, axisD t F)) :=
  axisD_pair_injective_of_det (axisDet_ne_zero_of_monic_irred_ne hp hp' ht ht' hne)

set_option maxHeartbeats 4000000 in
theorem axisD_fiber_iff {p F G : K[X]} (hp : Squarefree p) :
    axisD p F = axisD p G ↔ ∃ y : K[X], F = G + p * y^2 := by
  constructor
  · intro h
    have hz : axisD p (F-G) = 0 := by
      rw [CharTwo.sub_eq_add, axisD_add, h, CharTwo.add_self_eq_zero]
    have he : p * (F-G) = (axisE p (F-G))^2 := by
      simpa [hz] using axis_frob_identity p (F-G)
    have hd : p ∣ axisE p (F-G) :=
      (hp.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨_, he.symm⟩
    obtain ⟨y,hy⟩ := hd
    refine ⟨y, ?_⟩
    rw [add_comm, ← sub_eq_iff_eq_add]
    apply mul_left_cancel₀ hp.ne_zero
    rw [he, hy]
    ring
  · rintro ⟨y,rfl⟩
    exact axisD_add_pi_mul_sq p G y

set_option maxHeartbeats 4000000 in
theorem axisD_pair_translate (p t F u v : K[X]) :
    let Y := F + (t * u^2 + p * v^2)
    axisD p Y = axisD p F + axisDet p t * u ∧
      axisD t Y = axisD t F + axisDet p t * v := by
  dsimp only
  rw [← add_assoc]
  constructor
  · rw [axisD_add_pi_mul_sq, axisD_add_other_pi_mul_sq]
  · rw [axisD_add_other_pi_mul_sq, axisD_add_pi_mul_sq, axisDet_symm t p]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axis_shift_mem_degreeLT {p : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (hm : r + 2*m = a + 1) (u : degreeLT K m) :
    p * u.val^2 ∈ degreeLT K a := by
  by_cases hu : u.val = 0
  · simp [hu]
  have hlt := natDegree_lt_of_mem_degreeLTK u.property hu
  apply mem_degreeLTK_of_natDegree_lt
  rw [natDegree_mul hp.ne_zero (pow_ne_zero 2 hu), hp.natDegree_eq, natDegree_pow]
  omega

set_option maxHeartbeats 4000000 in
theorem axisD_monic_fiber_iff {p F G : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (hs : Squarefree p)
    (hm : r + 2*m = a + 1) (hF : IsMonicOfDegree F a) (hG : IsMonicOfDegree G a) :
    axisD p F = axisD p G ↔ ∃ u : degreeLT K m, F = G + p * u.val^2 := by
  rw [axisD_fiber_iff hs]
  constructor
  · rintro ⟨u,hu⟩
    have hmemb : u ∈ degreeLT K m := by
      by_cases h0 : u = 0
      · simp [h0]
      have he : F-G = p * u^2 := by rw [hu, add_sub_cancel_left]
      have ha : a ≠ 0 := by
        intro ha
        subst a
        rw [isMonicOfDegree_zero_iff.mp hF, isMonicOfDegree_zero_iff.mp hG,
          sub_self] at he
        exact mul_ne_zero hp.ne_zero (pow_ne_zero 2 h0) he.symm
      have hlt := hF.natDegree_sub_lt ha hG
      rw [he, natDegree_mul hp.ne_zero (pow_ne_zero 2 h0), hp.natDegree_eq,
        natDegree_pow] at hlt
      exact mem_degreeLTK_of_natDegree_lt (by omega)
    exact ⟨⟨u,hmemb⟩,hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u.val,hu⟩

set_option maxHeartbeats 4000000 in
private theorem split_additive_box {Z W C : Type*} [AddCommGroup Z] [AddCommGroup W]
    [Fintype Z] [Fintype W] [Fintype C] (f : W →+ Z) (hf : Function.Injective f)
    (hcard : Fintype.card C * Fintype.card W = Fintype.card Z) :
    ∃ s : C → Z, ∃ e : C × W ≃ Z, ∀ c w, e (c,w) = s c + f w := by
  classical
  let H := f.range
  let q : Z →+ Z ⧸ H := QuotientAddGroup.mk' H
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective H
  choose rep hrep using hq
  have hz (w : W) : q (f w) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (show f w ∈ H from ⟨w,rfl⟩)
  let φ : (Z ⧸ H) × W → Z := fun z => rep z.1 + f z.2
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change rep i + f u = rep j + f v at h
      have hij := congrArg q h
      rw [map_add, map_add, hrep, hrep, hz, hz, add_zero, add_zero] at hij
      subst j
      exact Prod.ext rfl (hf (add_left_cancel h))
    · intro z
      have hh : z - rep (q z) ∈ H := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change q (z - rep (q z)) = 0
        rw [map_sub, hrep, sub_self]
      obtain ⟨w,hw⟩ := hh
      refine ⟨(q z,w), ?_⟩
      change rep (q z) + f w = z
      rw [hw, add_comm, sub_add_cancel]
  let _ : Fintype (Z ⧸ H) := Fintype.ofSurjective q (QuotientAddGroup.mk'_surjective H)
  let e₀ := Equiv.ofBijective φ hφ
  have hcount := Fintype.card_congr e₀
  rw [Fintype.card_prod] at hcount
  have hc : Fintype.card C = Fintype.card (Z ⧸ H) :=
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos (hcard.trans hcount.symm)
  let k := Fintype.equivOfCardEq hc
  refine ⟨rep ∘ k, (k.prodCongr (Equiv.refl W)).trans e₀, ?_⟩
  intro c w
  rfl

set_option maxHeartbeats 4000000 in
theorem axisD_matched_product {p t : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hΔ : axisDet p t ≠ 0) (hr : 0 < r) (hm : r + 2*m = a + 1) :
    ∃ base : degreeLT K (r-1) → MonicDegK K a,
      ∃ e : degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∀ g u v,
        (e (g,u,v)).val = (base g).val + (t * u.val^2 + p * v.val^2) ∧
        axisD p (e (g,u,v)).val = axisD p (base g).val + axisDet p t * u.val ∧
        axisD t (e (g,u,v)).val = axisD t (base g).val + axisDet p t * v.val := by
  let _ := fintypeDegreeLTK K (r-1)
  let _ := fintypeDegreeLTK K m
  let _ := fintypeDegreeLTK K a
  let f : degreeLT K m × degreeLT K m →+ degreeLT K a := {
    toFun := fun uv => ⟨t * uv.1.val^2 + p * uv.2.val^2,
      (degreeLT K a).add_mem (axis_shift_mem_degreeLT ht hm uv.1)
        (axis_shift_mem_degreeLT hp hm uv.2)⟩
    map_zero' := by
      apply Subtype.ext
      change t * (0 : K[X])^2 + p * (0 : K[X])^2 = 0
      simp
    map_add' := by
      rintro ⟨u,v⟩ ⟨s,w⟩
      apply Subtype.ext
      change t * (u.val+s.val)^2 + p * (v.val+w.val)^2 =
        (t * u.val^2 + p * v.val^2) + (t * s.val^2 + p * w.val^2)
      rw [CharTwo.add_sq, CharTwo.add_sq]
      ring }
  have hf : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨s,w⟩ huv
    have eq := congrArg Subtype.val huv
    change t * u.val^2 + p * v.val^2 = t * s.val^2 + p * w.val^2 at eq
    have h₁ := axisD_pair_translate p t 0 u.val v.val
    have h₂ := axisD_pair_translate p t 0 s.val w.val
    dsimp only at h₁ h₂
    rw [eq] at h₁
    exact Prod.ext
      (Subtype.ext (mul_left_cancel₀ hΔ (add_left_cancel (h₁.1.symm.trans h₂.1))))
      (Subtype.ext (mul_left_cancel₀ hΔ (add_left_cancel (h₁.2.symm.trans h₂.2))))
  have hc : Fintype.card (degreeLT K (r-1)) *
      Fintype.card (degreeLT K m × degreeLT K m) = Fintype.card (degreeLT K a) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK,
      ← pow_add, ← pow_add, show r - 1 + (m + m) = a by omega]
  obtain ⟨s,e,he⟩ := split_additive_box f hf hc
  let ψ := degreeLTEquivMonicDegK K a
  refine ⟨ψ ∘ s, e.trans ψ, ?_⟩
  intro g u v
  simp only [Function.comp_apply, Equiv.trans_apply]
  have hrow : (ψ (e (g,(u,v)))).val = (ψ (s g)).val + (t * u.val^2 + p * v.val^2) := by
    rw [he]
    change X^a + ((s g).val + (t * u.val^2 + p * v.val^2)) = (X^a + (s g).val) + _
    rw [add_assoc]
  rw [hrow]
  exact ⟨rfl, axisD_pair_translate p t (ψ (s g)).val u.val v.val⟩

open Finset
open scoped BigOperators
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem axisD_matched_covariance {p t : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hp' : Irreducible p) (ht' : Irreducible t) (hne : p ≠ t)
    (hr : 0 < r) (hm : r + 2*m = a + 1) :
    ∃ base : degreeLT K (r-1) → MonicDegK K a,
      ∀ (f g : K[X] → ℝ) (c : ℝ),
      (𝔼 F : MonicDegK K a, (f (axisD p F.val) - c) * (g (axisD t F.val) - c)) =
        𝔼 l : degreeLT K (r-1),
          (𝔼 u : degreeLT K m, (f (axisD p (base l).val + axisDet p t * u.val) - c)) *
          (𝔼 v : degreeLT K m, (g (axisD t (base l).val + axisDet p t * v.val) - c)) := by
  classical
  obtain ⟨base,e,he⟩ := axisD_matched_product hp ht
    (axisDet_ne_zero_of_monic_irred_ne hp.monic hp' ht.monic ht' hne) hr hm
  refine ⟨base, ?_⟩
  intro f g c
  refine axis_covariance_of_product_fibers
    (X := MonicDegK K a) (G := degreeLT K (r-1)) (U := degreeLT K m) (V := degreeLT K m)
    univ univ univ univ c
    (fun F : MonicDegK K a => f (axisD p F.val))
    (fun F : MonicDegK K a => g (axisD t F.val))
    (fun (l : degreeLT K (r-1)) (u : degreeLT K m) => f (axisD p (base l).val + axisDet p t * u.val))
    (fun (l : degreeLT K (r-1)) (v : degreeLT K m) => g (axisD t (base l).val + axisDet p t * v.val))
    e ?_ ?_
  · simpa only [univ_product_univ, coe_univ] using e.bijective.bijOn_univ
  · intro l _ u _ v _
    exact ⟨congrArg f (he l u v).2.1, congrArg g (he l u v).2.2⟩

set_option maxHeartbeats 4000000 in
theorem axisD_matched_row_equiv {p t : K[X]} {r a m k : ℕ}
    (hp : IsMonicOfDegree p r) (hs : Squarefree p)
    (hr : 0 < r) (hm : r + 2*m = a + 1) (hk : r + a = 2*k+1)
    (base : degreeLT K (r-1) → MonicDegK K a)
    (e : degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K a)
    (he : ∀ g u v, (e (g,u,v)).val = (base g).val + (t * u.val^2 + p * v.val^2)) :
    ∃ row : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k,
      ∀ g u, (row (g,u)).val = axisD p (base g).val + axisDet p t * u.val := by
  let F (z : degreeLT K (r-1) × degreeLT K m) := e (z.1, z.2, 0)
  have hF (z) : IsMonicOfDegree (F z).val a := ⟨(F z).property.2, (F z).property.1⟩
  have hrow (z) : (axisD p (F z).val).Monic ∧ (axisD p (F z).val).natDegree = k := by
    have hd : (p * (F z).val).natDegree = 2*k+1 := (hp.mul (hF z)).natDegree_eq.trans hk
    have hh := axisD_monic_and_deg_of_odd_prod hp.monic (hF z).monic hd
    exact ⟨hh.1,hh.2.1⟩
  let R : degreeLT K (r-1) × degreeLT K m → MonicDegK K k :=
    fun z => ⟨axisD p (F z).val,hrow z⟩
  have hi : Function.Injective R := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have hD : axisD p (F (i,u)).val = axisD p (F (j,v)).val := congrArg Subtype.val h
    obtain ⟨w,hw⟩ := (axisD_monic_fiber_iff hp hs hm (hF (i,u)) (hF (j,v))).mp hD
    have hmatch : e (i,u,0) = e (j,v,w) := by
      apply Subtype.ext
      change (e (i,u,0)).val = (e (j,v,0)).val + p * w.val^2 at hw
      rw [hw, he, he]
      simp [add_assoc]
    have hij := e.injective hmatch
    exact Prod.ext (Prod.mk.inj hij).1 (Prod.mk.inj (Prod.mk.inj hij).2).1
  have hcard : Fintype.card (degreeLT K (r-1) × degreeLT K m) =
      Fintype.card (MonicDegK K k) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_monicDegK,
      ← pow_add, show r-1+m=k by omega]
  refine ⟨Equiv.ofBijective R ((Fintype.bijective_iff_injective_and_card R).mpr ⟨hi,hcard⟩), ?_⟩
  intro g u
  change axisD p (e (g,u,0)).val = _
  rw [he]
  exact (axisD_pair_translate p t (base g).val u.val (0 : degreeLT K m).val).1

set_option maxHeartbeats 4000000 in
theorem axisD_matched_projections {p t : K[X]} {r a m k : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hr : 0 < r) (hm : r + 2*m = a + 1) (hk : r + a = 2*k+1) :
    ∃ base : degreeLT K (r-1) → MonicDegK K a,
      ∃ e : degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∃ row col : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k,
      ∀ l u v,
        (e (l,u,v)).val = (base l).val + (t * u.val^2 + p * v.val^2) ∧
        axisD p (e (l,u,v)).val = (row (l,u)).val ∧
        axisD t (e (l,u,v)).val = (col (l,v)).val ∧
        (row (l,u)).val = axisD p (base l).val + axisDet p t * u.val ∧
        (col (l,v)).val = axisD t (base l).val + axisDet p t * v.val := by
  obtain ⟨base,e,he⟩ := axisD_matched_product hp ht hΔ hr hm
  obtain ⟨row,hrow⟩ := axisD_matched_row_equiv (t := t) hp hsp hr hm hk base e
    (fun l u v => (he l u v).1)
  let e' := ((Equiv.refl (degreeLT K (r-1))).prodCongr
    (Equiv.prodComm (degreeLT K m) (degreeLT K m))).trans e
  obtain ⟨col,hcol⟩ := axisD_matched_row_equiv (t := p) ht hst hr hm hk base e'
    (fun l u v => (he l v u).1.trans (congrArg ((base l).val + ·) (add_comm _ _)))
  refine ⟨base,e,row,col,?_⟩
  intro l u v
  have hx := hcol l v
  rw [axisDet_symm t p] at hx
  exact ⟨(he l u v).1, (he l u v).2.1.trans (hrow l u).symm,
    (he l u v).2.2.trans hx.symm, hrow l u, hx⟩

end SuperPolyChar2.Part63

end Part63AxisFibers

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisPair. See entry for licenses and changes.
section Part63CompactAxisPair
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a
open scoped Classical
noncomputable section
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


variable {K : Type*} [Field K] [Fintype K] {r a m k : ℕ}
  {p t Δ : K[X]}

set_option maxHeartbeats 4000000 in
private theorem axis_pair_energy_full {I : Type*} [Fintype I]
    (R : I × degreeLT K m ≃ MonicDegK K k)
    (hR : ∀ i z, (R (i,z)).val = (R (i,0)).val + Δ*z.val) (f : K[X] → ℂ) :
    (∑ U : MonicDegK K k, ‖∑ z : degreeLT K m, f (U.val+Δ*z.val)‖^2) =
      (qK K:ℝ)^m * ∑ i : I, ‖∑ z : degreeLT K m, f (R (i,z)).val‖^2 := by
  have ht (i : I) (y : degreeLT K m) :
      (∑ z : degreeLT K m, f ((R (i,y)).val + Δ*z.val)) =
        ∑ z : degreeLT K m, f (R (i,z)).val := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft y) (fun z => f (R (i,z)).val))
    refine sum_congr rfl fun z _ => ?_
    change f ((R (i,y)).val + Δ*z.val) = f (R (i,y+z)).val
    rw [hR i y, hR i (y+z)]
    change f _ = f ((R (i,0)).val + Δ*(y.val+z.val))
    rw [mul_add, add_assoc]
  rw [← R.sum_comp (fun U => ‖∑ z : degreeLT K m, f (U.val+Δ*z.val)‖^2),
    Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [ht i]
  rw [sum_const, card_univ, card_degreeLTK, nsmul_eq_mul, Nat.cast_pow]

set_option maxHeartbeats 4000000 in
theorem compact_axis_row_energy_eq {I J : Type*} [Fintype I] [Fintype J]
    (R : I × degreeLT K m ≃ MonicDegK K k)
    (S : J × degreeLT K m ≃ MonicDegK K k)
    (hR : ∀ i z, (R (i,z)).val = (R (i,0)).val + Δ*z.val)
    (hS : ∀ i z, (S (i,z)).val = (S (i,0)).val + Δ*z.val)
    (f : K[X] → ℂ) :
    (∑ i : I, ‖∑ z : degreeLT K m, f (R (i,z)).val‖^2) =
      ∑ i : J, ‖∑ z : degreeLT K m, f (S (i,z)).val‖^2 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  exact mul_left_cancel₀ (pow_pos hq m).ne'
    ((axis_pair_energy_full R hR f).symm.trans (axis_pair_energy_full S hS f))

set_option maxHeartbeats 4000000 in
private theorem axis_pair_energy_normalize {I : Type*} [Fintype I]
    (R : I × degreeLT K m ≃ MonicDegK K k) (f : K[X] → ℂ) :
    (∑ i : I, ‖∑ z : degreeLT K m, f (R (i,z)).val‖^2) =
      (qK K:ℝ)^(2*m) * ∑ i : I,
        ‖(∑ z : degreeLT K m, f (R (i,z)).val) / (qK K:ℂ)^m‖^2 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, mul_comm 2 m, pow_mul,
    mul_div_cancel₀ _ (pow_pos (pow_pos hq m) _).ne']

set_option maxHeartbeats 4000000 in
private theorem axis_pair_scalar {U V : Type*} [Fintype U] [Fintype V] (a : U → ℂ) (b : V → ℂ) :
    2 * (∑ u, ∑ v, (a u * star (b v)).re) ≤ ‖∑ u, a u‖^2 + ‖∑ v, b v‖^2 := by
  have h (z w : ℂ) : 2*(z*star w).re ≤ ‖z‖^2+‖w‖^2 := by
    have hr := Complex.re_le_norm (z*star w)
    rw [norm_mul,norm_star] at hr
    nlinarith only [hr,sq_nonneg (‖z‖-‖w‖)]
  have he : (∑ u, ∑ v, (a u*star (b v)).re) =
      ((∑ u, a u)*star (∑ v, b v)).re := by
    rw [star_sum, sum_mul_sum, Complex.re_sum]
    simp_rw [Complex.re_sum]
  rw [he]
  exact h _ _

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem compact_axis_pair_covariance
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (f g : K[X] → ℂ)
    (R S : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k)
    (hR : ∀ i z, (R (i,z)).val = (R (i,0)).val + axisDet p t*z.val)
    (hS : ∀ i z, (S (i,z)).val = (S (i,0)).val + axisDet p t*z.val) :
    2 * (∑ X : MonicDegK K a, (f (axisD p X.val) * star (g (axisD t X.val))).re) ≤
      (qK K:ℝ)^(2*m) *
        ((∑ i, ‖(∑ z, f (R (i,z)).val) / (qK K:ℂ)^m‖^2) +
         (∑ i, ‖(∑ z, g (S (i,z)).val) / (qK K:ℂ)^m‖^2)) := by
  obtain ⟨base,e,row,col,he⟩ := axisD_matched_projections hp ht hsp hst hΔ hr hm hk
  have hrw : ∀ i z, (row (i,z)).val = (row (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i z 0).2.2.2.1, (he i 0 0).2.2.2.1]
    simp
  have hcl : ∀ i z, (col (i,z)).val = (col (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i 0 z).2.2.2.2, (he i 0 0).2.2.2.2]
    simp
  rw [mul_add, ← axis_pair_energy_normalize R f, ← axis_pair_energy_normalize S g,
    compact_axis_row_energy_eq R row hR hrw f, compact_axis_row_energy_eq S col hS hcl g,
    ← e.sum_comp (fun X => (f (axisD p X.val) * star (g (axisD t X.val))).re),
    Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  simp_rw [fun u v => (he i u v).2.1, fun u v => (he i u v).2.2.1]
  exact axis_pair_scalar (fun z => f (row (i,z)).val) (fun z => g (col (i,z)).val)

end
end SuperPolyChar2.Part63

end Part63CompactAxisPair

-- Adapted for this bundle from SuperPolyChar2.Part63ConductorCongruence. See entry for licenses and changes.
section Part63ConductorCongruence
namespace SuperPolyChar2.Part63
open Polynomial GoldbachF2tExp2CorrAux.Part27a1 SuperPolyChar2.Part32a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def longConductor (π s Q e U : K[X]) : K[X] :=
  s * Q * U + axisD (π * Q) e

set_option maxHeartbeats 4000000 in
theorem longConductor_eq_axisD (π s Q e Z : K[X]) :
    longConductor π s Q e (axisD π Z) = axisD (π * Q) (s^2 * Q * Z + e) := by
  unfold longConductor
  rw [axisD_add]
  congr 1
  have he : π * Q * (s^2 * Q * Z) =
      (s * Q * axisE π Z)^2 + X * (s * Q * axisD π Z)^2 := by
    linear_combination (s * Q)^2 * axis_frob_identity π Z
  change _ = split1K (π * Q * (s^2 * Q * Z))
  rw [he, split1K_frob]

set_option maxHeartbeats 4000000 in
theorem longConductor_congr {s Q M e a h : K[X]} (π U : K[X])
    (hlift : M * e = s^2 * Q * a + h) :
    Q ∣ M * (longConductor π s Q e U)^2 - π * derivative Q * h := by
  refine ⟨M * s^2 * Q * U^2 + M * (derivative π * e + π * derivative e) +
    π * derivative Q * s^2 * a, ?_⟩
  unfold longConductor axisD
  rw [CharTwo.add_sq, ← derivative_eq_split1K_sq, derivative_mul, derivative_mul]
  linear_combination (π * derivative Q) * hlift

set_option maxHeartbeats 4000000 in
theorem longConductor_coprime {π s Q M e a h : K[X]} (U : K[X])
    (hlift : M * e = s^2 * Q * a + h) (hsq : Squarefree Q)
    (hπ : IsCoprime Q π) (hh : IsCoprime Q h) :
    IsCoprime Q (longConductor π s Q e U) := by
  have hd : IsCoprime Q (derivative Q) := PerfectField.separable_iff_squarefree.mpr hsq
  obtain ⟨w, hw⟩ := longConductor_congr π U hlift
  have hu := ((hπ.mul_right hd).mul_right hh).add_mul_left_right w
  rw [add_comm _ (Q * w), ← sub_eq_iff_eq_add.mp hw] at hu
  rw [sq] at hu
  exact hu.of_mul_right_right.of_mul_right_right

set_option maxHeartbeats 4000000 in
theorem longConductor_ratio {π₀ π s Q M₀ M e₀ e a₀ a h U₀ U : K[X]}
    (hlift₀ : M₀ * e₀ = s^2 * Q * a₀ + h) (hlift : M * e = s^2 * Q * a + h)
    (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hclass : Q ∣ longConductor π s Q e U - longConductor π₀ s Q e₀ U₀) :
    Q ∣ π * M₀ - π₀ * M := by
  have hd : IsCoprime Q (derivative Q) := PerfectField.separable_iff_squarefree.mpr hsq
  apply (hd.mul_right hh).dvd_of_dvd_mul_right
  obtain ⟨b₀, hb₀⟩ := longConductor_congr π₀ U₀ hlift₀
  obtain ⟨b, hb⟩ := longConductor_congr π U hlift
  obtain ⟨z, hz⟩ := hclass
  refine ⟨M * b₀ - M₀ * b +
    M * M₀ * (longConductor π s Q e U + longConductor π₀ s Q e₀ U₀) * z, ?_⟩
  linear_combination M * hb₀ - M₀ * hb +
    M * M₀ * (longConductor π s Q e U + longConductor π₀ s Q e₀ U₀) * hz

set_option maxHeartbeats 4000000 in
theorem longConductor_shared_dvd {π s Q₀ Q₁ e₀ e₁ U P : K[X]}
    (h₀ : P ∣ longConductor π s Q₀ e₀ U) (h₁ : P ∣ longConductor π s Q₁ e₁ U) :
    P ∣ Q₁ * axisD (π * Q₀) e₀ - Q₀ * axisD (π * Q₁) e₁ := by
  have he : Q₁ * axisD (π * Q₀) e₀ - Q₀ * axisD (π * Q₁) e₁ =
      Q₁ * longConductor π s Q₀ e₀ U - Q₀ * longConductor π s Q₁ e₁ U := by
    unfold longConductor
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h₀ Q₁) (dvd_mul_of_dvd_right h₁ Q₀)

set_option maxHeartbeats 4000000 in
theorem longConductor_offdiag_ne {π s Q₀ Q₁ M e₀ a h : K[X]} {d : ℕ} (e₁ : K[X])
    (hlift : M * e₀ = s^2 * Q₀ * a + h)
    (h₀ : IsMonicOfDegree Q₀ d) (h₁ : IsMonicOfDegree Q₁ d) (hne : Q₀ ≠ Q₁)
    (hsq : Squarefree Q₀) (hπ : IsCoprime Q₀ π) (hh : IsCoprime Q₀ h) :
    Q₁ * axisD (π * Q₀) e₀ - Q₀ * axisD (π * Q₁) e₁ ≠ 0 := by
  have hc : IsCoprime Q₀ (axisD (π * Q₀) e₀) := by
    simpa [longConductor] using longConductor_coprime 0 hlift hsq hπ hh
  intro he
  have hd : Q₀ ∣ Q₁ := hc.dvd_of_dvd_mul_right ⟨_, sub_eq_zero.mp he⟩
  exact hne (eq_of_monic_of_dvd_of_natDegree_le h₀.monic h₁.monic hd
    (le_of_eq (h₁.natDegree_eq.trans h₀.natDegree_eq.symm))).symm

set_option maxHeartbeats 4000000 in
theorem lowConductor_shared_dvd {π s₀ Q₀ s₁ Q₁ a b U P : K[X]}
    (h₀ : P ∣ longConductor π s₀ Q₀ a U) (h₁ : P ∣ longConductor π s₁ Q₁ b U) :
    P ∣ s₁ * Q₁ * axisD (π * Q₀) a + s₀ * Q₀ * axisD (π * Q₁) b := by
  have he : s₁ * Q₁ * axisD (π * Q₀) a + s₀ * Q₀ * axisD (π * Q₁) b =
      s₁ * Q₁ * longConductor π s₀ Q₀ a U - s₀ * Q₀ * longConductor π s₁ Q₁ b U := by
    rw [← CharTwo.sub_eq_add]
    unfold longConductor
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem sq_deriv_factor (A B : K[X]) :
    derivative (A^2 * B) = A^2 * derivative B := by
  rw [derivative_mul, sq A, derivative_mul, mul_comm (derivative A) A,
    (add_self_polyK), zero_mul, zero_add]

set_option maxHeartbeats 4000000 in
theorem lowConductor_det_sq {s₀ Q₀ s₁ Q₁ a b h : K[X]} (π : K[X])
    (hlift : s₁^2 * Q₁ * a + s₀^2 * Q₀ * b = h) :
    (s₁ * Q₁ * axisD (π * Q₀) a + s₀ * Q₀ * axisD (π * Q₁) b)^2 =
      derivative (π * (Q₀ * Q₁ * h)) := by
  have he : π * (Q₀ * Q₁ * h) =
      (s₁ * Q₁)^2 * (π * Q₀ * a) + (s₀ * Q₀)^2 * (π * Q₁ * b) := by
    rw [← hlift]
    ring
  rw [he, map_add, sq_deriv_factor, sq_deriv_factor, CharTwo.add_sq,
    mul_pow (s₁ * Q₁), mul_pow (s₀ * Q₀)]
  unfold axisD
  rw [← derivative_eq_split1K_sq, ← derivative_eq_split1K_sq]

set_option maxHeartbeats 4000000 in
theorem lowConductor_det_ne {π s₀ Q₀ s₁ Q₁ a b h : K[X]}
    (hlift : s₁^2 * Q₁ * a + s₀^2 * Q₀ * b = h)
    (hi : Irreducible π) (hc : IsCoprime π (Q₀ * Q₁ * h)) :
    s₁ * Q₁ * axisD (π * Q₀) a + s₀ * Q₀ * axisD (π * Q₁) b ≠ 0 := by
  have hd : IsCoprime π (derivative π) :=
    PerfectField.separable_iff_squarefree.mpr hi.squarefree
  have hu : IsCoprime π (derivative (π * (Q₀ * Q₁ * h))) := by
    rw [derivative_mul]
    exact (hd.mul_right hc).add_mul_left_right _
  rw [← lowConductor_det_sq π hlift] at hu
  intro he
  rw [he, zero_pow (by decide : 2 ≠ 0)] at hu
  exact hi.not_isUnit (hu.isUnit_of_dvd (dvd_zero π))

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem ratioWithQuotient_finite {p₀ M₀ Q : K[X]} (r l : ℕ) (hQ : Q ≠ 0) :
    Finite (RatioWithQuotient p₀ M₀ Q r l) := by
  let _ := fintypeMonicDegK K r
  let _ := fintypeMonicDegK K l
  let code : RatioWithQuotient p₀ M₀ Q r l → MonicDegK K r × MonicDegK K l :=
    fun t => (⟨t.val.1, t.property.1.monic, t.property.1.natDegree_eq⟩,
      ⟨t.val.2.1, t.property.2.1.monic, t.property.2.1.natDegree_eq⟩)
  apply Finite.of_injective code
  intro x y hxy
  have hp : x.val.1 = y.val.1 := congrArg (fun t => t.1.val) hxy
  have hM : x.val.2.1 = y.val.2.1 := congrArg (fun t => t.2.val) hxy
  have hB : x.val.2.2 = y.val.2.2 := by
    apply mul_left_cancel₀ hQ
    rw [← x.property.2.2, ← y.property.2.2, hp, hM]
  exact Subtype.ext (Prod.ext hp (Prod.ext hM hB))

set_option maxHeartbeats 4000000 in
theorem longConductor_multiplicity_le {ι : Type*} {s Q h : K[X]} {r l : ℕ}
    (π M e a U : ι → K[X]) (i₀ : ι)
    (hp : ∀ i, IsMonicOfDegree (π i) r) (hm : ∀ i, IsMonicOfDegree (M i) l)
    (hc : IsCoprime (π i₀) (M i₀)) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hlift : ∀ i, M i * e i = s^2 * Q * a i + h)
    (hclass : ∀ i, Q ∣ longConductor (π i) s Q (e i) (U i) -
      longConductor (π i₀) s Q (e i₀) (U i₀))
    (hinj : Function.Injective (fun i => (π i, M i))) :
    Nat.card ι ≤ Fintype.card K ^ (r + l - Q.natDegree) := by
  classical
  have hdet (i : ι) : Q ∣ π i * M i₀ - π i₀ * M i :=
    longConductor_ratio (hlift i₀) (hlift i) hsq hh (hclass i)
  choose w hw using hdet
  let code : ι → RatioWithQuotient (π i₀) (M i₀) Q r l :=
    fun i => ⟨(π i, M i, w i), hp i, hm i, hw i⟩
  have hc₁ : Function.Injective code := by
    intro i j hij
    exact hinj (congrArg (fun t => (t.val.1, t.val.2.1)) hij)
  let _ := ratioWithQuotient_finite (p₀ := π i₀) (M₀ := M i₀) r l hsq.ne_zero
  exact (Nat.card_le_card_of_injective code hc₁).trans
    (ratio_multiplicity_le (hp i₀) (hm i₀) hc hsq.ne_zero)

end SuperPolyChar2.Part63

end Part63ConductorCongruence

-- Adapted for this bundle from SuperPolyChar2.Part52DyadicModel. See entry for licenses and changes.
section Part52DyadicModel
namespace SuperPolyChar2.Part52DyadicModel

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part52LocalDensity Part52BinMoments Part52ProductEnvelope
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def lo (z j : ℕ) : ℕ := z/2^(j+1)+1
set_option maxHeartbeats 4000000 in
def hi (z j : ℕ) : ℕ := z/2^j

set_option maxHeartbeats 4000000 in
noncomputable def bin (h : K[X]) (z j : ℕ) : Finset K[X] :=
  densityPrimes h z ∩ primeBand K (lo z j) (hi z j)

set_option maxHeartbeats 4000000 in
noncomputable def badProbability (P : K[X]) : ℝ :=
  1/((qK K:ℝ)^P.natDegree-1)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem supported_meta {h P : K[X]} {z : ℕ} (hp : P∈ densityPrimes h z) :
    1≤ P.natDegree ∧ P.natDegree≤ z ∧ P∈ monicIrredFinsetK K P.natDegree := by
  obtain ⟨d,hd,hP⟩ := mem_biUnion.mp (mem_filter.mp hp).1
  have dp := (mem_monicIrredFinsetK_iff.mp hP).2.2
  rw [dp]
  exact ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,hP⟩

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem bin_iff {h P : K[X]} {z j : ℕ} :
    P∈ bin h z j ↔ P∈ densityPrimes h z ∧ lo z j≤ P.natDegree ∧ P.natDegree≤ hi z j := by
  constructor
  · intro hp
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp (mem_inter.mp hp).2
    have dp := (mem_monicIrredFinsetK_iff.mp hP).2.2
    rw [dp]
    exact ⟨(mem_inter.mp hp).1,(mem_Icc.mp hd).1,(mem_Icc.mp hd).2⟩
  · rintro ⟨hp,hl,hh⟩
    exact mem_inter.mpr ⟨hp,mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨hl,hh⟩,
      (supported_meta hp).2.2⟩⟩

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem bins_partition (h : K[X]) (z : ℕ) :
    (range (z+1)).biUnion (bin h z) = densityPrimes h z := by
  classical
  ext P
  constructor
  · intro hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact (bin_iff.mp hj).1
  · intro hp
    obtain ⟨dp,dz,_⟩ := supported_meta hp
    have witness : z/2^(z+1)< P.natDegree := by
      rw [Nat.div_eq_of_lt (Nat.lt_two_pow_self.trans
        (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : z< z+1)))]
      omega
    let H : ∃ j : ℕ, z/2^(j+1)< P.natDegree := ⟨z,witness⟩
    let j := Nat.find H
    have jz : j≤ z := Nat.find_min' H witness
    have jl : lo z j≤ P.natDegree := Nat.find_spec H
    have ju : P.natDegree≤ hi z j := by
      cases ej : j with
      | zero => simp [hi,dz]
      | succ i =>
        have hne := Nat.find_min H (show i< j by omega)
        exact le_of_not_gt hne
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),bin_iff.mpr ⟨hp,jl,ju⟩⟩

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem bins_disjoint (h : K[X]) (z : ℕ) {i j : ℕ} (hne : i≠j) :
    Disjoint (bin h z i) (bin h z j) := by
  have H {u v : ℕ} (lt : u< v) : Disjoint (bin h z u) (bin h z v) := by
    apply disjoint_left.mpr
    intro P hp hq
    have low := (bin_iff.mp hp).2.1
    have up := (bin_iff.mp hq).2.2
    have bound : hi z v≤ z/2^(u+1) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
    dsimp [lo] at low
    omega
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact H hh
  · exact (H hh).symm

set_option maxHeartbeats 4000000 in
theorem bin_mass (h : K[X]) (z j : ℕ) :
    (∑ P∈ bin h z j,badProbability P)≤3 := by
  by_cases hl : lo z j≤ hi z j
  · have ratio : hi z j≤2*lo z j := by
      unfold hi lo
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      omega
    exact degree_bin_mass h z (lo z j) (hi z j) (Nat.succ_le_succ (Nat.zero_le _)) hl ratio
  · have e : bin h z j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      exact hl ((bin_iff.mp hP).2.1.trans (bin_iff.mp hP).2.2)
    simp [e]

set_option maxHeartbeats 4000000 in
theorem bin_model_gap (h : K[X]) (z k : ℕ) :
    let J := range (z+1)
    let L j := expect (bin h z j) badProbability (fun v => binLower v (k+j))
    let U j := expect (bin h z j) badProbability (fun v => binUpper v (k+j))
    let E := (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k+2)
    densityProduct h z ≤ upper J U ∧
      gap J L U ≤ densityProduct h z * Real.exp E * E := by
  classical
  have non (P : K[X]) : 0≤ badProbability P := by
    unfold badProbability
    apply div_nonneg (by norm_num)
    exact sub_nonneg.mpr (one_le_pow₀ (by linarith [qK_cast_ge_two (K:=K)]))
  have half (j : ℕ) (_ : j∈ range (z+1)) (P : K[X]) (hp : P∈ bin h z j) :
      badProbability P≤1/2 := by
    have big : (4:ℝ)≤(qK K:ℝ)^P.natDegree := by
      exact_mod_cast (mem_filter.mp (bin_iff.mp hp).1).2.2
    unfold badProbability
    apply (div_le_iff₀ (by linarith : 0<(qK K:ℝ)^P.natDegree-1)).mpr
    linarith only [big]
  have H := dyadic_model_gap (range (z+1)) (bin h z) badProbability k
    (by norm_num : (0:ℝ)≤3) non half (fun j _ => bin_mass h z j)
  have V : (∏ j∈ range (z+1), ∏ P∈ bin h z j, (1-badProbability P)) = densityProduct h z := by
    rw [←prod_biUnion (fun i _ j _ hne => bins_disjoint h z hne),bins_partition]
    rfl
  dsimp only at H ⊢
  rw [V] at H
  norm_num at H
  exact H

set_option maxHeartbeats 4000000 in
theorem lower_model_positive {h : K[X]} (h0 : h≠0) {z k : ℕ}
    (hz : max 2 (h.natDegree+1)≤ z)
    (small : let E := (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k+2); Real.exp E*E≤1/2) :
    let J := range (z+1)
    let L j := expect (bin h z j) badProbability (fun v => binLower v (k+j))
    let U j := expect (bin h z j) badProbability (fun v => binUpper v (k+j))
    Real.exp (-(Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+16))/(2*(z:ℝ))
      ≤ upper J U-gap J L U := by
  dsimp only at small ⊢
  obtain ⟨hU,hgap⟩ := bin_model_gap h z k
  have low := (density_bounds h0 hz).1
  have zpos : 0<(z:ℝ) := by exact_mod_cast (show 0< z by omega)
  have V0 : 0≤ densityProduct h z := (div_nonneg (Real.exp_pos _).le zpos.le).trans low
  let E := (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k+2)
  have scale : densityProduct h z * Real.exp E * E ≤ densityProduct h z*(1/2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left small V0
  have ghalf := hgap.trans scale
  have denom (x : ℝ) : x/(2*(z:ℝ)) = (x/(z:ℝ))/2 := by ring
  rw [denom]
  linarith only [low,hU,ghalf]

set_option maxHeartbeats 4000000 in
private theorem dyadic_sum (k r : ℕ) :
    (∑ j∈ range r, ((k+j+1:ℕ):ℝ)/(2:ℝ)^j)≤2*((k:ℝ)+2) := by
  induction r generalizing k with
  | zero => simp; positivity
  | succ r ih =>
    rw [sum_range_succ']
    have tail :
        (∑ j∈ range r, ((k+(j+1)+1:ℕ):ℝ)/(2:ℝ)^(j+1)) =
          (1/2:ℝ)*∑ j∈ range r, ((k+1+j+1:ℕ):ℝ)/(2:ℝ)^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [pow_succ,show k+(j+1)+1=k+1+j+1 by omega]
      ring
    rw [tail]
    simp only [pow_zero,div_one,Nat.cast_add,Nat.cast_one] at ⊢
    have H := ih (k+1)
    push_cast at H
    linarith only [H]

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem dyadic_support_degree (h : K[X]) (z k : ℕ) (A : Finset K[X])
    (sub : A⊆ densityPrimes h z)
    (cap : ∀ j∈ range (z+1), (A∩bin h z j).card≤2*(k+j)+2) :
    (∑ P∈ A,P.natDegree)≤4*(k+2)*z := by
  classical
  let J := range (z+1)
  let S (j : ℕ) := A∩bin h z j
  have part : J.biUnion S=A := by
    ext P
    constructor
    · intro hp
      obtain ⟨j,_,hh⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hh).1
    · intro hp
      have H : P∈ J.biUnion (bin h z) := by rw [show J.biUnion (bin h z)=_ from bins_partition h z]; exact sub hp
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp H
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hp,hh⟩⟩
  have split : (∑ P∈ A,P.natDegree) = ∑ j∈ J, ∑ P∈ S j,P.natDegree := by
    rw [←part,Finset.sum_biUnion]
    intro i _ j _ hne
    exact (bins_disjoint h z hne).mono inter_subset_right inter_subset_right
  have termBound (j) (hj : j∈ J) : (∑ P∈ S j,P.natDegree)≤(2*(k+j)+2)*hi z j := by
    calc
      _ ≤ ∑ _P∈ S j,hi z j := sum_le_sum (fun P hP =>
        (bin_iff.mp (mem_inter.mp hP).2).2.2)
      _ = (S j).card*hi z j := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (cap j hj)
  have castHi (j) : (hi z j:ℝ)≤(z:ℝ)/(2:ℝ)^j := by
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^j)).mpr
    exact_mod_cast Nat.div_mul_le_self z (2^j)
  rw [split]
  apply (sum_le_sum termBound).trans
  have r : ((∑ j∈ J,(2*(k+j)+2)*hi z j : ℕ):ℝ) ≤ (4:ℝ)*((k:ℝ)+2)*(z:ℝ) := by
    push_cast
    calc
      _ ≤ ∑ j∈ J, (2*(k+j)+2:ℝ)*((z:ℝ)/(2:ℝ)^j) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (castHi j) (by positivity))
      _ = (2*(z:ℝ))*∑ j∈ J, ((k+j+1:ℕ):ℝ)/(2:ℝ)^j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; push_cast; ring
      _ ≤ (2*(z:ℝ))*(2*((k:ℝ)+2)) :=
        mul_le_mul_of_nonneg_left (dyadic_sum k (z+1)) (by positivity)
      _ = _ := by ring
  exact_mod_cast r

end SuperPolyChar2.Part52DyadicModel

end Part52DyadicModel

-- Adapted for this bundle from SuperPolyChar2.Part52BernoulliBins. See entry for licenses and changes.
section Part52BernoulliBins
namespace SuperPolyChar2.Part52BernoulliBins
open Finset Part52BinMoments Part52BinExpansion Part52ProductEnvelope
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem mass_factor {ι J : Type*} (js : Finset J) (B : J→Finset ι)
    (disj : ∀ j∈ js, ∀ k∈ js, j≠k → Disjoint (B j) (B k))
    (A : Finset ι) (sub : A⊆ js.biUnion B) (p : ι→ℝ) :
    (∏ j∈ js,bernoulliMass (B j) (A∩B j) p) = bernoulliMass (js.biUnion B) A p := by
  have e1 : js.biUnion (fun j => A∩B j) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hj).1
    · intro hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp (sub hx)
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hx,hxj⟩⟩
  have e2 : js.biUnion (fun j => B j \ (A∩B j)) = js.biUnion B \ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
      obtain ⟨hxj,hn⟩ := mem_sdiff.mp hxj
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,hxj⟩,
        fun hx => hn (mem_inter.mpr ⟨hx,hxj⟩)⟩
    · intro hx
      obtain ⟨h,hn⟩ := mem_sdiff.mp hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨hxj,fun H => hn (mem_inter.mp H).1⟩⟩
  unfold bernoulliMass
  rw [prod_mul_distrib]
  have m1 : (∏ j∈ js,∏ x∈ A∩B j,p x) = ∏ x∈ A,p x := by
    rw [←prod_biUnion (fun j hj k hk hne =>
      (disj j hj k hk hne).mono inter_subset_right inter_subset_right),e1]
  have m2 : (∏ j∈ js,∏ x∈ B j \ (A∩B j),(1-p x)) = ∏ x∈ js.biUnion B \ A,(1-p x) := by
    rw [←prod_biUnion (fun j hj k hk hne =>
      (disj j hj k hk hne).mono sdiff_subset sdiff_subset),e2]
  exact congrArg₂ (·*·) m1 m2

set_option maxHeartbeats 4000000 in
theorem expect_product {ι J : Type*} (js : Finset J) (B : J→Finset ι)
    (disj : ∀ j∈ js, ∀ k∈ js, j≠k → Disjoint (B j) (B k))
    (p : ι→ℝ) (f : J→Finset ι→ℝ) :
    (∑ A∈(js.biUnion B).powerset,bernoulliMass (js.biUnion B) A p*
      ∏ j∈ js,f j (A∩B j)) =
    ∏ j∈ js,∑ A∈(B j).powerset,bernoulliMass (B j) A p*f j A := by
  rw [expand_bins js B disj]
  apply sum_congr rfl
  intro A hA
  rw [prod_mul_distrib,mass_factor js B disj A (mem_powerset.mp hA)]

set_option maxHeartbeats 4000000 in
theorem expect_gap {ι J : Type*} (js : Finset J) (B : J→Finset ι)
    (disj : ∀ j∈ js, ∀ k∈ js, j≠k → Disjoint (B j) (B k))
    (p : ι→ℝ) (L U : J→Finset ι→ℝ) :
    (∑ A∈(js.biUnion B).powerset,bernoulliMass (js.biUnion B) A p*
      gap js (fun j => L j (A∩B j)) (fun j => U j (A∩B j))) =
    gap js (fun j => ∑ A∈(B j).powerset,bernoulliMass (B j) A p*L j A)
      (fun j => ∑ A∈(B j).powerset,bernoulliMass (B j) A p*U j A) := by
  classical
  have gap_eq (L U : J→ℝ) : gap js L U =
      ∑ j∈ js,(upper js U-upper js (fun i => if i=j then L i else U i)) := by
    have H := lower_as_replacements js L U
    linarith only [H]
  simp_rw [gap_eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  unfold upper
  rw [expect_product js B disj p U]
  rw [show (∑ A∈(js.biUnion B).powerset,
    bernoulliMass (js.biUnion B) A p * ∏ i∈ js,(if i=j then L i (A∩B i) else U i (A∩B i))) =
      ∏ i∈ js,∑ A∈(B i).powerset,bernoulliMass (B i) A p*(if i=j then L i A else U i A) from
      expect_product js B disj p (fun i A => if i=j then L i A else U i A)]
  congr 1
  apply prod_congr rfl
  intro i _
  by_cases hij : i=j <;> simp [hij]

end SuperPolyChar2.Part52BernoulliBins

end Part52BernoulliBins

-- Adapted for this bundle from SuperPolyChar2.Part52BernoulliTilt. See entry for licenses and changes.
section Part52BernoulliTilt
namespace SuperPolyChar2.Part52BernoulliTilt
open Finset Part52BinMoments
open scoped Classical

set_option maxHeartbeats 4000000 in
def normalizer (p t : ℝ) : ℝ := (1-p)+p*t
set_option maxHeartbeats 4000000 in
noncomputable def tilted (p t : ℝ) : ℝ := p*t/normalizer p t

set_option maxHeartbeats 4000000 in
theorem tilted_compl {p t : ℝ} (hn : normalizer p t≠0) :
    1-tilted p t = (1-p)/normalizer p t := by
  unfold tilted
  field_simp
  unfold normalizer
  ring

set_option maxHeartbeats 4000000 in
theorem mass_tilt {ι : Type*} (S A : Finset ι) (p t : ι→ℝ)
    (sub : A⊆ S) (hn : ∀ i∈ S, normalizer (p i) (t i)≠0) :
    bernoulliMass S A p*(∏ i∈ A,t i) =
      (∏ i∈ S,normalizer (p i) (t i)) *
      bernoulliMass S A (fun i => tilted (p i) (t i)) := by
  unfold bernoulliMass
  have part : (∏ i∈ S\A,normalizer (p i) (t i)) *
      (∏ i∈ A,normalizer (p i) (t i)) = ∏ i∈ S,normalizer (p i) (t i) :=
    prod_sdiff sub
  have e1 : (∏ i∈ A,normalizer (p i) (t i)) *
      (∏ i∈ A,tilted (p i) (t i)) = ∏ i∈ A,(p i*t i) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    unfold tilted
    field_simp [hn i (sub hi)]
  have e2 : (∏ i∈ S\A,normalizer (p i) (t i)) *
      (∏ i∈ S\A,(1-tilted (p i) (t i))) = ∏ i∈ S\A,(1-p i) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have h := hn i (mem_sdiff.mp hi).1
    rw [tilted_compl h]
    field_simp [h]
  rw [←part]
  calc
    _ = (∏ i∈ A,(p i*t i))*(∏ i∈ S\A,(1-p i)) := by rw [prod_mul_distrib]; ring
    _ = _ := by rw [←e1,←e2]; ac_rfl

set_option maxHeartbeats 4000000 in
theorem sum_tilt {ι : Type*} (S : Finset ι) (p t : ι→ℝ)
    (hn : ∀ i∈ S, normalizer (p i) (t i)≠0) (f : Finset ι→ℝ) :
    (∑ A∈ S.powerset, bernoulliMass S A p*(∏ i∈ A,t i)*f A) =
      (∏ i∈ S,normalizer (p i) (t i)) *
      ∑ A∈ S.powerset, bernoulliMass S A (fun i => tilted (p i) (t i))*f A := by
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [mass_tilt S A p t (mem_powerset.mp hA) hn,mul_assoc]

set_option maxHeartbeats 4000000 in
theorem normalizer_mul_compl {p t : ℝ} (hn : normalizer p t≠0) :
    normalizer p t*(1-tilted p t)=1-p := by
  rw [tilted_compl hn]
  field_simp

set_option maxHeartbeats 4000000 in
theorem normalized_all_good {ι : Type*} (S : Finset ι) (p t : ι→ℝ)
    (hn : ∀ i∈ S, normalizer (p i) (t i)≠0) :
    (∏ i∈ S,normalizer (p i) (t i))*(∏ i∈ S,(1-tilted (p i) (t i))) =
      ∏ i∈ S,(1-p i) := by
  rw [←prod_mul_distrib]
  exact prod_congr rfl (fun i hi => normalizer_mul_compl (hn i hi))

set_option maxHeartbeats 4000000 in
theorem residue_tilt (Q : ℝ) (hQ : 4≤ Q) :
    tilted (1/Q) ((Q-1)/(Q-2)) = 1/(Q-1) := by
  have h0 : Q≠0 := by linarith
  have h1 : Q-1≠0 := by linarith
  have h2 : Q-2≠0 := by linarith
  have N : normalizer (1/Q) ((Q-1)/(Q-2))≠0 := by
    unfold normalizer
    have H : 0≤(1/Q)*((Q-1)/(Q-2)) :=
      mul_nonneg (div_nonneg (by norm_num) (by linarith))
        (div_nonneg (by linarith) (by linarith))
    have J : 1/Q<1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  unfold tilted
  apply (div_eq_div_iff N h1).mpr
  unfold normalizer
  field_simp [h0,h1,h2]; ring

set_option maxHeartbeats 4000000 in
theorem joint_bound {ι : Type*} (S : Finset ι) (p t : ι→ℝ)
    (p0 : ∀ i∈ S, 0≤ p i) (p1 : ∀ i∈ S, p i≤1)
    (hn : ∀ i∈ S, 0< normalizer (p i) (t i))
    (G W : Finset ι→ℝ) (V E : ℝ) (V0 : 0≤ V)
    (G0 : ∀ A∈ S.powerset, 0≤ G A)
    (upper : ∀ A∈ S.powerset, W A≤ V*(∏ i∈ A,t i))
    (gap : (∑ A∈ S.powerset, bernoulliMass S A (fun i => tilted (p i) (t i))*G A) ≤
      (∏ i∈ S,(1-tilted (p i) (t i)))*E) :
    (∑ A∈ S.powerset, bernoulliMass S A p*G A*W A) ≤
      V*(∏ i∈ S,(1-p i))*E := by
  let Z := ∏ i∈ S,normalizer (p i) (t i)
  have Z0 : 0≤ Z := prod_nonneg fun i hi => (hn i hi).le
  have L : (∑ A∈ S.powerset, bernoulliMass S A p*G A*W A) ≤
      V*∑ A∈ S.powerset, bernoulliMass S A p*(∏ i∈ A,t i)*G A := by
    rw [mul_sum]
    apply sum_le_sum
    intro A hA
    have A0 : 0≤ bernoulliMass S A p := by
      unfold bernoulliMass
      exact mul_nonneg (prod_nonneg fun i hi => p0 i (mem_powerset.mp hA hi))
        (prod_nonneg fun i hi => sub_nonneg.mpr (p1 i (mem_sdiff.mp hi).1))
    exact (mul_le_mul_of_nonneg_left (upper A hA) (mul_nonneg A0 (G0 A hA))).trans_eq (by ring)
  rw [sum_tilt S p t (fun i hi => (hn i hi).ne') G] at L
  have R := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gap Z0) V0
  apply (L.trans R).trans_eq
  rw [←mul_assoc Z,normalized_all_good S p t (fun i hi => (hn i hi).ne')]
  ring

end SuperPolyChar2.Part52BernoulliTilt

end Part52BernoulliTilt

-- Adapted for this bundle from SuperPolyChar2.Part52JointBinBound. See entry for licenses and changes.
section Part52JointBinBound
namespace SuperPolyChar2.Part52JointBinBound
open Finset Part52BinMoments Part52ProductEnvelope Part52BernoulliBins Part52BernoulliTilt
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def modelUpper {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (p : ι→ℝ) (k : ℕ) : ℝ :=
  upper J (fun j => expect (B j) p (fun t => binUpper t (k+j)))

set_option maxHeartbeats 4000000 in
noncomputable def rate (C : ℝ) (k : ℕ) : ℝ :=
  let E := (4/3:ℝ)*Real.exp (4*C)*(1/2:ℝ)^(2*k+2)
  Real.exp E*E

set_option maxHeartbeats 4000000 in
noncomputable def rawGap {ι : Type*} (J : Finset ℕ)
    (B : ℕ→Finset ι) (k : ℕ) (A : Finset ι) : ℝ :=
  gap J (fun j => binLower (A∩B j).card (k+j))
    (fun j => binUpper (A∩B j).card (k+j))

set_option maxHeartbeats 4000000 in
theorem upper_le {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι) (p : ι→ℝ)
    (k : ℕ) {C : ℝ} (C0 : 0≤ C) (p0 : ∀ i,0≤ p i)
    (half : ∀ j∈ J,∀ i∈ B j,p i≤1/2)
    (mass : ∀ j∈ J,(∑ i∈ B j,p i)≤ C) :
    modelUpper J B p k ≤ (∏ j∈ J,∏ i∈ B j,(1-p i))*(1+rate C k) := by
  let V j := ∏ i∈ B j,(1-p i)
  let L j := expect (B j) p (fun t => binLower t (k+j))
  let U j := expect (B j) p (fun t => binUpper t (k+j))
  have spec (j) (hj : j∈ J) := bin_model_spec (B j) p (k+j) p0
    (fun i hi => (half j hj i hi).trans (by norm_num))
  have V0 (j) (hj : j∈ J) : 0≤ V j := prod_nonneg
    (fun i hi => sub_nonneg.mpr ((half j hj i hi).trans (by norm_num)))
  have B1 := (bracket J L V U V0 (fun j hj => (spec j hj).2.1)
    (fun j hj => (spec j hj).1)).1
  have G : gap J L U≤(∏ j∈ J,V j)*rate C k := by
    simpa only [rate,mul_assoc] using (dyadic_model_gap J B p k C0 p0 half mass).2
  change upper J U ≤ (∏ j∈ J,V j)*(1+rate C k)
  rw [mul_add,mul_one]
  linarith only [B1,G]

set_option maxHeartbeats 4000000 in
theorem rawGap_nonneg {ι : Type*} (J : Finset ℕ)
    (B : ℕ→Finset ι) (k : ℕ) (A : Finset ι) :
    0≤ rawGap J B k A := by
  unfold rawGap gap
  apply sum_nonneg
  intro j _
  have H (i : ℕ) := bonferroni_bin (A∩B i).card (k+i)
  refine mul_nonneg (sub_nonneg.mpr ((H j).1.trans (H j).2.1)) ?_
  apply prod_nonneg
  intro i _
  apply le_trans _ (H i).2.1
  split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
theorem expected_rawGap_le {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (disj : ∀ j∈ J,∀ k∈ J,j≠k → Disjoint (B j) (B k)) (p : ι→ℝ)
    (k : ℕ) {C : ℝ} (C0 : 0≤ C) (p0 : ∀ i,0≤ p i)
    (half : ∀ j∈ J,∀ i∈ B j,p i≤1/2)
    (mass : ∀ j∈ J,(∑ i∈ B j,p i)≤ C) :
    (∑ A∈(J.biUnion B).powerset,bernoulliMass (J.biUnion B) A p*rawGap J B k A) ≤
      (∏ i∈ J.biUnion B,(1-p i))*rate C k := by
  unfold rawGap
  rw [expect_gap J B disj p (fun j A => binLower A.card (k+j))
    (fun j A => binUpper A.card (k+j))]
  change gap J (fun j => expect (B j) p (fun t => binLower t (k+j)))
    (fun j => expect (B j) p (fun t => binUpper t (k+j))) ≤ _
  rw [prod_biUnion disj]
  simpa only [rate,mul_assoc] using (dyadic_model_gap J B p k C0 p0 half mass).2

set_option maxHeartbeats 4000000 in
noncomputable def outProb {ι : Type*} (A : Finset ι) (w : ι→ℝ) (i : ι) : ℝ :=
  if i∈ A then 0 else w i

set_option maxHeartbeats 4000000 in
noncomputable def tiltFactor {ι : Type*} (T : Finset ι) (w : ι→ℝ) (i : ι) : ℝ :=
  if i∈ T then (1-w i)⁻¹ else 1

set_option maxHeartbeats 4000000 in
private theorem conditional_survival {ι : Type*} (T A : Finset ι) (w : ι→ℝ)
    (h : ∀ i∈ T,w i≤1/2) :
    (∏ i∈ T,(1-outProb A w i)) =
      (∏ i∈ T,(1-w i))*(∏ i∈ A,tiltFactor T w i) := by
  have e : (∏ i∈ A,tiltFactor T w i) =
      ∏ i∈ T,(if i∈ A then (1-w i)⁻¹ else 1) := by
    calc
      _ = ∏ i∈ A∩T,tiltFactor T w i := by
        symm
        apply prod_subset inter_subset_left
        intro i hi hn
        have hT : i∉ T := fun ht => hn (mem_inter.mpr ⟨hi,ht⟩)
        simp [tiltFactor,hT]
      _ = ∏ i∈ A∩T,(if i∈ A then (1-w i)⁻¹ else 1) := by
        apply prod_congr rfl
        intro i hi
        simp [tiltFactor,(mem_inter.mp hi).1,(mem_inter.mp hi).2]
      _ = _ := by
        apply prod_subset inter_subset_right
        intro i hi hn
        have hA : i∉ A := fun ha => hn (mem_inter.mpr ⟨ha,hi⟩)
        simp [hA]
  rw [e,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have nz : 1-w i≠0 := by linarith [h i hi]
  by_cases a : i∈ A
  · simp [outProb,a,nz]
  · simp [outProb,a]

set_option maxHeartbeats 4000000 in
theorem conditional_gap_bound {ι : Type*}
    (J I : Finset ℕ) (B O : ℕ→Finset ι)
    (dB : ∀ j∈ J,∀ k∈ J,j≠k → Disjoint (B j) (B k))
    (dO : ∀ j∈ I,∀ k∈ I,j≠k → Disjoint (O j) (O k))
    (p w : ι→ℝ) (k depth : ℕ) {C H : ℝ} (C0 : 0≤ C) (H0 : 0≤ H)
    (p0 : ∀ i,0≤ p i) (ph : ∀ i∈ J.biUnion B,p i≤1/2)
    (w0 : ∀ i,0≤ w i) (wh : ∀ i∈ I.biUnion O,w i≤1/2)
    (wm : ∀ j∈ I,(∑ i∈ O j,w i)≤ H)
    (t0 : ∀ i, 0≤ tilted (p i) (tiltFactor (I.biUnion O) w i))
    (th : ∀ j∈ J,∀ i∈ B j,tilted (p i) (tiltFactor (I.biUnion O) w i)≤1/2)
    (tm : ∀ j∈ J,(∑ i∈ B j,tilted (p i) (tiltFactor (I.biUnion O) w i))≤ C) :
    (∑ A∈(J.biUnion B).powerset,bernoulliMass (J.biUnion B) A p*rawGap J B k A*
      modelUpper I O (outProb A w) depth) ≤
    ((∏ i∈ I.biUnion O,(1-w i))*(1+rate H depth))*
      (∏ i∈ J.biUnion B,(1-p i))*rate C k := by
  let S := J.biUnion B
  let T := I.biUnion O
  let t := tiltFactor T w
  let V := (∏ i∈ T,(1-w i))*(1+rate H depth)
  have r0 : 0≤ rate H depth := by unfold rate; positivity
  have V0 : 0≤ V := mul_nonneg
    (prod_nonneg (fun i hi => sub_nonneg.mpr ((wh i hi).trans (by norm_num)))) (by linarith)
  have tn (i) : 0≤ t i := by
    unfold t tiltFactor
    split_ifs with hi
    · exact inv_nonneg.mpr (sub_nonneg.mpr ((wh i hi).trans (by norm_num)))
    · norm_num
  have normal (i) (hi : i∈ S) : 0< normalizer (p i) (t i) := by
    unfold normalizer
    have pz := mul_nonneg (p0 i) (tn i)
    have hh := ph i hi
    linarith
  have upper (A : Finset ι) (_ : A∈ S.powerset) :
      modelUpper I O (outProb A w) depth≤ V*(∏ i∈ A,t i) := by
    have low (i : ι) : 0≤ outProb A w i := by
      unfold outProb
      split_ifs
      · exact le_rfl
      · exact w0 i
    have leq (i : ι) : outProb A w i≤ w i := by
      unfold outProb
      split_ifs
      · exact w0 i
      · exact le_rfl
    have B1 := upper_le I O (outProb A w) depth H0 low
      (fun j hj i hi => (leq i).trans (wh i (mem_biUnion.mpr ⟨j,hj,hi⟩)))
      (fun j hj => (sum_le_sum (fun i _ => leq i)).trans (wm j hj))
    rw [←prod_biUnion dO,conditional_survival T A w wh] at B1
    exact B1.trans_eq (by unfold V t; ring)
  exact joint_bound S p t (fun i _ => p0 i) (fun i hi => (ph i hi).trans (by norm_num))
    normal (rawGap J B k) (fun A => modelUpper I O (outProb A w) depth) V (rate C k) V0
    (fun A _ => rawGap_nonneg J B k A) upper
    (expected_rawGap_le J B dB (fun i => tilted (p i) (t i)) k C0 t0 th tm)

end SuperPolyChar2.Part52JointBinBound

end Part52JointBinBound

-- Adapted for this bundle from SuperPolyChar2.Part63RayLabelRecovery. See entry for licenses and changes.
section Part63RayLabelRecovery
namespace SuperPolyChar2.Part63
open Polynomial GoldbachF2tExp2CorrAux.Part27a1 SuperPolyChar2.Part32a
open SuperPolyChar2.Part53HayesUnits

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
noncomputable def axisRayData (R : K[X]) (δ : ℕ) {L : ℕ} (P : MonicDegK K L) :
    AdjoinRoot R × oneUnits (K := K) δ :=
  (AdjoinRoot.mk R P.val, reverseUnit δ P.property.1)

set_option maxHeartbeats 4000000 in
theorem axisRayData_eq_iff {R : K[X]} {L m δ : ℕ}
    (hR : R ≠ 0) (hlen : L = R.natDegree + m + δ) (P P' : MonicDegK K L) :
    axisRayData R δ P = axisRayData R δ P' ↔
      ∃ z : degreeLT K m, P.val - P'.val = R * z.val := by
  constructor
  · intro h
    obtain ⟨hfin, hhi⟩ := Prod.mk.inj h
    obtain ⟨z,hz⟩ := AdjoinRoot.mk_eq_mk.mp hfin
    have he : AdjoinRoot.mk (powerMod (K := K) δ) P.val.reverse =
        AdjoinRoot.mk (powerMod (K := K) δ) P'.val.reverse := by
      rw [← reverseUnit_coe δ P.property.1, ← reverseUnit_coe δ P'.property.1, hhi]
    refine ⟨⟨z,?_⟩,hz⟩
    by_cases hz₀ : z = 0
    · simp [hz₀]
    apply mem_degreeLTK_of_natDegree_lt
    by_contra! hbad
    let j := (R * z).natDegree
    have hj : j = R.natDegree + z.natDegree := natDegree_mul hR hz₀
    have hc : P.val.coeff j = P'.val.coeff j := by
      by_cases hjL : j ≤ L
      · have hw := Part53HayesPhase.coeff_eq_of_trunc he (show L-j ≤ δ by omega)
        rwa [coeff_reverse, coeff_reverse, P.property.2, P'.property.2,
          revAt_le (Nat.sub_le L j), Nat.sub_sub_self hjL] at hw
      · rw [coeff_eq_zero_of_natDegree_lt (show P.val.natDegree < j by
          rw [P.property.2]; omega), coeff_eq_zero_of_natDegree_lt
          (show P'.val.natDegree < j by rw [P'.property.2]; omega)]
    have hc₀ : (R*z).coeff j = 0 := by rw [← hz, coeff_sub, hc, sub_self]
    exact (leadingCoeff_ne_zero.mpr (mul_ne_zero hR hz₀)) ((coeff_natDegree).symm.trans hc₀)
  · rintro ⟨z,hz⟩
    apply Prod.ext
    · exact AdjoinRoot.mk_eq_mk.mpr ⟨z.val,hz⟩
    · apply Subtype.ext
      apply Units.ext
      change (((reverseUnit δ P.property.1).val : (Trunc K δ)ˣ) : Trunc K δ) =
        (((reverseUnit δ P'.property.1).val : (Trunc K δ)ˣ) : Trunc K δ)
      rw [reverseUnit_coe, reverseUnit_coe, AdjoinRoot.mk_eq_mk]
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [coeff_sub, coeff_reverse, coeff_reverse, P.property.2, P'.property.2,
        revAt_le (show i ≤ L by omega), ← coeff_sub, hz]
      by_cases hz₀ : z.val = 0
      · simp [hz₀]
      apply coeff_eq_zero_of_natDegree_lt
      have hlt := natDegree_lt_of_mem_degreeLTK z.property hz₀
      rw [natDegree_mul hR hz₀]
      omega

variable [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem longConductor_coset_of_ray {π s Q e g R Δ U U' : K[X]} {c : K}
    {L m δ : ℕ} {P P' : MonicDegK K L}
    (hs : s * Q ≠ 0) (hR : R ≠ 0) (hlen : L = R.natDegree + m + δ)
    (hmod : g * R = s * Q * Δ * C c)
    (hc : longConductor π s Q e U = g * P.val)
    (hc' : longConductor π s Q e U' = g * P'.val)
    (hray : axisRayData R δ P = axisRayData R δ P') :
    ∃ z : degreeLT K m, U - U' = Δ * z.val := by
  obtain ⟨z,hz⟩ := (axisRayData_eq_iff hR hlen P P').mp hray
  refine ⟨c • z,?_⟩
  change U - U' = Δ * (c • z.val)
  rw [Polynomial.smul_eq_C_mul]
  apply mul_left_cancel₀ hs
  calc
    s * Q * (U - U') =
        longConductor π s Q e U - longConductor π s Q e U' := by
          unfold longConductor
          ring
    _ = g * R * z.val := by rw [hc,hc',← mul_sub,hz,mul_assoc]
    _ = s * Q * (Δ * (C c * z.val)) := by rw [hmod]; ring

set_option maxHeartbeats 4000000 in
abbrev RayAxis (Δ : K[X]) (r : ℕ) :=
  {b : K[X] × K[X] // IsMonicOfDegree b.1 r ∧ Irreducible b.1 ∧
    IsMonicOfDegree b.2 r ∧ axisDet b.1 b.2 = Δ}

set_option maxHeartbeats 4000000 in
theorem rayAxis_fst_injective (Δ : K[X]) (r : ℕ) :
    Function.Injective (fun b : RayAxis Δ r => b.val.1) := by
  rintro ⟨⟨p,t⟩,hp,hi,ht,hd⟩ ⟨⟨p',t'⟩,_,_,ht',hd'⟩ heq
  change p = p' at heq
  subst p'
  have hdet : axisD p t = axisD p t' := by
    rw [axisD_eq, axisD_eq]
    exact hd.trans hd'.symm
  exact Subtype.ext (Prod.ext rfl (axis_eq_of_axisD_eq hp hi ht ht' hdet))

section ActualLabels

variable {Γ : Type*} {r k l L m δ : ℕ} {s Q h g R Δ : K[X]} {c : K}

set_option maxHeartbeats 4000000 in
abbrev RayLabel (Δ : K[X]) (r : ℕ) (Γ : Type*) := RayAxis Δ r × K[X] × Γ

set_option maxHeartbeats 4000000 in
theorem rayLabel_rows {n : ℕ}
    (hd : Δ ≠ 0) (hr : 0 < r) (hm : r + 2*m = n + 1) (hk : r + n = 2*k+1) :
    ∃ row : RayAxis Δ r → (degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k),
    ∃ E : RayAxis Δ r →
          (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K n),
      (∀ b i u v, axisD b.val.1 (E b (i,u,v)).val = (row b (i,u)).val) ∧
      (∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val) := by
  classical
  have hex (b : RayAxis Δ r) :
      ∃ row : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k,
      ∃ E : degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K n,
        (∀ i u v, axisD b.val.1 (E (i,u,v)).val = (row (i,u)).val) ∧
        (∀ i z, (row (i,z)).val = (row (i,0)).val + Δ * z.val) := by
    obtain ⟨hp,hi,ht,hΔ⟩ := b.property
    have hn : axisDet b.val.1 b.val.2 ≠ 0 := by rw [hΔ]; exact hd
    obtain ⟨base,E,hE⟩ := axisD_matched_product hp ht hn hr hm
    obtain ⟨row,hrow⟩ := axisD_matched_row_equiv (t := b.val.2) hp hi.squarefree
      hr hm hk base E (fun i u v => (hE i u v).1)
    refine ⟨row,E,?_,?_⟩
    · intro i u v
      exact (hE i u v).2.1.trans (hrow i u).symm
    · intro i z
      rw [hrow,hrow,hΔ]
      simp
  choose row E h using hex
  exact ⟨row,E,fun b => (h b).1,fun b => (h b).2⟩

set_option maxHeartbeats 4000000 in
theorem rayLabel_bucket_card_le
    (row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k))
    (hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val)
    (a e : K[X] → K[X]) (S : Finset (RayLabel Δ r Γ))
    (Y : (↥S) → MonicDegK K L) (w : AdjoinRoot R × oneUnits (K := K) δ)
    (hs : s * Q ≠ 0) (hR : R ≠ 0) (hlen : L = R.natDegree + m + δ)
    (hmod : g * R = s * Q * Δ * C c)
    (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hm : ∀ i : ↥S, IsMonicOfDegree i.val.2.1 l)
    (hc : ∀ i : ↥S, IsCoprime i.val.1.val.1 i.val.2.1)
    (hlift : ∀ i : ↥S, i.val.2.1 * e i.val.2.1 = s^2 * Q * a i.val.2.1 + h)
    (hdiv : ∀ i : ↥S, longConductor i.val.1.val.1 s Q (e i.val.2.1)
      (row i.val.1 (i.val.2.2,0)).val = g * (Y i).val)
    (hray : ∀ i : ↥S, axisRayData R δ (Y i) = w) :
    S.card ≤ Fintype.card K ^ (r + l - Q.natDegree) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    let i₀ : ↥S := ⟨x,hx⟩
    let π (i : ↥S) := i.val.1.val.1
    let M (i : ↥S) := i.val.2.1
    let U (i : ↥S) := (row i.val.1 (i.val.2.2,0)).val
    have hclass (i : ↥S) :
        Q ∣ longConductor (π i) s Q (e (M i)) (U i) -
          longConductor (π i₀) s Q (e (M i₀)) (U i₀) := by
      obtain ⟨z,hz⟩ := (axisRayData_eq_iff hR hlen (Y i) (Y i₀)).mp
        ((hray i).trans (hray i₀).symm)
      refine ⟨s * Δ * C c * z.val, ?_⟩
      dsimp only [π,M,U]
      rw [hdiv i, hdiv i₀, ← mul_sub, hz, ← mul_assoc, hmod]
      ring
    have hinj : Function.Injective (fun i => (π i, M i)) := by
      intro i j hij
      obtain ⟨hp, hM⟩ := Prod.mk.inj hij
      have hax : i.val.1 = j.val.1 := rayAxis_fst_injective Δ r hp
      have hi : longConductor (π i) s Q (e (M i)) (U i) = g * (Y i).val := hdiv i
      have hj : longConductor (π j) s Q (e (M j)) (U j) = g * (Y j).val := hdiv j
      rw [← hp, ← hM] at hj
      obtain ⟨z,hz⟩ := longConductor_coset_of_ray hs hR hlen hmod hi hj
        ((hray i).trans (hray j).symm)
      have hroweq : row i.val.1 (i.val.2.2,0) = row i.val.1 (j.val.2.2,z) := by
        apply Subtype.ext
        dsimp only [U] at hz
        rw [← hax] at hz
        rw [hrow i.val.1 j.val.2.2 z, add_comm]
        exact sub_eq_iff_eq_add.mp hz
      have htag := (Prod.mk.inj ((row i.val.1).injective hroweq)).1
      exact Subtype.ext (Prod.ext hax (Prod.ext hM htag))
    have hc₁ := longConductor_multiplicity_le π M (e ∘ M) (a ∘ M) U i₀
      (fun i => i.val.1.property.1) hm (hc i₀) hsq hh hlift hclass hinj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc₁
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

set_option maxHeartbeats 4000000 in
theorem rayLabel_bessel
    [Fintype ((AdjoinRoot R)ˣ × oneUnits (K := K) δ)]
    (row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k))
    (hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val)
    (a e : K[X] → K[X]) (S : Finset (RayLabel Δ r Γ))
    (label : RayLabel Δ r Γ → (AdjoinRoot R)ˣ × oneUnits (K := K) δ)
    (hs : s * Q ≠ 0) (hR : R ≠ 0) (hlen : L = R.natDegree + m + δ)
    (hmod : g * R = s * Q * Δ * C c)
    (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l)
    (hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1)
    (hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h)
    (hlabel : ∀ i ∈ S, ∃ P : MonicDegK K L,
      longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val = g * P.val ∧
      axisRayData R δ P = ((label i).1.val,(label i).2))
    (I : Finset (RayChar ((AdjoinRoot R)ˣ × oneUnits (K := K) δ)))
    (A B : RayChar ((AdjoinRoot R)ˣ × oneUnits (K := K) δ) → ℂ) (U : ℝ)
    (hA : ∀ χ ∈ I, ‖A χ‖ ≤ U) :
    (∑ i ∈ S, ‖∑ χ ∈ I, (A χ * B χ) * charVal χ (label i)‖^2) ≤
      ((Fintype.card K ^ (r + l - Q.natDegree) : ℕ) : ℝ) *
        ((Fintype.card ((AdjoinRoot R)ˣ × oneUnits (K := K) δ) : ℝ) *
          (U^2 * ∑ χ ∈ I, ‖B χ‖^2)) := by
  classical
  refine ray_bucket_bessel S label I A B _ U ?_ hA
  intro y
  suffices ∀ T : Finset (RayLabel Δ r Γ), (∀ i ∈ T, i ∈ S ∧ label i = y) →
      T.card ≤ Fintype.card K ^ (r + l - Q.natDegree) from
    this _ (fun i hi => (@Finset.mem_filter _ (fun a => label a = y)
      (fun _ => Classical.propDecidable _) S i).mp hi)
  intro T hT
  have hmemb (i : ↥T) := hT i.val i.property
  choose Y hY using fun i : ↥T => hlabel i.val (hmemb i).1
  refine rayLabel_bucket_card_le row hrow a e T Y (y.1.val, y.2)
    hs hR hlen hmod hsq hh (fun i => hm i.val (hmemb i).1)
    (fun i => hc i.val (hmemb i).1) (fun i => hlift i.val (hmemb i).1)
    (fun i => (hY i).1) ?_
  intro i
  rw [(hY i).2, (hmemb i).2]

end ActualLabels

end SuperPolyChar2.Part63

end Part63RayLabelRecovery

-- Adapted for this bundle from SuperPolyChar2.Part52BinnedEventPolynomial. See entry for licenses and changes.
section Part52BinnedEventPolynomial
namespace SuperPolyChar2.Part52BinnedEventPolynomial
open Finset Part52BinExpansion Part52BinMoments Part52ProductEnvelope
open Part52JointEventPolynomial Part52JointBinBound
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def signCoeff {ι : Type*} (c : ℕ) (A : Finset ι) : ℝ :=
  if A.card< c then (-1:ℝ)^A.card else 0

set_option maxHeartbeats 4000000 in
noncomputable def binCoeff {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (d : ℕ→ℕ) (A : Finset ι) : ℝ :=
  ∏ j∈ J,signCoeff (d j) (A∩B j)

set_option maxHeartbeats 4000000 in
def depth (k j : ℕ) : ℕ := 2*(k+j)+3
set_option maxHeartbeats 4000000 in
def replaceDepth (k i j : ℕ) : ℕ := if j=i then 2*(k+j)+2 else depth k j

set_option maxHeartbeats 4000000 in
noncomputable def gapCoeff {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (k : ℕ) (A : Finset ι) : ℝ :=
  ∑ j∈ J, (binCoeff J B (depth k) A-binCoeff J B (replaceDepth k j) A)

set_option maxHeartbeats 4000000 in
theorem evalCoeff {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (dj : ∀ i∈ J,∀ j∈ J,i≠j → Disjoint (B i) (B j))
    (d : ℕ→ℕ) (A : Finset ι) :
    evalPoly (J.biUnion B) (binCoeff J B d) A =
      ∏ j∈ J, ∑ v∈ range (d j),(-1:ℝ)^v*((A∩B j).card.choose v:ℝ) := by
  unfold evalPoly binCoeff
  rw [←expand_bin_events J B dj (fun j => signCoeff (d j)) A]
  apply prod_congr rfl
  intro j _
  rw [inter_comm]
  calc
    _ = ∑ D∈(B j).powerset, if D.card< d j ∧ D⊆ A then (-1:ℝ)^D.card else 0 := by
      apply sum_congr rfl
      intro D _
      by_cases h : D⊆ A <;> simp [h,signCoeff]
    _ = _ := (alternating_event_expansion (B j) A (d j)).symm

set_option maxHeartbeats 4000000 in
theorem modelCoeff {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (dj : ∀ i∈ J,∀ j∈ J,i≠j → Disjoint (B i) (B j)) (p : ι→ℝ) (k : ℕ) :
    modelPoly (J.biUnion B) (binCoeff J B (depth k)) p = modelUpper J B p k := by
  unfold modelPoly modelUpper upper binCoeff
  rw [←expand_bin_moments J B dj (fun j => signCoeff (depth k j)) p]
  apply prod_congr rfl
  intro j _
  exact (alternating_expectation (B j) p (depth k j)).symm

set_option maxHeartbeats 4000000 in
theorem evalGap {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (dj : ∀ i∈ J,∀ j∈ J,i≠j → Disjoint (B i) (B j)) (k : ℕ) (A : Finset ι) :
    evalPoly (J.biUnion B) (gapCoeff J B k) A = rawGap J B k A := by
  unfold evalPoly gapCoeff rawGap
  let L j := binLower (A∩B j).card (k+j)
  let U j := binUpper (A∩B j).card (k+j)
  have H := lower_as_replacements J L U
  have G : gap J L U=∑ j∈ J,(upper J U-upper J (fun i => @ite ℝ (i=j) (Classical.propDecidable _) (L i) (U i))) := by
    simpa only [sub_sub_cancel] using congrArg (fun x : ℝ => upper J U-x) H
  change _ = gap J L U
  rw [G]
  have ex (i : ℕ) : (∑ D∈(J.biUnion B).powerset,
      if D⊆ A then binCoeff J B (depth k) D-binCoeff J B (replaceDepth k i) D else 0) =
      upper J U-upper J (fun j => @ite ℝ (j=i) (Classical.propDecidable _) (L j) (U j)) := by
    have Ue : evalPoly (J.biUnion B) (binCoeff J B (depth k)) A=upper J U :=
      evalCoeff J B dj (depth k) A
    have Le : evalPoly (J.biUnion B) (binCoeff J B (replaceDepth k i)) A=
        upper J (fun j => @ite ℝ (j=i) (Classical.propDecidable _) (L j) (U j)) := by
      rw [evalCoeff J B dj]
      unfold upper
      apply prod_congr rfl
      intro j _
      by_cases e : j=i <;> simp [e,replaceDepth,depth,L,U,binLower,binUpper]
    rw [←Ue,←Le]
    unfold evalPoly
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro D _
    split_ifs <;> simp
  have distrib (D : Finset ι) :
      (if D⊆ A then ∑ j∈ J,(binCoeff J B (depth k) D-binCoeff J B (replaceDepth k j) D) else 0) =
      ∑ j∈ J,if D⊆ A then binCoeff J B (depth k) D-binCoeff J B (replaceDepth k j) D else 0 := by
    by_cases h : D⊆ A <;> simp [h]
  simp_rw [distrib]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => ex j)

set_option maxHeartbeats 4000000 in
theorem binCoeff_cap {ι : Type*} {J : Finset ℕ} {B : ℕ→Finset ι}
    {k : ℕ} {A : Finset ι} (h : binCoeff J B (depth k) A≠0) {j : ℕ} (hj : j∈ J) :
    (A∩B j).card≤2*(k+j)+2 := by
  by_contra! H
  apply h
  unfold binCoeff
  apply prod_eq_zero hj
  unfold signCoeff depth
  rw [ite_eq_right (by omega)]

set_option maxHeartbeats 4000000 in
theorem gapCoeff_cap {ι : Type*} {J : Finset ℕ} {B : ℕ→Finset ι}
    {k : ℕ} {A : Finset ι} (h : gapCoeff J B k A≠0) {j : ℕ} (hj : j∈ J) :
    (A∩B j).card≤2*(k+j)+2 := by
  by_contra! H
  apply h
  unfold gapCoeff
  apply sum_eq_zero
  intro i _
  have hU : binCoeff J B (depth k) A=0 := by
    by_contra hh
    exact (not_le_of_gt H) (binCoeff_cap hh hj)
  have hL : binCoeff J B (replaceDepth k i) A=0 := by
    unfold binCoeff
    apply prod_eq_zero hj
    unfold signCoeff replaceDepth depth
    by_cases e : j=i
    · rw [ite_eq_left e,ite_eq_right (by omega)]
    · rw [ite_eq_right e,ite_eq_right (by omega)]
  rw [hU,hL,sub_zero]

end SuperPolyChar2.Part52BinnedEventPolynomial

end Part52BinnedEventPolynomial

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoSharedBin. See entry for licenses and changes.
section Part63S86CaseTwoSharedBin
namespace SuperPolyChar2.Part63.S86CaseTwo

open Finset Part52BinnedEventPolynomial Part52JointBinBound Part52JointEventPolynomial Part52BinMoments
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem abs_binCoeff_le_one {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (d : ℕ→ℕ) (S : Finset ι) :
    |binCoeff J B d S| ≤ 1 := by
  rw [binCoeff,abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro j _
  unfold signCoeff
  split <;> simp [abs_pow]

set_option maxHeartbeats 4000000 in
theorem abs_fractional_coeff_le_one {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (d : ℕ→ℕ) (S : Finset ι) (f : ι→ℝ)
    (f0 : ∀ P∈ S, 0≤ f P) (f1 : ∀ P∈ S, f P≤1) :
    |binCoeff J B d S*(∏ P∈ S, (1-f P))| ≤ 1 := by
  have p0 : 0≤∏ P∈ S,(1-f P) := prod_nonneg (fun P hp => sub_nonneg.mpr (f1 P hp))
  have p1 : (∏ P∈ S,(1-f P))≤1 :=
    prod_le_one₀ (fun P hp => sub_nonneg.mpr (f1 P hp)) (fun P hp => sub_le_self _ (f0 P hp))
  rw [abs_mul,abs_of_nonneg p0]
  exact (mul_le_mul (abs_binCoeff_le_one J B d S) p1 p0 (by norm_num)).trans_eq (by norm_num)

set_option maxHeartbeats 4000000 in
theorem fractional_polynomial_eval {ι : Type*} (S : Finset ι) (c : Finset ι→ℝ)
    (w p : ι→ℝ) :
    modelPoly S (fun A => c A * (∏ P∈ A, w P)) p =
      modelPoly S c (fun P => w P*p P) := by
  unfold modelPoly
  apply sum_congr rfl
  intro A _
  rw [prod_mul_distrib,mul_assoc]

set_option maxHeartbeats 4000000 in
theorem fractional_dyadic_pointwise {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (dj : ∀ i∈ J,∀ j∈ J,i≠j → Disjoint (B i) (B j))
    (k : ℕ) (p : ι→ℝ) (p0 : ∀ P, 0≤ p P) (p1 : ∀ P, p P≤1) :
    (∏ P∈ J.biUnion B,(1-p P)) ≤ modelPoly (J.biUnion B) (binCoeff J B (depth k)) p := by
  rw [prod_biUnion dj,modelCoeff J B dj]
  apply prod_le_prod₀
  · exact fun j _ => prod_nonneg (fun P _ => sub_nonneg.mpr (p1 P))
  · exact fun j _ => (bin_model_spec (B j) p (k+j) p0 (fun P _ => p1 P)).2.1

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoSharedBin

