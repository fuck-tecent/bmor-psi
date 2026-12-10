import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrincipalMatrixGeometry
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

theorem chart_slope {q a b : ℕ} [NeZero q]
    (hab : ∀ p ∈ q.primeFactors, p ∣ b → ¬ p ∣ a) :
    ∃ h ∈ q.divisors, (b+h*a).Coprime q := by
  classical
  let S := q.primeFactors.filter (fun p => ¬p ∣ b)
  let h := S.prod id
  have hd : h ∣ q := (Finset.prod_dvd_prod_of_subset S q.primeFactors id (Finset.filter_subset ..)).trans
    (Nat.prod_primeFactors_dvd q)
  refine ⟨h,Nat.mem_divisors.mpr ⟨hd,NeZero.ne q⟩,Nat.coprime_of_dvd ?_⟩
  intro p hp hsum hq
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hq,NeZero.ne q⟩
  by_cases hb : p ∣ b
  · have hm : p ∣ h*a := by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hsum hb
    obtain hh | ha := hp.dvd_mul.mp hm
    · obtain ⟨j,hj,hpj⟩ := (hp.prime.dvd_finsetProd_iff id).mp hh
      have hji := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hj).1)).mp hpj
      exact (Finset.mem_filter.mp hj).2 (hji ▸ hb)
    · exact hab p hpm hb ha
  · have hph : p ∣ h := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hpm,hb⟩)
    have hd' : p ∣ h*a := dvd_mul_of_dvd_left hph _
    exact hb (by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hsum hd')

theorem reduce_entry_zero {q p : ℕ} [NeZero q] (hp : p ∣ q) (a : ZMod q) (ha : p ∣ a.val) :
    ZMod.castHom hp (ZMod p) a=0 := by
  calc
    _ = ZMod.castHom hp (ZMod p) (a.val : ZMod q) := congrArg _ (ZMod.natCast_zmod_val a).symm
    _ = (a.val : ZMod p) := map_natCast _ _
    _ = _ := (ZMod.natCast_eq_zero_iff ..).mpr ha

theorem primitive_column_slope {q : ℕ} [NeZero q] (g : SL(2,ZMod q)) :
    ∃ h ∈ q.divisors, IsUnit (g.val 1 0+(h:ZMod q)*g.val 0 0) := by
  let a := (g.val 0 0).val
  let b := (g.val 1 0).val
  have hab (p : ℕ) (hp : p ∈ q.primeFactors) (hb : p ∣ b) (ha : p ∣ a) : False := by
    have hpq := Nat.dvd_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    let g' := SpecialLinearGroup.map (ZMod.castHom hpq (ZMod p)) g
    have h0 : g'.val 0 0=0 := reduce_entry_zero hpq _ ha
    have h1 : g'.val 1 0=0 := reduce_entry_zero hpq _ hb
    have hd := g'.det_coe
    rw [Matrix.det_fin_two,h0,h1,zero_mul,mul_zero,sub_zero] at hd
    exact zero_ne_one hd
  obtain ⟨h,hh,hcop⟩ := chart_slope hab
  refine ⟨h,hh,?_⟩
  simpa only [a,b,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (b+h*a) q).mpr hcop

def lowerTranslation {R : Type*} [CommRing R] (h : R) : SL(2,R) := ⟨!![1,0;h,1],by simp [Matrix.det_fin_two_of]⟩

theorem affine_of_unit_column {R : Type*} [CommRing R] (g : SL(2,R)) (hb : IsUnit (g.val 1 0)) :
    ∃ z : R, (QuotientGroup.mk g : RingLine R) = affineRingPoint z := by
  obtain ⟨u,hu⟩ := hb
  refine ⟨(↑u⁻¹:R)*g.val 0 0,(ring_line_eq _ _).mpr ?_⟩
  change -(g.val 1 0)*((↑u⁻¹:R)*g.val 0 0)+g.val 0 0*1=0
  simp [← hu,← mul_assoc]

theorem cover_by_residue_charts {q : ℕ} [NeZero q] (x : RingLine (ZMod q)) :
    ∃ h ∈ q.divisors, ∃ z : ZMod q, lowerTranslation (h:ZMod q) • x = affineRingPoint z := by
  let g := x.out
  obtain ⟨h,hh,hu⟩ := primitive_column_slope g
  have hcol : (lowerTranslation (h:ZMod q)*g).val 1 0 = g.val 1 0 + (h:ZMod q)*g.val 0 0 := by
    change (!![1,0;(h:ZMod q),1]*g.val) 1 0 = _
    simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]
  obtain ⟨z,hz⟩ := affine_of_unit_column (lowerTranslation (h:ZMod q)*g) (hcol ▸ hu)
  refine ⟨h,hh,z,?_⟩
  rw [← QuotientGroup.out_eq' x]
  exact hz

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

theorem sl_map_entry {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : SL(2,R)) (i j : Fin 2) :
    (SpecialLinearGroup.map φ g).val i j=φ (g.val i j) := rfl

theorem ring_line_map_congr {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g h : SL(2,R))
    (he : (QuotientGroup.mk g : RingLine R)=QuotientGroup.mk h) :
    (QuotientGroup.mk (SpecialLinearGroup.map φ g) : RingLine S)=QuotientGroup.mk (SpecialLinearGroup.map φ h) := by
  apply (ring_line_eq ..).mpr
  have he' := congrArg φ ((ring_line_eq ..).mp he)
  simpa only [sl_map_entry,map_add,map_mul,map_neg,map_zero] using he'

noncomputable def ringLineMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : RingLine R) : RingLine S :=
  QuotientGroup.mk (SpecialLinearGroup.map φ x.out)

theorem ring_line_map_mk {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : SL(2,R)) :
    ringLineMap φ (QuotientGroup.mk u) = QuotientGroup.mk (SpecialLinearGroup.map φ u) :=
  ring_line_map_congr φ _ u (QuotientGroup.out_eq' _)

theorem ring_line_map_action {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : SL(2,R)) (x : RingLine R) :
    ringLineMap φ (g • x) = SpecialLinearGroup.map φ g • ringLineMap φ x := by
  induction x using Quotient.inductionOn with
  | _ u =>
    change ringLineMap φ (QuotientGroup.mk (g*u)) = SpecialLinearGroup.map φ g • ringLineMap φ (QuotientGroup.mk u)
    rw [ring_line_map_mk,ring_line_map_mk,map_mul]
    rfl

theorem ring_line_joint_injective {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S)
    (ψ : R →+* T) (hi : Function.Injective (fun x : R => (φ x,ψ x))) :
    Function.Injective (fun x : RingLine R => (ringLineMap φ x,ringLineMap ψ x)) := by
  intro x y h
  rw [← QuotientGroup.out_eq' x,← QuotientGroup.out_eq' y]
  apply (ring_line_eq ..).mpr
  apply hi
  apply Prod.ext
  · have hh := (ring_line_eq _ _).mp (congrArg Prod.fst h : ringLineMap φ x=ringLineMap φ y)
    simpa only [sl_map_entry,map_add,map_mul,map_neg,map_zero] using hh
  · have hh := (ring_line_eq _ _).mp (congrArg Prod.snd h : ringLineMap ψ x=ringLineMap ψ y)
    simpa only [sl_map_entry,map_add,map_mul,map_neg,map_zero] using hh

noncomputable def crtPoint {r s : ℕ} (x : RingLine (ZMod (r*s))) : RingLine (ZMod r) × RingLine (ZMod s) :=
  (ringLineMap (smallReduction r s) x,ringLineMap (largeReduction r s) x)

theorem crt_point_injective {r s : ℕ} (h : r.Coprime s) : Function.Injective (crtPoint (r := r) (s := s)) := by
  apply ring_line_joint_injective
  let χ := ZMod.chineseRemainder h
  have he : (smallReduction r s).prod (largeReduction r s) = χ.toRingHom := Subsingleton.elim _ _
  intro x y hxy
  apply χ.injective
  change χ.toRingHom x=χ.toRingHom y
  rw [← he]
  exact hxy

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

theorem trace_power_eigenvalues {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ}
    (hA : A.IsHermitian) (n : ℕ) : (A^n).trace = ((∑ i, hA.eigenvalues i ^ n : ℝ) : ℂ) := by
  let U := hA.eigenvectorUnitary
  let D := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have he : A = Unitary.conjStarAlgAut ℂ _ U D := hA.spectral_theorem
  have hc : A^n = Unitary.conjStarAlgAut ℂ _ U (D^n) := by rw [map_pow, ← he]
  rw [hc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp only [Unitary.coe_star_mul_self,one_mul,D,Matrix.diagonal_pow,Matrix.trace_diagonal,Pi.pow_apply]
  push_cast
  rfl

theorem hermitian_trace_rank_bound {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ}
    (hA : A.IsHermitian) : ‖A.trace‖^2 ≤ (A.rank : ℝ)*‖(A^2).trace‖ := by
  classical
  let f := hA.eigenvalues
  let S := (Finset.univ : Finset X).filter fun i => f i ≠ 0
  have hr : A.rank = S.card := by
    rw [hA.rank_eq_card_non_zero_eigs]
    exact Fintype.card_subtype _
  have h1 : (∑ i ∈ S, f i) = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have h2 : (∑ i ∈ S, (f i)^2) = ∑ i,(f i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have he : f i=0 := by by_contra hn; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    simp [he]
  have htrace : A.trace = ((∑ i, f i :ℝ):ℂ) := by simpa only [pow_one] using trace_power_eigenvalues hA 1
  have hnon : 0 ≤ ∑ i,(f i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
  rw [h1,h2,← hr] at hh
  rw [htrace,trace_power_eigenvalues hA 2,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs]
  change _ ≤ (A.rank:ℝ)*|∑ i,(f i)^2|
  rwa [abs_of_nonneg hnon]

end BlomerPascadiResearch

end
