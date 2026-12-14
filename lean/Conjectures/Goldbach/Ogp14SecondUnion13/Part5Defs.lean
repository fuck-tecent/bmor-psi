import Conjectures.Goldbach.Ogp14SecondUnion13.Part1Base
import Conjectures.Goldbach.Ogp14Artin

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Real Filter
open scoped Classical
noncomputable section
namespace SecondUnion
namespace Geometry

variable {G : Type} [AddCommGroup G]

-- A character identifying the quotient by multiples of l with the additive field.
def chart (l : ℕ) (f : G →+ ZMod l) : Prop :=
  Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ u, l • u = x

lemma killed {l : ℕ} [Fact l.Prime] (f : G →+ ZMod l) (hf : chart l f)
    (q : G) (hq : ¬ localGen q l) : f q = 0 := by
  by_contra hn
  apply hq
  intro z
  let a := (f z / f q).val
  have ha : (a : ZMod l) = f z / f q := ZMod.natCast_zmod_val _
  have hz : f (z - (a : ℤ) • q) = 0 := by
    rw [map_sub, map_zsmul, zsmul_eq_mul, Int.cast_natCast, ha, div_mul_cancel₀ _ hn, sub_self]
  obtain ⟨u,hu⟩ := (hf.2 _).mp hz
  exact ⟨a,u,by rw [hu, add_sub_cancel]⟩

lemma five (T : Finset ℤ) (Q : ℤ → G) (V : Fin 6 → G)
    (hQ : ∀ t ∈ T, Q t = ∑ i : Fin 6, t^i.val • V i)
    {l : ℕ} [Fact l.Prime] (f : G →+ ZMod l) (hf : chart l f)
    (hg : FiniteLevel.onto V l)
    (hd : ∀ a ∈ T, ∀ b ∈ T, (a : ZMod l) = b → a = b) :
    (losses T Q l).card ≤ 5 := by
  by_contra! h
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (show 6 ≤ (losses T Q l).card by omega)
  let e := (Finset.equivFinOfCardEq hcard).symm
  have hs (j : Fin 6) := mem_filter.mp (hS (e j).property)
  have inj : Function.Injective (fun j => ((e j).val : ZMod l)) :=
    fun i j hij => e.injective (Subtype.ext (hd _ (hs i).1 _ (hs j).1 hij))
  have hz : (fun i => f (V i)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero inj
    intro j
    have hj := killed f hf _ (hs j).2
    rw [hQ _ (hs j).1, map_sum] at hj
    simpa only [map_zsmul, zsmul_eq_mul, Int.cast_pow] using hj
  obtain ⟨z,hz'⟩ := hf.1 1
  obtain ⟨a,u,hu⟩ := hg z
  have hall (i) : f (V i) = 0 := congrFun hz i
  rw [← hu, map_add, map_sum, map_nsmul] at hz'
  simp [map_zsmul, hall, nsmul_eq_mul] at hz'

def vectors (S : Finset ℤ) : Submodule ℚ (Fin 6 → ℚ) :=
  Submodule.span ℚ (Set.range (fun j : Fin S.card => fun i : Fin 6 =>
    ((S.equivFin.symm j).val : ℚ)^i.val))

lemma rank (S : Finset ℤ) (hc : S.card ≤ 5) :
    Module.finrank ℚ (vectors S) = S.card := by
  let t := fun j : Fin S.card => ((S.equivFin.symm j).val : ℚ)
  have hinj : Function.Injective t := by
    intro i j hij
    apply S.equivFin.symm.injective
    apply Subtype.ext
    unfold t at hij
    exact_mod_cast hij
  exact (Conjectures.Erdos.EllipticArtinRank6IntersectionBound.2.1
    ℚ 6 S.card t (by decide) (by omega) hinj).2

lemma pair (A B : Finset ℤ) (ha : A.card ≤ 5) (hb : B.card ≤ 5)
    (hi : Module.finrank ℚ ↥(vectors A ⊓ vectors B) ≤ 2) :
    A.card + B.card ≤ 8 := by
  have h := (Conjectures.Erdos.EllipticArtinRank6IntersectionBound.1
    ℚ (Fin 6 → ℚ) 6 (vectors A) (vectors B) (by simp)).2.1 rfl hi
  rwa [rank A ha, rank B hb] at h

lemma distinct (T : Finset ℤ) : ∀ᶠ X : ℕ in atTop, ∀ l : ℕ, cutoff X < l →
    ∀ a ∈ T, ∀ b ∈ T, (a : ZMod l) = b → a = b := by
  have hZ : Tendsto cutoff atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    refine ((tendsto_exp_mul_div_rpow_atTop 2 (1/4) (by norm_num)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    rw [rpow_def_of_pos (by positivity : 0 < (n:ℝ)), mul_comm (log _)]
    norm_num
  filter_upwards [hZ.eventually (eventually_ge_atTop
    ((T ×ˢ T).sup fun ab => (ab.1 - ab.2).natAbs))] with X hX
  intro l hl a ha b hb he
  have h := (Finset.le_sup (f := fun ab : ℤ × ℤ => (ab.1 - ab.2).natAbs)
    (show (a,b) ∈ T ×ˢ T from mem_product.mpr ⟨ha,hb⟩)).trans hX
  have hdiv : (l:ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, he, sub_self]
  by_contra hne
  have hn := Int.natAbs_le_of_dvd_ne_zero hdiv (sub_ne_zero.mpr hne)
  simp only [Int.natAbs_natCast] at hn
  omega

lemma basis_reduction (P : Fin 6 → E.Point) (hP : coords P)
    (p : ℕ) [hp : Fact p.Prime] (hd : (red p).Δ ≠ 0) :
    ∃ V : Fin 6 → Pt p, ∀ i, reduces (P i) (V i) := by
  have hv (i : Fin 6) : ∃ q : Pt p, reduces (P i) q := by
    obtain ⟨h,eq⟩ := hP i
    have hxy : (red p).Nonsingular ((xy i).1 : ZMod p) ((xy i).2 : ZMod p) := by
      apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
      rw [WeierstrassCurve.Affine.equation_iff]
      fin_cases i <;> norm_num [xy,red,W,WeierstrassCurve.map,WeierstrassCurve.toAffine]
    have hn (n : ℕ) (e : n = 1) : ¬ p ∣ n := e.symm ▸ hp.out.not_dvd_one
    refine ⟨.some _ _ hxy, Or.inr ⟨_,_,h,eq, Or.inr ⟨hn _ ?_,hn _ ?_,hxy,rfl⟩⟩⟩
    all_goals fin_cases i <;> norm_num [xy]
  choose V hV using hv
  exact ⟨V,hV⟩

lemma link_reduction {p : ℕ} [Fact p.Prime] {A : E.Point} {v : Pt p}
    (hv : Tail.Links W p A v) : reduces A v := by
  cases hv with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | @pt x y z w h k hx hy =>
    obtain ⟨dx,rfl⟩ := hx
    obtain ⟨dy,rfl⟩ := hy
    rw [ne_eq,ZMod.natCast_eq_zero_iff] at dx dy
    exact Or.inr ⟨x,y,h,rfl,Or.inr ⟨dx,dy,k,rfl⟩⟩

lemma compatible (P : Fin 6 → E.Point) (T : Finset ℤ) (H : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ window H X, ∀ [_hp : Fact (Nat.Prime p)],
    ∀ Q : ℤ → Pt p, valid P T p Q → ∀ V : Fin 6 → Pt p, (∀ i, reduces (P i) (V i)) →
    ∀ t ∈ T, Q t = ∑ i : Fin 6, t^i.val • V i := by
  let B := T.sup fun t => univ.sup fun i : Fin 6 => (t ^ i.val).natAbs
  let bad := Tail.forbidden (W := W) P B
  have hg := tendsto_natCast_atTop_atTop.atTop_div_const (exp_pos H)
  filter_upwards [hg.eventually (eventually_gt_atTop ((bad.sup id : ℕ) : ℝ))] with X hx
  intro p hp inst Q hQ V hV t ht
  have hbad : p ∉ bad := by
    intro h
    have h1 : p ≤ bad.sup id := le_sup (f := id) h
    exact (lt_trans hx (mem_filter.mp hp).2).not_ge (by exact_mod_cast h1)
  have hb (i : Fin 6) : (t^i.val).natAbs ≤ B :=
    (le_sup (f := fun i : Fin 6 => (t ^ i.val).natAbs) (mem_univ i)).trans
      (le_sup (f := fun t : ℤ => univ.sup fun i : Fin 6 => (t ^ i.val).natAbs) ht)
  have h := Tail.links_box (W := W) P (Q := V) hV hbad (fun i => t^i.val) hb
  have h₁ := (FiniteLevel.reduces_iff (W := W) _ _).mp (hQ.2 t ht)
  have h₂ := (FiniteLevel.reduces_iff (W := W) _ _).mp (link_reduction h)
  exact h₁.2.trans h₂.2.symm

def many (X p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (red p).Δ ≠ 0 ∧ 3 < (large (Pt p) (cutoff X)).card

def torsion (X p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (red p).Δ ≠ 0 ∧ ∃ l ∈ large (Pt p) (cutoff X), ¬ ∃ f : Pt p →+ ZMod l, chart l f

def vanishes (V : Fin 6 → G) (l : ℕ) (A : Finset ℤ) : Prop :=
  ∃ f : G →+ ZMod l, chart l f ∧ ∀ t ∈ A, f (∑ i : Fin 6, t^i.val • V i) = 0

def overlap (P : Fin 6 → E.Point) (T : Finset ℤ) (X p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (red p).Δ ≠ 0 ∧ ∃ V : Fin 6 → Pt p, (∀ i, reduces (P i) (V i)) ∧
    ∃ l ∈ large (Pt p) (cutoff X), ∃ m ∈ large (Pt p) (cutoff X), l ≠ m ∧
    ∃ A ⊆ T, ∃ B ⊆ T, 3 ≤ Module.finrank ℚ ↥(vectors A ⊓ vectors B) ∧
      vanishes V l A ∧ vanishes V m B

end Geometry
end SecondUnion
end
