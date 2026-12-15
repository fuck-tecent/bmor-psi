import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster025
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster040

/-! Dirichlet parity argument, adapted from our (5,5,11) Part036, itself adapted from (5,5,7) Part024.
This version counts the torsion factor as well and needs no chosen basis. -/
noncomputable section
namespace Fermat519.RealNine
open NumberField Module
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

abbrev Ex (K : Type*) [Field K] [NumberField K] := Fin (NumberField.Units.rank K)

private def dc (x : U K) :=
  Classical.choose (NumberField.Units.exist_unique_eq_mul_prod K x).exists

private theorem dc_eq (x : U K) :
    x = (dc x).1 * ∏ i, NumberField.Units.fundSystem K i ^ ((dc x).2 i) :=
  Classical.choose_spec (NumberField.Units.exist_unique_eq_mul_prod K x).exists

open Classical in
def color (x : U K) : (Ex K → Bool) × Bool :=
  (fun i => ((dc x).2 i % 2 == 1), decide (((dc x).1 : U K) = 1))

theorem same_color (hK : finrank ℚ K = 9) {x y : U K} (he : color x = color y) :
    ∃ z : U K, x = y*z^2 := by
  classical
  let A : Ex K → U K := NumberField.Units.fundSystem K
  let dx := (dc x).2
  let dy := (dc y).2
  let d : Ex K → ℤ := fun i => (dx i - dy i)/2
  have hd (i : Ex K) : dx i = dy i + d i * 2 := by
    have h := congrFun (congrArg Prod.fst he) i
    change (dx i % 2 == 1) = (dy i % 2 == 1) at h
    have h' : dx i % 2 = 1 ↔ dy i % 2 = 1 := by
      simpa only [beq_iff_eq] using congrArg (· = true) h |>.to_iff
    dsimp only [d]
    omega
  have hc : ∏ i, A i ^ (dx i) = (∏ i, A i ^ (dy i))*(∏ i, A i ^ (d i))^2 := by
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hd,zpow_add,zpow_mul]
    norm_num
  have hodd : Odd (finrank ℚ K) := by rw [hK]; decide
  have h1 := NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd (dc x).1
  have h2 := NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd (dc y).1
  have ht : ((dc x).1 : U K) = ((dc y).1 : U K) := by
    have ho : ((dc x).1 : U K) = 1 ↔ ((dc y).1 : U K) = 1 := by
      simpa only [color, decide_eq_true_eq] using (congrArg (· = true) (congrArg Prod.snd he)).to_iff
    by_cases hh : ((dc x).1 : U K) = 1
    · exact hh.trans (ho.mp hh).symm
    exact (h1.resolve_left hh).trans (h2.resolve_left (mt ho.mpr hh)).symm
  have hx : x = (dc x).1 * ∏ i, A i ^ (dx i) := dc_eq x
  have hy : y = (dc y).1 * ∏ i, A i ^ (dy i) := dc_eq y
  refine ⟨∏ i,A i ^ (d i),?_⟩
  rw [hc,ht,← mul_assoc,← hy] at hx
  exact hx

theorem rank_bound (hK : finrank ℚ K = 9) : NumberField.Units.rank K ≤ 8 := by
  have hd := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hK] at hd
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega



theorem span512 (hK : finrank ℚ K = 9) (rep : Bits → U K)
    (hind : ∀ i j : Bits, ∀ z : U K, rep i = rep j * z^2 → i=j)
    (x : U K) : ∃ i : Bits, ∃ z : U K, x = rep i * z^2 := by
  let f : Bits → (Ex K → Bool) × Bool := fun i => color (rep i)
  have hi : Function.Injective f := by
    intro i j e
    obtain ⟨z,hz⟩ := same_color hK (x:=rep i) (y:=rep j) e
    exact hind i j z hz
  have hle : Fintype.card ((Ex K → Bool) × Bool) ≤ Fintype.card Bits := by
    simp only [Bits,Ex,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (rank_bound hK)
    omega
  have hs := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, Nat.le_antisymm (Fintype.card_le_of_injective f hi) hle⟩
  obtain ⟨i,hi⟩ := hs.2 (color x)
  exact ⟨i,same_color hK hi.symm⟩



open IsDedekindDomain
variable {t : 𝓞 K}

theorem signs_square (P : Fin 9 → K →+* ℝ) {x y : K} (hy : y ≠ 0) :
    signs P (x*y^2) = signs P x := by
  funext i
  have h := sq_pos_of_ne_zero ((map_ne_zero_iff (P i) (P i).injective).mpr hy)
  have h0 : P i x * P i y ^ 2 < 0 * P i y ^ 2 ↔ P i x < 0 := mul_lt_mul_iff_of_pos_right h
  rw [zero_mul] at h0
  simp only [signs,map_mul,map_pow,h0]

private theorem coepow (z : U K) : ((z ^ 2 : U K) : 𝓞 K) = (z : 𝓞 K) ^ 2 := by simp [sq]

theorem unit_sq_signs (P : Fin 9 → K →+* ℝ) (x z : U K) :
    signs P (((x*z^2:U K):𝓞 K):K) = signs P ((x:𝓞 K):K) := by
  rw [RingOfIntegers.coe_eq_algebraMap,Units.val_mul,coepow,map_mul,map_pow]
  exact signs_square P ((z.isUnit.map (algebraMap (𝓞 K) K)).ne_zero)

theorem same_signature (hd : finrank ℚ K = 9) (ht : g t = 0)
    {P : Fin 9 → K →+* ℝ} (hn : ∀ i, Near i (P i (t:K)))
    (x y : U K) (hs : signs P ((x:𝓞 K):K) = signs P ((y:𝓞 K):K)) :
    ∃ z : U K, x = y*z^2 := by
  have hp (i j : Bits) (z : U K) (h : rep ht i = rep ht j * z^2) : i = j := by
    have hh := rep_signed ht hn i
    rw [h,unit_sq_signs,rep_signed ht hn j] at hh
    exact hh.symm
  obtain ⟨i,a,ha⟩ := span512 hd _ hp x
  obtain ⟨j,b,hb⟩ := span512 hd _ hp y
  rw [ha,hb,unit_sq_signs,unit_sq_signs,rep_signed ht hn i,rep_signed ht hn j] at hs
  refine ⟨a/b,?_⟩
  rw [ha,hb,hs,div_pow]
  simp [mul_assoc]

theorem units_totpos_square (hd : finrank ℚ K = 9) (ht : g t = 0)
    (x : U K) (hx : ∀ φ : K →+* ℝ, 0 < φ ((x:𝓞 K):K)) : ∃ z : U K, x=z^2 := by
  obtain ⟨P,_,_,hn⟩ := places_exist hd ht
  have hs : signs P ((x:𝓞 K):K) = signs P (((1:U K):𝓞 K):K) := by
    funext i
    simp [signs,not_lt.mpr (hx (P i)).le]
  simpa using same_signature hd ht hn x 1 hs

theorem global_class [IsPrincipalIdealRing (𝓞 K)] (hd : finrank ℚ K = 9) (ht : g t = 0)
    {x : K} (hx : x ≠ 0)
    (heven : ∀ v : HeightOneSpectrum (𝓞 K), ∃ z : K, v.valuation K x = v.valuation K z ^ 2)
    (hpos : ∀ P : Fin 9 → K →+* ℝ, StrictAnti (fun i => P i (t:K)) →
      (∀ i, P i (t:K) < 2) → Allowed (signs P x)) :
    ∃ i j k l : Bool, ∃ z : K, x = ((cand t i j k l : 𝓞 K):K) * z ^ 2 := by
  obtain ⟨P,ho,h2,hn⟩ := places_exist hd ht
  obtain ⟨u,y,hy⟩ := unit_square (R := 𝓞 K) hx heven
  have hne : y ≠ 0 := by intro he; simp [hy,he] at hx
  have ha := hpos P ho h2
  rw [hy,signs_square P hne] at ha
  let s := signs P ((u:𝓞 K):K)
  let v : U K := (cand_unit ht (s 1) (s 3) (s 5) (s 7)).unit
  have he : signs P ((v:𝓞 K):K) = s := cand_signed hn ha
  obtain ⟨w,hw⟩ := same_signature hd ht hn u v he.symm
  refine ⟨s 1,s 3,s 5,s 7,algebraMap (𝓞 K) K (w:𝓞 K)*y,?_⟩
  rw [hy,hw,Units.val_mul,coepow,map_mul,map_pow,mul_pow,mul_assoc]
  rfl

theorem all_positive [IsPrincipalIdealRing (𝓞 K)] (hd : finrank ℚ K = 9) (ht : g t = 0)
    {x : K} (hx : x ≠ 0)
    (heven : ∀ v : HeightOneSpectrum (𝓞 K), ∃ z : K, v.valuation K x = v.valuation K z ^ 2)
    (hpos : ∀ φ : K →+* ℝ, 0 < φ x) : IsSquare x := by
  obtain ⟨u,y,hy⟩ := unit_square (R := 𝓞 K) hx heven
  have hu (φ : K →+* ℝ) : 0 < φ ((u:𝓞 K):K) := by
    have hp := hpos φ
    rw [hy,map_mul,map_pow] at hp
    exact pos_of_mul_pos_left hp (sq_nonneg _)
  obtain ⟨z,hz⟩ := units_totpos_square hd ht u hu
  refine ⟨algebraMap (𝓞 K) K (z:𝓞 K)*y,?_⟩
  rw [hy,hz,coepow,map_pow,← sq,mul_pow]

end Fermat519.RealNine
