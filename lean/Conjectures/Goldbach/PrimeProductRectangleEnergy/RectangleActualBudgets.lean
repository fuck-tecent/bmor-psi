import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleActualIncidence

namespace RectangleActualBudgets
open Finset
open RectangleActualRows (keys gaps residue weight rowWeight)
open RectangleActualSelection (rwTier wTier)
open RectangleActualIncidence (Geometry rows)
open RectangleFrozenAssembly (ints)
open RectangleFrozenTransport (intProd)
open RectangleExactResidue (tier mass dilate)
open scoped Classical

def rowCount (A B : Finset ℕ) (T : ℕ) (G : Finset (ℕ×ℤ)) :=
  ∑ a∈A,(rows A B T G a).card

def rowCube (A B : Finset ℕ) (T : ℕ) (G : Finset (ℕ×ℤ)) :=
  ∑ a∈A,∑ z∈rows A B T G a,(rwTier A B T a z)^3

theorem row_count_le {A B : Finset ℕ} {M : ℕ} (hA : A.card ≤ M)
    (T : ℕ) (G : Finset (ℕ×ℤ)) : rowCount A B T G ≤ M*G.card := by
  unfold rowCount
  calc
    _ ≤ ∑ _a∈A,G.card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
    _ = A.card*G.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hA

theorem weight_sum (A B : Finset ℕ) (T : ℕ) (G : Finset (ℕ×ℤ)) :
    (∑ a∈A,∑ z∈rows A B T G a,rwTier A B T a z) = ∑ z∈G,wTier A B T z := by
  unfold wTier
  rw [Finset.sum_comm (s:=G) (t:=A)]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hn
  exact Nat.eq_zero_of_not_pos fun hp => hn (Finset.mem_filter.mpr ⟨hz,hp⟩)

theorem holder (A B : Finset ℕ) (T : ℕ) (G : Finset (ℕ×ℤ)) {m : ℕ}
    (hm : G.card*m ≤ ∑ z∈G,wTier A B T z) :
    ((G.card:ℝ)*(m:ℝ))^3 ≤ ((rowCount A B T G:ℕ):ℝ)^2*(rowCube A B T G:ℝ) := by
  let P := A.sigma (rows A B T G)
  let f (z : Sigma (fun _ : ℕ => ℕ×ℤ)) : ℝ := rwTier A B T z.1 z.2
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg P (f:=f)
    (p:=3) (by norm_num) (fun z _ => Nat.cast_nonneg _)
  norm_num [Real.rpow_ofNat] at h
  have hf : (∑ z∈P,f z) = ((∑ z∈G,wTier A B T z:ℕ):ℝ) := by
    dsimp only [f]
    rw [← Nat.cast_sum]
    apply congrArg (Nat.cast : ℕ → ℝ)
    exact (Finset.sum_sigma A (rows A B T G) (fun z => rwTier A B T z.1 z.2)).trans
      (weight_sum A B T G)
  have hq : (∑ z∈P,(f z)^3) = (rowCube A B T G:ℝ) := by
    dsimp only [f]
    simp only [← Nat.cast_pow,← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_sigma A (rows A B T G) (fun z => (rwTier A B T z.1 z.2)^3))
  have hm' : (G.card:ℝ)*m ≤ ∑ z∈P,f z := by
    rw [hf]; exact_mod_cast hm
  have hc : P.card=rowCount A B T G := Finset.card_sigma _ _
  rw [hc,hq] at h
  exact (pow_le_pow_left₀ (by positivity) hm' 3).trans h

theorem incidence {K M : ℕ} {A B : Finset ℕ} (g : Geometry K M A B)
    (T k : ℕ) (G : Finset (ℕ×ℤ)) (hT : 1 ≤ T) (hTM : T ≤ M)
    (hG : G⊆keys A B) (hk : ∀ z∈G,k ≤ weight A z) :
    ((k:ℝ)*(rowCount A B T G:ℝ))^3*(T:ℝ)^2 ≤ 125*(M:ℝ)^13 := by
  let c (a : ℕ) : ℝ := (tier (intProd A B) (a:ℤ) T).card
  let r (a : ℕ) : ℝ := (rows A B T G a).card
  have hcs : T*(∑ a∈A,(tier (intProd A B) (a:ℤ) T).card) ≤ M^3 := by
    let V := intProd A B
    have hv : V.card ≤ M^2 := (RectangleRowRectangle.card_intProd_le A B).trans
      (by simpa [pow_two] using Nat.mul_le_mul g.hA g.hB)
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a∈A,V.card := by
        refine Finset.sum_le_sum fun a _ => ?_
        let C := tier V (a:ℤ) T
        have he : (∑ _r∈C,T) ≤ ∑ r∈C,mass V (a:ℤ) r :=
          Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2.2.1
        exact (by simpa [Nat.mul_comm] using he : T*C.card ≤ ∑ r∈C,mass V (a:ℤ) r).trans
          (RectangleExactResidue.sum_mass_le V _ C)
      _ = A.card*V.card := by simp
      _ ≤ M*M^2 := Nat.mul_le_mul g.hA hv
      _ = _ := by ring
  have hcs' : (T:ℝ)*(∑ a∈A,c a) ≤ (M:ℝ)^3 := by
    dsimp [c]
    exact_mod_cast hcs
  have h := RectangleExactIncidence.global_budget A c r
    (by exact_mod_cast g.hM) (by exact_mod_cast hT) (by exact_mod_cast hTM)
    (Nat.cast_nonneg k) (by exact_mod_cast g.hA)
    (fun a _ => Nat.cast_nonneg _) (fun a _ => Nat.cast_nonneg _) hcs'
    (fun a ha => RectangleActualIncidence.pivot g T k G hG hk a ha)
  simpa only [rowCount,Nat.cast_sum,r] using h

theorem cubic {K M : ℕ} {A B : Finset ℕ} (g : Geometry K M A B) (T C : ℕ)
    (G : Finset (ℕ×ℤ)) (hG : G⊆keys A B)
    (hC : ∀ U D : Finset ℤ, (∑ d∈D,((RectangleQuotientControl.addRow (ints B) U d).card)^3) ≤ C*U.card^2) :
    rowCube A B T G ≤ 4*C*T*M^3 := by
  let V := intProd A B
  have hK : 0 < K := by have := g.hK; omega
  have hv : V.card ≤ M^2 := (RectangleRowRectangle.card_intProd_le A B).trans
    (by simpa [pow_two] using Nat.mul_le_mul g.hA g.hB)
  have hB (p : ℕ) (hp : p∈B) : p.Prime ∧ K ≤ p := ⟨(g.pB _ hp).1,(g.pB _ hp).2.1.le⟩
  have hlocal (a : ℕ) (ha : a∈A) :
      (∑ z∈rows A B T G a,(rwTier A B T a z)^3) ≤ (4*C*T)*V.card := by
    let R := rows A B T G a
    let J := tier V (a:ℤ) T
    let S (r : ℤ) := R.filter (fun z => residue a z=r)
    have hp : 0 < (a:ℤ) := by exact_mod_cast (g.pA a ha).1.pos
    have hf : ∀ z∈R,residue a z∈J := fun z hz => RectangleActualIncidence.row_mem_tier hz
    have H (r : ℤ) (hr : r∈J) :
        (∑ z∈S r,(rwTier A B T a z)^3) ≤ (4*C*T)*mass V (a:ℤ) r := by
      obtain ⟨hr0,hra⟩ := RectangleExactResidue.tier_range V hp hr
      have h (z : ℕ×ℤ) (hz : z∈S r) : z∈keys A B :=
        hG ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1)
      have hSa : S r ⊆ B.product (gaps A) := fun z hz => h z hz
      have hSr (z : ℕ×ℤ) (hz : z∈S r) : (-dilate z) % (a:ℤ)=r := (Finset.mem_filter.mp hz).2
      have hdz (z : ℕ×ℤ) (hz : z∈S r) :
          dilate z≠0 ∧ (dilate z).natAbs < K^3 := by
        obtain ⟨hzB,hzh⟩ := Finset.mem_product.mp (h z hz)
        obtain ⟨hne,hgap⟩ := RectangleActualRows.gap_small g.wA z.2 hzh
        exact RectangleRowInputs.bounded_dilation g.hK (g.pB _ hzB).1.pos (g.pB _ hzB).2.2 hne hgap
      have hclass := RectangleExactResidue.class_budget B (gaps A) (ints B) V (S r)
        (a:ℤ) r C hK hp hr0 hra hB hSa hSr hdz hC
      calc
        _ = ∑ z∈S r,(rowWeight A B a z)^3 := by
          apply Finset.sum_congr rfl
          intro z hz
          unfold rwTier
          rw [if_pos (hf z (Finset.mem_filter.mp hz).1)]
        _ ≤ 2*C*(mass V (a:ℤ) r)^2 := hclass
        _ ≤ _ := by
          have he := (Finset.mem_filter.mp hr).2.2.2.le
          calc
            _ = (2*C*mass V (a:ℤ) r)*mass V (a:ℤ) r := by ring
            _ ≤ (2*C*(2*T))*mass V (a:ℤ) r :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
            _ = _ := by ring
    calc
      _ = ∑ r∈J,∑ z∈S r,(rwTier A B T a z)^3 :=
        (Finset.sum_fiberwise_of_maps_to hf (fun z => (rwTier A B T a z)^3)).symm
      _ ≤ ∑ r∈J,(4*C*T)*mass V (a:ℤ) r := Finset.sum_le_sum H
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (RectangleExactResidue.sum_mass_le V _ J)
  unfold rowCube
  calc
    _ ≤ ∑ a∈A,(4*C*T)*V.card := Finset.sum_le_sum hlocal
    _ = (4*C*T)*(A.card*V.card) := by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    _ ≤ (4*C*T)*(M*M^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul g.hA hv)
    _ = _ := by ring

end RectangleActualBudgets
