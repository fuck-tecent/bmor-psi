import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Parameters
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Feasible
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Allocation

section

/-! Both retained and repaired weights are filtered by the labels
of their descending prime lists. The Rosser tests themselves remain
exact and are handled by the Fourier expansion. -/
noncomputable section
namespace WangS3.Packets
open Finset WangSieve WangS1.Split
open WangS1 (bin)
open WangS4.Pack (UpperData)
open WangS3.Geometry (Flexible)

def Invariant (k : ℕ) (F : Finset ℕ → Prop) : Prop :=
  ∀ {r : ℕ} (x y : Fin r → ℕ), StrictAnti x → StrictAnti y →
    (∀ i, bin k (x i) = bin k (y i)) → (F (univ.image x) ↔ F (univ.image y))

variable {ι : Type}

structure StableAt (T : ι → Tariff) (B : BadFamily) (k : ℕ) : Prop where
  bad : ∀ j < nGrid, ∀ i, Invariant k (B k (b j) i)
  rows : ∀ j < nGrid, ∀ l, Invariant k ((T l).row k (b j))

def Chosen (T : ι → Tariff) (B : BadFamily) (l : ι) (k : ℕ) (m : ℝ) (S : Finset ℕ) : Prop :=
  (∃ i, B k m i S) ∧ First (B k m) S ∧ ∃ h : ∃ i, (T i).row k m S, h.choose = l

def Carries {α : Type*} (k : ℕ) (F : Finset ℕ → Prop) (v : α → ℝ) (xs : List α) : Prop :=
  ∃ (r : ℕ) (x : Fin r → ℕ), StrictAnti x ∧ F (univ.image x) ∧
    xs.map v = (List.finRange r).map (fun i => bin k (x i))

def Retained (B : BadFamily) (k : ℕ) : Prop :=
  ∀ j < nGrid, ∀ (ν : ℝ), 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ {r : ℕ} (x : Fin r → ℕ), StrictAnti x → ¬ Covered (B k (b j)) (univ.image x) →
      let v := fun i => bin k (x i)
      let xs := List.finRange r
      UpperData (5825/10000-b j) v xs →
      49998/100000 ≤ b j + mass v xs → b j + mass v xs ≤ 582495/1000000 →
      Flexible v xs (b j) ν

def Repaired (T : ι → Tariff) (B : BadFamily) (k : ℕ) : Prop :=
  ∀ j < nGrid, ∀ l, ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ {α : Type} (v : α → ℝ) (xs ys : List α),
      Carries k (Chosen T B l k (b j)) v xs →
      UpperData (5825/10000-b j) v xs →
      UpperData ((T l).d+1/1000000) v ys →
      (∀ p ∈ ys, v p ≤ 5/100) →
      49998/100000 ≤ b j + mass v xs + mass v ys →
      b j + mass v xs + mass v ys ≤ 582495/1000000 →
      Flexible v (xs ++ ys) (b j) ν

end WangS3.Packets
end

end

section

/- Refinement of split.Budget and pack4.Data from the Wang S4 development
(Goldbach-Proofs, Apache-2.0). The labels of one list overshoot by at most
one millionth, even when its length depends on the presieving exponent. -/
noncomputable section
namespace WangS3.Packets
open Finset WangSieve Dyadic2k.RI WangS1.Split WangS4.Pack
open WangS1 (bin)

variable {r k D : ℕ} {x : Fin r → ℕ} {A : ℝ}

theorem narrow_log {δ : ℝ} (hk : (r+2)*1000000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^δ)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ δ + 1/1000000 := by
  have hk0 : 0 < k := by omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ (1/1000000:ℝ) * Real.log (2^k:ℝ) := by
    have h₀ := (Nat.mul_le_mul_right 1000000 (Nat.add_le_add_right hc 2)).trans hk
    have h' : ((I.card:ℝ)+2)*1000000 ≤ (k:ℝ) := by exact_mod_cast h₀
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hprod : 0 < (∏ i∈I,x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0 : ℝ) < (((∏ i∈I,x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'),Real.log_pow,Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum (fun i (_ : i ∈ I) => bin_log hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h,hh,hδ,bin_log hk0 (hp j)]

theorem narrow_data (hk : (r+2)*1000000 ≤ k) (hp : ∀ t, 0 < x t)
    (hA : 0 ≤ A) (hD : (D:ℝ) ≤ (2^k:ℝ)^A) (h : tupleRosserCut D true x) :
    UpperData (A+1/1000000) (fun t => bin k (x t)) (List.finRange r) := by
  have hpos (a : ℕ) : 0 ≤ term (fun t => bin k (x t)) (List.finRange r) a := by
    by_cases ha : a < r
    · rw [term_fin ha]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt ha)]
  refine UpperData.of_cube (by linarith) hpos ?_ ?_ ?_
  · intro a
    by_cases ha : a < r
    · rw [term_fin ha]; exact bin_le _ _
    rw [term_out (le_of_not_gt ha)]; norm_num
  · intro a b hab
    by_cases hb : b < r
    · rw [term_fin hb,term_fin (hab.trans_lt hb)]
      exact WangS1.Split.bin_mono _ (h.1.antitone hab)
    rw [term_out (le_of_not_gt hb)]
    exact hpos a
  intro a ha he
  let t : Fin r := ⟨a,ha⟩
  have ht := h.2.2 t (by simpa [t,Nat.even_add_one])
  have hs : Iic t = initial r (a+1) := by
    ext u
    rw [mem_Iic,mem_initial]
    exact (Nat.lt_succ_iff (m := u.val) (n := a)).symm
  rw [hs] at ht
  have hh := narrow_log hk hp hD _ _ ht
  rw [← acc_fin (show a+1 ≤ r by omega),acc_succ,term_fin ha] at hh
  rw [term_fin ha]
  change acc _ _ _ + 3 * bin k (x t) ≤ _
  linarith


theorem narrow_total (hk : (r+2)*1000000 ≤ k) (hp : ∀ j, 0 < x j)
    (h : ((∏ i, x i : ℕ):ℝ) ≤ (2^k:ℝ)^A) :
    mass (fun i => bin k (x i)) (List.finRange r) ≤ A + 1/1000000 := by
  have hk0 : 0 < k := by omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hδ : (r:ℝ) * Real.log 2 ≤ (1/1000000:ℝ) * Real.log (2^k:ℝ) := by
    have h' : (r:ℝ)*1000000 ≤ (k:ℝ) := by exact_mod_cast ((Nat.mul_le_mul_right _ (Nat.le_add_right r 2)).trans hk)
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hprod : 0 < (∏ i, x i : ℕ) := prod_pos (fun i _ => hp i)
  have hlo := Real.log_le_log (by exact_mod_cast hprod) h
  rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'), Real.log_rpow
    (by positivity)] at hlo
  have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => bin_log hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  rw [mass,← Fin.sum_univ_def]
  apply le_of_mul_le_mul_right _ hL
  linarith only [hlo,hh,hδ]

end WangS3.Packets
end

end

section

/-! Descending initial segments remain initial segments in the ordered
tuple of dyadic labels. Exact Rosser eligibility is imposed separately. -/
noncomputable section
namespace WangS3.Packets
open Finset WangSieve
open WangS1 (bin)
open scoped Classical

variable {r k j : ℕ} {x y : Fin r → ℕ}
  {ι : Type} {T : ι → Tariff} {B : BadFamily}

def down (x : Fin r → ℕ) (i : Fin r) : Fin (i.val+1) → ℕ :=
  fun q => x ⟨q.val,q.isLt.trans_le i.isLt⟩

theorem down_anti (hx : StrictAnti x) (i : Fin r) : StrictAnti (down x i) := by
  intro u v huv
  exact hx (show (⟨u.val,u.isLt.trans_le i.isLt⟩ : Fin r) <
    ⟨v.val,v.isLt.trans_le i.isLt⟩ from huv)

theorem down_eq (hx : StrictAnti x) (i : Fin r) :
    (univ.image x).filter (fun p => x i ≤ p) = univ.image (down x i) := by
  ext p
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨u,rfl⟩,hu⟩
    have h : u ≤ i := le_of_not_gt fun hi => (hx hi).not_ge hu
    exact ⟨⟨u.val,Nat.lt_succ_of_le h⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨⟨⟨u.val,u.isLt.trans_le i.isLt⟩,rfl⟩,hx.antitone
      (show (⟨u.val,u.isLt.trans_le i.isLt⟩ : Fin r) ≤ i from Nat.le_of_lt_succ u.isLt)⟩

theorem Invariant.down_iff {F : Finset ℕ → Prop} (h : Invariant k F)
    (hx : StrictAnti x) (hy : StrictAnti y) (he : ∀ i, bin k (x i) = bin k (y i))
    (i : Fin r) :
    F ((univ.image x).filter (fun p => x i ≤ p)) ↔
      F ((univ.image y).filter (fun p => y i ≤ p)) := by
  rw [down_eq hx,down_eq hy]
  exact h _ _ (down_anti hx i) (down_anti hy i) fun _ => he _

theorem StableAt.covered (h : StableAt T B k) (hj : j < nGrid) :
    Invariant k (Covered (B k (b j))) := by
  have go {r : ℕ} {x y : Fin r → ℕ} (hx : StrictAnti x) (hy : StrictAnti y)
      (he : ∀ i, bin k (x i) = bin k (y i))
      (hc : Covered (B k (b j)) (univ.image x)) : Covered (B k (b j)) (univ.image y) := by
    obtain ⟨p,hp,i,hi⟩ := hc
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact ⟨y u,mem_image_of_mem _ (mem_univ u),i,
      (Invariant.down_iff (h.bad j hj i) hx hy he u).mp hi⟩
  intro r x y hx hy he
  exact ⟨go hx hy he,go hy hx fun i => (he i).symm⟩

theorem StableAt.first (h : StableAt T B k) (hj : j < nGrid) :
    Invariant k (First (B k (b j))) := by
  have go {r : ℕ} {x y : Fin r → ℕ} (hx : StrictAnti x) (hy : StrictAnti y)
      (he : ∀ i, bin k (x i) = bin k (y i))
      (hc : First (B k (b j)) (univ.image x)) : First (B k (b j)) (univ.image y) := by
    intro p hp i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    have hh := hc _ (mem_image_of_mem _ (mem_univ u)) i
      ((Invariant.down_iff (h.bad j hj i) hx hy he u).mpr hi)
    apply filter_eq_self.mpr
    intro q hq
    obtain ⟨v,_,rfl⟩ := mem_image.mp hq
    have hmem : x v ∈ (univ.image x).filter (fun p => x u ≤ p) := by
      rw [hh]
      exact mem_image_of_mem _ (mem_univ v)
    exact hy.antitone (le_of_not_gt fun huv => (hx huv).not_ge (mem_filter.mp hmem).2)
  intro r x y hx hy he
  exact ⟨go hx hy he,go hy hx fun i => (he i).symm⟩

private def assigned (l : ι) (P : ι → Prop) := ∃ h : ∃ i, P i, h.choose = l

theorem StableAt.chosen (h : StableAt T B k) (hj : j < nGrid) (l : ι) :
    Invariant k (Chosen T B l k (b j)) := by
  intro r x y hx hy he
  have hb : (∃ i, B k (b j) i (univ.image x)) ↔ ∃ i, B k (b j) i (univ.image y) :=
    exists_congr fun i => h.bad j hj i _ _ hx hy he
  have hr : (fun i => (T i).row k (b j) (univ.image x)) =
      (fun i => (T i).row k (b j) (univ.image y)) :=
    funext fun i => propext (h.rows j hj i _ _ hx hy he)
  exact and_congr hb (and_congr (h.first hj _ _ hx hy he) (iff_of_eq (congrArg (assigned l) hr)))

theorem chosen_original {l : ι} {m : ℝ} {S : Finset ℕ} (h : Chosen T B l k m S) :
    (T l).row k m S := by
  obtain ⟨_,_,u,rfl⟩ := h
  exact u.choose_spec

theorem chosen_even (he : EvenCells B k) (hj : j < nGrid) {l : ι} {S : Finset ℕ}
    (h : Chosen T B l k (b j) S) : Even S.card := by
  obtain ⟨i,hi⟩ := h.1
  exact he j hj i S hi

end WangS3.Packets
end

end
