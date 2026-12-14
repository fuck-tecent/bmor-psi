import Mathlib
open Finset
namespace BregmanAux
variable {n : ℕ}
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
def options (B : Fin n → Finset (Fin n)) (π σ : P n) (i : Fin n) :=
  (B i).filter (fun j => π i ≤ π (σ.symm j))
noncomputable def weight (B : Fin n → Finset (Fin n)) (π σ : P n) (k : ℕ) : ℝ :=
  ∏ i ∈ (univ.filter fun i : Fin n => k ≤ (π i).val), ((options B π σ i).card : ℝ)⁻¹
private theorem kraft (B : Fin n → Finset (Fin n)) (π : P n) (k : ℕ) (hk : k ≤ n)
    (S : Finset (P n)) (ok : ∀ σ ∈ S, ∀ i, σ i ∈ B i)
    (agree : ∀ σ ∈ S, ∀ τ ∈ S, ∀ i, (π i).val < k → σ i = τ i) :
    ∑ σ ∈ S, weight B π σ k ≤ 1 := by
  classical
  by_cases hn : k=n
  · subst k
    have hh : S.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => Equiv.ext (fun i => agree x hx y hy i (π i).isLt))
    have hw (σ : P n) : weight B π σ n=1 := by simp [weight, Nat.not_le_of_gt (π _).isLt]
    simpa [hw] using (show (S.card:ℝ)≤1 by exact_mod_cast hh)
  by_cases hS : S.Nonempty
  · obtain ⟨τ,hτ⟩ := hS
    let i := π.symm ⟨k,by omega⟩
    have hi : (π i).val=k := by simp [i]
    let T := options B π τ i
    have heq (σ) (hσ : σ ∈ S) : options B π σ i=T := by
      ext j
      simp only [T,options,mem_filter]
      apply and_congr_right
      intro _
      apply not_iff_not.mp
      simp only [not_le]
      constructor <;> intro h
      · have e := agree σ hσ τ hτ (σ.symm j) (by change (π (σ.symm j)).val < k;simpa [←hi] using h)
        have e' : τ.symm j=σ.symm j := τ.injective (by simpa using e)
        rwa [e']
      · have e := agree τ hτ σ hσ (τ.symm j) (by change (π (τ.symm j)).val < k;simpa [←hi] using h)
        have e' : σ.symm j=τ.symm j := σ.injective (by simpa using e)
        rwa [e']
    have memT (σ) (hσ : σ∈S) : σ i ∈ T := by rw [←heq σ hσ];simp [options,ok σ hσ i]
    have tpos : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,memT τ hτ⟩
    have split (σ) (hσ : σ∈S) : weight B π σ k = (T.card:ℝ)⁻¹ * weight B π σ (k+1) := by
      have e : (univ.filter fun j : Fin n => k ≤ (π j).val) = insert i (univ.filter fun j : Fin n => k+1 ≤ (π j).val) := by
        ext j
        simp only [mem_filter,mem_univ,true_and,mem_insert]
        have eq : (π j).val=k ↔ j=i := by rw [←hi,Fin.val_inj,π.injective.eq_iff]
        omega
      simp [weight,e,hi,heq σ hσ,mul_comm]
    calc
      _ = (T.card:ℝ)⁻¹ * ∑ σ ∈ S, weight B π σ (k+1) := by rw [mul_sum];exact sum_congr rfl split
      _ ≤ (T.card:ℝ)⁻¹ * ∑ _ ∈ T, (1:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Finset.sum_fiberwise_of_maps_to memT]
        apply sum_le_sum
        intro j hj
        apply kraft B π (k+1) (by omega)
        · intro σ hσ;exact ok σ (mem_filter.mp hσ).1
        · intro σ hσ ρ hρ v hv
          obtain ⟨hs,es⟩ := mem_filter.mp hσ
          obtain ⟨hr,er⟩ := mem_filter.mp hρ
          by_cases hv' : (π v).val<k
          · exact agree σ hs ρ hr v hv'
          · have ev : v=i := π.injective (Fin.ext (by omega))
            subst v
            exact es.trans er.symm
      _ = 1 := by simp [ne_of_gt tpos]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
termination_by n-k
end BregmanAux

namespace BregmanAux
private def tailN {n : ℕ} (T : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (j : Fin n) :=
  (T.filter (fun k => π j ≤ π k)).card
private theorem tailProd {n : ℕ} (T : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    ∏ j ∈ T, tailN T π j = T.card.factorial := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hn : T.Nonempty
    · obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image T (fun j => π j) hn
      have he (j) (hj : j ∈ T.erase m) : tailN T π j = tailN (T.erase m) π j := by
        unfold tailN
        congr 1
        ext k
        simp only [mem_filter,mem_erase]
        have hne := (mem_erase.mp hj).1
        have hle := hmin j (mem_erase.mp hj).2
        have hlt : π m < π j := lt_of_le_of_ne hle (fun e => hne (π.injective e.symm))
        grind
      have hhead : tailN T π m = T.card := by rw [tailN,filter_eq_self.mpr hmin]
      rw [←mul_prod_erase T _ hm,hhead,prod_congr rfl he, ih _ (erase_ssubset hm)]
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hn)
      rw [card_erase_of_mem hm,hk,Nat.factorial_succ]
      simp
    · simp [not_nonempty_iff_eq_empty.mp hn]
private theorem tailSwap {n : ℕ} (T : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    {x y : Fin n} (hx : x∈T) (hy : y∈T) :
    tailN T (π * Equiv.swap x y) x = tailN T π y := by
  classical
  apply card_bij (fun j _ => Equiv.swap x y j)
  · intro j hj
    obtain ⟨hj',hl⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨by by_cases h:j=x <;> by_cases h':j=y <;> simp_all [Equiv.swap_apply_def],by simpa [Equiv.Perm.mul_apply] using hl⟩
  · intro x _ y _ e; exact (Equiv.swap _ _).injective e
  · intro j hj
    obtain ⟨hj',hl⟩ := mem_filter.mp hj
    refine ⟨Equiv.swap x y j,mem_filter.mpr ⟨?_,?_⟩,by simp⟩
    · by_cases h:j=x <;> by_cases h':j=y <;> simp_all [Equiv.swap_apply_def]
    · simpa [Equiv.Perm.mul_apply] using hl
private theorem tailAverage {n : ℕ} (T : Finset (Fin n)) {x : Fin n} (hx : x∈T) :
    (∑ π : Equiv.Perm (Fin n), Real.log (tailN T π x)) =
      (Fintype.card (Equiv.Perm (Fin n)):ℝ) * Real.log T.card.factorial / T.card := by
  classical
  have hpos : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  apply (eq_div_iff (ne_of_gt hpos)).mpr
  have eq (y) (hy : y∈T) : (∑ π : Equiv.Perm (Fin n), Real.log (tailN T π y)) = ∑ π : Equiv.Perm (Fin n), Real.log (tailN T π x) := by
    simp_rw [←tailSwap T _ hx hy]
    exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap x y)) (fun π => Real.log (tailN T π x))
  calc
    _ = ∑ y ∈ T, ∑ π : Equiv.Perm (Fin n), Real.log (tailN T π y) := by
      rw [sum_congr rfl eq];simp [mul_comm]
    _ = _ := by
      rw [sum_comm]
      have hh (π : Equiv.Perm (Fin n)) : ∑ y ∈ T, Real.log (tailN T π y) = Real.log T.card.factorial := by
        rw [←tailProd T π, Nat.cast_prod, Real.log_prod]
        intro j hj
        exact_mod_cast (Finset.card_ne_zero.mpr ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩⟩ : tailN T π j ≠ 0)
      simp [hh]
end BregmanAux
namespace BregmanAux
private theorem overall {n : ℕ} (B : Fin n → Finset (Fin n)) (S : Finset (P n))
    (ok : ∀ σ ∈ S, ∀ i, σ i ∈ B i) (hS : S.Nonempty) :
    Real.log S.card ≤ ∑ i, Real.log (B i).card.factorial / (B i).card := by
  classical
  let m : ℝ := S.card
  let t : ℝ := Fintype.card (P n)
  have hm : 0 < m := by dsimp [m];exact_mod_cast Finset.card_pos.mpr hS
  have ht : 0 < t := by dsimp [t];exact_mod_cast Fintype.card_pos
  have hopt (π σ : P n) (hs : σ∈S) (i) : 0 < ((options B π σ i).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨σ i,by simp [options,ok σ hs i]⟩
  let L (π σ : P n) := ∑ i, Real.log (options B π σ i).card
  have bound (π) : m*Real.log m ≤ ∑ σ∈S, L π σ := by
    have k := kraft B π 0 (Nat.zero_le n) S ok (by simp)
    have oneterm (σ) (hs : σ∈S) : Real.log m - L π σ ≤ m*weight B π σ 0-1 := by
      have hw : 0 < weight B π σ 0 := Finset.prod_pos (fun i _ => inv_pos.mpr (hopt π σ hs i))
      have h := Real.log_le_sub_one_of_pos (mul_pos hm hw)
      rw [Real.log_mul hm.ne' hw.ne'] at h
      have he : Real.log (weight B π σ 0) = - L π σ := by
        simp only [weight,Nat.zero_le,Finset.filter_true, Real.log_prod (fun i _ => inv_ne_zero (hopt π σ hs i).ne'),Real.log_inv,L,sum_neg_distrib]
      linarith
    have hh := sum_le_sum oneterm
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum, mul_one] at hh
    have := mul_le_mul_of_nonneg_left k hm.le
    change m*Real.log m - _ ≤ _ - m at hh
    linarith
  have permSum (σ) (hs : σ ∈ S) (i) : (∑ π : P n, Real.log (options B π σ i).card) = t * (Real.log (B i).card.factorial / (B i).card) := by
    let f (π : P n) := Real.log (tailN (B i) π (σ i))
    have ee (π : P n) : Real.log (options B π σ i).card = f (π*σ.symm) := by
      simp [f,options,tailN,Equiv.Perm.mul_apply]
    simp_rw [ee]
    refine (Equiv.sum_comp (Equiv.mulRight σ.symm) f).trans ?_
    simpa [f,t,mul_div_assoc] using tailAverage (B i) (ok σ hs i)
  have allSum (σ) (hs : σ∈S) : (∑ π : P n, L π σ) = t * ∑ i, Real.log (B i).card.factorial / (B i).card := by
    dsimp only [L]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl (fun i _ => permSum σ hs i)
  have hh := Finset.sum_le_sum (s := (univ : Finset (P n))) (fun π _ => bound π)
  rw [sum_comm, sum_congr rfl allSum] at hh
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  change t*(m*Real.log m) ≤ m*(t*_) at hh
  have scaled : (t*m)*Real.log m ≤ (t*m)*(∑ i, Real.log (B i).card.factorial / (B i).card) := by linarith only [hh]
  exact le_of_mul_le_mul_left scaled (mul_pos ht hm)
end BregmanAux


theorem Conjectures.Goldbach.Bregman1973MincPermanentUpperBound : (letI := Classical.propDecidable;
∀ (n : ℕ), 1 ≤ n →
  ∀ (A : Fin n → Fin n → ℕ),
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    (∀ i, 1 ≤ ∑ j : Fin n, A i j) →
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (A i (σ i) : ℝ)) ≤
    ∏ i : Fin n,
      ((Nat.factorial (∑ j : Fin n, A i j) : ℝ) ^
        ((1 : ℝ) / ((∑ j : Fin n, A i j : ℕ) : ℝ)))) := by
  classical
  letI := Classical.propDecidable
  intro n hn A hA hrows
  let B (i : Fin n) := Finset.univ.filter (fun j => A i j=1)
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ∈ B i)
  have ok (σ) (hs : σ∈S) := (Finset.mem_filter.mp hs).2
  have degree (i) : (B i).card = ∑ j, A i j := by
    simp only [B,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    rcases hA i j with h|h <;> simp [h]
  have per : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (A i (σ i) : ℝ)) = S.card := by
    simp only [S,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs with h
    · have one (i) : (A i (σ i):ℝ)=1 := by exact_mod_cast (Finset.mem_filter.mp (h i)).2
      simp [one]
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have zero : A i (σ i) = 0 := (hA i (σ i)).resolve_right (by simpa [B] using hi)
      simpa using Finset.prod_eq_zero (Finset.mem_univ i) (show (A i (σ i):ℝ)=0 by exact_mod_cast zero)
  refine le_trans per.le ?_
  by_cases hs : S.Nonempty
  · have p : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    have e := BregmanAux.overall B S ok hs
    have fac (i : Fin n) : 0 < ((B i).card.factorial:ℝ) := by positivity
    have term (i : Fin n) : 0 < ((B i).card.factorial:ℝ)^(1 / ((B i).card:ℝ)) := Real.rpow_pos_of_pos (fac i) _
    simp_rw [←degree]
    apply (Real.log_le_log_iff p (Finset.prod_pos fun i _ => term i)).mp
    rw [Real.log_prod (fun i _ => (term i).ne')]
    simpa only [Real.log_rpow (fac _),one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using e
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp only [Finset.card_empty,Nat.cast_zero]
    exact Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

