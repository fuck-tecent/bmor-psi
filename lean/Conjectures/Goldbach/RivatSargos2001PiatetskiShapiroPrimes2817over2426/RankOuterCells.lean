import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankCancellation

/-! Dyadic reduction in the complementary product. The isolated value m=1
and the last incomplete interval are both included. -/
namespace RivatSargos2001
open Finset
noncomputable section

def hbOuterHead (m : ℕ) := if m=1 then 0 else 2^(Nat.log 2 (m-1))
def hbOuterLabels (X : ℕ) := insert 0 ((range (Nat.log 2 X+1)).image (fun j => 2^j))
def hbOuterInterval (M : ℕ) := if M=0 then ({1}:Finset ℕ) else Ioc M (2*M)

theorem hb_outer_labels_card (X : ℕ) : (hbOuterLabels X).card ≤ Nat.log 2 X+2 := by
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_image_le).trans_eq (card_range _)))

private theorem hb_outer_maps {m X : ℕ} (hm : m ∈ Icc 1 X) : hbOuterHead m ∈ hbOuterLabels X := by
  rcases eq_or_ne m 1 with h|h
  · simp [hbOuterHead,h,hbOuterLabels]
  · apply mem_insert_of_mem
    rw [hbOuterHead,ite_eq_right h]
    apply mem_image.mpr
    exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by have := (mem_Icc.mp hm).2; omega))),rfl⟩

private theorem hb_outer_fibre {m M X : ℕ} (hm : 1 ≤ m) (hM : M ∈ hbOuterLabels X) :
    hbOuterHead m=M ↔ m ∈ hbOuterInterval M := by
  rcases mem_insert.mp hM with rfl|h
  · by_cases h1 : m=1 <;> simp [hbOuterHead,hbOuterInterval,h1]
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have hp : 0 < 2^j := by positivity
    simp only [hbOuterInterval,ite_eq_right hp.ne',mem_Ioc]
    by_cases h1 : m=1
    · subst m; simp [hbOuterHead]; omega
    rw [hbOuterHead,ite_eq_right h1]
    have hp' : 0 < m-1 := by omega
    constructor
    · intro he
      have hl := Nat.pow_log_le_self 2 hp'.ne'
      have hr := Nat.lt_pow_succ_log_self (by norm_num : 1<2) (m-1)
      rw [pow_succ',he] at hr
      rw [he] at hl
      omega
    · rintro ⟨hl,hr⟩
      have hh : Nat.log 2 (m-1)=j := le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) hp'.ne').mpr (by rw [pow_succ']; omega)))
        ((Nat.le_log_iff_pow_le (by norm_num) hp'.ne').mpr (by omega))
      rw [hh]

def hbCellSum (γ : ℝ) (X r M h : ℕ) (a b : ℕ → ℂ) :=
  ∑ m ∈ hbOuterInterval M, ∑ n ∈ Icc 1 X,
    if m*n ∈ Ioc (X/2) r then a m*b n*circlePhase ((h:ℝ)*((m*n:ℕ):ℝ)^γ) else 0

def hbCellNorm (γ : ℝ) (X r H M : ℕ) (a b : ℕ → ℂ) :=
  ∑ h ∈ Ico H (2*H), ‖hbCellSum γ X r M h a b‖

theorem hb_cell_split (γ : ℝ) {X r : ℕ} (hr : r≤X) (H : ℕ) (a b : ℕ → ℂ) :
    hbModeNorm γ X r H a b ≤ ∑ M ∈ hbOuterLabels X, hbCellNorm γ X r H M a b := by
  let R := fun (h m : ℕ) => ∑ n ∈ Icc 1 X, if m*n ∈ Ioc (X/2) r then a m*b n*circlePhase ((h:ℝ)*((m*n:ℕ):ℝ)^γ) else 0
  have hseg (h M : ℕ) (hM : M ∈ hbOuterLabels X) :
      (∑ m ∈ (Icc 1 X).filter (fun m => hbOuterHead m=M), R h m)=hbCellSum γ X r M h a b := by
    unfold hbCellSum
    apply sum_subset
    · intro m hm
      obtain ⟨hs,he⟩ := mem_filter.mp hm
      exact (hb_outer_fibre (mem_Icc.mp hs).1 hM).mp he
    · intro m hm hm'
      have hpos : 1 ≤ m := by
        by_cases h : M=0
        · simpa [hbOuterInterval,h] using (show m=1 from by simpa [hbOuterInterval,h] using hm).ge
        · have h' : M < m := (mem_Ioc.mp (by simpa [hbOuterInterval,h] using hm)).1
          omega
      have hbig : X < m := by
        by_contra! h
        exact hm' (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,h⟩,(hb_outer_fibre hpos hM).mpr hm⟩)
      apply sum_eq_zero
      intro n hn
      apply ite_eq_right
      intro h
      have hu := (mem_Ioc.mp h).2.trans hr
      have hl : m ≤ m*n := Nat.le_mul_of_pos_right m (mem_Icc.mp hn).1
      omega
  have hp (h : ℕ) : hbBilinear X (Ioc (X/2) r) a b (fun k => circlePhase ((h:ℝ)*(k:ℝ)^γ)) =
      ∑ M ∈ hbOuterLabels X, hbCellSum γ X r M h a b := by
    change (∑ m ∈ Icc 1 X,R h m) = _
    rw [←sum_fiberwise_of_maps_to (t := hbOuterLabels X) (fun _ hm => hb_outer_maps hm) (R h)]
    exact sum_congr rfl (hseg h)
  unfold hbModeNorm hbCellNorm
  rw [sum_comm]
  exact sum_le_sum (fun h _ => (congrArg norm (hp h)).le.trans (norm_sum_le _ _))

theorem hb_cell_active_geometry {X r M D B : ℕ} (hr : r≤X) {m n : ℕ}
    (hm : m ∈ hbOuterInterval M) (hn : D≤n ∧ n≤B*D) (hk : m*n ∈ Ioc (X/2) r) :
    X < 4*B*(max 1 M)*D ∧ max 1 M*D≤X := by
  have hme : max 1 M ≤ m ∧ m ≤ 2*max 1 M := by
    by_cases h : M=0
    · simp [hbOuterInterval,h] at hm; simp [h,hm]
    · have h1 : 1≤M := by omega
      rw [max_eq_right h1]
      have hh : m ∈ Ioc M (2*M) := by simpa [hbOuterInterval,h] using hm
      exact ⟨(mem_Ioc.mp hh).1.le,(mem_Ioc.mp hh).2⟩
  have h1 := (mem_Ioc.mp hk).1
  have h2 := (mem_Ioc.mp hk).2.trans hr
  have hh := Nat.mul_le_mul hme.2 hn.2
  refine ⟨?_,(Nat.mul_le_mul hme.1 hn.1).trans h2⟩
  have hxx : X < 2*(m*n) := by omega
  exact hxx.trans_le ((Nat.mul_le_mul_left 2 hh).trans_eq (by ring))

theorem hb_estim_of_cells {X r H D B : ℕ} {γ T : ℝ} (hr : r≤X) (hT : 0 ≤ T) (a b : ℕ → ℂ)
    (hb : ∀ n ∈ Icc 1 X, b n≠0 → D≤n ∧ n≤B*D)
    (hcell : ∀ M ∈ hbOuterLabels X, X < 4*B*(max 1 M)*D → max 1 M*D≤X → hbCellNorm γ X r H M a b ≤ T) :
    hbModeNorm γ X r H a b ≤ ((Nat.log 2 X+2:ℕ):ℝ)*T := by
  have hl (M : ℕ) (hM : M ∈ hbOuterLabels X) : hbCellNorm γ X r H M a b ≤ T := by
    by_cases he : ∃ m ∈ hbOuterInterval M, ∃ n ∈ Icc 1 X, b n≠0 ∧ m*n ∈ Ioc (X/2) r
    · obtain ⟨m,hm,n,hn,hb',hk⟩ := he
      obtain ⟨h1,h2⟩ := hb_cell_active_geometry hr hm (hb n hn hb') hk
      exact hcell M hM h1 h2
    · have h0 (h : ℕ) : hbCellSum γ X r M h a b=0 := by
        apply sum_eq_zero; intro m hm; apply sum_eq_zero; intro n hn
        by_cases hk : m*n ∈ Ioc (X/2) r
        · have hz : b n=0 := by by_contra h; exact he ⟨m,hm,n,hn,h,hk⟩
          simp [hk,hz]
        · simp [hk]
      simpa only [hbCellNorm,h0,norm_zero,sum_const_zero] using hT
  calc
    _ ≤ _ := hb_cell_split γ hr H a b
    _ ≤ ∑ _M ∈ hbOuterLabels X, T := sum_le_sum hl
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb_outer_labels_card X) hT

end
end RivatSargos2001
