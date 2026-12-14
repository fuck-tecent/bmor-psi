import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridDecode
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.ACExtra

/-! Turn the integer checks into bounds for the real cell. -/

namespace PM.Grid.Box

variable {b : Box}

private lemma unpack (hb : b.check = true) :
    b.basic = true ∧ (b.small = true ∨ b.extra = true) ∧ b.tidy = true := by
  simpa only [check,Bool.and_eq_true,Bool.or_eq_true,and_assoc] using hb

private lemma raw_d (hb : b.check = true) : b.S+b.T+180150*K ≤ b.H := by
  have h₀ := (unpack hb).1
  rw [basic,decide_eq_true_eq] at h₀
  exact h₀.2.2.2.2.2.2.2.2.1

private lemma raw_min (hb : b.check = true) : 180090*K ≤ b.d := by
  have h₀ := raw_d hb
  unfold d
  omega

theorem hd_eq (hb : b.check = true) : b.cell.d = (b.d : ℝ)/M := by
  have h₀ := raw_d hb
  rw [Cell.d,d,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  norm_num [cell,M,K]
  ring

theorem hh_eq (hb : b.check = true) : b.cell.h = (b.h : ℝ)/M := by
  have h₁ := (unpack hb).1
  rw [basic,decide_eq_true_eq] at h₁
  have h₀ : 520000*K ≤ b.H := h₁.2.2.2.2.2.2.1
  rw [Cell.h,h,Nat.cast_sub (by omega)]
  norm_num [cell,M,K]
  ring

theorem hu_eq (hb : b.check = true) : b.cell.u = (b.u : ℝ)/M := by
  have h₀ := raw_min hb
  rw [Cell.u,hd_eq hb,u,Nat.cast_min,Nat.cast_sub (by omega),
    ← min_div_div_right (Nat.cast_nonneg _)]
  generalize b.d = x
  congr 1 <;> norm_num [M,K]
  ring

theorem hu (hb : b.check = true) : 0.18 ≤ b.cell.u := by
  have hv : 180000*K ≤ b.u := by
    have h₀ := raw_min hb
    exact le_min (by unfold K;norm_num) (by omega)
  rw [hu_eq hb]
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr hv
  generalize b.u = x at h₁ ⊢
  norm_num only [M,K,Nat.cast_mul,Nat.cast_ofNat] at h₁ ⊢
  linarith

private lemma posM : 0 < (M : ℝ) := by norm_num [M,K]

theorem valid (hb : b.check = true) : b.cell.Valid := by
  have h₀ := (unpack hb).1
  rw [basic,decide_eq_true_eq] at h₀
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩ := h₀
  constructor
  · have ha := Nat.cast_lt (α:=ℝ) |>.mpr a₀
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_ofNat] at ha ⊢
    linarith
  · exact (div_lt_div_iff_of_pos_right posM).mpr (Nat.cast_lt.mpr a₁)
  · have ha := Nat.cast_le (α:=ℝ) |>.mpr a₂
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_ofNat] at ha ⊢
    linarith
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr a₃) posM.le
  · exact (div_lt_div_iff_of_pos_right posM).mpr (Nat.cast_lt.mpr a₄)
  · have ha := Nat.cast_le (α:=ℝ) |>.mpr a₅
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_ofNat] at ha ⊢
    linarith
  · have ha := Nat.cast_le (α:=ℝ) |>.mpr a₆
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_ofNat] at ha ⊢
    linarith
  · have ha := Nat.cast_le (α:=ℝ) |>.mpr a₇
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_ofNat] at ha ⊢
    linarith
  · have ha := Nat.cast_le (α:=ℝ) |>.mpr a₈
    norm_num [Cell.d,cell,M,K] at ha ⊢
    linarith
  · rcases a₉ with h|h
    · exact Or.inl (by simp only [cell,h.1,h.2,and_self])
    · exact Or.inr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) posM.le)

private lemma raw_t (hb : b.check = true) (ht : b.cell.t < b.cell.h) : b.t < b.h := by
  rw [hh_eq hb] at ht
  exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right posM).mp ht)

theorem feeOK (hb : b.check = true) : b.cell.feeOK := by
  intro ht
  have h₀ := (unpack hb).2.2
  rw [tidy,decide_eq_true_eq] at h₀
  have hc := h₀.1.resolve_left (not_le.mpr (raw_t hb ht))
  have ha := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [hh_eq hb]
  generalize b.h = x at ha ⊢
  norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at ha ⊢
  linarith only [ha]

private lemma small_valid (hb : b.check = true) (h₀ : b.small = true) :
    b.cell.Double := by
  rw [small,decide_eq_true_eq] at h₀
  constructor
  · left
    have ha := Nat.cast_le (α:=ℝ) |>.mpr h₀.1
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_ofNat] at ha ⊢
    linarith only [ha]
  · intro ht
    have ha := Nat.cast_le (α:=ℝ) |>.mpr (h₀.2.resolve_left (not_le.mpr (raw_t hb ht)))
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at ha ⊢
    linarith only [ha]

private lemma extra_valid (h₀ : b.extra = true) : b.cell.Extra := by
  rw [extra,decide_eq_true_eq] at h₀
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h₀
  constructor
  · have ha := Nat.cast_le (α:=ℝ) |>.mpr h₁
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_ofNat] at ha ⊢
    linarith only [ha]
  · have ha := Nat.cast_le (α:=ℝ) |>.mpr h₂
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at ha ⊢
    linarith only [ha]
  · have ha := Nat.cast_le (α:=ℝ) |>.mpr h₃
    norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at ha ⊢
    linarith only [ha]
  · rcases h₄ with h|⟨h,h'⟩
    · left
      have ha := Nat.cast_le (α:=ℝ) |>.mpr h
      norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at ha ⊢
      linarith only [ha]
    · right
      have ha := Nat.cast_le (α:=ℝ) |>.mpr h
      have ha' := Nat.cast_le (α:=ℝ) |>.mpr h'
      norm_num only [cell,M,K,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at ha ha' ⊢
      exact ⟨by linarith only [ha],by linarith only [ha']⟩

theorem canPack (hb : b.check = true) : PM.CanPack b.cell := by
  rcases (unpack hb).2.1 with h | h
  · exact CanPack.of_double (valid hb) (small_valid hb h)
  · exact Extra.canPack (valid hb) (extra_valid h)

end PM.Grid.Box
