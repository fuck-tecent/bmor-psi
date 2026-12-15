import Conjectures.Goldbach.Anon16Fermat5p37.Part5Primary
import Conjectures.Goldbach.Anon16Fermat5p37.Part5Class
import Conjectures.Goldbach.Anon16Fermat5p37.Part5Coverage

/- Based on kkkkkkyle's Anon16Fermat5p13 BStep, BHeight and BConclusion
(01d27d29b). The two residue rows at 149 are additional invariants.
They detect the unit direction missed by reduction at 37.

Part5Cyclo constructs the two places and splits H. Part5Extract gives
factorize under the class number hypothesis. Part5Primary proves the unit
criterion via sixteen distinct depths and the remaining direction at 149.
Part5Class and Part5Coverage discharge the class number hypothesis by
norm descent with the finite bound from Part5Field. -/
noncomputable section
namespace F537Real
open NumberField
open scoped NumberField
local instance : Fact (Nat.Prime 149) := ⟨by decide⟩

/-- The norm certificates and descent prove principality for every ideal class. -/
theorem class37 : ¬37 ∣ NumberField.classNumber K := by
  rw [NumberField.classNumber_eq_one_iff.mpr (Table.pid Table.covered)]
  decide

variable {P : Places} {q b a : R}

/-- If q is nonzero in this residue field, some linear factor vanishes.
Ratios of the surviving factors are then ratios of differences. -/
def Row (r : R →+* ZMod 149) (s m : ℕ) (t : Factors P q b a) : Prop :=
  (r q = 0 ∧ ∀ i l, r (↑(t.E i / t.E l) : R)^m = 1) ∨
  (∃ j : Fin 18, ∀ i l, i ≠ j → l ≠ j →
    r (↑(t.E i / t.E l) : R)^m = ((v s i - v s j) / (v s l - v s j))^m)

private theorem pow149 : ∀ x : ZMod 149, x ≠ 0 → (x^37)^4 = 1 := by
  decide +kernel

private theorem val_inj (s : ℕ) (hs : s = 1 ∨ s = 2) :
    ∀ i j : Fin 18, i ≠ j → v s i ≠ v s j := by
  rcases hs with rfl|rfl <;> decide +kernel

theorem factor_ratio (t : Factors P q b a) (r : R →+* ZMod 149) (m : ℕ)
    (hm : 4 ∣ m) (i l : Fin 18) (hi : r (t.F i) ≠ 0) (hl : r (t.F l) ≠ 0) :
    r (↑(t.E i / t.E l) : R)^m = (r (t.F i) / r (t.F l))^m := by
  have eq (j : Fin 18) (hj : r (t.F j) ≠ 0) :
      r (t.F j)^m = r (t.E j)^m := by
    rw [t.extract,map_mul,map_pow] at hj ⊢
    have hn : r (t.X j) ≠ 0 := fun h => hj (by rw [h];norm_num)
    obtain ⟨k,rfl⟩ := hm
    rw [mul_pow,pow_mul (r (t.X j)^37),pow149 _ hn,one_pow,one_mul]
  have hne : r (t.E l) ≠ 0 := ((t.E l).isUnit.map r).ne_zero
  rw [div_pow,eq i hi,eq l hl,eq_div_iff (pow_ne_zero _ hne),←mul_pow,←map_mul]
  have h : (↑(t.E i / t.E l) : R) * ↑(t.E l) = ↑(t.E i) := by
    rw [← Units.val_mul,div_mul_cancel]
  rw [h]

theorem residue_row (h : Datum P q b a) (t : Factors P q b a)
    (r : R →+* ZMod 149) (s m : ℕ) (hs : s = 1 ∨ s = 2) (hm : 4 ∣ m)
    (hr : r (q*H b (a*q^2)) = 0)
    (hf : ∀ i, r (t.F i) = r b + r (a*q^2) * v s i) :
    Row r s m t := by
  by_cases hq : r q = 0
  · have hb : r b ≠ 0 := by
      have hc := h.cp.map r
      rw [hq,isCoprime_zero_left] at hc
      exact hc.ne_zero
    have eq (i : Fin 18) : r (t.F i) = r b := by simp [hf,hq]
    refine Or.inl ⟨hq,fun i l => ?_⟩
    rw [factor_ratio t r m hm i l (by rwa [eq]) (by rwa [eq]),eq,eq,div_self hb,one_pow]
  have hn : r (a*q^2) ≠ 0 := by
    rw [map_mul,map_pow]
    refine mul_ne_zero ?_ (pow_ne_zero _ hq)
    rcases h.c with ha|ha
    · rw [ha,map_one]; exact one_ne_zero
    · rw [ha,map_ofNat]; decide
  rw [t.prod,map_mul,map_mul,map_ofNat,map_prod] at hr
  have hp := (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hq)).resolve_left
    (by decide : (37 : ZMod 149) ≠ 0)
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hp
  have eq (i : Fin 18) : r (t.F i) = r (a*q^2) * (v s i - v s j) := by
    rw [hf, mul_sub]
    rw [hf] at hj
    linear_combination hj
  have nz (i : Fin 18) (hi : i ≠ j) : r (t.F i) ≠ 0 := by
    rw [eq]
    exact mul_ne_zero hn (sub_ne_zero.mpr (val_inj s hs i j hi))
  refine Or.inr ⟨j,fun i l hi hl => ?_⟩
  rw [factor_ratio t r m hm i l (nz i hi) (nz l hl),eq,eq,mul_div_mul_left _ _ hn]

theorem force_rows (h : Datum P q b a) (t : Factors P q b a) :
    P.r q = 0 ∧ P.s q = 0 := by
  have he (i l : Fin 18) := (primary_test P _ (t.primary i l)).1
  rcases residue_row h t P.r 1 28 (.inl rfl) (by decide) h.first t.row1 with
    ⟨hr,er⟩ | ⟨j,er⟩ <;>
    rcases residue_row h t P.s 2 4 (.inr rfl) (by decide) h.second t.row2 with
      ⟨hs,es⟩ | ⟨k,es⟩
  · exact ⟨hr,hs⟩
  · obtain ⟨i,l,hi,hl,hne⟩ := nonconstant k
    exact False.elim (hne ((es i l hi hl).symm.trans ((he i l).trans (er i l))))
  · obtain ⟨i,l,hi,hl,hne⟩ := nonconstant_first j
    exact False.elim (hne ((er i l hi hl).symm.trans ((he i l).symm.trans (es i l))))
  · obtain ⟨i,l,hij,hik,hlj,hlk,hne⟩ := mismatch j k
    exact False.elim (hne ((es i l hik hlk).symm.trans ((he i l).trans (er i l hij hlj))))

/-- Reduce the first two factors at the first place. Their common value is
nonzero, so the primary ratio is a 37th power. -/
theorem split_pair (h : Datum P q b a) (t : Factors P q b a) (hr : P.r q = 0) :
    ∃ x y : R, IsCoprime x y ∧ Associated t.d (x^37-y^37) := by
  have hb : P.r b ≠ 0 := by
    have hc := h.cp.map P.r
    rw [hr,isCoprime_zero_left] at hc
    exact hc.ne_zero
  have eq (i : Fin 18) : P.r (t.F i) = P.r b := by simp [t.row1,hr]
  have he : P.r (↑(t.E 0 / t.E 1) : R)^4 = 1 := by
    rw [factor_ratio t P.r 4 dvd_rfl 0 1 (by rwa [eq]) (by rwa [eq]),eq,eq,div_self hb,one_pow]
  obtain ⟨u,hu⟩ := (primary_test P _ (t.primary 0 1)).2 he
  let e : R := ↑((t.E 1)⁻¹)
  have h0 : t.F 0 * e = (t.X 0*u)^37 := by
    rw [t.extract,mul_assoc,mul_pow,← hu,div_eq_mul_inv,Units.val_mul]
  have h1 : t.F 1 * e = t.X 1^37 := by
    rw [t.extract,mul_assoc,show (↑(t.E 1) : R)*e=1 from (t.E 1).mul_inv,mul_one]
  have hc := (isCoprime_mul_unit_right ((t.E 1)⁻¹).isUnit _ _).mpr t.cop
  change IsCoprime (t.F 0 * e) (t.F 1 * e) at hc
  rw [h0,h1] at hc
  refine ⟨t.X 0*u,t.X 1,?_,t.diff.trans ?_⟩
  · exact (hc.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 37 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 37 ≠ 0))
  · exact ⟨(t.E 1)⁻¹,by rw [sub_mul]; exact congrArg₂ (· - ·) h0 h1⟩


end F537Real
