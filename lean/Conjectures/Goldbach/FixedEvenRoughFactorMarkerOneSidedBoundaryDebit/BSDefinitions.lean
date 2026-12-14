import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BWResult
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FactorSimplexCount
open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace Marker
open PrimeSimplex Debit

variable {d k x j : ℕ} {δ b : ℝ} {A : Finset (Fin d)}

def coeff (A : Finset (Fin d)) := fun _ : Fin 1 => fun i => if i ∈ A then (1:ℝ) else 0

def face (A : Finset (Fin d)) (δ b : ℝ) := S δ (coeff A) (fun _ => b)

lemma face_iff {v : Fin d → ℝ} :
    face A δ b v ↔ (∀ i, δ ≤ v i) ∧ ∑ i, v i = 1 ∧ ∑ i ∈ A, v i ≤ b := by
  have hs : ∑ i, (if i ∈ A then (1:ℝ) else 0)*v i = ∑ i ∈ A, v i := by
    simp only [ite_mul,one_mul,zero_mul,←sum_filter]
    simp
  simp only [face,S,coeff,hs,forall_const]

def base (d : ℕ) := face (∅ : Finset (Fin d)) ν 0

lemma base_iff {v : Fin d → ℝ} : base d v ↔ (∀ i, ν ≤ v i) ∧ ∑ i, v i = 1 := by
  simp [base,face_iff]

lemma base_sym (d : ℕ) : Sym (base d) := by
  intro v σ
  rw [base_iff,base_iff]
  simp only [Function.comp_apply,Equiv.sum_comp σ v]
  exact and_congr_left fun _ => ⟨fun h i => h (σ i),fun h i => by simpa using h (σ.symm i)⟩

lemma ν_pos : 0 < ν := by norm_num [ν]

def units (x : ℕ) (T : Finset (Fin d → ℕ)) := ((T.card:ℝ)/d.factorial)/PrimeSimplex.Z x

lemma units_mono {T U : Finset (Fin d → ℕ)} (hx : 2 ≤ x) (ht : T ⊆ U) :
    units x T ≤ units x U :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ht))
    (by positivity)) (PrimeSimplex.Z_pos hx).le

lemma unit_limit {A : Finset (Fin (k+1))} (hd : 0 < δ) :
    Tendsto (fun x => units x (ordered (face A δ b) x)) atTop (𝓝 (mass (face A δ b))) := by
  simpa only [score,sum_const,nsmul_eq_mul,mul_one,units,face] using
    (ordered_limit (k:=k) (A:=coeff A) (c:=fun _ => b) hd)

lemma collision_limit (k : ℕ) :
    Tendsto (fun x => units x (multiple (base (k+1)) x)) atTop (𝓝 0) := by
  have h : Tendsto (fun x => ((select (base (k+1)) x).card:ℝ)/PrimeSimplex.Z x)
      atTop (𝓝 (mass (base (k+1)))) := count_limit ν_pos (base_sym _)
  have hh := (unit_limit (A:=(∅:Finset (Fin (k+1)))) (b:=0) ν_pos).sub h
  unfold base at hh
  rw [sub_self] at hh
  apply hh.congr
  intro x
  have hf : (0:ℝ)<(k+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he := PrimeSimplex.partition (base_sym (k+1)) x (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  unfold units
  change ((↑(ordered (base (k+1)) x).card:ℝ) / _ / _ - _ / _) = _
  rw [he,add_div,mul_div_cancel_left₀ _ hf.ne',add_div,base,add_sub_cancel_left]

lemma unique_limit {A : Finset (Fin (k+1))} (hd : ν ≤ δ) :
    Tendsto (fun x => units x (distinct (face A δ b) x)) atTop (𝓝 (mass (face A δ b))) := by
  have h := unit_limit (A:=A) (b:=b) (ν_pos.trans_le hd)
  have hl := h.sub (collision_limit k)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hs : multiple (face A δ b) x ⊆ multiple (base (k+1)) x := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂,h₃⟩ := mem_ordered.mp hp
      exact mem_filter.mpr ⟨mem_ordered.mpr ⟨h₁,h₂,base_iff.mpr
        ⟨fun i => hd.trans (h₃.1 i),h₃.2.1⟩⟩,he⟩
    have hc : (distinct (face A δ b) x).card+(multiple (face A δ b) x).card =
        (ordered (face A δ b) x).card := card_filter_add_card_filter_not _
    have hh : units x (ordered (face A δ b) x) = units x (distinct (face A δ b) x) +
        units x (multiple (face A δ b) x) := by
      unfold units
      rw [←hc,Nat.cast_add,add_div,add_div]
    linarith [units_mono hx hs]
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact units_mono hx (filter_subset _ _)

end Marker
end
