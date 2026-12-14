import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.WholeStrip
import Mathlib.Data.Nat.Sqrt
open Finset
namespace Estermann
noncomputable section

def points (q f M : ℕ) : ℕ :=
  (((Ioc 0 (M+f).sqrt).product (Icc 1 (M+f))).filter fun xy =>
    xy.1 ≤ xy.2 ∧ q^2+f ≤ xy.1*xy.2 ∧ xy.1*xy.2 ≤ M+f ∧ xy.1*xy.2 ≡ f [MOD q]).card

def mass (q f M : ℕ) : ℝ := ∑ x ∈ Ioc 0 (M+f).sqrt,
  ((Icc (lowerEdge (q^2+f-1) x) (upperEdge (M+f) x)).card:ℝ)*rowWeight q f x

theorem section_eq {x q f M : ℕ} (hx : 0 < x) (hf : 0 < f) :
    Icc (lowerEdge (q^2+f-1) x) (upperEdge (M+f) x) =
      (Icc 1 (M+f)).filter (fun y => x ≤ y ∧ q^2+f ≤ x*y ∧ x*y ≤ M+f) := by
  ext y
  simp only [lowerEdge,upperEdge,mem_Icc,mem_filter,max_le_iff,Nat.succ_le_iff,
    Nat.div_lt_iff_lt_mul hx,Nat.le_div_iff_mul_le hx, Nat.mul_comm y x]
  have hy : y ≤ x*y := Nat.le_mul_of_pos_left y hx
  omega

theorem points_sub_mass {q f M : ℕ} (hf : 0 < f) :
    (points q f M : ℝ) - mass q f M =
       ∑ x ∈ Ioc 0 (M+f).sqrt, stripRow q f (q^2+f-1) (M+f) x := by
  simp only [stripRow,rowError,sum_sub_distrib,mass]
  congr 1
  unfold points
  rw [← sum_boole, Finset.product_eq_sprod,sum_product]
  apply sum_congr rfl
  intro x hx
  rw [rowHits, section_eq (mem_Ioc.mp hx).1 hf, sum_filter]
  apply sum_congr rfl
  intro y _
  split_ifs <;> simp_all

theorem fixed_modulus (f : ℕ) (hf : 0 < f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M q K : ℕ, 2 ≤ M → 0 < q → q^2 ≤ M → 0 < K →
      let T := (M+f).sqrt
      |(points q f M : ℝ)-mass q f M| ≤ (1+(Nat.log 2 T:ℝ)) *
        ((1+(K:ℝ)+(T:ℝ)/q)*(C*(q:ℝ)^(1/2+δ:ℝ)) +
          (2*(T:ℝ)+3*((M:ℝ)+f)/K)*(f/q:ℝ)) := by
  obtain ⟨C,hC,boxes⟩ := long_boxes f hf δ hδ
  refine ⟨C,hC,?_⟩
  intro M q K _ hq hqM hK T
  let V := C*(q:ℝ)^(1/2+δ:ℝ)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hb : BoxControl q f V := by
    intro L H a b
    exact (boxes q L H a b hq).trans_eq (by dsimp [V]; ring)
  have h := prefix_strip (T:=T) hq hf hK
    (show q^2+f-1 ≤ M+f by omega) (Nat.sqrt_le' (M+f)) hV hb
  rw [points_sub_mass hf]
  simpa only [V,Nat.cast_add] using h
end
end Estermann
