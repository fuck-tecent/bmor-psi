import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.StripEdges
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.BoxBounds

open Finset
namespace Estermann
noncomputable section

def stripRow (q f A B x : ℕ) : ℝ := rowError q f (lowerEdge A x) (upperEdge B x) x
def BoxControl (q f : ℕ) (V : ℝ) : Prop :=
  ∀ L H a b : ℕ, |boxError q f L H a b| ≤ (1 + ((H-L:ℕ):ℝ)/q)*V

theorem strip_block {q f X K A B L d : ℕ} {V : ℝ} (hq : 0 < q) (hf : 0 < f)
    (hX : 0 < X) (hK : 0 < K) (hAB : A ≤ B) (hXL : X ≤ L+1)
    (hd : d ≤ X/K+1) (hV : 0 ≤ V) (boxes : BoxControl q f V) :
    |∑ x ∈ Ioc L (L+d), stripRow q f A B x| ≤ V +
      (V/q + (2+(X:ℝ)/K+2*(B:ℝ)/(X*K))*((f:ℝ)/q))*d := by
  let D : ℝ := 2+(X:ℝ)/K+2*(B:ℝ)/(X*K)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  by_cases hz : d = 0
  · subst d
    simpa using hV
  have hlh : L+1 ≤ L+d := by omega
  have hw : ((L+d:ℕ):ℝ) - ((L+1:ℕ):ℝ) ≤ (X:ℝ)/K := by
    have hn : L+d ≤ L+1+X/K := by omega
    have hn' := (Nat.cast_le (α:=ℝ)).mpr hn
    push_cast at hn' ⊢
    linarith [(integer_div_bounds (B:=X) hK).1]
  have hX' : (0:ℝ) < X := by exact_mod_cast hX
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hwidth := mass_width hX hXL hlh hAB
  have hDwidth : ((Icc (outerLow A (L+1) (L+d)) (B/(L+1))).card:ℝ) -
      (Icc (innerLow A (L+1) (L+d)) (B/(L+d))).card ≤ D := by
    apply hwidth.trans
    calc
      _ ≤ 2 + (X:ℝ)/K + 2*(B:ℝ)*((X:ℝ)/K)/(X:ℝ)^2 := by gcongr
      _ = D := by dsimp [D]; field_simp
  have he := enclosed_error (L:=L) (H:=L+d) hq hf (lowerEdge A) (upperEdge B)
    (fun x hx => (edge_enclosure (l:=L+1) (h:=L+d) (by omega)
      (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2 A B).1)
    (fun x hx => (edge_enclosure (l:=L+1) (h:=L+d) (by omega)
      (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2 A B).2)
    _ D hD hDwidth (boxes ..) (boxes ..)
  simp only [Nat.add_sub_cancel_left] at he
  refine he.trans_eq ?_
  dsimp [D]
  ring
end
end Estermann
