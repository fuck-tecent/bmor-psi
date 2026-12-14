import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SimplexIdentity

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def vCost (m P z : ℕ) (V : ℕ → ℕ → ℕ) (j : ℕ) :=
  let t := mulN m fun i => V i j
  (z*10000*fine*P^m+t-1)/t

def simplexCheck (m B P z b : ℕ) (a : ℕ → ℕ) (p : ℕ → Row) (V : ℕ → ℕ → ℕ) :=
  let c := vCost m P z V
  decide (0<B) && decide (0<P) &&
    allN m (fun j => decide (0<a j)) &&
    identifies m a p (fun _ => B) && inverts m B P a p V &&
    allN m (fun j => decide (z*10000*fine*P^m ≤ c j*mulN m (fun i => V i j))) &&
    decide (unitCost * (a 0 * (stepCount*B + addN m a + m)^m * addN m c) ≤
      b * (mulN m a * m.factorial * (fine * B * stepCount^m)))

theorem simplex_spec {s : Finset (Fin m → ℕ)} {p : ℕ → Row} {a : ℕ → ℕ}
    {V : ℕ → ℕ → ℕ} {B P z b : ℕ} {f : (Fin m → ℕ) → ℝ}
    (hm : 0<m) (hp : ∀ x ∈ s, ∀ j, accepts (p j) x)
    (hx : ∀ x ∈ s, ∑ i, x i = whole*stepCount)
    (hp' : ∀ x ∈ s, ∀ i, 0<x i)
    (hf : ∀ x ∈ s, f x * ((∏ i, x i:ℕ):ℝ) ≤ ((z*10000*stepCount:ℕ):ℝ))
    (h : simplexCheck m B P z b a p V = true) : budget s f b := by
  let c := vCost m P z V
  unfold simplexCheck at h
  dsimp only at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hB,hP⟩,ha⟩,hid⟩,hinv⟩,hcost⟩,hb⟩ := h
  have hval (j : Fin m) : z*10000*fine*P^m ≤ c j * ∏ i : Fin m, V i j := by
    rw [← mulN_spec m (fun i => V i j)]
    exact of_decide_eq_true (allN_spec hcost j)
  refine poly_bound (a:=fun j : Fin m => a j) (c:=fun j : Fin m => c j)
    (t:=fun x j => slack (p j.val) x) (o:=⟨0,hm⟩)
    (show 0<stepCount by decide) hB (fun j => of_decide_eq_true (allN_spec ha j))
    (fun x hx' => total_eq (hp x hx') (hx x hx') hid)
    (inverse_inj hB hP hp hx hinv) hp' hf ?_ ?_
  · intro x hxx
    exact integral_interpolate (u:=fun j : Fin m => a j*slack (p j) x)
      (v:=fun i j : Fin m => V i j) (c:=fun j : Fin m => c j)
      (show 0<stepCount by decide) hB hP (total_eq (hp x hxx) (hx x hxx) hid)
      (vertex_eq (hp x hxx) (hx x hxx) hinv) hval
  · rw [addN_spec, addN_spec, mulN_spec] at hb
    exact hb

end
end RadicalSieve.Mesh
