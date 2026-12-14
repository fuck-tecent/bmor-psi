import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSCuts
open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace Marker
open PrimeSimplex Debit
variable {x n d k j : ℕ} {b : ℝ}

lemma pf_map {p : Fin d → ℕ} (hp : primes p) (hi : Function.Injective p) :
    (num p).primeFactors = univ.map ⟨p,hi⟩ := by
  let e : Fin d ↪ ℕ := ⟨p,hi⟩
  have h : ∀ q ∈ univ.map e, Nat.Prime q := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_map.mp hq
    exact hp i
  have he : ∏ q ∈ univ.map e, q = num p := by rw [prod_map];rfl
  exact (congrArg Nat.primeFactors he.symm).trans (Nat.primeFactors_prod h)

def marked (j x n : ℕ) (b : ℝ) :=
  if n ∈ rough x then Boundary.mark x j (fun v => v ≤ b) n else 0

lemma marker {p : Fin d → ℕ} (hp : p ∈ distinct (base d) x) (j : ℕ) (b : ℝ) :
    marked j x (num p) b =
    ∑ A ∈ univ.powersetCard j, if test A b x p then (1:ℝ) else 0 := by
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  obtain ⟨hpr,hn,_⟩ := mem_ordered.mp hp
  have ht : num p ∈ rough x ↔ ∀ i, ν ≤ t x (p i) := by
    rw [rough,mem_filter,pf_map hpr hi]
    simp [hn]
  have he : Boundary.mark x j (fun v => v ≤ b) (num p) =
      ∑ A ∈ univ.powersetCard j, if ∑ i ∈ A, t x (p i) ≤ b then (1:ℝ) else 0 := by
    rw [Boundary.mark_card,pf_map hpr hi,powersetCard_map]
    have hm (V : Finset (Finset ℕ)) :
        (((V.filter (fun A => ∑ q ∈ A, t x q ≤ b)).card):ℝ) =
        ∑ A ∈ V, if ∑ q ∈ A, t x q ≤ b then (1:ℝ) else 0 := by rw [sum_boole]
    rw [hm,sum_map]
    apply sum_congr rfl
    intro A _
    change (if ∑ q ∈ A.map ⟨p,hi⟩, t x q ≤ b then (1:ℝ) else 0) = _
    rw [sum_map]
    rfl
  rw [marked,he]
  by_cases h : num p ∈ rough x
  · simp [h,test,ht.mp h]
  simp [h,test,mt ht.mpr h]

def cell (d j : ℕ) (b : ℝ) (x : ℕ) :=
  (∑ n ∈ select (base d) x, marked j x n b) / PrimeSimplex.Z x

lemma cell_units (d j x : ℕ) (b : ℝ) :
    cell d j b x = ∑ A ∈ (univ : Finset (Fin d)).powersetCard j, units x (window A b x) := by
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
  have hh := accounting (base_sym d) x (fun n => marked j x n b)
  have ht : (∑ p ∈ distinct (base d) x, marked j x (num p) b) =
      ∑ A ∈ (univ : Finset (Fin d)).powersetCard j, ((window A b x).card:ℝ) := by
    rw [sum_congr (s₂:=distinct (base d) x) rfl (fun p hp => marker hp j b),sum_comm]
    exact sum_congr rfl (fun A _ => sum_boole (test A b x) _)
  rw [ht] at hh
  unfold cell
  rw [← mul_div_cancel_left₀ (∑ n ∈ select (base d) x, marked j x n b) hf.ne',←hh,sum_div,sum_div]
  rfl

def block (k j : ℕ) (b : ℝ) :=
  ∑ A ∈ (univ : Finset (Fin (k+1))).powersetCard j, mass (face A ν b)

lemma cell_limit (k j : ℕ) (hb : 0 < b) :
    Tendsto (cell (k+1) j b) atTop (𝓝 (block k j b)) := by
  apply (tendsto_finsetSum _ (fun A _ => window_limit (A:=A) hb)).congr
  exact fun x => (cell_units _ _ _ _).symm

end Marker
end
