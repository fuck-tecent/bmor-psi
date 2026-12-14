import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSOrdered
open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace Marker
open PrimeSimplex Debit
variable {x n d k j : ℕ} {b : ℝ}

def clean (x : ℕ) := (rough x).filter Squarefree
def arity (n : ℕ) := n.primeFactors.card - 1

lemma support (h : Context x n) :
    1 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ 6 := by
  have h₀ : 0 < n := Nat.zero_lt_of_lt h.hn
  have he := t_mono h.hx (factor_pos (Subset.refl n.primeFactors))
    (Nat.le_of_dvd h₀ (Nat.prod_primeFactors_dvd n))
  rw [t_prod x (Subset.refl n.primeFactors)] at he
  have hu : (∑ _p ∈ n.primeFactors, ν) ≤ 1 := (sum_le_sum (fun p hp => h.floor p hp)).trans
    (he.trans h.hu)
  constructor
  · exact card_pos.mpr (nonempty_iff_ne_empty.mpr fun hh => by
      have := h.hn
      have hv := Nat.primeFactors_eq_empty.mp hh
      omega)
  rw [sum_const,nsmul_eq_mul,ν] at hu
  by_contra! hc
  have hv : (7:ℝ) ≤ n.primeFactors.card := by exact_mod_cast hc
  linarith

lemma select_mem (h : Context x n) (hn : n ∈ rough x) (hs : Squarefree n)
    (hd : n.primeFactors.card = d) : n ∈ select (base d) x := by
  let e := (Finset.equivFinOfCardEq hd).symm
  let p := fun i => (e i).val
  have hpr : primes p := fun i => Nat.prime_of_mem_primeFactors (e i).prop
  have hi : Function.Injective p := Subtype.val_injective.comp e.injective
  have he : num p = n := by
    unfold num p
    rw [Equiv.prod_comp e (fun z => z.val),←prod_subtype n.primeFactors (fun _ => Iff.rfl) (fun p => p),Nat.prod_primeFactors_of_squarefree hs]
  have hI := (mem_filter.mp hn).1
  refine mem_filter.mpr ⟨hI,hs,p,hi,he,hpr,base_iff.mpr ⟨?_,?_⟩⟩
  · exact fun i => (h.floor _ (e i).prop).trans (t_le h.hx hI _)
  have hl := log_pos (by exact_mod_cast h.hn : (1:ℝ) < n)
  unfold coords
  rw [← sum_div,← Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hpr i).ne_zero),
    ← Nat.cast_prod,←show num p = ∏ i, p i from rfl,he,div_self hl.ne']

lemma filt_eq (hc : ∀ n ∈ rough x, Context x n) (k : ℕ) :
    ((select (base (k+1)) x).filter (fun n => n ∈ rough x)) =
      (clean x).filter (fun n => arity n = k) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hh,hn⟩ := mem_filter.mp hn
    obtain ⟨_,hs,p,hp,he,hpr,_⟩ := mem_filter.mp hh
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hn,hs⟩,?_⟩
    change num p = n at he
    rw [arity,←he,pf_map hpr hp,card_map,card_univ,Fintype.card_fin,Nat.add_sub_cancel]
  intro hn
  obtain ⟨hn,hk⟩ := mem_filter.mp hn
  obtain ⟨hr,hs⟩ := mem_filter.mp hn
  have h := hc n hr
  have hh := (support h).1
  exact mem_filter.mpr ⟨select_mem h hr hs (by unfold arity at hk;omega),hr⟩

def counts (j : ℕ) (b : ℝ) (x : ℕ) :=
  (∑ n ∈ clean x, Boundary.mark x j (fun v => v ≤ b) n)/PrimeSimplex.Z x

def main (j : ℕ) (b : ℝ) := ∑ k ∈ range 6, block k j b

lemma count_limit (j : ℕ) (hb : 0 < b) : Tendsto (counts j b) atTop (𝓝 (main j b)) := by
  apply (tendsto_finsetSum (range 6) (fun k _ => cell_limit k j hb)).congr'
  filter_upwards [eventually_context] with x hc
  have hs : ∀ n ∈ clean x, arity n ∈ range 6 := by
    intro n hn
    have h := (support (hc n (mem_filter.mp hn).1)).2
    rw [mem_range,arity]
    omega
  unfold counts cell marked
  rw [←sum_div,← sum_fiberwise_of_maps_to hs (fun n => Boundary.mark x j (fun v => v ≤ b) n)]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← sum_filter,filt_eq hc]

end Marker
end
