import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Patterns
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Repetitions

/-! On the sifted side a marked pattern is sampled without replacement.
The divisor sequence is indexed by ordered prime lists and divided by
the stabilizer of the digit word. We identify the exceptional elements
before any divisibility conditions are summed. -/
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc35
open Grid UniqueFactorizationMonoid Weights Pattern
namespace Divisor

def distinct (X : ℕ) (a : List ℕ) := (packet X a).filter List.Nodup

def choices (X : ℕ) (I : Idl) (a : List ℕ) :=
  (distinct X a).filter (fun l => l.prod ∣ I)

def count (X : ℕ) (I : Idl) (a : List ℕ) : ℝ := (choices X I a).card / (stab a:ℝ)

def distinctCounts (X : ℕ) (I : Idl) :=
  counts (normalizedFactors I).toFinset (label X)

theorem mem_distinct {X : ℕ} {a : List ℕ} {l : List Idl} (hl : l ∈ distinct X a) :
    l ∈ packet X a ∧ l.Nodup := mem_filter.mp hl

theorem distinct_squarefree {X : ℕ} {a : List ℕ} {l : List Idl} (hl : l ∈ distinct X a) :
    Squarefree l.prod := by
  obtain ⟨h,hn⟩ := mem_distinct hl
  have hz := List.prod_ne_zero (l:=l) (fun e => (packet_primes h 0 e).ne_zero rfl)
  rw [squarefree_iff_nodup_normalizedFactors hz,packet_factors h,Multiset.coe_nodup]
  exact hn

theorem choices_eq {X : ℕ} (hx : 1 < X) {I : Idl} (hi : I ≠ 0)
    {a : List ℕ} (hv : ValidDigits a) :
    choices X I a = orders (label X) (normalizedFactors I).toFinset a := by
  ext l
  simp only [choices,distinct,mem_filter,mem_packet hx hv,mem_orders,Multiset.mem_toFinset]
  have he (hp : ∀ p ∈ l, Prime p) (hn : l.Nodup) :
      l.prod ∣ I ↔ ∀ p ∈ l, p ∈ normalizedFactors I := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors
      (List.prod_ne_zero (fun h => (hp 0 h).ne_zero rfl)) hi,factors_of_list hp,
      Multiset.le_iff_subset (Multiset.coe_nodup.mpr hn)]
    rfl
  constructor
  · rintro ⟨⟨⟨hp,h⟩,hn⟩,hd⟩
    exact ⟨hn,(he hp hn).mp hd,h⟩
  rintro ⟨hn,hm,h⟩
  have hp (p) (ht : p ∈ l) := prime_of_normalized_factor p (hm p ht)
  exact ⟨⟨⟨hp,h⟩,hn⟩,(he hp hn).mpr hm⟩

theorem count_eq {X : ℕ} (hx : 1 < X) {I : Idl} (hi : I ≠ 0)
    {a : List ℕ} (hv : ValidDigits a) :
    count X I a = pattern (distinctCounts X I) a := by
  rw [count,choices_eq hx hi hv,orders_card,Nat.cast_mul,mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr (stab_positive a).ne')]
  rfl

theorem count_eq_subsets {X : ℕ} (hx : 1 < X) {I : Idl} (hi : I ≠ 0)
    {a : List ℕ} (hv : ValidDigits a) :
    count X I a = (subsets (normalizedFactors I).toFinset (label X) a).card := by
  rw [count_eq hx hi hv,pattern_eval]; rfl

theorem count_sum (X : ℕ) (I : Idl) (a : List ℕ) :
    count X I a = (∑ l ∈ distinct X a, if l.prod ∣ I then (1:ℝ) else 0) / stab a := by
  rw [count,choices,card_filter,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem counts_sqfree {X : ℕ} {I : Idl} (hs : Squarefree I) :
    distinctCounts X I = countsOf X I := by
  funext j
  rw [distinctCounts,counts_eq,Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hs.ne_zero).mp hs)]
  rfl

theorem short_counts {X : ℕ} {I : Idl} (hr : Rough X I) (hu : coord X I ≤ 65) (i : ℕ) :
    distinctCounts X I i ≤ 21 :=
  (card_filter_le ..).trans ((Multiset.toFinset_card_le _).trans (rough_card hr hu))

def signedCoeff (r : Cert.Term) : ℝ := if r.pos then r.weight else -(r.weight:ℝ)

def expandW (f : List ℕ → ℝ) :=
  (Cert.terms.map fun r => signedCoeff r * f (decode r.code)).sum / Cert.unit

def expandV (f : List ℕ → ℝ) :=
  (Cert.auxiliary.zipIdx.map fun r => (r.1.1:ℝ) * f (decode r.2)).sum / Cert.unit

def Supported (a : List ℕ) :=
  (∀ j ∈ a, 1 ≤ j ∧ j ≤ 22) ∧ (top (a.map forget)+3)*10000 ≤ 4999*64

theorem Supported.valid {a : List ℕ} (h : Supported a) : ValidDigits a := by
  intro j hj
  have := h.1 j hj
  unfold forget; omega

def supportCheck (a : List ℕ) :=
  a.all (fun j => decide (1 ≤ j ∧ j ≤ 22)) &&
    decide ((top (a.map forget)+3)*10000 ≤ 4999*64)

theorem supportCheck_iff (a : List ℕ) : supportCheck a = true ↔ Supported a := by
  simp only [supportCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Supported]

theorem signed_support {r : Cert.Term} (hr : r ∈ Cert.terms) : Supported (decode r.code) := by
  have h : Cert.terms.all (fun r => supportCheck (decode r.code)) = true := by decide +kernel
  exact (supportCheck_iff _).mp (List.all_eq_true.mp h r hr)

theorem aux_support {r : (ℕ × ℕ) × ℕ} (hr : r ∈ Cert.auxiliary.zipIdx) :
    Supported (decode r.2) := by
  have h : Cert.auxiliary.zipIdx.all (fun r => supportCheck (decode r.2)) = true := by decide +kernel
  exact (supportCheck_iff _).mp (List.all_eq_true.mp h r hr)

theorem expandW_eq {c : ℕ → ℕ} {f : List ℕ → ℝ}
    (hf : ∀ a, Supported a → f a = pattern c a) : expandW f = value c := by
  have h (l : List Cert.Term) (hl : ∀ r ∈ l, Supported (decode r.code)) :
      (l.map fun r => signedCoeff r * f (decode r.code)).sum =
        (↑(l.map fun r => if r.pos = true then r.weight * pattern c (decode r.code) else 0).sum:ℝ)
        - ↑(l.map fun r => if r.pos = false then r.weight * pattern c (decode r.code) else 0).sum := by
    induction l with
    | nil => simp
    | cons r l ih =>
      rw [List.forall_mem_cons] at hl
      simp only [List.map_cons,List.sum_cons]
      rw [ih hl.2,hf _ hl.1,signedCoeff]
      cases r.pos <;> simp <;> ring
  exact congrArg (· / (Cert.unit:ℝ)) (h Cert.terms fun _ hr => signed_support hr)

theorem aux_table :
    (Cert.auxiliary.zipIdx.map fun r => (r.1.1, decode r.2)) =
      (1199,[]) :: (List.range 22).map (fun i => (cost (i+1), [i+1])) := by decide +kernel

theorem expandV_eq {c : ℕ → ℕ} {f : List ℕ → ℝ}
    (hf : ∀ a, Supported a → f a = pattern c a) : expandV f = (aux c:ℝ) / Cert.unit := by
  let g (r : ℕ × List ℕ) := (r.1:ℝ) * (pattern c r.2:ℝ)
  have he : (Cert.auxiliary.zipIdx.map fun r => (r.1.1:ℝ) * f (decode r.2)) =
      (Cert.auxiliary.zipIdx.map fun r => (r.1.1,decode r.2)).map g := by
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    rw [hf _ (aux_support hr)]; rfl
  rw [expandV,he,aux_table,List.map_cons,List.sum_cons,List.map_map,aux,Nat.cast_add,Nat.cast_sum]
  simp only [Function.comp_def,g,pattern_nil,pattern_one,Nat.cast_one,mul_one,Nat.cast_mul]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  congr 2
  exact sum_congr rfl fun i _ => mul_comm _ _

def W (X : ℕ) (I : Idl) := if Rough X I then expandW (count X I) else 0
def V (X : ℕ) (I : Idl) := if Rough X I then expandV (count X I) else 0

theorem expansion {X : ℕ} (hx : 1 < X) {I : Idl} (hi : Rough X I) :
    W X I = value (distinctCounts X I) ∧ V X I = (aux (distinctCounts X I):ℝ) / Cert.unit := by
  rw [W,V,ite_eq_left hi,ite_eq_left hi]
  exact ⟨expandW_eq fun _ h => count_eq hx hi.1 h.valid,
    expandV_eq fun _ h => count_eq hx hi.1 h.valid⟩

end Divisor

theorem distinct_divisor_identity {X : ℕ} (hx : 1 < X) {a : R} (h : ¬Repeated X a) :
    (data_of_element X a).W = Divisor.W X (prin a) ∧
    (data_of_element X a).V = Divisor.V X (prin a) := by
  rw [element_W,element_V]
  by_cases hr : Rough X (prin a)
  · have hs : Squarefree (prin a) := by by_contra hs; exact h ⟨hr,hs⟩
    obtain ⟨hw,hv⟩ := Divisor.expansion hx hr
    rw [ite_eq_left hr,ite_eq_left hr,hw,hv,Divisor.counts_sqfree hs]
    exact ⟨rfl,rfl⟩
  simp only [Divisor.W,Divisor.V,ite_eq_right hr,and_self]

theorem bounded_divisors :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 1 < X → ∀ I : Idl, coord X I ≤ 65 →
      |Divisor.W X I| ≤ C ∧ |Divisor.V X I| ≤ C := by
  obtain ⟨C,hc,h⟩ := bounded_vectors
  refine ⟨C,hc,fun X hx I hi => ?_⟩
  by_cases hr : Rough X I
  · have ht := dataSize_bounds (h False _ (Divisor.short_counts hr hi))
    obtain ⟨hw,hv⟩ := Divisor.expansion hx hr
    rw [hw,hv,← vector_W False,← vector_V False]
    exact ⟨ht.2.2.2.2.2,ht.2.2.2.1⟩
  simp only [Divisor.W,Divisor.V,ite_eq_right hr,abs_zero,and_self]
  exact zero_le_one.trans hc

end Disc35
end
