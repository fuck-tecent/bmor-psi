import Mathlib

section
/-!
# Enumerating weighted partitions without a double powerset

The first label fixes one coordinate. For each remaining label we choose
whether it belongs to that coordinate or to the residual signature. Repeated
block patterns retain their multiplicity.
-/

open Finset

namespace Physical186.AngularLists

def splitLabels : List ℕ → List (ℕ × List ℕ)
  | [] => [(0,[])]
  | x::l => (splitLabels l).map (fun a => (x+a.1,a.2)) ++
    (splitLabels l).map (fun a => (a.1,x::a.2))

def layouts : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _+1, [] => [[]]
  | k+1, x::l => (splitLabels l).flatMap fun a =>
      (layouts k a.2).map (fun b => (x+a.1)::b)

theorem splitLabels_mem {l : List ℕ} {a : ℕ × List ℕ} (h : a ∈ splitLabels l) :
    a.2.length ≤ l.length ∧ a.1 + a.2.sum = l.sum := by
  induction l generalizing a with
  | nil =>
    simp only [splitLabels,List.mem_singleton] at h
    simp [h]
  | cons x l ih =>
    rw [splitLabels,List.mem_append] at h
    rcases h with h|h <;> obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h <;>
      obtain ⟨hb₁,hb₂⟩ := ih hb <;> simp only [List.length_cons,List.sum_cons] <;> omega

theorem layouts_mem {k : ℕ} {l b : List ℕ} (hk : l.length ≤ k) (hb : b ∈ layouts k l) :
    b.length ≤ l.length ∧ b.sum = l.sum := by
  induction k generalizing l b with
  | zero =>
    have hl := List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)
    simp only [layouts,List.mem_singleton] at hb
    simp [hl,hb]
  | succ k ih =>
    cases l with
    | nil =>
      simp only [layouts,List.mem_singleton] at hb
      simp [hb]
    | cons x l =>
      rw [layouts,List.mem_flatMap] at hb
      obtain ⟨a,ha,hb⟩ := hb
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      have hs := splitLabels_mem ha
      simp only [List.length_cons] at hk
      have hi := ih (by omega : a.2.length ≤ k) hv
      simp only [List.length_cons,List.sum_cons]
      omega

variable {R : Type*} [CommSemiring R]

theorem splitLabels_prod (l : List ℕ) (x : R) (f : ℕ → R) :
    (l.map (fun e => x^e + f e)).prod =
      ((splitLabels l).map (fun a => x^a.1 * (a.2.map f).prod)).sum := by
  induction l with
  | nil => simp [splitLabels]
  | cons u l ih =>
    rw [List.map_cons,List.prod_cons,ih,add_mul,splitLabels,List.map_append,List.sum_append]
    simp only [List.map_map,Function.comp_def,List.map_cons,List.prod_cons,pow_add]
    rw [← List.sum_map_mul_left,← List.sum_map_mul_left]
    congr 1
    · exact congrArg List.sum (List.map_congr_left fun _ _ => by ring)
    · exact congrArg List.sum (List.map_congr_left fun _ _ => by ring)

theorem list_sum_comm {α β : Type*} (l : List α) (s : Finset β) (f : α → β → R) :
    (∑ j ∈ s, (l.map (fun a => f a j)).sum) =
      (l.map (fun a => ∑ j ∈ s, f a j)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → R) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

end Physical186.AngularLists
end

section
/-! A recursion for labelled moments, over any commutative semiring. -/

open Finset
namespace Physical186.AngularLists

variable {R : Type*} [CommSemiring R] {n : ℕ}

def terms (d : ℕ) (W t : Fin n → R) (j : Fin d → Fin n) (l : List ℕ) : R :=
  (∏ i, W (j i)) * (l.map (fun e => ∑ i, t (j i)^e)).prod

def evaluate (d : ℕ) (W t : Fin n → R) (l : List ℕ) : R :=
  ∑ j : Fin d → Fin n, terms d W t j l

def seq (W t : Fin n → R) (e : ℕ) : R := ∑ j, W j * t j^e

theorem evaluate_nil (d : ℕ) (W t : Fin n → R) :
    evaluate d W t [] = seq W t 0 ^ d := by
  have h := Fintype.prod_sum (fun _ : Fin d => W)
  simpa [evaluate,terms,seq] using h.symm

private theorem exposed (d : ℕ) (W t : Fin n → R) (p : Fin (d+1))
    (x : Fin n) (j : Fin d → Fin n) (e : ℕ) (l : List ℕ) :
    terms (d+1) W t (p.insertNth (α := fun _ => Fin n) x j) l * t ((p.insertNth (α := fun _ => Fin n) x j) p)^e =
    ((splitLabels l).map (fun a =>
      W x * t x ^ (e+a.1) * terms d W t j a.2)).sum := by
  rw [terms,Fin.prod_univ_succAbove _ p]
  have hsum (a : ℕ) : (∑ i, t ((p.insertNth (α := fun _ => Fin n) x j) i)^a) = t x^a + ∑ i, t (j i)^a := by
    rw [Fin.sum_univ_succAbove _ p]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,hsum]
  rw [splitLabels_prod, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [terms,pow_add]
  ac_rfl

private theorem evaluate_pick (d : ℕ) (W t : Fin n → R) (p : Fin (d+1))
    (e : ℕ) (l : List ℕ) :
    (∑ f : Fin (d+1) → Fin n, terms (d+1) W t f l * t (f p)^e) =
      ((splitLabels l).map (fun a => seq W t (e+a.1) * evaluate d W t a.2)).sum := by
  rw [← (Fin.insertNthEquiv (fun _ => Fin n) p).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply,exposed]
  simp_rw [list_sum_comm]
  simp only [← mul_sum,← sum_mul,seq,evaluate]

theorem evaluate_cons (d : ℕ) (W t : Fin n → R) (e : ℕ) (l : List ℕ) :
    evaluate (d+1) W t (e::l) =
      ((d+1:ℕ):R) *
        ((splitLabels l).map (fun a => seq W t (e+a.1) * evaluate d W t a.2)).sum := by
  have h (j : Fin (d+1) → Fin n) :
      terms (d+1) W t j (e::l) =
        ∑ p, terms (d+1) W t j l * t (j p)^e := by
    rw [← mul_sum]
    simp only [terms,List.map_cons,List.prod_cons]
    ac_rfl
  rw [evaluate]
  simp_rw [h]
  rw [sum_comm]
  simp only [evaluate_pick,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def value (d : ℕ) (P : ℕ → R) (b : List ℕ) : R :=
  (d.descFactorial b.length:R) * P 0 ^ (d-b.length) * (b.map P).prod

theorem value_cons (d : ℕ) (P : ℕ → R) (e : ℕ) (b : List ℕ) :
    value (d+1) P (e::b) = ((d+1:ℕ):R) * (P e * value d P b) := by
  simp only [value,List.length_cons,Nat.succ_descFactorial_succ,Nat.cast_mul,
    Nat.succ_sub_succ_eq_sub,List.map_cons,List.prod_cons]
  ac_rfl

theorem evaluate_layouts {k d : ℕ} (W t : Fin n → R) {l : List ℕ}
    (hk : l.length ≤ k) (hd : l.length ≤ d) :
    evaluate d W t l = ((layouts k l).map (value d (seq W t))).sum := by
  induction k generalizing d l with
  | zero =>
    have hl := List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)
    rw [hl,evaluate_nil,layouts]
    simp [value]
  | succ k ih =>
    cases l with
    | nil => simp [layouts,value,evaluate_nil]
    | cons e l =>
      cases d with
      | zero => simp at hd
      | succ d =>
        rw [evaluate_cons,layouts,list_sum_flatMap,← List.sum_map_mul_left]
        apply congrArg List.sum
        apply List.map_congr_left
        intro a ha
        have hs := splitLabels_mem ha
        simp only [List.length_cons] at hk hd
        rw [ih (by omega : a.2.length ≤ k) (by omega : a.2.length ≤ d)]
        simp only [List.map_map, Function.comp_def, value_cons, List.sum_map_mul_left]

end Physical186.AngularLists
end

section
/-! Canonical sorted block patterns and their exact multiplicities. -/

open Finset
namespace Physical186.AngularLists

def sorted (σ : Multiset ℕ) : List ℕ :=
  Quot.liftOn σ (List.insertionSort (· ≤ ·)) fun a b h =>
    ((List.perm_insertionSort (· ≤ ·) a).trans
      (h.trans (List.perm_insertionSort (· ≤ ·) b).symm)).eq_of_pairwise'
      (r := (· ≤ ·)) (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)

def normalize (b : List ℕ) : List ℕ := sorted (b : Multiset ℕ)

def patterns (σ : Multiset ℕ) : Multiset (List ℕ) :=
  ((layouts σ.card (sorted σ)).map normalize : List (List ℕ))

def blocks (σ : Multiset ℕ) : Finset (List ℕ) := (patterns σ).toFinset

def multiplicity (d : ℕ) (σ : Multiset ℕ) (b : List ℕ) : ℕ :=
  (patterns σ).count b * d.descFactorial b.length

@[simp] theorem sorted_coe (σ : Multiset ℕ) : (sorted σ : Multiset ℕ) = σ :=
  Quot.inductionOn σ fun l => Quot.sound (List.perm_insertionSort (· ≤ ·) l)

@[simp] theorem sorted_length (σ : Multiset ℕ) : (sorted σ).length = σ.card :=
  Quot.inductionOn σ fun l => (List.perm_insertionSort (· ≤ ·) l).length_eq

@[simp] theorem sorted_sum (σ : Multiset ℕ) : (sorted σ).sum = σ.sum := by
  rw [← Multiset.sum_coe,sorted_coe]

theorem blocks_mem {σ : Multiset ℕ} {b : List ℕ} (h : b ∈ blocks σ) :
    b.length ≤ σ.card ∧ b.sum = σ.sum := by
  simp only [blocks,patterns,Multiset.mem_toFinset,Multiset.mem_coe,List.mem_map] at h
  obtain ⟨a,ha,rfl⟩ := h
  have hh := layouts_mem (sorted_length σ).le ha
  simpa [normalize] using hh

variable {R : Type*} [CommSemiring R]

def component (d : ℕ) (P : ℕ → R) (b : List ℕ) :=
  P 0 ^ (d-b.length) * (b.map P).prod

theorem normalize_value (d : ℕ) (P : ℕ → R) (b : List ℕ) :
    value d P (normalize b) = value d P b := by
  have hp : ((normalize b).map P).prod = (b.map P).prod := by
    rw [← Multiset.prod_coe,← Multiset.map_coe,normalize,sorted_coe]
    rfl
  rw [value,value,hp]
  simp [normalize]

theorem evaluate_patterns {n d : ℕ} (W t : Fin n → R) {σ : Multiset ℕ} (hd : σ.card ≤ d) :
    evaluate d W t (sorted σ) =
      ∑ b ∈ blocks σ, (multiplicity d σ b : R) * component d (seq W t) b := by
  have hs : evaluate d W t (sorted σ) =
      ((patterns σ).map (value d (seq W t))).sum := by
    rw [evaluate_layouts _ _ (sorted_length σ).le (by simpa using hd),patterns,
      Multiset.map_coe,Multiset.sum_coe,List.map_map]
    simp only [Function.comp_def,normalize_value]
  rw [hs,Finset.sum_multiset_map_count,blocks]
  refine sum_congr rfl ?_
  intro b _
  simp only [nsmul_eq_mul,multiplicity,Nat.cast_mul,value,component,mul_assoc]

theorem multiplicity_sum {d : ℕ} {σ : Multiset ℕ} (hd : σ.card ≤ d) :
    ∑ b ∈ blocks σ, multiplicity d σ b = d^σ.card := by
  have h := evaluate_patterns (fun _ : Fin 1 => (1:ℕ)) (fun _ => 1) hd
  have hs : seq (fun _ : Fin 1 => (1:ℕ)) (fun _ => 1) = fun _ => 1 := by
    funext e
    simp [seq]
  simpa [evaluate,terms,component,hs] using h.symm

end Physical186.AngularLists
end

