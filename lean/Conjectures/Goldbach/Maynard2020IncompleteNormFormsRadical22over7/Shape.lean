import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.TruncatedMinorant

/-! A bin pattern keeps multiplicities. In particular, the number of
splittings with a given left pattern depends only on this pattern and
the pattern of the product. -/

noncomputable section
namespace RadicalSieve
open Finset
open scoped Classical
variable {ι : Type*} [DecidableEq ι] {A T : Finset ι} {b s : Multiset ℕ}
variable (f : ι → ℕ)

def shape (A : Finset ι) : Multiset ℕ := A.val.map f

theorem mem_shape {i} : i ∈ shape f A ↔ ∃ P ∈ A, f P = i :=
  Multiset.mem_map

theorem shape_card (A : Finset ι) : (shape f A).card = A.card := Multiset.card_map ..

theorem shape_insert {x} (hx : x ∉ A) :
    shape f (insert x A) = f x ::ₘ shape f A := by
  rw [shape, insert_val_of_notMem hx,Multiset.map_cons]
  rfl

theorem shape_mono (h : T ⊆ A) : shape f T ≤ shape f A :=
  Multiset.map_le_map (val_le_iff.mpr h)

theorem shape_add (h : T ⊆ A) :
    shape f T + shape f (A \ T) = shape f A := by
  induction T using Finset.induction_on generalizing A with
  | empty => simp [shape]
  | @insert x T hx ih =>
    have he := insert_subset_iff.mp h
    have he' : T ⊆ A.erase x := subset_erase.mpr ⟨he.2,hx⟩
    have eq : A \ insert x T = A.erase x \ T := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [eq,shape_insert f hx,Multiset.cons_add,ih he',
      ← shape_insert f (notMem_erase _ _),insert_erase he.1]

theorem shape_powerset (A : Finset ι) :
    A.powerset.val.map (shape f) = (shape f A).powerset := by
  have hm (u : Multiset ι) : u.powerset.map (Multiset.map f) = (u.map f).powerset := by
    induction u using Multiset.induction_on with
    | empty => simp
    | @cons x u ih =>
      simp only [Multiset.map_cons,Multiset.powerset_cons,Multiset.map_add,
        Multiset.map_map,← ih,Function.comp_def]
  rw [Finset.powerset]
  simp only [shape,Multiset.map_pmap]
  exact (Multiset.pmap_eq_map _ (Multiset.map f) _ _).trans (hm _)

theorem shape_exists (h : b ≤ shape f A) :
    ∃ T ⊆ A, shape f T = b := by
  have he := Multiset.mem_powerset.mpr h
  rw [← shape_powerset] at he
  simpa using Multiset.mem_map.mp he

theorem split_count (A : Finset ι) (b : Multiset ℕ) :
    (A.powerset.filter fun T => shape f T = b).card =
      (shape f A).powerset.count b := by
  rw [← shape_powerset,Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  simp only [Function.comp_def,eq_comm (a:=b)]
  rfl

theorem sum_shape (A : Finset ι) (F : Multiset ℕ → ℝ) :
    (∑ T ∈ A.powerset, F (shape f T)) = ((shape f A).powerset.map F).sum := by
  rw [← shape_powerset,Multiset.map_map]
  rfl

variable (δ : ℝ)

def width (s : Multiset ℕ) : ℝ := (s.map (fun i : ℕ => (i:ℝ)*δ)).sum

def openPattern (s : Multiset ℕ) : Prop :=
  ∃ b ≤ s, border ≤ width δ b ∧ width δ b ≤ topCut

def binSign (s : Multiset ℕ) : ℝ := (-1:ℝ)^s.card

def binAlt (s : Multiset ℕ) : ℝ :=
  (s.powerset.map (fun b => if width δ b < border then binSign b else 0)).sum

def binCharge (s : Multiset ℕ) : ℝ :=
  if 4 ≤ s.card ∧ ∀ i ∈ s, (i:ℝ)*δ < border then max 0 (binAlt δ s) else 0

def binCore (s : Multiset ℕ) := s.filter fun i : ℕ => tiny ≤ (i:ℝ)*δ

def binCoeff (s : Multiset ℕ) : ℝ :=
  if width δ s ≤ level then binSign s *
    (if width δ (binCore δ s) < border then 1
      else 1/2 - binSign (binCore δ s) * binCharge δ (binCore δ s)) else 0

def cost (s : Multiset ℕ) : ℝ := (s.powerset.map (binCoeff δ)).sum

theorem width_shape (A : Finset ι) :
    width δ (shape f A) = mass (fun x => (f x:ℝ)*δ) A := by
  rw [width,shape,Multiset.map_map]
  rfl

theorem accessible_iff (A : Finset ι) :
    accessible (fun x => (f x:ℝ)*δ) A ↔ openPattern δ (shape f A) := by
  constructor
  · rintro ⟨T,hT,hl,hu⟩
    exact ⟨_,shape_mono f hT,by rw [width_shape];exact hl,by rw [width_shape];exact hu⟩
  rintro ⟨b,hb,hl,hu⟩
  obtain ⟨T,ht,rfl⟩ := shape_exists f hb
  rw [width_shape] at hl hu
  exact ⟨T,ht,hl,hu⟩

theorem binSign_eq (A : Finset ι) : binSign (shape f A) = sign A := by
  rw [binSign,shape_card]
  rfl

theorem binAlt_eq (A : Finset ι) :
    binAlt δ (shape f A) = alt (fun x => (f x:ℝ)*δ) border A := by
  rw [binAlt,← sum_shape,alt,low,sum_filter]
  simp only [width_shape,binSign_eq]

theorem binCharge_eq (A : Finset ι) :
    binCharge δ (shape f A) = charge (fun x => (f x:ℝ)*δ) border A := by
  rw [binCharge,charge,shape_card,binAlt_eq]
  refine ite_congr (propext (and_congr_right fun _ => ?_)) (fun _ => rfl) (fun _ => rfl)
  constructor
  · exact fun h x hx => h (f x) ((mem_shape f).mpr ⟨x,hx,rfl⟩)
  intro h i hi
  obtain ⟨x,hx,rfl⟩ := (mem_shape f).mp hi
  exact h x hx

theorem binCore_eq (A : Finset ι) :
    binCore δ (shape f A) = shape f (core (fun x => (f x:ℝ)*δ) A) := by
  rw [binCore,shape,Multiset.filter_map,shape,core,filter_val]
  rfl

theorem binCoeff_eq (A : Finset ι) :
    binCoeff δ (shape f A) = coeff (fun x => (f x:ℝ)*δ) A := by
  simp only [binCoeff,binCore_eq,binSign_eq,binCharge_eq,width_shape,coeff,amplitude]

theorem cost_eq (A : Finset ι) :
    cost δ (shape f A) = sieve (fun x => (f x:ℝ)*δ) A := by
  rw [cost,← sum_shape,sieve]
  simp only [binCoeff_eq]


end RadicalSieve
end
