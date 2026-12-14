import Mathlib
import Conjectures.Erdos.Ms19ParameterCover
import Conjectures.Erdos.Ms19PortraitLength
import Conjectures.Erdos.Ms19PortraitFilter

/-!
Enumerate long preperiodic portraits at a fixed degree bound. The
parameter cover may have extra roots. The portrait filter tests exact
return, the joint degree and irreducibility before concatenation.
-/

noncomputable section

namespace Ms19LongList

open Polynomial Ms19Param

abbrev Row := List ℤ × List ℤ × List ℤ × ℕ

def decode (r : Row) (c z : ℂ) : Prop :=
  ∃ t : ℂ, aeval t (readPoly r.1) = 0 ∧
    c = aeval t (readPoly r.2.1) / ((r.2.2.2 : ℂ)+1) ∧
    z = aeval t (readPoly r.2.2.1) / ((r.2.2.2 : ℂ)+1)

def Catalogue : Prop :=
  ∃ F : ℕ → List Row, Computable F ∧
    ∀ D : ℕ, 1 ≤ D → (∀ r ∈ F D, Irreducible (readPoly r.1)) ∧
    ∀ c z : ℂ, ((∃ r ∈ F D, decode r c z) ↔
      Small D c z ∧ (∃ m n : ℕ, Long D m n ∧ ExactAt c z m n))

def edge (D n : ℕ) : ℕ :=
  if 2*D+2 ≤ n then 0 else 2*D+3+(if n=2 then 1 else 0)-n

theorem long_iff (D m n : ℕ) : Long D m n ↔ 1 ≤ n ∧ edge D n ≤ m := by
  unfold Long edge
  split_ifs <;> omega

open Primrec in
theorem edge_prim : Primrec₂ edge := by
  apply Primrec₂.mk
  have h : Primrec (fun p : ℕ × ℕ => 2*p.1) := nat_mul.comp (const 2) fst
  exact Primrec.ite (nat_le.comp (nat_add.comp h (const 2)) snd) (const 0)
    (nat_sub.comp (nat_add.comp (nat_add.comp h (const 3))
      (Primrec.ite (Primrec.eq.comp snd (const 2)) (const 1) (const 0))) snd)

section Enumeration

/-- Flatten a computably bounded range of computable lists. -/
theorem computable_collect {α β : Type} [Primcodable α] [Primcodable β]
    {b : α → ℕ} {f : α → ℕ → List β}
    (hb : Computable b) (hf : Computable₂ f) :
    Computable fun a => (List.range (b a)).flatMap (f a) := by
  have step : Computable₂ (fun (x : α) (p : ℕ × List β) => p.2 ++ f x p.1) :=
    Computable₂.mk (Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd)))
  apply (Computable.nat_rec hb (Computable.const []) step).of_eq
  intro a
  generalize b a = i
  induction i with
  | zero => rfl
  | succ i ih => simp [List.range_succ,List.flatMap_append,ih]

instance (D m n : ℕ) : Decidable (Long D m n) := by unfold Long; infer_instance

theorem long_prim : PrimrecPred fun b : Key => Long b.1 b.2.1 b.2.2 := by
  have hn : PrimrecPred (fun b : Key => 1 ≤ b.2.2) :=
    Primrec.nat_le.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)
  have hm : PrimrecPred (fun b : Key => edge b.1 b.2.2 ≤ b.2.1) :=
    Primrec.nat_le.comp (edge_prim.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  exact (hn.and hm).of_eq fun _ => (long_iff ..).symm

def packets (G : Key → List Row) (b : Key) : List Row :=
  if Long b.1 b.2.1 b.2.2 then G b else []

theorem packets_computable {G : Key → List Row} (hg : Computable G) : Computable (packets G) := by
  apply (Computable.cond long_prim.decide.to_comp hg (Computable.const [])).of_eq
  intro b
  simp only [Bool.cond_decide,packets]

def gather (B : ℕ → ℕ) (G : Key → List Row) (D : ℕ) : List Row :=
  (List.range (B D + 1)).flatMap fun m =>
    (List.range (B D + 1)).flatMap fun n => packets G (D,m,n)

theorem gather_computable {B : ℕ → ℕ} {G : Key → List Row}
    (hb : Computable B) (hg : Computable G) : Computable (gather B G) := by
  have h : Computable fun D => B D + 1 :=
    Primrec.nat_add.to_comp.comp hb (Computable.const 1)
  apply computable_collect (f := fun D m => (List.range (B D + 1)).flatMap fun n =>
    packets G (D,m,n)) h
  apply Computable₂.mk
  apply computable_collect (f := fun (p : ℕ × ℕ) n => packets G (p.1,p.2,n)) (h.comp Computable.fst)
  exact Computable₂.mk ((packets_computable hg).comp
    ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd)))

theorem mem_gather {B : ℕ → ℕ} {G : Key → List Row} {r : Row} {D : ℕ} :
    r ∈ gather B G D ↔
      ∃ m n, m ≤ B D ∧ n ≤ B D ∧ Long D m n ∧ r ∈ G (D,m,n) := by
  simp only [gather,List.mem_flatMap,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨m,hm,n,hn,h⟩
    by_cases hl : Long D m n
    · exact ⟨m,n,hm,hn,hl,by simpa [packets,hl] using h⟩
    · simp [packets,hl] at h
  · rintro ⟨m,n,hm,hn,hl,h⟩
    exact ⟨m,hm,n,hn,by simpa [packets,hl] using h⟩

end Enumeration

theorem catalogue_of_cover (cov : Cover) : Catalogue := by
  obtain ⟨B,hB,cap⟩ := Conjectures.Erdos.Ms19PortraitLength
  obtain ⟨P,hP,cover⟩ := cov
  obtain ⟨F,hF,filtered⟩ := Conjectures.Erdos.Ms19PortraitFilter
  let G : Key → List Row := fun b => F (P b,b)
  have hG : Computable G := hF.comp (hP.pair Computable.id)
  refine ⟨gather B G,gather_computable hB hG,?_⟩
  intro D hD
  have spec (m n : ℕ) (hl : Long D m n) :
      (∀ r ∈ G (D,m,n), Irreducible (readPoly r.1)) ∧
      ∀ c z : ℂ, ((∃ r ∈ G (D,m,n), decode r c z) ↔ Small D c z ∧ ExactAt c z m n) := by
    obtain ⟨hnz,hroot⟩ := cover D m n hD hl
    obtain ⟨hgood,hpts⟩ := filtered (P (D,m,n)) hnz D m n hD hl.1
    refine ⟨hgood,fun c z => ?_⟩
    constructor
    · exact fun h => ((hpts c z).mp h).2
    · exact fun h => (hpts c z).mpr ⟨hroot c z h.1 h.2,h⟩
  constructor
  · intro r hr
    obtain ⟨m,n,_,_,hl,hr⟩ := mem_gather.mp hr
    exact (spec m n hl).1 r hr
  · intro c z
    constructor
    · rintro ⟨r,hr,hd⟩
      obtain ⟨m,n,_,_,hl,hr⟩ := mem_gather.mp hr
      obtain ⟨sm,ex⟩ := ((spec m n hl).2 c z).mp ⟨r,hr,hd⟩
      exact ⟨sm,m,n,hl,ex⟩
    · rintro ⟨sm,m,n,hl,ex⟩
      have length : m+n ≤ B D := by
        apply in_generated sm ex
        intro K _ _ hK x y _ hxy _ _ _
        exact cap D hD K hK x y m n hl.1 hxy.1 hxy.2
      obtain ⟨r,hr,hd⟩ := ((spec m n hl).2 c z).mpr ⟨sm,ex⟩
      exact ⟨r,mem_gather.mpr ⟨m,n,by omega,by omega,hl,hr⟩,hd⟩

end Ms19LongList

end

theorem Conjectures.Erdos.Ms19LongOrbits : (by
  classical
  exact
    let P := fun l : List ℤ => l.foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p) (0 : Polynomial ℚ)
    let dec := fun (r : (List ℤ × List ℤ × List ℤ × ℕ)) (c z : ℂ) =>
      ∃ t : ℂ, Polynomial.aeval t (P r.1) = 0 ∧
        c = Polynomial.aeval t (P r.2.1) / ((r.2.2.2 : ℂ)+1) ∧
        z = Polynomial.aeval t (P r.2.2.1) / ((r.2.2.2 : ℂ)+1)
    let long := fun D m n : ℕ =>
      1 ≤ n ∧ (2*D+2 ≤ n ∨ 2*D+3+(if n=2 then 1 else 0) ≤ m+n)
    let small := fun (D : ℕ) (c z : ℂ) =>
      let E := IntermediateField.adjoin ℚ ({c,z} : Set ℂ)
      FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ D
    let exactOrbit := fun (c z : ℂ) (m n : ℕ) =>
      let a := fun i : ℕ => (fun w : ℂ => w^2+c)^[i] z
      a (m+n) = a m ∧ Set.InjOn a (Set.Iio (m+n))
    ∃ F : ℕ → List (List ℤ × List ℤ × List ℤ × ℕ), Computable F ∧
    ∀ D : ℕ, 1 ≤ D → (∀ r ∈ F D, Irreducible (P r.1)) ∧
    ∀ c z : ℂ, ((∃ r ∈ F D, dec r c z) ↔
      small D c z ∧ (∃ m n : ℕ, long D m n ∧ exactOrbit c z m n))) := by
  exact Ms19LongList.catalogue_of_cover Conjectures.Erdos.Ms19ParameterCover
