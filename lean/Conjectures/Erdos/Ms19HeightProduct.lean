import Conjectures.Erdos.Ms19HeightPolynomial

namespace HeightCode
open Primrec Polynomial

abbrev Z := ℕ × ℕ
abbrev W := List Z

def diff (a : Z) : ℤ := a.1 - (a.2 : ℤ)
def plus (a b : Z) : Z := (a.1+b.1,a.2+b.2)
def times (a b : Z) : Z := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

theorem diff_plus (a b : Z) : diff (plus a b) = diff a + diff b := by
  simp only [diff,plus,Nat.cast_add]
  ring

theorem diff_times (a b : Z) : diff (times a b) = diff a * diff b := by
  simp only [diff,times,Nat.cast_add,Nat.cast_mul]
  ring

theorem diff_prim : Primrec diff := by
  apply Primrec.encode_iff.mp
  apply (Primrec.ite (nat_le.comp snd fst)
    (nat_double.comp (nat_sub.comp fst snd))
    (nat_double_succ.comp (pred.comp (nat_sub.comp snd fst)))).of_eq
  intro p
  split
  next h =>
    have e : diff p = Int.ofNat (p.1-p.2) := by
      change diff p = ((p.1-p.2 : ℕ) : ℤ)
      unfold diff; omega
    rw [e]
    rfl
  next h =>
    have e : diff p = Int.negSucc (p.2-p.1).pred := by
      rw [Int.negSucc_eq,Nat.pred_eq_sub_one]
      unfold diff; omega
    rw [e]
    rfl

theorem plus_prim : Primrec₂ plus :=
  Primrec₂.mk (pair (nat_add.comp (fst.comp fst) (fst.comp snd))
    (nat_add.comp (snd.comp fst) (snd.comp snd)))

theorem times_prim : Primrec₂ times :=
  Primrec₂.mk (pair
    (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
      (nat_mul.comp (snd.comp fst) (snd.comp snd)))
    (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
      (nat_mul.comp (snd.comp fst) (fst.comp snd))))

def add (p q : W) : W := (List.range (p.length+q.length)).map
  fun i => plus (p.getD i (0,0)) (q.getD i (0,0))

def mul (p q : W) : W :=
  p.foldr (fun a t => add (q.map (times a)) ((0,0)::t)) []

theorem add_prim : Primrec₂ add := by
  unfold add
  apply Primrec₂.mk
  apply list_map (list_range.comp (nat_add.comp (list_length.comp fst) (list_length.comp snd)))
  exact Primrec₂.mk (plus_prim.comp
    ((list_getD (0,0)).comp (fst.comp fst) snd)
    ((list_getD (0,0)).comp (snd.comp fst) snd))

theorem mul_prim : Primrec₂ mul := by
  unfold mul
  apply Primrec₂.mk
  apply list_foldr (h:=fun (p:W × W) (v:Z × W) => add (p.2.map (times v.1)) ((0,0)::v.2)) fst (const [])
  apply Primrec₂.mk
  apply add_prim.comp _ (list_cons.comp (const (0,0)) (snd.comp snd))
  apply list_map (snd.comp fst)
  exact Primrec₂.mk (times_prim.comp (fst.comp (snd.comp fst)) snd)

noncomputable def pol (p : W) : ℤ[X] := ofCoeffList (p.map diff)

theorem coeff (p : W) (i : ℕ) : (pol p).coeff i = diff (p.getD i (0,0)) := by
  simp only [pol,coeff_ofCoeffList,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases p[i]? <;> rfl

theorem pol_add (p q : W) : pol (add p q) = pol p + pol q := by
  ext i
  rw [coeff,coeff_add,coeff,coeff]
  by_cases hi : i < p.length+q.length
  · simp [add,List.getD_eq_getElem?_getD,hi,diff_plus]
  · have hp : p.length ≤ i := by omega
    have hq : q.length ≤ i := by omega
    simp [add,List.getD_eq_getElem?_getD,hi,hp,hq,diff]

theorem pol_mul (p q : W) : pol (mul p q) = pol p * pol q := by
  induction p with
  | nil => simp [pol,mul]
  | cons a p ih =>
    have h : pol (q.map (times a)) = C (diff a) * pol q := by
      rw [pol,pol,List.map_map]
      rw [← ofCoeffList_map_mul,List.map_map]
      simp only [Function.comp_def,diff_times]
    change pol (add (q.map (times a)) ((0,0)::mul p q)) = _
    rw [pol_add,h]
    have hz (w : W) : pol ((0,0)::w) = X*pol w := by
      simp [pol,ofCoeffList_cons,diff]
    rw [hz,ih]
    change _ = ofCoeffList (diff a::p.map diff) * pol q
    rw [ofCoeffList_cons,add_mul,mul_assoc]
    rfl

end HeightCode

namespace HeightCode
open Primrec Polynomial

def alphabet (B : ℕ) : W :=
  (List.range (B+1)).flatMap fun a => (List.range (B+1)).map fun b => (a,b)

def words (B n : ℕ) : List W :=
  n.rec (motive:=fun _ => List W) [[]]
    fun _ ps => (alphabet B).flatMap (fun a => ps.map (fun p => a::p))

def blank (p : W) : Bool := p.all fun a => decide (a.1=a.2)

def step (p t : W) : W := if blank p then t else mul p t

def combine (ps : List W) : W := ps.foldr step [(1,0)]

def size (D N : ℕ) := 2^D*3^(D*N)

def make (b : ℕ × ℕ) : List ℤ :=
  (combine (words (size b.1 b.2) (b.1+1))).map diff

theorem alphabet_prim : Primrec alphabet := by
  unfold alphabet
  apply list_flatMap (list_range.comp succ)
  apply Primrec₂.mk
  apply list_map (list_range.comp (succ.comp fst))
  exact Primrec₂.mk (pair (snd.comp fst) snd)

theorem words_prim : Primrec₂ words := by
  unfold words
  apply nat_rec (g:=fun (b:ℕ) (z:ℕ × List W) =>
    (alphabet b).flatMap (fun a => z.2.map (fun p => a::p))) (const [[]])
  apply Primrec₂.mk
  apply list_flatMap (alphabet_prim.comp fst)
  apply Primrec₂.mk
  apply list_map (snd.comp (snd.comp fst))
  exact Primrec₂.mk (list_cons.comp (snd.comp fst) snd)

theorem blank_prim : Primrec blank :=
  list_all (p:=fun (_:W) (a:Z) => decide (a.1=a.2)) Primrec.id
    (Primrec₂.mk (Primrec.eq.comp (fst.comp snd) (snd.comp snd)).decide)

theorem step_prim : Primrec₂ step :=
  Primrec₂.mk (Primrec.ite (Primrec.eq.comp (blank_prim.comp fst) (const true))
    snd (mul_prim.comp fst snd))

theorem combine_prim : Primrec combine :=
  list_foldr (h:=fun (_:List W) (v:W × W) => step v.1 v.2)
    Primrec.id (const [(1,0)]) (Primrec₂.mk (step_prim.comp (fst.comp snd) (snd.comp snd)))

theorem make_prim : Primrec make := by
  have hp : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hs : Primrec₂ size := Primrec₂.mk
    (nat_mul.comp (hp.comp (const 2) fst) (hp.comp (const 3) (nat_mul.comp fst snd)))
  exact list_map (g:=fun _ => diff)
    (combine_prim.comp (words_prim.comp (hs.comp fst snd) (succ.comp fst)))
    (Primrec₂.mk (diff_prim.comp snd))

theorem blank_iff (p : W) : blank p = true ↔ pol p = 0 := by
  induction p with
  | nil => simp [blank,pol]
  | cons a p ih =>
    have hp : pol (a::p) = C (diff a) + X*pol p := by
      simp only [pol,List.map_cons,ofCoeffList_cons]
    have hb : blank (a::p) = (decide (a.1=a.2) && blank p) := rfl
    rw [hb,Bool.and_eq_true,decide_eq_true_eq,ih,hp]
    constructor
    · rintro ⟨h,h'⟩
      simp [diff,h,h']
    · intro h
      have ha : diff a = 0 := by
        have hh := congrArg (fun q : ℤ[X] => q.coeff 0) h
        simpa using hh
      rw [ha,map_zero,zero_add] at h
      exact ⟨by unfold diff at ha; omega,(mul_eq_zero.mp h).resolve_left X_ne_zero⟩

theorem combine_ne (ps : List W) : pol (combine ps) ≠ 0 := by
  induction ps with
  | nil => simp [combine,pol,ofCoeffList_cons,diff]
  | cons p ps ih =>
    change pol (step p (combine ps)) ≠ 0
    unfold step
    split
    · exact ih
    · next h => rw [pol_mul]; exact mul_ne_zero (mt (blank_iff p).mpr h) ih

theorem dvd_combine (p : W) (hp : pol p ≠ 0) (ps : List W) (hm : p ∈ ps) :
    pol p ∣ pol (combine ps) := by
  induction ps with
  | nil => simp at hm
  | cons q ps ih =>
    change pol p ∣ pol (step q (combine ps))
    rcases List.mem_cons.mp hm with h | h
    · subst q
      rw [step,ite_eq_right (mt (blank_iff p).mp hp),pol_mul]
      exact dvd_mul_right _ _
    · unfold step
      split
      · exact ih h
      · rw [pol_mul]
        exact dvd_mul_of_dvd_right (ih h) _

theorem cover (B : ℕ) (l : List ℤ) (hb : ∀ a ∈ l, |a| ≤ (B:ℤ)) :
    ∃ p ∈ words B l.length, p.map diff = l := by
  induction l with
  | nil => exact ⟨[],by simp [words],rfl⟩
  | cons a l ih =>
    have ha := abs_le.mp (hb a List.mem_cons_self)
    obtain ⟨p,hp,h⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem a hx))
    let u : Z := (a.toNat,(-a).toNat)
    have hu : u ∈ alphabet B := by
      apply List.mem_flatMap.mpr
      exact ⟨a.toNat,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨(-a).toNat,List.mem_range.mpr (by omega),rfl⟩⟩
    have e : diff u = a := by unfold diff u; dsimp; omega
    refine ⟨u::p,?_,by rw [List.map_cons,h,e]⟩
    change u::p ∈ (alphabet B).flatMap (fun v => (words B l.length).map (fun q => v::q))
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨p,hp,rfl⟩⟩

theorem divides {B D : ℕ} (P : ℤ[X]) (hp : P ≠ 0) (hd : P.natDegree ≤ D)
    (hb : ∀ j, |P.coeff j| ≤ (B:ℤ)) :
    P ∣ pol (combine (words B (D+1))) := by
  let l := (List.range (D+1)).map P.coeff
  have hh : ∀ a ∈ l, |a| ≤ (B:ℤ) := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact hb j
  obtain ⟨p,hp',he⟩ := cover B l hh
  rw [show l.length = D+1 by simp [l]] at hp'
  have hpol : pol p = P := by
    rw [pol,he]
    ext i
    rw [coeff_ofCoeffList,List.getD_eq_getElem?_getD]
    by_cases hi : i < D+1
    · simp [l,hi]
    · rw [List.getElem?_eq_none (by simp [l]; omega),coeff_eq_zero_of_natDegree_lt (by omega)]
      rfl
  exact hpol ▸ dvd_combine p (hpol ▸ hp) _ hp'

end HeightCode

namespace HeightCode
open Polynomial

theorem fold_map (l : List ℤ) :
    l.foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p) (0 : Polynomial ℚ) =
    (ofCoeffList l).map (algebraMap ℤ ℚ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change C (a:ℚ) + X * l.foldr (fun x p => Polynomial.C (x : ℚ) + Polynomial.X * p)
        (0 : Polynomial ℚ) = _
    rw [ih,ofCoeffList_cons,Polynomial.map_add,Polynomial.map_mul,map_X,map_C]
    rfl

theorem coeff_bound (D N : ℕ) (z : ℤ)
    (hz : |(z:ℝ)| ≤ (2:ℝ)^D*Real.exp ((D:ℝ)*N)) :
    |z| ≤ (size D N:ℤ) := by
  have hh : Real.exp ((D:ℝ)*N) ≤ 3^(D*N) := by
    rw [← Nat.cast_mul,← mul_one ((D*N:ℕ):ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hu : |(z:ℝ)| ≤ (size D N:ℝ) := by
    unfold size
    push_cast
    exact hz.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  exact_mod_cast hu

end HeightCode

open HeightCode Polynomial in
theorem Conjectures.Erdos.Ms19HeightProduct : (
by
  classical
  exact
    let P := fun l : List ℤ => l.foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p) (0 : Polynomial ℚ)
    ∃ F : ℕ × ℕ → List ℤ, Computable F ∧
    ∀ D N : ℕ, 1 ≤ D → P (F (D,N)) ≠ 0 ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
    ∀ c : K, Height.logHeight₁ c / (Module.finrank ℚ K : ℝ) ≤ N →
      Polynomial.aeval c (P (F (D,N))) = 0
) := by
  classical
  refine ⟨make,make_prim.to_comp,?_⟩
  intro D N hD
  let Q := pol (combine (words (size D N) (D+1)))
  have hP : (make (D,N)).foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p)
      (0 : Polynomial ℚ) = Q.map (algebraMap ℤ ℚ) := fold_map _
  refine ⟨?_,?_⟩
  · exact (ne_of_eq_of_ne hP ((Polynomial.map_ne_zero_iff (f:=algebraMap ℤ ℚ)
      (by exact Int.cast_injective (α:=ℚ))).mpr (combine_ne _)))
  intro K _ _ hD' c hc
  obtain ⟨R,hR,hd,he,hb⟩ := Conjectures.Erdos.Ms19HeightPolynomial K D hD hD' N
    (Nat.cast_nonneg _) c hc
  have hdiv : R ∣ Q := divides R hR hd (fun j => coeff_bound D N _ (hb j))
  have ht : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K := Subsingleton.elim _ _
  refine (congrArg (aeval c) hP).trans ?_
  rw [← aeval_eq_aeval_map ht]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (by
    rw [aeval_def, show (algebraMap ℤ K) = Int.castRingHom K from Subsingleton.elim _ _]
    exact he)
