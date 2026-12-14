import Mathlib

namespace MS19Lift

open MvPolynomial

variable {I : Type}
abbrev ZP (I : Type) := MvPolynomial I ℤ
abbrev QP (I : Type) := MvPolynomial I ℚ

noncomputable def incl : ZP I →+* QP I := MvPolynomial.map (algebraMap ℤ ℚ)

def Cleared (A : Ideal (ZP I)) (f : QP I) : Prop :=
  ∃ b : ℤ, b ≠ 0 ∧ ∃ p ∈ A, incl p = (b : QP I)*f

lemma cleared_add (A : Ideal (ZP I)) {f g : QP I} (hf : Cleared A f)
    (hg : Cleared A g) : Cleared A (f+g) := by
  obtain ⟨a, ha,p,hp,ep⟩ := hf
  obtain ⟨b, hb,q,hq,eq⟩ := hg
  refine ⟨a*b, mul_ne_zero ha hb, (b:ZP I)*p+(a:ZP I)*q,
    A.add_mem (A.mul_mem_left _ hp) (A.mul_mem_left _ hq), ?_⟩
  rw [map_add, map_mul, map_mul, ep, eq, map_intCast, map_intCast, Int.cast_mul]
  ring

lemma cleared_all (f : QP I) : Cleared ⊤ f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, by exact_mod_cast c.den_ne_zero, (c.num:ZP I), Submodule.mem_top, ?_⟩
    have h : (c.den:ℚ)*c = c.num := by
      rw [mul_comm]
      exact (eq_div_iff (by exact_mod_cast c.den_ne_zero)).mp (Rat.num_div_den c).symm
    rw [map_intCast,Int.cast_natCast,← map_natCast (C : ℚ →+* QP I), ← map_mul,h,map_intCast]
  | add _ _ hp hq => exact cleared_add ⊤ hp hq
  | mul_X p i hp =>
    obtain ⟨b,hb,u,_,hu⟩ := hp
    refine ⟨b,hb,u*X i,Submodule.mem_top,?_⟩
    have hi : incl (X i) = (X i : QP I) := MvPolynomial.map_X _ _
    rw [map_mul,hu,hi,mul_assoc]

lemma clear_span {S₀ : Set (ZP I)} (f : QP I) (h : f ∈ Ideal.span (incl '' S₀)) :
    Cleared (Ideal.span S₀) f := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p,hp,rfl⟩ := hf
    exact ⟨1,one_ne_zero,p,Ideal.subset_span hp,by rw [Int.cast_one,one_mul]⟩
  | zero => exact ⟨1,one_ne_zero,0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ h₁ h₂ => exact cleared_add _ h₁ h₂
  | smul r f _ hf =>
    obtain ⟨a,ha,p,_,ep⟩ := cleared_all r
    obtain ⟨b,hb,q,hq,eq⟩ := hf
    refine ⟨a*b, mul_ne_zero ha hb, p*q, (Ideal.span S₀).mul_mem_left _ hq,?_⟩
    rw [smul_eq_mul,map_mul,ep,eq,Int.cast_mul]
    ring

lemma int_power [Fintype I] (S₀ : Set (ZP I))
    (h : ∀ x : I → ℂ, (∀ p ∈ S₀, aeval x (incl p) = 0) → x = 0)
    (i : I) : ∃ (n : ℕ) (b : ℤ), b ≠ 0 ∧ (b:ZP I)*X i^n ∈ Ideal.span S₀ := by
  let J := Ideal.span (incl '' S₀)
  have he : (X i : QP I) ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine mem_vanishingIdeal_iff.mpr ?_
    intro x hx
    have hz := h x (fun p hp => (mem_zeroLocus_iff.mp hx) _
      (Ideal.subset_span (Set.mem_image_of_mem incl hp)))
    exact (aeval_X x i).trans (congrFun hz i)
  obtain ⟨n,hn⟩ := he
  obtain ⟨b,hb,p,hp,ep⟩ := clear_span (S₀ := S₀) _ hn
  have hh : p = (b:ZP I)*X i^n := by
    have hi : incl (X i) = (X i : QP I) := MvPolynomial.map_X _ _
    have inj : Function.Injective (incl : ZP I →+* QP I) :=
      MvPolynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
    apply inj
    rw [ep,map_mul,map_intCast,map_pow,hi]
  exact ⟨n,b,hb,hh ▸ hp⟩

lemma common_power [Fintype I] (S₀ : Set (ZP I))
    (h : ∀ x : I → ℂ, (∀ p ∈ S₀, aeval x (incl p) = 0) → x = 0) :
    ∃ r : ℕ, ∃ b : ℤ, b ≠ 0 ∧ ∀ i : I, (b:ZP I)*X i^(r+1) ∈ Ideal.span S₀ := by
  classical
  choose d b hb hd using int_power S₀ h
  let r := Finset.univ.sup d
  refine ⟨r,∏ i, b i,Finset.prod_ne_zero_iff.mpr (fun i _ => hb i),?_⟩
  intro i
  obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  have h₁ : d i ≤ r := Finset.le_sup (f := d) (Finset.mem_univ i)
  have h₂ : r+1 = d i+(r+1-d i) := by omega
  have h₃ := (Ideal.span S₀).mul_mem_left ((c:ZP I)*X i^(r+1-d i)) (hd i)
  rw [hc,Int.cast_mul,show (X i:ZP I)^(r+1) = X i^d i * X i^(r+1-d i)
    from (congrArg ((X i:ZP I) ^ ·) h₂).trans (pow_add _ _ _)]
  convert h₃ using 1
  ring

end MS19Lift

namespace MS19Lift

open MvPolynomial

variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def com (u : J → I) (r : ℕ) (A : J × (Fin r → I) → ℤ) : ZP I :=
  ∑ j, (A j:ZP I)*(X (u j.1) * ∏ k, X (j.2 k))

def rep (u : J → I) (r : ℕ) (S₀ : Set (ZP I)) (f : ZP I) :=
  ∃ A, f - com u r A ∈ Ideal.span S₀

lemma rep_base (u : J → I) (r : ℕ) {S₀ : Set (ZP I)} {f : ZP I}
    (h : f ∈ Ideal.span S₀) : rep u r S₀ f :=
  ⟨fun _ => 0,by simpa [com] using h⟩

lemma rep_add {u : J → I} {r : ℕ} {S₀ : Set (ZP I)} {f g : ZP I}
    (hf : rep u r S₀ f) (hg : rep u r S₀ g) : rep u r S₀ (f+g) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  have he : com u r (A+B) = com u r A + com u r B := by
    simp only [com,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
  refine ⟨A+B,?_⟩
  rw [he,add_sub_add_comm]
  exact (Ideal.span S₀).add_mem hA hB

omit [Fintype I] in
lemma hom_word (l : List I) : ((l.map X).prod : ZP I).IsHomogeneous l.length := by
  induction l with
  | nil => exact isHomogeneous_one I ℤ
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,add_comm]
    exact (isHomogeneous_X ℤ i).mul ih

omit [Fintype I] in
lemma hom_int (a : ℤ) {f : ZP I} {n : ℕ} (h : f.IsHomogeneous n) :
    ((a : ZP I) * f).IsHomogeneous n := by
  have he : C a = (a:ZP I) := by
    simpa only [Int.cast_id] using map_intCast (C : ℤ →+* ZP I) a
  rw [← he]
  exact h.C_mul _

lemma rep_variable (u : J → I) (r : ℕ) (S₀ : Set (ZP I)) (j : J) (a : ℤ) (l : List I) :
    rep u r S₀ (homogeneousComponent (r+1) (C a * (l.map X).prod * X (u j))) := by
  classical
  have hh := ((hom_word l).C_mul a).mul (isHomogeneous_X ℤ (u j))
  rw [homogeneousComponent_of_mem hh]
  split
  next hr =>
    have eq : r = l.length := by omega
    subst r
    let t : J × (Fin l.length → I) := (j, fun i => l[i.val])
    let A : J × (Fin l.length → I) → ℤ := fun x => if x = t then a else 0
    have he : com u l.length A = (a:ZP I) * (X (u j) * (l.map X).prod) := by
      rw [com,Finset.sum_eq_single t]
      · have hv : ∏ i, (X (t.2 i) : ZP I) = (l.map X).prod :=
          Fin.prod_univ_fun_getElem l X
        rw [hv,show A t = a by simp [A]]
      · intro b _ hb
        simp [A,hb]
      · simp
    have hc : C a = (a:ZP I) := by
      simpa only [Int.cast_id] using map_intCast (C : ℤ →+* ZP I) a
    refine ⟨A,?_⟩
    rw [he,hc,mul_assoc,mul_comm (l.map X).prod,sub_self]
    exact Submodule.zero_mem _
  next => exact rep_base _ _ (Submodule.zero_mem _)

lemma rep_generator (u : J → I) (r : ℕ) (S₀ : Set (ZP I))
    (hS : ∀ f ∈ S₀, ∃ d, f.IsHomogeneous d) (p : ZP I)
    (hp : p ∈ S₀ ∪ Set.range (fun j => X (u j))) (g : ZP I) :
    rep u r S₀ (homogeneousComponent (r+1) (g*p)) := by
  suffices H : ∀ l : List I, rep u r S₀ (homogeneousComponent (r+1) (g*(l.map X).prod*p)) by
    simpa using H []
  induction g using MvPolynomial.induction_on with
  | C a =>
    intro l
    rcases hp with hp | ⟨j,rfl⟩
    · obtain ⟨d,hd⟩ := hS p hp
      rw [homogeneousComponent_of_mem (((hom_word l).C_mul a).mul hd)]
      split
      · exact rep_base _ _ ((Ideal.span S₀).mul_mem_left _ (Ideal.subset_span hp))
      · exact rep_base _ _ (Submodule.zero_mem _)
    · exact rep_variable _ _ _ _ _ _
  | add f g hf hg =>
    intro l
    rw [add_mul,add_mul,map_add]
    exact rep_add (hf l) (hg l)
  | mul_X f i hf =>
    intro l
    simpa only [List.map_cons,List.prod_cons,mul_assoc] using hf (i::l)

lemma project (u : J → I) (r : ℕ) (S₀ : Set (ZP I))
    (hS : ∀ f ∈ S₀, ∃ d, f.IsHomogeneous d) (f : ZP I)
    (hf : f ∈ Ideal.span (S₀ ∪ Set.range (fun j => X (u j)))) :
    rep u r S₀ (homogeneousComponent (r+1) f) := by
  suffices H : ∀ g : ZP I, rep u r S₀ (homogeneousComponent (r+1) (g*f)) by
    simpa using H 1
  induction hf using Submodule.span_induction with
  | mem p hp => exact rep_generator u r S₀ hS p hp
  | zero =>
    intro g
    rw [mul_zero,map_zero]
    exact rep_base _ _ (Submodule.zero_mem _)
  | add f g _ _ hf hg =>
    intro x
    rw [mul_add,map_add]
    exact rep_add (hf x) (hg x)
  | smul a f _ hf =>
    intro x
    rw [smul_eq_mul,← mul_assoc]
    exact hf _

end MS19Lift

namespace MS19Lift

open MvPolynomial

abbrev Equat := List (ℤ × List ℕ)

def tag (N i : ℕ) : Fin (N+1) := ⟨Nat.mod i (N+1),Nat.mod_lt _ (by omega)⟩

noncomputable def equation (N : ℕ) (p : Equat) : ZP (Fin (N+1)) :=
  (p.map fun t => (t.1 : ZP (Fin (N+1))) * (t.2.map fun k => X (tag N k)).prod).sum

lemma eq_hom (N : ℕ) (p : Equat) (k : ℕ) (hk : ∀ t ∈ p, t.2.length = k) :
    (equation N p).IsHomogeneous k := by
  induction p with
  | nil => exact isHomogeneous_zero _ _ _
  | cons t p ih =>
    have h₁ := hom_word (t.2.map (tag N))
    rw [List.length_map,hk t List.mem_cons_self,List.map_map] at h₁
    exact (hom_int t.1 h₁).add (ih (fun s hs => hk s (List.mem_cons_of_mem _ hs)))

lemma eq_eval (N : ℕ) (p : Equat) (x : Fin (N+1) → ℂ) :
    aeval x (incl (equation N p)) =
      (p.map fun t => (t.1:ℂ) * (t.2.map fun k => x (tag N k)).prod).sum := by
  have h (l : List ℕ) :
      aeval x (incl ((l.map fun k => (X (tag N k) : ZP (Fin (N+1)))).prod)) =
      (l.map fun k => x (tag N k)).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi : incl (X (tag N i)) = (X (tag N i) : QP (Fin (N+1))) := MvPolynomial.map_X _ _
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,map_mul,map_mul,ih,hi,aeval_X]
  induction p with
  | nil => simp [equation]
  | cons t p ih =>
    unfold equation at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,map_add,map_add,ih,
      map_mul,map_mul,map_intCast,map_intCast,h]

end MS19Lift

open MS19Lift in
theorem Conjectures.Erdos.Ms19HomogeneousLift : (by
  classical
  exact
    let Data := ℕ × ℕ × List (List (ℤ × List ℕ))
    let ev := fun (N : ℕ) (K : Type) [Field K] (x : Fin (N+1) → K) (p : List (ℤ × List ℕ)) =>
      (p.map fun t => (t.1 : K) * (t.2.map fun i => x ⟨i % (N+1), Nat.mod_lt _ (by omega)⟩).prod).sum
    let good := fun d : Data =>
      let m := d.1
      let n := d.2.1
      (∀ p ∈ d.2.2, ∃ k : ℕ, ∀ t ∈ p, t.2.length = k) ∧
      ∀ x : Fin (m+n+1) → ℂ, (∀ p ∈ d.2.2, ev (m+n) ℂ x p = 0) →
        (∀ j : Fin (m+1), x ⟨j.val, by omega⟩ = 0) → x = 0
    ∀ d : Data, good d →
    let m := d.1
    let n := d.2.1
    let I := Fin (m+n+1)
    let J := Fin (m+1)
    ∃ r : ℕ,
    let T := J × (Fin r → I)
    ∃ (A : I × T → ℤ) (b : ℤ), b ≠ 0 ∧
    let R := MvPolynomial I ℤ
    let X : I → R := MvPolynomial.X
    let P := fun p : List (ℤ × List ℕ) =>
      (p.map fun t => (t.1 : R) * (t.2.map fun k => X ⟨k % (m+n+1), Nat.mod_lt _ (by omega)⟩).prod).sum
    ∀ i : I, (b : R) * X i ^ (r+1) -
      (∑ j : T, (A (i,j) : R) * (X ⟨j.1.val, by omega⟩ * ∏ k, X (j.2 k))) ∈
      Ideal.span (P '' {p | p ∈ d.2.2})) := by
  classical
  intro _Data _ev _good d hd m n I J
  let u : J → I := fun j => ⟨j.val,by omega⟩
  let S₀ := equation (m+n) '' {p | p ∈ d.2.2}
  have hh : ∀ p ∈ S₀, ∃ i, MvPolynomial.IsHomogeneous p i := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨k,hk⟩ := hd.1 p hp
    exact ⟨k,eq_hom _ p k hk⟩
  let B := S₀ ∪ Set.range (fun j => MvPolynomial.X (u j))
  have hb : ∀ x : I → ℂ, (∀ p ∈ B, MvPolynomial.aeval x (incl p) = 0) → x = 0 := by
    intro x hx
    apply hd.2 x
    · intro p hp
      exact (eq_eval (m+n) p x).symm.trans
        (hx _ (Or.inl (Set.mem_image_of_mem (equation (m+n)) hp)))
    · intro j
      have h := hx (MvPolynomial.X (u j)) (Or.inr (Set.mem_range_self j))
      rw [incl,MvPolynomial.map_X,MvPolynomial.aeval_X] at h
      exact h
  obtain ⟨r,b,hb₀,hp⟩ := common_power B hb
  have hA (i : I) : rep u r S₀ ((b:ZP I)*MvPolynomial.X i^(r+1)) := by
    have h := project u r S₀ hh _ (hp i)
    have hi : (MvPolynomial.X i : ZP I).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ i
    have hi' : ((MvPolynomial.X i : ZP I)^(r+1)).IsHomogeneous (r+1) := by
      simpa only [one_mul] using hi.pow (r+1)
    rw [MvPolynomial.homogeneousComponent_eq_self (hom_int b hi')] at h
    exact h
  unfold rep at hA
  choose A h using hA
  exact ⟨r,fun t => A t.1 t.2,b,hb₀,h⟩
