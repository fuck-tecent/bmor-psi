import Mathlib
import Conjectures.Erdos.Ms19BasepointTest
import Conjectures.Erdos.Ms19HomogeneousLift

namespace CertBounds

open BP19.Positive BP19Lift MvPolynomial

abbrev I (d : BP19.Data) := Fin (dim d+1)
abbrev J (d : BP19.Data) := Fin (d.1+1)
abbrev T (d : BP19.Data) (r : ℕ) := J d × (Fin r → I d)
abbrev Shift := BP19.Positive.Term × Equat
abbrev Cert := ℕ × ℤ × List (List Shift)

def fee (s : List Shift) := (s.map fun t => t.1.1.natAbs).sum

def price (w : Cert) := w.1 + w.2.1.natAbs + (w.2.2.map fee).sum

def valid (d : BP19.Data) (w : Cert) : Bool :=
  (List.range (dim d+1)).all fun i => w.2.2.any fun s => test d i (w.1+1,w.2.1,s)

def validOrBad (a : BP19.Data × ℕ) (w : Cert) : Bool := decide (a.2 ≠ 1) || valid a.1 w

section

open Primrec MS19Poly

lemma prAbs : Primrec Int.natAbs := by
  refine (nat_add.comp prToNat prMinusNat).of_eq ?_
  intro z
  omega

lemma prFee : Primrec fee :=
  list_sum (list_map Primrec.id (to₂ (prAbs.comp (fst.comp (fst.comp snd)))))

lemma prPrice : Primrec price :=
  nat_add.comp (nat_add.comp fst (prAbs.comp (fst.comp snd)))
    (list_sum (list_map (snd.comp snd) (to₂ (prFee.comp snd))))

set_option maxHeartbeats 2000000 in
lemma prValid : Primrec₂ valid := by
  have h : Primrec (fun t : ((BP19.Data × Cert) × ℕ) × List Shift =>
      (t.1.1.2.1+1,t.1.1.2.2.1,t.2)) :=
    Primrec.pair (succ.comp (fst.comp (snd.comp (fst.comp fst))))
      (Primrec.pair (fst.comp (snd.comp (snd.comp (fst.comp fst)))) snd)
  exact to₂ (list_all (list_range.comp (succ.comp (prDim.comp fst)))
    (to₂ (list_any (snd.comp (snd.comp (snd.comp fst)))
      (to₂ (prTest.comp (Primrec.pair (fst.comp (fst.comp fst)) (snd.comp fst)) h)))))

lemma prValidOrBad : Primrec₂ validOrBad :=
  to₂ (Primrec.or.comp (PrimrecPred.decide (PrimrecPred.not (Primrec.eq.comp
    (snd.comp fst) (const 1)))) (prValid.comp (fst.comp fst) snd))

end

lemma uniform (d : BP19.Data) (hd : BP19.Good d) : ∃ w, valid d w = true := by
  have he := (point d hd.1).mp hd
  obtain ⟨r,b,hb,h⟩ := MS19Lift.common_power (basisSet d) he
  have hx (i : I d) : ∃ s : List Shift, test d i.val (r+1,b,s) = true := by
    obtain ⟨s,hs,heq⟩ := express_span (dim d) (gens d) _ (h i)
    refine ⟨s,(test_iff _ _ _).mpr ⟨hb,hs,?_⟩⟩
    have hi : tag (dim d) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hi]
    exact heq
  choose s hs using hx
  refine ⟨(r,b,List.ofFn s),List.all_eq_true.mpr ?_⟩
  intro i hi
  let j : I d := ⟨i,List.mem_range.mp hi⟩
  exact List.any_eq_true.mpr ⟨s j,List.mem_ofFn.mpr ⟨j,rfl⟩,hs j⟩

lemma finder_valid (a : BP19.Data × ℕ) : (a.2 = 1 → BP19.Good a.1) → ∃ w, validOrBad a w = true := by
  intro h
  by_cases e : a.2 = 1
  · obtain ⟨w,hw⟩ := uniform _ (h e)
    exact ⟨w,by simp [validOrBad,hw]⟩
  · exact ⟨(0,0,[]),by simp [validOrBad,e]⟩


open Primrec in
lemma finder {A B : Type} [Primcodable A] [Primcodable B] (f : A → B → Bool)
    (hf : Primrec₂ f) (arg : BP19.Data → A) (ha : Computable arg)
    (ht : ∀ a, ∃ b, f (arg a) b = true) :
    ∃ g : BP19.Data → B, Computable g ∧ ∀ a, f (arg a) (g a) = true := by
  let hit (a : A) (b : B) : Option B := if f a b then some b else none
  let test (a : A) (n : ℕ) := (Encodable.decode (α := B) n).bind (hit a)
  have hh : Primrec₂ hit := to₂ (Primrec.ite
    (Primrec.eq.comp (hf.comp fst snd) (const true)) (option_some.comp snd) (const none))
  have htst : Primrec₂ test := Primrec.bind_decode_iff.mpr hh
  have hh' : Computable₂ (fun d n => test (arg d) n) :=
    Computable₂.mk (htst.to_comp.comp (ha.comp Computable.fst) Computable.snd)
  have hdom : ∀ a : BP19.Data, (Nat.rfindOpt (test (arg a))).Dom := by
    intro a
    obtain ⟨b,hb⟩ := ht a
    exact Nat.rfindOpt_dom.mpr ⟨Encodable.encode b,b,by simp [test,Encodable.encodek,hit,hb]⟩
  let g (a : BP19.Data) := (Nat.rfindOpt (test (arg a))).get (hdom a)
  have hg : ∀ a : BP19.Data, g a ∈ Nat.rfindOpt (test (arg a)) := fun a => ⟨hdom a,rfl⟩
  refine ⟨g,(Partrec.rfindOpt hh').of_eq_tot hg,?_⟩
  intro a
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (hg a)
  change (Encodable.decode (α := B) n).bind (hit (arg a)) = some (g a) at hn
  cases h : Encodable.decode (α := B) n with
  | none => simp [h] at hn
  | some b =>
    rw [h] at hn
    change hit (arg a) b = some (g a) at hn
    unfold hit at hn
    split at hn
    next hb =>
      rw [← Option.some.inj hn]
      exact hb
    next => contradiction


def U (d : BP19.Data) (j : J d) : I d :=
  ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_add_right _ _))⟩

noncomputable abbrev S (d : BP19.Data) : Set (RN (dim d)) :=
  equation (dim d) '' {p | p ∈ d.2.2}

def Fits (d : BP19.Data) (r C : ℕ) (f : RN (dim d)) :=
  ∃ A : T d r → ℤ, (∀ j, (A j).natAbs ≤ C) ∧
    f - MS19Lift.com (U d) r A ∈ Ideal.span (S d)

lemma fits_zero {d : BP19.Data} (r C : ℕ) {f : RN (dim d)}
    (hf : f ∈ Ideal.span (S d)) : Fits d r C f := by
  exact ⟨fun _ => 0,by simp,by simpa [MS19Lift.com] using hf⟩

lemma fits_add {d : BP19.Data} {r a b : ℕ} {f g : RN (dim d)}
    (hf : Fits d r a f) (hg : Fits d r b g) : Fits d r (a+b) (f+g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  have he : MS19Lift.com (U d) r (A+B) = MS19Lift.com (U d) r A + MS19Lift.com (U d) r B := by
    simp only [MS19Lift.com,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
  refine ⟨A+B,fun j => (Int.natAbs_add_le (A j) (B j)).trans (Nat.add_le_add (ha _) (hb _)),?_⟩
  rw [he,add_sub_add_comm]
  exact (Ideal.span (S d)).add_mem hA hB

lemma fits_var (d : BP19.Data) (r : ℕ) (j : J d) (a : ℤ) (l : List (I d)) :
    Fits d r a.natAbs (homogeneousComponent (r+1) ((a:RN (dim d)) * (l.map X).prod * X (U d j))) := by
  classical
  have hh := (MS19Lift.hom_int a (MS19Lift.hom_word l)).mul (isHomogeneous_X ℤ (U d j))
  rw [homogeneousComponent_of_mem hh]
  split
  next =>
    have eq : r = l.length := by omega
    subst r
    let t : T d l.length := (j,fun i => l[i.val])
    let A : T d l.length → ℤ := fun x => if x = t then a else 0
    have he : MS19Lift.com (U d) l.length A = (a:RN (dim d)) *
        (X (U d j) * (l.map X).prod) := by
      rw [MS19Lift.com,Finset.sum_eq_single t]
      · have hv : ∏ i, (X (t.2 i) : RN (dim d)) = (l.map X).prod :=
          Fin.prod_univ_fun_getElem l X
        rw [hv,show A t = a by simp [A]]
      · intro b _ hb
        simp [A,hb]
      · simp
    refine ⟨A,?_,?_⟩
    · intro b
      by_cases h : b = t <;> simp [A,h]
    · rw [he,mul_assoc,mul_comm (l.map X).prod,sub_self]
      exact Submodule.zero_mem _
  next => exact fits_zero _ _ (Submodule.zero_mem _)

lemma fits_shift (d : BP19.Data) (hd : BP19.Homogeneous d) (r : ℕ) (a : BP19.Positive.Term) (p : Equat)
    (hp : p ∈ gens d) : Fits d r a.1.natAbs
    (homogeneousComponent (r+1) (equation (dim d) (shiftList a p))) := by
  rw [eqn_shift]
  let l := a.2.map (tag (dim d))
  have he : prodX (dim d) a.2 = (l.map X).prod := by
    simp only [prodX,l,List.map_map,Function.comp_def]
  rw [he]
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨e,he⟩ := hd p hp
    have hf : (equation (dim d) p).IsHomogeneous e := MS19Lift.eq_hom (dim d) p e he
    have hh := (MS19Lift.hom_int a.1 (MS19Lift.hom_word l)).mul hf
    rw [homogeneousComponent_of_mem hh]
    split
    · exact fits_zero _ _ ((Ideal.span (S d)).mul_mem_left _
        (Ideal.subset_span (Set.mem_image_of_mem (equation (dim d)) hp)))
    · exact fits_zero _ _ (Submodule.zero_mem _)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    let t : J d := ⟨j,List.mem_range.mp hj⟩
    have hu : tag (dim d) j = U d t := Fin.ext (Nat.mod_eq_of_lt (U d t).isLt)
    have hv : equation (dim d) [(1,[j])] = X (U d t) := by simp [equation,hu]
    rw [hv]
    exact fits_var d r t a.1 l

lemma fits_combo (d : BP19.Data) (hd : BP19.Homogeneous d) (r : ℕ) (s : List Shift)
    (hs : ∀ t ∈ s, t.2 ∈ gens d) :
    Fits d r (fee s) (homogeneousComponent (r+1) (equation (dim d) (combine s))) := by
  induction s with
  | nil =>
    have hz : equation (dim d) (combine []) = 0 := by simp [equation,combine]
    rw [hz,map_zero]
    exact fits_zero _ _ (Submodule.zero_mem _)
  | cons t s ih =>
    have he : combine (t::s) = shiftList t.1 t.2 ++ combine s := rfl
    have hc : fee (t::s) = t.1.1.natAbs + fee s := by
      simp only [fee,List.map_cons,List.sum_cons]
    rw [he,eqn_append,map_add,hc]
    exact fits_add (fits_shift d hd r t.1 t.2 (hs _ List.mem_cons_self))
      (ih (fun q hq => hs _ (List.mem_cons_of_mem _ hq)))

lemma fee_le {s : List Shift} {ws : List (List Shift)} (hs : s ∈ ws) :
    fee s ≤ (ws.map fee).sum := by
  induction ws with
  | nil => simp at hs
  | cons t ws ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hs with rfl | e
    · exact Nat.le_add_right _ _
    · exact (ih e).trans (Nat.le_add_left _ _)

lemma cert (d : BP19.Data) (hd : BP19.Good d) (w : Cert) (hw : valid d w = true) :
    w.2.1 ≠ 0 ∧ ∀ i : I d, Fits d w.1 (price w) ((w.2.1:RN (dim d))*X i^(w.1+1)) := by
  have h (i : I d) := List.any_eq_true.mp (List.all_eq_true.mp hw i.val
    (List.mem_range.mpr i.isLt))
  constructor
  · obtain ⟨_,_,he⟩ := h 0
    exact ((test_iff _ _ _).mp he).1
  · intro i
    obtain ⟨s,hs,he⟩ := h i
    obtain ⟨_,hs',hse⟩ := (test_iff _ _ _).mp he
    have hf := fits_combo d hd.1 w.1 s hs'
    have heq : equation (dim d) (combine s) = (w.2.1:RN (dim d))*X i^(w.1+1) := by
      rw [← show tag (dim d) i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
      exact hse
    have hp : ((X i : RN (dim d))^(w.1+1)).IsHomogeneous (w.1+1) := by
      simpa only [one_mul] using (isHomogeneous_X ℤ i).pow (w.1+1)
    rw [heq,homogeneousComponent_eq_self (MS19Lift.hom_int w.2.1 hp)] at hf
    obtain ⟨A,hA,e⟩ := hf
    exact ⟨A,fun j => (hA j).trans ((fee_le hs).trans (Nat.le_add_left _ _)),e⟩

end CertBounds


open CertBounds in
theorem Conjectures.Erdos.Ms19CertificateBound : (by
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
    ∃ F : Data → ℕ, Computable F ∧
    ∀ d : Data, good d →
    let m := d.1
    let n := d.2.1
    let I := Fin (m+n+1)
    let J := Fin (m+1)
    ∃ r : ℕ, r ≤ F d ∧
    let T := J × (Fin r → I)
    ∃ (A : I × T → ℤ) (b : ℤ), b ≠ 0 ∧
    (∀ j, (A j).natAbs ≤ F d) ∧ b.natAbs ≤ F d ∧
    let R := MvPolynomial I ℤ
    let X : I → R := MvPolynomial.X
    let P := fun p : List (ℤ × List ℕ) =>
      (p.map fun t => (t.1 : R) * (t.2.map fun k => X ⟨k % (m+n+1), Nat.mod_lt _ (by omega)⟩).prod).sum
    ∀ i : I, (b : R) * X i ^ (r+1) -
      (∑ j : T, (A (i,j) : R) * (X ⟨j.1.val, by omega⟩ * ∏ k, X (j.2 k))) ∈
      Ideal.span (P '' {p | p ∈ d.2.2})) := by
  classical
  intro _Data _ev _good
  obtain ⟨a,ha,hta⟩ := Conjectures.Erdos.Ms19BasepointTest
  let arg (d : BP19.Data) := (d,a d)
  have hc : Computable arg := Computable.id.pair ha
  have he (d : BP19.Data) : ∃ w, validOrBad (arg d) w = true :=
    finder_valid _ (hta d).mp
  obtain ⟨g,hg,hg'⟩ := CertBounds.finder validOrBad prValidOrBad arg hc he
  refine ⟨fun d => price (g d),prPrice.to_comp.comp hg,?_⟩
  intro d hd _m _n _I _J
  have h₁ : valid d (g d) = true := by
    have h : a d = 1 := (hta d).mpr hd
    simpa [validOrBad,arg,h] using hg' d
  obtain ⟨hb,hA⟩ := cert d hd (g d) h₁
  unfold Fits at hA
  choose A h e using hA
  have hr : (g d).1 ≤ price (g d) := by unfold price; omega
  have hz : (g d).2.1.natAbs ≤ price (g d) := by unfold price; omega
  exact ⟨(g d).1,hr,fun j => A j.1 j.2,(g d).2.1,hb,fun j => h j.1 j.2,hz,e⟩
