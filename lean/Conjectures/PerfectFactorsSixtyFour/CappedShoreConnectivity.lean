import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

theorem Conjectures.PerfectFactorsSixtyFour.CappedShoreConnectivity : (by
    classical
    exact ∀ (A B : Type) [Fintype A] [Fintype B]
        (f g : A → A) (u v : B → B) (a b : A) (s t : B),
      Function.Involutive f → Function.Involutive g →
      Function.Involutive u → Function.Involutive v →
      (∀ i, f i = i ↔ i = a) → (∀ i, g i = i ↔ i = b) →
      (∀ j, u j = j ↔ j = s) → (∀ j, v j = j ↔ j = t) →
      (let conn := fun (T : Type) (p q : T → T) =>
          ∀ c : T → Bool, (∀ x, c (p x) = c x) → (∀ x, c (q x) = c x) →
            ∀ x y, c x = c y
       let cap : ∀ (T : Type), (T → T) → T → Option T → Option T := fun (T : Type) (p : T → T) (e : T) =>
          fun x : Option T => match x with
            | none => some e
            | some i => if i = e then none else some (p i)
       let join := fun (p : A → A) (q : B → B) (l : A) (r : B) =>
          Sum.elim (fun i => if i = l then (Sum.inr r : A ⊕ B) else Sum.inl (p i))
            (fun j => if j = r then Sum.inl l else Sum.inr (q j))
       (conn (A ⊕ B) (join f u a s) (join g v b t) ↔
          (conn (Option A) (cap A f a) (cap A g b) ∧
           conn (Option B) (cap B u s) (cap B v t))))) := by
  classical
  intro A B _ _ f g u v a b s t hf hg hu hv ef eg eu ev conn cap join
  constructor
  · intro hj
    constructor
    · intro c hc hd
      let C : A ⊕ B → Bool := Sum.elim (fun i => c (some i)) (fun _ => c none)
      have inv (p : A → A) (q : B → B) (l : A) (r : B)
          (h : ∀ x, c (cap A p l x) = c x) : ∀ x, C (join p q l r x) = C x := by
        rintro (i|j)
        · by_cases h1 : i = l <;> simpa [C,join,cap,h1] using h (some i)
        · by_cases h1 : j = r
          · simpa [C,join,cap,h1] using h none
          · simp [C,join,h1]
      have allc := hj C (inv f u a s hc) (inv g v b t hd)
      rintro (_|i) (_|j)
      · rfl
      · exact allc (Sum.inr s) (Sum.inl j)
      · exact allc (Sum.inl i) (Sum.inr s)
      · exact allc (Sum.inl i) (Sum.inl j)
    · intro c hc hd
      let C : A ⊕ B → Bool := Sum.elim (fun _ => c none) (fun j => c (some j))
      have inv (p : A → A) (q : B → B) (l : A) (r : B)
          (h : ∀ x, c (cap B q r x) = c x) : ∀ x, C (join p q l r x) = C x := by
        rintro (i|j)
        · by_cases h1 : i = l
          · simpa [C,join,cap,h1] using h none
          · simp [C,join,h1]
        · by_cases h1 : j = r <;> simpa [C,join,cap,h1] using h (some j)
      have allc := hj C (inv f u a s hc) (inv g v b t hd)
      rintro (_|i) (_|j)
      · rfl
      · exact allc (Sum.inl a) (Sum.inr j)
      · exact allc (Sum.inr i) (Sum.inl a)
      · exact allc (Sum.inr i) (Sum.inr j)
  · rintro ⟨ca,cb⟩ C h1 h2
    have side (T : Type) [Fintype T] (p q : T → T) (l r : T)
        (hp : Function.Involutive p) (hq : Function.Involutive q)
        (ep : ∀ i, p i = i ↔ i = l) (eq : ∀ i, q i = i ↔ i = r)
        (hc : conn (Option T) (cap T p l) (cap T q r))
        (d : T → Bool) (ip : ∀ i, i ≠ l → d (p i) = d i)
        (iq : ∀ i, i ≠ r → d (q i) = d i) : ∀ i, d i = d l := by
      let w : T → ZMod 2 := fun i => if d i then 1 else 0
      have parity (m : T → T) (e : T) (hm : Function.Involutive m)
          (em : ∀ i, m i = i ↔ i = e) (id : ∀ i, i ≠ e → d (m i) = d i) :
          w e = ∑ i, w i := by
        have zero : ∑ i ∈ Finset.univ.erase e, w i = 0 := by
          apply Finset.sum_involution (fun i _ => m i)
          · intro i hi
            have hw : w (m i) = w i := by simp only [w,id i (Finset.mem_erase.mp hi).1]
            rw [hw, ← two_mul,show (2:ZMod 2) = 0 by decide,zero_mul]
          · intro i hi _
            exact mt (em i).mp (Finset.mem_erase.mp hi).1
          · intro i hi
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1
              (hm.injective (h.trans ((em e).mpr rfl).symm)),Finset.mem_univ _⟩
          · exact fun i _ => hm i
        rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ e),zero,add_zero]
      have same : d r = d l := by
        have h := (parity q r hq eq iq).trans (parity p l hp ep ip).symm
        unfold w at h
        cases h₁ : d r <;> cases h₂ : d l <;> simp [h₁,h₂] at h ⊢
      let k : Option T → Bool := fun x => x.elim (d l) d
      have inv (m : T → T) (e : T) (he : d e = d l) (im : ∀ i, i ≠ e → d (m i) = d i) :
          ∀ x, k (cap T m e x) = k x := by
        rintro (_|i)
        · exact he
        · by_cases hi : i = e
          · subst i
            simpa [cap,k] using he.symm
          · simpa [cap,k,hi] using im i hi
      exact fun i => hc k (inv p l rfl ip) (inv q r same iq) (some i) none
    have left := side A f g a b hf hg ef eg ca (fun i => C (Sum.inl i))
      (fun i hi => by simpa [join,hi] using h1 (Sum.inl i))
      (fun i hi => by simpa [join,hi] using h2 (Sum.inl i))
    have right := side B u v s t hu hv eu ev cb (fun j => C (Sum.inr j))
      (fun j hj => by simpa [join,hj] using h1 (Sum.inr j))
      (fun j hj => by simpa [join,hj] using h2 (Sum.inr j))
    have bridge : C (Sum.inr s) = C (Sum.inl a) := by simpa [join] using h1 (Sum.inl a)
    have allc : ∀ x, C x = C (Sum.inl a) := by
      rintro (i|j)
      · exact left i
      · exact (right j).trans bridge
    exact fun x y => (allc x).trans (allc y).symm
