import Mathlib

namespace TwoPortProof

variable {X : Type}

def bitInd (b : Bool) : ZMod 2 := if b then 1 else 0

lemma bitInd_eq {a b : Bool} : bitInd a = bitInd b ↔ a = b := by
  cases a <;> cases b <;> simp [bitInd]

lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = Bool.not b := by
  cases a <;> cases b <;> simp_all

abbrev Old (f g : X → X) (c : X → Bool) : Prop :=
  (∀ x, c (f x) = c x) ∧ (∀ x, c (g x) = c x)

abbrev Works (f g : X → X) (p q : Bool → X) (d : Bool) : Prop :=
  ∀ c : (X ⊕ Bool) → Bool,
    Old f g (fun x => c (.inl x)) →
    (∀ t : Bool, c (.inr t) = c (.inl (p t))) →
    (∀ t : Bool, c (.inr t) = c (.inl (q (if d = true then Bool.not t else t)))) →
    ∀ a b, c a = c b

abbrev PortCol (f g : X → X) (p q : Bool → X) (d : Bool) : Prop :=
  ∀ c : X → Bool, Old f g c → c (p false) = c (q d) → ∀ a b, c a = c b

abbrev FourCol (f g : X → X) (p q : Bool → X) : Prop :=
  ∀ c : X → Bool, Old f g c →
    c (p false) = c (p true) → c (p false) = c (q false) →
    c (p false) = c (q true) → ∀ a b, c a = c b

lemma indicator_parity [Fintype X] (h : X → X) (u : Bool → X)
    (hinv : Function.Involutive h) (huinj : Function.Injective u)
    (hfix : ∀ x, h x = x ↔ x = u false ∨ x = u true)
    (c : X → Bool) (hc : ∀ x, c (h x) = c x) :
    (∑ x : X, bitInd (c x)) =
      bitInd (c (u false)) + bitInd (c (u true)) := by
  classical
  let I : X → ZMod 2 := fun x => bitInd (c x)
  let S : Finset X := Finset.univ.filter (fun x => ¬ (h x = x))
  let F : Finset X := Finset.univ.filter (fun x => h x = x)
  have hSsum : (∑ x ∈ S, I x) = 0 := by
    refine Finset.sum_involution (s := S) (f := I) (fun a _ => h a) ?_ ?_ ?_ ?_
    · intro a ha
      have hIa : I (h a) = I a := by simp [I, hc a]
      rw [hIa]
      exact CharTwo.add_self_eq_zero (I a)
    · intro a ha _
      exact (Finset.mem_filter.mp ha).2
    · intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hne : h a ≠ a := (Finset.mem_filter.mp ha).2
      intro hha
      have hh : h (h a) = a := hinv a
      rw [hh] at hha
      exact hne hha.symm
    · intro a _
      exact hinv a
  have hF : F = ({u false, u true} : Finset X) := by
    ext x
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact hfix x
  have hFsum : (∑ x ∈ F, I x) =
      bitInd (c (u false)) + bitInd (c (u true)) := by
    have hne : u false ≠ u true := by
      intro hh
      have hb := huinj hh
      exact absurd hb (by decide)
    rw [hF, Finset.sum_pair hne]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset X)
    (fun x => h x = x) I
  have htotal : (∑ x : X, I x) =
      bitInd (c (u false)) + bitInd (c (u true)) := by
    calc
      (∑ x : X, I x) = (∑ x ∈ F, I x) + (∑ x ∈ S, I x) := hsplit.symm
      _ = (∑ x ∈ F, I x) := by rw [hSsum, add_zero]
      _ = bitInd (c (u false)) + bitInd (c (u true)) := hFsum
  simpa [I] using htotal

lemma old_parity [Fintype X] (f g : X → X) (p q : Bool → X)
    (hf : Function.Involutive f) (hpinj : Function.Injective p)
    (hpf : ∀ x, f x = x ↔ x = p false ∨ x = p true)
    (hg : Function.Involutive g) (hqinj : Function.Injective q)
    (hqg : ∀ x, g x = x ↔ x = q false ∨ x = q true)
    (c : X → Bool) (hcf : ∀ x, c (f x) = c x) (hcg : ∀ x, c (g x) = c x) :
    bitInd (c (p false)) + bitInd (c (p true)) =
      bitInd (c (q false)) + bitInd (c (q true)) := by
  have hp := indicator_parity f p hf hpinj hpf c hcf
  have hq := indicator_parity g q hg hqinj hqg c hcg
  exact hp.symm.trans hq

lemma parity_shift (p q : Bool → X) (d : Bool) (c : X → Bool)
    (hrel : bitInd (c (p false)) + bitInd (c (p true)) =
      bitInd (c (q false)) + bitInd (c (q true)))
    (h : c (p false) = c (q d)) :
    c (p true) = c (q (if d = true then Bool.not true else true)) := by
  have hI : bitInd (c (p false)) = bitInd (c (q d)) := (bitInd_eq).mpr h
  cases d
  · simp only [Bool.false_eq_true, if_false]
    rw [hI] at hrel
    have hcancel : bitInd (c (p true)) = bitInd (c (q true)) := add_left_cancel hrel
    exact (bitInd_eq).mp hcancel
  · simp only [if_true, Bool.not_true]
    rw [hI] at hrel
    have hrel' : bitInd (c (q true)) + bitInd (c (p true)) =
        bitInd (c (q true)) + bitInd (c (q false)) := by
      simpa [add_comm, add_left_comm, add_assoc] using hrel
    have hcancel : bitInd (c (p true)) = bitInd (c (q false)) := add_left_cancel hrel'
    exact (bitInd_eq).mp hcancel

lemma works_iff [Fintype X] (f g : X → X) (p q : Bool → X) (d : Bool)
    (hf : Function.Involutive f) (hpinj : Function.Injective p)
    (hpf : ∀ x, f x = x ↔ x = p false ∨ x = p true)
    (hg : Function.Involutive g) (hqinj : Function.Injective q)
    (hqg : ∀ x, g x = x ↔ x = q false ∨ x = q true) :
    Works f g p q d ↔ PortCol f g p q d := by
  constructor
  · intro hworks c hcold hcpq a b
    let c' : (X ⊕ Bool) → Bool :=
      fun v => match v with
      | Sum.inl x => c x
      | Sum.inr t => c (p t)
    have hc'old : Old f g (fun x => c' (.inl x)) := hcold
    have hcp' : ∀ t : Bool, c' (.inr t) = c' (.inl (p t)) := by
      intro t; rfl
    have hcq' : ∀ t : Bool,
        c' (.inr t) = c' (.inl (q (if d = true then Bool.not t else t))) := by
      intro t
      change c (p t) = c (q (if d = true then Bool.not t else t))
      cases t
      · have hshift : (if d = true then Bool.not false else false) = d := by
          cases d <;> rfl
        rw [hshift]
        exact hcpq
      · have hrel := old_parity f g p q hf hpinj hpf hg hqinj hqg c hcold.1 hcold.2
        exact parity_shift p q d c hrel hcpq
    have hconst := hworks c' hc'old hcp' hcq'
    exact hconst (.inl a) (.inl b)
  · intro hconst c hcold hcp hcq a b
    let cX : X → Bool := fun x => c (.inl x)
    have hOldX : Old f g cX := hcold
    have hEq : cX (p false) = cX (q d) := by
      have h0p := hcp false
      have h0q := hcq false
      have hshift0 : (if d = true then Bool.not false else false) = d := by
        cases d <;> rfl
      rw [hshift0] at h0q
      exact h0p.symm.trans h0q
    have hconstX := hconst cX hOldX hEq
    have hall : ∀ v : (X ⊕ Bool), c v = c (.inl (p false)) := by
      intro v
      cases v with
      | inl x => exact hconstX x (p false)
      | inr t =>
          rw [hcp t]
          exact hconstX (p t) (p false)
    rw [hall a, hall b]

lemma exists_iff_four [Fintype X] (f g : X → X) (p q : Bool → X)
    (hf : Function.Involutive f) (hpinj : Function.Injective p)
    (hpf : ∀ x, f x = x ↔ x = p false ∨ x = p true)
    (hg : Function.Involutive g) (hqinj : Function.Injective q)
    (hqg : ∀ x, g x = x ↔ x = q false ∨ x = q true)
    (hWorksEq : ∀ d : Bool, Works f g p q d ↔ PortCol f g p q d) :
    (∃ d : Bool, Works f g p q d) ↔ FourCol f g p q := by
  classical
  constructor
  · intro hex c hcold hp01 hp0q0 hp0q1
    rcases hex with ⟨d, hwd⟩
    have hpq : c (p false) = c (q d) := by
      cases d
      · exact hp0q0
      · exact hp0q1
    exact (hWorksEq d).mp hwd c hcold hpq
  · intro hfour
    by_contra hno
    have hnot_false : ¬ Works f g p q false := fun h => hno ⟨false, h⟩
    have hnot_true : ¬ Works f g p q true := fun h => hno ⟨true, h⟩
    have hnotP0 : ¬ PortCol f g p q false := fun h => hnot_false ((hWorksEq false).mpr h)
    have hnotP1 : ¬ PortCol f g p q true := fun h => hnot_true ((hWorksEq true).mpr h)
    have hex0 : ∃ c : X → Bool, Old f g c ∧ c (p false) = c (q false) ∧
        ∃ a b, c a ≠ c b := by
      by_contra hne
      apply hnotP0
      intro c hcold hcpq a b
      by_contra hab
      exact hne ⟨c, hcold, hcpq, a, b, hab⟩
    have hex1 : ∃ c : X → Bool, Old f g c ∧ c (p false) = c (q true) ∧
        ∃ a b, c a ≠ c b := by
      by_contra hne
      apply hnotP1
      intro c hcold hcpq a b
      by_contra hab
      exact hne ⟨c, hcold, hcpq, a, b, hab⟩
    rcases hex0 with ⟨c0, hc0old, hc0eq0, hc0nc⟩
    rcases hex1 with ⟨c1, hc1old, hc1eq1, hc1nc⟩
    have hc0p1q1 : c0 (p true) = c0 (q true) := by
      have hrel := old_parity f g p q hf hpinj hpf hg hqinj hqg c0 hc0old.1 hc0old.2
      have hpar := parity_shift p q false c0 hrel hc0eq0
      simpa using hpar
    have hc1p1q0 : c1 (p true) = c1 (q false) := by
      have hrel := old_parity f g p q hf hpinj hpf hg hqinj hqg c1 hc1old.1 hc1old.2
      have hpar := parity_shift p q true c1 hrel hc1eq1
      simpa using hpar
    have hc0_ne : c0 (p true) ≠ c0 (p false) := by
      intro heq
      have hconst : ∀ a b : X, c0 a = c0 b :=
        hfour c0 hc0old heq.symm hc0eq0 (heq.symm.trans hc0p1q1)
      rcases hc0nc with ⟨a, b, hab⟩
      exact hab (hconst a b)
    have hc1_ne : c1 (p false) ≠ c1 (p true) := by
      intro heq
      have hconst : ∀ a b : X, c1 a = c1 b :=
        hfour c1 hc1old heq (heq.trans hc1p1q0) hc1eq1
      rcases hc1nc with ⟨a, b, hab⟩
      exact hab (hconst a b)
    have hc0p1_not : c0 (p true) = Bool.not (c0 (p false)) :=
      bool_eq_not_of_ne hc0_ne
    have hc0q1_not : c0 (q true) = Bool.not (c0 (p false)) := by
      rw [← hc0p1q1]
      exact hc0p1_not
    have hc1p1_not : c1 (p true) = Bool.not (c1 (p false)) :=
      bool_eq_not_of_ne hc1_ne.symm
    have hc1q0_not : c1 (q false) = Bool.not (c1 (p false)) := by
      rw [← hc1p1q0]
      exact hc1p1_not
    let B : Bool := c0 (p false)
    let B1 : Bool := c1 (p false)
    let c1' : X → Bool := fun x => if B = B1 then c1 x else Bool.not (c1 x)
    have hc1'old : Old f g c1' := by
      constructor
      · intro x
        by_cases hb : B = B1
        · simp [c1', hb, hc1old.1 x]
        · simp [c1', hb, hc1old.1 x]
      · intro x
        by_cases hb : B = B1
        · simp [c1', hb, hc1old.2 x]
        · simp [c1', hb, hc1old.2 x]
    have hc1'p0 : c1' (p false) = B := by
      unfold c1'
      split_ifs with hb
      · exact hb.symm
      · have hB : B = Bool.not B1 := bool_eq_not_of_ne hb
        exact hB.symm
    have hc1'p1 : c1' (p true) = Bool.not B := by
      unfold c1'
      split_ifs with hb
      · change c1 (p true) = Bool.not B
        rw [hc1p1_not, hb]
      · change Bool.not (c1 (p true)) = Bool.not B
        rw [hc1p1_not]
        have hB : B = Bool.not B1 := bool_eq_not_of_ne hb
        rw [hB]
    have hc1'q0 : c1' (q false) = Bool.not B := by
      unfold c1'
      split_ifs with hb
      · change c1 (q false) = Bool.not B
        rw [hc1q0_not, hb]
      · change Bool.not (c1 (q false)) = Bool.not B
        rw [hc1q0_not]
        have hB : B = Bool.not B1 := bool_eq_not_of_ne hb
        rw [hB]
    have hc1'q1 : c1' (q true) = B := by
      unfold c1'
      split_ifs with hb
      · change c1 (q true) = B
        have hq1 : c1 (q true) = B1 := hc1eq1.symm
        rw [hq1, hb]
      · change Bool.not (c1 (q true)) = B
        have hq1 : c1 (q true) = B1 := hc1eq1.symm
        rw [hq1]
        have hB : B = Bool.not B1 := bool_eq_not_of_ne hb
        rw [hB]
    have hc0p0B : c0 (p false) = B := rfl
    have hc0p1B : c0 (p true) = Bool.not B := by
      simpa [B] using hc0p1_not
    have hc0q0B : c0 (q false) = B := by
      rw [← hc0eq0]
    have hc0q1B : c0 (q true) = Bool.not B := by
      simpa [B] using hc0q1_not
    let cand : X → Bool := fun x => c0 x && c1' x
    have hcandold : Old f g cand := by
      constructor
      · intro x; simp [cand, hc0old.1 x, hc1'old.1 x]
      · intro x; simp [cand, hc0old.2 x, hc1'old.2 x]
    have hpar := old_parity f g p q hf hpinj hpf hg hqinj hqg cand hcandold.1 hcandold.2
    have hleft : bitInd (cand (p false)) + bitInd (cand (p true)) = 1 := by
      cases hB : B <;> simp [hB, cand, bitInd, hc0p0B, hc0p1B, hc1'p0, hc1'p1]
    have hright : bitInd (cand (q false)) + bitInd (cand (q true)) = 0 := by
      cases hB : B <;> simp [hB, cand, bitInd, hc0q0B, hc0q1B, hc1'q0, hc1'q1]
    rw [hleft, hright] at hpar
    exact absurd hpar (by decide)

end TwoPortProof

theorem Conjectures.PerfectFactorsSixtyFour.TwoPortColorTest : (
by
    classical
    exact ∀ (X : Type) [Fintype X] (f g : X → X) (p q : Bool → X),
      let valid := fun (h : X → X) (u : Bool → X) =>
        Function.Involutive h ∧ Function.Injective u ∧
        (∀ x : X, h x = x ↔ (x = u false ∨ x = u true))
      let old := fun c : X → Bool =>
        (∀ x : X, c (f x) = c x) ∧ (∀ x : X, c (g x) = c x)
      let works := fun d : Bool =>
        ∀ c : (X ⊕ Bool) → Bool,
          old (fun x : X => c (.inl x)) →
          (∀ t : Bool, c (.inr t) = c (.inl (p t))) →
          (∀ t : Bool, c (.inr t) = c (.inl (q (if d = true then Bool.not t else t)))) →
          ∀ a b, c a = c b
      valid f p → valid g q →
        (∀ d : Bool, (works d ↔
          (∀ c : X → Bool, old c → c (p false) = c (q d) → ∀ a b, c a = c b))) ∧
        ((∃ d : Bool, works d) ↔
          (∀ c : X → Bool, old c →
            c (p false) = c (p true) → c (p false) = c (q false) →
            c (p false) = c (q true) → ∀ a b, c a = c b))
) := by
  classical
  intro X _ f g p q
  dsimp only
  intro hf hg
  have hpinj : Function.Injective p := hf.2.1
  have hqinj : Function.Injective q := hg.2.1
  have hWorksEq : ∀ d : Bool,
      TwoPortProof.Works f g p q d ↔ TwoPortProof.PortCol f g p q d := by
    intro d
    exact TwoPortProof.works_iff f g p q d hf.1 hpinj hf.2.2 hg.1 hqinj hg.2.2
  constructor
  · intro d
    exact TwoPortProof.works_iff f g p q d hf.1 hpinj hf.2.2 hg.1 hqinj hg.2.2
  · exact TwoPortProof.exists_iff_four f g p q hf.1 hpinj hf.2.2 hg.1 hqinj hg.2.2 hWorksEq
