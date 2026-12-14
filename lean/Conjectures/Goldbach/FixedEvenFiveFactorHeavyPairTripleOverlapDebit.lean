import Mathlib
open Finset
noncomputable section
namespace Heavy
abbrev F := Fin 5
abbrev S := Finset F
def I : S := univ
def s (t : F → ℝ) (D : S) := ∑ i ∈ D, t i
def a (t : F → ℝ) (D : S) := if h : D.Nonempty then t (D.min' h) else 0
def c (t : F → ℝ) (D : S) := if h : D.Nonempty then t (D.max' h) else 0
def b (t : F → ℝ) (D : S) := s t D - a t D - c t D
def y (t : F → ℝ) (D : S) := a t (I \ D)
def good (t : F → ℝ) (D : S) := D.card = 3 ∧ a t D ≤ 15400 ∧ a t D + b t D ≤ 33330 ∧
      c t D ≤ 21550 ∧ 50000 < s t D ∧ s t D ≤ 52000
def ok (t : F → ℝ) (D : S) := 100000 - s t D - 50000 + b t D ≤ y t D
def heavy (t : F → ℝ) := (I.powersetCard 2).filter (fun D => 50000 < s t D)
def three : Finset S := {{0,1,3},{0,2,3},{1,2,3}}
def four : Finset S := insert {0,1,2} three
variable (t : F → ℝ)

lemma enum3 : I.powersetCard 3 = {{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4}} := by decide
lemma enum2 : I.powersetCard 2 = {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}} := by decide

lemma eval012 :
    s t {0,1,2} = t 0+t 1+t 2 ∧ a t {0,1,2} = t 0 ∧ c t {0,1,2} = t 2 ∧
    b t {0,1,2} = t 1 ∧ y t {0,1,2} = t 3 := by
  have hs : s t {0,1,2} = t 0+t 1+t 2 := by simp [s];ring
  have ha : a t {0,1,2} = t 0 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {0,1,2} = t 2 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)

lemma eval013 :
    s t {0,1,3} = t 0+t 1+t 3 ∧ a t {0,1,3} = t 0 ∧ c t {0,1,3} = t 3 ∧
    b t {0,1,3} = t 1 ∧ y t {0,1,3} = t 2 := by
  have hs : s t {0,1,3} = t 0+t 1+t 3 := by simp [s];ring
  have ha : a t {0,1,3} = t 0 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {0,1,3} = t 3 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)

lemma eval014 :
    s t {0,1,4} = t 0+t 1+t 4 ∧ a t {0,1,4} = t 0 ∧ c t {0,1,4} = t 4 ∧
    b t {0,1,4} = t 1 ∧ y t {0,1,4} = t 2 := by
  have hs : s t {0,1,4} = t 0+t 1+t 4 := by simp [s];ring
  have ha : a t {0,1,4} = t 0 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {0,1,4} = t 4 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)

lemma eval023 :
    s t {0,2,3} = t 0+t 2+t 3 ∧ a t {0,2,3} = t 0 ∧ c t {0,2,3} = t 3 ∧
    b t {0,2,3} = t 2 ∧ y t {0,2,3} = t 1 := by
  have hs : s t {0,2,3} = t 0+t 2+t 3 := by simp [s];ring
  have ha : a t {0,2,3} = t 0 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {0,2,3} = t 3 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)

lemma eval024 :
    s t {0,2,4} = t 0+t 2+t 4 ∧ a t {0,2,4} = t 0 ∧ c t {0,2,4} = t 4 ∧
    b t {0,2,4} = t 2 ∧ y t {0,2,4} = t 1 := by
  have hs : s t {0,2,4} = t 0+t 2+t 4 := by simp [s];ring
  have ha : a t {0,2,4} = t 0 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {0,2,4} = t 4 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)

lemma eval034 :
    s t {0,3,4} = t 0+t 3+t 4 ∧ a t {0,3,4} = t 0 ∧ c t {0,3,4} = t 4 ∧
    b t {0,3,4} = t 3 ∧ y t {0,3,4} = t 1 := by
  have hs : s t {0,3,4} = t 0+t 3+t 4 := by simp [s];ring
  have ha : a t {0,3,4} = t 0 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {0,3,4} = t 4 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)

lemma eval123 :
    s t {1,2,3} = t 1+t 2+t 3 ∧ a t {1,2,3} = t 1 ∧ c t {1,2,3} = t 3 ∧
    b t {1,2,3} = t 2 ∧ y t {1,2,3} = t 0 := by
  have hs : s t {1,2,3} = t 1+t 2+t 3 := by simp [s];ring
  have ha : a t {1,2,3} = t 1 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {1,2,3} = t 3 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)

lemma eval124 :
    s t {1,2,4} = t 1+t 2+t 4 ∧ a t {1,2,4} = t 1 ∧ c t {1,2,4} = t 4 ∧
    b t {1,2,4} = t 2 ∧ y t {1,2,4} = t 0 := by
  have hs : s t {1,2,4} = t 1+t 2+t 4 := by simp [s];ring
  have ha : a t {1,2,4} = t 1 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {1,2,4} = t 4 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)

lemma eval134 :
    s t {1,3,4} = t 1+t 3+t 4 ∧ a t {1,3,4} = t 1 ∧ c t {1,3,4} = t 4 ∧
    b t {1,3,4} = t 3 ∧ y t {1,3,4} = t 0 := by
  have hs : s t {1,3,4} = t 1+t 3+t 4 := by simp [s];ring
  have ha : a t {1,3,4} = t 1 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {1,3,4} = t 4 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)

lemma eval234 :
    s t {2,3,4} = t 2+t 3+t 4 ∧ a t {2,3,4} = t 2 ∧ c t {2,3,4} = t 4 ∧
    b t {2,3,4} = t 3 ∧ y t {2,3,4} = t 0 := by
  have hs : s t {2,3,4} = t 2+t 3+t 4 := by simp [s];ring
  have ha : a t {2,3,4} = t 2 := by
    rw [a,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  have hc : c t {2,3,4} = t 4 := by
    rw [c,dite_eq_left (by decide)]
    exact congrArg t (by decide)
  refine ⟨hs,ha,hc,by rw [b,hs,ha,hc];ring,?_⟩
  rw [y,a,dite_eq_left (by decide)]
  exact congrArg t (by decide)
lemma bound2 (hm : Monotone t) (h24 : t 2 + t 4 ≤ 50000) {D : S}
    (hd : D ∈ heavy t) : D = {3,4} := by
  obtain ⟨hD,h⟩ := mem_filter.mp hd
  rw [enum2] at hD
  simp only [mem_insert,mem_singleton] at hD
  rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [s] at h
    linarith [hm (by decide : (0 : Fin 5) ≤ 2), hm (by decide : (1 : Fin 5) ≤ 4)]
  · simp [s] at h
    linarith [hm (by decide : (0 : Fin 5) ≤ 2), hm (by decide : (2 : Fin 5) ≤ 4)]
  · simp [s] at h
    linarith [hm (by decide : (0 : Fin 5) ≤ 2), hm (by decide : (3 : Fin 5) ≤ 4)]
  · simp [s] at h
    linarith [hm (by decide : (0 : Fin 5) ≤ 2), hm (by decide : (4 : Fin 5) ≤ 4)]
  · simp [s] at h
    linarith [hm (by decide : (1 : Fin 5) ≤ 2), hm (by decide : (2 : Fin 5) ≤ 4)]
  · simp [s] at h
    linarith [hm (by decide : (1 : Fin 5) ≤ 2), hm (by decide : (3 : Fin 5) ≤ 4)]
  · simp [s] at h
    linarith [hm (by decide : (1 : Fin 5) ≤ 2), hm (by decide : (4 : Fin 5) ≤ 4)]
  · simp [s] at h
    linarith [hm (by decide : (2 : Fin 5) ≤ 2), hm (by decide : (3 : Fin 5) ≤ 4)]
  · simp [s] at h
    linarith [hm (by decide : (2 : Fin 5) ≤ 2), hm (by decide : (4 : Fin 5) ≤ 4)]
  · simp [s] at h
    rfl
lemma bound3 (hm : Monotone t) (ht : (∑ i, t i) = 100000) {D : S} (h : good t D) :
    D ∈ four ∧ (50000 < t 3 + t 4 → D ∈ three) ∧
    (ok t D ↔ t 2 + t 4 ≤ 50000) := by
  have hd : D ∈ I.powersetCard 3 := mem_powersetCard.mpr ⟨subset_univ _,h.1⟩
  rw [enum3] at hd
  simp only [mem_insert,mem_singleton] at hd
  rw [Fin.sum_univ_five] at ht
  unfold good at h
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval012 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    rw [ok,hs,hb,hy]
    refine ⟨by decide,?_,?_⟩
    · intro h34; exfalso; linarith
    · have hu := hm (by decide : (3 : Fin 5) ≥ 2)
      have hv := hm (by decide : (1:Fin 5) ≤ 2)
      constructor <;> intro hh <;> linarith
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval013 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    rw [ok,hs,hb,hy]
    refine ⟨by decide,?_,?_⟩
    · intro; decide
    · have hu := hm (by decide : (2 : Fin 5) ≥ 2)
      have hv := hm (by decide : (1:Fin 5) ≤ 2)
      constructor <;> intro hh <;> linarith
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval014 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    exfalso;linarith [hm (by decide : (2 : Fin 5) ≤ 4), hm (by decide : (3 : Fin 5) ≤ 4)]
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval023 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    rw [ok,hs,hb,hy]
    refine ⟨by decide,?_,?_⟩
    · intro; decide
    · constructor <;> intro hh <;> linarith
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval024 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    exfalso;linarith [hm (by decide : (1 : Fin 5) ≤ 4), hm (by decide : (3 : Fin 5) ≤ 4)]
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval034 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    exfalso;linarith [hm (by decide : (1 : Fin 5) ≤ 4), hm (by decide : (2 : Fin 5) ≤ 4)]
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval123 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    rw [ok,hs,hb,hy]
    refine ⟨by decide,?_,?_⟩
    · intro; decide
    · constructor <;> intro hh <;> linarith
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval124 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    exfalso;linarith [hm (by decide : (0 : Fin 5) ≤ 4), hm (by decide : (3 : Fin 5) ≤ 4)]
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval134 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    exfalso;linarith [hm (by decide : (0 : Fin 5) ≤ 4), hm (by decide : (2 : Fin 5) ≤ 4)]
  · obtain ⟨hs,ha,hc,hb,hy⟩ := eval234 t
    rw [hs,ha,hc,hb] at h
    obtain ⟨_,_,_,hmax,hlo,hhi⟩ := h
    exfalso;linarith [hm (by decide : (0 : Fin 5) ≤ 4), hm (by decide : (1 : Fin 5) ≤ 4)]

lemma big (hm : Monotone t) (h : 50000 < t 2+t 4) : 2 ≤ (heavy t).card := by
  have h' : 50000 < t 3+t 4 := by linarith [hm (by decide : (2:F) ≤ 3)]
  have ha : ({2,4}:S) ∈ heavy t := mem_filter.mpr ⟨by decide,by simpa [s] using h⟩
  have hb : ({3,4}:S) ∈ heavy t := mem_filter.mpr ⟨by decide,by simpa [s] using h'⟩
  have hs : ({{2,4},{3,4}}:Finset S) ⊆ heavy t := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact ha
    · exact hb
  exact (show 2 = ({{2,4},{3,4}}:Finset S).card by decide).trans_le (card_le_card hs)

lemma classify (hm : Monotone t) (h : t 2+t 4 ≤ 50000) :
    (heavy t).card ≤ 1 ∧ ((heavy t).card = 1 → 50000 < t 3+t 4) := by
  constructor
  · have ha : heavy t ⊆ {{3,4}} := fun _ hx => mem_singleton.mpr (bound2 t hm h hx)
    exact (card_le_card ha).trans_eq (card_singleton _)
  intro hc
  obtain ⟨D,hD⟩ := card_pos.mp (show 0 < (heavy t).card by omega)
  have h' := (mem_filter.mp hD).2
  rw [bound2 t hm h hD] at h'
  simpa [s] using h'

lemma extra (hm : Monotone t) (ht : (∑ i, t i) = 100000) (h34 : 50000 < t 3+t 4)
    (h : good t {1,2,3}) :
    a t {0,1,3} = t 0 ∧ b t {0,1,3} = t 1 ∧ c t {0,1,3} = t 3 ∧
    y t {0,1,3} = t 2 ∧ b t {0,1,3} ≤ 15400 ∧ b t {0,1,3} ≤ y t {0,1,3} ∧
    y t {0,1,3} ≤ min (50000 - a t {0,1,3} - b t {0,1,3})
      (52000 - s t {0,1,3} + a t {0,1,3}) := by
  obtain ⟨hs,ha,hc,hb,hy⟩ := eval013 t
  obtain ⟨hs',ha',_⟩ := eval123 t
  obtain ⟨_,h1,_,_,_,h2⟩ := h
  rw [hs'] at h2
  rw [ha'] at h1
  rw [Fin.sum_univ_five] at ht
  refine ⟨ha,hb,hc,hy,?_,?_,?_⟩
  · rwa [hb]
  · rw [hb,hy]
    exact hm (by decide)
  rw [hy,ha,hb,hs]
  exact le_min (by linarith only [ht,h34]) (by linarith only [h2])

end Heavy

theorem Conjectures.Goldbach.FixedEvenFiveFactorHeavyPairTripleOverlapDebit : (by
  classical
  exact ∀ (t : Fin 5 → ℝ) (M : Finset (Finset (Fin 5))), Monotone t →
    (∀ i, 14964 ≤ t i) → (∑ i, t i) = 100000 →
    let I : Finset (Fin 5) := Finset.univ
    let s := fun D : Finset (Fin 5) => ∑ i ∈ D, t i
    let a := fun D : Finset (Fin 5) => if h : D.Nonempty then t (D.min' h) else 0
    let c := fun D : Finset (Fin 5) => if h : D.Nonempty then t (D.max' h) else 0
    let b := fun D => s D - a D - c D
    let y := fun D => a (I \ D)
    let r := fun D => 100000 - s D
    (∀ D ∈ M, D.card = 3 ∧ a D ≤ 15400 ∧ a D + b D ≤ 33330 ∧
      c D ≤ 21550 ∧ 50000 < s D ∧ s D ≤ 52000) →
    let R := ((I.powersetCard 2).filter (fun D => 50000 < s D)).card
    let B := (M.filter (fun D => r D - 50000 + b D ≤ y D)).card
    let A : Finset (Fin 5) := {0,1,3}
    let E := R = 1 ∧ A ∈ M ∧ {0,2,3} ∈ M ∧ {1,2,3} ∈ M
    min (3/2 * (M.card : ℝ)) (max (6-3*(R : ℝ)) 0) =
        3/2 * ((B : ℝ) - (if E then 1 else 0)) ∧
    (E → a A = t 0 ∧ b A = t 1 ∧ c A = t 3 ∧ y A = t 2 ∧
      b A ≤ 15400 ∧ b A ≤ y A ∧ y A ≤ min (50000 - a A - b A) (52000 - s A + a A))) := by
  classical
  intro t M hm _ ht I s a c b y r h R B A E
  have hD (D : Heavy.S) (hd : D ∈ M) := Heavy.bound3 t hm ht (D:=D) (h D hd)
  by_cases h24 : 50000 < t 2 + t 4
  · have hr : 2 ≤ R := Heavy.big t hm h24
    have hr' : (2:ℝ) ≤ R := by exact_mod_cast hr
    have he : ¬E := fun e => by have := e.1;omega
    have hB : B = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro D hd
      obtain ⟨hd,hp⟩ := mem_filter.mp hd
      exact h24.not_ge ((hD D hd).2.2.mp hp)
    refine ⟨?_,fun e => False.elim (he e)⟩
    rw [ite_eq_right he,hB,max_eq_right (by linarith),min_eq_right (by positivity)]
    norm_num
  have hB : B = M.card := by
    unfold B
    apply congrArg Finset.card
    apply filter_eq_self.mpr
    exact fun D hd => (hD D hd).2.2.mpr (le_of_not_gt h24)
  have hR : R ≤ 1 ∧ (R = 1 → 50000 < t 3+t 4) :=
    Heavy.classify t hm (le_of_not_gt h24)
  refine ⟨?_,fun e => Heavy.extra t hm ht (hR.2 e.1) (h _ e.2.2.2)⟩
  rw [hB]
  rcases Nat.eq_zero_or_pos R with hr|hr
  · have he : ¬E := fun e => by have := e.1;omega
    have hu : M ⊆ Heavy.four := fun D hd => (hD D hd).1
    have h4 : (M.card:ℝ) ≤ 4 := by
      exact_mod_cast (card_le_card hu).trans_eq (show Heavy.four.card = 4 by decide)
    rw [ite_eq_right he,hr,sub_zero]
    apply min_eq_left
    apply le_trans _ (le_max_left _ _)
    push_cast
    linarith only [h4]
  have hr' : R = 1 := by omega
  have hu : M ⊆ Heavy.three := fun D hd => (hD D hd).2.1 (hR.2 hr')
  have h3 : Heavy.three.card = 3 := by decide
  have he : E ↔ M = Heavy.three := by
    constructor
    · intro e
      apply Subset.antisymm hu
      intro D hd
      simp only [Heavy.three,mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact e.2.1
      · exact e.2.2.1
      · exact e.2.2.2
    intro e
    refine ⟨hr',?_,?_,?_⟩ <;> rw [e] <;> simp [A,Heavy.three]
  by_cases e : E
  · rw [ite_eq_left e,hr',he.mp e,h3]; norm_num
  have h2 : (M.card:ℝ) ≤ 2 := by
    have hn : M.card ≤ 2 := by
      by_contra! h'
      exact e (he.mpr (eq_of_subset_of_card_le hu (by omega)))
    exact_mod_cast hn
  rw [ite_eq_right e,hr',sub_zero]
  apply min_eq_left
  apply le_trans _ (le_max_left _ _)
  push_cast
  linarith only [h2]
