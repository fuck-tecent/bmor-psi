import Mathlib

namespace GbcMatch
noncomputable section
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
def wt (r : ℝ) (s : Finset V) : ℝ :=
  r ^ s.card * (1 - r) ^ (Fintype.card V - s.card)
def P (r : ℝ) (f : Finset V → Prop) : ℝ :=
  ∑ s : Finset V with f s, wt r s

variable {r : ℝ}
lemma pos (hr : 0 ≤ r) (hr' : r < 1) (f : Finset V → Prop) : 0 ≤ P r f := by
  have := sub_pos.mpr hr'
  exact sum_nonneg fun s _ => by unfold wt; positivity

lemma mono (hr : 0 ≤ r) (hr' : r < 1) {f g : Finset V → Prop}
    (h : ∀ s, f s → g s) : P r f ≤ P r g := by
  have := sub_pos.mpr hr'
  exact sum_le_sum_of_subset_of_nonneg
    (by intro s hs; simp only [mem_filter] at *; exact ⟨hs.1,h s hs.2⟩) fun s _ _ => by unfold wt; positivity

lemma splitP (r : ℝ) (f g : Finset V → Prop) :
    P r (fun s => f s ∧ g s) + P r (fun s => f s ∧ ¬g s) = P r f := by
  simp only [P, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hf : f s <;> by_cases hg : g s <;> simp [hf, hg]

lemma force (r : ℝ) (f : Finset V → Prop) (x : V) :
    P r (fun s => f s ∧ x ∈ s) = r * P r (fun s => f (insert x s)) := by
  have h := splitP r (fun s => f (insert x s)) (fun s => x ∈ s)
  have he : (fun s : Finset V => f (insert x s) ∧ x ∈ s) = (fun s => f s ∧ x ∈ s) := by
    funext s
    by_cases hx : x ∈ s <;> simp [hx]
  rw [he] at h
  have haux : r * P r (fun s => f (insert x s) ∧ x ∉ s) =
      (1-r) * P r (fun s => f s ∧ x ∈ s) := by
    unfold P
    rw [mul_sum, mul_sum]
    refine sum_bij' (fun s _ => insert x s) (fun s _ => s.erase x) ?_ ?_ ?_ ?_ ?_
    all_goals intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
    · exact ⟨hs.1, mem_insert_self ..⟩
    · obtain ⟨hf,hx⟩ := hs
      exact ⟨by rwa [insert_erase hx], by simp⟩
    · exact erase_insert hs.2
    · exact insert_erase hs.2
    · have hc := card_insert_of_notMem hs.2
      have hle := card_le_univ (insert x s)
      rw [hc] at hle
      unfold wt
      rw [hc, show Fintype.card V - s.card = Fintype.card V - (s.card+1) + 1 by omega,
        pow_succ, pow_succ]
      ring
  linear_combination r * h - haux

def ok (G : Finset (Finset V)) (s : Finset V) : Prop := ∀ e ∈ G, ¬e ⊆ s

lemma down {G : Finset (Finset V)} {s t : Finset V} (h : s ⊆ t) (ht : ok G t) :
    ok G s := fun e he hs => ht e he (hs.trans h)

lemma upper (hr : 0 ≤ r) (hr' : r < 1) (G : Finset (Finset V)) (T : Finset V) (x : V)
    (hx : x ∉ T) :
    P r (fun s => (ok G s ∧ T ⊆ s) ∧ x ∈ s) ≤ r * P r (fun s => ok G s ∧ T ⊆ s) := by
  rw [force]
  apply mul_le_mul_of_nonneg_left _ hr
  apply mono hr hr'
  intro s hs
  exact ⟨down (subset_insert ..) hs.1, fun a ha =>
    (mem_insert.mp (hs.2 ha)).resolve_left (by rintro rfl; contradiction)⟩

def flag (F : Finset (Finset V)) (x : V) : ℕ := if ∃ e ∈ F, x ∈ e then 1 else 0

def good (F : Finset (Finset V)) : Prop :=
  (∀ e ∈ F, e.card = 2) ∧ (∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint a b)

lemma other {e : Finset V} {x : V} (he : e.card = 2) (hx : x ∈ e) :
    ∃ z, x ≠ z ∧ e = {x,z} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,pair_comm ..⟩

lemma lower (hr : 0 ≤ r) (hr' : r < 1) (F G : Finset (Finset V))
    (hF : good F) (T : Finset V) (x : V)
    (hx : x ∉ T) (hg : ∀ e ∈ G, x ∉ e)
    (ht : ∀ z ∈ T, ({x,z} : Finset V) ∉ F) :
    r * P r (fun s => ok (F ∪ G) s ∧ T ⊆ s) ≤
    (1+r) ^ flag F x * P r (fun s => (ok (F ∪ G) s ∧ T ⊆ s) ∧ x ∈ s) := by
  let f := fun s => ok (F ∪ G) s ∧ T ⊆ s
  have hins (s : Finset V) (hs : f s) (h : ∀ e ∈ F, x ∈ e → ¬e ⊆ insert x s) :
      f (insert x s) := by
    refine ⟨?_, hs.2.trans (subset_insert ..)⟩
    intro e he he'
    by_cases hx' : x ∈ e
    · exact h e ((mem_union.mp he).resolve_right fun h' => hg e h' hx') hx' he'
    · apply hs.1 e he
      intro a ha
      exact (mem_insert.mp (he' ha)).resolve_left (by rintro rfl; contradiction)
  unfold flag
  split
  next h =>
    obtain ⟨e,he,hxe⟩ := h
    obtain ⟨z,hxz,rfl⟩ := other (hF.1 e he) hxe
    have hz : z ∉ T := fun hz => ht z hz he
    let X := P r (fun s => f s ∧ x ∈ s)
    let Z := P r (fun s => f s ∧ z ∈ s)
    have h1 : r * (P r f - Z) ≤ X := by
      have hsplit := splitP r f (fun s => z ∈ s)
      unfold X Z
      rw [sub_eq_of_eq_add' hsplit.symm, force]
      apply mul_le_mul_of_nonneg_left _ hr
      apply mono hr hr'
      intro s hs
      apply hins s hs.1
      intro a ha hxa ha'
      have haeq : a = {x,z} := by
        by_contra hn
        exact disjoint_left.mp (hF.2 a ha _ he hn) hxa hxe
      subst a
      exact hs.2 ((mem_insert.mp (ha' (by simp : z ∈ ({x,z} : Finset V)))).resolve_left hxz.symm)
    have h2 : Z ≤ r * (P r f - X) := by
      have hsplit := splitP r f (fun s => x ∈ s)
      unfold X Z
      rw [sub_eq_of_eq_add' hsplit.symm, force]
      apply mul_le_mul_of_nonneg_left _ hr
      apply mono hr hr'
      intro s hs
      refine ⟨⟨down (subset_insert ..) hs.1, fun a ha =>
        (mem_insert.mp (hs.2 ha)).resolve_left (by rintro rfl; contradiction)⟩, ?_⟩
      intro hxs
      apply hs.1 {x,z} (mem_union.mpr (.inl he))
      exact insert_subset_iff.mpr ⟨mem_insert_of_mem hxs, singleton_subset_iff.mpr (mem_insert_self ..)⟩
    rw [pow_one]
    change r * P r f ≤ (1+r) * X
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hr')
    linear_combination h1 + r * h2
  next h =>
    rw [pow_zero, one_mul, force]
    exact mul_le_mul_of_nonneg_left (mono hr hr' fun s hs =>
      hins s hs fun e he hxe => (h ⟨e,he,hxe⟩).elim) hr

def q (r : ℝ) := 1 + r ^ 3 * (1-r) / (1-r^2)^2

lemma qge (hr : 0 ≤ r) (hr' : r < 1) : 1 ≤ q r := by
  have := sub_pos.mpr hr'
  unfold q
  exact le_add_of_nonneg_right (by positivity)

lemma coef (hr : 0 ≤ r) (hr' : r < 1) (d : ℕ) (hd : d ≤ 2) :
    (1+r)^d * (1 - (1-r^2) * q r ^ d) ≤ r^2 := by
  have hu : 0 < 1 - r^2 := by nlinarith
  have h : (1+r)*(1 - (1-r^2)*q r) = r^2 := by
    unfold q
    field_simp
    ring
  interval_cases d
  · simp
  · simpa using h.le
  · calc
      _ ≤ (1+r)^2 * (1 - (1-r^2) * (2 * q r - 1)) := by
          gcongr
          nlinarith [sq_nonneg (q r - 1)]
      _ = r^2 - r^4 := by linear_combination 2 * (1+r) * h
      _ ≤ r^2 := sub_le_self _ (by positivity)

lemma step (hr : 0 ≤ r) (hr' : r < 1) (F G : Finset (Finset V))
    (hF : good F) (x y : V) (hxy : x ≠ y)
    (hg : ∀ e ∈ G, Disjoint ({x,y} : Finset V) e)
    (hf : ({x,y} : Finset V) ∉ F) :
    (1-r^2) * P r (ok (F ∪ G)) ≤ P r (ok (F ∪ insert {x,y} G)) ∧
    P r (ok (F ∪ insert {x,y} G)) ≤
      ((1-r^2) * q r ^ (flag F x + flag F y)) * P r (ok (F ∪ G)) := by
  have hx := fun e he => disjoint_left.mp (hg e he) (show x ∈ ({x,y} : Finset V) by simp)
  have hy := fun e he => disjoint_left.mp (hg e he) (show y ∈ ({x,y} : Finset V) by simp)
  have h₁ := upper hr hr' (F ∪ G) ∅ x (by simp)
  have h₂ := upper hr hr' (F ∪ G) {x} y (by simp [hxy.symm])
  have h₃ := lower hr hr' F G hF ∅ x (by simp) hx (by simp)
  have h₄ := lower hr hr' F G hF {x} y (by simp [hxy.symm]) hy
    (by simpa [pair_comm y x] using hf)
  simp only [empty_subset, and_true, singleton_subset_iff, and_assoc] at h₁ h₂ h₃ h₄
  let d := flag F x + flag F y
  let A := P r (ok (F ∪ G))
  let B := P r (fun s => ok (F ∪ G) s ∧ x ∈ s ∧ y ∈ s)
  have hu : B ≤ r^2 * A := by
    unfold A B
    linear_combination h₂ + r * h₁
  have hl : r^2 * A ≤ (1+r)^d * B := by
    unfold A B d
    rw [pow_add]
    linear_combination r * h₃ + (1+r)^(flag F x) * h₄
  have he : P r (ok (F ∪ insert {x,y} G)) = A - B := by
    have he' : ok (F ∪ insert ({x,y} : Finset V) G) =
        (fun s => ok (F ∪ G) s ∧ ¬(x ∈ s ∧ y ∈ s)) := by
      funext s
      simp only [ok, mem_union, mem_insert, or_imp, forall_and, forall_eq,
        insert_subset_iff, singleton_subset_iff]
      apply propext
      tauto
    rw [he']
    exact (sub_eq_of_eq_add' (splitP r (ok (F ∪ G)) (fun s => x ∈ s ∧ y ∈ s)).symm).symm
  rw [he]
  constructor
  · change (1-r^2) * A ≤ A - B
    linarith
  · change A - B ≤ (1-r^2) * q r ^ d * A
    have hd : d ≤ 2 := by unfold d flag; split_ifs <;> decide
    have hp : 0 ≤ A := pos hr hr' _
    apply le_of_mul_le_mul_left _ (show 0 < (1+r)^d by positivity)
    linear_combination A * coef hr hr' d hd + hl

def deg (F G : Finset (Finset V)) :=
  ((F ×ˢ G).filter (fun p => ¬ Disjoint p.1 p.2)).card

lemma degstep (F G : Finset (Finset V)) (hF : good F) (x y : V) (hxy : x ≠ y)
    (hg : ({x,y} : Finset V) ∉ G) (hf : ({x,y} : Finset V) ∉ F) :
    deg F G + (flag F x + flag F y) ≤ deg F (insert {x,y} G) := by
  let t : Finset V := {x,y}
  let U := (F ×ˢ G).filter (fun p => ¬ Disjoint p.1 p.2)
  let W := (F ×ˢ ({t} : Finset (Finset V))).filter (fun p => ¬ Disjoint p.1 p.2)
  have hu : Disjoint U W := by
    apply disjoint_left.mpr
    intro p hp hq
    have h₁ := (mem_product.mp (mem_filter.mp hp).1).2
    have h₂ := mem_singleton.mp (mem_product.mp (mem_filter.mp hq).1).2
    rw [h₂] at h₁
    exact hg h₁
  have he : deg F (insert {x,y} G) = U.card + W.card := by
    rw [← card_union_of_disjoint hu]
    unfold deg
    congr 1
    ext p
    simp only [mem_filter, mem_product, mem_insert, U, W, t, mem_union, mem_singleton]
    tauto
  have hm (e : Finset V) (he : e ∈ F) (hz : x ∈ e ∨ y ∈ e) : (e,t) ∈ W := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_singleton_self _⟩, not_disjoint_iff.mpr ?_⟩
    rcases hz with h | h
    · exact ⟨x,h,by simp [t]⟩
    · exact ⟨y,h,by simp [t]⟩
  rw [he]
  apply Nat.add_le_add_left
  unfold flag
  split_ifs with hx hy hy
  · obtain ⟨a,ha,hxa⟩ := hx
    obtain ⟨b,hb,hyb⟩ := hy
    refine one_lt_card.mpr ⟨_,hm a ha (.inl hxa),_,hm b hb (.inr hyb),?_⟩
    intro hab
    have hab' : a = b := congrArg Prod.fst hab
    subst b
    have hta : ({x,y} : Finset V) = a :=
      eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hxa,singleton_subset_iff.mpr hyb⟩) (by rw [hF.1 a ha]; simp [hxy])
    exact hf (hta.symm ▸ ha)
  · obtain ⟨a,ha,hxa⟩ := hx
    exact one_le_card.mpr ⟨_,hm a ha (.inl hxa)⟩
  · obtain ⟨b,hb,hyb⟩ := hy
    exact one_le_card.mpr ⟨_,hm b hb (.inr hyb)⟩
  · exact Nat.zero_le _

set_option maxHeartbeats 600000 in
lemma many (hr : 0 ≤ r) (hr' : r < 1) (F G : Finset (Finset V))
    (hF : good F) (hG : good G) (hd : Disjoint F G) :
    P r (ok F) * (1-r^2)^G.card ≤ P r (ok (F ∪ G)) ∧
    P r (ok (F ∪ G)) ≤ P r (ok F) * (1-r^2)^G.card * q r ^ deg F G := by
  have ha : 0 < 1-r^2 := by nlinarith
  have hq := qge hr hr'
  have hp := pos hr hr' (ok F)
  induction G using Finset.induction_on with
  | empty => simp [deg]
  | @insert e G he ih =>
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (hG.1 e (mem_insert_self ..))
    have sub : G ⊆ insert ({x,y} : Finset V) G := subset_insert ..
    have hgg : good G := ⟨fun a h => hG.1 a (sub h), fun a h b k => hG.2 a (sub h) b (sub k)⟩
    have hf : ({x,y} : Finset V) ∉ F := fun h => disjoint_left.mp hd h (mem_insert_self ..)
    obtain ⟨ha1,ha2⟩ := ih hgg (Disjoint.mono_right sub hd)
    obtain ⟨hs1,hs2⟩ := step hr hr' F G hF x y hxy
      (fun a h => hG.2 _ (mem_insert_self ..) _ (sub h) (by rintro rfl; contradiction)) hf
    rw [card_insert_of_notMem he, pow_succ]
    constructor
    · refine le_trans ?_ hs1
      rw [← mul_assoc, mul_comm _ (1-r^2)]
      exact mul_le_mul_of_nonneg_left ha1 ha.le
    · refine hs2.trans ?_
      have hq0 : 0 ≤ q r := zero_le_one.trans hq
      refine (mul_le_mul_of_nonneg_left ha2 (by positivity)).trans ?_
      calc
        _ = P r (ok F) * ((1-r^2)^G.card * (1-r^2)) *
              q r ^ (deg F G + (flag F x + flag F y)) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hq (degstep F G hF x y hxy he hf)) (by positivity)

lemma single (hr : 0 ≤ r) (hr' : r < 1) (G : Finset (Finset V)) (hG : good G) :
    P r (ok G) = (1-r^2)^G.card := by
  have he : P r (ok (∅ : Finset (Finset V))) = 1 := by
    simpa [P, ok, wt, powerset_univ, show r + (1-r) = 1 by ring] using
      sum_pow_mul_eq_add_pow r (1-r) (univ : Finset V)
  have h := many hr hr' ∅ G (by simp [good]) hG (by simp)
  simp only [he, empty_union, one_mul, show deg ∅ G = 0 by simp [deg], pow_zero, mul_one] at h
  exact le_antisymm h.2 h.1

end
end GbcMatch

open GbcMatch Finset in
set_option maxHeartbeats 600000 in
theorem gbMatch : (letI := Classical.propDecidable;
let poisPMF : ℝ → ℕ → ℝ := fun μ k =>
  Real.exp (-μ) * μ ^ k / (Nat.factorial k : ℝ)
let poisProb : ℝ → Set ℕ → ℝ := fun μ A =>
  tsum (fun k : ℕ => if k ∈ A then poisPMF μ k else 0)
(∀ (V : Type) [Fintype V] [DecidableEq V] (E₁ E₂ : Finset (Finset V)) (ρ : ℝ),
  0 ≤ ρ → ρ < 1 →
  (∀ e ∈ E₁, e.card = 2) →
  (∀ e ∈ E₂, e.card = 2) →
  (∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁, e₁ ≠ e₂ → Disjoint e₁ e₂) →
  (∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, e₁ ≠ e₂ → Disjoint e₁ e₂) →
  Disjoint E₁ E₂ →
  let wt : Finset V → ℝ := fun S => ρ ^ S.card * (1 - ρ) ^ (Fintype.card V - S.card)
  let I₁ : Finset V → ℝ := fun S => if ∀ e ∈ E₁, ¬ (e ⊆ S) then 1 else 0
  let I₂ : Finset V → ℝ := fun S => if ∀ e ∈ E₂, ¬ (e ⊆ S) then 1 else 0
  let D₁₂ : ℕ := ((E₁ ×ˢ E₂).filter (fun p => ¬ Disjoint p.1 p.2)).card
  (Finset.univ : Finset (Finset V)).sum (fun S => wt S * I₁ S) = (1 - ρ ^ 2) ^ E₁.card ∧
  (Finset.univ : Finset (Finset V)).sum (fun S => wt S * I₂ S) = (1 - ρ ^ 2) ^ E₂.card ∧
  1 ≤ ((Finset.univ : Finset (Finset V)).sum (fun S => wt S * I₁ S * I₂ S)) /
      ((1 - ρ ^ 2) ^ (E₁.card + E₂.card)) ∧
  ((Finset.univ : Finset (Finset V)).sum (fun S => wt S * I₁ S * I₂ S)) /
      ((1 - ρ ^ 2) ^ (E₁.card + E₂.card)) ≤
    (1 + ρ ^ 3 * (1 - ρ) / (1 - ρ ^ 2) ^ 2) ^ D₁₂)) := by
  classical
  intro pm prob V iV dV F G r hr hr' hF hG hff hgg hd w I J D
  have one (H : Finset (Finset V)) (h : good H) :
      (∑ s, w s * (if ok H s then (1 : ℝ) else 0)) = (1-r^2)^H.card := by
    rw [← single hr hr' H h, P, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    change wt r s * (if ok H s then (1 : ℝ) else 0) = _
    by_cases hs : ok H s <;> simp [hs]
  have h1 : good F := ⟨hF,hff⟩
  have h2 : good G := ⟨hG,hgg⟩
  refine ⟨one F h1, one G h2, ?_⟩
  have hi : (∑ s, w s * I s * J s) = P r (ok (F ∪ G)) := by
    rw [P, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    have hs : ok (F ∪ G) s ↔ ok F s ∧ ok G s := by simp [ok, or_imp, forall_and]
    change wt r s * (if ok F s then (1 : ℝ) else 0) * (if ok G s then (1 : ℝ) else 0) = _
    rw [if_congr hs rfl rfl]
    by_cases hf : ok F s <;> by_cases hg : ok G s <;> simp [hf, hg]
  have h := many hr hr' F G h1 h2 hd
  rw [single hr hr' F h1, ← pow_add] at h
  have ha : 0 < 1-r^2 := by nlinarith
  rw [hi, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), one_mul, mul_comm (_ ^ D)]
  have hD : D = deg F G := by
    unfold D deg
    congr 2
  rw [hD]
  exact h


namespace GBSolveStein
open Finset

theorem pmf_sum (μ : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-μ) * μ ^ k / (Nat.factorial k : ℝ)) 1 := by
  have h : HasSum (fun k : ℕ => μ ^ k / (Nat.factorial k : ℝ)) (Real.exp μ) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) μ)
  have he : Real.exp (-μ) * Real.exp μ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simpa only [← mul_div_assoc, he] using h.mul_left (Real.exp (-μ))

theorem coef (μ : ℝ) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hs : HasSum q 1)
    (hr : ∀ n : ℕ, ((n+1 : ℕ) : ℝ) * q (n+1) = μ * q n) (k : ℕ) :
    (k:ℝ) * q 0 ≤ (k:ℝ) * q k + (k - μ) * (∑ n ∈ range k, q n) ∧
    (k:ℝ) - μ ≤ (k:ℝ) * q k + (k - μ) * (∑ n ∈ range k, q n) := by
  constructor
  · induction k with
    | zero => simp
    | succ k ih =>
      have h0 : q 0 ≤ ∑ n ∈ range (k+1), q n :=
        single_le_sum (fun i _ => (hq i).le) (mem_range.mpr (Nat.succ_pos k))
      rw [sum_range_succ] at h0
      rw [hr, sum_range_succ, Nat.cast_succ]
      linarith only [ih, h0]
  · have hk : HasSum (fun i => q (i + k)) (1 - ∑ n ∈ range k, q n) := by
      rw [hasSum_nat_add_iff, sub_add_cancel]
      exact hs
    have hk' : HasSum (fun i => q (i + (k+1))) (1 - ∑ n ∈ range (k+1), q n) := by
      rw [hasSum_nat_add_iff, sub_add_cancel]
      exact hs
    have hle : (k:ℝ) * (1 - ∑ n ∈ range (k+1), q n) ≤
        μ * (1 - ∑ n ∈ range k, q n) := by
      apply hasSum_le _ (hk'.mul_left (k:ℝ)) (hk.mul_left μ)
      intro i
      rw [← hr, ← Nat.add_assoc]
      apply mul_le_mul_of_nonneg_right _ (hq _).le
      exact_mod_cast (show k ≤ i+k+1 by omega)
    rw [sum_range_succ] at hle
    linarith only [hle]

set_option maxHeartbeats 800000 in
theorem lower (μ : ℝ) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hs : HasSum q 1)
    (hr : ∀ n : ℕ, ((n+1 : ℕ) : ℝ) * q (n+1) = μ * q n)
    (z : ℕ → ℝ) (hz : ∀ n, 0 ≤ z n) (P : ℝ) (hP : HasSum (fun n => q n * z n) P)
    (g : ℕ → ℝ) (hg : ∀ n : ℕ, n * g n - μ * g (n+1) = z n - P)
    (k : ℕ) (hk : 1 ≤ k) :
    q 0 * z k ≤ μ * (g (k+1) - g k) + z k := by
  have he : (k:ℝ) * q k * g k =
      (∑ i ∈ range k, q i) * P - ∑ i ∈ range k, q i * z i := by
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hr, sum_range_succ, sum_range_succ]
      linear_combination ih - q k * hg k
  let F := ∑ i ∈ range k, q i
  let H := ∑ i ∈ range k, q i * z i
  let D := k * q k + (k - μ) * F
  have hH : 0 ≤ H := sum_nonneg fun i _ => mul_nonneg (hq i).le (hz i)
  have hR : q k * z k ≤ P - H := by
    have h := hP.summable.sum_le_tsum (range (k+1)) (fun i _ => mul_nonneg (hq i).le (hz i))
    rw [hP.tsum_eq, sum_range_succ] at h
    exact le_sub_iff_add_le'.mpr h
  obtain ⟨h1,h2⟩ := coef μ q hq hs hr k
  have hpos : 0 < k * q k := mul_pos (by exact_mod_cast hk : (0:ℝ) < k) (hq k)
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = (k * q 0) * (q k * z k) := by ring
    _ ≤ D * (P - H) := mul_le_mul h1 hR (mul_nonneg (hq k).le (hz k))
      ((mul_nonneg (Nat.cast_nonneg k) (hq 0).le).trans h1)
    _ ≤ D * (P - H) + (D - (k - μ)) * H :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h2) hH)
    _ = _ := by
      unfold D H F
      linear_combination -(k - μ) * he + (k * q k) * hg k

end GBSolveStein

set_option maxHeartbeats 800000 in
theorem gbStein : (letI := Classical.propDecidable;
let poisPMF : ℝ → ℕ → ℝ := fun μ k =>
  Real.exp (-μ) * μ ^ k / (Nat.factorial k : ℝ)
let poisProb : ℝ → Set ℕ → ℝ := fun μ A =>
  tsum (fun k : ℕ => if k ∈ A then poisPMF μ k else 0)
(∀ (μ : ℝ), 0 < μ → ∀ (A : Set ℕ),
  (∃! g : ℕ → ℝ,
    g 0 = 0 ∧
    ∀ k : ℕ, (k : ℝ) * g k - μ * g (k + 1) = (if k ∈ A then (1 : ℝ) else 0) - poisProb μ A) ∧
  (∀ g : ℕ → ℝ,
    g 0 = 0 →
    (∀ k : ℕ, (k : ℝ) * g k - μ * g (k + 1) = (if k ∈ A then (1 : ℝ) else 0) - poisProb μ A) →
    ∀ k : ℕ, 1 ≤ k →
      |g (k + 1) - g k| ≤ (1 - Real.exp (-μ)) / μ ∧
      (1 - Real.exp (-μ)) / μ ≤ min 1 μ⁻¹))) := by
  classical
  intro pmf prob μ hμ A
  let q := pmf μ
  let z := fun k : ℕ => if k ∈ A then (1:ℝ) else 0
  let P := prob μ A
  have hq (n : ℕ) : 0 < q n := by
    unfold q pmf
    positivity
  have hs : HasSum q 1 := GBSolveStein.pmf_sum μ
  have hr (n : ℕ) : ((n+1 : ℕ) : ℝ) * q (n+1) = μ * q n := by
    unfold q pmf
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  have hz (n : ℕ) : 0 ≤ z n := by unfold z; split <;> norm_num
  have hz' (n : ℕ) : 0 ≤ 1 - z n := by unfold z; split <;> norm_num
  have hp : HasSum (fun n => q n * z n) P := by
    have ht : Summable (fun n => q n * z n) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (hq n).le (hz n))
        (fun n => mul_le_of_le_one_right (hq n).le (sub_nonneg.mp (hz' n))) hs.summable
    simpa only [z, mul_ite, mul_one, mul_zero, q, P, prob] using ht.hasSum
  constructor
  · let g : ℕ → ℝ := Nat.rec 0 (fun n x => (n * x - (z n - P)) / μ)
    have hg (n : ℕ) : n * g n - μ * g (n+1) = z n - P := by
      change n * g n - μ * ((n * g n - (z n - P)) / μ) = z n - P
      rw [mul_div_cancel₀ _ hμ.ne']
      ring
    refine ⟨g, ⟨rfl, hg⟩, ?_⟩
    rintro f ⟨hf0,hf⟩
    funext n
    induction n with
    | zero => exact hf0
    | succ n ih =>
      specialize hf n
      rw [ih] at hf
      apply mul_left_cancel₀ hμ.ne'
      exact sub_right_inj.mp (hf.trans (hg n).symm)
  · intro g _ hg k hk
    constructor
    · have hp' : HasSum (fun n => q n * (1 - z n)) (1 - P) := by
        simpa only [mul_sub, mul_one] using hs.sub hp
      have hg' (n : ℕ) : n * (-g n) - μ * (-g (n+1)) = 1 - z n - (1 - P) := by
        have he : n * g n - μ * g (n+1) = z n - P := hg n
        linarith only [he]
      have hlo := GBSolveStein.lower μ q hq hs hr z hz P hp g hg k hk
      have hhi := GBSolveStein.lower μ q hq hs hr (fun n => 1 - z n) hz' (1-P) hp'
        (fun n => -g n) hg' k hk
      have hq0 : q 0 = Real.exp (-μ) := by simp [q, pmf]
      rw [hq0] at hlo hhi
      have hl : 0 ≤ 1 - Real.exp (-μ) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      rw [le_div_iff₀ hμ, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ, abs_le]
      constructor
      · linarith only [hlo, mul_nonneg hl (hz' k)]
      · linarith only [hhi, mul_nonneg hl (hz k)]
    · apply le_min
      · rw [div_le_iff₀ hμ]
        linarith only [Real.add_one_le_exp (-μ)]
      · rw [← one_div, div_le_div_iff_of_pos_right hμ]
        exact sub_le_self _ (Real.exp_pos _).le

open Finset

theorem gbStep {g : ℕ → ℝ} {c : ℝ} (hg : ∀ k : ℕ, 1 ≤ k → |g (k+1) - g k| ≤ c)
    (a b : ℕ) (ha : 1 ≤ a) (hb : a ≤ b) :
    |g b - g a| ≤ c * ((b : ℝ) - a) := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    refine (abs_sub_le (g (k+1)) (g k) (g a)).trans ?_
    push_cast
    linarith [hg k (ha.trans hk)]

set_option maxHeartbeats 1500000 in

theorem gbCouple : (letI := Classical.propDecidable;
let poisPMF : ℝ → ℕ → ℝ := fun μ k =>
  Real.exp (-μ) * μ ^ k / (Nat.factorial k : ℝ)
let poisProb : ℝ → Set ℕ → ℝ := fun μ A =>
  tsum (fun k : ℕ => if k ∈ A then poisPMF μ k else 0)
(∀ (Ω G : Type) [Fintype Ω] [Fintype G] [DecidableEq G]
   (P : Ω → ℝ) (I : G → Ω → ℕ) (Isb : G → G → Ω → ℕ),
  (∀ ω, 0 ≤ P ω) →
  (Finset.univ : Finset Ω).sum P = 1 →
  (∀ j ω, I j ω = 0 ∨ I j ω = 1) →
  let p : G → ℝ := fun j => (Finset.univ : Finset Ω).sum (fun ω => P ω * (I j ω : ℝ))
  let U : Ω → ℕ := fun ω => (Finset.univ : Finset G).sum (fun j => I j ω)
  let μ : ℝ := (Finset.univ : Finset G).sum p
  let Us : G → Ω → ℕ := fun j ω => (Finset.univ : Finset G).sum (fun m => Isb j m ω)
  (∀ j : G, 0 < p j) →
  0 < μ →
  (∀ j ω, Isb j j ω = 1) →
  (∀ j m ω, m ≠ j → I m ω ≤ Isb j m ω) →
  (∀ (j : G) (f : ℕ → ℝ),
    (Finset.univ : Finset Ω).sum (fun ω => P ω * f (U ω) * (I j ω : ℝ)) =
      p j * (Finset.univ : Finset Ω).sum (fun ω => P ω * f (Us j ω))) →
  ∀ A : Set ℕ,
    |(Finset.univ : Finset Ω).sum (fun ω => if U ω ∈ A then P ω else 0) - poisProb μ A| ≤
      ((1 - Real.exp (-μ)) / μ) *
        ((Finset.univ : Finset G).sum (fun j => (p j) ^ 2) +
         (Finset.univ : Finset G).sum (fun j =>
           ((Finset.univ : Finset G).erase j).sum (fun m =>
             (Finset.univ : Finset Ω).sum (fun ω => P ω * (I j ω : ℝ) * (I m ω : ℝ)) -
               p j * p m))))) := by
  classical
  intro pm prob Ω G iΩ iG dG P I J hP htot hI p U μ S hp hμ hj hmono hsb A
  obtain ⟨⟨g, ⟨hz, he⟩, _⟩, hd⟩ := gbStein μ hμ A
  let c := (1 - Real.exp (-μ)) / μ
  have hg : ∀ k : ℕ, 1 ≤ k → |g (k+1) - g k| ≤ c := fun k hk => (hd g hz he k hk).1
  have idiff (j : G) (w : Ω) :
      |g (S j w) - g (U w + 1)| ≤ c * ((S j w : ℝ) - U w - 1 + 2 * I j w) := by
    let a := ∑ m ∈ univ.erase j, I m w
    have ha : a + I j w = U w := sum_erase_add _ _ (mem_univ j)
    have hb : a + 1 ≤ S j w := by
      unfold S
      rw [← sum_erase_add _ _ (mem_univ j), hj]
      exact Nat.add_le_add_right (sum_le_sum fun m hm => hmono j m w (mem_erase.mp hm).1) _
    have h1 := gbStep hg (a+1) (S j w) (by omega) hb
    have h2 := gbStep hg (a+1) (U w+1) (by omega) (by omega)
    rw [abs_sub_comm] at h2
    have h3 : (a : ℝ) + I j w = U w := by exact_mod_cast ha
    refine (abs_sub_le _ (g (a+1)) _).trans ?_
    push_cast at h1 h2
    rw [← h3] at h2 ⊢
    linarith
  have hdif :
      (∑ w, if U w ∈ A then P w else 0) - prob μ A =
      ∑ j, p j * ∑ w, P w * (g (S j w) - g (U w + 1)) := by
    calc
      _ = ∑ w, P w * ((U w : ℝ) * g (U w) - μ * g (U w+1)) := by
        conv_lhs => rhs; rw [← one_mul (prob μ A), ← htot, sum_mul]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun w _ => ?_
        rw [he]
        change _ = P w * ((if U w ∈ A then (1 : ℝ) else 0) - prob μ A)
        split <;> ring
      _ = ∑ w, ∑ j, (P w * g (U w) * I j w - p j * (P w * g (U w+1))) := by
        refine sum_congr rfl fun w _ => ?_
        rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ← Nat.cast_sum]
        change P w * ((U w : ℝ) * g (U w) - μ * g (U w+1)) =
          P w * g (U w) * U w - μ * (P w * g (U w+1))
        ring
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        simp only [mul_sub, sum_sub_distrib, hsb j g, ← mul_sum]
  rw [hdif, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  let T := univ.erase j
  have hdiag : ∑ w, P w * I j w * I j w = p j := by
    refine sum_congr rfl fun w _ => ?_
    rcases hI j w with e|e <;> simp [e]
  have hcross :
      (∑ m ∈ T, ∑ w, P w * I j w * I m w) + p j =
        p j * ∑ w, P w * (S j w : ℝ) := by
    rw [← hsb j (fun n => (n : ℝ))]
    conv_lhs => rhs; rw [← hdiag]
    unfold T
    rw [sum_erase_add _ _ (mem_univ j), sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum, ← Nat.cast_sum]
    change P w * (I j w : ℝ) * U w = P w * (U w : ℝ) * I j w
    ring
  have hmean : ∑ w, P w * (U w : ℝ) = μ := by
    simp only [U, Nat.cast_sum, mul_sum]
    exact sum_comm
  rw [abs_mul, abs_of_pos (hp j)]
  refine le_trans (b := p j * ∑ w, P w * (c * ((S j w : ℝ) - U w - 1 + 2 * I j w))) ?_ ?_
  · refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun w _ => ?_)) (hp j).le
    rw [abs_mul, abs_of_nonneg (hP w)]
    exact mul_le_mul_of_nonneg_left (idiff j w) (hP w)
  · have hm : (∑ m ∈ T, p m) + p j = μ := sum_erase_add _ _ (mem_univ j)
    have heq : (∑ w, P w * (c * ((S j w : ℝ) - U w - 1 + 2 * I j w))) =
        c * ((∑ w, P w * (S j w : ℝ)) - μ - 1 + 2 * p j) := by
      conv_rhs =>
        rw [← hmean, ← htot, show p j = ∑ w, P w * I j w from rfl,
          mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [heq, sum_sub_distrib, ← mul_sum]
    unfold T at hm hcross
    change _ ≤ c * _
    apply le_of_eq
    linear_combination -c * hcross + c * p j * hm


namespace GBH

lemma log_est {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ x ^ 2 := by
  let f : ℝ → ℝ := fun y => Real.log (1 - y) + y + y ^ 2
  have hd : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (-1 / (1 - y) + 1 + 2*y) y := by
    intro y hy
    have hy' : 1 - y ≠ 0 := by linarith [hy.2]
    have h : HasDerivAt f (-1 / (1 - y) + 1 + ↑(2 : ℕ) * y ^ (2 - 1 : ℕ)) y :=
      ((((hasDerivAt_id y).const_sub 1).log hy').add (hasDerivAt_id y)).add (hasDerivAt_pow 2 y)
    norm_num at h
    exact h
  have hm : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' := interior_subset hy
    rw [(hd y hy').deriv]
    have hp : 0 < 1 - y := by linarith [hy'.2]
    field_simp
    nlinarith [hy'.1, hy'.2]
  have h := hm (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num) ⟨hx, hu⟩ hx
  simp [f] at h
  exact abs_le.mpr ⟨by linarith, by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith), sq_nonneg x]⟩

lemma log_step {M i K : ℝ} (hM : 0 < M) (_hi : 0 ≤ i) (hiM : 2 * i ≤ M)
    (hK : 0 ≤ K) (hKM : 4 * K ≤ M) :
    |Real.log (1 - K / (M - i)) + K / M + K * i / M ^ 2| ≤
      4 * (K / M) ^ 2 + 2 * K * i ^ 2 / M ^ 3 := by
  have hp : 0 < M - i := by linarith
  have h1 : K / (M - i) ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
  have h2 : K / (M - i) ≤ 2 * (K / M) := by
    field_simp
    nlinarith
  have hn : 0 ≤ K / (M - i) := by positivity
  have h3 : K * i ^ 2 / (M ^ 2 * (M - i)) ≤ 2 * K * i ^ 2 / M ^ 3 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hiM (show 0 ≤ K * i ^ 2 by positivity)]
  have h4 : K / (M - i) = K / M + K * i / M ^ 2 + K * i ^ 2 / (M ^ 2 * (M - i)) := by
    field_simp
    ring
  have h5 := (log_est hn h1).trans (pow_le_pow_left₀ hn h2 2)
  have h6 : 0 ≤ K * i ^ 2 / (M ^ 2 * (M - i)) := by positivity
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h5).1], by linarith [(abs_le.mp h5).2]⟩

lemma choose_step {M i K : ℕ} (hi : 2 * (i + 1) ≤ M) (hk : 4 * K ≤ M) :
    Real.log ((M - (i+1)).choose K : ℝ) =
      Real.log ((M-i).choose K : ℝ) + Real.log (1 - (K : ℝ) / (M - (i : ℝ))) := by
  have hM : (i : ℝ) < M := by exact_mod_cast (show i < M by omega)
  have hp : 0 < (M : ℝ) - i := sub_pos.mpr hM
  have hc : 0 < ((M - i).choose K : ℝ) := by
    exact_mod_cast Nat.choose_pos (show K ≤ M - i by omega)
  have hd : 0 < 1 - (K : ℝ) / (M - (i : ℝ)) := by
    rw [sub_pos, div_lt_iff₀ hp, one_mul, lt_sub_iff_add_lt]
    exact_mod_cast (show K + i < M by omega)
  rw [← Real.log_mul hc.ne' hd.ne']
  congr 1
  have h := Nat.choose_mul_succ_eq (M - (i+1)) K
  rw [show M - (i+1) + 1 = M - i by omega] at h
  have hh := congrArg (Nat.cast : ℕ → ℝ) h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show K ≤ M-i by omega),
    Nat.cast_sub (show i ≤ M by omega)] at hh
  field_simp
  linarith

set_option maxHeartbeats 600000 in
lemma choose_est {M m K : ℕ} (hM : 4 ≤ M) (hm : 2 * m ≤ M) (hk : 4 * K ≤ M) :
    |Real.log ((M - m).choose K : ℝ) - Real.log (M.choose K : ℝ) +
      (K : ℝ)*m/M + K*(m : ℝ)*((m : ℝ)-1)/(2*(M : ℝ)^2)| ≤
      4*(m : ℝ)*((K : ℝ)/M)^2 + 2*K*((m : ℝ)/M)^3 := by
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  induction m with
  | zero => simp
  | succ i ih =>
    specialize ih (by omega)
    have hs := log_step hMp (Nat.cast_nonneg i) (by exact_mod_cast (show 2*i ≤ M by omega))
      (Nat.cast_nonneg K) (by exact_mod_cast hk)
    rw [choose_step hm hk, Nat.cast_succ]
    have ht := (abs_add_le _ _).trans (add_le_add ih hs)
    refine le_trans (le_of_eq ?_) (ht.trans ?_)
    · congr 1
      ring
    · have hr : 0 ≤ 2 * (K : ℝ) * (2 * (i : ℝ) ^ 2 + 3 * i + 1) / (M : ℝ) ^ 3 := by
        positivity
      rw [← sub_nonneg]
      refine hr.trans_eq ?_
      ring

end GBH

set_option maxHeartbeats 800000 in

theorem gbHyper : (letI := Classical.propDecidable;
let poisPMF : ℝ → ℕ → ℝ := fun μ k =>
  Real.exp (-μ) * μ ^ k / (Nat.factorial k : ℝ)
let poisProb : ℝ → Set ℕ → ℝ := fun μ A =>
  tsum (fun k : ℕ => if k ∈ A then poisPMF μ k else 0)
(∀ (M m K : ℕ) (ρ : ℝ),
  4 ≤ M → 1 ≤ m → 2 * m ≤ M → 4 * K ≤ M → 0 < ρ → ρ ≤ (1 / 4 : ℝ) →
  let ν : ℝ := (M : ℝ) * ρ
  let Z : ℝ := ((K : ℝ) - ν) / Real.sqrt ν
  let tN : ℝ := (m : ℝ) * Real.sqrt ν / (M : ℝ)
  |Real.log (((Nat.choose (M - m) K : ℝ)) / ((Nat.choose M K : ℝ) * (1 - ρ) ^ m)) +
      Z * tN + tN ^ 2 / 2| ≤
    4 * (m : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 +
    (m : ℝ) * ρ ^ 2 +
    (K : ℝ) * (m : ℝ) / (2 * (M : ℝ) ^ 2) +
    |(K : ℝ) - ν| * (m : ℝ) ^ 2 / (2 * (M : ℝ) ^ 2) +
    2 * (K : ℝ) * ((m : ℝ) / (M : ℝ)) ^ 3)) := by
  intro pmf prob M m K ρ hM hm hmM hk hρ hu ν Z tN
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hν : 0 < ν := mul_pos hMp hρ
  have hs := Real.sqrt_pos.mpr hν
  have hZ : Z * tN = ((K : ℝ) - ν) * m / M := by
    dsimp only [Z, tN]
    field_simp
  have ht : tN ^ 2 / 2 = ν * (m : ℝ)^2 / (2 * (M : ℝ)^2) := by
    dsimp only [tN]
    rw [div_pow, mul_pow, Real.sq_sqrt hν.le]
    ring
  have hch : 0 < ((M-m).choose K : ℝ) := by
    exact_mod_cast Nat.choose_pos (show K ≤ M - m by omega)
  have hC : 0 < (M.choose K : ℝ) := by
    exact_mod_cast Nat.choose_pos (show K ≤ M by omega)
  have h1 : 0 < 1 - ρ := by linarith
  rw [hZ, ht, Real.log_div hch.ne' (mul_pos hC (pow_pos h1 m)).ne',
    Real.log_mul hC.ne' (pow_pos h1 m).ne', Real.log_pow]
  have he := GBH.choose_est hM hmM hk
  have hr : |(m : ℝ) * (Real.log (1 - ρ) + ρ)| ≤ (m : ℝ)*ρ^2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact mul_le_mul_of_nonneg_left (GBH.log_est hρ.le (by linarith)) (Nat.cast_nonneg m)
  have ha : |(K : ℝ)*m / (2*(M : ℝ)^2)| ≤ (K : ℝ)*m / (2*(M : ℝ)^2) := by
    rw [abs_of_nonneg (by positivity)]
  have hb : |((K : ℝ)-ν) * (m : ℝ)^2 / (2 * (M : ℝ)^2)| ≤
      |(K : ℝ)-ν| * (m : ℝ)^2 / (2 * (M : ℝ)^2) := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ)), abs_of_pos (by positivity : 0 < 2*(M : ℝ)^2)]
  have abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have he1 := (abs_sub _ _).trans (add_le_add he hr)
  have he2 := (abs_add_le _ _).trans (add_le_add he1 ha)
  have he3 := (abs_sub _ _).trans (add_le_add he2 hb)
  refine le_trans (le_of_eq ?_) (he3.trans (le_of_eq ?_))
  · congr 1
    dsimp only [ν]
    field_simp
    ring
  · ring


open MeasureTheory
set_option maxHeartbeats 800000 in
theorem gbCond : (letI := Classical.propDecidable;
let poisPMF : ℝ → ℕ → ℝ := fun μ k =>
  Real.exp (-μ) * μ ^ k / (Nat.factorial k : ℝ)
let poisProb : ℝ → Set ℕ → ℝ := fun μ A =>
  tsum (fun k : ℕ => if k ∈ A then poisPMF μ k else 0)
(∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
   [MeasureTheory.IsProbabilityMeasure μ] (lam : ℝ) (U : Ω → ℕ) (B : Set Ω),
  0 < lam →
  Measurable U →
  (∀ k : ℕ, μ (U ⁻¹' {k}) = ENNReal.ofReal (poisPMF lam k)) →
  MeasurableSet B →
  0 < (μ B).toReal →
  let p : ℝ := (μ B).toReal
  p⁻¹ * MeasureTheory.integral (MeasureTheory.Measure.restrict μ B) (fun ω => (U ω : ℝ)) ≤
    lam * (Real.exp 1 - 1) + Real.log (p⁻¹))) := by
  intro pm prob Ω inst μ probμ l U B hl hU hmass hB hp p
  let f : ℕ → ℝ := fun n => Real.exp n
  let m := μ.map U
  let a := l * (Real.exp 1 - 1)
  have hs : HasSum (fun n => (m {n}).toReal * f n) (Real.exp a) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (l * Real.exp 1)).mul_left (Real.exp (-l))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -l + l * Real.exp 1 = a by unfold a; ring] at h
    refine h.congr_fun fun n => ?_
    dsimp [m, f]
    rw [Measure.map_apply hU (measurableSet_singleton _), hmass, ENNReal.toReal_ofReal
      (show 0 ≤ pm l n by dsimp [pm]; positivity), mul_pow, ← Real.exp_nat_mul, mul_one]
    dsimp [pm]
    ring
  have hi : Integrable f m := by
    rw [← Measure.sum_smul_dirac m]
    refine (integrable_sum_dirac_iff (fun i => measure_ne_top m {i})).2 ?_
    simpa [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hs.summable
  have hf : AEStronglyMeasurable f m := (measurable_of_countable f).aestronglyMeasurable
  have he : Integrable (fun x => Real.exp (U x)) μ :=
    (integrable_map_measure hf hU.aemeasurable).mp hi
  have hv : ∫ x, Real.exp (U x) ∂μ = Real.exp a := by
    change (∫ x, f (U x) ∂μ) = _
    rw [← integral_map hU.aemeasurable hf, integral_countable hi]
    exact hs.tsum_eq
  have hu : Integrable (fun x => (U x : ℝ)) μ := by
    refine he.mono' (by fun_prop) (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    linarith [Real.add_one_le_exp (U x)]
  let b := a + Real.log p⁻¹
  have h1 : (∫ x in B, (U x : ℝ) - (b - 1) ∂μ) ≤
      ∫ x in B, Real.exp (U x) / Real.exp b ∂μ := by
    refine setIntegral_mono_on (hu.integrableOn.sub (integrableOn_const ?_))
      (he.div_const _).integrableOn hB fun x _ => ?_
    · exact measure_ne_top _ _
    rw [← Real.exp_sub]
    linarith [Real.add_one_le_exp ((U x : ℝ) - b)]
  have h2 := setIntegral_le_integral (s := B) (he.div_const (Real.exp b))
    (.of_forall fun x => div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  conv_rhs at h2 => rw [integral_div, hv, show Real.exp b = Real.exp a * p⁻¹ by
    unfold b; rw [Real.exp_add, Real.exp_log (inv_pos.mpr hp)]]
  rw [integral_sub hu.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul] at h1
  have hh := h1.trans h2
  have pp : 0 < p := hp
  rw [show Real.exp a / (Real.exp a * p⁻¹) = p by field_simp] at hh
  change _ - p * (b - 1) ≤ p at hh
  rw [inv_mul_le_iff₀ pp]
  change _ ≤ p * b
  linarith

theorem Conjectures.Goldbach.Ms18RandomCoverageMatchingSteinPoissonAndHypergeom : (letI := Classical.propDecidable;
let poisPMF : ℝ → ℕ → ℝ := fun μ k =>
  Real.exp (-μ) * μ ^ k / (Nat.factorial k : ℝ)
let poisProb : ℝ → Set ℕ → ℝ := fun μ A =>
  tsum (fun k : ℕ => if k ∈ A then poisPMF μ k else 0)
(∀ (V : Type) [Fintype V] [DecidableEq V] (E₁ E₂ : Finset (Finset V)) (ρ : ℝ),
  0 ≤ ρ → ρ < 1 →
  (∀ e ∈ E₁, e.card = 2) →
  (∀ e ∈ E₂, e.card = 2) →
  (∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁, e₁ ≠ e₂ → Disjoint e₁ e₂) →
  (∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, e₁ ≠ e₂ → Disjoint e₁ e₂) →
  Disjoint E₁ E₂ →
  let wt : Finset V → ℝ := fun S => ρ ^ S.card * (1 - ρ) ^ (Fintype.card V - S.card)
  let I₁ : Finset V → ℝ := fun S => if ∀ e ∈ E₁, ¬ (e ⊆ S) then 1 else 0
  let I₂ : Finset V → ℝ := fun S => if ∀ e ∈ E₂, ¬ (e ⊆ S) then 1 else 0
  let D₁₂ : ℕ := ((E₁ ×ˢ E₂).filter (fun p => ¬ Disjoint p.1 p.2)).card
  (Finset.univ : Finset (Finset V)).sum (fun S => wt S * I₁ S) = (1 - ρ ^ 2) ^ E₁.card ∧
  (Finset.univ : Finset (Finset V)).sum (fun S => wt S * I₂ S) = (1 - ρ ^ 2) ^ E₂.card ∧
  1 ≤ ((Finset.univ : Finset (Finset V)).sum (fun S => wt S * I₁ S * I₂ S)) /
      ((1 - ρ ^ 2) ^ (E₁.card + E₂.card)) ∧
  ((Finset.univ : Finset (Finset V)).sum (fun S => wt S * I₁ S * I₂ S)) /
      ((1 - ρ ^ 2) ^ (E₁.card + E₂.card)) ≤
    (1 + ρ ^ 3 * (1 - ρ) / (1 - ρ ^ 2) ^ 2) ^ D₁₂) ∧
(∀ (μ : ℝ), 0 < μ → ∀ (A : Set ℕ),
  (∃! g : ℕ → ℝ,
    g 0 = 0 ∧
    ∀ k : ℕ, (k : ℝ) * g k - μ * g (k + 1) = (if k ∈ A then (1 : ℝ) else 0) - poisProb μ A) ∧
  (∀ g : ℕ → ℝ,
    g 0 = 0 →
    (∀ k : ℕ, (k : ℝ) * g k - μ * g (k + 1) = (if k ∈ A then (1 : ℝ) else 0) - poisProb μ A) →
    ∀ k : ℕ, 1 ≤ k →
      |g (k + 1) - g k| ≤ (1 - Real.exp (-μ)) / μ ∧
      (1 - Real.exp (-μ)) / μ ≤ min 1 μ⁻¹)) ∧
(∀ (Ω G : Type) [Fintype Ω] [Fintype G] [DecidableEq G]
   (P : Ω → ℝ) (I : G → Ω → ℕ) (Isb : G → G → Ω → ℕ),
  (∀ ω, 0 ≤ P ω) →
  (Finset.univ : Finset Ω).sum P = 1 →
  (∀ j ω, I j ω = 0 ∨ I j ω = 1) →
  let p : G → ℝ := fun j => (Finset.univ : Finset Ω).sum (fun ω => P ω * (I j ω : ℝ))
  let U : Ω → ℕ := fun ω => (Finset.univ : Finset G).sum (fun j => I j ω)
  let μ : ℝ := (Finset.univ : Finset G).sum p
  let Us : G → Ω → ℕ := fun j ω => (Finset.univ : Finset G).sum (fun m => Isb j m ω)
  (∀ j : G, 0 < p j) →
  0 < μ →
  (∀ j ω, Isb j j ω = 1) →
  (∀ j m ω, m ≠ j → I m ω ≤ Isb j m ω) →
  (∀ (j : G) (f : ℕ → ℝ),
    (Finset.univ : Finset Ω).sum (fun ω => P ω * f (U ω) * (I j ω : ℝ)) =
      p j * (Finset.univ : Finset Ω).sum (fun ω => P ω * f (Us j ω))) →
  ∀ A : Set ℕ,
    |(Finset.univ : Finset Ω).sum (fun ω => if U ω ∈ A then P ω else 0) - poisProb μ A| ≤
      ((1 - Real.exp (-μ)) / μ) *
        ((Finset.univ : Finset G).sum (fun j => (p j) ^ 2) +
         (Finset.univ : Finset G).sum (fun j =>
           ((Finset.univ : Finset G).erase j).sum (fun m =>
             (Finset.univ : Finset Ω).sum (fun ω => P ω * (I j ω : ℝ) * (I m ω : ℝ)) -
               p j * p m)))) ∧
(∀ (M m K : ℕ) (ρ : ℝ),
  4 ≤ M → 1 ≤ m → 2 * m ≤ M → 4 * K ≤ M → 0 < ρ → ρ ≤ (1 / 4 : ℝ) →
  let ν : ℝ := (M : ℝ) * ρ
  let Z : ℝ := ((K : ℝ) - ν) / Real.sqrt ν
  let tN : ℝ := (m : ℝ) * Real.sqrt ν / (M : ℝ)
  |Real.log (((Nat.choose (M - m) K : ℝ)) / ((Nat.choose M K : ℝ) * (1 - ρ) ^ m)) +
      Z * tN + tN ^ 2 / 2| ≤
    4 * (m : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 +
    (m : ℝ) * ρ ^ 2 +
    (K : ℝ) * (m : ℝ) / (2 * (M : ℝ) ^ 2) +
    |(K : ℝ) - ν| * (m : ℝ) ^ 2 / (2 * (M : ℝ) ^ 2) +
    2 * (K : ℝ) * ((m : ℝ) / (M : ℝ)) ^ 3) ∧
(∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
   [MeasureTheory.IsProbabilityMeasure μ] (lam : ℝ) (U : Ω → ℕ) (B : Set Ω),
  0 < lam →
  Measurable U →
  (∀ k : ℕ, μ (U ⁻¹' {k}) = ENNReal.ofReal (poisPMF lam k)) →
  MeasurableSet B →
  0 < (μ B).toReal →
  let p : ℝ := (μ B).toReal
  p⁻¹ * MeasureTheory.integral (MeasureTheory.Measure.restrict μ B) (fun ω => (U ω : ℝ)) ≤
    lam * (Real.exp 1 - 1) + Real.log (p⁻¹))) := by
  exact ⟨gbMatch, gbStein, gbCouple, gbHyper, gbCond⟩
