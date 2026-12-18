import Mathlib
import Conjectures.Cuts.Refute68637d58311f602b705edafd.SearchDefs

/-!
# Soundness Proofs for the Golomb Ruler Exclusion Checkers

Proves that the pure computational checkers in `SearchDefs` soundly certify
nonexistence (or uniqueness) of strictly increasing Sidon lists (`ValidRuler`).
-/

namespace GolombRefute

/-! ## Sidon Lists (`ValidRuler`) and Elementary Properties -/

/-- A Sidon set of natural numbers (Golomb ruler). -/
def IsSidonSet (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x + y = u + v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- A strictly increasing Sidon list of natural numbers. -/
def ValidRuler (l : List ℕ) : Prop :=
  l.Pairwise (· < ·) ∧
    ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ d ∈ l, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Every `k`-mark valid ruler has span `last - first ≥ gmin k`. -/
def GminBound (k : ℕ) : Prop :=
  ∀ l : List ℕ, ValidRuler l → l.length = k →
    ∀ hne : l ≠ [], l.head hne + gmin k ≤ l.getLast hne

lemma validRuler_diff_inj {l : List ℕ} (hl : ValidRuler l)
    {a b c d : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hd : d ∈ l)
    (hab : a < b) (hcd : c < d) (heq : b - a = d - c) : a = c ∧ b = d := by
  have hsum : b + c = d + a := by omega
  rcases hl.2 b hb c hc d hd a ha hsum with ⟨rfl, rfl⟩ | ⟨hba, _⟩
  · exact ⟨rfl, rfl⟩
  · omega

lemma validRuler_sublist {l₁ l₂ : List ℕ} (hsub : l₁.Sublist l₂) (hl₂ : ValidRuler l₂) :
    ValidRuler l₁ :=
  ⟨hl₂.1.sublist hsub, fun a ha b hb c hc d hd heq =>
    hl₂.2 a (hsub.subset ha) b (hsub.subset hb) c (hsub.subset hc) d (hsub.subset hd) heq⟩

lemma validRuler_append_left {l₁ l₂ : List ℕ} (hl : ValidRuler (l₁ ++ l₂)) : ValidRuler l₁ :=
  validRuler_sublist (List.sublist_append_left l₁ l₂) hl

lemma validRuler_append_right {l₁ l₂ : List ℕ} (hl : ValidRuler (l₁ ++ l₂)) : ValidRuler l₂ :=
  validRuler_sublist (List.sublist_append_right l₁ l₂) hl

lemma validRuler_dropLast {l : List ℕ} (hl : ValidRuler l) : ValidRuler l.dropLast :=
  validRuler_sublist (List.dropLast_sublist l) hl

lemma pairwise_lt_head_le {l : List ℕ} (hp : l.Pairwise (· < ·)) (hne : l ≠ [])
    {x : ℕ} (hx : x ∈ l) : l.head hne ≤ x := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.head_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hp).1 x ht)

lemma pairwise_lt_le_getLast {l : List ℕ} (hp : l.Pairwise (· < ·)) (hne : l ≠ [])
    {x : ℕ} (hx : x ∈ l) : x ≤ l.getLast hne := by
  induction l generalizing x with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      simp
    | cons b t' =>
      have hne' : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hp' := (List.pairwise_cons.mp hp).2
      have hlast : (a :: b :: t').getLast hne = (b :: t').getLast hne' := List.getLast_cons hne'
      rw [hlast]
      rcases List.mem_cons.mp hx with rfl | ht
      · have hxb : x < b := (List.pairwise_cons.mp hp).1 b (List.mem_cons_self ..)
        exact le_trans (le_of_lt hxb) (ih hp' hne' (List.mem_cons_self ..))
      · exact ih hp' hne' ht

lemma pairwise_lt_append_lt {l₁ l₂ : List ℕ} (hp : (l₁ ++ l₂).Pairwise (· < ·))
    {a b : ℕ} (ha : a ∈ l₁) (hb : b ∈ l₂) : a < b :=
  (List.pairwise_append.mp hp).2.2 a ha b hb

lemma validRuler_map_sub {l : List ℕ} (hl : ValidRuler l) {c : ℕ} (hc : ∀ x ∈ l, c ≤ x) :
    ValidRuler (l.map (· - c)) := by
  constructor
  · rw [List.pairwise_map]
    exact hl.1.imp_of_mem fun {a b} ha hb hab => by
      have := hc a ha
      have := hc b hb
      omega
  · intro a ha b hb u hu v hv heq
    rcases List.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases List.mem_map.mp hb with ⟨b', hb', rfl⟩
    rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases List.mem_map.mp hv with ⟨v', hv', rfl⟩
    have := hc a' ha'
    have := hc b' hb'
    have := hc u' hu'
    have := hc v' hv'
    have hsum : a' + b' = u' + v' := by omega
    rcases hl.2 a' ha' b' hb' u' hu' v' hv' hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

lemma validRuler_reverse_map_sub {l : List ℕ} (hl : ValidRuler l) {L : ℕ} (hL : ∀ x ∈ l, x ≤ L) :
    ValidRuler (l.reverse.map (L - ·)) := by
  constructor
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact hl.1.imp_of_mem fun {a b} ha hb hab => by
      have := hL a ha
      have := hL b hb
      omega
  · intro a ha b hb u hu v hv heq
    rcases List.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases List.mem_map.mp hb with ⟨b', hb', rfl⟩
    rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases List.mem_map.mp hv with ⟨v', hv', rfl⟩
    rw [List.mem_reverse] at ha' hb' hu' hv'
    have := hL a' ha'
    have := hL b' hb'
    have := hL u' hu'
    have := hL v' hv'
    have hsum : a' + b' = u' + v' := by omega
    rcases hl.2 a' ha' b' hb' u' hu' v' hv' hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

lemma validRuler_of_isSidonSet {S : Finset ℕ} (hS : IsSidonSet S) :
    ValidRuler (S.sort (· ≤ ·)) := by
  constructor
  · have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
    have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  · intro a ha b hb c hc d hd heq
    rw [Finset.mem_sort] at ha hb hc hd
    exact hS a ha b hb c hc d hd heq

lemma pairwise_lt_eq_of_mem_iff {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) List.not_mem_nil
    | cons b t₂ =>
      have hab : a = b := by
        have ha_in : a ∈ b :: t₂ := (hmem a).mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: t₁ := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb'
          · rfl
          · have hlt1 : b < a := (List.pairwise_cons.mp h2).1 a ha'
            have hlt2 : a < b := (List.pairwise_cons.mp h1).1 b hb'
            omega
      subst hab
      congr 1
      apply ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      intro x
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hx1
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h1).1 x hx1)
        exact (hx.mp (Or.inr hx1)).resolve_left hne
      · intro hx2
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h2).1 x hx2)
        exact (hx.mpr (Or.inr hx2)).resolve_left hne

/-! ## Trivial `GminBound` Base Cases (`k ≤ 3`) -/

lemma gminBound_0 : GminBound 0 := by
  intro l _ hlen hne; cases l <;> simp at hlen hne

lemma gminBound_1 : GminBound 1 := by
  intro l _ hlen hne
  rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
  simp [gmin]

lemma gminBound_2 : GminBound 2 := by
  intro l hl hlen hne
  match l, hlen with
  | [a, b], _ =>
    have hab : a < b := (List.pairwise_cons.mp hl.1).1 b (List.mem_cons_self ..)
    simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton, gmin]
    omega

lemma gminBound_3 : GminBound 3 := by
  intro l hl hlen hne
  match l, hlen with
  | [a, b, c], _ =>
    have hab : a < b := (List.pairwise_cons.mp hl.1).1 b (by simp)
    have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hl.1).2).1 c (by simp)
    have hne_diff : b - a ≠ c - b := by
      intro heq
      have h := validRuler_diff_inj hl (by simp) (by simp) (by simp) (by simp) hab hbc heq
      omega
    simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton, gmin]
    omega

/-! ## Bitmask and Loop Helpers -/

lemma loopRange_sound {step : ℕ → Bool} {fuel lo : ℕ}
    (h : loopRange step fuel lo = true) {x : ℕ} (hlo : lo ≤ x) (hhi : x < lo + fuel) :
    step x = true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ f ih =>
    simp only [loopRange] at h
    cases hs : step lo with
    | false => rw [hs] at h; simp at h
    | true =>
      rw [hs] at h
      by_cases hx : x = lo
      · subst hx; exact hs
      · exact ih h (by omega) (by omega)

lemma hasBit_eq_testBit (m d : ℕ) : hasBit m d = m.testBit d := by
  unfold hasBit
  rw [Nat.testBit, Nat.and_one_is_mod]
  cases h : (m >>> d) % 2 with
  | zero => simp [h]
  | succ k =>
    have hlt : (m >>> d) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hk : k = 0 := by omega
    subst hk
    simp [h]

lemma one_shiftLeft_testBit (d k : ℕ) : (1 <<< d).testBit k = decide (k = d) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k = d
  · subst h; simp
  · by_cases hlt : d ≤ k
    · have hne : k - d ≠ 0 := by omega
      have htb : (1 : ℕ).testBit (k - d) = false := by
        cases hkd : k - d with
        | zero => exact absurd hkd hne
        | succ n => simp [Nat.testBit_succ]
      simp [hlt, h, htb]
    · simp [hlt, h]

lemma setBit_testBit (m d k : ℕ) :
    (setBit m d).testBit k = (m.testBit k || decide (k = d)) := by
  unfold setBit
  rw [Nat.testBit_or, one_shiftLeft_testBit]

/-! ## Consecutive Gaps and `sumUnused` Soundness -/

/-- Consecutive gaps of a nonempty list `x :: rest`. -/
def consecGaps : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, y :: rest => (y - x) :: consecGaps y rest

lemma consecGaps_length (x : ℕ) (rest : List ℕ) : (consecGaps x rest).length = rest.length := by
  induction rest generalizing x with
  | nil => rfl
  | cons y r ih => simp [consecGaps, ih]

lemma consecGaps_sum {x : ℕ} {rest : List ℕ} (hp : (x :: rest).Pairwise (· < ·)) :
    (consecGaps x rest).sum + x = (x :: rest).getLast (List.cons_ne_nil x rest) := by
  induction rest generalizing x with
  | nil => simp [consecGaps]
  | cons y r ih =>
    have hxy : x < y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
    have hp' : (y :: r).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
    have hlast : (x :: y :: r).getLast (List.cons_ne_nil x (y :: r)) =
        (y :: r).getLast (List.cons_ne_nil y r) := List.getLast_cons (List.cons_ne_nil y r)
    rw [consecGaps, List.sum_cons, hlast]
    have hih := ih hp'
    omega

lemma consecGaps_mem {x : ℕ} {rest : List ℕ} (hp : (x :: rest).Pairwise (· < ·))
    {g : ℕ} (hg : g ∈ consecGaps x rest) :
    ∃ a b, a ∈ x :: rest ∧ b ∈ rest ∧ a < b ∧ b - a = g := by
  induction rest generalizing x with
  | nil => simp [consecGaps] at hg
  | cons y r ih =>
    simp only [consecGaps, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · exact ⟨x, y, List.mem_cons_self .., List.mem_cons_self ..,
        (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..), rfl⟩
    · rcases ih (List.pairwise_cons.mp hp).2 hg' with ⟨a, b, ha, hb, hab, hdiff⟩
      exact ⟨a, b, List.mem_cons_of_mem x ha, List.mem_cons_of_mem y hb, hab, hdiff⟩

lemma consecGaps_mem_interior {x : ℕ} {mid : List ℕ} {E : ℕ} (hmid : mid ≠ [])
    (hp : (x :: (mid ++ [E])).Pairwise (· < ·))
    {g : ℕ} (hg : g ∈ consecGaps x (mid ++ [E])) :
    ∃ a b, a ∈ x :: (mid ++ [E]) ∧ b ∈ mid ++ [E] ∧ a < b ∧ b - a = g ∧ (a ∈ mid ∨ b ∈ mid) := by
  induction mid generalizing x with
  | nil => exact absurd rfl hmid
  | cons y r ih =>
    simp only [List.cons_append, consecGaps, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · exact ⟨x, y, List.mem_cons_self .., by simp,
        (List.pairwise_cons.mp hp).1 y (by simp), rfl, Or.inr (List.mem_cons_self ..)⟩
    · cases r with
      | nil =>
        simp only [List.nil_append, consecGaps, List.mem_singleton] at hg'
        subst hg'
        have hp' : ([y, E]).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
        have hyE : y < E := (List.pairwise_cons.mp hp').1 E (by simp)
        exact ⟨y, E, by simp, by simp, hyE, rfl, Or.inl (List.mem_cons_self ..)⟩
      | cons z r' =>
        have hne' : z :: r' ≠ [] := List.cons_ne_nil _ _
        have hp' : (y :: ((z :: r') ++ [E])).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
        rcases ih hne' hp' hg' with ⟨a, b, ha, hb, hab, hdiff, hmem⟩
        exact ⟨a, b, List.mem_cons_of_mem x ha, List.mem_cons_of_mem y hb, hab, hdiff,
          hmem.imp (List.mem_cons_of_mem y) (List.mem_cons_of_mem y)⟩

lemma consecGaps_nodup {x : ℕ} {rest : List ℕ} (hl : ValidRuler (x :: rest)) :
    (consecGaps x rest).Nodup := by
  induction rest generalizing x with
  | nil => simp [consecGaps]
  | cons y r ih =>
    rw [consecGaps, List.nodup_cons]
    have hl' : ValidRuler (y :: r) := validRuler_sublist (List.sublist_cons_self x (y :: r)) hl
    refine ⟨?_, ih hl'⟩
    intro hmem
    rcases consecGaps_mem hl'.1 hmem with ⟨a, b, ha, hb, hab, hdiff⟩
    have hxy : x < y := (List.pairwise_cons.mp hl.1).1 y (List.mem_cons_self ..)
    have hxa : x < a := (List.pairwise_cons.mp hl.1).1 a ha
    have heq := validRuler_diff_inj hl (List.mem_cons_self ..) (by simp)
      (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x (List.mem_cons_of_mem y hb))
      hxy hab hdiff.symm
    omega

lemma sumUnused_le (used fuel d cnt acc : ℕ) (G : Finset ℕ)
    (hcard : G.card = cnt)
    (hmem : ∀ g ∈ G, d ≤ g ∧ g < d + fuel ∧ used.testBit g = false) :
    sumUnused used fuel d cnt acc ≤ acc + ∑ g ∈ G, g := by
  induction fuel generalizing d cnt acc G with
  | zero =>
    cases cnt with
    | zero => simp [sumUnused]
    | succ c =>
      have hne : G.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨g, hg⟩
      have := hmem g hg
      omega
  | succ f ih =>
    cases cnt with
    | zero => simp [sumUnused]
    | succ c =>
      simp only [sumUnused, hasBit_eq_testBit]
      cases hbit : used.testBit d with
      | true =>
        simp only [ite_true]
        apply ih (d + 1) (c + 1) acc G hcard
        intro g hg
        have ⟨h1, h2, h3⟩ := hmem g hg
        have hne : g ≠ d := fun h => by subst h; rw [hbit] at h3; cases h3
        exact ⟨by omega, by omega, h3⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        by_cases hdG : d ∈ G
        · let G' := G.erase d
          have hcard' : G'.card = c := by rw [Finset.card_erase_of_mem hdG, hcard]; omega
          have hih := ih (d + 1) c (acc + d) G' hcard' (fun g hg => by
            have ⟨hne, hgG⟩ := Finset.mem_erase.mp hg
            have ⟨h1, h2, h3⟩ := hmem g hgG
            exact ⟨by omega, by omega, h3⟩)
          have hsum : ∑ g ∈ G, g = d + ∑ g ∈ G', g := by
            rw [← Finset.add_sum_erase G (fun x => x) hdG]
          omega
        · have hne : G.Nonempty := Finset.card_pos.mp (by omega)
          let m := G.min' hne
          have hmG : m ∈ G := Finset.min'_mem G hne
          have hdm : d ≤ m := (hmem m hmG).1
          let G' := G.erase m
          have hcard' : G'.card = c := by rw [Finset.card_erase_of_mem hmG, hcard]; omega
          have hih := ih (d + 1) c (acc + d) G' hcard' (fun g hg => by
            have ⟨hne_m, hgG⟩ := Finset.mem_erase.mp hg
            have ⟨h1, h2, h3⟩ := hmem g hgG
            have hne_d : g ≠ d := fun h => hdG (h ▸ hgG)
            exact ⟨by omega, by omega, h3⟩)
          have hsum : ∑ g ∈ G, g = m + ∑ g ∈ G', g := by
            rw [← Finset.add_sum_erase G (fun x => x) hmG]
          omega

/-! ## Exact Bitmask Invariants -/

/-- `revMarks` encodes `ms` with offset `46`: bit `k` is set iff `k ≤ 46 ∧ 46 - k ∈ ms`. -/
def RevMarksExact (ms : List ℕ) (revMarks : ℕ) : Prop :=
  (∀ m ∈ ms, m ≤ 46) ∧ ∀ k : ℕ, revMarks.testBit k = true ↔ k ≤ 46 ∧ (46 - k) ∈ ms

/-- `used` encodes all positive pairwise differences of `ms`. -/
def UsedExact (ms : List ℕ) (used : ℕ) : Prop :=
  ∀ d : ℕ, used.testBit d = true ↔ ∃ a ∈ ms, ∃ b ∈ ms, a < b ∧ b - a = d

/-- `used` encodes all positive pairwise differences of `46 :: ms`. -/
def UsedExact46 (ms : List ℕ) (used : ℕ) : Prop :=
  ∀ d : ℕ, used.testBit d = true ↔ ∃ a ∈ (46 :: ms), ∃ b ∈ (46 :: ms), a < b ∧ b - a = d

lemma revMarks_shift_testBit {ms : List ℕ} {revMarks x : ℕ}
    (hRev : RevMarksExact ms revMarks) (hx46 : x ≤ 46) (hlt : ∀ m ∈ ms, m < x) (d : ℕ) :
    (revMarks >>> (46 - x)).testBit d = true ↔ ∃ m ∈ ms, x - m = d := by
  rw [Nat.testBit_shiftRight, hRev.2]
  constructor
  · rintro ⟨hle, hmem⟩
    refine ⟨46 - (46 - x + d), hmem, ?_⟩
    have hm : 46 - (46 - x + d) < x := hlt _ hmem
    omega
  · rintro ⟨m, hm, rfl⟩
    have hmx : m < x := hlt m hm
    refine ⟨by omega, ?_⟩
    have : 46 - (46 - x + (x - m)) = m := by omega
    rwa [this]

lemma revMarksExact_append {ms : List ℕ} {revMarks x : ℕ}
    (hRev : RevMarksExact ms revMarks) (hx46 : x ≤ 46) :
    RevMarksExact (ms ++ [x]) (setBit revMarks (46 - x)) := by
  refine ⟨fun m hm => ?_, fun k => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact hRev.1 m hm
    · rw [List.mem_singleton] at hm; omega
  · rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq, hRev.2]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
    · rintro ⟨hk, hm | hm⟩
      · exact Or.inl ⟨hk, hm⟩
      · exact Or.inr (by omega)

lemma usedExact_append {ms : List ℕ} {revMarks used x : ℕ}
    (hRev : RevMarksExact ms revMarks) (hUsed : UsedExact ms used)
    (hx46 : x ≤ 46) (hlt : ∀ m ∈ ms, m < x) :
    UsedExact (ms ++ [x]) (used ||| (revMarks >>> (46 - x))) := by
  intro d
  rw [Nat.testBit_or, Bool.or_eq_true, hUsed d, revMarks_shift_testBit hRev hx46 hlt d]
  constructor
  · rintro (⟨a, ha, b, hb, hab, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact ⟨a, List.mem_append_left _ ha, b, List.mem_append_left _ hb, hab, rfl⟩
    · exact ⟨m, List.mem_append_left _ hm, x, List.mem_append_right _ (List.mem_singleton_self x),
        hlt m hm, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    rcases List.mem_append.mp ha with ha1 | ha2
    · rcases List.mem_append.mp hb with hb1 | hb2
      · exact Or.inl ⟨a, ha1, b, hb1, hab, rfl⟩
      · rw [List.mem_singleton] at hb2; subst hb2; exact Or.inr ⟨a, ha1, rfl⟩
    · rw [List.mem_singleton] at ha2; subst ha2
      rcases List.mem_append.mp hb with hb1 | hb2
      · have := hlt b hb1; omega
      · rw [List.mem_singleton] at hb2; omega

lemma land_eq_zero_of_valid {ms t : List ℕ} {revMarks used x : ℕ}
    (hl : ValidRuler (ms ++ x :: t))
    (hRev : RevMarksExact ms revMarks) (hUsed : UsedExact ms used) (hx46 : x ≤ 46) :
    (used &&& (revMarks >>> (46 - x))) = 0 := by
  have hlt : ∀ m ∈ ms, m < x := fun m hm =>
    pairwise_lt_append_lt hl.1 hm (List.mem_cons_self ..)
  apply Nat.eq_of_testBit_eq
  intro d
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hu : used.testBit d with
  | false => rfl
  | true =>
    cases hn : (revMarks >>> (46 - x)).testBit d with
    | false => rfl
    | true =>
      exfalso
      rcases (hUsed d).mp hu with ⟨a, ha, b, hb, hab, hba⟩
      rcases (revMarks_shift_testBit hRev hx46 hlt d).mp hn with ⟨m, hm, hxm⟩
      have heq := validRuler_diff_inj hl
        (List.mem_append_left _ ha) (List.mem_append_left _ hb)
        (List.mem_append_left _ hm) (List.mem_append_right _ (List.mem_cons_self ..))
        hab (hlt m hm) (hba.trans hxm.symm)
      have hbx : b < x := hlt b hb
      omega

/-! ## Soundness of `noRuler` (Search 1 and `Gmin`) -/

/-- Final gap of a list of length `≥ 2` exceeds `y1`. -/
def LastGapGt (y1 : ℕ) (l : List ℕ) : Prop :=
  ∀ hne : l ≠ [], ∀ hne' : l.dropLast ≠ [],
    l.dropLast.getLast hne' + y1 < l.getLast hne

lemma lastGapGt_cons_tail {ms : List ℕ} {x a : ℕ} {r : List ℕ} {y1 : ℕ}
    (hgap : LastGapGt y1 (ms ++ x :: a :: r)) :
    LastGapGt y1 ((ms ++ [x]) ++ a :: r) := by
  simpa [List.append_assoc] using hgap

lemma noRuler_sound {maxL y1 skipRev skipX : ℕ} (hmaxL : maxL ≤ 46)
    (rem : ℕ) (hG : ∀ j, j ≤ rem + 2 → GminBound j) :
    ∀ {ms t : List ℕ} {revMarks used lo hi : ℕ},
      noRuler maxL y1 skipRev skipX rem revMarks used lo hi = true →
      RevMarksExact ms revMarks →
      UsedExact ms used →
      ValidRuler (ms ++ t) →
      t.length = rem + 1 →
      (∀ z ∈ t, z ≤ maxL) →
      (∀ hne : t ≠ [], lo ≤ t.head hne ∧ t.head hne ≤ hi) →
      LastGapGt y1 (ms ++ t) →
      ∃ ms_init : List ℕ, ms ++ t = ms_init ++ [skipX] ∧ RevMarksExact ms_init skipRev := by
  induction rem with
  | zero =>
    intro ms t revMarks used lo hi hno hRev hUsed hl hlen hle hhead _
    match t, hlen with
    | [x], _ =>
      have ⟨hlo, hhi⟩ := hhead (List.cons_ne_nil x [])
      simp only [List.head_cons] at hlo hhi
      simp only [noRuler] at hno
      have hstep := loopRange_sound hno hlo (by omega)
      have hx46 : x ≤ 46 := le_trans (hle x (List.mem_singleton_self x)) hmaxL
      have hland : (used &&& (revMarks >>> (46 - x))) = 0 :=
        land_eq_zero_of_valid hl hRev hUsed hx46
      by_cases hskip : (revMarks == skipRev && x == skipX) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hskip
        rcases hskip with ⟨rfl, rfl⟩
        exact ⟨ms, rfl, hRev⟩
      · simp only [hskip, Bool.false_eq_true, ite_false, hland, bne_self_eq_false] at hstep
  | succ rem' ih =>
    intro ms t revMarks used lo hi hno hRev hUsed hl hlen hle hhead hgap
    match t, hlen with
    | x :: y :: r, hlen' =>
      have hlen_yr : (y :: r).length = rem' + 1 := by simpa using hlen'
      have ⟨hlo, hhi⟩ := hhead (List.cons_ne_nil x (y :: r))
      simp only [List.head_cons] at hlo hhi
      simp only [noRuler] at hno
      have hstep := loopRange_sound hno hlo (by omega)
      have hx_le : x ≤ maxL := hle x (List.mem_cons_self ..)
      have hx46 : x ≤ 46 := le_trans hx_le hmaxL
      have hlt_ms_x : ∀ m ∈ ms, m < x := fun m hm =>
        pairwise_lt_append_lt hl.1 hm (List.mem_cons_self ..)
      have hland : (used &&& (revMarks >>> (46 - x))) = 0 :=
        land_eq_zero_of_valid hl hRev hUsed hx46
      simp only [hland, bne_self_eq_false, Bool.false_eq_true, ite_false] at hstep
      let used' := used ||| (revMarks >>> (46 - x))
      have hUsed' : UsedExact (ms ++ [x]) used' := usedExact_append hRev hUsed hx46 hlt_ms_x
      have hRev' : RevMarksExact (ms ++ [x]) (setBit revMarks (46 - x)) :=
        revMarksExact_append hRev hx46
      have hl_tail : ValidRuler (x :: y :: r) := validRuler_append_right hl
      have hne_tail : x :: y :: r ≠ [] := List.cons_ne_nil _ _
      have hlast_le : (x :: y :: r).getLast hne_tail ≤ maxL :=
        hle _ (List.getLast_mem hne_tail)
      -- 1. gmin (rem' + 2) bound holds for `x :: y :: r`
      have hgmin_ok : ¬ (x + gmin (rem' + 2) > maxL) := by
        have hb := hG (rem' + 2) (by omega) (x :: y :: r) hl_tail (by simpa using hlen') hne_tail
        simp only [List.head_cons] at hb
        omega
      simp only [hgmin_ok, ite_false] at hstep
      -- 2. sumUnused bound holds
      have hsum_ok : ¬ (rem' ≥ 1 ∧ x + sumUnused used' (maxL + 1) 1 (rem' + 1) 0 > maxL) := by
        rintro ⟨_, hgt⟩
        let G : Finset ℕ := (consecGaps x (y :: r)).toFinset
        have hnd : (consecGaps x (y :: r)).Nodup := consecGaps_nodup hl_tail
        have hcardG : G.card = rem' + 1 := by
          rw [List.toFinset_card_of_nodup hnd, consecGaps_length, hlen_yr]
        have hmemG : ∀ g ∈ G, 1 ≤ g ∧ g < 1 + (maxL + 1) ∧ used'.testBit g = false := by
          intro g hg
          rw [List.mem_toFinset] at hg
          rcases consecGaps_mem hl_tail.1 hg with ⟨a, b, ha, hb, hab, rfl⟩
          have hb_le : b ≤ maxL := hle b (List.mem_cons_of_mem x hb)
          refine ⟨by omega, by omega, ?_⟩
          cases hbit : used'.testBit (b - a) with
          | false => rfl
          | true =>
            exfalso
            rcases (hUsed' (b - a)).mp hbit with ⟨u, hu, v, hv, huv, hvu⟩
            have hl_assoc : ValidRuler ((ms ++ [x]) ++ y :: r) := by
              simpa [List.append_assoc] using hl
            have hvb : v < b := pairwise_lt_append_lt hl_assoc.1 hv hb
            have ha_mem : a ∈ ms ++ x :: y :: r := List.mem_append_right _ ha
            have hb_mem : b ∈ ms ++ x :: y :: r := List.mem_append_right _ (List.mem_cons_of_mem x hb)
            have hu_mem : u ∈ ms ++ x :: y :: r := by
              rcases List.mem_append.mp hu with hu | hu
              · exact List.mem_append_left _ hu
              · rw [List.mem_singleton] at hu; subst hu; exact List.mem_append_right _ (List.mem_cons_self ..)
            have hv_mem : v ∈ ms ++ x :: y :: r := by
              rcases List.mem_append.mp hv with hv | hv
              · exact List.mem_append_left _ hv
              · rw [List.mem_singleton] at hv; subst hv; exact List.mem_append_right _ (List.mem_cons_self ..)
            have heq := validRuler_diff_inj hl hu_mem hv_mem ha_mem hb_mem huv hab hvu
            omega
        have hle_sum := sumUnused_le used' (maxL + 1) 1 (rem' + 1) 0 G hcardG hmemG
        have hsum_eq : ∑ g ∈ G, g = (consecGaps x (y :: r)).sum := by
          simpa using List.sum_toFinset id hnd
        have htele := consecGaps_sum hl_tail.1
        omega
      have hsum_bool : (decide (rem' ≥ 1) && decide (x + sumUnused (used ||| (revMarks >>> (46 - x))) (maxL + 1) 1 (rem' + 1) 0 > maxL)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : rem' ≥ 1
        · exact Or.inr fun h2 => hsum_ok ⟨h1, h2⟩
        · exact Or.inl h1
      simp only [hsum_bool, Bool.false_eq_true, ite_false] at hstep
      -- 3. Bounds lo' ≤ y ≤ hi'
      let lo' := if (rem' == 0) then x + y1 + 1 else x + 1
      let hi' := if (rem' == 0) then maxL
        else Nat.min (maxL - gmin (rem' + 1)) (maxL - (y1 + 1) - gmin rem')
      have hxy : x < y := (List.pairwise_cons.mp hl_tail.1).1 y (List.mem_cons_self ..)
      have hlo'_le_y : lo' ≤ y := by
        dsimp only [lo']
        cases rem' with
        | zero =>
          simp only [beq_self_eq_true, ite_true]
          have hr_nil : r = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_yr)
          subst hr_nil
          have hne_all : ms ++ [x, y] ≠ [] := by simp
          have hne_dl : (ms ++ [x, y]).dropLast ≠ [] := by simp
          have hg := hgap hne_all hne_dl
          have hdl_eq : (ms ++ [x, y]).dropLast = ms ++ [x] := by
            have happ : ms ++ [x, y] = (ms ++ [x]) ++ [y] := by simp [List.append_assoc]
            rw [happ, List.dropLast_append_of_ne_nil (List.cons_ne_nil y [])]
            simp
          have hlast_all : (ms ++ [x, y]).getLast hne_all = y := by
            have happ : ms ++ [x, y] = (ms ++ [x]) ++ [y] := by simp [List.append_assoc]
            simp only [happ]
            exact List.getLast_append_singleton ..
          have hlast_dl : (ms ++ [x, y]).dropLast.getLast hne_dl = x := by
            simp [hdl_eq]
          rw [hlast_all, hlast_dl] at hg
          omega
        | succ _ =>
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
          omega
      have hy_le_hi' : y ≤ hi' := by
        dsimp only [hi']
        cases rem' with
        | zero =>
          simp only [beq_self_eq_true, ite_true]
          exact hle y (by simp)
        | succ rem'' =>
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
          have hne_yr : y :: r ≠ [] := List.cons_ne_nil _ _
          have hl_yr : ValidRuler (y :: r) := validRuler_sublist (List.sublist_cons_self x _) hl_tail
          have hlast_yr_le : (y :: r).getLast hne_yr ≤ maxL := hle _ (List.mem_cons_of_mem x (List.getLast_mem hne_yr))
          have hb1 : y + gmin (rem'' + 2) ≤ (y :: r).getLast hne_yr := by
            have := hG (rem'' + 2) (by omega) (y :: r) hl_yr (by omega) hne_yr
            simpa using this
          -- Also dropLast (y :: r) has length rem'' + 1 and ends at secondLast ≤ last - (y1 + 1)
          have hr_ne : r ≠ [] := by
            intro hr0; rw [hr0] at hlen_yr; simp at hlen_yr
          have hne_yr_dl : (y :: r).dropLast ≠ [] := by
            cases r with
            | nil => exact absurd rfl hr_ne
            | cons _ _ => simp
          have hlen_dl : (y :: r).dropLast.length = rem'' + 1 := by
            rw [List.length_dropLast, hlen_yr]; omega
          have hhead_dl : (y :: r).dropLast.head hne_yr_dl = y := by
            cases r with
            | nil => exact absurd rfl hr_ne
            | cons _ _ => simp
          have hb2 : y + gmin (rem'' + 1) ≤ (y :: r).dropLast.getLast hne_yr_dl := by
            have := hG (rem'' + 1) (by omega) (y :: r).dropLast (validRuler_dropLast hl_yr) hlen_dl hne_yr_dl
            rwa [hhead_dl] at this
          have hgap_yr : (y :: r).dropLast.getLast hne_yr_dl + y1 < (y :: r).getLast hne_yr := by
            have hne_all : ms ++ x :: y :: r ≠ [] := by simp
            have hne_all_dl : (ms ++ x :: y :: r).dropLast ≠ [] := by simp
            have hg := hgap hne_all hne_all_dl
            have hlast_eq : (ms ++ x :: y :: r).getLast hne_all = (y :: r).getLast hne_yr := by
              rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x (y :: r)),
                List.getLast_cons hne_yr]
            have hdl_eq : (ms ++ x :: y :: r).dropLast = (ms ++ [x]) ++ (y :: r).dropLast := by
              rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil x (y :: r))]
              cases r with
              | nil => exact absurd rfl hr_ne
              | cons _ _ => simp [List.append_assoc]
            have hdl_last : (ms ++ x :: y :: r).dropLast.getLast hne_all_dl =
                (y :: r).dropLast.getLast hne_yr_dl := by
              simp only [hdl_eq]
              exact List.getLast_append_of_ne_nil _ hne_yr_dl
            rw [hlast_eq, hdl_last] at hg
            exact hg
          have hle1 : y ≤ maxL - gmin (rem'' + 2) := by omega
          have hle2 : y ≤ maxL - (y1 + 1) - gmin (rem'' + 1) := by omega
          exact le_min hle1 hle2
      have hnot_gt : ¬ (lo' > hi') := by omega
      dsimp only [lo', hi'] at hnot_gt
      simp only [hnot_gt, ite_false] at hstep
      have hih := ih (ms := ms ++ [x]) (t := y :: r) (revMarks := setBit revMarks (46 - x))
        (used := used') (lo := lo') (hi := hi')
        (fun j hj => hG j (by omega)) hstep hRev' hUsed'
        (by simpa [List.append_assoc] using hl) hlen_yr
        (fun z hz => hle z (List.mem_cons_of_mem x hz))
        (fun _ => ⟨hlo'_le_y, hy_le_hi'⟩)
        (lastGapGt_cons_tail hgap)
      simpa [List.append_assoc] using hih

/-! ## Wrapper Lemmas for `checkSlice` and `checkRangeY1` -/

lemma init_revMarksExact {y1 : ℕ} (hy1 : y1 ≤ 46) :
    RevMarksExact [0, y1] ((1 <<< 46) ||| (1 <<< (46 - y1))) := by
  refine ⟨fun m hm => ?_, fun k => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> omega
  · rw [Nat.testBit_or, Bool.or_eq_true, one_shiftLeft_testBit, one_shiftLeft_testBit,
      decide_eq_true_eq, decide_eq_true_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
    · rintro ⟨hk, h0 | hy⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

lemma init_usedExact {y1 : ℕ} (hy1 : 0 < y1) :
    UsedExact [0, y1] (1 <<< y1) := by
  intro d
  rw [one_shiftLeft_testBit, decide_eq_true_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro rfl
    exact ⟨0, Or.inl rfl, d, Or.inr rfl, hy1, by omega⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

lemma checkSlice_sound {K maxL y1 skipRev skipX lo2 hi2 : ℕ}
    (hK : 4 ≤ K) (hmaxL : maxL ≤ 46)
    (hG : ∀ j, j ≤ K - 1 → GminBound j)
    (hcheck : checkSlice K maxL y1 skipRev skipX lo2 hi2 = true)
    {t : List ℕ} (hl : ValidRuler (0 :: y1 :: t))
    (hlen : (0 :: y1 :: t).length = K)
    (hle : ∀ z ∈ (0 :: y1 :: t), z ≤ maxL)
    (hhead : ∀ hne : t ≠ [], lo2 ≤ t.head hne ∧ t.head hne ≤ hi2)
    (hgap : LastGapGt y1 (0 :: y1 :: t)) :
    ∃ ms_init : List ℕ, (0 :: y1 :: t) = ms_init ++ [skipX] ∧ RevMarksExact ms_init skipRev := by
  have ht_ne : t ≠ [] := by
    intro ht0; rw [ht0] at hlen; simp at hlen; omega
  have ⟨hlo2, hhi2⟩ := hhead ht_ne
  have hnot_gt : ¬ (lo2 > hi2) := by omega
  unfold checkSlice at hcheck
  simp only [hnot_gt, ite_false] at hcheck
  have hy1_pos : 0 < y1 := (List.pairwise_cons.mp hl.1).1 y1 (List.mem_cons_self ..)
  have hy1_46 : y1 ≤ 46 := le_trans (hle y1 (by simp)) hmaxL
  have hlen_t : t.length = (K - 3) + 1 := by simp at hlen; omega
  have hms : ([0, y1] ++ t) = 0 :: y1 :: t := rfl
  exact noRuler_sound hmaxL (K - 3) (fun j hj => hG j (by omega)) hcheck
    (init_revMarksExact hy1_46) (init_usedExact hy1_pos)
    (by simpa [hms] using hl) hlen_t
    (fun z hz => hle z (List.mem_cons_of_mem 0 (List.mem_cons_of_mem y1 hz)))
    hhead (by simpa [hms] using hgap)

lemma normalized_y1_y2_bounds {K maxL y1 : ℕ} {t : List ℕ}
    (hK : 4 ≤ K) (hG_km2 : GminBound (K - 2)) (hG_km3 : GminBound (K - 3))
    (hl : ValidRuler (0 :: y1 :: t))
    (hlen : (0 :: y1 :: t).length = K)
    (hle : ∀ z ∈ (0 :: y1 :: t), z ≤ maxL)
    (hgap : LastGapGt y1 (0 :: y1 :: t)) :
    (1 ≤ y1 ∧ y1 ≤ (maxL - gmin (K - 2) - 1) / 2) ∧
    ∀ hne : t ≠ [],
      y1 + 1 ≤ t.head hne ∧
      t.head hne ≤ Nat.min (maxL - gmin (K - 2)) (maxL - (y1 + 1) - gmin (K - 3)) := by
  have hy1_pos : 0 < y1 := (List.pairwise_cons.mp hl.1).1 y1 (List.mem_cons_self ..)
  have ht_ne : t ≠ [] := by intro ht0; rw [ht0] at hlen; simp at hlen; omega
  have hlen_t : t.length = K - 2 := by simp at hlen; omega
  have hne_all : 0 :: y1 :: t ≠ [] := List.cons_ne_nil _ _
  have hne_dl : (0 :: y1 :: t).dropLast ≠ [] := by
    cases t with
    | nil => exact absurd rfl ht_ne
    | cons _ _ => simp
  have hlast_le : (0 :: y1 :: t).getLast hne_all ≤ maxL := hle _ (List.getLast_mem hne_all)
  have hgap_ineq := hgap hne_all hne_dl
  -- dropLast (y1 :: t) has length K - 2 and starts at y1
  have hne_y1t_dl : (y1 :: t).dropLast ≠ [] := by
    cases t with
    | nil => exact absurd rfl ht_ne
    | cons _ _ => simp
  have hlen_y1t_dl : (y1 :: t).dropLast.length = K - 2 := by
    rw [List.length_dropLast]; simp at hlen ⊢; omega
  have hl_y1t : ValidRuler (y1 :: t) := validRuler_sublist (List.sublist_cons_self 0 _) hl
  have hhead_y1t_dl : (y1 :: t).dropLast.head hne_y1t_dl = y1 := by
    cases t with
    | nil => exact absurd rfl ht_ne
    | cons _ _ => simp
  have hb_y1 : y1 + gmin (K - 2) ≤ (y1 :: t).dropLast.getLast hne_y1t_dl := by
    have := hG_km2 (y1 :: t).dropLast (validRuler_dropLast hl_y1t) hlen_y1t_dl hne_y1t_dl
    rwa [hhead_y1t_dl] at this
  have hdl_last_eq : (0 :: y1 :: t).dropLast.getLast hne_dl = (y1 :: t).dropLast.getLast hne_y1t_dl := by
    cases t with
    | nil => exact absurd rfl ht_ne
    | cons a r =>
      have : (0 :: y1 :: a :: r).dropLast = 0 :: (y1 :: a :: r).dropLast := rfl
      simp only [this]
      exact List.getLast_cons hne_y1t_dl
  have hlast_eq_y1t : (0 :: y1 :: t).getLast hne_all = (y1 :: t).getLast (List.cons_ne_nil y1 t) :=
    List.getLast_cons (List.cons_ne_nil y1 t)
  have hy1_upper : y1 ≤ (maxL - gmin (K - 2) - 1) / 2 := by
    rw [hdl_last_eq] at hgap_ineq
    omega
  refine ⟨⟨hy1_pos, hy1_upper⟩, fun hne => ?_⟩
  have hy1_lt_y2 : y1 < t.head hne :=
    (List.pairwise_cons.mp hl_y1t.1).1 (t.head hne) (List.head_mem hne)
  -- Bound 1: t has length K - 2
  have hl_t : ValidRuler t := validRuler_sublist (List.sublist_cons_self y1 t) hl_y1t
  have hlast_t_eq : (0 :: y1 :: t).getLast hne_all = t.getLast hne := by
    rw [hlast_eq_y1t, List.getLast_cons hne]
  have hb_t1 : t.head hne + gmin (K - 2) ≤ t.getLast hne := hG_km2 t hl_t hlen_t hne
  -- Bound 2: dropLast t has length K - 3
  have ht_dl_ne : t.dropLast ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [List.length_dropLast, hlen_t] at this
    simp at this
    omega
  have hhead_t_dl : t.dropLast.head ht_dl_ne = t.head hne := by
    cases t with
    | nil => exact absurd rfl hne
    | cons a r =>
      cases r with
      | nil => simp at ht_dl_ne
      | cons _ _ => simp
  have hb_t2 : t.head hne + gmin (K - 3) ≤ t.dropLast.getLast ht_dl_ne := by
    have := hG_km3 t.dropLast (validRuler_dropLast hl_t) (by rw [List.length_dropLast, hlen_t]; omega) ht_dl_ne
    rwa [hhead_t_dl] at this
  have hdl_t_eq : (y1 :: t).dropLast.getLast hne_y1t_dl = t.dropLast.getLast ht_dl_ne := by
    cases t with
    | nil => exact absurd rfl hne
    | cons a r =>
      cases r with
      | nil => simp at ht_dl_ne
      | cons b r' =>
        have : (y1 :: a :: b :: r').dropLast = y1 :: (a :: b :: r').dropLast := rfl
        simp only [this]
        exact List.getLast_cons ht_dl_ne
  rw [hdl_last_eq, hdl_t_eq, hlast_t_eq] at hgap_ineq
  rw [hlast_t_eq] at hlast_le
  refine ⟨by omega, le_min (by omega) (by omega)⟩

/-- Reduce any `K`-mark valid ruler (`K ≥ 3`) to a normalized one (`0 :: y1 :: t`) with `LastGapGt y1`. -/
lemma exists_normalized_ruler {K maxL : ℕ} (hK : 3 ≤ K) {l : List ℕ}
    (hl : ValidRuler l) (hlen : l.length = K)
    (hspan : ∀ hne : l ≠ [], l.getLast hne - l.head hne ≤ maxL) :
    ∃ (y1 : ℕ) (t : List ℕ),
      ValidRuler (0 :: y1 :: t) ∧
      (0 :: y1 :: t).length = K ∧
      (∀ z ∈ (0 :: y1 :: t), z ≤ maxL) ∧
      LastGapGt y1 (0 :: y1 :: t) ∧
      ((0 :: y1 :: t) = l.map (· - l.head (by intro h; rw [h] at hlen; simp at hlen; omega)) ∨
       (0 :: y1 :: t) = (l.map (· - l.head (by intro h; rw [h] at hlen; simp at hlen; omega))).reverse.map
         ((l.getLast (by intro h; rw [h] at hlen; simp at hlen; omega) -
           l.head (by intro h; rw [h] at hlen; simp at hlen; omega)) - ·)) := by
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  let a := l.head hne
  let L := l.getLast hne - a
  have ha_le : ∀ x ∈ l, a ≤ x := fun x hx => pairwise_lt_head_le hl.1 hne hx
  have hL_le : L ≤ maxL := hspan hne
  let l1 := l.map (· - a)
  have hl1 : ValidRuler l1 := validRuler_map_sub hl ha_le
  have hl1_len : l1.length = K := by simp [l1, hlen]
  have hl1_le : ∀ z ∈ l1, z ≤ L := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hx_last := pairwise_lt_le_getLast hl.1 hne hx
    have ha_x := ha_le x hx
    omega
  have hl1_head0 : l1.head (by intro h; rw [h] at hl1_len; simp at hl1_len; omega) = 0 := by
    cases l with
    | nil => exact absurd rfl hne
    | cons h t => simp [l1, a]
  have hl1_lastL : l1.getLast (by intro h; rw [h] at hl1_len; simp at hl1_len; omega) = L := by
    simp [l1, L, List.getLast_map]
  -- Write l1 = 0 :: b :: rest and compare first gap b with last gap L - secondLast
  have hne1 : l1 ≠ [] := by intro h; rw [h] at hl1_len; simp at hl1_len; omega
  have hdl1_ne : l1.dropLast ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [List.length_dropLast, hl1_len] at this; simp at this; omega
  match hm : l1 with
  | [] => exact absurd hm hne1
  | [_] => rw [hm] at hl1_len; simp at hl1_len; omega
  | [_, _] => rw [hm] at hl1_len; simp at hl1_len; omega
  | z0 :: b :: c :: rest =>
    have hz0 : z0 = 0 := by
      have := hl1_head0
      simp only [hm, List.head_cons] at this
      exact this
    subst hz0
    let sLast := l1.dropLast.getLast hdl1_ne
    have hsLast_mem : sLast ∈ l1 := List.dropLast_subset l1 (List.getLast_mem hdl1_ne)
    have hL_mem : L ∈ l1 := hl1_lastL ▸ List.getLast_mem hne1
    have h0_mem : 0 ∈ l1 := by simp [hm]
    have hb_mem : b ∈ l1 := by simp [hm]
    have h0b : 0 < b := by
      have hp := hl1.1; rw [hm] at hp
      exact (List.pairwise_cons.mp hp).1 b (List.mem_cons_self ..)
    have hb_le_sLast : b < sLast ∨ b = sLast := by
      have hne_b : b :: (c :: rest).dropLast ≠ [] := List.cons_ne_nil _ _
      have hsLast_gt0 : 0 < sLast := by
        have hp := hl1.1; rw [hm] at hp
        have hmem_rest : sLast ∈ b :: (c :: rest).dropLast := by
          have : l1.dropLast = 0 :: b :: (c :: rest).dropLast := by simp [hm]
          have hmem' : sLast ∈ l1.dropLast := List.getLast_mem hdl1_ne
          rw [this] at hmem'
          have hne_0 : sLast ≠ 0 := by
            have hlast_dl : sLast = (b :: (c :: rest).dropLast).getLast hne_b := by
              dsimp only [sLast]
              simp only [this]
              exact List.getLast_cons hne_b
            rw [hlast_dl]
            have hmem2 : (b :: (c :: rest).dropLast).getLast hne_b ∈ b :: (c :: rest).dropLast :=
              List.getLast_mem hne_b
            rcases List.mem_cons.mp hmem2 with h | h
            · rw [h]; omega
            · have hc_mem : (b :: (c :: rest).dropLast).getLast hne_b ∈ c :: rest :=
                List.dropLast_subset _ h
              have h0_lt := (List.pairwise_cons.mp hp).1 _ (List.mem_cons_of_mem b hc_mem)
              omega
          exact (List.mem_cons.mp hmem').resolve_left hne_0
        have hp2 := (List.pairwise_cons.mp hp).2
        rcases List.mem_cons.mp hmem_rest with h | h
        · rw [h]; exact h0b
        · have hmem3 := List.dropLast_subset _ h
          exact lt_trans h0b ((List.pairwise_cons.mp hp2).1 _ hmem3)
      have hp := hl1.1; rw [hm] at hp
      have hdl_eq : l1.dropLast = 0 :: b :: (c :: rest).dropLast := by simp [hm]
      have hlast_dl : sLast = (b :: (c :: rest).dropLast).getLast hne_b := by
        dsimp only [sLast]; simp only [hdl_eq]; exact List.getLast_cons hne_b
      have hsub_dl : (b :: (c :: rest).dropLast).Pairwise (· < ·) :=
        ((List.pairwise_cons.mp hp).2).sublist (List.Sublist.cons_cons b (List.dropLast_sublist _))
      have hle_b := pairwise_lt_head_le hsub_dl hne_b (List.getLast_mem hne_b)
      simp only [List.head_cons] at hle_b
      rw [← hlast_dl] at hle_b
      exact lt_or_eq_of_le hle_b
    have hsLast_lt_L : sLast < L := by
      have hsplit : l1 = l1.dropLast ++ [L] := by
        rw [← hl1_lastL]
        exact (List.dropLast_append_getLast hne1).symm
      have hp := hl1.1
      rw [hsplit] at hp
      exact pairwise_lt_append_lt hp (List.getLast_mem hdl1_ne) (List.mem_singleton_self L)
    have hgap_ne : b ≠ L - sLast := by
      intro heq
      have h0_lt_sLast : 0 < sLast := by omega
      have hdiff := validRuler_diff_inj hl1 h0_mem hb_mem hsLast_mem hL_mem h0b hsLast_lt_L
        (by omega : b - 0 = L - sLast)
      omega
    by_cases hlt : b < L - sLast
    · refine ⟨b, c :: rest, hm ▸ hl1, hm ▸ hl1_len, fun z hz => le_trans (hl1_le z (hm ▸ hz)) hL_le, ?_, Or.inl hm.symm⟩
      intro hne_m hne_dl_m
      have h1 : (0 :: b :: c :: rest).getLast hne_m = L := by simpa [hm] using hl1_lastL
      have h2 : (0 :: b :: c :: rest).dropLast.getLast hne_dl_m = sLast := by simp [sLast, hm]
      rw [h1, h2]
      omega
    · have hgt : L - sLast < b := by omega
      let l2 := l1.reverse.map (L - ·)
      have hl2 : ValidRuler l2 := validRuler_reverse_map_sub hl1 hl1_le
      have hl2_len : l2.length = K := by simp [l2, hl1_len]
      have hl2_le : ∀ z ∈ l2, z ≤ maxL := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        omega
      -- Compute l2 = 0 :: (L - sLast) :: ... with dropLast ending at L - b and getLast = L!
      have hsplit1 : l1 = l1.dropLast ++ [L] := by
        rw [← hl1_lastL]; exact (List.dropLast_append_getLast hne1).symm
      have hsplit2 : l1.dropLast = l1.dropLast.dropLast ++ [sLast] :=
        (List.dropLast_append_getLast hdl1_ne).symm
      have hrev : l1.reverse = L :: sLast :: l1.dropLast.dropLast.reverse := by
        conv_lhs => rw [hsplit1, hsplit2]
        simp [List.reverse_append, List.append_assoc]
      have hl2_eq : l2 = 0 :: (L - sLast) :: (l1.dropLast.dropLast.reverse.map (L - ·)) := by
        dsimp only [l2]
        rw [hrev]
        simp
      refine ⟨L - sLast, l1.dropLast.dropLast.reverse.map (L - ·), hl2_eq ▸ hl2, hl2_eq ▸ hl2_len,
        fun z hz => hl2_le z (hl2_eq ▸ hz), ?_, Or.inr hl2_eq.symm⟩
      intro hne2 hne2_dl
      have hne2' : l2 ≠ [] := hl2_eq ▸ hne2
      have hne2_dl' : l2.dropLast ≠ [] := hl2_eq ▸ hne2_dl
      have hlast2 : l2.getLast hne2' = L := by
        dsimp only [l2]
        rw [List.getLast_map, List.getLast_reverse]
        simp [hm]
      have hdl2_last : l2.dropLast.getLast hne2_dl' = L - b := by
        have hl1_rev_eq : l1.reverse = (b :: c :: rest).reverse ++ [0] := by
          rw [hm]; simp
        have hl2_append : l2 = ((b :: c :: rest).reverse.map (L - ·)) ++ [L] := by
          dsimp only [l2]; rw [hl1_rev_eq]; simp
        have hdl2 : l2.dropLast = (b :: c :: rest).reverse.map (L - ·) := by
          rw [hl2_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil L [])]
          simp
        have hne_bcr : ((b :: c :: rest).reverse.map (L - ·)) ≠ [] := by simp
        simp only [hdl2]
        rw [List.getLast_map, List.getLast_reverse]
        rfl
      have h1 : (0 :: (L - sLast) :: l1.dropLast.dropLast.reverse.map (L - ·)).getLast hne2 = L := by
        simpa [hl2_eq] using hlast2
      have h2 : (0 :: (L - sLast) :: l1.dropLast.dropLast.reverse.map (L - ·)).dropLast.getLast hne2_dl = L - b := by
        simpa [hl2_eq] using hdl2_last
      rw [h1, h2]
      omega

lemma gminBound_of_checkRangeY1 {K : ℕ} (hK : 4 ≤ K) (hmaxL : gmin K - 1 ≤ 46)
    (hG : ∀ j, j ≤ K - 1 → GminBound j)
    (hcheck : ∀ y1, 1 ≤ y1 → y1 ≤ (gmin K - 1 - gmin (K - 2) - 1) / 2 →
      checkSlice K (gmin K - 1) y1 0 0 (y1 + 1)
        (Nat.min (gmin K - 1 - gmin (K - 2)) (gmin K - 1 - (y1 + 1) - gmin (K - 3))) = true) :
    GminBound K := by
  intro l hl hlen hne
  by_contra hlt
  have hspan : ∀ hne' : l ≠ [], l.getLast hne' - l.head hne' ≤ gmin K - 1 := by
    intro hne'; omega
  rcases exists_normalized_ruler (by omega : 3 ≤ K) hl hlen hspan with
    ⟨y1, t, hnorm, hnorm_len, hnorm_le, hgap, _⟩
  have ⟨⟨hy1_lo, hy1_hi⟩, hy2_bds⟩ :=
    normalized_y1_y2_bounds hK (hG (K - 2) (by omega)) (hG (K - 3) (by omega))
      hnorm hnorm_len hnorm_le hgap
  rcases checkSlice_sound hK hmaxL hG (hcheck y1 hy1_lo hy1_hi)
      hnorm hnorm_len hnorm_le hy2_bds hgap with ⟨ms_init, hms_eq, hRev0⟩
  have h0_in : 0 ∈ ms_init := by
    have : (0 :: y1 :: t).length = K := hnorm_len
    cases ms_init with
    | nil =>
      rw [List.nil_append] at hms_eq
      have := congrArg List.length hms_eq
      simp at this
    | cons a r =>
      have := List.cons.inj hms_eq
      rw [← this.1]
      exact List.mem_cons_self ..
  have h46 := (hRev0.2 46).mpr ⟨le_rfl, by simpa using h0_in⟩
  simp at h46

lemma checkRangeY1_mem {K maxL lo1 hi1 y1 : ℕ}
    (h : checkRangeY1 K maxL lo1 hi1 = true) (hlo : lo1 ≤ y1) (hhi : y1 ≤ hi1) :
    checkSlice K maxL y1 0 0 (y1 + 1)
      (Nat.min (maxL - gmin (K - 2)) (maxL - (y1 + 1) - gmin (K - 3))) = true := by
  unfold checkRangeY1 at h
  have hnot_gt : ¬ (lo1 > hi1) := by omega
  simp only [hnot_gt, ite_false] at h
  exact loopRange_sound h hlo (by omega)

/-! ## Uniqueness Identification for `targetRevMask` -/

lemma targetRevMask_iff (k : ℕ) :
    targetRevMask.testBit k = true ↔
      k ≤ 46 ∧ (46 - k) ∈ ([0, 1, 5, 12, 25, 27, 35, 41] : List ℕ) := by
  by_cases hk : k ≤ 46
  · revert k
    decide
  · have hlt : targetRevMask < 2 ^ 47 := by decide
    have hf : targetRevMask.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hf, hk]

lemma eq_target_ruler_of_revMarksExact {ms_init : List ℕ}
    (hp : ms_init.Pairwise (· < ·)) (hRev : RevMarksExact ms_init targetRevMask) :
    ms_init = [0, 1, 5, 12, 25, 27, 35, 41] := by
  apply pairwise_lt_eq_of_mem_iff hp (by decide)
  intro x
  constructor
  · intro hx
    have hx46 : x ≤ 46 := hRev.1 x hx
    have htb : targetRevMask.testBit (46 - x) = true := (hRev.2 (46 - x)).mpr ⟨by omega, by simpa [Nat.sub_sub_self hx46] using hx⟩
    have hiff := (targetRevMask_iff (46 - x)).mp htb
    simpa [Nat.sub_sub_self hx46] using hiff.2
  · intro hx
    have hx46 : x ≤ 46 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have htb : targetRevMask.testBit (46 - x) = true :=
      (targetRevMask_iff (46 - x)).mpr ⟨by omega, by simpa [Nat.sub_sub_self hx46] using hx⟩
    have hmem := ((hRev.2 (46 - x)).mp htb).2
    simpa [Nat.sub_sub_self hx46] using hmem

/-! ## Soundness of `noRulerFixedEnd` (Search 2: Fixed Endpoints `1` and `46`) -/

lemma init_revMarksExact_one : RevMarksExact [1] (1 <<< 45) := by
  refine ⟨fun m hm => by rw [List.mem_singleton] at hm; omega, fun k => ?_⟩
  rw [one_shiftLeft_testBit, decide_eq_true_eq, List.mem_singleton]
  omega

lemma init_usedExact46_one : UsedExact46 [1] (1 <<< 45) := by
  intro d
  rw [one_shiftLeft_testBit, decide_eq_true_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro rfl
    exact ⟨1, Or.inr rfl, 46, Or.inl rfl, by omega, by omega⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

lemma allowR1Mask_iff (k : ℕ) :
    allowR1Mask.testBit k = true ↔
      1 ≤ k ∧ k ≤ 46 ∧ k ∉ ([2, 3, 4, 8, 15, 28, 30, 38, 44] : List ℕ) := by
  by_cases hk : k ≤ 46
  · revert k
    decide
  · have hlt : allowR1Mask < 2 ^ 47 := by decide
    have hf : allowR1Mask.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hf, hk]

lemma usedExact46_append {ms : List ℕ} {revMarks used x : ℕ}
    (hRev : RevMarksExact ms revMarks) (hUsed : UsedExact46 ms used)
    (hx46 : x < 46) (hlt : ∀ m ∈ ms, m < x) :
    UsedExact46 (ms ++ [x]) (used ||| setBit (revMarks >>> (46 - x)) (46 - x)) := by
  intro d
  rw [Nat.testBit_or, Bool.or_eq_true, hUsed d, setBit_testBit, Bool.or_eq_true,
    decide_eq_true_eq, revMarks_shift_testBit hRev (le_of_lt hx46) hlt d]
  constructor
  · rintro (⟨a, ha, b, hb, hab, rfl⟩ | (⟨m, hm, rfl⟩ | rfl))
    · refine ⟨a, ?_, b, ?_, hab, rfl⟩
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem 46 (List.mem_append_left _ ha')
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem 46 (List.mem_append_left _ hb')
    · exact ⟨m, List.mem_cons_of_mem 46 (List.mem_append_left _ hm),
        x, List.mem_cons_of_mem 46 (List.mem_append_right _ (List.mem_singleton_self x)),
        hlt m hm, rfl⟩
    · exact ⟨x, List.mem_cons_of_mem 46 (List.mem_append_right _ (List.mem_singleton_self x)),
        46, List.mem_cons_self .., hx46, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · rcases List.mem_append.mp hb' with hb'' | hb''
        · have := hlt b hb''; omega
        · rw [List.mem_singleton] at hb''; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rcases List.mem_append.mp ha' with ha'' | ha''
        · exact Or.inl ⟨a, List.mem_cons_of_mem 46 ha'', 46, List.mem_cons_self .., hab, rfl⟩
        · rw [List.mem_singleton] at ha''; subst ha''; exact Or.inr (Or.inr rfl)
      · rcases List.mem_append.mp ha' with ha'' | ha'' <;>
          rcases List.mem_append.mp hb' with hb'' | hb''
        · exact Or.inl ⟨a, List.mem_cons_of_mem 46 ha'', b, List.mem_cons_of_mem 46 hb'', hab, rfl⟩
        · rw [List.mem_singleton] at hb''; subst hb''; exact Or.inr (Or.inl ⟨a, ha'', rfl⟩)
        · rw [List.mem_singleton] at ha''; subst ha''; have := hlt b hb''; omega
        · rw [List.mem_singleton] at ha'' hb''; omega

lemma noRulerFixedEnd_sound (hG : ∀ j, j ≤ 8 → GminBound j) (remInt : ℕ) (hrem : remInt ≤ 7) :
    ∀ {ms t : List ℕ} {revMarks used lo hi : ℕ},
      noRulerFixedEnd remInt revMarks used lo hi = true →
      RevMarksExact ms revMarks →
      UsedExact46 ms used →
      ValidRuler (ms ++ t ++ [46]) →
      t.length = remInt →
      (∀ z ∈ t, allowR1Mask.testBit z = true) →
      (∀ hne : t ≠ [], lo ≤ t.head hne ∧ t.head hne ≤ hi) →
      False := by
  induction remInt with
  | zero =>
    intro ms t revMarks used lo hi hno _ _ _ _ _ _
    simp [noRulerFixedEnd] at hno
  | succ rem' ih =>
    intro ms t revMarks used lo hi hno hRev hUsed hl hlen hallow hhead
    match t, hlen with
    | x :: rest, hlen' =>
      have hlen_rest : rest.length = rem' := by simpa using hlen'
      have ⟨hlo, hhi⟩ := hhead (List.cons_ne_nil x rest)
      simp only [List.head_cons] at hlo hhi
      simp only [noRulerFixedEnd] at hno
      have hstep := loopRange_sound hno hlo (by omega)
      -- 1. allowR1Mask check passes
      have hax : hasBit allowR1Mask x = true := by
        rw [hasBit_eq_testBit]
        exact hallow x (List.mem_cons_self ..)
      simp only [hax, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
      -- Useful order facts from ValidRuler (ms ++ (x :: rest) ++ [46])
      have hl_assoc : ValidRuler (ms ++ (x :: (rest ++ [46]))) := by
        simpa [List.append_assoc] using hl
      have hlt_ms_x : ∀ m ∈ ms, m < x := fun m hm =>
        pairwise_lt_append_lt hl_assoc.1 hm (List.mem_cons_self ..)
      have hl_tail : ValidRuler (x :: (rest ++ [46])) := validRuler_append_right hl_assoc
      have hx46 : x < 46 := (List.pairwise_cons.mp hl_tail.1).1 46 (by simp)
      -- 2. Check hasBit nd1 (46 - x) = false
      let nd1 := revMarks >>> (46 - x)
      have hnd1_false : hasBit nd1 (46 - x) = false := by
        rw [hasBit_eq_testBit]
        cases h : nd1.testBit (46 - x) with
        | false => rfl
        | true =>
          exfalso
          rcases (revMarks_shift_testBit hRev (le_of_lt hx46) hlt_ms_x (46 - x)).mp h with ⟨m, hm, hxm⟩
          have hmx : m < x := hlt_ms_x m hm
          have hsum : x + x = m + 46 := by omega
          have hm_mem : m ∈ ms ++ x :: (rest ++ [46]) := List.mem_append_left _ hm
          have hx_mem : x ∈ ms ++ x :: (rest ++ [46]) := List.mem_append_right _ (List.mem_cons_self ..)
          have h46_mem : 46 ∈ ms ++ x :: (rest ++ [46]) := List.mem_append_right _ (by simp)
          rcases hl_assoc.2 x hx_mem x hx_mem m hm_mem 46 h46_mem hsum with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      dsimp only [nd1] at hnd1_false
      simp only [hnd1_false, Bool.false_eq_true, ite_false] at hstep
      -- 3. Check (used &&& nd) = 0
      let nd := setBit nd1 (46 - x)
      have hland : (used &&& nd) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro d
        rw [Nat.testBit_and, Nat.zero_testBit]
        cases hu : used.testBit d with
        | false => rfl
        | true =>
          cases hn : nd.testBit d with
          | false => rfl
          | true =>
            exfalso
            rcases (hUsed d).mp hu with ⟨a, ha, b, hb, hab, hba⟩
            have hmem_46ms : ∀ u ∈ (46 :: ms), u ∈ ms ++ x :: (rest ++ [46]) := by
              intro u hu'
              rcases List.mem_cons.mp hu' with rfl | hu''
              · exact List.mem_append_right _ (by simp)
              · exact List.mem_append_left _ hu''
            have hx_mem : x ∈ ms ++ x :: (rest ++ [46]) := List.mem_append_right _ (List.mem_cons_self ..)
            have h46_mem : 46 ∈ ms ++ x :: (rest ++ [46]) := List.mem_append_right _ (by simp)
            have hx_not_in : ∀ u ∈ (46 :: ms), u ≠ x := by
              intro u hu'
              rcases List.mem_cons.mp hu' with rfl | hu''
              · omega
              · have := hlt_ms_x u hu''; omega
            rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hn
            rcases hn with hn1 | rfl
            · rcases (revMarks_shift_testBit hRev (le_of_lt hx46) hlt_ms_x d).mp hn1 with ⟨m, hm, hxm⟩
              have heq := validRuler_diff_inj hl_assoc (hmem_46ms a ha) (hmem_46ms b hb)
                (List.mem_append_left _ hm) hx_mem hab (hlt_ms_x m hm) (hba.trans hxm.symm)
              exact hx_not_in b hb heq.2
            · have heq := validRuler_diff_inj hl_assoc (hmem_46ms a ha) (hmem_46ms b hb)
                hx_mem h46_mem hab hx46 hba
              exact hx_not_in a ha heq.1
      dsimp only [nd, nd1] at hland
      simp only [hland, bne_self_eq_false, Bool.false_eq_true, ite_false] at hstep
      -- 4. Case split on rem'
      cases rem' with
      | zero =>
        simp only [beq_self_eq_true, ite_true] at hstep
        cases hstep
      | succ rem'' =>
        simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false] at hstep
        let used' := used ||| nd
        have hUsed' : UsedExact46 (ms ++ [x]) used' := usedExact46_append hRev hUsed hx46 hlt_ms_x
        have hRev' : RevMarksExact (ms ++ [x]) (setBit revMarks (46 - x)) :=
          revMarksExact_append hRev (le_of_lt hx46)
        -- 4a. gmin (rem'' + 3) bound for `x :: rest ++ [46]`
        have hne_tail : x :: (rest ++ [46]) ≠ [] := List.cons_ne_nil _ _
        have hlast_tail : (x :: (rest ++ [46])).getLast hne_tail = 46 := by
          have happ : x :: (rest ++ [46]) = (x :: rest) ++ [46] := rfl
          simp only [happ]
          exact List.getLast_append_singleton ..
        have hgmin_ok : ¬ (x + gmin (rem'' + 3) > 46) := by
          have hb := hG (rem'' + 3) (by omega) (x :: (rest ++ [46])) hl_tail
            (by simp [hlen_rest]) hne_tail
          rw [hlast_tail] at hb
          simp only [List.head_cons] at hb
          omega
        simp only [hgmin_ok, ite_false] at hstep
        -- 4b. sumUnused bound for consecutive gaps of `x :: rest ++ [46]`
        have hrest_ne : rest ≠ [] := by intro h0; rw [h0] at hlen_rest; simp at hlen_rest
        have hsum_ok : ¬ (x + sumUnused used' 46 1 (rem'' + 2) 0 > 46) := by
          intro hgt
          let G : Finset ℕ := (consecGaps x (rest ++ [46])).toFinset
          have hnd : (consecGaps x (rest ++ [46])).Nodup := consecGaps_nodup hl_tail
          have hcardG : G.card = rem'' + 2 := by
            rw [List.toFinset_card_of_nodup hnd, consecGaps_length, List.length_append, hlen_rest]
            simp
          have hmemG : ∀ g ∈ G, 1 ≤ g ∧ g < 1 + 46 ∧ used'.testBit g = false := by
            intro g hg
            rw [List.mem_toFinset] at hg
            rcases consecGaps_mem_interior hrest_ne hl_tail.1 hg with ⟨a, b, ha, hb, hab, rfl, hint⟩
            have hb_le : b ≤ 46 := by
              have := pairwise_lt_le_getLast hl_tail.1 hne_tail (List.mem_cons_of_mem x hb)
              rwa [hlast_tail] at this
            refine ⟨by omega, by omega, ?_⟩
            cases hbit : used'.testBit (b - a) with
            | false => rfl
            | true =>
              exfalso
              rcases (hUsed' (b - a)).mp hbit with ⟨u, hu, v, hv, huv, hvu⟩
              have hl_assoc2 : ValidRuler ((ms ++ [x]) ++ rest ++ [46]) := by
                simpa [List.append_assoc] using hl
              have hmem_all : ∀ w ∈ (46 :: (ms ++ [x])), w ∈ (ms ++ [x]) ++ rest ++ [46] := by
                intro w hw
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact List.mem_append_right _ (List.mem_singleton_self 46)
                · exact List.mem_append_left _ (List.mem_append_left _ hw')
              have hnot_rest : ∀ w ∈ (46 :: (ms ++ [x])), ∀ r ∈ rest, w ≠ r := by
                intro w hw r hr
                rcases List.mem_cons.mp hw with rfl | hw'
                · have hlt46 : r < 46 := pairwise_lt_append_lt hl_assoc2.1
                    (List.mem_append_right _ hr) (List.mem_singleton_self 46)
                  omega
                · have hlt_r : w < r := by
                    have hp2 : ((ms ++ [x]) ++ rest).Pairwise (· < ·) :=
                      (validRuler_append_left hl_assoc2).1
                    exact pairwise_lt_append_lt hp2 hw' hr
                  omega
              have ha_mem : a ∈ (ms ++ [x]) ++ rest ++ [46] := by
                have ha' : a ∈ ms ++ x :: (rest ++ [46]) := List.mem_append_right _ ha
                simpa [List.append_assoc] using ha'
              have hb_mem : b ∈ (ms ++ [x]) ++ rest ++ [46] := by
                have hb' : b ∈ ms ++ x :: (rest ++ [46]) := List.mem_append_right _ (List.mem_cons_of_mem x hb)
                simpa [List.append_assoc] using hb'
              have heq := validRuler_diff_inj hl_assoc2 (hmem_all u hu) (hmem_all v hv) ha_mem hb_mem huv hab hvu
              rcases hint with ha_r | hb_r
              · exact hnot_rest u hu a ha_r heq.1
              · exact hnot_rest v hv b hb_r heq.2
          have hle_sum := sumUnused_le used' 46 1 (rem'' + 2) 0 G hcardG hmemG
          have hsum_eq : ∑ g ∈ G, g = (consecGaps x (rest ++ [46])).sum := by
            simpa using List.sum_toFinset id hnd
          have htele := consecGaps_sum hl_tail.1
          rw [hlast_tail] at htele
          omega
        dsimp only [used', nd, nd1] at hsum_ok
        simp only [hsum_ok, ite_false] at hstep
        -- 4c. Bounds on next mark rest.head
        have hl_rest46 : ValidRuler (rest ++ [46]) :=
          validRuler_sublist (List.sublist_cons_self x _) hl_tail
        have hne_rest46 : rest ++ [46] ≠ [] := by simp
        have hhead_rest : (rest ++ [46]).head hne_rest46 = rest.head hrest_ne :=
          List.head_append_of_ne_nil hrest_ne
        have hlast_rest46 : (rest ++ [46]).getLast hne_rest46 = 46 := by simp
        have hx_lt_next : x < rest.head hrest_ne :=
          (List.pairwise_cons.mp hl_tail.1).1 (rest.head hrest_ne)
            (List.mem_append_left _ (List.head_mem hrest_ne))
        have hnext_le : rest.head hrest_ne + gmin (rem'' + 2) ≤ 46 := by
          have hb := hG (rem'' + 2) (by omega) (rest ++ [46]) hl_rest46
            (by rw [List.length_append, hlen_rest]; simp) hne_rest46
          rwa [hhead_rest, hlast_rest46] at hb
        have hnot_gt : ¬ (x + 1 > 46 - gmin (rem'' + 2)) := by omega
        simp only [hnot_gt, ite_false] at hstep
        exact ih (by omega) hstep hRev' hUsed'
          (by simpa [List.append_assoc] using hl) hlen_rest
          (fun z hz => hallow z (List.mem_cons_of_mem x hz))
          (fun _ => ⟨by omega, by
            have hle' : rest.head hrest_ne ≤ 46 - gmin (rem'' + 2) := by omega
            exact hle'⟩)

lemma checkFixedSlice_sound (hG : ∀ j, j ≤ 8 → GminBound j) {lo1 hi1 : ℕ}
    (hcheck : checkFixedSlice lo1 hi1 = true)
    {t : List ℕ} (hl : ValidRuler (1 :: t ++ [46])) (hlen : t.length = 7)
    (hallow : ∀ z ∈ t, allowR1Mask.testBit z = true)
    (hhead : ∀ hne : t ≠ [], lo1 ≤ t.head hne ∧ t.head hne ≤ hi1) :
    False := by
  have ht_ne : t ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have ⟨hlo1, hhi1⟩ := hhead ht_ne
  unfold checkFixedSlice at hcheck
  have hnot_gt : ¬ (lo1 > hi1) := by omega
  simp only [hnot_gt, ite_false] at hcheck
  exact noRulerFixedEnd_sound hG 7 le_rfl hcheck init_revMarksExact_one init_usedExact46_one
    (by simpa [List.append_assoc] using hl) hlen hallow hhead

end GolombRefute
