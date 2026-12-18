import Conjectures.ArxivProblems.BondyOffCycle.Part004

/- 来源：open-math-agents 及其贡献者；Apache-2.0。变更：拆分模块、公开内部引理名。 -/

section
namespace OMA.BondyK
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {c : ℕ} {f : ℕ → V}
variable {H : Finset V}

lemma HP.offL (hC : Comp G f H) {x y : V} {X : List V} (h : HP G H x y X) : OffL G f X :=
  ⟨by rintro rfl; simp [HP] at h, h.1, h.2.1, fun z hz => hC.off z (h.2.2.1 z hz)⟩

lemma HP.two_le {x y : V} {X : List V} (h : HP G H x y X) (hxy : x ≠ y) : 2 ≤ X.length := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  match X, h1, h2 with
  | [a], h1, h2 => simp at h1 h2; exact absurd (h1.symm.trans h2) hxy
  | a :: b :: l, _, _ => simp

lemma ph_of (hC : Comp G f H) {a b z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) (ha : G.Adj a z)
    (hb : G.Adj b z') : PH G f a b 1 := by
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact ⟨X, hX.offL hC, by have := (hX.offL hC).ne; exact List.length_pos_iff.mpr this,
    by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact ha,
    by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hb.symm⟩

lemma ph_two (hC : Comp G f H) {a b z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) (hzz : z ≠ z')
    (ha : G.Adj a z) (hb : G.Adj b z') : PH G f a b 2 := by
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact ⟨X, hX.offL hC, hX.two_le hzz,
    by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact ha,
    by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hb.symm⟩

def Att (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (s : ℕ) : Prop := ∃ z ∈ H, G.Adj (f s) z

lemma G1 (hD : Cy G c f) (hC : Comp G f H) {s : ℕ} (hs : Att G f H s) :
    ∀ z ∈ H, ¬ G.Adj (f (s + 1)) z := by
  intro z hz hadj
  obtain ⟨z0, hz0, ha⟩ := hs
  obtain ⟨X, hX, hK, h1, h2⟩ := ph_of hC hz0 hz ha hadj
  have := R1 hD hX (b := s) (j := 1) le_rfl (by have := hD.three; omega) h1 h2
  omega

lemma G2 (hD : Cy G c f) (hC : Comp G f H) {s j : ℕ} (hs : Att G f H s)
    (hsj : Att G f H (s + j)) (hj : 1 ≤ j) (hjc : j < c) :
    ¬ G.Adj (f (s + 1)) (f (s + j + 1)) := by
  intro hadj
  obtain ⟨z, hz, hsz⟩ := hs
  rcases Nat.lt_or_ge (j + 1) c with h | h
  · obtain ⟨z', hz', hsz'⟩ := hsj
    obtain ⟨X, hX, hK, h1, h2⟩ := ph_of hC hz hz' hsz hsz'
    have := R3 hD hX (b := s) (j := j) (p := j + 1) (q := j + 2) hj le_rfl (by omega) (by omega)
      h1 h2 (by simpa [Nat.add_assoc] using hadj) (by rw [Nat.add_assoc]; exact (hD.adj _))
    omega
  · have : f (s + j + 1) = f s := hD.shift (by omega)
    exact G1 hD hC hsj z hz (by rw [this]; exact hsz)

lemma G3 (hD : Cy G c f) (hC : Comp G f H) {s j : ℕ} (hs : Att G f H s)
    (hsj : Att G f H (s + j)) (hj : 1 ≤ j) (hjc : j < c) {r : V} (hrH : r ∉ H)
    (hrC : ∀ t, f t ≠ r) (h3 : G.Adj (f (s + 1)) r) (h4 : G.Adj r (f (s + j + 1))) : False := by
  obtain ⟨z, hz, hsz⟩ := hs
  obtain ⟨z', hz', hsz'⟩ := hsj
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact R22 hD (hX.offL hC) hrC (fun h => hrH (hX.2.2.1 r h)) (b := s) (j := j) hj (by omega)
    (by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact hsz)
    (by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hsz'.symm) h3 h4

lemma att_shift (hD : Cy G c f) {s t : ℕ} (h : s = t + c) (ht : Att G f H t) : Att G f H s := by
  obtain ⟨z, hz, h⟩ := ht; exact ⟨z, hz, by rw [hD.shift (by omega : s = t + c)]; exact h⟩

lemma split_Ioc (P : ℕ → Prop) [DecidablePred P] {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    ((Finset.Ioc a d).filter P).card =
      ((Finset.Ioc a b).filter P).card + ((Finset.Ioc b d).filter P).card := by
  simp only [Finset.card_filter]
  exact (Finset.sum_Ioc_consecutive _ hab hbd).symm

lemma Cy.exists_window (hD : Cy G c f) (b t : ℕ) : ∃ t', b < t' ∧ t' ≤ b + c ∧ f t' = f t := by
  have hc : 0 < c := by have := hD.three; omega
  set m := t + c * (b + 1) - (b + 1)
  have hm : b + 1 ≤ t + c * (b + 1) := by nlinarith
  refine ⟨b + 1 + m % c, by omega, by have := Nat.mod_lt m hc; omega, ?_⟩
  have e1 : f (b + 1 + m % c + c * (m / c)) = f (b + 1 + m % c) := hD.per' _ _
  have e2 : b + 1 + m % c + c * (m / c) = t + c * (b + 1) := by
    have := Nat.mod_add_div m c; omega
  rw [← e1, e2, hD.per']

lemma Cy.mem_cset (hD : Cy G c f) (t : ℕ) : f t ∈ (Finset.range c).image f := by
  obtain ⟨t', h1, h2, h3⟩ := hD.exists_window 0 t
  rw [Finset.mem_image]
  refine ⟨t' % c, Finset.mem_range.mpr (Nat.mod_lt _ (by have := hD.three; omega)), ?_⟩
  rw [← hD.mod, h3]

lemma card_on_cycle [DecidableRel G.Adj] (hD : Cy G c f) (b : ℕ) (x : V) :
    ((Finset.Ioc b (b + c)).filter (fun t => G.Adj x (f t))).card =
      ((G.neighborFinset x).filter (· ∈ (Finset.range c).image f)).card := by
  have hinj : Set.InjOn f ((Finset.Ioc b (b + c)).filter (fun t => G.Adj x (f t))) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hi hj
    by_contra hne
    exact hD.ne_of_window (b := b + 1) (by omega) (by omega) (by omega) (by omega) hne hij
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc, mem_neighborFinset]
  constructor
  · rintro ⟨t, ⟨-, h⟩, rfl⟩; exact ⟨h, Finset.mem_image.mp (hD.mem_cset t)⟩
  · rintro ⟨h, hy⟩
    obtain ⟨t, -, rfl⟩ := hy
    obtain ⟨t', h1, h2, h3⟩ := hD.exists_window b t
    exact ⟨t', ⟨⟨h1, h2⟩, by rw [h3]; exact h⟩, h3⟩

lemma card_cset (hD : Cy G c f) : ((Finset.range c).image f).card = c := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact hD.inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

lemma VL.length_le {P : List V} (h : VL G H P) : P.length ≤ H.card := by
  rw [← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_card (fun z hz => h.2.2 z (List.mem_toFinset.mp hz))

lemma exists_headmax {x : V} (hx : x ∈ H) :
    ∃ v Q, VL G H (v :: Q) ∧ ∀ u ∈ H, G.Adj v u → u ∈ v :: Q := by
  suffices ∀ k, ∀ v Q, VL G H (v :: Q) → H.card - (v :: Q).length ≤ k →
      ∃ v' Q', VL G H (v' :: Q') ∧ ∀ u ∈ H, G.Adj v' u → u ∈ v' :: Q' from
    this _ x [] ⟨List.nodup_singleton x, List.isChain_singleton x, by simpa using hx⟩ le_rfl
  intro k
  induction k with
  | zero =>
    intro v Q hP hk
    refine ⟨v, Q, hP, fun u hu huv => ?_⟩
    by_contra hn
    have : VL G H (u :: v :: Q) := ⟨List.nodup_cons.mpr ⟨hn, hP.1⟩,
      List.IsChain.cons_cons huv.symm hP.2.1, by
        intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hu
        · exact hP.2.2 z hz⟩
    have := this.length_le; simp at this hk; omega
  | succ k ih =>
    intro v Q hP hk
    by_cases hmax : ∀ u ∈ H, G.Adj v u → u ∈ v :: Q
    · exact ⟨v, Q, hP, hmax⟩
    · push Not at hmax
      obtain ⟨u, hu, huv, hn⟩ := hmax
      exact ih u (v :: Q) ⟨List.nodup_cons.mpr ⟨hn, hP.1⟩, List.IsChain.cons_cons huv.symm hP.2.1, by
        intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hu
        · exact hP.2.2 z hz⟩ (by simp at hk ⊢; omega)

lemma HP.three_le {x y : V} {X : List V} (h : HP G H x y X) (hxy : ¬ G.Adj x y) (hne : x ≠ y) :
    3 ≤ X.length := by
  obtain ⟨-, hch, -, h1, h2⟩ := h
  match X, hch, h1, h2 with
  | [a], _, h1, h2 => simp at h1 h2; exact absurd (h1.symm.trans h2) hne
  | [a, b], hch, h1, h2 =>
    simp at h1 h2; subst h1; subst h2
    exact absurd (List.isChain_cons_cons.mp hch).1 hxy
  | a :: b :: d :: l, _, _, _ => simp

lemma HP_of_VL {P : List V} (h : VL G H P) {x y : V} (hx : P.head? = some x)
    (hy : P.getLast? = some y) : HP G H x y P := ⟨h.1, h.2.1, h.2.2, hx, hy⟩

section count

variable [DecidableRel G.Adj]

def cn (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (x : V) (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc a b).filter (fun t => G.Adj x (f t))

lemma cn_split (x : V) {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    (cn G f x a d).card = (cn G f x a b).card + (cn G f x b d).card :=
  split_Ioc (fun t => G.Adj x (f t)) hab hbd

def sh (q m i : ℕ) : ℕ := if i ≤ m then m - i else m + q - i

lemma sh_le {q m i : ℕ} (hm : m < q) (hi : i < q) : sh q m i ≤ q - 1 := by
  unfold sh; split_ifs <;> omega

lemma sh_eq_zero {q m i : ℕ} (hi : i < q) (h : sh q m i = 0) : i = m ∨ m < i ∧ False := by
  unfold sh at h; split_ifs at h with h1
  · left; omega
  · omega

lemma sh_inj {q m i j : ℕ} (hm : m < q) (hi : i < q) (hj : j < q) (h : sh q m i = sh q m j) :
    i = j := by
  unfold sh at h; split_ifs at h <;> omega

def bp (c : ℕ) (s : ℕ → ℕ) (m i : ℕ) : ℕ := if i ≤ m then s i + c else s i

lemma arc_bound (hD : Cy G c f) (hC : Comp G f H) {q m : ℕ} (hm : m < q) {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (hq : s q = s 0 + c)
    (hatt : ∀ i < q, Att G f H (s i))
    (hph : ∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) (q - 1)) :
    (∑ i ∈ Finset.range q, (cn G f (f (s i + 1)) (s m) (s (m + 1))).card) + s m + 2 ≤
      s (m + 1) + q := by
  have hs0 : ∀ i, i ≤ q → s 0 ≤ s i := by
    intro i hi; rcases Nat.eq_zero_or_pos i with rfl | h
    · exact le_rfl
    · exact (hs 0 i h hi).le
  have hsq : ∀ i, i < q → s i < s 0 + c := by intro i hi; rw [← hq]; exact hs i q hi le_rfl
  have hmm : s m < s (m + 1) := hs m (m + 1) (by omega) (by omega)
  set img : ℕ → Finset ℕ := fun i => (cn G f (f (s i + 1)) (s m) (s (m + 1))).image
    (· + sh q m i) with himg
  have hcard : ∀ i, (img i).card = (cn G f (f (s i + 1)) (s m) (s (m + 1))).card := by
    intro i; exact Finset.card_image_of_injective _ (add_left_injective _)
  have hsub : ∀ i ∈ Finset.range q, img i ⊆ Finset.Ioc (s m + 1) (s (m + 1) + q - 1) := by
    intro i hi y hy
    rw [Finset.mem_range] at hi
    simp only [himg, Finset.mem_image, cn, Finset.mem_filter, Finset.mem_Ioc] at hy
    obtain ⟨t, ⟨⟨ht1, ht2⟩, hadj⟩, rfl⟩ := hy
    have hle := sh_le hm hi
    rw [Finset.mem_Ioc]
    refine ⟨?_, by omega⟩
    by_cases h0 : sh q m i = 0
    · rcases sh_eq_zero hi h0 with rfl | ⟨-, hf⟩
      · rw [h0, Nat.add_zero]
        rcases Nat.lt_or_ge (s i + 1) t with h | h
        · exact h
        · exfalso; have : t = s i + 1 := by omega
          subst this; exact G.irrefl hadj
      · exact hf.elim
    · omega
  have hdisj : ∀ i ∈ (Finset.range q : Set ℕ), ∀ j ∈ (Finset.range q : Set ℕ), i ≠ j →
      Disjoint (img i) (img j) := by
    have key : ∀ i j, i < q → j < q → sh q m i < sh q m j → ∀ t t', s m < t → t ≤ s (m + 1) →
        s m < t' → t' ≤ s (m + 1) → G.Adj (f (s i + 1)) (f t) → G.Adj (f (s j + 1)) (f t') →
        t + sh q m i = t' + sh q m j → False := by
      intro i j hi hj hlt t t' ht1 ht2 ht1' ht2' ha ha' heq
      have hlei := sh_le hm hi
      have hlej := sh_le hm hj
      set bi := bp c s m i with hbi
      set bj := bp c s m j with hbj
      have fbi : f bi = f (s i) := by
        simp only [hbi, bp]; split_ifs
        · exact hD.shift rfl
        · rfl
      have fbj : f bj = f (s j) := by
        simp only [hbj, bp]; split_ifs
        · exact hD.shift rfl
        · rfl
      have fbi1 : f (bi + 1) = f (s i + 1) := by
        simp only [hbi, bp]; split_ifs
        · exact hD.shift (by omega)
        · rfl
      have fbj1 : f (bj + 1) = f (s j + 1) := by
        simp only [hbj, bp]; split_ifs
        · exact hD.shift (by omega)
        · rfl
      have hord : bj < bi := by
        have hsij : ∀ a b, a < b → b < q → s a < s b := fun a b h hb => hs a b h (by omega)
        simp only [hbi, hbj, bp]
        unfold sh at hlt
        by_cases hi' : i ≤ m <;> by_cases hj' : j ≤ m <;>
          simp only [hi', hj', if_true, if_false] at hlt ⊢
        · have := hsij j i (by omega) hi; omega
        · have := hsq j hj; have := hs0 i (by omega); omega
        · omega
        · have := hsij j i (by omega) hi; omega
      have hbi_le : bi ≤ s m + c := by
        simp only [hbi, bp]; split_ifs with h
        · rcases Nat.lt_or_ge i m with h' | h'
          · have := hs i m h' (by omega); omega
          · have : i = m := by omega
            subst this; omega
        · have := hsq i hi; have := hs0 m (by omega); omega
      have ht_le : t ≤ bj := by
        simp only [hbj, bp]; split_ifs with h
        · have := hs0 j (by omega)
          have : s (m + 1) ≤ s q := by
            rcases Nat.lt_or_ge (m + 1) q with h' | h'
            · exact (hs _ _ h' le_rfl).le
            · rw [show m + 1 = q by omega]
          omega
        · have : s (m + 1) ≤ s j := by
            rcases Nat.lt_or_ge (m + 1) j with h' | h'
            · exact (hs _ _ h' (by omega)).le
            · rw [show m + 1 = j by omega]
          omega
      have hX : PH G f (f bj) (f bi) (q - 1) := by
        rw [fbi, fbj]
        rcases Nat.lt_or_ge i j with h | h
        · exact (hph i hi j hj h).symm
        · have hne : i ≠ j := fun h' => by subst h'; omega
          exact hph j hj i hi (by omega)
      obtain ⟨X, hXo, hXl, h1, h2⟩ := hX
      have := R3 hD hXo (b := bj) (j := bi - bj) (p := t' + c - bj) (q := t + c - bj)
        (by omega) (by omega) (by omega) (by omega) h1
        (by rw [show bj + (bi - bj) = bi by omega]; exact h2)
        (by rw [fbj1, show bj + (t' + c - bj) = t' + c by omega, hD.shift rfl]; exact ha')
        (by rw [show bj + (bi - bj) + 1 = bi + 1 by omega, fbi1,
              show bj + (t + c - bj) = t + c by omega, hD.shift rfl]; exact ha)
      omega
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [himg, Finset.mem_image, cn, Finset.mem_filter, Finset.mem_Ioc] at hy hy'
    obtain ⟨t, ⟨⟨ht1, ht2⟩, ha⟩, rfl⟩ := hy
    obtain ⟨t', ⟨⟨ht1', ht2'⟩, ha'⟩, heq⟩ := hy'
    rcases Nat.lt_trichotomy (sh q m i) (sh q m j) with h | h | h
    · exact key i j hi hj h t t' ht1 ht2 ht1' ht2' ha ha' heq.symm
    · exact hij (sh_inj hm hi hj h)
    · exact key j i hj hi h t' t ht1' ht2' ht1 ht2 ha' ha heq
  have hU := Finset.card_biUnion (s := Finset.range q) (t := img) hdisj
  have hU2 := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
  rw [Nat.card_Ioc] at hU2
  simp only [hcard] at hU
  omega

lemma succ_count (hD : Cy G c f) (hC : Comp G f H) {q : ℕ} (hq1 : 1 ≤ q) {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (hq : s q = s 0 + c)
    (hatt : ∀ i < q, Att G f H (s i))
    (hph : ∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) (q - 1)) :
    (∑ i ∈ Finset.range q, (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card) + 2 * q ≤ c + q * q := by
  have hmono : ∀ m, m ≤ q → s 0 ≤ s m := by
    intro m hm; rcases Nat.eq_zero_or_pos m with rfl | h
    · exact le_rfl
    · exact (hs 0 m h hm).le
  have hsplit : ∀ x M, M ≤ q → (cn G f x (s 0) (s M)).card =
      ∑ m ∈ Finset.range M, (cn G f x (s m) (s (m + 1))).card := by
    intro x M
    induction M with
    | zero => intro _; simp [cn]
    | succ M ih =>
      intro hM
      rw [Finset.sum_range_succ, ← ih (by omega)]
      exact cn_split x (hmono M (by omega)) (hs M (M + 1) (by omega) hM).le
  have h1 : ∀ i, (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card =
      ∑ m ∈ Finset.range q, (cn G f (f (s i + 1)) (s m) (s (m + 1))).card := by
    intro i; rw [← hq]; exact hsplit _ q le_rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have harc : ∀ m ∈ Finset.range q,
      (∑ i ∈ Finset.range q, (cn G f (f (s i + 1)) (s m) (s (m + 1))).card) + s m + 2 ≤
        s (m + 1) + q := fun m hm =>
    arc_bound hD hC (Finset.mem_range.mp hm) hs hq hatt hph
  have hsum := Finset.sum_le_sum harc
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have htel : ∑ m ∈ Finset.range q, s (m + 1) = (∑ m ∈ Finset.range q, s m) + s q - s 0 := by
    have e1 := Finset.sum_range_succ' (fun m => s m) q
    have e2 := Finset.sum_range_succ (fun m => s m) q
    omega
  have h0 : s 0 ≤ (∑ m ∈ Finset.range q, s m) := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ']; omega
  rw [htel, hq] at hsum
  have : (∑ m ∈ Finset.range q, s m) + (s 0 + c) - s 0 = (∑ m ∈ Finset.range q, s m) + c := by
    omega
  rw [this] at hsum
  nlinarith

end count

section degsum

variable [DecidableRel G.Adj]

def Rest (c : ℕ) (f : ℕ → V) (H : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ (Finset.range c).image f ∧ y ∉ H)

lemma offCs (hC : Comp G f H) : ∀ y ∈ H, y ∉ (Finset.range c).image f := by
  intro y hy hyC
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hyC
  exact hC.off y hy t ht

lemma deg_split (hC : Comp G f H) (x : V) : G.degree x =
    ((G.neighborFinset x).filter (· ∈ (Finset.range c).image f)).card +
      ((G.neighborFinset x).filter (· ∈ H)).card +
      ((G.neighborFinset x).filter (· ∈ Rest c f H)).card := by
  set Cs := (Finset.range c).image f with hCs
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset x) (· ∈ Cs)]
  have : ((G.neighborFinset x).filter (fun a => ¬ a ∈ Cs)) =
      ((G.neighborFinset x).filter (· ∈ H)) ∪ ((G.neighborFinset x).filter (· ∈ Rest c f H)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_union, Rest, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hy : y ∈ H
      · exact Or.inl ⟨h1, hy⟩
      · exact Or.inr ⟨h1, h2, hy⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, offCs hC y h2⟩
      · exact ⟨h1, h2⟩
  rw [this, Finset.card_union_of_disjoint, Nat.add_assoc]
  rw [Finset.disjoint_left]
  intro y h1 h2
  simp only [Finset.mem_filter, Rest, Finset.mem_univ, true_and] at h1 h2
  exact h2.2.2 h1.2

lemma n_split (hD : Cy G c f) (hC : Comp G f H) :
    Fintype.card V = c + H.card + (Rest c f H).card := by
  set Cs := (Finset.range c).image f with hCs
  have hcs : Cs.card = c := card_cset hD
  have : (Finset.univ : Finset V) = Cs ∪ H ∪ Rest c f H := by
    ext y; simp only [Finset.mem_univ, Finset.mem_union, Rest, Finset.mem_filter, true_iff]
    tauto
  have hu : Fintype.card V = (Cs ∪ H ∪ Rest c f H).card := by rw [← this, Finset.card_univ]
  rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hcs]
  · rw [Finset.disjoint_left]; intro y h1 h2; exact offCs hC y h2 h1
  · rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Rest, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases Finset.mem_union.mp h1 with h | h
    · exact h2.1 h
    · exact h2.2 h

lemma succ_deg (hD : Cy G c f) (hC : Comp G f H) {q : ℕ} (hq1 : 1 ≤ q) {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (hq : s q = s 0 + c)
    (hatt : ∀ i < q, Att G f H (s i))
    (hph : ∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) (q - 1)) :
    (∑ i ∈ Finset.range q, G.degree (f (s i + 1))) + 2 * q + H.card ≤
      Fintype.card V + q * q := by
  have hSC := succ_count hD hC hq1 hs hq hatt hph
  have hsq : ∀ i, i < q → s i < s 0 + c := by intro i hi; rw [← hq]; exact hs i q hi le_rfl
  have hs0 : ∀ i, i ≤ q → s 0 ≤ s i := by
    intro i hi; rcases Nat.eq_zero_or_pos i with rfl | h
    · exact le_rfl
    · exact (hs 0 i h hi).le
  have hCpart : ∀ i, ((G.neighborFinset (f (s i + 1))).filter
      (· ∈ (Finset.range c).image f)).card = (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card := by
    intro i; rw [← card_on_cycle hD (s 0)]; rfl
  have sH : ∀ i < q, ((G.neighborFinset (f (s i + 1))).filter (· ∈ H)).card = 0 := by
    intro i hi
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyH
    exact G1 hD hC (hatt i hi) y hyH ((mem_neighborFinset _ _ _).mp hy)
  have hdisj : ∀ i ∈ (Finset.range q : Set ℕ), ∀ j ∈ (Finset.range q : Set ℕ), i ≠ j →
      Disjoint ((G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H))
        ((G.neighborFinset (f (s j + 1))).filter (· ∈ Rest c f H)) := by
    have key : ∀ i j, i < j → j < q → Disjoint
        ((G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H))
        ((G.neighborFinset (f (s j + 1))).filter (· ∈ Rest c f H)) := by
      intro i j hij hj
      have hlt := hs i j hij (by omega)
      have hjc := hsq j hj
      have hi0 := hs0 i (by omega)
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [Finset.mem_filter, mem_neighborFinset, Rest, Finset.mem_univ, true_and] at h1 h2
      have hatj : Att G f H (s i + (s j - s i)) := by
        rw [show s i + (s j - s i) = s j by omega]; exact hatt j hj
      refine G3 hD hC (hatt i (by omega)) hatj (by omega) (by omega) h1.2.2
        (fun t ht => h1.2.1 (ht ▸ hD.mem_cset t)) h1.1 ?_
      rw [show s i + (s j - s i) + 1 = s j + 1 by omega]; exact h2.1.symm
    intro i hi j hj hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h (by simpa using hj)
    · exact (key j i h (by simpa using hi)).symm
  have hR := Finset.card_biUnion (s := Finset.range q)
    (t := fun i => (G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H)) hdisj
  have hR2 : ((Finset.range q).biUnion
      (fun i => (G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H))).card ≤
      (Rest c f H).card := by
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_filter] at hy
    obtain ⟨_, _, _, h⟩ := hy; exact h
  have hdeg : ∀ i ∈ Finset.range q, G.degree (f (s i + 1)) =
      (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card +
        ((G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H)).card := by
    intro i hi
    rw [deg_split hC, hCpart, sH i (Finset.mem_range.mp hi), Nat.add_zero]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib]
  have hn := n_split hD hC
  omega

lemma vert_deg (hD : Cy G c f) (hC : Comp G f H) {v : V} (hv : v ∈ H) {q : ℕ} {s : ℕ → ℕ}
    (hN : ∀ t, G.Adj v (f t) → ∃ i < q, f t = f (s i)) :
    G.degree v + 1 ≤ H.card + q := by
  have hvR : ((G.neighborFinset v).filter (· ∈ Rest c f H)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyR
    simp only [Rest, Finset.mem_filter, Finset.mem_univ, true_and] at hyR
    rcases hC.cl v hv y ((mem_neighborFinset _ _ _).mp hy) with h | ⟨t, rfl⟩
    · exact hyR.2 h
    · exact hyR.1 (hD.mem_cset t)
  have hvH : ((G.neighborFinset v).filter (· ∈ H)).card + 1 ≤ H.card := by
    have : (G.neighborFinset v).filter (· ∈ H) ⊆ H.erase v := by
      intro y hy
      simp only [Finset.mem_filter, mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.1).symm, hy.2⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hv] at this
    have : 1 ≤ H.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hvC : ((G.neighborFinset v).filter (· ∈ (Finset.range c).image f)).card ≤ q := by
    have : (G.neighborFinset v).filter (· ∈ (Finset.range c).image f) ⊆
        (Finset.range q).image (fun i => f (s i)) := by
      intro y hy
      simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_image, Finset.mem_range] at hy
      obtain ⟨hadj, t, -, rfl⟩ := hy
      obtain ⟨i, hi, he⟩ := hN t hadj
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he.symm⟩
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  rw [deg_split hC, hvR]
  omega

end degsum

section link

variable [DecidableRel G.Adj]

structure Link (G : SimpleGraph V) (H : Finset V) (Q : List V) (R : ℕ → List V) (u : ℕ → V) :
    Prop where
  vl : VL G H Q
  r : ∀ i < Q.length, VL G H (R i) ∧ (R i).head? = Q[i]? ∧ (R i).getLast? = some (u i) ∧
    ∀ x ∈ R i, x ∈ Q → Q[i]? = some x
  disj : ∀ i < Q.length, ∀ j < Q.length, i ≠ j → ∀ x ∈ R i, x ∉ R j

lemma decomp (Q : List V) {a b : ℕ} (hab : a < b) (hb : b < Q.length) :
    ∃ Q1 M Q2, Q = Q1 ++ Q[a] :: (M ++ Q[b] :: Q2) ∧ M.length = b - a - 1 := by
  refine ⟨Q.take a, (Q.drop (a + 1)).take (b - a - 1), Q.drop (b + 1), ?_, ?_⟩
  · have e1 : Q.drop a = Q[a] :: Q.drop (a + 1) := List.drop_eq_getElem_cons (by omega)
    have e2 : (Q.drop (a + 1)).drop (b - a - 1) = Q[b] :: Q.drop (b + 1) := by
      rw [List.drop_drop, show a + 1 + (b - a - 1) = b by omega]
      exact List.drop_eq_getElem_cons hb
    calc Q = Q.take a ++ Q.drop a := (List.take_append_drop a Q).symm
      _ = Q.take a ++ Q[a] :: ((Q.drop (a + 1)).take (b - a - 1) ++
          (Q.drop (a + 1)).drop (b - a - 1)) := by rw [e1, List.take_append_drop]
      _ = _ := by rw [e2]
  · simp only [List.length_take, List.length_drop]; omega

lemma getLast?_cons_of {a x : V} {M : List V} (h : M.getLast? = some x) :
    (a :: M).getLast? = some x := by
  cases M with
  | nil => simp at h
  | cons m M' => rw [List.getLast?_cons_cons]; exact h

lemma ph_link (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) {a b : ℕ} (hab : a < b) (hb : b < Q.length) {x y : V}
    (hx : G.Adj (u a) x) (hy : G.Adj (u b) y) : PH G f x y (b - a + 1) := by
  obtain ⟨Q1, M, Q2, hQ, hM⟩ := decomp Q hab hb
  obtain ⟨qa, hqa⟩ : ∃ qa, qa = Q[a] := ⟨_, rfl⟩
  obtain ⟨qb, hqb⟩ : ∃ qb, qb = Q[b] := ⟨_, rfl⟩
  rw [← hqa, ← hqb] at hQ
  have gqa : Q[a]? = some qa := by rw [hqa]; exact List.getElem?_eq_getElem _
  have gqb : Q[b]? = some qb := by rw [hqb]; exact List.getElem?_eq_getElem _
  obtain ⟨hRa, hRah, hRal, hRaQ⟩ := hL.r a (by omega)
  obtain ⟨hRb, hRbh, hRbl, hRbQ⟩ := hL.r b hb
  rw [gqa] at hRah hRaQ
  rw [gqb] at hRbh hRbQ
  have hdis := hL.disj a (by omega) b hb (by omega)
  obtain ⟨hQn, hQc, hQH⟩ := hL.vl
  rw [hQ] at hQn hQc hQH
  have hinf : (qa :: (M ++ [qb])) <:+: Q1 ++ qa :: (M ++ qb :: Q2) :=
    ⟨Q1, Q2, by simp⟩
  have hch : (qa :: (M ++ [qb])).IsChain G.Adj := chain_sub hQc hinf
  have hnd : (qa :: (M ++ [qb])).Nodup := hQn.sublist hinf.sublist
  have hMQ : ∀ z ∈ M, z ∈ Q := by
    intro z hz; rw [hQ]; simp [hz]
  have hMH : ∀ z ∈ M, z ∈ H := fun z hz => hQH z (by simp [hz])
  have hqaM : qa ∉ M := by
    intro h; exact (List.nodup_cons.mp hnd).1 (List.mem_append_left _ h)
  have hqbM : qb ∉ M := by
    intro h
    have := (List.nodup_cons.mp hnd).2
    rw [List.nodup_append] at this
    exact this.2.2 qb h qb (by simp) rfl
  have hMnd : M.Nodup := ((List.nodup_cons.mp hnd).2).sublist (List.sublist_append_left _ _)
  have hRane : R a ≠ [] := by intro h; rw [h] at hRah; simp at hRah
  refine ⟨(R a).reverse ++ (M ++ R b), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hRane]
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hRa.1, ⟨hMnd, hRb.1, ?_⟩, ?_⟩
    · intro z hz w hw hzw; subst hzw
      have := hRbQ z hw (hMQ z hz)
      exact hqbM (by cases this; exact hz)
    · intro z hz w hw hzw; subst hzw
      rw [List.mem_reverse] at hz
      rcases List.mem_append.mp hw with hw | hw
      · have := hRaQ z hz (hMQ z hw); cases this; exact hqaM hw
      · exact hdis z hz hw
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨List.isChain_reverse.mpr (hRa.2.1.imp (fun _ _ h => h.symm)), ⟨?_, hRb.2.1, ?_⟩, ?_⟩
    · exact chain_sub hch ⟨[qa], [qb], by simp⟩
    · intro z hz w hw
      rw [hRbh] at hw; cases hw
      have h2 : ((qa :: M) ++ [qb]).IsChain G.Adj := by simpa using hch
      rw [List.isChain_append] at h2
      exact h2.2.2 z (getLast?_cons_of hz) qb (by simp)
    · intro z hz w hw
      rw [List.getLast?_reverse, hRah] at hz; cases hz
      have h1 := (List.isChain_cons.mp hch).1
      apply h1
      cases M with
      | nil => simp at hw ⊢; rw [hRbh] at hw; simpa using hw
      | cons m M' => simpa using hw
  · intro z hz t ht
    rcases List.mem_append.mp hz with hz | hz
    · exact hC.off z (hRa.2.2 z (List.mem_reverse.mp hz)) t ht
    · rcases List.mem_append.mp hz with hz | hz
      · exact hC.off z (hMH z hz) t ht
      · exact hC.off z (hRb.2.2 z hz) t ht
  · have h1 : 1 ≤ (R a).length := List.length_pos_iff.mpr hRane
    have h2 : 1 ≤ (R b).length := List.length_pos_iff.mpr (by intro h; rw [h] at hRbh; simp at hRbh)
    simp only [List.length_append, List.length_reverse]; omega
  · intro z hz
    have : ((R a).reverse ++ (M ++ R b)).head? = some (u a) := by
      rw [List.head?_append, List.head?_reverse, hRal]; rfl
    rw [this] at hz; cases hz; exact hx.symm
  · intro z hz
    have : ((R a).reverse ++ (M ++ R b)).getLast? = some (u b) := by
      rw [List.getLast?_append, List.getLast?_append, hRbl]; rfl
    rw [this] at hz; cases hz; exact hy

def Sx (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (u : ℕ → V) (p t : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun i => G.Adj (u i) (f t))

lemma gap (hD : Cy G c f) (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) {x y : ℕ} (hxy : x < y) (hyc : y ≤ x + c)
    (hA : (Sx G f u Q.length x).Nonempty) (hB : (Sx G f u Q.length y).Nonempty) :
    (Sx G f u Q.length x).card + (Sx G f u Q.length y).card + 2 ≤ 2 * (y - x) := by
  set A := Sx G f u Q.length x with hAdef
  set B := Sx G f u Q.length y with hBdef
  have memA : ∀ i ∈ A, i < Q.length ∧ G.Adj (u i) (f x) := by
    intro i hi; simpa [hAdef, Sx] using hi
  have memB : ∀ i ∈ B, i < Q.length ∧ G.Adj (u i) (f y) := by
    intro i hi; simpa [hBdef, Sx] using hi
  have useR : ∀ K, PH G f (f x) (f y) K → K + 1 ≤ y - x := by
    intro K ⟨X, hX, hK, h1, h2⟩
    have := R1 hD hX (b := x) (j := y - x) (by omega) (by omega) h1
      (by rw [show x + (y - x) = y by omega]; exact h2)
    omega
  have pair : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → (a < b → b - a + 2 ≤ y - x) ∧ (b < a → a - b + 2 ≤ y - x) := by
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := memA a ha
    obtain ⟨hb1, hb2⟩ := memB b hb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := useR _ (ph_link hC hL h hb1 ha2 hb2); omega
    · have := useR _ (ph_link hC hL h ha1 hb2 ha2).symm; omega
  set a1 := A.min' hA
  set a2 := A.max' hA
  set b1 := B.min' hB
  set b2 := B.max' hB
  have ha1 : a1 ∈ A := A.min'_mem hA
  have ha2 : a2 ∈ A := A.max'_mem hA
  have hb1 : b1 ∈ B := B.min'_mem hB
  have hb2 : b2 ∈ B := B.max'_mem hB
  have hcA : A.card ≤ a2 + 1 - a1 := by
    have : A ⊆ Finset.Icc a1 a2 := fun i hi =>
      Finset.mem_Icc.mpr ⟨A.min'_le i hi, A.le_max' i hi⟩
    have := Finset.card_le_card this; rwa [Nat.card_Icc] at this
  have hcB : B.card ≤ b2 + 1 - b1 := by
    have : B ⊆ Finset.Icc b1 b2 := fun i hi =>
      Finset.mem_Icc.mpr ⟨B.min'_le i hi, B.le_max' i hi⟩
    have := Finset.card_le_card this; rwa [Nat.card_Icc] at this
  have o1 : a1 ≤ a2 := A.min'_le a2 ha2
  have o2 : b1 ≤ b2 := B.min'_le b2 hb2
  by_cases e1 : a1 = b2
  · by_cases e2 : a2 = b1
    · 
      have hA1 : A.card ≤ 1 := by omega
      have hB1 : B.card ≤ 1 := by omega
      obtain ⟨hi1, hi2⟩ := memA a1 ha1
      obtain ⟨-, hi3⟩ := memB b2 hb2
      rw [← e1] at hi3
      have : 2 ≤ y - x := by
        have := useR 1 ⟨[u a1], ⟨by simp, by simp, by simp, fun z hz t ht => ?_⟩, by simp,
          by intro z hz; simp at hz; subst hz; exact hi2.symm,
          by intro z hz; simp at hz; subst hz; exact hi3⟩
        · omega
        · simp at hz; subst hz
          obtain ⟨hR, hRh, hRl, -⟩ := hL.r a1 hi1
          exact hC.off _ (hR.2.2 _ (List.mem_of_getLast? hRl)) t ht
      omega
    · have := pair a2 ha2 b1 hb1 e2; omega
  · by_cases e2 : a2 = b1
    · have := pair a1 ha1 b2 hb2 e1; omega
    · have := pair a1 ha1 b2 hb2 e1; have := pair a2 ha2 b1 hb1 e2; omega

def Wp (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (u : ℕ → V) (p : ℕ) :
    Finset ℕ :=
  (Finset.Ioc 0 c).filter (fun t => (Sx G f u p t).Nonempty)

lemma Sx_per (hD : Cy G c f) (u : ℕ → V) (p t : ℕ) : Sx G f u p (t + c) = Sx G f u p t := by
  simp only [Sx, hD.per]

lemma e_eq (u : ℕ → V) (p : ℕ) :
    (∑ i ∈ Finset.range p, (cn G f (u i) 0 c).card) = ∑ t ∈ Wp G c f u p, (Sx G f u p t).card := by
  have : (∑ i ∈ Finset.range p, (cn G f (u i) 0 c).card) =
      ∑ t ∈ Finset.Ioc 0 c, (Sx G f u p t).card := by
    simp only [cn, Finset.card_filter, Sx]
    exact Finset.sum_comm
  rw [this, Wp, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split_ifs with h
  · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; rfl

lemma L20 (hD : Cy G c f) (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) (h2 : 2 ≤ (Wp G c f u Q.length).card) :
    (∑ i ∈ Finset.range Q.length, (cn G f (u i) 0 c).card) + (Wp G c f u Q.length).card ≤ c := by
  set p := Q.length with hp
  set W := Wp G c f u p with hW
  set d : ℕ → ℕ := fun t => (Sx G f u p t).card with hd
  have s1 := e_eq (G := G) (f := f) (c := c) u p
  obtain ⟨N, hN⟩ : ∃ N, W.card = N := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  set τ := W.orderEmbOfFin hN with hτ
  set g : ℕ → ℕ := fun j => if h : j < N then τ ⟨j, h⟩ else τ ⟨0, hN0⟩ + c with hg
  have gW : ∀ j (h : j < N), g j ∈ W := by
    intro j h; simp only [hg, dif_pos h]; exact W.orderEmbOfFin_mem hN _
  have Wmem : ∀ t ∈ W, 0 < t ∧ t ≤ c ∧ (Sx G f u p t).Nonempty := by
    intro t ht; simp only [hW, Wp, Finset.mem_filter, Finset.mem_Ioc] at ht; exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have gmono : ∀ i j, i < j → j < N → g i < g j := by
    intro i j hij hj
    simp only [hg, dif_pos hj, dif_pos (show i < N by omega)]
    exact τ.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
  have gN : g N = g 0 + c := by simp [hg, dif_pos hN0]
  have s2 : ∑ t ∈ W, d t = ∑ j ∈ Finset.range N, d (g j) := by
    have himg : (Finset.range N).image g = W := by
      ext t; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact gW j hj
      · intro ht
        have : t ∈ Set.range τ := by rw [hτ, Finset.range_orderEmbOfFin]; exact ht
        obtain ⟨⟨j, hj⟩, rfl⟩ := this
        exact ⟨j, hj, by simp [hg, dif_pos hj]⟩
    rw [← himg, Finset.sum_image]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hij (gmono i j h hj).ne
    · exact h
    · exact absurd hij (gmono j i h hi).ne'
  have hgap : ∀ j < N, d (g j) + d (g (j + 1)) + 2 + 2 * g j ≤ 2 * g (j + 1) := by
    intro j hj
    obtain ⟨hx0, hxc, hxS⟩ := Wmem _ (gW j hj)
    rcases Nat.lt_or_ge (j + 1) N with h | h
    · obtain ⟨hy0, hyc, hyS⟩ := Wmem _ (gW (j + 1) h)
      have hlt := gmono j (j + 1) (by omega) h
      have := gap hD hC hL hlt (by omega) hxS hyS
      rw [← hp] at this
      simp only [hd]; omega
    · have hjN : j + 1 = N := by omega
      rw [hjN, gN]
      obtain ⟨h00, h0c, h0S⟩ := Wmem _ (gW 0 hN0)
      have hlt : g 0 < g j := gmono 0 j (by omega) hj
      have hS : (Sx G f u p (g 0 + c)).Nonempty := by rw [Sx_per hD]; exact h0S
      have := gap hD hC hL (x := g j) (y := g 0 + c) (by omega) (by omega) hxS hS
      rw [← hp] at this
      have e : d (g 0 + c) = d (g 0) := by simp only [hd]; rw [Sx_per hD]
      simp only [hd] at this e ⊢; omega
  have hsum := Finset.sum_le_sum (fun j (hj : j ∈ Finset.range N) => hgap j (Finset.mem_range.mp hj))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum] at hsum
  have t1 := Finset.sum_range_succ' (fun j => g j) N
  have t2 := Finset.sum_range_succ (fun j => g j) N
  have t3 := Finset.sum_range_succ' (fun j => d (g j)) N
  have t4 := Finset.sum_range_succ (fun j => d (g j)) N
  have e : d (g N) = d (g 0) := by rw [gN]; simp only [hd]; rw [Sx_per hD]
  rw [s1, s2, ← hN]
  rw [hN]
  omega

end link

lemma ar1 (k p δ m e w c n : ℕ) (hk : 1 ≤ k) (hp : k ≤ p)
    (he : p * δ ≤ e + p * m) (hw : e ≤ p * w) (hc : e + w ≤ c) (hn : c + p ≤ n)
    (hkn : n + k * (k - 1) ≤ (k + 1) * δ)
    (hm : (p + k ≤ δ + 1 ∧ m + 1 ≤ p) ∨ (δ + 1 ≤ p + k ∧ m + k ≤ δ)) : False := by
  have hp0 : 0 < p := by omega
  have h1 : (p + 1) * e ≤ p * c := by nlinarith
  have hmd : m < δ := by rcases hm with ⟨h0, h⟩ | ⟨h0, h⟩ <;> omega
  have h2 : (p + 1) * (δ - m) ≤ c := by
    have : p * ((p + 1) * (δ - m)) ≤ p * c := by
      have : p * (δ - m) ≤ e := by
        have : p * (δ - m) + p * m = p * δ := by rw [← Nat.mul_add, Nat.sub_add_cancel hmd.le]
        omega
      nlinarith
    exact Nat.le_of_mul_le_mul_left this hp0
  have hk1 : k * (k - 1) + k = k * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp; ring
  zify [hmd.le, hk] at h2 hn hkn hp hm
  rcases hm with ⟨small, price⟩ | ⟨large, price⟩
  · nlinarith [mul_nonneg (show (0:ℤ) ≤ p-k by linarith)
        (show (0:ℤ) ≤ δ+1-p-k by linarith),
      mul_nonneg (show (0:ℤ) ≤ p+1 by positivity) (show (0:ℤ) ≤ p-1-m by linarith)]
  · nlinarith [mul_nonneg (show (0:ℤ) ≤ p+1 by positivity) (show (0:ℤ) ≤ δ-k-m by linarith),
      mul_nonneg (show (0:ℤ) ≤ k+1 by positivity) (show (0:ℤ) ≤ p+k-δ-1 by linarith)]

section resid

variable [DecidableRel G.Adj]

lemma rest_zero (hD : Cy G c f) (hC : Comp G f H) {x : V} (hx : x ∈ H) :
    ((G.neighborFinset x).filter (· ∈ Rest c f H)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy hyR
  simp only [Rest, Finset.mem_filter, Finset.mem_univ, true_and] at hyR
  rcases hC.cl x hx y ((mem_neighborFinset _ _ _).mp hy) with h | ⟨t, rfl⟩
  · exact hyR.2 h
  · exact hyR.1 (hD.mem_cset t)

lemma degH_eq (x : V) : ((G.neighborFinset x).filter (· ∈ H)).card = (H.filter (G.Adj x)).card := by
  congr 1; ext y; simp [mem_neighborFinset, and_comm]

lemma deg_H (hD : Cy G c f) (hC : Comp G f H) {x : V} (hx : x ∈ H) :
    G.degree x = (cn G f x 0 c).card + (H.filter (G.Adj x)).card := by
  rw [deg_split hC, rest_zero hD hC hx, degH_eq (H := H) x, Nat.add_zero]
  congr 1
  rw [← card_on_cycle hD 0, Nat.zero_add]; rfl

lemma resid_contra (hD : Cy G c f) (hC : Comp G f H) {δ k : ℕ} (hδ : ∀ x, δ ≤ G.degree x)
    (hk : 2 ≤ k) (hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * δ)
    {Q : List V} {R : ℕ → List V} {u : ℕ → V} (hL : Link G H Q R u) (hpk : k ≤ Q.length)
    {m : ℕ} (hsum : ∑ i ∈ Finset.range Q.length, (H.filter (G.Adj (u i))).card ≤ Q.length * m)
    (hm : (Q.length + k ≤ δ + 1 ∧ m + 1 ≤ Q.length) ∨ (δ + 1 ≤ Q.length + k ∧ m + k ≤ δ)) :
    False := by
  set p := Q.length with hp
  have uH : ∀ i < p, u i ∈ H := by
    intro i hi
    obtain ⟨hR, -, hRl, -⟩ := hL.r i hi
    exact hR.2.2 _ (List.mem_of_getLast? hRl)
  set e := ∑ i ∈ Finset.range p, (cn G f (u i) 0 c).card with he_def
  have he : p * δ ≤ e + p * m := by
    have : ∑ i ∈ Finset.range p, δ ≤ ∑ i ∈ Finset.range p,
        ((cn G f (u i) 0 c).card + (H.filter (G.Adj (u i))).card) :=
      Finset.sum_le_sum (fun i hi => by
        rw [← deg_H hD hC (uH i (Finset.mem_range.mp hi))]; exact hδ _)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega
  set W := Wp G c f u p with hW
  have hw : e ≤ p * W.card := by
    rw [he_def, e_eq, hW]
    calc ∑ t ∈ Wp G c f u p, (Sx G f u p t).card ≤ ∑ t ∈ Wp G c f u p, p :=
          Finset.sum_le_sum (fun t _ => by
            calc (Sx G f u p t).card ≤ (Finset.range p).card := Finset.card_filter_le _ _
              _ = p := Finset.card_range p)
      _ = p * (Wp G c f u p).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hp0 : 0 < p := by omega
  have hc : e + W.card ≤ c := by
    by_cases h2 : 2 ≤ W.card
    · exact L20 hD hC hL h2
    · exfalso
      have : p * δ ≤ p * (1 + m) := by
        have : e ≤ p := by have : p * W.card ≤ p * 1 := Nat.mul_le_mul_left _ (by omega); omega
        rw [Nat.mul_add]; omega
      have := Nat.le_of_mul_le_mul_left this hp0
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hn : c + p ≤ Fintype.card V := by
    have := n_split hD hC
    have := hL.vl.length_le
    omega
  exact ar1 k p δ m e W.card c (Fintype.card V) (by omega) hpk he hw hc hn hkn hm

end resid

section linked

variable [DecidableRel G.Adj]

def KSep (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card + 1 ≤ k → ∀ X : Finset V, (∀ a ∈ X, a ∉ S) →
    (∀ a ∈ X, ∀ b, G.Adj a b → b ∉ S → b ∈ X) → X.Nonempty → ∀ y, y ∉ S → y ∉ X → False

lemma mem_cset_iff (hD : Cy G c f) (y : V) : y ∈ (Finset.range c).image f ↔ ∃ t, f t = y := by
  constructor
  · intro h; obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h; exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩; exact hD.mem_cset t

lemma k_le_c (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} (hK : KSep G k) (hH : H.Nonempty) :
    k ≤ c := by
  set A := ((Finset.range c).image f).filter (fun y => ∃ z ∈ H, G.Adj y z) with hA
  by_contra hlt
  push Not at hlt
  have hAc : A.card ≤ c := (Finset.card_filter_le _ _).trans (card_cset hD).le
  have hclos : ∀ a ∈ H, ∀ b, G.Adj a b → b ∉ A → b ∈ H := by
    intro a ha b hab hbA
    rcases hC.cl a ha b hab with h | ⟨t, rfl⟩
    · exact h
    · exact absurd (Finset.mem_filter.mpr ⟨hD.mem_cset t, a, ha, hab.symm⟩) hbA
  have hHA : ∀ a ∈ H, a ∉ A := by
    intro a ha haA
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (Finset.mem_filter.mp haA).1
    exact hC.off a ha t ht
  by_cases hne : A.Nonempty
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨hyC, z, hz, hyz⟩ := Finset.mem_filter.mp hy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hyC
    refine hK A (by omega) H hHA hclos hH (f (t + 1)) ?_ ?_
    · intro h
      obtain ⟨-, z', hz', h'⟩ := Finset.mem_filter.mp h
      exact G1 hD hC ⟨z, hz, hyz⟩ z' hz' h'
    · intro h; exact hC.off _ h (t + 1) rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine hK A (by rw [hne]; simp; omega) H hHA hclos hH (f 0) ?_ ?_
    · rw [hne]; simp
    · intro h; exact hC.off _ h 0 rfl

lemma chain_in_H (hC : Comp G f H) : ∀ l : List V, l.IsChain G.Adj → (∀ x ∈ l.head?, x ∈ H) →
    (∀ x ∈ l, ∀ t, f t ≠ x) → ∀ x ∈ l, x ∈ H
  | [], _, _, _ => by simp
  | [a], _, h1, _ => by simpa using h1
  | a :: b :: l, hch, h1, hoff => by
    have ha : a ∈ H := h1 a rfl
    rw [List.isChain_cons_cons] at hch
    have hb : b ∈ H := by
      rcases hC.cl a ha b hch.1 with h | ⟨t, ht⟩
      · exact h
      · exact absurd ht (hoff b (by simp) t)
    have := chain_in_H hC (b :: l) hch.2 (by simpa using hb)
      (fun x hx => hoff x (List.mem_cons_of_mem a hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact this x hx

lemma sep_ge (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} (hK : KSep G k) {D : Finset V}
    (hDH : D ⊆ H) (hDk : k + 1 ≤ D.card) (S : Finset V)
    (hS : ∀ l, ABP G D ((Finset.range c).image f) l → ∃ x ∈ l, x ∈ S) : k ≤ S.card := by
  by_contra hlt
  push Not at hlt
  have hH : H.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < D.card by omega); exact ⟨x, hDH hx⟩
  have hkc := k_le_c hD hC hK hH
  obtain ⟨d0, hd0D, hd0S⟩ : ∃ d ∈ D, d ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show D ⊆ S from h); omega
  obtain ⟨y, hyC, hyS⟩ : ∃ y ∈ (Finset.range c).image f, y ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show (Finset.range c).image f ⊆ S from h)
    rw [card_cset hD] at this; omega
  classical
  set X : Finset V := Finset.univ.filter (fun z => ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
    (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩) with hX
  have memX : ∀ z, z ∈ X ↔ ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
      (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩ := by
    intro z; simp [hX]
  refine hK S (by omega) X (fun a ha => ((memX a).mp ha).1) ?_ ⟨d0, (memX d0).mpr
    ⟨hd0S, d0, hd0S, hd0D, Reachable.refl _⟩⟩ y hyS ?_
  · intro a ha b hab hbS
    obtain ⟨haS, d, hdS, hdD, hr⟩ := (memX a).mp ha
    exact (memX b).mpr ⟨hbS, d, hdS, hdD, hr.trans (Adj.reachable (G := G.induce ((S : Set V)ᶜ))
      (u := ⟨a, haS⟩) (v := ⟨b, hbS⟩) hab)⟩
  · intro hy
    obtain ⟨hyS', d, hdS, hdD, hr⟩ := (memX y).mp hy
    obtain ⟨w⟩ := hr
    obtain ⟨p, hp⟩ := w.toPath
    obtain ⟨x, hx, hxS⟩ := hS (p.support.map Subtype.val) ⟨hp.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr p.isChain_adj_support,
      ⟨d, hdD, by rw [← Walk.cons_tail_support, List.map_cons, List.head?_cons]⟩,
      ⟨y, hyC, by rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
        Walk.getLast_support]; rfl⟩⟩
    obtain ⟨x', -, rfl⟩ := List.mem_map.mp hx
    exact x'.2 hxS

lemma path_parts (hD : Cy G c f) (hC : Comp G f H) {D : Finset V} (hDH : D ⊆ H) {l : List V}
    (hl : ABP G D ((Finset.range c).image f) l ∧ (∀ x ∈ l.tail, x ∉ D) ∧
      (∀ x ∈ l.dropLast, x ∉ (Finset.range c).image f)) :
    ∃ d a w M, l = M ++ [a] ∧ M.head? = some d ∧ M.getLast? = some w ∧ d ∈ D ∧
      (∃ t, f t = a) ∧ G.Adj w a ∧ (∀ x ∈ M, x ∈ H) ∧ (∀ x ∈ M.tail, x ∉ D) ∧ M.Nodup ∧
      M.IsChain G.Adj := by
  obtain ⟨⟨hnd, hch, ⟨d, hd, hdh⟩, ⟨a, ha, hal⟩⟩, htl, hdl⟩ := hl
  have hne : l ≠ [] := by intro h; rw [h] at hdh; simp at hdh
  have hsplit : l = l.dropLast ++ [a] := by
    have h := List.dropLast_append_getLast hne
    rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hal
    rw [← hal]; exact h.symm
  set M := l.dropLast with hM
  have hMne : M ≠ [] := by
    intro h
    rw [h] at hsplit; rw [hsplit] at hdh; simp at hdh; subst hdh
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp ha
    exact hC.off _ (hDH hd) t ht
  have hMh : M.head? = some d := by
    rw [hsplit, List.head?_append] at hdh
    obtain ⟨m, M', hm⟩ := List.ne_nil_iff_exists_cons.mp hMne
    rw [hm] at hdh ⊢; simpa using hdh
  obtain ⟨w, hw⟩ : ∃ w, M.getLast? = some w := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hMne); exact ⟨w, hw⟩
  rw [hsplit] at hnd hch
  have hMch : M.IsChain G.Adj := (List.isChain_append.mp hch).1
  have hwa : G.Adj w a := (List.isChain_append.mp hch).2.2 w hw a rfl
  have hMoff : ∀ x ∈ M, ∀ t, f t ≠ x := by
    intro x hx t ht; exact hdl x hx (by rw [← ht]; exact hD.mem_cset t)
  refine ⟨d, a, w, M, hsplit, hMh, hw, hd, (mem_cset_iff hD a).mp ha, hwa,
    chain_in_H hC M hMch (by rw [hMh]; intro x hx; cases hx; exact hDH hd) hMoff, ?_,
    (List.nodup_append.mp hnd).1, hMch⟩
  intro x hx
  apply htl
  rw [hsplit]
  obtain ⟨m, M', hm⟩ := List.ne_nil_iff_exists_cons.mp hMne
  rw [hm] at hx ⊢; simp only [List.tail_cons] at hx; simp [hx]

lemma getLast?_tail_append {X M : List V} {d : V} (hX : X.tail ≠ []) (hXl : X.getLast? = some d)
    (hMh : M.head? = some d) : (X.tail ++ M.tail).getLast? = M.getLast? := by
  obtain ⟨m, M', rfl⟩ : ∃ m M', M = m :: M' := by
    cases M with
    | nil => simp at hMh
    | cons m M' => exact ⟨m, M', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hMh; subst hMh
  cases M' with
  | nil =>
    simp only [List.tail_cons, List.append_nil, List.getLast?_singleton]
    obtain ⟨x, X', rfl⟩ : ∃ x X', X = x :: X' := by
      cases X with
      | nil => simp at hX
      | cons x X' => exact ⟨x, X', rfl⟩
    simp only [List.tail_cons] at hX ⊢
    rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hX] at hXl
    rw [List.getLast?_eq_getLast_of_ne_nil hX]; simpa using hXl
  | cons m' M'' =>
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.tail_cons, List.getLast?_cons_cons]

lemma ends_linked (hC : Comp G f H) {D : Finset V} (hDH : D ⊆ H) {k : ℕ}
    {di dj wi wj ai aj : V} {Mi Mj X : List V}
    (hMih : Mi.head? = some di) (hMil : Mi.getLast? = some wi) (hMjh : Mj.head? = some dj)
    (hMjl : Mj.getLast? = some wj) (hwi : G.Adj wi ai) (hwj : G.Adj wj aj)
    (hMiH : ∀ x ∈ Mi, x ∈ H) (hMjH : ∀ x ∈ Mj, x ∈ H) (hMiD : ∀ x ∈ Mi.tail, x ∉ D)
    (hMjD : ∀ x ∈ Mj.tail, x ∉ D) (hMin : Mi.Nodup) (hMjn : Mj.Nodup) (hMic : Mi.IsChain G.Adj)
    (hMjc : Mj.IsChain G.Adj) (hdisj : ∀ x ∈ Mi, x ∉ Mj)
    (hX : HP G D di dj X) (hXk : k ≤ X.length) (hdd : di ≠ dj) :
    PH G f ai aj k := by
  obtain ⟨hXn, hXc, hXD, hXh, hXl⟩ := hX
  obtain ⟨x0, X', rfl⟩ : ∃ x0 X', X = x0 :: X' := by
    cases X with
    | nil => simp at hXh
    | cons x X' => exact ⟨x, X', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hXh; subst hXh
  have hX'ne : X' ≠ [] := by
    intro h; subst h; simp at hXl; exact hdd hXl
  obtain ⟨m0, Mj', rfl⟩ : ∃ m0 Mj', Mj = m0 :: Mj' := by
    cases Mj with
    | nil => simp at hMjh
    | cons m Mj' => exact ⟨m, Mj', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hMjh; subst hMjh
  have hdiMi : ∀ x ∈ Mi, x ∈ D → x = x0 := by
    intro x hx hxD
    obtain ⟨m, Mi', rfl⟩ : ∃ m Mi', Mi = m :: Mi' := by
      cases Mi with
      | nil => simp at hx
      | cons m Mi' => exact ⟨m, Mi', rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hMih; subst hMih
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact absurd hxD (hMiD x hx)
  refine ⟨Mi.reverse ++ (X' ++ Mj'), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hX'ne]
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hMin, ⟨(List.nodup_cons.mp hXn).2, (List.nodup_cons.mp hMjn).2,
      ?_⟩, ?_⟩
    · intro x hx y hy hxy; subst hxy; exact hMjD x hy (hXD x (by simp [hx]))
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_reverse] at hx
      rcases List.mem_append.mp hy with hy | hy
      · have := hdiMi x hx (hXD x (by simp [hy])); subst this
        exact (List.nodup_cons.mp hXn).1 hy
      · exact hdisj x hx (List.mem_cons_of_mem _ hy)
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨List.isChain_reverse.mpr (hMic.imp (fun _ _ h => h.symm)),
      ⟨(List.isChain_cons.mp hXc).2, (List.isChain_cons.mp hMjc).2, ?_⟩, ?_⟩
    · intro x hx y hy
      have : x = m0 := by
        rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hX'ne] at hXl
        rw [List.getLast?_eq_getLast_of_ne_nil hX'ne] at hx; simp at hXl hx; rw [← hx, hXl]
      subst this
      exact (List.isChain_cons.mp hMjc).1 y hy
    · intro x hx y hy
      rw [List.getLast?_reverse, hMih] at hx; cases hx
      rw [List.head?_append] at hy
      obtain ⟨x1, X'', rfl⟩ := List.ne_nil_iff_exists_cons.mp hX'ne
      simp at hy; subst hy
      exact (List.isChain_cons.mp hXc).1 _ rfl
  · intro x hx t ht
    rcases List.mem_append.mp hx with hx | hx
    · exact hC.off x (hMiH x (List.mem_reverse.mp hx)) t ht
    · rcases List.mem_append.mp hx with hx | hx
      · exact hC.off x (hDH (hXD x (by simp [hx]))) t ht
      · exact hC.off x (hMjH x (by simp [hx])) t ht
  · simp only [List.length_append, List.length_reverse, List.length_cons] at hXk ⊢
    have : 1 ≤ Mi.length := List.length_pos_iff.mpr (by intro h; rw [h] at hMih; simp at hMih)
    omega
  · intro z hz
    rw [List.head?_append, List.head?_reverse, hMil] at hz; cases hz; exact hwi.symm
  · intro z hz
    have e := getLast?_tail_append (X := x0 :: X') (M := m0 :: Mj') (d := m0)
      (by simpa using hX'ne) hXl rfl
    simp only [List.tail_cons] at e
    rw [List.getLast?_append_of_ne_nil _ (by simp [hX'ne]), e, hMjl] at hz
    cases hz; exact hwj

lemma sort_pos {q c : ℕ} (hq : 1 ≤ q) (t : Fin q → ℕ) (ht : Function.Injective t)
    (htc : ∀ i, t i < c) :
    ∃ s : ℕ → ℕ, (∀ i j, i < j → j ≤ q → s i < s j) ∧ s q = s 0 + c ∧
      (∀ j < q, ∃ i, s j = t i) ∧ ∀ i, ∃ j < q, s j = t i := by
  set T := Finset.univ.image t with hT
  have hTc : T.card = q := by rw [hT, Finset.card_image_of_injective _ ht]; simp
  set τ := T.orderEmbOfFin hTc
  refine ⟨fun j => if h : j < q then τ ⟨j, h⟩ else τ ⟨0, hq⟩ + c, ?_,
    by simp only []; rw [dif_neg (lt_irrefl q), dif_pos (show 0 < q by omega)], ?_, ?_⟩
  · intro i j hij hj
    have hi : i < q := by omega
    simp only [dif_pos hi]
    by_cases hjq : j < q
    · simp only [dif_pos hjq]; exact τ.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
    · simp only [dif_neg hjq]
      have hm : τ ⟨i, hi⟩ ∈ T := T.orderEmbOfFin_mem hTc ⟨i, hi⟩
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
      have := htc a; rw [ha] at this; omega
  · intro j hj
    simp only [dif_pos hj]
    have hm : τ ⟨j, hj⟩ ∈ T := T.orderEmbOfFin_mem hTc ⟨j, hj⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
    exact ⟨a, ha.symm⟩
  · intro i
    have : t i ∈ Set.range τ := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))
    obtain ⟨⟨j, hj⟩, hji⟩ := this
    exact ⟨j, hj, by simp only [dif_pos hj]; exact hji⟩

lemma ends_sorted (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} {D : Finset V} (hDH : D ⊆ H)
    (hDl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ X, HP G D x y X ∧ k ≤ X.length) {q : ℕ} (hq : 1 ≤ q)
    (P : Fin q → List V)
    (hP : ∀ i, ABP G D ((Finset.range c).image f) (P i) ∧ (∀ x ∈ (P i).tail, x ∉ D) ∧
      (∀ x ∈ (P i).dropLast, x ∉ (Finset.range c).image f))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) :
    ∃ s : ℕ → ℕ, (∀ i j, i < j → j ≤ q → s i < s j) ∧ s q = s 0 + c ∧
      (∀ j < q, Att G f H (s j)) ∧ (∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) k) ∧
      (∀ i, ∃ j < q, (P i).getLast? = some (f (s j))) := by
  have hc : 0 < c := by have := hD.three; omega
  choose d a w M hPM hMh hMl hdD hat hwa hMH hMD hMn hMc using
    fun i => path_parts hD hC hDH (hP i)
  choose tt htt using hat
  set t' : Fin q → ℕ := fun i => tt i % c with ht'
  have ft' : ∀ i, f (t' i) = a i := by intro i; simp only [ht']; rw [← hD.mod, htt]
  have aP : ∀ i, a i ∈ P i := by intro i; rw [hPM i]; simp
  have dP : ∀ i, d i ∈ P i := by
    intro i; rw [hPM i]; exact List.mem_append_left _ (List.mem_of_head? (hMh i))
  have wM : ∀ i, w i ∈ M i := fun i => List.mem_of_getLast? (hMl i)
  have tinj : Function.Injective t' := by
    intro i j hij
    by_contra hne
    have : a i = a j := by rw [← ft', ← ft', hij]
    exact hdisj i j hne _ (aP i) (this ▸ aP j)
  obtain ⟨s, hs, hsq, hs1, hs2⟩ := sort_pos hq t' tinj (fun i => Nat.mod_lt _ hc)
  refine ⟨s, hs, hsq, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi⟩ := hs1 j hj
    exact ⟨w i, hMH i _ (wM i), by rw [hi, ft']; exact (hwa i).symm⟩
  · intro i hi j hj hij
    obtain ⟨α, hα⟩ := hs1 i hi
    obtain ⟨β, hβ⟩ := hs1 j hj
    have hne : α ≠ β := by
      intro h; subst h; have := hs i j hij (by omega); omega
    have hdd : d α ≠ d β := fun h => hdisj α β hne _ (dP α) (h ▸ dP β)
    obtain ⟨X, hX, hXk⟩ := hDl _ (hdD α) _ (hdD β) hdd
    have hdM : ∀ x ∈ M α, x ∉ M β := by
      intro x hx hx'
      exact hdisj α β hne x (by rw [hPM α]; exact List.mem_append_left _ hx)
        (by rw [hPM β]; exact List.mem_append_left _ hx')
    rw [hα, hβ, ft', ft']
    exact ends_linked hC hDH (hMh α) (hMl α) (hMh β) (hMl β) (hwa α) (hwa β) (hMH α) (hMH β)
      (hMD α) (hMD β) (hMn α) (hMn β) (hMc α) (hMc β) hdM hX hXk hdd
  · intro i
    obtain ⟨j, hj, hji⟩ := hs2 i
    exact ⟨j, hj, by rw [hPM i, List.getLast?_concat, hji, ft']⟩

lemma linked_contra (hD : Cy G c f) (hC : Comp G f H) {δ k : ℕ} (hδ : ∀ x, δ ≤ G.degree x)
    (hk : 1 ≤ k) (hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * δ) (hK : KSep G k)
    {D : Finset V} (hDH : D ⊆ H) (hDk : k + 1 ≤ D.card)
    (hDl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ X, HP G D x y X ∧ k ≤ X.length) : False := by
  set Cs := (Finset.range c).image f with hCs
  have hsepk := sep_ge hD hC hK hDH hDk
  have hHD : D.card ≤ H.card := Finset.card_le_card hDH
  have hk1 : k * (k - 1) + k = k * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp; ring
  by_cases h : ∀ S : Finset V, (∀ l, ABP G D Cs l → ∃ x ∈ l, x ∈ S) → k + 1 ≤ S.card
  · obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs (k + 1) h
    obtain ⟨s, hs, hsq, hatt, hph, -⟩ := ends_sorted hD hC hDH hDl (by omega) P hP hdisj
    have := succ_deg hD hC (q := k + 1) (by omega) hs hsq hatt
      (fun i hi j hj hij => by simpa using hph i hi j hj hij)
    have hsum : (k + 1) * δ ≤ ∑ i ∈ Finset.range (k + 1), G.degree (f (s i + 1)) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (k + 1)) => hδ (f (s i + 1)))
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    omega
  · push Not at h
    obtain ⟨S, hS, hSk⟩ := h
    have hSc : S.card = k := le_antisymm (by omega) (hsepk S hS)
    obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs k (fun S' hS' => hsepk S' hS')
    obtain ⟨s, hs, hsq, hatt, hph, hend⟩ := ends_sorted hD hC hDH hDl hk P hP hdisj
    have hmeet : ∀ i, ∃ x ∈ P i, x ∈ S := fun i => hS _ (hP i).1
    choose σ hσP hσS using hmeet
    have σinj : Function.Injective σ := by
      intro i j hij; by_contra hne; exact hdisj i j hne _ (hσP i) (hij ▸ hσP j)
    have himg : Finset.univ.image σ = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hσS i
      · rw [Finset.card_image_of_injective _ σinj, hSc]; simp
    have onP : ∀ x ∈ S, ∃ i, x ∈ P i := by
      intro x hx; rw [← himg] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, hσP i⟩
    obtain ⟨v, hvD, hvS⟩ : ∃ v ∈ D, v ∉ S := by
      by_contra h'; push Not at h'
      have := Finset.card_le_card (show D ⊆ S from h'); omega
    have hvH := hDH hvD
    have hN : ∀ t, G.Adj v (f t) → ∃ j < k, f t = f (s j) := by
      intro t hvt
      have hl : ABP G D Cs [v, f t] := ⟨by simp; intro h; exact hC.off v hvH t h.symm,
        by simp [hvt], ⟨v, hvD, rfl⟩, ⟨f t, hD.mem_cset t, rfl⟩⟩
      obtain ⟨x, hx, hxS⟩ := hS _ hl
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd hxS hvS
      · obtain ⟨i, hi⟩ := onP _ hxS
        obtain ⟨j, hj, hjl⟩ := hend i
        refine ⟨j, hj, ?_⟩
        have hne : P i ≠ [] := by intro h; rw [h] at hi; simp at hi
        have hsplit := List.dropLast_append_getLast hne
        rw [← hsplit] at hi
        rcases List.mem_append.mp hi with h1 | h1
        · exact absurd (hD.mem_cset t) ((hP i).2.2 _ h1)
        · simp at h1
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hjl
          simp at hjl; rw [h1, hjl]
    have hv := vert_deg hD hC hvH hN
    have hsd := succ_deg hD hC (q := k) hk hs hsq hatt
      (fun i hi j hj hij => (hph i hi j hj hij).mono (by omega))
    have hsum : k * δ ≤ ∑ i ∈ Finset.range k, G.degree (f (s i + 1)) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range k) => hδ (f (s i + 1)))
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
    have hvd := hδ v
    have e : (k + 1) * δ = k * δ + δ := by ring
    omega

end linked

section cyc

lemma HP.reverse' {D : Finset V} {x y : V} {X : List V} (h : HP G D x y X) : HP G D y x X.reverse :=
  ⟨List.nodup_reverse.mpr h.1, List.isChain_reverse.mpr (h.2.1.imp (fun _ _ h => h.symm)),
    fun z hz => h.2.2.1 z (List.mem_reverse.mp hz), by rw [List.head?_reverse]; exact h.2.2.2.2,
    by rw [List.getLast?_reverse]; exact h.2.2.2.1⟩

lemma arcs {l : List V} (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hcl : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    HP G l.toFinset l[i] l[j] ((l.drop i).take (j - i + 1)) ∧
      HP G l.toFinset l[j] l[i] (l.drop j ++ l.take (i + 1)) := by
  have hi : i < l.length := by omega
  constructor
  · refine ⟨(hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _),
      chain_sub (chain_sub hch (List.drop_suffix _ _).isInfix) (List.take_prefix _ _).isInfix,
      fun z hz => List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hz)), ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]; rfl
    · rw [List.getLast?_eq_getElem?]
      simp only [List.length_take, List.length_drop, List.getElem?_take, List.getElem?_drop]
      rw [show min (j - i + 1) (l.length - i) = j - i + 1 by omega]
      rw [if_pos (by omega), show i + (j - i + 1 - 1) = j by omega]
      exact List.getElem?_eq_getElem hj
  · have hdj : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd.sublist (List.drop_sublist _ _), hnd.sublist (List.take_sublist _ _), ?_⟩
      intro a ha b hb hab; subst hab
      have := List.disjoint_take_drop hnd (show i + 1 ≤ j by omega)
      exact this hb ha
    · rw [List.isChain_append]
      refine ⟨chain_sub hch (List.drop_suffix _ _).isInfix, chain_sub hch (List.take_prefix _ _).isInfix, ?_⟩
      intro a ha b hb
      have hne : l ≠ [] := by intro h; rw [h] at hj; simp at hj
      rw [List.getLast?_drop, if_neg (by omega)] at ha
      rw [List.head?_take, if_neg (by omega)] at hb
      exact hcl a ha b hb
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_toFinset.mpr (List.mem_of_mem_drop hz)
      · exact List.mem_toFinset.mpr (List.mem_of_mem_take hz)
    · rw [List.head?_append, hdj]; simp
    · rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp; omega)),
        List.getLast?_eq_getElem?]
      simp only [List.length_take, List.getElem?_take]
      rw [show min (i + 1) l.length = i + 1 by omega, if_pos (by omega),
        show i + 1 - 1 = i by omega]
      exact List.getElem?_eq_getElem hi

lemma cyc_linked {H : Finset V} {k : ℕ} {l : List V} (hl : VL G H l)
    (hcl : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) (hL : 2 * k ≤ l.length + 2) :
    ∀ x ∈ l.toFinset, ∀ y ∈ l.toFinset, x ≠ y → ∃ X, HP G l.toFinset x y X ∧ k ≤ X.length := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
  have hij : i ≠ j := by intro h; subst h; exact hxy rfl
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨h1, h2⟩ := arcs hl.1 hl.2.1 hcl h hj
    by_cases hlen : k ≤ j - i + 1
    · refine ⟨_, h1, ?_⟩
      simp only [List.length_take, List.length_drop]; omega
    · refine ⟨_, h2.reverse', ?_⟩
      simp only [List.length_reverse, List.length_append, List.length_drop, List.length_take]
      omega
  · obtain ⟨h1, h2⟩ := arcs hl.1 hl.2.1 hcl h hi
    by_cases hlen : k ≤ i - j + 1
    · refine ⟨_, h1.reverse', ?_⟩
      simp only [List.length_reverse, List.length_take, List.length_drop]; omega
    · refine ⟨_, h2, ?_⟩
      simp only [List.length_append, List.length_drop, List.length_take]; omega

end cyc

section main

variable [DecidableRel G.Adj]

theorem coreK (hD : Cy G c f) (hC : Comp G f H) {δ k : ℕ} (hδ : ∀ x, δ ≤ G.degree x)
    (hk : 4 ≤ k) (hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * δ)
    (hdense : 5*k ≤ δ+8) (hK : KSep G k) {P : List V} (hP : VL G H P)
    (hPk : k ≤ P.length) : False := by
  classical
  set pm := Nat.findGreatest (fun m => ∃ l, VL G H l ∧ l.length = m) H.card with hpm
  obtain ⟨Q, hQ, hQl⟩ : ∃ l, VL G H l ∧ l.length = pm :=
    Nat.findGreatest_spec (P := fun m => ∃ l, VL G H l ∧ l.length = m) hP.length_le ⟨P, hP, rfl⟩
  have hmax : ∀ l, VL G H l → l.length ≤ Q.length := by
    intro l hl; rw [hQl]; exact Nat.le_findGreatest hl.length_le ⟨l, hl, rfl⟩
  have hpk : k ≤ Q.length := (hPk.trans (hmax P hP))
  have hQ1 : Q ≠ [] := by intro h; rw [h] at hpk; simp at hpk; omega
  have hHc : Q.length ≤ H.card := hQ.length_le
  by_cases hcy : ∃ l, VL G H l ∧ (∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) ∧
      3 ≤ l.length ∧ 2 * k ≤ l.length + 2
  · obtain ⟨l, hl, hcl, h3, h2k⟩ := hcy
    have card := List.toFinset_card_of_nodup hl.1
    exact linked_contra hD hC hδ (by omega) hkn hK (D := l.toFinset)
      (fun z hz => hl.2.2 z (List.mem_toFinset.mp hz)) (by omega) (cyc_linked hl hcl h2k)
  · push Not at hcy
    obtain ⟨R, u, hr, hdisj, shorter, degreeSum⟩ := residual H Q hQ hQ1 hmax (2*k-3) (by omega)
      (by intro l hl h3 hcl; have := hcy l hl hcl h3; omega)
    have linked : Link G H Q R u := ⟨hQ, hr, hdisj⟩
    by_cases short : Q.length + k ≤ δ+1
    · exact resid_contra hD hC hδ (by omega) hkn linked hpk shorter
        (Or.inl ⟨short, by omega⟩)
    · exact resid_contra hD hC hδ (by omega) hkn linked hpk degreeSum
        (Or.inr ⟨by omega, by omega⟩)

end main

section glue

variable [DecidableRel G.Adj]

def cyc {a : V} (C : G.Walk a a) : ℕ → V := fun t => C.getVert (t % C.length)

lemma cy_of {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference) :
    Cy G C.length (cyc C) := by
  have hc := hC.three_le_length
  refine ⟨hc, fun t => by simp [cyc], fun t => ?_, fun i j hi hj h => ?_, fun l hnd hcl => ?_⟩
  · simp only [cyc]
    have hlt : t % C.length < C.length := Nat.mod_lt _ (by omega)
    have hm : (t + 1) % C.length = (t % C.length + 1) % C.length := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < C.length by omega)]
    rw [hm]
    by_cases h : t % C.length + 1 < C.length
    · rw [Nat.mod_eq_of_lt h]; exact C.adj_getVert_succ hlt
    · have h' : t % C.length + 1 = C.length := by omega
      rw [h', Nat.mod_self, Walk.getVert_zero]
      have := C.adj_getVert_succ hlt
      rwa [h', Walk.getVert_length] at this
  · simp only [cyc, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact hC.getVert_injOn' (by simp; omega) (by simp; omega) h
  · by_cases h3 : l.length < 3
    · omega
    · obtain ⟨b, w, hw, hwl⟩ := cycle_of_CL l hnd hcl (by omega)
      rw [← hwl, hlong]; exact le_circumference w hw

lemma mem_support_cyc {a : V} (C : G.Walk a a) (hC : C.IsCycle) (y : V) :
    y ∈ C.support ↔ ∃ t, cyc C t = y := by
  have hc := hC.three_le_length
  constructor
  · intro hy
    obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    rcases Nat.lt_or_ge n C.length with h | h
    · exact ⟨n, by simp [cyc, Nat.mod_eq_of_lt h, hn]⟩
    · refine ⟨0, ?_⟩
      have : n = C.length := by omega
      subst this
      simp [cyc, ← hn, Walk.getVert_length]
  · rintro ⟨t, rfl⟩; exact Walk.getVert_mem_support _ _

lemma reach_mem {s : Set V} {x y : s} (w : (G.induce s).Walk x y) {z : s} (hz : z ∈ w.support) :
    (G.induce s).Reachable x z := ⟨w.takeUntil z hz⟩

open OMA.BondyContext in
theorem mainK {k : ℕ} (hk : 4 ≤ k) (hn : 5*k ≤ G.minDegree+8)
    (hG : IsKConnected G k)
    (hd : ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v)
    (hP : P.IsPath) : P.support.length + 1 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hD := cy_of C hC hlong
  have hsupp := mem_support_cyc C hC
  have mem_s : ∀ y, y ∈ offWalk C ↔ y ∉ C.support := fun y => Iff.rfl
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = Finset.univ.filter
      (fun y => ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩) := ⟨_, rfl⟩
  have memH : ∀ y, y ∈ H ↔ ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩ := by
    intro y; simp [hH]
  have hComp : Comp G (cyc C) H := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx t ht
      obtain ⟨hxs, -⟩ := (memH x).mp hx
      exact (mem_s x).mp hxs ((hsupp x).mpr ⟨t, ht⟩)
    · intro x hx y hxy
      obtain ⟨hxs, hr⟩ := (memH x).mp hx
      by_cases hy : y ∈ C.support
      · exact Or.inr ((hsupp y).mp hy)
      · left
        have hys : y ∈ offWalk C := (mem_s y).mpr hy
        exact (memH y).mpr ⟨hys, hr.trans (Adj.reachable (G := G.induce (offWalk C))
          (u := ⟨x, hxs⟩) (v := ⟨y, hys⟩) hxy)⟩
    · intro x hx y hy
      obtain ⟨hxs, hrx⟩ := (memH x).mp hx
      obtain ⟨hys, hry⟩ := (memH y).mp hy
      obtain ⟨w⟩ := hrx.symm.trans hry
      obtain ⟨p, hp⟩ := w.toPath
      refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
      · exact hp.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map Subtype.val).mpr p.isChain_adj_support
      · intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact (memH z').mpr ⟨z'.2, hrx.trans (reach_mem p hz')⟩
      · rw [← Walk.cons_tail_support, List.map_cons, List.head?_cons]
      · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
          Walk.getLast_support]; rfl
  have hVL : VL G H (P.support.map Subtype.val) := by
    refine ⟨hP.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr P.isChain_adj_support, ?_⟩
    intro z hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    exact (memH z').mpr ⟨z'.2, reach_mem P hz'⟩
  have hKs : KSep G k := by
    intro S hS X hXS hXcl hXne y hyS hyX
    obtain ⟨x, hx⟩ := hXne
    have hconn := hG.2 S (by omega)
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hXS x hx⟩ ⟨y, hyS⟩
    have key : ∀ (p q : ((S : Set V)ᶜ : Set V)) (w : (G.induce ((S : Set V)ᶜ)).Walk p q),
        p.1 ∈ X → q.1 ∈ X := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p0 p1 q h w ih =>
        intro hp
        exact ih (hXcl _ hp _ h (fun h' => p1.2 h'))
    exact hyX (key _ _ w hx)
  have hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * G.minDegree := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp hd
    have h2 : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [h2] at h1
    have h' : ((Fintype.card V + k * (k - 1) : ℕ) : ℝ) ≤ (((k + 1) * G.minDegree : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  exact coreK hD hComp (fun x => G.minDegree_le_degree x) hk hkn hn hKs hVL
    (by rw [List.length_map]; omega)

end glue

end OMA.BondyK

end
