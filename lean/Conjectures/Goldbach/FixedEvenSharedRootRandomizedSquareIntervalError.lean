import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

private lemma prod_powerset_hit_sum {k N : ℕ} (P S : Finset ℕ) (hSP : S ⊆ P)
    (p : Fin k → ℕ) (t : ℕ → ℝ) (r : ℕ) :
    let prob := fun A : Finset ℕ => (∏ l ∈ A, t l) * (∏ l ∈ P \ A, (1 - t l))
    let hit := fun (A : Finset ℕ) (r l : ℕ) =>
      (∃ i : Fin k, Nat.ModEq l (p i * r) N) ∨ (l ∈ A ∧ l ∣ r)
    let w := fun l : ℕ =>
      if ∃ i : Fin k, Nat.ModEq l (p i * r) N then (1 : ℝ)
      else if l ∣ r then t l else 0
    ∑ A ∈ P.powerset, prob A * (if ∀ l ∈ S, hit A r l then (1 : ℝ) else 0) =
      ∏ l ∈ S, w l := by
  classical
  dsimp only
  let hit0 : ℕ → Prop := fun l => ∃ i : Fin k, Nat.ModEq l (p i * r) N
  let fIn : ℕ → ℝ := fun l => if l ∈ S then (if hit0 l ∨ l ∣ r then t l else 0) else t l
  let fOut : ℕ → ℝ := fun l => if l ∈ S then (if hit0 l then 1 - t l else 0) else 1 - t l
  have hterm : ∀ A ∈ P.powerset,
      (∏ l ∈ A, t l) * (∏ l ∈ P \ A, (1 - t l)) *
        (if ∀ l ∈ S, hit0 l ∨ (l ∈ A ∧ l ∣ r) then (1 : ℝ) else 0) =
      (∏ l ∈ A, fIn l) * (∏ l ∈ P \ A, fOut l) := by
    intro A hA
    by_cases hall : ∀ l ∈ S, hit0 l ∨ (l ∈ A ∧ l ∣ r)
    · have hite : (if ∀ l ∈ S, hit0 l ∨ (l ∈ A ∧ l ∣ r) then (1 : ℝ) else 0) = 1 := by
        split_ifs
        rfl
      rw [hite, mul_one]
      congr 1
      · apply Finset.prod_congr rfl
        intro l _
        dsimp only [fIn]
        split_ifs with hlS hcond
        · rfl
        · exfalso
          rcases hall l hlS with h0 | ⟨_, hd⟩
          · exact hcond (Or.inl h0)
          · exact hcond (Or.inr hd)
        · rfl
      · apply Finset.prod_congr rfl
        intro l hlPA
        have hlnotA : l ∉ A := (Finset.mem_sdiff.mp hlPA).2
        dsimp only [fOut]
        split_ifs with hlS h0
        · rfl
        · exfalso
          rcases hall l hlS with h0' | ⟨hlA', _⟩
          · exact h0 h0'
          · exact hlnotA hlA'
        · rfl
    · have hite : (if ∀ l ∈ S, hit0 l ∨ (l ∈ A ∧ l ∣ r) then (1 : ℝ) else 0) = 0 := by
        split_ifs
        rfl
      rw [hite, mul_zero]
      have hex : ∃ l ∈ S, ¬ (hit0 l ∨ (l ∈ A ∧ l ∣ r)) := by
        by_contra h
        exact hall fun l hl => by
          by_contra hbad
          exact h ⟨l, hl, hbad⟩
      rcases hex with ⟨l0, hl0S, hnot⟩
      have hnot0 : ¬ hit0 l0 := fun h => hnot (Or.inl h)
      have hl0P : l0 ∈ P := hSP hl0S
      by_cases hl0A : l0 ∈ A
      · have hnotd : ¬ l0 ∣ r := fun hd => hnot (Or.inr ⟨hl0A, hd⟩)
        have hnotor : ¬ (hit0 l0 ∨ l0 ∣ r) := by
          intro h
          rcases h with h0 | hd
          · exact hnot0 h0
          · exact hnotd hd
        have hzero : fIn l0 = 0 := by
          dsimp only [fIn]
          simp only [hl0S, hnotor, ↓reduceIte]
        have hp0 : ∏ l ∈ A, fIn l = 0 := Finset.prod_eq_zero hl0A hzero
        rw [hp0, zero_mul]
      · have hl0PA : l0 ∈ P \ A := Finset.mem_sdiff.mpr ⟨hl0P, hl0A⟩
        have hzero : fOut l0 = 0 := by
          dsimp only [fOut]
          simp only [hl0S, hnot0, ↓reduceIte]
        have hp0 : ∏ l ∈ P \ A, fOut l = 0 := Finset.prod_eq_zero hl0PA hzero
        rw [hp0, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_add]
  have hprod : ∏ l ∈ P, (fIn l + fOut l) =
      ∏ l ∈ P, if l ∈ S then (if hit0 l then (1 : ℝ) else if l ∣ r then t l else 0) else 1 := by
    apply Finset.prod_congr rfl
    intro l _
    dsimp only [fIn, fOut]
    split_ifs <;> first | tauto | ring
  rw [hprod, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hSP]

private lemma sum_Ico_mod_eq_range (Q a : ℕ) (hQ : 0 < Q) (f : ℕ → ℝ)
    (hper : ∀ x y, x % Q = y % Q → f x = f y) :
    ∑ r ∈ Finset.Ico a (a + Q), f r = ∑ r ∈ Finset.range Q, f r := by
  have hinj : Set.InjOn (fun r => r % Q) (Finset.Ico a (a + Q) : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
    have hx' := Nat.div_add_mod x Q
    have hy' := Nat.div_add_mod y Q
    have hq : x / Q = y / Q := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : Q * (x / Q + 1) ≤ Q * (y / Q) := Nat.mul_le_mul_left Q hlt
        rw [Nat.mul_add, mul_one] at hle
        omega
      · have hle : Q * (y / Q + 1) ≤ Q * (x / Q) := Nat.mul_le_mul_left Q hgt
        rw [Nat.mul_add, mul_one] at hle
        omega
    have hmul : Q * (x / Q) = Q * (y / Q) := congrArg (Q * ·) hq
    omega
  have hsub : (Finset.Ico a (a + Q)).image (fun r => r % Q) ⊆ Finset.range Q := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt r hQ)
  have hcard : (Finset.range Q).card ≤ ((Finset.Ico a (a + Q)).image (fun r => r % Q)).card := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, Finset.card_range]
    omega
  have himg : (Finset.Ico a (a + Q)).image (fun r => r % Q) = Finset.range Q :=
    Finset.eq_of_subset_of_card_le hsub hcard
  rw [← himg, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro r _
  exact hper r (r % Q) (Nat.mod_mod r Q).symm

private lemma sum_Ico_mul_period (Q a q : ℕ) (hQ : 0 < Q) (f : ℕ → ℝ)
    (hper : ∀ x y, x % Q = y % Q → f x = f y) :
    ∑ r ∈ Finset.Ico a (a + q * Q), f r = (q : ℝ) * ∑ r ∈ Finset.range Q, f r := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have h1 : a ≤ a + q * Q := Nat.le_add_right a (q * Q)
    have h2 : a + q * Q ≤ a + (q + 1) * Q := by
      have : q * Q ≤ (q + 1) * Q := Nat.mul_le_mul_right Q (Nat.le_succ q)
      omega
    have hsplit := Finset.sum_Ico_consecutive f h1 h2
    have hlast : a + (q + 1) * Q = (a + q * Q) + Q := by ring
    rw [← hsplit, ih, hlast, sum_Ico_mod_eq_range Q (a + q * Q) hQ f hper]
    push_cast
    ring

private lemma sum_range_mul_coprime (l Q : ℕ) (hl : 0 < l) (hQ : 0 < Q) (hcop : Nat.Coprime l Q)
    (g h : ℕ → ℝ) (hg : ∀ x y, x % l = y % l → g x = g y)
    (hh : ∀ x y, x % Q = y % Q → h x = h y) :
    ∑ r ∈ Finset.range (l * Q), g r * h r =
      (∑ x ∈ Finset.range l, g x) * (∑ y ∈ Finset.range Q, h y) := by
  have hinj : Set.InjOn (fun r => (r % l, r % Q)) (Finset.range (l * Q) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    have h1 : x % l = y % l := congrArg Prod.fst hxy
    have h2 : x % Q = y % Q := congrArg Prod.snd hxy
    rcases le_total x y with hle | hle
    · have hl_dvd : l ∣ y - x := by
        have := Nat.div_add_mod x l
        have := Nat.div_add_mod y l
        refine ⟨y / l - x / l, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hQ_dvd : Q ∣ y - x := by
        have := Nat.div_add_mod x Q
        have := Nat.div_add_mod y Q
        refine ⟨y / Q - x / Q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hmul : l * Q ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd hl_dvd hQ_dvd
      rcases hmul with ⟨c, hc⟩
      have hc0 : c = 0 := by
        by_contra hne
        have hge : l * Q * 1 ≤ l * Q * c := Nat.mul_le_mul_left (l * Q) (Nat.pos_of_ne_zero hne)
        rw [mul_one] at hge
        omega
      rw [hc0, mul_zero] at hc
      omega
    · have hl_dvd : l ∣ x - y := by
        have := Nat.div_add_mod x l
        have := Nat.div_add_mod y l
        refine ⟨x / l - y / l, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hQ_dvd : Q ∣ x - y := by
        have := Nat.div_add_mod x Q
        have := Nat.div_add_mod y Q
        refine ⟨x / Q - y / Q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hmul : l * Q ∣ x - y := hcop.mul_dvd_of_dvd_of_dvd hl_dvd hQ_dvd
      rcases hmul with ⟨c, hc⟩
      have hc0 : c = 0 := by
        by_contra hne
        have hge : l * Q * 1 ≤ l * Q * c := Nat.mul_le_mul_left (l * Q) (Nat.pos_of_ne_zero hne)
        rw [mul_one] at hge
        omega
      rw [hc0, mul_zero] at hc
      omega
  have hsub : (Finset.range (l * Q)).image (fun r => (r % l, r % Q)) ⊆
      Finset.range l ×ˢ Finset.range Q := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hl),
      Finset.mem_range.mpr (Nat.mod_lt r hQ)⟩
  have hcard : (Finset.range l ×ˢ Finset.range Q).card ≤
      ((Finset.range (l * Q)).image (fun r => (r % l, r % Q))).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
      Finset.card_range, Finset.card_range]
  have himg : (Finset.range (l * Q)).image (fun r => (r % l, r % Q)) =
      Finset.range l ×ˢ Finset.range Q :=
    Finset.eq_of_subset_of_card_le hsub hcard
  calc
    ∑ r ∈ Finset.range (l * Q), g r * h r
      = ∑ r ∈ Finset.range (l * Q), g (r % l) * h (r % Q) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [hg r (r % l) (Nat.mod_mod r l).symm, hh r (r % Q) (Nat.mod_mod r Q).symm]
    _ = ∑ p ∈ (Finset.range (l * Q)).image (fun r => (r % l, r % Q)), g p.1 * h p.2 := by
          rw [Finset.sum_image hinj]
    _ = ∑ p ∈ Finset.range l ×ˢ Finset.range Q, g p.1 * h p.2 := by
          rw [himg]
    _ = ∑ x ∈ Finset.range l, ∑ y ∈ Finset.range Q, g x * h y := by
          rw [Finset.sum_product]
    _ = (∑ x ∈ Finset.range l, g x) * (∑ y ∈ Finset.range Q, h y) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.mul_sum]

private lemma coprime_finset_prod (l : ℕ) (S : Finset ℕ) (h : ∀ m ∈ S, Nat.Coprime l m) :
    Nat.Coprime l (∏ m ∈ S, m) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert m S hmS ih =>
    rw [Finset.prod_insert hmS]
    exact (h m (Finset.mem_insert_self m S)).mul_right
      (ih fun m' hm' => h m' (Finset.mem_insert_of_mem hm'))

private lemma sum_range_prod_primes (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime)
    (w : ℕ → ℕ → ℝ) (hw : ∀ l ∈ S, ∀ x y, x % l = y % l → w x l = w y l) :
    ∑ r ∈ Finset.range (∏ l ∈ S, l), ∏ l ∈ S, w r l =
      ∏ l ∈ S, ∑ x ∈ Finset.range l, w x l := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert l S hlS ih =>
    have hl : l.Prime := hS l (Finset.mem_insert_self l S)
    have hS' : ∀ l' ∈ S, l'.Prime := fun l' hl' => hS l' (Finset.mem_insert_of_mem hl')
    have hw' : ∀ l' ∈ S, ∀ x y, x % l' = y % l' → w x l' = w y l' :=
      fun l' hl' => hw l' (Finset.mem_insert_of_mem hl')
    have hQpos : 0 < ∏ l' ∈ S, l' := Finset.prod_pos fun l' hl' => (hS' l' hl').pos
    have hcop : Nat.Coprime l (∏ l' ∈ S, l') := by
      refine coprime_finset_prod l S fun l' hl' => ?_
      exact (Nat.coprime_primes hl (hS' l' hl')).2 fun heq => hlS (heq ▸ hl')
    have hperQ : ∀ x y, x % (∏ l' ∈ S, l') = y % (∏ l' ∈ S, l') →
        (∏ l' ∈ S, w x l') = ∏ l' ∈ S, w y l' := by
      intro x y hxy
      apply Finset.prod_congr rfl
      intro l' hl'
      apply hw' l' hl'
      have hdvd : l' ∣ ∏ m ∈ S, m := Finset.dvd_prod_of_mem _ hl'
      have hmod : Nat.ModEq (∏ m ∈ S, m) x y := hxy
      exact hmod.of_dvd hdvd
    rw [Finset.prod_insert hlS, Finset.prod_insert hlS]
    have hrew : ∑ r ∈ Finset.range (l * ∏ l' ∈ S, l'), ∏ m ∈ insert l S, w r m =
        ∑ r ∈ Finset.range (l * ∏ l' ∈ S, l'), w r l * ∏ l' ∈ S, w r l' := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.prod_insert hlS
    rw [hrew, sum_range_mul_coprime l (∏ l' ∈ S, l') hl.pos hQpos hcop
      (fun r => w r l) (fun r => ∏ l' ∈ S, w r l')
      (hw l (Finset.mem_insert_self l S)) hperQ, ih hS' hw']

private lemma ite_one_root {α : Type*} [Zero α] [DecidableEq α] (P : Prop) [Decidable P]
    (z a : α) (ha : a ≠ 0) (tl : ℝ) (hP : P ↔ z = a) :
    (if P then (1 : ℝ) else if z = 0 then tl else 0) =
      (if z = a then 1 else 0) + (if z = 0 then tl else 0) := by
  by_cases hza : z = a
  · have hPt : P := hP.mpr hza
    subst hza
    simp [hPt, ha]
  · have hPf : ¬ P := fun h => hza (hP.mp h)
    by_cases hz0 : z = 0
    · subst hz0
      simp [hPf, ha.symm]
    · simp [hPf, hza, hz0]

private lemma ite_two_roots {α : Type*} [Zero α] [DecidableEq α] (P : Prop) [Decidable P]
    (z a b : α) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (tl : ℝ) (hP : P ↔ z = a ∨ z = b) :
    (if P then (1 : ℝ) else if z = 0 then tl else 0) =
      (if z = a then 1 else 0) + (if z = b then 1 else 0) + (if z = 0 then tl else 0) := by
  by_cases hza : z = a
  · have hPt : P := hP.mpr (Or.inl hza)
    subst hza
    simp [hPt, hab, ha]
  · by_cases hzb : z = b
    · have hPt : P := hP.mpr (Or.inr hzb)
      subst hzb
      simp [hPt, hab.symm, hb]
    · have hPf : ¬ P := fun h => (hP.mp h).elim hza hzb
      by_cases hz0 : z = 0
      · subst hz0
        simp [hPf, ha.symm, hb.symm]
      · simp [hPf, hza, hzb, hz0]

private lemma single_prime_sum (k N l : ℕ) (p : Fin k → ℕ) (tl : ℝ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hl : l.Prime) (hp : ∀ i, ¬ l ∣ p i) :
    let w := fun x : ℕ =>
      if ∃ i : Fin k, Nat.ModEq l (p i * x) N then (1 : ℝ)
      else if l ∣ x then tl else 0
    ∑ x ∈ Finset.range l, w x =
      if l ∣ N then (1 : ℝ)
      else if ∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j)
      then 1 + tl else (k : ℝ) + tl := by
  classical
  dsimp only
  have : Fact l.Prime := ⟨hl⟩
  let W : ZMod l → ℝ := fun z =>
    if ∃ i : Fin k, (p i : ZMod l) * z = (N : ZMod l) then 1
    else if z = 0 then tl else 0
  have hcast_eq : ∀ x : ℕ,
      (if ∃ i : Fin k, Nat.ModEq l (p i * x) N then (1 : ℝ) else if l ∣ x then tl else 0) =
      W (x : ZMod l) := by
    intro x
    dsimp only [W]
    have h1 : (∃ i : Fin k, Nat.ModEq l (p i * x) N) ↔
        ∃ i : Fin k, (p i : ZMod l) * (x : ZMod l) = (N : ZMod l) := by
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        have hc := (ZMod.natCast_eq_natCast_iff (p i * x) N l).2 hi
        simpa [Nat.cast_mul] using hc
      · rintro ⟨i, hi⟩
        refine ⟨i, (ZMod.natCast_eq_natCast_iff (p i * x) N l).1 ?_⟩
        simpa [Nat.cast_mul] using hi
    have h2 : l ∣ x ↔ (x : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff x l).symm
    split_ifs <;> first | rfl | tauto
  have hsum_zmod : (∑ x ∈ Finset.range l,
      if ∃ i : Fin k, Nat.ModEq l (p i * x) N then (1 : ℝ) else if l ∣ x then tl else 0) =
      ∑ z : ZMod l, W z := by
    trans (∑ x ∈ Finset.range l, W (x : ZMod l))
    · exact Finset.sum_congr rfl fun x _ => hcast_eq x
    · refine Finset.sum_nbij' (fun x => (x : ZMod l)) (fun z => z.val) ?_ ?_ ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro z _
        exact Finset.mem_range.mpr (ZMod.val_lt z)
      · intro x hx
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)
      · intro z _
        exact ZMod.natCast_zmod_val z
      · intro _ _
        rfl
  rw [hsum_zmod]
  have hpz : ∀ i : Fin k, (p i : ZMod l) ≠ 0 :=
    fun i h => hp i ((ZMod.natCast_eq_zero_iff (p i) l).1 h)
  let root : Fin k → ZMod l := fun i => (p i : ZMod l)⁻¹ * (N : ZMod l)
  have hroot_iff : ∀ (i : Fin k) (z : ZMod l),
      (p i : ZMod l) * z = (N : ZMod l) ↔ z = root i := by
    intro i z
    dsimp only [root]
    constructor
    · intro h
      calc
        z = (p i : ZMod l)⁻¹ * ((p i : ZMod l) * z) := by
            rw [← mul_assoc, inv_mul_cancel₀ (hpz i), one_mul]
        _ = (p i : ZMod l)⁻¹ * (N : ZMod l) := by rw [h]
    · intro h
      rw [h, ← mul_assoc, mul_inv_cancel₀ (hpz i), one_mul]
  by_cases hN : l ∣ N
  · have hNz : (N : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff N l).2 hN
    have hW0 : ∀ z : ZMod l, W z = if z = 0 then 1 else 0 := by
      intro z
      dsimp only [W]
      have hex : (∃ i : Fin k, (p i : ZMod l) * z = (N : ZMod l)) ↔ z = 0 := by
        constructor
        · rintro ⟨i, hi⟩
          rw [hroot_iff] at hi
          simpa [root, hNz] using hi
        · intro hz
          refine ⟨⟨0, by omega⟩, ?_⟩
          rw [hz, mul_zero, hNz]
      split_ifs <;> first | rfl | tauto
    simp only [hN, ↓reduceIte]
    rw [Finset.sum_congr rfl fun z _ => hW0 z]
    simp
  · have hNz : (N : ZMod l) ≠ 0 := fun h => hN ((ZMod.natCast_eq_zero_iff N l).1 h)
    have hrne0 : ∀ i : Fin k, root i ≠ 0 := fun i =>
      mul_ne_zero (inv_ne_zero (hpz i)) hNz
    simp only [hN, ↓reduceIte]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with hk1' | hk2'
    · have hno : ¬ ∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j) := by
        rintro ⟨i, j, hij, _⟩
        exact hij (Fin.ext (by omega))
      simp only [hno, ↓reduceIte]
      let i0 : Fin k := ⟨0, by omega⟩
      have hW1 : ∀ z : ZMod l,
          W z = (if z = root i0 then (1 : ℝ) else 0) + (if z = 0 then tl else 0) := by
        intro z
        dsimp only [W]
        have hex : (∃ i : Fin k, (p i : ZMod l) * z = (N : ZMod l)) ↔ z = root i0 := by
          constructor
          · rintro ⟨i, hi⟩
            have hii0 : i = i0 := Fin.ext (by omega)
            rw [hii0, hroot_iff] at hi
            exact hi
          · intro hz
            exact ⟨i0, (hroot_iff i0 z).2 hz⟩
        exact ite_one_root _ z (root i0) (hrne0 i0) tl hex
      rw [Finset.sum_congr rfl fun z _ => hW1 z, Finset.sum_add_distrib]
      simp [hk1']
    · let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro h
        have hval := congrArg Fin.val h
        dsimp only [i0, i1] at hval
        omega
      have hfin2 : ∀ i : Fin k, i = i0 ∨ i = i1 := by
        intro i
        have hi : i.val = 0 ∨ i.val = 1 := by omega
        rcases hi with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      have heq_iff : (∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j)) ↔ root i0 = root i1 := by
        constructor
        · rintro ⟨i, j, hij, hmod⟩
          have hpi : (p i : ZMod l) = (p j : ZMod l) :=
            (ZMod.natCast_eq_natCast_iff (p i) (p j) l).2 hmod
          have hp01 : (p i0 : ZMod l) = (p i1 : ZMod l) := by
            rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
            · exact absurd rfl hij
            · exact hpi
            · exact hpi.symm
            · exact absurd rfl hij
          dsimp only [root]
          rw [hp01]
        · intro hrr
          dsimp only [root] at hrr
          have hinv : (p i0 : ZMod l)⁻¹ = (p i1 : ZMod l)⁻¹ := mul_right_cancel₀ hNz hrr
          have hp01 : (p i0 : ZMod l) = (p i1 : ZMod l) := inv_inj.mp hinv
          exact ⟨i0, i1, hi01, (ZMod.natCast_eq_natCast_iff (p i0) (p i1) l).1 hp01⟩
      by_cases hrr : root i0 = root i1
      · have hyes := heq_iff.mpr hrr
        simp only [hyes, ↓reduceIte]
        have hW1 : ∀ z : ZMod l,
            W z = (if z = root i0 then (1 : ℝ) else 0) + (if z = 0 then tl else 0) := by
          intro z
          dsimp only [W]
          have hex : (∃ i : Fin k, (p i : ZMod l) * z = (N : ZMod l)) ↔ z = root i0 := by
            constructor
            · rintro ⟨i, hi⟩
              rw [hroot_iff] at hi
              rcases hfin2 i with rfl | rfl
              · exact hi
              · rw [← hrr] at hi
                exact hi
            · intro hz
              exact ⟨i0, (hroot_iff i0 z).2 hz⟩
          exact ite_one_root _ z (root i0) (hrne0 i0) tl hex
        rw [Finset.sum_congr rfl fun z _ => hW1 z, Finset.sum_add_distrib]
        simp
      · have hno : ¬ ∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j) := fun h => hrr (heq_iff.mp h)
        simp only [hno, ↓reduceIte]
        have hW2 : ∀ z : ZMod l,
            W z = (if z = root i0 then (1 : ℝ) else 0) +
              (if z = root i1 then (1 : ℝ) else 0) + (if z = 0 then tl else 0) := by
          intro z
          dsimp only [W]
          have hex : (∃ i : Fin k, (p i : ZMod l) * z = (N : ZMod l)) ↔
              z = root i0 ∨ z = root i1 := by
            constructor
            · rintro ⟨i, hi⟩
              rw [hroot_iff] at hi
              rcases hfin2 i with rfl | rfl
              · exact Or.inl hi
              · exact Or.inr hi
            · rintro (hz | hz)
              · exact ⟨i0, (hroot_iff i0 z).2 hz⟩
              · exact ⟨i1, (hroot_iff i1 z).2 hz⟩
          exact ite_two_roots _ z (root i0) (root i1) (hrne0 i0) (hrne0 i1) hrr tl hex
        rw [Finset.sum_congr rfl fun z _ => hW2 z, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [hk2']
        ring

private lemma finset_prod_le_pow_three (S : Finset ℕ) (f : ℕ → ℝ)
    (h0 : ∀ l ∈ S, 0 ≤ f l) (h3 : ∀ l ∈ S, f l ≤ 3) :
    ∏ l ∈ S, f l ≤ (3 : ℝ) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert l S hlS ih =>
    rw [Finset.prod_insert hlS, Finset.card_insert_of_notMem hlS, pow_succ']
    have hfl0 : 0 ≤ f l := h0 l (Finset.mem_insert_self l S)
    have hfl3 : f l ≤ 3 := h3 l (Finset.mem_insert_self l S)
    have hprod0 : 0 ≤ ∏ m ∈ S, f m := Finset.prod_nonneg fun m hm => h0 m (Finset.mem_insert_of_mem hm)
    have hih : ∏ m ∈ S, f m ≤ (3 : ℝ) ^ S.card :=
      ih (fun m hm => h0 m (Finset.mem_insert_of_mem hm))
        (fun m hm => h3 m (Finset.mem_insert_of_mem hm))
    exact mul_le_mul hfl3 hih hprod0 (by norm_num)

private lemma subset_interval_error_bound {k N : ℕ} (P S : Finset ℕ) (hSP : S ⊆ P)
    (p : Fin k → ℕ) (t : ℕ → ℝ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hP : ∀ l ∈ P, l.Prime ∧ 5 ≤ l ∧ 0 ≤ t l ∧ t l ≤ 1 ∧ ∀ i, ¬ l ∣ p i)
    (a H : ℕ) :
    let w := fun r l : ℕ =>
      if ∃ i : Fin k, Nat.ModEq l (p i * r) N then (1 : ℝ)
      else if l ∣ r then t l else 0
    let h := fun l : ℕ => (if l ∣ N then (1 : ℝ)
      else if ∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j)
      then 1 + t l else (k : ℝ) + t l) / (l : ℝ)
    |(∑ r ∈ Finset.Ico a (a + H), ∏ l ∈ S, w r l) - (H : ℝ) * ∏ l ∈ S, h l| ≤
      (3 : ℝ) ^ S.card := by
  classical
  dsimp only
  let w : ℕ → ℕ → ℝ := fun r l =>
    if ∃ i : Fin k, Nat.ModEq l (p i * r) N then 1 else if l ∣ r then t l else 0
  let h : ℕ → ℝ := fun l => (if l ∣ N then (1 : ℝ)
    else if ∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j)
    then 1 + t l else (k : ℝ) + t l) / (l : ℝ)
  let F : ℕ → ℝ := fun r => ∏ l ∈ S, w r l
  let Q : ℕ := ∏ l ∈ S, l
  have hSprime : ∀ l ∈ S, l.Prime := fun l hl => (hP l (hSP hl)).1
  have hQpos : 0 < Q := Finset.prod_pos fun l hl => (hSprime l hl).pos
  have hw_mod : ∀ l ∈ S, ∀ x y, x % l = y % l → w x l = w y l := by
    intro l _ x y hxy
    have hmod : Nat.ModEq l x y := hxy
    dsimp only [w]
    have h1 : (∃ i : Fin k, Nat.ModEq l (p i * x) N) ↔ ∃ i : Fin k, Nat.ModEq l (p i * y) N := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, (Nat.ModEq.mul_left (p i) hmod.symm).trans hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, (Nat.ModEq.mul_left (p i) hmod).trans hi⟩
    have h2 : l ∣ x ↔ l ∣ y := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hxy]
    split_ifs <;> first | rfl | tauto
  have hFper : ∀ x y, x % Q = y % Q → F x = F y := by
    intro x y hxy
    dsimp only [F]
    apply Finset.prod_congr rfl
    intro l hl
    apply hw_mod l hl
    have hdvd : l ∣ Q := Finset.dvd_prod_of_mem _ hl
    have hmod : Nat.ModEq Q x y := hxy
    exact hmod.of_dvd hdvd
  have hFnonneg : ∀ r, 0 ≤ F r := by
    intro r
    refine Finset.prod_nonneg fun l hl => ?_
    have ht0 : 0 ≤ t l := (hP l (hSP hl)).2.2.1
    dsimp only [w]
    split_ifs <;> linarith
  have hperiod_sum : ∑ r ∈ Finset.range Q, F r = (Q : ℝ) * ∏ l ∈ S, h l := by
    dsimp only [F, Q]
    rw [sum_range_prod_primes S hSprime w hw_mod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro l hl
    have hPl := hP l (hSP hl)
    have hsp := single_prime_sum k N l p (t l) hk1 hk2 hPl.1 hPl.2.2.2.2
    have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPl.1.ne_zero
    dsimp only [w, h]
    rw [hsp, mul_div_cancel₀ _ hlne]
  have hMle3 : (Q : ℝ) * ∏ l ∈ S, h l ≤ (3 : ℝ) ^ S.card := by
    dsimp only [Q]
    rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine finset_prod_le_pow_three S (fun l => (l : ℝ) * h l) ?_ ?_
    · intro l hl
      have hPl := hP l (hSP hl)
      have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hPl.1.pos
      have hlne : (l : ℝ) ≠ 0 := ne_of_gt hlpos
      dsimp only [h]
      rw [mul_div_cancel₀ _ hlne]
      have ht0 : 0 ≤ t l := hPl.2.2.1
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      split_ifs <;> linarith
    · intro l hl
      have hPl := hP l (hSP hl)
      have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPl.1.ne_zero
      dsimp only [h]
      rw [mul_div_cancel₀ _ hlne]
      have ht1 : t l ≤ 1 := hPl.2.2.2.1
      have hk2r : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      split_ifs <;> linarith
  have hhnonneg : 0 ≤ ∏ l ∈ S, h l := by
    refine Finset.prod_nonneg fun l hl => ?_
    have hPl := hP l (hSP hl)
    have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hPl.1.pos
    have ht0 : 0 ≤ t l := hPl.2.2.1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp only [h]
    apply div_nonneg _ (le_of_lt hlpos)
    split_ifs <;> linarith
  set q := H / Q
  set rem := H % Q
  have hHdecomp : H = q * Q + rem := by
    have hdiv := Nat.div_add_mod H Q
    rw [mul_comm] at hdiv
    exact hdiv.symm
  have hrem_lt : rem < Q := Nat.mod_lt H hQpos
  have hsplit : ∑ r ∈ Finset.Ico a (a + H), F r =
      (∑ r ∈ Finset.Ico a (a + q * Q), F r) +
      ∑ r ∈ Finset.Ico (a + q * Q) (a + q * Q + rem), F r := by
    have h1 : a ≤ a + q * Q := Nat.le_add_right a (q * Q)
    have h2 : a + q * Q ≤ a + H := by omega
    have h3 : a + H = a + q * Q + rem := by omega
    rw [← Finset.sum_Ico_consecutive F h1 h2, h3]
  have hdiff : (∑ r ∈ Finset.Ico a (a + H), F r) - (H : ℝ) * ∏ l ∈ S, h l =
      (∑ r ∈ Finset.Ico (a + q * Q) (a + q * Q + rem), F r) - (rem : ℝ) * ∏ l ∈ S, h l := by
    rw [hsplit, sum_Ico_mul_period Q a q hQpos F hFper, hperiod_sum]
    have hHr : (H : ℝ) = (q : ℝ) * (Q : ℝ) + (rem : ℝ) := by exact_mod_cast hHdecomp
    rw [hHr]
    ring
  rw [hdiff]
  have hX0 : 0 ≤ ∑ r ∈ Finset.Ico (a + q * Q) (a + q * Q + rem), F r :=
    Finset.sum_nonneg fun r _ => hFnonneg r
  have hXle : ∑ r ∈ Finset.Ico (a + q * Q) (a + q * Q + rem), F r ≤ (Q : ℝ) * ∏ l ∈ S, h l := by
    calc
      ∑ r ∈ Finset.Ico (a + q * Q) (a + q * Q + rem), F r
        ≤ ∑ r ∈ Finset.Ico (a + q * Q) (a + q * Q + Q), F r := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => hFnonneg r
            exact Finset.Ico_subset_Ico_right (by omega)
      _ = ∑ r ∈ Finset.range Q, F r := sum_Ico_mod_eq_range Q (a + q * Q) hQpos F hFper
      _ = (Q : ℝ) * ∏ l ∈ S, h l := hperiod_sum
  have hY0 : 0 ≤ (rem : ℝ) * ∏ l ∈ S, h l := mul_nonneg (Nat.cast_nonneg rem) hhnonneg
  have hYle : (rem : ℝ) * ∏ l ∈ S, h l ≤ (Q : ℝ) * ∏ l ∈ S, h l :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hrem_lt) hhnonneg
  rw [abs_le]
  constructor <;> linarith

theorem Conjectures.Goldbach.FixedEvenSharedRootRandomizedSquareIntervalError : (by
  classical
  exact ∀ (k N : ℕ) (P : Finset ℕ) (p : Fin k → ℕ) (t : ℕ → ℝ)
    (D : Finset (Finset ℕ)) (c : Finset ℕ → ℝ),
    1 ≤ k → k ≤ 2 → D ⊆ P.powerset →
    (∀ l ∈ P, l.Prime ∧ 5 ≤ l ∧ 0 ≤ t l ∧ t l ≤ 1 ∧
      ∀ i, ¬ l ∣ p i) →
    let prob := fun A : Finset ℕ =>
      (∏ l ∈ A, t l) * (∏ l ∈ P \ A, (1 - t l))
    let hit := fun (A : Finset ℕ) (r l : ℕ) =>
      (∃ i : Fin k, Nat.ModEq l (p i * r) N) ∨ (l ∈ A ∧ l ∣ r)
    let h := fun l : ℕ => (if l ∣ N then 1
      else if ∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j)
      then 1 + t l else (k : ℝ) + t l) / (l : ℝ)
    let M := ∑ B ∈ D, ∑ C ∈ D, c B * c C * ∏ l ∈ B ∪ C, h l
    ∀ a H : ℕ,
      |(∑ A ∈ P.powerset, prob A * ∑ r ∈ Finset.Ico a (a+H),
        (∑ B ∈ D.filter (fun B => ∀ l ∈ B, hit A r l), c B)^2) - (H : ℝ) * M|
        ≤ ∑ B ∈ D, ∑ C ∈ D, |c B * c C| * (3 : ℝ)^(B ∪ C).card) := by
  classical
  intro k N P p t D c hk1 hk2 hDP hP prob hit h M a H
  let w : ℕ → ℕ → ℝ := fun r l =>
    if ∃ i : Fin k, Nat.ModEq l (p i * r) N then 1 else if l ∣ r then t l else 0
  have hexpand :
      (∑ A ∈ P.powerset, prob A * ∑ r ∈ Finset.Ico a (a + H),
        (∑ B ∈ D.filter (fun B => ∀ l ∈ B, hit A r l), c B) ^ 2) =
      ∑ B ∈ D, ∑ C ∈ D, c B * c C * (∑ r ∈ Finset.Ico a (a + H), ∏ l ∈ B ∪ C, w r l) := by
    have hsq : ∀ A r,
        (∑ B ∈ D.filter (fun B => ∀ l ∈ B, hit A r l), c B) ^ 2 =
        ∑ B ∈ D, ∑ C ∈ D, c B * c C * (if ∀ l ∈ B ∪ C, hit A r l then (1 : ℝ) else 0) := by
      intro A r
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      have hall_iff : (∀ l ∈ B ∪ C, hit A r l) ↔
          (∀ l ∈ B, hit A r l) ∧ (∀ l ∈ C, hit A r l) := by
        constructor
        · intro hall
          exact ⟨fun l hl => hall l (Finset.mem_union_left C hl),
            fun l hl => hall l (Finset.mem_union_right B hl)⟩
        · rintro ⟨hB, hC⟩ l hl
          rcases Finset.mem_union.mp hl with hlB | hlC
          · exact hB l hlB
          · exact hC l hlC
      split_ifs <;> first | tauto | ring
    calc
      ∑ A ∈ P.powerset, prob A * ∑ r ∈ Finset.Ico a (a + H),
          (∑ B ∈ D.filter (fun B => ∀ l ∈ B, hit A r l), c B) ^ 2
        = ∑ A ∈ P.powerset, ∑ r ∈ Finset.Ico a (a + H),
            ∑ B ∈ D, ∑ C ∈ D,
              prob A * (c B * c C * (if ∀ l ∈ B ∪ C, hit A r l then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro A _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            rw [hsq A r, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro B _
            rw [Finset.mul_sum]
      _ = ∑ r ∈ Finset.Ico a (a + H), ∑ A ∈ P.powerset,
            ∑ B ∈ D, ∑ C ∈ D,
              prob A * (c B * c C * (if ∀ l ∈ B ∪ C, hit A r l then (1 : ℝ) else 0)) := by
            rw [Finset.sum_comm]
      _ = ∑ r ∈ Finset.Ico a (a + H), ∑ B ∈ D, ∑ C ∈ D,
            ∑ A ∈ P.powerset,
              prob A * (c B * c C * (if ∀ l ∈ B ∪ C, hit A r l then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro B _
            rw [Finset.sum_comm]
      _ = ∑ B ∈ D, ∑ C ∈ D, ∑ r ∈ Finset.Ico a (a + H),
            ∑ A ∈ P.powerset,
              prob A * (c B * c C * (if ∀ l ∈ B ∪ C, hit A r l then (1 : ℝ) else 0)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro B _
            rw [Finset.sum_comm]
      _ = ∑ B ∈ D, ∑ C ∈ D, c B * c C * (∑ r ∈ Finset.Ico a (a + H), ∏ l ∈ B ∪ C, w r l) := by
            apply Finset.sum_congr rfl
            intro B hB
            apply Finset.sum_congr rfl
            intro C hC
            have hBCP : B ∪ C ⊆ P := Finset.union_subset
              (Finset.mem_powerset.mp (hDP hB)) (Finset.mem_powerset.mp (hDP hC))
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            have hrew : ∑ A ∈ P.powerset,
                prob A * (c B * c C * (if ∀ l ∈ B ∪ C, hit A r l then (1 : ℝ) else 0)) =
                c B * c C * ∑ A ∈ P.powerset,
                  prob A * (if ∀ l ∈ B ∪ C, hit A r l then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro A _
              ring
            rw [hrew, prod_powerset_hit_sum P (B ∪ C) hBCP p t r]
  have hM : (H : ℝ) * M =
      ∑ B ∈ D, ∑ C ∈ D, c B * c C * ((H : ℝ) * ∏ l ∈ B ∪ C, h l) := by
    dsimp only [M]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    ring
  rw [hexpand, hM, ← Finset.sum_sub_distrib]
  calc
    |∑ B ∈ D, ((∑ C ∈ D, c B * c C * ∑ r ∈ Finset.Ico a (a + H), ∏ l ∈ B ∪ C, w r l) -
        ∑ C ∈ D, c B * c C * ((H : ℝ) * ∏ l ∈ B ∪ C, h l))|
      ≤ ∑ B ∈ D, |(∑ C ∈ D, c B * c C * ∑ r ∈ Finset.Ico a (a + H), ∏ l ∈ B ∪ C, w r l) -
          ∑ C ∈ D, c B * c C * ((H : ℝ) * ∏ l ∈ B ∪ C, h l)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ B ∈ D, ∑ C ∈ D, |c B * c C| * (3 : ℝ) ^ (B ∪ C).card := by
          refine Finset.sum_le_sum fun B hB => ?_
          rw [← Finset.sum_sub_distrib]
          calc
            |∑ C ∈ D, (c B * c C * (∑ r ∈ Finset.Ico a (a + H), ∏ l ∈ B ∪ C, w r l) -
                c B * c C * ((H : ℝ) * ∏ l ∈ B ∪ C, h l))|
              ≤ ∑ C ∈ D, |c B * c C * (∑ r ∈ Finset.Ico a (a + H), ∏ l ∈ B ∪ C, w r l) -
                  c B * c C * ((H : ℝ) * ∏ l ∈ B ∪ C, h l)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ C ∈ D, |c B * c C| * (3 : ℝ) ^ (B ∪ C).card := by
                  refine Finset.sum_le_sum fun C hC => ?_
                  have hBCP : B ∪ C ⊆ P := Finset.union_subset
                    (Finset.mem_powerset.mp (hDP hB)) (Finset.mem_powerset.mp (hDP hC))
                  rw [← mul_sub, abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    (subset_interval_error_bound P (B ∪ C) hBCP p t hk1 hk2 hP a H)
                    (abs_nonneg _)
