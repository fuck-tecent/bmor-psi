import Mathlib

private theorem pf_neg {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a : ZMod p) (ha : a ≠ 0) :
    Even (-a).val ↔ ¬ Even a.val := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨r, hr⟩ := hodd
  have hlt := a.val_lt
  have : NeZero a := ⟨ha⟩
  rw [ZMod.val_neg_of_ne_zero, Nat.even_iff, Nat.even_iff]
  omega

private theorem pf_normal {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (k : ZMod p → ZMod p)
    (hk : ∀ i, i ≠ 0 → k i ≠ 0)
    (h : ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → i ≠ j →
      (Even (k i / (j - i)).val ↔ ¬ Even (k j / (i - j)).val))
    (i j : ZMod p) (hi : i ≠ 0) (hj : j ≠ 0) (d : ZMod p) (hd : d ≠ 0) :
    Even (k i / d).val ↔ Even (k j / d).val := by
  have nz (n : ℕ) (hn : 0 < n) (ht : n < p) : (n : ZMod p) * d ≠ 0 := by
    apply mul_ne_zero _ hd
    intro he
    have ee := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt ht, ZMod.val_zero] at ee
    omega
  have chain (n : ℕ) (hn : 0 < n) (ht : n < p) :
      Even (k ((n : ZMod p) * d) / d).val ↔ Even (k d / d).val := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hzero : n = 0
      · simp [hzero]
      have pos : 0 < n := by omega
      have lt : n < p := by omega
      have e : ((n + 1 : ℕ) : ZMod p) * d - (n : ZMod p) * d = d := by
        push_cast
        ring
      have neq : (n : ZMod p) * d ≠ ((n+1 : ℕ) : ZMod p) * d := by
        intro eq
        rw [eq, sub_self] at e
        exact hd e.symm
      have hh := h _ _ (nz n pos lt) (nz (n+1) hn ht) neq
      have e' := congrArg Neg.neg e
      rw [neg_sub] at e'
      rw [e, e', div_neg_eq_neg_div, pf_neg hp _ (div_ne_zero (hk _ (nz (n+1) hn ht)) hd),
        not_not] at hh
      exact hh.symm.trans (ih pos lt)
  have row (x : ZMod p) (hx : x ≠ 0) :
      Even (k x / d).val ↔ Even (k d / d).val := by
    have pos : 0 < (x / d).val := by
      exact Nat.pos_of_ne_zero (fun he => div_ne_zero hx hd ((ZMod.val_eq_zero _).mp he))
    have hs := chain (x / d).val pos (x / d).val_lt
    rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd] at hs
  exact (row i hi).trans (row j hj).symm

private theorem pf_parity {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a : ZMod p) (ha : a ≠ 0)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ p / 3 + 1 → (Even (a * (r : ZMod p)).val ↔ r ≤ p / 3)) :
    False := by
  obtain ⟨u, hu⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ha0 : a.val ≠ 0 := by simpa using ha
  have ha1 := a.val_lt
  have hae : Even a.val := by simpa using (h 1 le_rfl (by omega)).mpr (by omega)
  obtain ⟨v, hv⟩ := hae
  have add (r : ℕ) :
      (a * ((r+1 : ℕ) : ZMod p)).val = ((a * (r : ZMod p)).val + a.val) % p := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ZMod.val_add]
  have bound (r : ℕ) (hr : r ≤ p/3) :
      (a * (r : ZMod p)).val = r * a.val := by
    induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨w, hw⟩ := (h (r+1) (by omega) (by omega)).mpr hr
      have he : Even (a * (r : ZMod p)).val := by
        by_cases e : r = 0
        · simp [e]
        · exact (h r (by omega) (by omega)).mpr (by omega)
      obtain ⟨z,hz⟩ := he
      have hl := (a * (r : ZMod p)).val_lt
      rw [add] at hw ⊢
      have lt : (a * (r : ZMod p)).val + a.val < p := by
        by_contra! le
        rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (by omega)] at hw
        omega
      rw [Nat.mod_eq_of_lt lt, ih (by omega), Nat.succ_mul]
  have hb := (a * ((p/3 : ℕ) : ZMod p)).val_lt
  rw [bound _ le_rfl] at hb
  have two : a.val = 2 := by
    by_contra ne
    have := Nat.mul_le_mul_left (p/3) (show 4 ≤ a.val by omega)
    omega
  have last := h (p/3+1) (by omega) le_rfl
  rw [add, bound _ le_rfl, two, Nat.mod_eq_of_lt (by omega)] at last
  have := last.mp ⟨p/3+1, by omega⟩
  omega

private theorem pf_wrap {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (hr' : r ≤ p / 3 + 1) :
    r < p ∧ (let u := ((3 * r : ℕ) : ZMod p).val
      (r ≤ p / 3 → r < u ∧ u < p) ∧ (¬ r ≤ p / 3 → 0 < u ∧ u < r)) := by
  have ne : 3 * r ≠ p := by
    intro e
    have hd : 3 ∣ p := ⟨r, e.symm⟩
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with h | h <;> omega
  refine ⟨by omega, ?_⟩
  dsimp only
  rw [ZMod.val_natCast]
  constructor
  · intro h
    rw [Nat.mod_eq_of_lt (by omega : 3 * r < p)]
    omega
  · intro h
    rw [Nat.mod_eq_sub_mod (by omega : p ≤ 3 * r), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem pf_unique {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a b : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ d : ZMod p, d ≠ 0 → (Even (a / d).val ↔ Even (b / d).val)) : a = b := by
  by_contra hne
  have h1 : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have no : ¬ Even (1 : ZMod p).val := by rw [h1]; decide
  have hx : ¬ Even (a / b).val := by
    have t := h b hb
    rw [div_self hb] at t
    exact mt t.mp no
  have hy : ¬ Even (b / a).val := by
    have t := h a ha
    rw [div_self ha] at t
    exact mt t.mpr no
  have hnx : a / b - 1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq hb).mp hne)
  have hny : b / a - 1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq ha).mp (Ne.symm hne))
  have hn : NeZero (b / a - 1) := ⟨hny⟩
  have t := h (a / (a / b - 1)) (div_ne_zero ha hnx)
  have eq : b / (a / (a / b - 1)) = -(b / a - 1) := by
    rw [div_div_eq_mul_div]
    field_simp
    ring
  rw [eq, div_div_eq_mul_div, mul_comm a, mul_div_cancel_right₀ _ ha,
    ZMod.val_neg_of_ne_zero] at t
  rw [Nat.even_iff] at hx hy
  rw [ZMod.val_sub (by omega : (1 : ZMod p).val ≤ (a / b).val),
      ZMod.val_sub (by omega : (1 : ZMod p).val ≤ (b / a).val),
      h1, Nat.even_iff, Nat.even_iff] at t
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := odd
  have hlt := ZMod.val_lt (b / a)
  omega

private theorem pf_coord {p : ℕ} [Fact p.Prime] (A B : ZMod p) (hab : A ≠ B) (r : ℕ)
    (hr : 1 ≤ r) (hrp : r < p) :
    let d := (A-B) / (r : ZMod p)
    let x : ℕ → ZMod p := fun n => B + (n : ZMod p) * d
    d ≠ 0 ∧ x 0 = B ∧ x p = B ∧ x r = A ∧
    x ((↑(3*r : ℕ) : ZMod p).val) = B + 3*(A-B) ∧
    (∀ i j : ℕ, i < j → j < i + p → x i ≠ x j) ∧
    (∀ i : ℕ, x (i+1) - x i = d) := by
  intro d x
  have nz (n : ℕ) (hn : 0 < n) (lt : n < p) : (n : ZMod p) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt lt, ZMod.val_zero] at hv
    omega
  have rd : (r : ZMod p) * d = A - B := mul_div_cancel₀ _ (nz r hr hrp)
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) (nz r hr hrp)
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x]
  · simp [x]
  · unfold x
    rw [rd]
    ring
  · unfold x
    rw [ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, rd]
  · intro i j hij hjp eq
    have he : (i : ZMod p) = j := mul_right_cancel₀ hd (add_left_cancel eq)
    apply nz (j-i) (by omega) (by omega)
    rw [Nat.cast_sub hij.le, he, sub_self]
  · intro i
    unfold x
    push_cast
    ring

private theorem pf_chain (X Y D : ℕ → Prop) (l u : ℕ) (h : l < u)
    (step : ∀ i, l ≤ i → i < u → D i → D (i+1) → (X i ↔ ¬ Y (i+1)))
    (flip : ∀ i, l < i → i < u → D i → (X i ↔ ¬ Y i))
    (allD : ∀ i, l ≤ i → i ≤ u → D i) : X l ↔ ¬ Y u := by
  have aux : ∀ n, l < n → n ≤ u → (X l ↔ ¬ Y n) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn hnu
      have sn := step n (by omega) (by omega) (allD n (by omega) (by omega))
        (allD (n+1) (by omega) hnu)
      by_cases he : l = n
      · exact he.symm ▸ sn
      exact (ih (by omega) (by omega)).trans
        ((flip n (by omega) (by omega) (allD n (by omega) (by omega))).symm.trans sn)
  exact aux u h le_rfl

private theorem pf_arc (X Y D : ℕ → Prop) (l m u : ℕ) (hl : l < m) (hu : m < u)
    (step : ∀ i, l ≤ i → i < u → D i → D (i+1) → (X i ↔ ¬ Y (i+1)))
    (flip : ∀ i, l < i → i < u → D i → (X i ↔ ¬ Y i))
    (hole : ∀ i j, l ≤ i → i < j → j ≤ u → ¬ D i → D j)
    (dm : D m) (P : Prop) (left : D l → (X l ↔ P)) (right : D u → (Y u ↔ ¬ P)) :
    X m ↔ P := by
  by_cases allD : ∀ i, l ≤ i → i ≤ m → D i
  · have h := pf_chain X Y D l m hl (fun i h1 h2 => step i h1 (by omega))
      (fun i h1 h2 => flip i h1 (by omega)) allD
    exact (flip m hl hu dm).trans (h.symm.trans (left (allD l le_rfl hl.le)))
  push Not at allD
  obtain ⟨i, hi, him, di⟩ := allD
  have ilt : i < m := lt_of_le_of_ne him fun e => di (e.symm ▸ dm)
  have good : ∀ j, m ≤ j → j ≤ u → D j := fun j hj hju => hole i j hi (by omega) hju di
  have h := pf_chain X Y D m u hu (fun j h1 h2 => step j (by omega) h2)
    (fun j h1 h2 => flip j (by omega) h2) good
  exact h.trans ((not_congr (right (good u hu.le le_rfl))).trans not_not)

private def pf_tail {p : ℕ} [Fact p.Prime] (t : ZMod p → Fin 3) (k : ZMod p → ZMod p)
    (i d : ZMod p) : Prop := t i = 1 ∨ (t i = 0 ∧ Even (k i / d).val)

private theorem pf_bad {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (t : ZMod p → Fin 3)
    (k : ZMod p → ZMod p) (hk : ∀ i : ZMod p, i ≠ 0 → t i = 0 → k i ≠ 0)
    (h : ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → i ≠ j → (pf_tail t k i (j-i) ↔ ¬ pf_tail t k j (i-j)))
    (A B : ZMod p) (_ha : A ≠ 0) (hab : A ≠ B) (hta : t A ≠ 0)
    (htb : B ≠ 0 → t B ≠ 0 ∧ t B ≠ t A)
    (reg : ∀ i : ZMod p, i ≠ 0 → i ≠ A → i ≠ B → t i = 0)
    (hc : B + 3 * (A - B) ≠ 0) : False := by
  let C := B + 3 * (A - B)
  have hC : C ≠ 0 := hc
  have h3 : (3 : ZMod p) ≠ 0 := by
    have hh := ZMod.val_natCast_of_lt (by omega : 3 < p)
    norm_num at hh
    intro he
    simp [he] at hh
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hh := ZMod.val_natCast_of_lt (by omega : 2 < p)
    norm_num at hh
    intro he
    simp [he] at hh
  have tc : t C = 0 := by
    apply reg C hC
    · intro he
      apply mul_ne_zero h2 (sub_ne_zero.mpr hab)
      calc 2 * (A-B) = C-A := by unfold C; ring
           _ = 0 := sub_eq_zero.mpr he
    · intro he
      exact mul_ne_zero h3 (sub_ne_zero.mpr hab) (add_eq_left.mp he)
  let a := k C / (A - B)
  have anz : a ≠ 0 := div_ne_zero (hk C hC tc) (sub_ne_zero.mpr hab)
  have pattern : ∀ r : ℕ, 1 ≤ r → r ≤ p / 3 + 1 →
      (Even (a * (r : ZMod p)).val ↔ if r ≤ p / 3 then t A = 1 else t A ≠ 1) := by
    intro r hr hr'
    let m := ((↑(3 * r : ℕ) : ZMod p).val)
    let d := (A - B) / (r : ZMod p)
    let x : ℕ → ZMod p := fun n => B + (n : ZMod p) * d
    obtain ⟨hrp, before, after⟩ := pf_wrap hp r hr hr'
    obtain ⟨hd, x0, xp, xr, xm, inj, inc⟩ := pf_coord A B hab r hr hrp
    change x 0 = B at x0
    change x p = B at xp
    change x r = A at xr
    change x m = C at xm
    let X := fun i => pf_tail t k (x i) d
    let Y := fun i => pf_tail t k (x i) (-d)
    let D := fun i => x i ≠ 0
    have dm : D m := by unfold D; rw [xm]; exact hC
    have step (i : ℕ) (h1 : D i) (h2 : D (i+1)) : X i ↔ ¬ Y (i+1) := by
      have e : x (i+1) - x i = d := inc i
      have z := h (x i) (x (i+1)) h1 h2 (inj i (i+1) (by omega) (by omega))
      rw [← neg_sub (x (i+1)) (x i), e] at z
      exact z
    have flip (i : ℕ) (h0 : 0 < i) (hi : i < p) (hne : i ≠ r) (di : D i) :
        X i ↔ ¬ Y i := by
      have ti : t (x i) = 0 := by
        apply reg _ di
        · rw [← xr]
          rcases lt_or_gt_of_ne hne with hl | hl
          · exact inj i r hl (by omega)
          · exact (inj r i hl (by omega)).symm
        · rw [← x0]; exact (inj 0 i h0 (by omega)).symm
      have hf := pf_neg hp (k (x i) / d) (div_ne_zero (hk _ di ti) hd)
      simp [X, Y, pf_tail, ti, div_neg, hf]
    have hole (i j : ℕ) (hij : i < j) (hj : j < i + p) (miss : ¬ D i) : D j := by
      have e : x i = 0 := not_not.mp miss
      exact fun hj0 => inj i j hij hj (e.trans hj0.symm)
    have endA (w : ZMod p) : pf_tail t k (x r) w ↔ t A = 1 := by
      simp [pf_tail, xr, hta]
    have endB (w : ZMod p) (hb : B ≠ 0) : pf_tail t k B w ↔ t A ≠ 1 := by
      obtain ⟨ht, hne⟩ := htb hb
      simp only [pf_tail, ht, false_and, or_false]
      omega
    have equiv : Even (a * (r : ZMod p)).val ↔ X m := by
      have eq : k C / d = a * (r : ZMod p) := by
        unfold d a
        rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      simp [X, xm, pf_tail, tc, eq]
    apply equiv.trans
    split
    next hle =>
      obtain ⟨h1, h2⟩ := before hle
      apply pf_arc X Y D r m p h1 h2 (fun i _ _ => step i)
        (fun i lo hi => flip i (by omega) hi (by omega))
        (fun i j lo ij hi => hole i j ij (by omega)) dm
      · exact fun _ => endA d
      · unfold D Y
        rw [xp]
        exact endB (-d)
    next hgt =>
      obtain ⟨h1, h2⟩ := after hgt
      apply pf_arc X Y D 0 m r h1 h2 (fun i _ _ => step i)
        (fun i lo hi => flip i lo (by omega) (by omega))
        (fun i j _ ij hi => hole i j ij (by omega)) dm
      · unfold D X
        rw [x0]
        exact endB d
      · exact fun _ => (endA (-d)).trans not_not.symm
  by_cases ht : t A = 1
  · apply pf_parity hp a anz
    intro r h1 h2
    simpa [ht] using pattern r h1 h2
  apply pf_parity hp (-a) (neg_ne_zero.mpr anz)
  intro r h1 h2
  have nr : (r : ZMod p) ≠ 0 := by
    intro he
    have hv := ZMod.val_natCast_of_lt (by omega : r < p)
    rw [he, ZMod.val_zero] at hv
    omega
  rw [neg_mul, pf_neg hp _ (mul_ne_zero anz nr), pattern r h1 h2]
  simp [ht]

theorem Conjectures.PerfectFactorsSixtyFour.PrimeCutRigidity : (by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p →
    ∀ (t : ZMod p → Fin 3) (k : ZMod p → ZMod p),
      (∀ i : ZMod p, i ≠ 0 → t i = 0 → k i ≠ 0) →
      (∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → t i ≠ 0 → t i = t j → i = j) →
      (let tail : ZMod p → ZMod p → Prop :=
         fun i d => t i = 1 ∨ (t i = 0 ∧ Even (k i / d).val)
       ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → i ≠ j →
         (tail i (j - i) ↔ ¬ tail j (i - j))) →
      ∃ a : ZMod p, a ≠ 0 ∧ ∀ i : ZMod p, i ≠ 0 → t i = 0 ∧ k i = a) := by
  classical
  intro p hprim hp t k hk ht h
  have nz (n : ℕ) (hn : 0 < n) (hl : n < p) : (n : ZMod p) ≠ 0 := by
    intro he
    have e := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hl, ZMod.val_zero] at e
    omega
  have allreg (A : ZMod p) (ha : A ≠ 0) : t A = 0 := by
    by_contra hta
    by_cases ex : ∃ B : ZMod p, B ≠ 0 ∧ B ≠ A ∧ t B ≠ 0
    · obtain ⟨B, hb, hba, htb⟩ := ex
      have neq : t B ≠ t A := fun e => hba (ht B A hb ha htb e)
      have reg (i : ZMod p) (hi : i ≠ 0) (ia : i ≠ A) (ib : i ≠ B) : t i = 0 := by
        by_contra hti
        have na : t i ≠ t A := fun e => ia (ht i A hi ha hti e)
        have nb : t i ≠ t B := fun e => ib (ht i B hi hb hti e)
        omega
      by_cases hc : B + 3 * (A - B) = 0
      · have nf : (5 : ZMod p) ≠ 0 := by exact_mod_cast nz 5 (by decide) (by omega)
        apply pf_bad hp t k hk h B A hb hba htb (fun _ => ⟨hta, Ne.symm neq⟩)
          (fun i hi ib ia => reg i hi ia ib)
        intro hc'
        apply mul_ne_zero nf ha
        linear_combination 3 * hc + 2 * hc'
      · exact pf_bad hp t k hk h A B ha (Ne.symm hba) hta (fun _ => ⟨htb, neq⟩) reg hc
    · have reg (i : ZMod p) (hi : i ≠ 0) (ia : i ≠ A) (_ : i ≠ 0) : t i = 0 := by
        by_contra hti
        exact ex ⟨i, hi, ia, hti⟩
      have nth : (3 : ZMod p) ≠ 0 := by exact_mod_cast nz 3 (by decide) (by omega)
      apply pf_bad hp t k hk h A 0 ha ha hta (fun h0 => (h0 rfl).elim) reg
      simpa using mul_ne_zero nth ha
  have knz (i : ZMod p) (hi : i ≠ 0) := hk i hi (allreg i hi)
  have normal (i j : ZMod p) (hi : i ≠ 0) (hj : j ≠ 0) (ij : i ≠ j) :
      Even (k i / (j-i)).val ↔ ¬ Even (k j / (i-j)).val := by
    simpa [allreg i hi, allreg j hj] using h i j hi hj ij
  refine ⟨k 1, knz 1 one_ne_zero, ?_⟩
  intro i hi
  exact ⟨allreg i hi, pf_unique hp (k i) (k 1) (knz i hi) (knz 1 one_ne_zero)
    (pf_normal hp k knz normal i 1 hi one_ne_zero)⟩
