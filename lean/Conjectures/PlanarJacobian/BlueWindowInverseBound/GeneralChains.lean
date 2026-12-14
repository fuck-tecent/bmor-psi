import Conjectures.PlanarJacobian.DegreeWindowReduction

namespace BlueWindowClass.Chain

open DegreeWindow.Chain

def terminalPQ (p q : ℕ) (s : State) : Bool :=
  let z := s.b * s.ell - s.a
  let v := (p + q) * s.b - 1
  decide (s.b < z) && ((p * z) % v == 0 || (q * z) % v == 0)

inductive CompletePQ (p q : ℕ) : State → Prop where
  | stop {s} (hend : terminalPQ p q s = true) : CompletePQ p q s
  | descend {s : State} {dx j : ℕ}
      (hc : canDescend s = true) (hx : dx < s.a) (hy : j < s.b)
      (he : edge s dx (j + 1) = true) (ha : above s dx (j + 1) = true)
      (rest : CompletePQ p q (next s dx (j + 1))) : CompletePQ p q s
  | translate {s : State} {dx j g : ℕ}
      (hc : canDescend s = true) (hx : dx < s.a) (hy : j < s.b)
      (he : edge s dx (j + 1) = true) (ha : above s dx (j + 1) = false)
      (hg : g < Nat.gcd dx (j + 1)) (hlt : g + 1 < s.b) (hlo : s.b - (j + 1) < g + 1)
      (hv : (shift s dx (j + 1) (g + 1)).a < (shift s dx (j + 1) (g + 1)).ell * (g + 1))
      (rest : CompletePQ p q (shift s dx (j + 1) (g + 1))) : CompletePQ p q s

theorem stop_of_equationPQ {p q : ℕ} {s : State} {d k : ℕ} (hd : d = p ∨ d = q)
    (hb : s.b < s.b * s.ell - s.a)
    (hk : ((p + q) * s.b - 1) * k = d * (s.b * s.ell - s.a)) : CompletePQ p q s := by
  have hmod : (d * (s.b * s.ell - s.a)) % ((p + q) * s.b - 1) = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨k, hk.symm⟩
  apply CompletePQ.stop
  rcases hd with rfl | rfl <;> simp [terminalPQ, hb, hmod]

private def scan (pred : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => pred n || scan pred n

private theorem scan_hit {pred : ℕ → Bool} {i n : ℕ} (hi : i < n) (hp : pred i = true) :
    scan pred n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.or_eq_true]
    by_cases h : i = n
    · exact Or.inl (h ▸ hp)
    · exact Or.inr (ih (by omega))

private def searchPQ (p q : ℕ) : ℕ → State → Bool
  | 0, s => terminalPQ p q s
  | fuel + 1, s =>
    terminalPQ p q s || (canDescend s &&
      scan (fun dx => scan (fun j =>
        let dy := j + 1
        edge s dx dy &&
          if above s dx dy then searchPQ p q fuel (next s dx dy)
          else scan (fun g =>
            let t := shift s dx dy (g + 1)
            decide (g + 1 < s.b) && decide (s.b - dy < g + 1) &&
              decide (t.a < t.ell * (g + 1)) && searchPQ p q fuel t) (Nat.gcd dx dy)
      ) s.b) s.a)

private theorem foundPQ {p q : ℕ} {s : State} (h : CompletePQ p q s) {fuel : ℕ} (hf : s.b ≤ fuel) :
    searchPQ p q fuel s = true := by
  induction h generalizing fuel with
  | stop hend =>
    cases fuel <;> simp only [searchPQ, hend, Bool.true_or]
  | @descend s dx j hc hx hy he ha _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [searchPQ, Bool.or_eq_true]
      right
      rw [hc, Bool.true_and]
      apply scan_hit hx
      apply scan_hit hy
      simp only [he, ha, if_true, Bool.true_and]
      apply ih
      change s.b - (j + 1) ≤ n
      omega
  | @translate s dx j g hc hx hy he ha hg hlt hlo hv _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [searchPQ, Bool.or_eq_true]
      right
      rw [hc, Bool.true_and]
      apply scan_hit hx
      apply scan_hit hy
      simp only [he, ha, Bool.false_eq_true, if_false, Bool.true_and]
      apply scan_hit hg
      simp only [hlt, hlo, hv, decide_true, Bool.true_and]
      apply ih
      change g + 1 ≤ n
      omega

def allowedCorner (p q a b : ℕ) : Bool :=
  (p == 2 && q == 3 &&
    ((a == 5 && b == 20) || (a == 7 && b == 21) || (a == 5 && b == 25) ||
     (a == 8 && b == 24) || (a == 9 && b == 24) || (a == 5 && b == 30) ||
     (a == 7 && b == 28) || (a == 8 && b == 28) || (a == 9 && b == 27) ||
     (a == 5 && b == 35) || (a == 8 && b == 32))) ||
  (p == 3 && q == 4 &&
    ((a == 4 && b == 12) || (a == 4 && b == 16) ||
     (a == 4 && b == 20) || (a == 4 && b == 24))) ||
  (p == 5 && q == 7 && a == 4 && b == 12)

private def badForQ (q : ℕ) : Bool :=
  let maxG := 124 / q
  scan (fun p =>
    decide (2 ≤ p) && decide (p < q) && decide (Nat.gcd p q == 1) &&
    scan (fun a =>
      decide (0 < a) &&
      scan (fun b =>
        decide (a < b) && decide (a + b ≤ maxG) &&
        !allowedCorner p q a b && searchPQ p q b (start a b)
      ) (maxG + 1)
    ) (maxG / 2 + 1)
  ) q

private theorem check_q3 : badForQ 3 = false := by decide +kernel
private theorem check_q4 : badForQ 4 = false := by decide +kernel
private theorem check_q5 : badForQ 5 = false := by decide +kernel
private theorem check_q6_10 :
    scan (fun i => badForQ (i + 6)) 5 = false := by decide +kernel
private theorem check_q11_20 :
    scan (fun i => badForQ (i + 11)) 10 = false := by decide +kernel
private theorem check_q21_41 :
    scan (fun i => badForQ (i + 21)) 21 = false := by decide +kernel

private theorem badForQ_false {q : ℕ} (hq3 : 3 ≤ q) (hq41 : q ≤ 41) : badForQ q = false := by
  by_cases h3 : q = 3
  · exact h3 ▸ check_q3
  by_cases h4 : q = 4
  · exact h4 ▸ check_q4
  by_cases h5 : q = 5
  · exact h5 ▸ check_q5
  by_cases h10 : q ≤ 10
  · by_contra h
    have ht : badForQ q = true := by cases hb : badForQ q <;> simp_all
    have hit := scan_hit (pred := fun i => badForQ (i + 6)) (i := q - 6) (n := 5) (by omega)
      (by rwa [show q - 6 + 6 = q by omega])
    rw [check_q6_10] at hit
    contradiction
  by_cases h20 : q ≤ 20
  · by_contra h
    have ht : badForQ q = true := by cases hb : badForQ q <;> simp_all
    have hit := scan_hit (pred := fun i => badForQ (i + 11)) (i := q - 11) (n := 10) (by omega)
      (by rwa [show q - 11 + 11 = q by omega])
    rw [check_q11_20] at hit
    contradiction
  · by_contra h
    have ht : badForQ q = true := by cases hb : badForQ q <;> simp_all
    have hit := scan_hit (pred := fun i => badForQ (i + 21)) (i := q - 21) (n := 21) (by omega)
      (by rwa [show q - 21 + 21 = q by omega])
    rw [check_q21_41] at hit
    contradiction

theorem classify_below_125 {p q a b : ℕ}
    (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (ha : 0 < a) (hab : a < b) (hbound : q * (a + b) < 125)
    (h : CompletePQ p q (start a b)) :
    allowedCorner p q a b = true := by
  have hq3 : 3 ≤ q := by omega
  have hab3 : 3 ≤ a + b := by omega
  have hq41 : q ≤ 41 := by
    by_contra hgt
    have h42 : 42 ≤ q := by omega
    have : 42 * 3 ≤ q * (a + b) := Nat.mul_le_mul h42 hab3
    omega
  have hmaxG : a + b ≤ 124 / q := by
    have : q * (a + b) ≤ 124 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact this)
  by_contra hbad
  have hall : allowedCorner p q a b = false := by
    cases hc : allowedCorner p q a b <;> simp_all
  have hs : searchPQ p q b (start a b) = true := foundPQ h (le_refl b)
  have hhit : badForQ q = true := by
    unfold badForQ
    apply scan_hit hpq
    simp only [hp, hpq, hcop.gcd_eq_one, decide_true, Bool.true_and, beq_self_eq_true]
    apply scan_hit (show a < 124 / q / 2 + 1 by omega)
    simp only [ha, decide_true, Bool.true_and]
    apply scan_hit (show b < 124 / q + 1 by omega)
    simp only [hab, hmaxG, hall, hs, decide_true, Bool.not_false, Bool.true_and]
  rw [badForQ_false hq3 hq41] at hhit
  contradiction

inductive StepPQ (p q : ℕ) (s : State) : ℕ → ℕ → ℕ → Prop where
  | descend {dx j : ℕ}
      (hc : canDescend s = true) (hx : dx < s.a) (hy : j < s.b)
      (he : edge s dx (j + 1) = true) (ha : above s dx (j + 1) = true)
      (rest : CompletePQ p q (next s dx (j + 1))) :
      StepPQ p q s (s.a - dx) (s.b - (j + 1)) 0
  | translate {dx j g : ℕ}
      (hc : canDescend s = true) (hx : dx < s.a) (hy : j < s.b)
      (he : edge s dx (j + 1) = true) (ha : above s dx (j + 1) = false)
      (hg : g < Nat.gcd dx (j + 1)) (hlt : g + 1 < s.b) (hlo : s.b - (j + 1) < g + 1)
      (hv : (shift s dx (j + 1) (g + 1)).a < (shift s dx (j + 1) (g + 1)).ell * (g + 1))
      (rest : CompletePQ p q (shift s dx (j + 1) (g + 1))) :
      StepPQ p q s (s.a - dx) (s.b - (j + 1)) (g + 1)

theorem CompletePQ.first {p q : ℕ} {s : State} (h : CompletePQ p q s)
    (ht : terminalPQ p q s = false) : ∃ x y g, StepPQ p q s x y g := by
  cases h with
  | stop hend => rw [ht] at hend; contradiction
  | descend hc hx hy he ha rest => exact ⟨_, _, _, StepPQ.descend hc hx hy he ha rest⟩
  | translate hc hx hy he ha hg hlt hlo hv rest =>
    exact ⟨_, _, _, StepPQ.translate hc hx hy he ha hg hlt hlo hv rest⟩

theorem StepPQ.tail {p q : ℕ} {s : State} {x y g : ℕ} (h : StepPQ p q s x y g) :
    CompletePQ p q (child s x y g) := by
  cases h with
  | @descend dx j _ hx hy _ _ rest =>
    have hdx : s.a - (s.a - dx) = dx := by omega
    have hdy : s.b - (s.b - (j + 1)) = j + 1 := by omega
    simp only [child, hdx, hdy, ite_true]
    exact rest
  | @translate dx j g _ hx hy _ _ _ _ _ _ rest =>
    have hdx : s.a - (s.a - dx) = dx := by omega
    have hdy : s.b - (s.b - (j + 1)) = j + 1 := by omega
    have hne : g + 1 ≠ 0 := by omega
    simp only [child, hdx, hdy, if_neg hne]
    exact rest

theorem StepPQ.complete {p q : ℕ} {s : State} {x y g : ℕ} (h : StepPQ p q s x y g) :
    CompletePQ p q s := by
  cases h with
  | descend hc hx hy he ha rest => exact CompletePQ.descend hc hx hy he ha rest
  | translate hc hx hy he ha hg hlt hlo hv rest =>
    exact CompletePQ.translate hc hx hy he ha hg hlt hlo hv rest

private def badStepPQ (p q : ℕ) (s : State) (ok : ℕ → ℕ → ℕ → Bool) : Bool :=
  scan (fun dx => scan (fun j =>
    let dy := j + 1
    edge s dx dy &&
      if above s dx dy then !ok (s.a - dx) (s.b - dy) 0 && searchPQ p q s.b (next s dx dy)
      else scan (fun g =>
        let t := shift s dx dy (g + 1)
        decide (g + 1 < s.b) && decide (s.b - dy < g + 1) &&
          decide (t.a < t.ell * (g + 1)) && !ok (s.a - dx) (s.b - dy) (g + 1) &&
          searchPQ p q s.b t) (Nat.gcd dx dy)
    ) s.b) s.a

private theorem forced_stepPQ {p q : ℕ} {s : State} {ok : ℕ → ℕ → ℕ → Bool} {x y g : ℕ}
    (h : StepPQ p q s x y g) (ht : badStepPQ p q s ok = false) : ok x y g = true := by
  by_contra hbad
  have hof : ok x y g = false := by cases hc : ok x y g <;> simp_all
  have hhit : badStepPQ p q s ok = true := by
    cases h with
    | @descend dx j _ hx hy he ha rest =>
      apply scan_hit hx
      apply scan_hit hy
      have hf := foundPQ rest (fuel := s.b) (Nat.sub_le _ _)
      simp only [he, ha, ite_true, hof, Bool.not_false, hf, Bool.true_and]
    | @translate dx j g _ hx hy he ha hg hlt hlo hv rest =>
      apply scan_hit hx
      apply scan_hit hy
      simp only [he, ha, Bool.false_eq_true, ite_false, Bool.true_and]
      apply scan_hit hg
      have hf := foundPQ rest (fuel := s.b) (Nat.le_of_lt hlt)
      simp only [hlt, hlo, hv, decide_true, hof, Bool.not_false, hf, Bool.true_and]
  rw [ht] at hhit
  contradiction

private def eq3 (u v m x y g : ℕ) : Bool := x == u && y == v && g == m

theorem step_5_20 {x y g : ℕ} (h : StepPQ 2 3 (start 5 20) x y g) :
    (x = 1 ∧ y = 0 ∧ g = 2) ∨ (x = 1 ∧ y = 0 ∧ g = 3) := by
  have hk := forced_stepPQ h (ok := fun x y g => eq3 1 0 2 x y g || eq3 1 0 3 x y g) (by decide +kernel)
  simp only [eq3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp

theorem step_7_21 {x y g : ℕ} (h : StepPQ 2 3 (start 7 21) x y g) :
    (x = 2 ∧ y = 1 ∧ g = 5) ∨ (x = 1 ∧ y = 0 ∧ g = 2) := by
  have hk := forced_stepPQ h (ok := fun x y g => eq3 2 1 5 x y g || eq3 1 0 2 x y g) (by decide +kernel)
  simp only [eq3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp

theorem step_5_25 {x y g : ℕ} (h : StepPQ 2 3 (start 5 25) x y g) :
    x = 5 ∧ y = 20 ∧ g = 0 := by
  have hk := forced_stepPQ h (ok := eq3 5 20 0) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_5_25_second {x y g : ℕ} (h : StepPQ 2 3 (next (start 5 25) 0 5) x y g) :
    (x = 1 ∧ y = 0 ∧ g = 2) ∨ (x = 1 ∧ y = 0 ∧ g = 3) := by
  have hk := forced_stepPQ h (ok := fun x y g => eq3 1 0 2 x y g || eq3 1 0 3 x y g) (by decide +kernel)
  simp only [eq3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp

theorem step_8_24 {x y g : ℕ} (h : StepPQ 2 3 (start 8 24) x y g) :
    x = 2 ∧ y = 0 ∧ g = 6 := by
  have hk := forced_stepPQ h (ok := eq3 2 0 6) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_8_24_second {x y g : ℕ} (h : StepPQ 2 3 (shift (start 8 24) 6 24 6) x y g) :
    x = 5 ∧ y = 2 ∧ g = 0 := by
  have hk := forced_stepPQ h (ok := eq3 5 2 0) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_9_24 {x y g : ℕ} (h : StepPQ 2 3 (start 9 24) x y g) :
    x = 1 ∧ y = 0 ∧ g = 8 := by
  have hk := forced_stepPQ h (ok := eq3 1 0 8) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_5_30 {x y g : ℕ} (h : StepPQ 2 3 (start 5 30) x y g) :
    x = 5 ∧ y = 20 ∧ g = 0 := by
  have hk := forced_stepPQ h (ok := eq3 5 20 0) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_5_30_second {x y g : ℕ} (h : StepPQ 2 3 (next (start 5 30) 0 10) x y g) :
    (x = 1 ∧ y = 0 ∧ g = 2) ∨ (x = 1 ∧ y = 0 ∧ g = 3) := by
  have hk := forced_stepPQ h (ok := fun x y g => eq3 1 0 2 x y g || eq3 1 0 3 x y g) (by decide +kernel)
  simp only [eq3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp

theorem step_7_28 {x y g : ℕ} (h : StepPQ 2 3 (start 7 28) x y g) :
    x = 7 ∧ y = 21 ∧ g = 0 := by
  have hk := forced_stepPQ h (ok := eq3 7 21 0) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_7_28_second {x y g : ℕ} (h : StepPQ 2 3 (next (start 7 28) 0 7) x y g) :
    (x = 2 ∧ y = 1 ∧ g = 5) ∨ (x = 1 ∧ y = 0 ∧ g = 2) := by
  have hk := forced_stepPQ h (ok := fun x y g => eq3 2 1 5 x y g || eq3 1 0 2 x y g) (by decide +kernel)
  simp only [eq3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp

theorem step_5_35 {x y g : ℕ} (h : StepPQ 2 3 (start 5 35) x y g) :
    x = 5 ∧ y = 20 ∧ g = 0 := by
  have hk := forced_stepPQ h (ok := eq3 5 20 0) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_5_35_second {x y g : ℕ} (h : StepPQ 2 3 (next (start 5 35) 0 15) x y g) :
    (x = 1 ∧ y = 0 ∧ g = 2) ∨ (x = 1 ∧ y = 0 ∧ g = 3) := by
  have hk := forced_stepPQ h (ok := fun x y g => eq3 1 0 2 x y g || eq3 1 0 3 x y g) (by decide +kernel)
  simp only [eq3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp

theorem step_8_32 {x y g : ℕ} (h : StepPQ 2 3 (start 8 32) x y g) :
    (x = 8 ∧ y = 28 ∧ g = 0) ∨ (x = 8 ∧ y = 24 ∧ g = 0) := by
  have hk := forced_stepPQ h (ok := fun x y g => eq3 8 28 0 x y g || eq3 8 24 0 x y g) (by decide +kernel)
  simp only [eq3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp

theorem step_8_32_second_28 {x y g : ℕ} (h : StepPQ 2 3 (next (start 8 32) 0 4) x y g) :
    x = 1 ∧ y = 0 ∧ g = 7 := by
  have hk := forced_stepPQ h (ok := eq3 1 0 7) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_8_32_second_24 {x y g : ℕ} (h : StepPQ 2 3 (next (start 8 32) 0 8) x y g) :
    x = 2 ∧ y = 0 ∧ g = 6 := by
  have hk := forced_stepPQ h (ok := eq3 2 0 6) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_4_12_34 {x y g : ℕ} (h : StepPQ 3 4 (start 4 12) x y g) :
    x = 1 ∧ y = 0 ∧ g = 3 := by
  have hk := forced_stepPQ h (ok := eq3 1 0 3) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_4_16_34 {x y g : ℕ} (h : StepPQ 3 4 (start 4 16) x y g) :
    x = 4 ∧ y = 12 ∧ g = 0 := by
  have hk := forced_stepPQ h (ok := eq3 4 12 0) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_4_16_34_second {x y g : ℕ} (h : StepPQ 3 4 (next (start 4 16) 0 4) x y g) :
    x = 1 ∧ y = 0 ∧ g = 3 := by
  have hk := forced_stepPQ h (ok := eq3 1 0 3) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_4_20_34 {x y g : ℕ} (h : StepPQ 3 4 (start 4 20) x y g) :
    x = 4 ∧ y = 12 ∧ g = 0 := by
  have hk := forced_stepPQ h (ok := eq3 4 12 0) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_4_20_34_second {x y g : ℕ} (h : StepPQ 3 4 (next (start 4 20) 0 8) x y g) :
    x = 1 ∧ y = 0 ∧ g = 3 := by
  have hk := forced_stepPQ h (ok := eq3 1 0 3) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_4_24_34 {x y g : ℕ} (h : StepPQ 3 4 (start 4 24) x y g) :
    x = 4 ∧ y = 12 ∧ g = 0 := by
  have hk := forced_stepPQ h (ok := eq3 4 12 0) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_4_24_34_second {x y g : ℕ} (h : StepPQ 3 4 (next (start 4 24) 0 12) x y g) :
    x = 1 ∧ y = 0 ∧ g = 3 := by
  have hk := forced_stepPQ h (ok := eq3 1 0 3) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

theorem step_4_12_57 {x y g : ℕ} (h : StepPQ 5 7 (start 4 12) x y g) :
    x = 1 ∧ y = 0 ∧ g = 3 := by
  have hk := forced_stepPQ h (ok := eq3 1 0 3) (by decide +kernel)
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

end BlueWindowClass.Chain
