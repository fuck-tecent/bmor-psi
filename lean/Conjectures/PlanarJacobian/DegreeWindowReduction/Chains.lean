import Mathlib.Data.Nat.Basic

namespace DegreeWindow.Chain

/- Arithmetic part of Guccione et al., arXiv:1708.07936, §§2–3.
   A state stores (a/ell,b), the previous descent slope x/y and
   the lattice length of the previous edge. The initial length 0
   allows every denominator. -/
structure State where
  a : ℕ
  ell : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  steps : ℕ

def start (a b : ℕ) : State := ⟨a, 1, b, 0, 0, 0⟩

/-- The terminal equation (5b - 1) k = d (b ell - a), d = 2 or 3. -/
def terminal (s : State) : Bool :=
  let z := s.b * s.ell - s.a
  let v := 5 * s.b - 1
  decide (s.b < z) && ((2 * z) % v == 0 || (3 * z) % v == 0)

/-- The new denominator must exceed one and divide all three integers. -/
def canDescend (s : State) : Bool :=
  Nat.gcd (Nat.gcd s.a s.b) s.steps != 1

/-- Endpoint (a-dx, b-dy) in the current denominator.
    The quotient (rho + sigma)/weight is num/det. Only the adjacent
    divisibility from Remark 2.24 and (2.11) is used here. -/
def edge (s : State) (dx dy : ℕ) : Bool :=
  let den := s.ell * dy
  let det := s.a * dy - s.b * dx
  let num := den - dx
  let q := det / Nat.gcd det num
  decide (dx < den) && decide (0 < det) &&
  (s.y == 0 || decide (s.x * den < dx * s.y)) &&
  (s.a - dx != s.ell * (s.b - dy)) &&
  (s.ell != 1 || dx != 0 || decide (s.a < s.b - dy)) &&
  decide (1 < q) && (s.a % q == 0) && (s.b % q == 0) && (s.steps % q == 0)

def above (s : State) (dx dy : ℕ) : Bool :=
  decide (s.a - dx < s.ell * (s.b - dy))

def next (s : State) (dx dy : ℕ) : State :=
  ⟨s.a - dx, s.ell, s.b - dy, dx, s.ell * dy, Nat.gcd dx dy⟩

/-- Translation by a root of multiplicity gamma in the ramified ring.
    The denominator is multiplied by dy / gcd(dx,dy). -/
def shift (s : State) (dx dy gamma : ℕ) : State :=
  let n := Nat.gcd dx dy
  let gap := dy / n
  ⟨s.a * gap - (s.b - gamma) * (dx / n), s.ell * gap, gamma,
    dx, s.ell * dy, n⟩

/-- An overapproximation of the arithmetic consequences of Theorem 2.20.
    No table of starting corners, bound on the chain length, or list of
    last lower corners is assumed. -/
inductive Complete : State → Prop where
  | stop {s} (hend : terminal s = true) : Complete s
  | descend {s : State} {dx j : ℕ}
      (hc : canDescend s = true) (hx : dx < s.a) (hy : j < s.b)
      (he : edge s dx (j+1) = true) (ha : above s dx (j+1) = true)
      (rest : Complete (next s dx (j+1))) : Complete s
  | translate {s : State} {dx j g : ℕ}
      (hc : canDescend s = true) (hx : dx < s.a) (hy : j < s.b)
      (he : edge s dx (j+1) = true) (ha : above s dx (j+1) = false)
      (hg : g < Nat.gcd dx (j+1)) (hlt : g+1 < s.b) (hlo : s.b - (j+1) < g+1)
      (hv : (shift s dx (j+1) (g+1)).a < (shift s dx (j+1) (g+1)).ell * (g+1))
      (rest : Complete (shift s dx (j+1) (g+1))) : Complete s

/-- Insert either orientation of the exact terminal equation. -/
theorem stop_of_equation {s : State} {d k : ℕ} (hd : d = 2 ∨ d = 3)
    (hb : s.b < s.b * s.ell - s.a)
    (hk : (5 * s.b - 1) * k = d * (s.b * s.ell - s.a)) : Complete s := by
  have hmod : (d * (s.b * s.ell - s.a)) % (5 * s.b - 1) = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨k, hk.symm⟩
  apply Complete.stop
  rcases hd with rfl | rfl <;> simp [terminal, hb, hmod]

theorem canDescend_of_divisor {s : State} {q : ℕ} (hq : 1 < q)
    (hx : q ∣ s.a) (hy : q ∣ s.b) (hp : q ∣ s.steps) : canDescend s = true := by
  have hd := Nat.dvd_gcd (Nat.dvd_gcd hx hy) hp
  have hne : Nat.gcd (Nat.gcd s.a s.b) s.steps ≠ 1 := by
    intro h
    rw [h] at hd
    exact (ne_of_gt hq) (Nat.eq_one_of_dvd_one hd)
  simp [canDescend, hne]

private def scan (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => p n || scan p n

private theorem scan_hit {p : ℕ → Bool} {i n : ℕ} (hi : i < n) (hp : p i = true) :
    scan p n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.or_eq_true]
    by_cases h : i = n
    · exact Or.inl (h ▸ hp)
    · exact Or.inr (ih (by omega))

private def search : ℕ → State → Bool
  | 0, s => terminal s
  | fuel+1, s =>
    terminal s || (canDescend s &&
      scan (fun dx => scan (fun j =>
        let dy := j+1
        edge s dx dy &&
          if above s dx dy then search fuel (next s dx dy)
          else scan (fun g =>
            let t := shift s dx dy (g+1)
            decide (g+1 < s.b) && decide (s.b-dy < g+1) &&
              decide (t.a < t.ell * (g+1)) && search fuel t) (Nat.gcd dx dy)
      ) s.b) s.a)

private theorem found {s : State} (h : Complete s) {fuel : ℕ} (hf : s.b ≤ fuel) :
    search fuel s = true := by
  induction h generalizing fuel with
  | stop hend =>
    cases fuel <;> simp only [search, hend, Bool.true_or]
  | @descend s dx j hc hx hy he ha _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [search, Bool.or_eq_true]
      right
      rw [hc, Bool.true_and]
      apply scan_hit hx
      apply scan_hit hy
      simp only [he, ha, if_true, Bool.true_and]
      apply ih
      change s.b - (j+1) ≤ n
      omega
  | @translate s dx j g hc hx hy he ha hg hlt hlo hv _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [search, Bool.or_eq_true]
      right
      rw [hc, Bool.true_and]
      apply scan_hit hx
      apply scan_hit hy
      simp only [he, ha, Bool.false_eq_true, if_false, Bool.true_and]
      apply scan_hit hg
      simp only [hlt, hlo, hv, decide_true, Bool.true_and]
      apply ih
      change g+1 ≤ n
      omega

/-- The inverse change of coordinates can have positive degrees m and n.
    In the rectangular normal form the relation is a*m + b*n = 36. -/
private def fits (a b : ℕ) : Bool :=
  scan (fun n => decide (0 < n) && decide (b*n < 36) && ((36 - b*n) % a == 0)) 36

private def goal (a b : ℕ) : Bool :=
  (a == 8 && b == 28) || (a == 9 && b == 27)

private def row (a : ℕ) : Bool :=
  scan (fun b => decide (a < b) && decide (a+b ≤ 36) &&
    !goal a b && fits a b && search b (start a b)) 36

private theorem check1 : row 1 = false := by decide +kernel
private theorem check2 : row 2 = false := by decide +kernel
private theorem check3 : row 3 = false := by decide +kernel
private theorem check4 : row 4 = false := by decide +kernel
private theorem check5 : row 5 = false := by decide +kernel
private theorem check6 : row 6 = false := by decide +kernel
private theorem check7 : row 7 = false := by decide +kernel
private theorem check8 : row 8 = false := by decide +kernel
private theorem check9 : row 9 = false := by decide +kernel
private theorem check10 : row 10 = false := by decide +kernel
private theorem check11 : row 11 = false := by decide +kernel
private theorem check12 : row 12 = false := by decide +kernel
private theorem check13 : row 13 = false := by decide +kernel
private theorem check14 : row 14 = false := by decide +kernel
private theorem check15 : row 15 = false := by decide +kernel
private theorem check16 : row 16 = false := by decide +kernel
private theorem check17 : row 17 = false := by decide +kernel

private theorem table (a : ℕ) (ha : 0 < a) (hu : a < 18) : row a = false := by
  have hc : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17

/-- Eliminate all other rectangular corners for the degree pair (72,108),
    conditional only on the stated degree relation and a complete chain. -/
theorem classify {a b m n : ℕ} (ha : 0 < a) (hab : a < b)
    (hm : 0 < m) (hn : 0 < n) (hd : a*m + b*n = 36) (h : Complete (start a b)) :
    (a = 8 ∧ b = 28) ∨ (a = 9 ∧ b = 27) := by
  have ham := Nat.le_mul_of_pos_right a hm
  have hbn := Nat.le_mul_of_pos_right b hn
  have hnb : n ≤ b*n := by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right n (by omega)
  have hfit : fits a b = true := by
    apply scan_hit (i := n) (by omega)
    have hsub : 36 - b*n = a*m := by omega
    have hlt : b*n < 36 := by omega
    simp only [hn, hlt, hsub, decide_true, Bool.true_and, Nat.mul_mod_right, beq_self_eq_true]
  have hpath := found h (fuel := b) (Nat.le_refl b)
  by_contra hbad
  have hgoal : goal a b = false := by
    simp [goal]
    omega
  have hrow : row a = true := by
    apply scan_hit (i := b) (by omega)
    have hub : a+b ≤ 36 := by omega
    simp only [hab, hub, decide_true, hgoal, Bool.not_false, hfit, hpath, Bool.true_and]
  have ht := table a ha (by omega)
  rw [ht] at hrow
  contradiction

/-- The surviving rectangles force both inverse coordinate degrees to be one. -/
theorem recover {a b m n : ℕ} (ha : 0 < a) (hab : a < b)
    (hm : 0 < m) (hn : 0 < n) (hd : 2*a*m + 2*b*n = 72)
    (h : Complete (start a b)) :
    m = 1 ∧ n = 1 ∧ ((a = 8 ∧ b = 28) ∨ (a = 9 ∧ b = 27)) := by
  simp only [Nat.mul_assoc] at hd
  have hc := classify ha hab hm hn (by omega : a*m + b*n = 36) h
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- A marked first edge of a complete chain. The indices are the endpoint
    numerator, endpoint height, and translation multiplicity (zero for a
    direct descent). The constructors retain completeness of the tail. -/
inductive Step (s : State) : ℕ → ℕ → ℕ → Prop where
  | descend {dx j : ℕ}
      (hc : canDescend s = true) (hx : dx < s.a) (hy : j < s.b)
      (he : edge s dx (j+1) = true) (ha : above s dx (j+1) = true)
      (rest : Complete (next s dx (j+1))) :
      Step s (s.a-dx) (s.b-(j+1)) 0
  | translate {dx j g : ℕ}
      (hc : canDescend s = true) (hx : dx < s.a) (hy : j < s.b)
      (he : edge s dx (j+1) = true) (ha : above s dx (j+1) = false)
      (hg : g < Nat.gcd dx (j+1)) (hlt : g+1 < s.b) (hlo : s.b - (j+1) < g+1)
      (hv : (shift s dx (j+1) (g+1)).a < (shift s dx (j+1) (g+1)).ell * (g+1))
      (rest : Complete (shift s dx (j+1) (g+1))) :
      Step s (s.a-dx) (s.b-(j+1)) (g+1)

theorem Complete.first {s : State} (h : Complete s) (ht : terminal s = false) :
    ∃ x y g, Step s x y g := by
  cases h with
  | stop hend => rw [ht] at hend; contradiction
  | descend hc hx hy he ha rest =>
    exact ⟨_, _, _, Step.descend hc hx hy he ha rest⟩
  | translate hc hx hy he ha hg hlt hlo hv rest =>
    exact ⟨_, _, _, Step.translate hc hx hy he ha hg hlt hlo hv rest⟩

def child (s : State) (x y g : ℕ) : State :=
  if g = 0 then next s (s.a-x) (s.b-y) else shift s (s.a-x) (s.b-y) g

theorem Step.tail {s : State} {x y g : ℕ} (h : Step s x y g) :
    Complete (child s x y g) := by
  cases h with
  | @descend dx j _ hx hy _ _ rest =>
    have hdx : s.a - (s.a-dx) = dx := by omega
    have hdy : s.b - (s.b-(j+1)) = j+1 := by omega
    simp only [child, hdx, hdy, ite_true]
    exact rest
  | @translate dx j g _ hx hy _ _ _ _ _ _ rest =>
    have hdx : s.a - (s.a-dx) = dx := by omega
    have hdy : s.b - (s.b-(j+1)) = j+1 := by omega
    have hne : g+1 ≠ 0 := by omega
    simp only [child, hdx, hdy, if_neg hne]
    exact rest

/-- Search for a complete first step differing from (u,v,m). -/
private def differentStep (s : State) (u v m : ℕ) : Bool :=
  scan (fun dx => scan (fun j =>
    let dy := j+1
    let differs (g : ℕ) := decide (¬ (s.a-dx = u ∧ s.b-dy = v ∧ g = m))
    edge s dx dy &&
      if above s dx dy then differs 0 && search s.b (next s dx dy)
      else scan (fun g =>
        let t := shift s dx dy (g+1)
        decide (g+1 < s.b) && decide (s.b-dy < g+1) &&
          decide (t.a < t.ell * (g+1)) && differs (g+1) &&
          search s.b t) (Nat.gcd dx dy)
    ) s.b) s.a

private theorem forced {s : State} {x y g u v m : ℕ} (h : Step s x y g)
    (ht : differentStep s u v m = false) : x = u ∧ y = v ∧ g = m := by
  by_contra hbad
  have hhit : differentStep s u v m = true := by
    cases h with
    | @descend dx j _ hx hy he ha rest =>
      apply scan_hit hx
      apply scan_hit hy
      have hf := found rest (fuel := s.b) (Nat.sub_le _ _)
      simp only [he, ha, ite_true, hbad, not_false_eq_true, decide_true, hf, Bool.true_and]
    | @translate dx j g _ hx hy he ha hg hlt hlo hv rest =>
      apply scan_hit hx
      apply scan_hit hy
      simp only [he, ha, Bool.false_eq_true, ite_false, Bool.true_and]
      apply scan_hit hg
      have hf := found rest (fuel := s.b) (Nat.le_of_lt hlt)
      simp only [hlt, hlo, hv, hbad, not_false_eq_true, decide_true, hf, Bool.true_and]
  rw [ht] at hhit
  contradiction

theorem first_8_28 {x y g : ℕ} (h : Step (start 8 28) x y g) :
    x = 1 ∧ y = 0 ∧ g = 7 :=
  forced h (by decide +kernel)

theorem first_9_27 {x y g : ℕ} (h : Step (start 9 27) x y g) :
    x = 9 ∧ y = 24 ∧ g = 0 :=
  forced h (by decide +kernel)

theorem first_9_24 {x y g : ℕ} (h : Step (start 9 24) x y g) :
    x = 1 ∧ y = 0 ∧ g = 8 :=
  forced h (by decide +kernel)

theorem second_9_27 {x y g : ℕ} (h : Step (next (start 9 27) 0 3) x y g) :
    x = 1 ∧ y = 0 ∧ g = 8 :=
  forced h (by decide +kernel)

theorem chain_8_28 (h : Complete (start 8 28)) :
    Step (start 8 28) 1 0 7 := by
  obtain ⟨x, y, g, hs⟩ := h.first (by decide +kernel)
  obtain ⟨rfl, rfl, rfl⟩ := first_8_28 hs
  exact hs

theorem chain_9_27 (h : Complete (start 9 27)) :
    Step (start 9 27) 9 24 0 ∧ Step (next (start 9 27) 0 3) 1 0 8 := by
  obtain ⟨x, y, g, hs⟩ := h.first (by decide +kernel)
  obtain ⟨rfl, rfl, rfl⟩ := first_9_27 hs
  have ht : Complete (next (start 9 27) 0 3) := hs.tail
  obtain ⟨x, y, g, hnext⟩ := ht.first (by decide +kernel)
  obtain ⟨rfl, rfl, rfl⟩ := second_9_27 hnext
  exact ⟨hs, hnext⟩

end DegreeWindow.Chain
