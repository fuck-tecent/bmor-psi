import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace Tm18DivRoundAux

abbrev Config := Fin 18 × (ℤ → Bool)
abbrev Move := Bool × Bool × Fin 18
abbrev Row := Option Move × Option Move
abbrev Machine := Fin 18 → Row

def step (M : Machine) (c : Config) : Option Config :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def run (M : Machine) (c : Config) (t : ℕ) : Option Config :=
  Nat.rec (motive := fun _ => Option Config) (some c)
    (fun _ previous => previous.bind (step M)) t

def M_prim : Machine := fun s : Fin 18 =>
  if s.1 = 0 then (some (true, false, (9 : Fin 18)), some (true, false, (0 : Fin 18)))
  else if s.1 = 1 then (some (false, false, (1 : Fin 18)), some (false, false, (11 : Fin 18)))
  else if s.1 = 2 then (some (false, true, (3 : Fin 18)), some (true, false, (8 : Fin 18)))
  else if s.1 = 3 then (some (true, true, (3 : Fin 18)), some (false, true, (4 : Fin 18)))
  else if s.1 = 4 then (some (true, true, (5 : Fin 18)), some (true, true, (4 : Fin 18)))
  else if s.1 = 5 then (some (false, false, (0 : Fin 18)), some (false, false, (6 : Fin 18)))
  else if s.1 = 6 then (some (true, false, (7 : Fin 18)), some (true, false, (6 : Fin 18)))
  else if s.1 = 7 then (some (true, true, (2 : Fin 18)), some (false, false, (7 : Fin 18)))
  else if s.1 = 8 then (some (false, true, (2 : Fin 18)), some (false, false, (8 : Fin 18)))
  else if s.1 = 9 then (some (true, false, (12 : Fin 18)), some (true, true, (1 : Fin 18)))
  else if s.1 = 10 then (some (false, false, (8 : Fin 18)), some (false, false, (10 : Fin 18)))
  else if s.1 = 11 then (some (true, false, (0 : Fin 18)), some (true, false, (10 : Fin 18)))
  else (none, none)

lemma run_add (M : Machine) (c : Config) (s t : ℕ) :
    run M c (s + t) = (run M c s).bind (fun d => run M d t) := by
  induction t with
  | zero =>
    change run M c s = (run M c s).bind some
    cases run M c s <;> rfl
  | succ n ih =>
    change (run M c (s + n)).bind (step M) = (run M c s).bind (fun d => (run M d n).bind (step M))
    rw [ih, Option.bind_assoc]

lemma run_trans {M : Machine} {c d e : Config} {s t : ℕ}
    (h1 : run M c s = some d) (h2 : run M d t = some e) :
    run M c (s + t) = some e := by
  rw [run_add, h1]; exact h2

lemma step_at (s : Fin 18) (f : ℤ → Bool) (b bit right : Bool) (q : Fin 18)
    (hb : f 0 = b)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (bit, right, q)) :
    run M_prim (s, f) 1 = some (q, fun i =>
      let j := i + (if right then (1 : ℤ) else -1)
      if j = 0 then bit else f j) := by
  change step M_prim (s, f) = _
  unfold step
  dsimp only
  simp only [hb, hm]
  rfl

lemma step_R (s : Fin 18) (f : ℤ → Bool) (b bit : Bool) (q : Fin 18)
    (hb : f 0 = b)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (bit, true, q)) :
    run M_prim (s, f) 1 = some (q, fun i => if i + 1 = 0 then bit else f (i + 1)) := by
  simpa using step_at s f b bit true q hb hm

lemma step_L (s : Fin 18) (f : ℤ → Bool) (b bit : Bool) (q : Fin 18)
    (hb : f 0 = b)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (bit, false, q)) :
    run M_prim (s, f) 1 = some (q, fun i => if i + (-1) = 0 then bit else f (i + (-1))) := by
  simpa using step_at s f b bit false q hb hm

lemma scan_right (s : Fin 18) (b w : Bool) (f : ℤ → Bool) (n : ℕ)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (w, true, s))
    (hf : ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → f i = b) :
    run M_prim (s, f) n = some (s, fun i => if -(n : ℤ) ≤ i ∧ i < 0 then w else f (i + (n : ℤ))) := by
  induction n generalizing f with
  | zero =>
    change some (s, f) = some (s, _)
    congr 1; apply Prod.ext; · rfl
    · funext i; simp
  | succ m ih =>
    have h0 : f 0 = b := hf 0 (by omega) (by omega)
    have h1 := step_R s f b w s h0 hm
    set f' : ℤ → Bool := fun i => if i + 1 = 0 then w else f (i + 1)
    have hf' : ∀ i : ℤ, 0 ≤ i → i < (m : ℤ) → f' i = b := by
      intro i hi1 hi2
      dsimp only [f']
      rw [if_neg (by omega)]
      exact hf (i + 1) (by omega) (by omega)
    have h2 := ih f' hf'
    have htot : run M_prim (s, f) (m + 1) =
        some (s, fun i => if -(m : ℤ) ≤ i ∧ i < 0 then w else f' (i + (m : ℤ))) := by
      rw [show m + 1 = 1 + m by omega]
      exact run_trans h1 h2
    rw [htot]
    congr 1; apply Prod.ext; · rfl
    · funext i
      dsimp only [f']
      split_ifs <;> first | rfl | (congr 1; omega) | omega

lemma scan_left (s : Fin 18) (b w : Bool) (f : ℤ → Bool) (n : ℕ)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (w, false, s))
    (hf : ∀ i : ℤ, -(n : ℤ) < i → i ≤ 0 → f i = b) :
    run M_prim (s, f) n = some (s, fun i => if 0 < i ∧ i ≤ (n : ℤ) then w else f (i - (n : ℤ))) := by
  induction n generalizing f with
  | zero =>
    change some (s, f) = some (s, _)
    congr 1; apply Prod.ext; · rfl
    · funext i; simp
  | succ m ih =>
    have h0 : f 0 = b := hf 0 (by omega) (by omega)
    have h1 := step_L s f b w s h0 hm
    set f' : ℤ → Bool := fun i => if i + (-1) = 0 then w else f (i + (-1))
    have hf' : ∀ i : ℤ, -(m : ℤ) < i → i ≤ 0 → f' i = b := by
      intro i hi1 hi2
      dsimp only [f']
      rw [if_neg (by omega)]
      exact hf (i + (-1)) (by omega) (by omega)
    have h2 := ih f' hf'
    have htot : run M_prim (s, f) (m + 1) =
        some (s, fun i => if 0 < i ∧ i ≤ (m : ℤ) then w else f' (i - (m : ℤ))) := by
      rw [show m + 1 = 1 + m by omega]
      exact run_trans h1 h2
    rw [htot]
    congr 1; apply Prod.ext; · rfl
    · funext i
      dsimp only [f']
      split_ifs <;> first | rfl | (congr 1; omega) | omega

def invTape (d k r j : ℕ) : ℤ → Bool := fun i =>
  decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
    ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
    ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ) - (j : ℤ)))

lemma one_round (d k r j : ℕ) (hjd : j < d) (hjr : j < r) :
    run M_prim ((2 : Fin 18), invTape d k r j) (2 * d + 2 * k + 5) =
      some ((2 : Fin 18), invTape d k r (j + 1)) := by
  have p1 : run M_prim (2, invTape d k r j) 1 =
      some (3, fun i => decide ((-(j : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
        ((d : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1) ∨
        ((d : ℤ) + (k : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ)))) := by
    have h := step_R 2 (invTape d k r j) false false 3 (by simp [invTape]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t1 : ℤ → Bool := fun i => decide ((-(j : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
    ((d : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1) ∨
    ((d : ℤ) + (k : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ)))
  have p2 : run M_prim (3, t1) (d - j - 1) =
      some (3, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
        (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ)) ∨
        ((k : ℤ) + (j : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))) := by
    have h := scan_right 3 false true t1 (d - j - 1) (by decide) (by intro i hi1 hi2; simp [t1]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t1]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t2 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
    (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ)) ∨
    ((k : ℤ) + (j : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p3 : run M_prim (3, t2) 1 =
      some (4, fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 2) ∨
        (-((d - j : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) - 1) ∨
        ((k : ℤ) + (j : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ)))) := by
    have h := step_R 3 t2 true false 4 (by simp [t2]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t2]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t3 : ℤ → Bool := fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 2) ∨
    (-((d - j : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) - 1) ∨
    ((k : ℤ) + (j : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ)))
  have p4 : run M_prim (4, t3) (k + j) =
      some (4, fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
        (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (1 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ)))) := by
    have h := scan_right 4 true true t3 (k + j) (by decide) (by intro i hi1 hi2; simp [t3]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t3]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t4 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
    (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (1 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ)))
  have p5 : run M_prim (4, t4) 1 =
      some (5, fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
        (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 3) ∨
        (-((k + j + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (0 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ) - 1))) := by
    have h := step_R 4 t4 false true 5 (by simp [t4]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t4]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t5 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
    (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 3) ∨
    (-((k + j + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (0 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ) - 1))
  have p6 : run M_prim (5, t5) 1 =
      some (6, fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
        (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∨
        (2 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ)))) := by
    have h := step_L 5 t5 true false 6 (by simp [t5]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t5]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t6 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
    (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∨
    (2 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ)))
  have p7 : run M_prim (6, t6) (k + j + 1) =
      some (6, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
        (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 1) ∨
        ((k : ℤ) + (j : ℤ) + 3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))) := by
    have h := scan_left 6 true true t6 (k + j + 1) (by decide) (by intro i hi1 hi2; simp [t6]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t6]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t7 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
    (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 1) ∨
    ((k : ℤ) + (j : ℤ) + 3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p8 : run M_prim (6, t7) 1 =
      some (7, fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ)) ∨
        (-((d - j - 2 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∧ 1 ≤ d - j - 1 ∨
        (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 2) ∨
        ((k : ℤ) + (j : ℤ) + 4 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2))) := by
    have h := step_L 6 t7 false true 7 (by simp [t7]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t7]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t8 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ)) ∨
    (-((d - j - 2 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∧ 1 ≤ d - j - 1 ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 2) ∨
    ((k : ℤ) + (j : ℤ) + 4 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2))
  have p9 : run M_prim (7, t8) (d - j - 1) =
      some (7, fun i => decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
        ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
        ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ) + 1))) := by
    have h := scan_left 7 true false t8 (d - j - 1) (by decide) (by intro i hi1 hi2; simp [t8]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t8]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t9 : ℤ → Bool := fun i => decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
    ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
    ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ) + 1))
  have p10 : run M_prim (7, t9) 1 = some (2, invTape d k r (j + 1)) := by
    have h := step_R 7 t9 false true 2 (by simp [t9]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t9, invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  have hall := run_trans (run_trans (run_trans (run_trans (run_trans
    (run_trans (run_trans (run_trans (run_trans p1 p2) p3) p4) p5) p6) p7) p8) p9) p10
  convert hall using 2
  omega

lemma loop_rounds (d k r j : ℕ) (hjd : j ≤ d) (hjr : j ≤ r) :
    run M_prim ((2 : Fin 18), invTape d k r 0) (j * (2 * d + 2 * k + 5)) =
      some ((2 : Fin 18), invTape d k r j) := by
  induction j with
  | zero => simp [run]
  | succ m ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := one_round d k r m (by omega) (by omega)
    have htot := run_trans h1 h2
    convert htot using 2
    ring

lemma rewind_phase (d k r : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) :
    run M_prim ((2 : Fin 18), invTape d k r d) (d + 2) =
      some ((2 : Fin 18), invTape d (k + d) (r - d) 0) := by
  have p1 : run M_prim (2, invTape d k r d) 1 =
      some (8, fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
        ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ)))) := by
    have h := step_L 2 (invTape d k r d) true true 8 (by simp [invTape]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t1 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
    ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ)))
  have p2 : run M_prim (8, t1) d =
      some (8, fun i => decide (((d : ℤ) + 1 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 1) ∨
        (2 * (d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ)))) := by
    have h := scan_left 8 true false t1 d (by decide) (by intro i hi1 hi2; simp [t1]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t1]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t2 : ℤ → Bool := fun i => decide (((d : ℤ) + 1 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 1) ∨
    (2 * (d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ)))
  have p3 : run M_prim (8, t2) 1 = some (2, invTape d (k + d) (r - d) 0) := by
    have h := step_R 8 t2 false false 2 (by simp [t2]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t2, invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  have htot := run_trans (run_trans p1 p2) p3
  convert htot using 2
  omega

lemma reduce_to_rem (d : ℕ) (hd : 1 ≤ d) :
    ∀ (r k : ℕ), ∃ (k' r' t : ℕ),
      r' < d ∧ k' + r' = k + r ∧ r' % d = r % d ∧
      run M_prim ((2 : Fin 18), invTape d k r 0) t = some ((2 : Fin 18), invTape d k' r' 0) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k
    by_cases hr : r < d
    · exact ⟨k, r, 0, hr, rfl, rfl, rfl⟩
    · have hdr : d ≤ r := by omega
      have h1 := loop_rounds d k r d le_rfl hdr
      have h2 := rewind_phase d k r hd hdr
      have hstep := run_trans h1 h2
      obtain ⟨k', r', t2, hr', hsum, hmod, hrun⟩ := ih (r - d) (by omega) (k + d)
      refine ⟨k', r', d * (2 * d + 2 * k + 5) + (d + 2) + t2, hr', by omega, ?_, run_trans hstep hrun⟩
      have hrm : (r - d) % d = r % d := by
        have hreq : r = (r - d) + d := by omega
        conv_rhs => rw [hreq]
        rw [Nat.add_mod_right]
      omega

def state9Tape (d k r : ℕ) : ℤ → Bool := fun i =>
  decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ)) ∨
    ((-((d - r - 2 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∧ 1 ≤ d - r - 1) ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2))

lemma rem_to_state9 (d k r : ℕ) (hd : 1 ≤ d) (hr : r < d) :
    ∃ t : ℕ, 0 < t ∧ run M_prim ((2 : Fin 18), invTape d k r r) t = some ((9 : Fin 18), state9Tape d k r) := by
  have p1 : run M_prim (2, invTape d k r r) 1 =
      some (3, fun i => decide ((-(r : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
        ((d : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1))) := by
    have h := step_R 2 (invTape d k r r) false false 3 (by simp [invTape]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t1 : ℤ → Bool := fun i => decide ((-(r : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
    ((d : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1))
  have p2 : run M_prim (3, t1) (d - r - 1) =
      some (3, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
        (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ)))) := by
    have h := scan_right 3 false true t1 (d - r - 1) (by decide) (by intro i hi1 hi2; simp [t1]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t1]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t2 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
    (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ)))
  have p3 : run M_prim (3, t2) 1 =
      some (4, fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 2) ∨
        (-((d - r : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) - 1))) := by
    have h := step_R 3 t2 true false 4 (by simp [t2]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t2]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t3 : ℤ → Bool := fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 2) ∨
    (-((d - r : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) - 1))
  have p4 : run M_prim (4, t3) (k + r) =
      some (4, fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
        (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ -1))) := by
    have h := scan_right 4 true true t3 (k + r) (by decide) (by intro i hi1 hi2; simp [t3]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t3]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t4 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
    (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ -1))
  have p5 : run M_prim (4, t4) 1 =
      some (5, fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
        (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 3) ∨
        (-((k + r + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1))) := by
    have h := step_R 4 t4 false true 5 (by simp [t4]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t4]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t5 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
    (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 3) ∨
    (-((k + r + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1))
  have p6 : run M_prim (5, t5) 1 =
      some (0, fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
        (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ 0))) := by
    have h := step_L 5 t5 false false 0 (by simp [t5]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t5]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t6 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
    (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ 0))
  have p7 : run M_prim (0, t6) (k + r + 1) =
      some (0, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
        (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))) := by
    have h := scan_left 0 true true t6 (k + r + 1) (by decide) (by intro i hi1 hi2; simp [t6]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t6]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t7 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
    (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p8 : run M_prim (0, t7) 1 = some (9, state9Tape d k r) := by
    have h := step_L 0 t7 false true 9 (by simp [t7]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t7, state9Tape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  exact ⟨_, by omega, run_trans (run_trans (run_trans (run_trans (run_trans (run_trans (run_trans p1 p2) p3) p4) p5) p6) p7) p8⟩

lemma state9_div (d k r m : ℕ) (hd : 1 ≤ d) (hreq : r + 1 = d) (hm : d + k + 1 + r = m) :
    run M_prim ((9 : Fin 18), state9Tape d k r) 1 =
      some ((12 : Fin 18), fun i : ℤ => decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ))) := by
  have h := step_L 9 (state9Tape d k r) false true 12 (by simp [state9Tape]; omega) (by decide)
  rw [h]; congr 1; apply Prod.ext; · rfl
  · funext i; dsimp only [state9Tape]; split_ifs
    · simp; omega
    · apply decide_eq_decide.mpr; omega

lemma state9_ndiv (d k r m : ℕ) (hd : 1 ≤ d) (hr : r + 1 < d) (hm : d + k + 1 + r = m) :
    ∃ t : ℕ, 0 < t ∧
      run M_prim ((9 : Fin 18), state9Tape d k r) t =
        some ((2 : Fin 18), fun i : ℤ =>
          decide (i = ((d - 1 : ℕ) : ℤ) ∨ (((d - 1 : ℕ) : ℤ) + 2 ≤ i ∧ i ≤ (m : ℤ)))) := by
  have p9 : run M_prim (9, state9Tape d k r) 1 =
      some (1, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
        (-(d : ℤ) + (r : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))) := by
    have h := step_R 9 (state9Tape d k r) true true 1 (by simp [state9Tape]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [state9Tape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t9 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
    (-(d : ℤ) + (r : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p10 : run M_prim (1, t9) 1 =
      some (11, fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ)) ∨
        (-(d : ℤ) + (r : ℤ) + 2 ≤ i ∧ i ≤ 0) ∨
        (2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2))) := by
    have h := step_L 1 t9 true false 11 (by simp [t9]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t9]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t10 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ)) ∨
    (-(d : ℤ) + (r : ℤ) + 2 ≤ i ∧ i ≤ 0) ∨
    (2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2))
  have p11 : run M_prim (11, t10) 1 =
      some (10, fun i => decide ((-(d : ℤ) + 2 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) + 1) ∨
        (-(d : ℤ) + (r : ℤ) + 3 ≤ i ∧ i ≤ 1) ∨
        (3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 3))) := by
    have h := step_L 11 t10 true true 10 (by simp [t10]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t10]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t11 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 2 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) + 1) ∨
    (-(d : ℤ) + (r : ℤ) + 3 ≤ i ∧ i ≤ 1) ∨
    (3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 3))
  have p12 : run M_prim (10, t11) (d - r - 2) =
      some (10, fun i => decide ((-(r : ℤ) ≤ i ∧ i ≤ -1) ∨
        (i = (d : ℤ) - (r : ℤ) - 1) ∨
        ((d : ℤ) - (r : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1))) := by
    have h := scan_left 10 true false t11 (d - r - 2) (by decide) (by intro i hi1 hi2; simp [t11]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t11]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t12 : ℤ → Bool := fun i => decide ((-(r : ℤ) ≤ i ∧ i ≤ -1) ∨
    (i = (d : ℤ) - (r : ℤ) - 1) ∨
    ((d : ℤ) - (r : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1))
  have p13 : run M_prim (10, t12) 1 =
      some (8, fun i => decide ((-(r : ℤ) + 1 ≤ i ∧ i ≤ 0) ∨
        (i = (d : ℤ) - (r : ℤ)) ∨
        ((d : ℤ) - (r : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2))) := by
    have h := step_L 10 t12 false false 8 (by simp [t12]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t12]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t13 : ℤ → Bool := fun i => decide ((-(r : ℤ) + 1 ≤ i ∧ i ≤ 0) ∨
    (i = (d : ℤ) - (r : ℤ)) ∨
    ((d : ℤ) - (r : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2))
  have p14 : run M_prim (8, t13) r =
      some (8, fun i => decide (i = (d : ℤ) ∨
        ((d : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) + 2))) := by
    have h := scan_left 8 true false t13 r (by decide) (by intro i hi1 hi2; simp [t13]; omega)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t13]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t14 : ℤ → Bool := fun i => decide (i = (d : ℤ) ∨
    ((d : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) + 2))
  have p15 : run M_prim (8, t14) 1 =
      some (2, fun i : ℤ =>
        decide (i = ((d - 1 : ℕ) : ℤ) ∨ (((d - 1 : ℕ) : ℤ) + 2 ≤ i ∧ i ≤ (m : ℤ)))) := by
    have h := step_R 8 t14 false false 2 (by simp [t14]; omega) (by decide)
    rw [h]; congr 1; apply Prod.ext; · rfl
    · funext i; dsimp only [t14]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  exact ⟨_, by omega, run_trans (run_trans (run_trans (run_trans (run_trans (run_trans p9 p10) p11) p12) p13) p14) p15⟩

end Tm18DivRoundAux

theorem Conjectures.Goldbach.TmEighteenPrimalityCoreDivisorRound : (by
    classical
    exact
      let Config := fun k : ℕ => Fin k × (ℤ → Bool)
      let Move := fun k : ℕ => Bool × Bool × Fin k
      let Row := fun k : ℕ => Option (Move k) × Option (Move k)
      let Machine := fun k : ℕ => Fin k → Row k
      let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option (Config k)) (some c)
          (fun _ previous => previous.bind (step M)) t
      let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
      let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
        (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
          ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
      let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
        (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
      let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
        ∃ t : ℕ, 0 < t ∧ run M c t = some d
      let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
        ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
          (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
          (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
      let M_prim : Machine 18 := fun s : Fin 18 =>
        if s.1 = 0 then (some (true, false, (9 : Fin 18)), some (true, false, (0 : Fin 18)))
        else if s.1 = 1 then (some (false, false, (1 : Fin 18)), some (false, false, (11 : Fin 18)))
        else if s.1 = 2 then (some (false, true, (3 : Fin 18)), some (true, false, (8 : Fin 18)))
        else if s.1 = 3 then (some (true, true, (3 : Fin 18)), some (false, true, (4 : Fin 18)))
        else if s.1 = 4 then (some (true, true, (5 : Fin 18)), some (true, true, (4 : Fin 18)))
        else if s.1 = 5 then (some (false, false, (0 : Fin 18)), some (false, false, (6 : Fin 18)))
        else if s.1 = 6 then (some (true, false, (7 : Fin 18)), some (true, false, (6 : Fin 18)))
        else if s.1 = 7 then (some (true, true, (2 : Fin 18)), some (false, false, (7 : Fin 18)))
        else if s.1 = 8 then (some (false, true, (2 : Fin 18)), some (false, false, (8 : Fin 18)))
        else if s.1 = 9 then (some (true, false, (12 : Fin 18)), some (true, true, (1 : Fin 18)))
        else if s.1 = 10 then (some (false, false, (8 : Fin 18)), some (false, false, (10 : Fin 18)))
        else if s.1 = 11 then (some (true, false, (0 : Fin 18)), some (true, false, (10 : Fin 18)))
        else (none, none)
      let canonC := fun (m d : ℕ) =>
        ((2 : Fin 18), fun i : ℤ =>
          decide (i = (d : ℤ) ∨ ((d : ℤ) + 2 ≤ i ∧ i ≤ (m : ℤ))))
      ∀ (m d : ℕ),
        1 ≤ d → d < m →
        (¬ (d ∣ m) → reaches M_prim (canonC m d) (canonC m (d - 1))) ∧
        (d ∣ m → reaches M_prim (canonC m d)
          ((12 : Fin 18), fun i : ℤ => decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ))))) := by
  dsimp only
  intro m d hd hdm
  have hinit : ((2 : Fin 18), fun i : ℤ => decide (i = (d : ℤ) ∨ ((d : ℤ) + 2 ≤ i ∧ i ≤ (m : ℤ)))) =
      ((2 : Fin 18), Tm18DivRoundAux.invTape d 0 (m - d - 1) 0) := by
    apply Prod.ext; · rfl
    · funext i; dsimp only [Tm18DivRoundAux.invTape]; apply decide_eq_decide.mpr; omega
  obtain ⟨k', r', t1, hr', hsum, hmod, hred⟩ := Tm18DivRoundAux.reduce_to_rem d hd (m - d - 1) 0
  have hm_eq : d + k' + 1 + r' = m := by omega
  have hloop := Tm18DivRoundAux.loop_rounds d k' r' r' (by omega) le_rfl
  obtain ⟨t3, ht3, h9⟩ := Tm18DivRoundAux.rem_to_state9 d k' r' hd hr'
  have hto9 := Tm18DivRoundAux.run_trans (Tm18DivRoundAux.run_trans hred hloop) h9
  have hdiv_iff : d ∣ m ↔ r' + 1 = d := by
    have hm1 : m = (m - d - 1) + 1 + d := by omega
    have hmod_r' : r' = (m - d - 1) % d := by rw [← hmod]; exact (Nat.mod_eq_of_lt hr').symm
    have hmod_m : m % d = (r' + 1) % d := by
      rw [hm1, Nat.add_mod_right, Nat.add_mod, ← hmod_r']
      symm
      rw [Nat.add_mod, Nat.mod_eq_of_lt hr']
    rw [Nat.dvd_iff_mod_eq_zero, hmod_m]
    constructor
    · intro h
      by_contra hne
      have hlt : r' + 1 < d := by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · intro h
      rw [h, Nat.mod_self]
  constructor
  · intro hndiv
    have hlt : r' + 1 < d := by
      have : r' + 1 ≠ d := mt hdiv_iff.mpr hndiv
      omega
    obtain ⟨t4, ht4, hend⟩ := Tm18DivRoundAux.state9_ndiv d k' r' m hd hlt hm_eq
    refine ⟨t1 + r' * (2 * d + 2 * k' + 5) + t3 + t4, by omega, ?_⟩
    rw [hinit]
    exact Tm18DivRoundAux.run_trans hto9 hend
  · intro hdiv
    have heq : r' + 1 = d := hdiv_iff.mp hdiv
    have hend := Tm18DivRoundAux.state9_div d k' r' m hd heq hm_eq
    refine ⟨t1 + r' * (2 * d + 2 * k' + 5) + t3 + 1, by omega, ?_⟩
    rw [hinit]
    exact Tm18DivRoundAux.run_trans hto9 hend
