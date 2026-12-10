import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace Tm18CompleteAux

abbrev Config := Fin 18 × (ℤ → Bool)
abbrev Move := Bool × Bool × Fin 18
abbrev Row := Option Move × Option Move
abbrev Machine := Fin 18 → Row

def stepPos (M : Machine) (st : Config × ℤ) : Option (Config × ℤ) :=
  let c := st.1
  let pos := st.2
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    ((q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j), pos + displacement)

def runPosFrom (M : Machine) (st : Config × ℤ) (t : ℕ) : Option (Config × ℤ) :=
  Nat.rec (motive := fun _ => Option (Config × ℤ)) (some st)
    (fun _ previous => previous.bind (stepPos M)) t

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

lemma runPosFrom_add (M : Machine) (st : Config × ℤ) (s t : ℕ) :
    runPosFrom M st (s + t) = (runPosFrom M st s).bind (fun d => runPosFrom M d t) := by
  induction t with
  | zero =>
    change runPosFrom M st s = (runPosFrom M st s).bind some
    cases runPosFrom M st s <;> rfl
  | succ n ih =>
    change (runPosFrom M st (s + n)).bind (stepPos M) =
      (runPosFrom M st s).bind (fun d => (runPosFrom M d n).bind (stepPos M))
    rw [ih, Option.bind_assoc]

def SafeRun (lo hi : ℤ) (c1 : Config) (p1 : ℤ) (t : ℕ) (c2 : Config) (p2 : ℤ) : Prop :=
  runPosFrom M_prim (c1, p1) t = some (c2, p2) ∧
  ∀ u cfg pos, u < t → runPosFrom M_prim (c1, p1) u = some (cfg, pos) →
    cfg.1.1 < 12 ∧ lo ≤ pos ∧ pos ≤ hi

lemma safe_zero (lo hi : ℤ) (c : Config) (p : ℤ) : SafeRun lo hi c p 0 c p :=
  ⟨rfl, fun _ _ _ hu => by omega⟩

lemma safe_trans {lo hi : ℤ} {c1 c2 c3 : Config} {p1 p2 p3 : ℤ} {s t : ℕ}
    (h1 : SafeRun lo hi c1 p1 s c2 p2) (h2 : SafeRun lo hi c2 p2 t c3 p3) :
    SafeRun lo hi c1 p1 (s + t) c3 p3 := by
  refine ⟨by rw [runPosFrom_add, h1.1]; exact h2.1, ?_⟩
  intro u cfg pos hu hru
  by_cases hus : u < s
  · exact h1.2 u cfg pos hus hru
  · have hu' : u = s + (u - s) := by omega
    rw [hu', runPosFrom_add, h1.1] at hru
    exact h2.2 (u - s) cfg pos (by omega) hru

lemma safe_cast {lo hi : ℤ} {c1 c2 c2' : Config} {p1 p2 p2' : ℤ} {t t' : ℕ}
    (h : SafeRun lo hi c1 p1 t c2 p2) (ht : t = t') (hc : c2 = c2') (hp : p2 = p2') :
    SafeRun lo hi c1 p1 t' c2' p2' := by
  subst ht; subst hc; subst hp; exact h

lemma stepPos_at (s : Fin 18) (f : ℤ → Bool) (p : ℤ) (b bit right : Bool) (q : Fin 18)
    (hb : f 0 = b)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (bit, right, q)) :
    runPosFrom M_prim ((s, f), p) 1 = some ((q, fun i =>
      let j := i + (if right then (1 : ℤ) else -1)
      if j = 0 then bit else f j), p + (if right then (1 : ℤ) else -1)) := by
  change stepPos M_prim ((s, f), p) = _
  unfold stepPos
  dsimp only
  simp only [hb, hm]
  rfl

lemma safe_step_R (lo hi : ℤ) (s : Fin 18) (f : ℤ → Bool) (p : ℤ) (b bit : Bool) (q : Fin 18)
    (hs : s.1 < 12) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hb : f 0 = b)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (bit, true, q)) :
    SafeRun lo hi (s, f) p 1 (q, fun i => if i + 1 = 0 then bit else f (i + 1)) (p + 1) := by
  refine ⟨by simpa using stepPos_at s f p b bit true q hb hm, ?_⟩
  intro u cfg pos hu hru
  have hu0 : u = 0 := by omega
  subst hu0
  change some ((s, f), p) = some (cfg, pos) at hru
  injection hru with hpair
  cases hpair
  exact ⟨hs, hlo, hhi⟩

lemma safe_step_L (lo hi : ℤ) (s : Fin 18) (f : ℤ → Bool) (p : ℤ) (b bit : Bool) (q : Fin 18)
    (hs : s.1 < 12) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hb : f 0 = b)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (bit, false, q)) :
    SafeRun lo hi (s, f) p 1 (q, fun i => if i + (-1) = 0 then bit else f (i + (-1))) (p - 1) := by
  refine ⟨by simpa [sub_eq_add_neg] using stepPos_at s f p b bit false q hb hm, ?_⟩
  intro u cfg pos hu hru
  have hu0 : u = 0 := by omega
  subst hu0
  change some ((s, f), p) = some (cfg, pos) at hru
  injection hru with hpair
  cases hpair
  exact ⟨hs, hlo, hhi⟩

lemma safe_scan_right (lo hi : ℤ) (s : Fin 18) (b w : Bool) (f : ℤ → Bool) (p : ℤ) (n : ℕ)
    (hs : s.1 < 12) (hlo : lo ≤ p) (hhi : p + (n : ℤ) ≤ hi + 1)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (w, true, s))
    (hf : ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → f i = b) :
    SafeRun lo hi (s, f) p n (s, fun i => if -(n : ℤ) ≤ i ∧ i < 0 then w else f (i + (n : ℤ))) (p + (n : ℤ)) := by
  induction n generalizing f p with
  | zero =>
    refine safe_cast (safe_zero lo hi (s, f) p) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; simp
  | succ m ih =>
    have h0 : f 0 = b := hf 0 (by omega) (by omega)
    have h1 := safe_step_R lo hi s f p b w s hs (by omega) (by omega) h0 hm
    set f' : ℤ → Bool := fun i => if i + 1 = 0 then w else f (i + 1)
    have hf' : ∀ i : ℤ, 0 ≤ i → i < (m : ℤ) → f' i = b := by
      intro i hi1 hi2
      dsimp only [f']
      rw [if_neg (by omega)]
      exact hf (i + 1) (by omega) (by omega)
    have h2 := ih f' (p + 1) (by omega) (by omega) hf'
    refine safe_cast (safe_trans h1 h2) (by omega) ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [f']
      split_ifs <;> first | rfl | (congr 1; omega) | omega

lemma safe_scan_left (lo hi : ℤ) (s : Fin 18) (b w : Bool) (f : ℤ → Bool) (p : ℤ) (n : ℕ)
    (hs : s.1 < 12) (hlo : lo + (n : ℤ) ≤ p + 1) (hhi : p ≤ hi)
    (hm : (if b then (M_prim s).2 else (M_prim s).1) = some (w, false, s))
    (hf : ∀ i : ℤ, -(n : ℤ) < i → i ≤ 0 → f i = b) :
    SafeRun lo hi (s, f) p n (s, fun i => if 0 < i ∧ i ≤ (n : ℤ) then w else f (i - (n : ℤ))) (p - (n : ℤ)) := by
  induction n generalizing f p with
  | zero =>
    refine safe_cast (safe_zero lo hi (s, f) p) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; simp
  | succ m ih =>
    have h0 : f 0 = b := hf 0 (by omega) (by omega)
    have h1 := safe_step_L lo hi s f p b w s hs (by omega) (by omega) h0 hm
    set f' : ℤ → Bool := fun i => if i + (-1) = 0 then w else f (i + (-1))
    have hf' : ∀ i : ℤ, -(m : ℤ) < i → i ≤ 0 → f' i = b := by
      intro i hi1 hi2
      dsimp only [f']
      rw [if_neg (by omega)]
      exact hf (i + (-1)) (by omega) (by omega)
    have h2 := ih f' (p - 1) (by omega) (by omega) hf'
    refine safe_cast (safe_trans h1 h2) (by omega) ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [f']
      split_ifs <;> first | rfl | (congr 1; omega) | omega

def canonTape (m d : ℕ) : ℤ → Bool := fun i =>
  decide (i = (d : ℤ) ∨ ((d : ℤ) + 2 ≤ i ∧ i ≤ (m : ℤ)))

def invTape (d k r j : ℕ) : ℤ → Bool := fun i =>
  decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
    ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
    ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ) - (j : ℤ)))

def state9Tape (d k r : ℕ) : ℤ → Bool := fun i =>
  decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ)) ∨
    ((-((d - r - 2 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∧ 1 ≤ d - r - 1) ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2))

lemma entry_safe (m : ℕ) (hm : 2 ≤ m) :
    SafeRun (-(m : ℤ) - 1) 1
      ((1 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 1 ≤ i ∧ i ≤ 0)) 0
      (m + 2)
      ((2 : Fin 18), canonTape m (m - 1)) (-(m : ℤ)) := by
  set t0 : ℤ → Bool := fun i => decide (-(m : ℤ) + 1 ≤ i ∧ i ≤ 0)
  have p1 : SafeRun (-(m : ℤ) - 1) 1 (1, t0) 0 1
      (11, fun i => decide (-(m : ℤ) + 2 ≤ i ∧ i ≤ 0)) (-1) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 1 t0 0 true false 11 (by decide) (by omega) (by omega)
      (by simp [t0]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t0]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t1 : ℤ → Bool := fun i => decide (-(m : ℤ) + 2 ≤ i ∧ i ≤ 0)
  have p2 : SafeRun (-(m : ℤ) - 1) 1 (11, t1) (-1) 1
      (10, fun i => decide (-(m : ℤ) + 3 ≤ i ∧ i ≤ 1)) (-2) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 11 t1 (-1) true true 10 (by decide) (by omega) (by omega)
      (by simp [t1]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t1]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t2 : ℤ → Bool := fun i => decide (-(m : ℤ) + 3 ≤ i ∧ i ≤ 1)
  have p3 : SafeRun (-(m : ℤ) - 1) 1 (10, t2) (-2) (m - 2)
      (10, fun i => decide (i = (m : ℤ) - 1)) (-(m : ℤ)) := by
    refine safe_cast (safe_scan_left (-(m : ℤ) - 1) 1 10 true false t2 (-2) (m - 2) (by decide) (by omega) (by omega)
      (by decide) (by intro i hi1 hi2; simp [t2]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t2]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t3 : ℤ → Bool := fun i => decide (i = (m : ℤ) - 1)
  have p4 : SafeRun (-(m : ℤ) - 1) 1 (10, t3) (-(m : ℤ)) 1
      (8, fun i => decide (i = (m : ℤ))) (-(m : ℤ) - 1) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 10 t3 (-(m : ℤ)) false false 8 (by decide) (by omega) (by omega)
      (by simp [t3]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t3]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t4 : ℤ → Bool := fun i => decide (i = (m : ℤ))
  have p5 : SafeRun (-(m : ℤ) - 1) 1 (8, t4) (-(m : ℤ) - 1) 1
      (2, canonTape m (m - 1)) (-(m : ℤ)) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 8 t4 (-(m : ℤ) - 1) false false 2 (by decide) (by omega) (by omega)
      (by simp [t4]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t4, canonTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  exact safe_cast (safe_trans (safe_trans (safe_trans (safe_trans p1 p2) p3) p4) p5) (by omega) rfl rfl

lemma one_round_safe (m d k r j : ℕ) (hm : d + k + 1 + r = m) (hjd : j < d) (hjr : j < r) :
    SafeRun (-(m : ℤ) - 1) 1
      ((2 : Fin 18), invTape d k r j) (-(m : ℤ) + (j : ℤ))
      (2 * d + 2 * k + 5)
      ((2 : Fin 18), invTape d k r (j + 1)) (-(m : ℤ) + (j : ℤ) + 1) := by
  have p1 : SafeRun (-(m : ℤ) - 1) 1 (2, invTape d k r j) (-(m : ℤ) + (j : ℤ)) 1
      (3, fun i => decide ((-(j : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
        ((d : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1) ∨
        ((d : ℤ) + (k : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ))))
      (-(m : ℤ) + (j : ℤ) + 1) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 2 (invTape d k r j) (-(m : ℤ) + (j : ℤ)) false false 3
      (by decide) (by omega) (by omega) (by simp [invTape]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t1 : ℤ → Bool := fun i => decide ((-(j : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
    ((d : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1) ∨
    ((d : ℤ) + (k : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ)))
  have p2 : SafeRun (-(m : ℤ) - 1) 1 (3, t1) (-(m : ℤ) + (j : ℤ) + 1) (d - j - 1)
      (3, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
        (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ)) ∨
        ((k : ℤ) + (j : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1)))
      (-(m : ℤ) + (d : ℤ)) := by
    refine safe_cast (safe_scan_right (-(m : ℤ) - 1) 1 3 false true t1 (-(m : ℤ) + (j : ℤ) + 1) (d - j - 1)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t1]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t1]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t2 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
    (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ)) ∨
    ((k : ℤ) + (j : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p3 : SafeRun (-(m : ℤ) - 1) 1 (3, t2) (-(m : ℤ) + (d : ℤ)) 1
      (4, fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 2) ∨
        (-((d - j : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) - 1) ∨
        ((k : ℤ) + (j : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ))))
      (-(m : ℤ) + (d : ℤ) + 1) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 3 t2 (-(m : ℤ) + (d : ℤ)) true false 4
      (by decide) (by omega) (by omega) (by simp [t2]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t2]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t3 : ℤ → Bool := fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 2) ∨
    (-((d - j : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) - 1) ∨
    ((k : ℤ) + (j : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ)))
  have p4 : SafeRun (-(m : ℤ) - 1) 1 (4, t3) (-(m : ℤ) + (d : ℤ) + 1) (k + j)
      (4, fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
        (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (1 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ))))
      (-(m : ℤ) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) := by
    refine safe_cast (safe_scan_right (-(m : ℤ) - 1) 1 4 true true t3 (-(m : ℤ) + (d : ℤ) + 1) (k + j)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t3]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t3]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t4 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
    (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (1 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ)))
  have p5 : SafeRun (-(m : ℤ) - 1) 1 (4, t4) (-(m : ℤ) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) 1
      (5, fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
        (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 3) ∨
        (-((k + j + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (0 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ) - 1)))
      (-(m : ℤ) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 2) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 4 t4 (-(m : ℤ) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) false true 5
      (by decide) (by omega) (by omega) (by simp [t4]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t4]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t5 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
    (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 3) ∨
    (-((k + j + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (0 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ) - 1))
  have p6 : SafeRun (-(m : ℤ) - 1) 1 (5, t5) (-(m : ℤ) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 2) 1
      (6, fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
        (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∨
        (2 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ))))
      (-(m : ℤ) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 5 t5 (-(m : ℤ) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 2) true false 6
      (by decide) (by omega) (by omega) (by simp [t5]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t5]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t6 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
    (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∨
    (2 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ)))
  have p7 : SafeRun (-(m : ℤ) - 1) 1 (6, t6) (-(m : ℤ) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) (k + j + 1)
      (6, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
        (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 1) ∨
        ((k : ℤ) + (j : ℤ) + 3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1)))
      (-(m : ℤ) + (d : ℤ)) := by
    refine safe_cast (safe_scan_left (-(m : ℤ) - 1) 1 6 true true t6 (-(m : ℤ) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) (k + j + 1)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t6]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t6]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t7 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
    (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 1) ∨
    ((k : ℤ) + (j : ℤ) + 3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p8 : SafeRun (-(m : ℤ) - 1) 1 (6, t7) (-(m : ℤ) + (d : ℤ)) 1
      (7, fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ)) ∨
        (-((d - j - 2 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∧ 1 ≤ d - j - 1 ∨
        (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 2) ∨
        ((k : ℤ) + (j : ℤ) + 4 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2)))
      (-(m : ℤ) + (d : ℤ) - 1) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 6 t7 (-(m : ℤ) + (d : ℤ)) false true 7
      (by decide) (by omega) (by omega) (by simp [t7]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t7]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t8 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ)) ∨
    (-((d - j - 2 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∧ 1 ≤ d - j - 1 ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 2) ∨
    ((k : ℤ) + (j : ℤ) + 4 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2))
  have p9 : SafeRun (-(m : ℤ) - 1) 1 (7, t8) (-(m : ℤ) + (d : ℤ) - 1) (d - j - 1)
      (7, fun i => decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
        ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
        ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ) + 1)))
      (-(m : ℤ) + (j : ℤ)) := by
    refine safe_cast (safe_scan_left (-(m : ℤ) - 1) 1 7 true false t8 (-(m : ℤ) + (d : ℤ) - 1) (d - j - 1)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t8]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t8]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t9 : ℤ → Bool := fun i => decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
    ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
    ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ) + 1))
  have p10 : SafeRun (-(m : ℤ) - 1) 1 (7, t9) (-(m : ℤ) + (j : ℤ)) 1
      (2, invTape d k r (j + 1)) (-(m : ℤ) + (j : ℤ) + 1) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 7 t9 (-(m : ℤ) + (j : ℤ)) false true 2
      (by decide) (by omega) (by omega) (by simp [t9]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t9, invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  exact safe_cast (safe_trans (safe_trans (safe_trans (safe_trans (safe_trans
    (safe_trans (safe_trans (safe_trans (safe_trans p1 p2) p3) p4) p5) p6) p7) p8) p9) p10)
    (by omega) rfl rfl

lemma loop_rounds_safe (m d k r j : ℕ) (hm : d + k + 1 + r = m) (hjd : j ≤ d) (hjr : j ≤ r) :
    SafeRun (-(m : ℤ) - 1) 1
      ((2 : Fin 18), invTape d k r 0) (-(m : ℤ))
      (j * (2 * d + 2 * k + 5))
      ((2 : Fin 18), invTape d k r j) (-(m : ℤ) + (j : ℤ)) := by
  induction j with
  | zero => exact safe_cast (safe_zero _ _ _ _) (by omega) rfl (by omega)
  | succ u ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := one_round_safe m d k r u hm (by omega) (by omega)
    exact safe_cast (safe_trans h1 h2) (by ring) rfl (by omega)

lemma rewind_safe (m d k r : ℕ) (hm : d + k + 1 + r = m) (hd : 1 ≤ d) (hr : d ≤ r) :
    SafeRun (-(m : ℤ) - 1) 1
      ((2 : Fin 18), invTape d k r d) (-(m : ℤ) + (d : ℤ))
      (d + 2)
      ((2 : Fin 18), invTape d (k + d) (r - d) 0) (-(m : ℤ)) := by
  have p1 : SafeRun (-(m : ℤ) - 1) 1 (2, invTape d k r d) (-(m : ℤ) + (d : ℤ)) 1
      (8, fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
        ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ))))
      (-(m : ℤ) + (d : ℤ) - 1) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 2 (invTape d k r d) (-(m : ℤ) + (d : ℤ)) true true 8
      (by decide) (by omega) (by omega) (by simp [invTape]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t1 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
    ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ)))
  have p2 : SafeRun (-(m : ℤ) - 1) 1 (8, t1) (-(m : ℤ) + (d : ℤ) - 1) d
      (8, fun i => decide (((d : ℤ) + 1 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 1) ∨
        (2 * (d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ))))
      (-(m : ℤ) - 1) := by
    refine safe_cast (safe_scan_left (-(m : ℤ) - 1) 1 8 true false t1 (-(m : ℤ) + (d : ℤ) - 1) d
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t1]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t1]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t2 : ℤ → Bool := fun i => decide (((d : ℤ) + 1 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 1) ∨
    (2 * (d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ)))
  have p3 : SafeRun (-(m : ℤ) - 1) 1 (8, t2) (-(m : ℤ) - 1) 1
      (2, invTape d (k + d) (r - d) 0) (-(m : ℤ)) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 8 t2 (-(m : ℤ) - 1) false false 2
      (by decide) (by omega) (by omega) (by simp [t2]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t2, invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  exact safe_cast (safe_trans (safe_trans p1 p2) p3) (by omega) rfl rfl

lemma reduce_to_rem_safe (m d : ℕ) (hd : 1 ≤ d) :
    ∀ (r k : ℕ), d + k + 1 + r = m →
      ∃ (k' r' t : ℕ),
        r' < d ∧ d + k' + 1 + r' = m ∧ r' % d = r % d ∧
        SafeRun (-(m : ℤ) - 1) 1 ((2 : Fin 18), invTape d k r 0) (-(m : ℤ))
          t ((2 : Fin 18), invTape d k' r' 0) (-(m : ℤ)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k hm
    by_cases hr : r < d
    · exact ⟨k, r, 0, hr, hm, rfl, safe_zero _ _ _ _⟩
    · have hdr : d ≤ r := by omega
      have h1 := loop_rounds_safe m d k r d hm le_rfl hdr
      have h2 := rewind_safe m d k r hm hd hdr
      have hstep := safe_trans h1 h2
      obtain ⟨k', r', t2, hr', hm', hmod, hrun⟩ := ih (r - d) (by omega) (k + d) (by omega)
      refine ⟨k', r', _, hr', hm', ?_, safe_trans hstep hrun⟩
      have hrm : (r - d) % d = r % d := by
        have hreq : r = (r - d) + d := by omega
        conv_rhs => rw [hreq]
        rw [Nat.add_mod_right]
      omega

lemma rem_to_state9_safe (m d k r : ℕ) (hm : d + k + 1 + r = m) (hd : 1 ≤ d) (hr : r < d) :
    ∃ t : ℕ, 0 < t ∧
      SafeRun (-(m : ℤ) - 1) 1
        ((2 : Fin 18), invTape d k r r) (-(m : ℤ) + (r : ℤ))
        t ((9 : Fin 18), state9Tape d k r) (-(m : ℤ) + (d : ℤ) - 1) := by
  have p1 : SafeRun (-(m : ℤ) - 1) 1 (2, invTape d k r r) (-(m : ℤ) + (r : ℤ)) 1
      (3, fun i => decide ((-(r : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
        ((d : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1)))
      (-(m : ℤ) + (r : ℤ) + 1) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 2 (invTape d k r r) (-(m : ℤ) + (r : ℤ)) false false 3
      (by decide) (by omega) (by omega) (by simp [invTape]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [invTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t1 : ℤ → Bool := fun i => decide ((-(r : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
    ((d : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1))
  have p2 : SafeRun (-(m : ℤ) - 1) 1 (3, t1) (-(m : ℤ) + (r : ℤ) + 1) (d - r - 1)
      (3, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
        (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ))))
      (-(m : ℤ) + (d : ℤ)) := by
    refine safe_cast (safe_scan_right (-(m : ℤ) - 1) 1 3 false true t1 (-(m : ℤ) + (r : ℤ) + 1) (d - r - 1)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t1]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t1]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t2 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
    (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ)))
  have p3 : SafeRun (-(m : ℤ) - 1) 1 (3, t2) (-(m : ℤ) + (d : ℤ)) 1
      (4, fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 2) ∨
        (-((d - r : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) - 1)))
      (-(m : ℤ) + (d : ℤ) + 1) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 3 t2 (-(m : ℤ) + (d : ℤ)) true false 4
      (by decide) (by omega) (by omega) (by simp [t2]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t2]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t3 : ℤ → Bool := fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 2) ∨
    (-((d - r : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) - 1))
  have p4 : SafeRun (-(m : ℤ) - 1) 1 (4, t3) (-(m : ℤ) + (d : ℤ) + 1) (k + r)
      (4, fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
        (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ -1)))
      0 := by
    refine safe_cast (safe_scan_right (-(m : ℤ) - 1) 1 4 true true t3 (-(m : ℤ) + (d : ℤ) + 1) (k + r)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t3]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t3]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t4 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
    (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ -1))
  have p5 : SafeRun (-(m : ℤ) - 1) 1 (4, t4) 0 1
      (5, fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
        (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 3) ∨
        (-((k + r + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1)))
      1 := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 4 t4 0 false true 5
      (by decide) (by omega) (by omega) (by simp [t4]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t4]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t5 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
    (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 3) ∨
    (-((k + r + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1))
  have p6 : SafeRun (-(m : ℤ) - 1) 1 (5, t5) 1 1
      (0, fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
        (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ 0)))
      0 := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 5 t5 1 false false 0
      (by decide) (by omega) (by omega) (by simp [t5]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t5]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t6 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
    (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ 0))
  have p7 : SafeRun (-(m : ℤ) - 1) 1 (0, t6) 0 (k + r + 1)
      (0, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
        (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1)))
      (-(m : ℤ) + (d : ℤ)) := by
    refine safe_cast (safe_scan_left (-(m : ℤ) - 1) 1 0 true true t6 0 (k + r + 1)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t6]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t6]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t7 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
    (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p8 : SafeRun (-(m : ℤ) - 1) 1 (0, t7) (-(m : ℤ) + (d : ℤ)) 1
      (9, state9Tape d k r) (-(m : ℤ) + (d : ℤ) - 1) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 0 t7 (-(m : ℤ) + (d : ℤ)) false true 9
      (by decide) (by omega) (by omega) (by simp [t7]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t7, state9Tape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  exact ⟨_, by omega, safe_trans (safe_trans (safe_trans (safe_trans (safe_trans (safe_trans (safe_trans p1 p2) p3) p4) p5) p6) p7) p8⟩

lemma state9_div_safe (m d k r : ℕ) (hd : 1 ≤ d) (hreq : r + 1 = d) (hm : d + k + 1 + r = m) :
    SafeRun (-(m : ℤ) - 1) 1
      ((9 : Fin 18), state9Tape d k r) (-(m : ℤ) + (d : ℤ) - 1)
      1
      ((12 : Fin 18), fun i : ℤ => decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ)))
      ((d : ℤ) - (m : ℤ) - 2) := by
  refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 9 (state9Tape d k r) (-(m : ℤ) + (d : ℤ) - 1) false true 12
    (by decide) (by omega) (by omega) (by simp [state9Tape]; omega) (by decide)) rfl ?_ (by omega)
  apply Prod.ext; · rfl
  · funext i; dsimp only [state9Tape]; split_ifs
    · simp; omega
    · apply decide_eq_decide.mpr; omega

lemma state9_ndiv_safe (m d k r : ℕ) (hd : 1 ≤ d) (hr : r + 1 < d) (hm : d + k + 1 + r = m) :
    ∃ t : ℕ, 0 < t ∧
      SafeRun (-(m : ℤ) - 1) 1
        ((9 : Fin 18), state9Tape d k r) (-(m : ℤ) + (d : ℤ) - 1)
        t ((2 : Fin 18), canonTape m (d - 1)) (-(m : ℤ)) := by
  have p9 : SafeRun (-(m : ℤ) - 1) 1 (9, state9Tape d k r) (-(m : ℤ) + (d : ℤ) - 1) 1
      (1, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
        (-(d : ℤ) + (r : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1)))
      (-(m : ℤ) + (d : ℤ)) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 9 (state9Tape d k r) (-(m : ℤ) + (d : ℤ) - 1) true true 1
      (by decide) (by omega) (by omega) (by simp [state9Tape]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [state9Tape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t9 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
    (-(d : ℤ) + (r : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p10 : SafeRun (-(m : ℤ) - 1) 1 (1, t9) (-(m : ℤ) + (d : ℤ)) 1
      (11, fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ)) ∨
        (-(d : ℤ) + (r : ℤ) + 2 ≤ i ∧ i ≤ 0) ∨
        (2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2)))
      (-(m : ℤ) + (d : ℤ) - 1) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 1 t9 (-(m : ℤ) + (d : ℤ)) true false 11
      (by decide) (by omega) (by omega) (by simp [t9]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t9]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t10 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ)) ∨
    (-(d : ℤ) + (r : ℤ) + 2 ≤ i ∧ i ≤ 0) ∨
    (2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2))
  have p11 : SafeRun (-(m : ℤ) - 1) 1 (11, t10) (-(m : ℤ) + (d : ℤ) - 1) 1
      (10, fun i => decide ((-(d : ℤ) + 2 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) + 1) ∨
        (-(d : ℤ) + (r : ℤ) + 3 ≤ i ∧ i ≤ 1) ∨
        (3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 3)))
      (-(m : ℤ) + (d : ℤ) - 2) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 11 t10 (-(m : ℤ) + (d : ℤ) - 1) true true 10
      (by decide) (by omega) (by omega) (by simp [t10]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t10]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t11 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 2 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) + 1) ∨
    (-(d : ℤ) + (r : ℤ) + 3 ≤ i ∧ i ≤ 1) ∨
    (3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 3))
  have p12 : SafeRun (-(m : ℤ) - 1) 1 (10, t11) (-(m : ℤ) + (d : ℤ) - 2) (d - r - 2)
      (10, fun i => decide ((-(r : ℤ) ≤ i ∧ i ≤ -1) ∨
        (i = (d : ℤ) - (r : ℤ) - 1) ∨
        ((d : ℤ) - (r : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1)))
      (-(m : ℤ) + (r : ℤ)) := by
    refine safe_cast (safe_scan_left (-(m : ℤ) - 1) 1 10 true false t11 (-(m : ℤ) + (d : ℤ) - 2) (d - r - 2)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t11]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t11]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t12 : ℤ → Bool := fun i => decide ((-(r : ℤ) ≤ i ∧ i ≤ -1) ∨
    (i = (d : ℤ) - (r : ℤ) - 1) ∨
    ((d : ℤ) - (r : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1))
  have p13 : SafeRun (-(m : ℤ) - 1) 1 (10, t12) (-(m : ℤ) + (r : ℤ)) 1
      (8, fun i => decide ((-(r : ℤ) + 1 ≤ i ∧ i ≤ 0) ∨
        (i = (d : ℤ) - (r : ℤ)) ∨
        ((d : ℤ) - (r : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2)))
      (-(m : ℤ) + (r : ℤ) - 1) := by
    refine safe_cast (safe_step_L (-(m : ℤ) - 1) 1 10 t12 (-(m : ℤ) + (r : ℤ)) false false 8
      (by decide) (by omega) (by omega) (by simp [t12]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t12]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t13 : ℤ → Bool := fun i => decide ((-(r : ℤ) + 1 ≤ i ∧ i ≤ 0) ∨
    (i = (d : ℤ) - (r : ℤ)) ∨
    ((d : ℤ) - (r : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2))
  have p14 : SafeRun (-(m : ℤ) - 1) 1 (8, t13) (-(m : ℤ) + (r : ℤ) - 1) r
      (8, fun i => decide (i = (d : ℤ) ∨
        ((d : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) + 2)))
      (-(m : ℤ) - 1) := by
    refine safe_cast (safe_scan_left (-(m : ℤ) - 1) 1 8 true false t13 (-(m : ℤ) + (r : ℤ) - 1) r
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t13]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t13]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t14 : ℤ → Bool := fun i => decide (i = (d : ℤ) ∨
    ((d : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) + 2))
  have p15 : SafeRun (-(m : ℤ) - 1) 1 (8, t14) (-(m : ℤ) - 1) 1
      (2, canonTape m (d - 1)) (-(m : ℤ)) := by
    refine safe_cast (safe_step_R (-(m : ℤ) - 1) 1 8 t14 (-(m : ℤ) - 1) false false 2
      (by decide) (by omega) (by omega) (by simp [t14]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t14, canonTape]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  exact ⟨_, by omega, safe_trans (safe_trans (safe_trans (safe_trans (safe_trans (safe_trans p9 p10) p11) p12) p13) p14) p15⟩

lemma divisor_round_safe (m d : ℕ) (hd : 1 ≤ d) (hdm : d < m) :
    (¬ (d ∣ m) → ∃ t : ℕ, 0 < t ∧
      SafeRun (-(m : ℤ) - 1) 1 ((2 : Fin 18), canonTape m d) (-(m : ℤ)) t
        ((2 : Fin 18), canonTape m (d - 1)) (-(m : ℤ))) ∧
    (d ∣ m → ∃ t : ℕ, 0 < t ∧
      SafeRun (-(m : ℤ) - 1) 1 ((2 : Fin 18), canonTape m d) (-(m : ℤ)) t
        ((12 : Fin 18), fun i : ℤ => decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ)))
        ((d : ℤ) - (m : ℤ) - 2)) := by
  have hinit : canonTape m d = invTape d 0 (m - d - 1) 0 := by
    funext i; dsimp only [canonTape, invTape]; apply decide_eq_decide.mpr; omega
  obtain ⟨k', r', t1, hr', hm_eq, hmod, hred⟩ := reduce_to_rem_safe m d hd (m - d - 1) 0 (by omega)
  have hloop := loop_rounds_safe m d k' r' r' hm_eq (by omega) le_rfl
  obtain ⟨t3, ht3, h9⟩ := rem_to_state9_safe m d k' r' hm_eq hd hr'
  have hto9 := safe_trans (safe_trans hred hloop) h9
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
    obtain ⟨t4, ht4, hend⟩ := state9_ndiv_safe m d k' r' hd hlt hm_eq
    refine ⟨t1 + r' * (2 * d + 2 * k' + 5) + t3 + t4, by omega, ?_⟩
    rw [hinit]
    exact safe_trans hto9 hend
  · intro hdiv
    have heq : r' + 1 = d := hdiv_iff.mp hdiv
    have hend := state9_div_safe m d k' r' hd heq hm_eq
    refine ⟨t1 + r' * (2 * d + 2 * k' + 5) + t3 + 1, by omega, ?_⟩
    rw [hinit]
    exact safe_trans hto9 hend

lemma descend_safe (m : ℕ) (hm : 2 ≤ m) :
    ∀ c : ℕ, 1 ≤ c → c < m → (∀ k : ℕ, c < k → k < m → ¬ (k ∣ m)) →
      ∃ (d t : ℕ), 0 < t ∧ 1 ≤ d ∧ d ≤ c ∧ d ∣ m ∧
        (∀ k : ℕ, d < k → k < m → ¬ (k ∣ m)) ∧
        SafeRun (-(m : ℤ) - 1) 1 ((2 : Fin 18), canonTape m c) (-(m : ℤ)) t
          ((12 : Fin 18), fun i : ℤ => decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ)))
          ((d : ℤ) - (m : ℤ) - 2) := by
  intro c
  induction c with
  | zero => intro hc; omega
  | succ u ih =>
    intro hc hcm hmax
    by_cases hdiv : (u + 1) ∣ m
    · obtain ⟨t, ht, hrun⟩ := (divisor_round_safe m (u + 1) hc hcm).2 hdiv
      exact ⟨u + 1, t, ht, hc, le_rfl, hdiv, hmax, hrun⟩
    · have hu1 : 1 ≤ u := by
        by_contra hu0
        have : u + 1 = 1 := by omega
        rw [this] at hdiv
        exact hdiv (one_dvd m)
      obtain ⟨t1, ht1, hstep⟩ := (divisor_round_safe m (u + 1) hc hcm).1 hdiv
      have hmax' : ∀ k : ℕ, u < k → k < m → ¬ (k ∣ m) := by
        intro k hk1 hk2
        by_cases hkeq : k = u + 1
        · subst hkeq; exact hdiv
        · exact hmax k (by omega) hk2
      obtain ⟨d, t2, ht2, hd1, hdu, hdvd, hdmax, hrest⟩ := ih hu1 (by omega) hmax'
      have hstep' : SafeRun (-(m : ℤ) - 1) 1 ((2 : Fin 18), canonTape m (u + 1)) (-(m : ℤ)) t1
          ((2 : Fin 18), canonTape m u) (-(m : ℤ)) := hstep
      exact ⟨d, t1 + t2, by omega, hd1, by omega, hdvd, hdmax, safe_trans hstep' hrest⟩

end Tm18CompleteAux

theorem Conjectures.Goldbach.TmEighteenPrimalityCoreCompleteCorrectness : (by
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
      let stepPos := fun {k : ℕ} (M : Machine k) (st : Config k × ℤ) =>
        let c := st.1
        let pos := st.2
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          ((q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j), pos + displacement)
      let runPos := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option (Config k × ℤ)) (some (c, 0))
          (fun _ previous => previous.bind (stepPos M)) t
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
      ∀ m : ℕ, 2 ≤ m →
        ∃ (d t : ℕ),
          0 < t ∧ 1 ≤ d ∧ d < m ∧ d ∣ m ∧
          (∀ k : ℕ, d < k → k < m → ¬ (k ∣ m)) ∧
          (Nat.Prime m ↔ d = 1) ∧
          (∀ (u : ℕ) (cfg : Config 18) (pos : ℤ),
            u < t →
            runPos M_prim ((1 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 1 ≤ i ∧ i ≤ 0)) u =
              some (cfg, pos) →
            cfg.1.1 < 12 ∧ -(m : ℤ) - 1 ≤ pos ∧ pos ≤ 1) ∧
          runPos M_prim ((1 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 1 ≤ i ∧ i ≤ 0)) t =
            some (((12 : Fin 18), fun i : ℤ =>
              decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ))),
              (d : ℤ) - (m : ℤ) - 2)) := by
  dsimp only
  intro m hm
  have hentry := Tm18CompleteAux.entry_safe m hm
  obtain ⟨d, t2, ht2, hd1, hdc, hdvd, hdmax, hdesc⟩ :=
    Tm18CompleteAux.descend_safe m hm (m - 1) (by omega) (by omega) (by intro k hk1 hk2; omega)
  have hall := Tm18CompleteAux.safe_trans hentry hdesc
  have hprime_iff : Nat.Prime m ↔ d = 1 := by
    constructor
    · intro hp
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · exact h1
      · omega
    · intro hd1eq
      rw [Nat.prime_def_lt]
      refine ⟨hm, ?_⟩
      intro k hklt hkdvd
      by_contra hkne1
      have hkgt1 : 1 < k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hkdvd; omega
        · omega
      exact hdmax k (by omega) hklt hkdvd
  exact ⟨d, (m + 2) + t2, by omega, hd1, by omega, hdvd, hdmax, hprime_iff, hall.2, hall.1⟩
