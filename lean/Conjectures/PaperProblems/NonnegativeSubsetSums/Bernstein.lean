import Conjectures.PaperProblems.NonnegativeSubsetSums.FourthMoment

namespace MMSProof

open Finset BigOperators

/- Computable 2D integer polynomial Bernstein reflection engine (pure kernel `decide`). -/
abbrev P1 := List ℤ
abbrev P2 := List P1

def p1Add : P1 → P1 → P1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: p1Add p q

def p1Neg (p : P1) : P1 := p.map (- ·)
def p1Sub (p q : P1) : P1 := p1Add p (p1Neg q)
def p1Scale (c : ℤ) (p : P1) : P1 := if c == 0 then [] else p.map (c * ·)

def p1Mul : P1 → P1 → P1
  | [], _ => []
  | a :: p, q => p1Add (p1Scale a q) (0 :: p1Mul p q)

def p2Add : P2 → P2 → P2
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => p1Add a b :: p2Add p q

def p2Neg (p : P2) : P2 := p.map p1Neg
def p2Sub (p q : P2) : P2 := p2Add p (p2Neg q)
def p2Scale (c : ℤ) (p : P2) : P2 := if c == 0 then [] else p.map (p1Scale c)
def p2Mul1 (a : P1) (q : P2) : P2 := q.map (p1Mul a)

def p2Mul : P2 → P2 → P2
  | [], _ => []
  | a :: p, q => p2Add (p2Mul1 a q) ([] :: p2Mul p q)

def p2Sq (p : P2) : P2 := p2Mul p p
def p2Cube (p : P2) : P2 := p2Mul p (p2Sq p)

def step1 (b : P1) : P1 := p1Add b (0 :: b)

def elev1 : ℕ → P1 → P1
  | 0, b => b
  | n + 1, b => elev1 n (step1 b)

def toBern1 : ℕ → P1 → P1
  | _, [] => []
  | d, [c] => elev1 d [c]
  | d, c :: rest => p1Add (elev1 d [c]) (0 :: toBern1 (d - 1) rest)

def step2 (b : P2) : P2 := p2Add b ([] :: b)

def elev2 : ℕ → P2 → P2
  | 0, b => b
  | n + 1, b => elev2 n (step2 b)

def toBern2Outer : ℕ → P2 → P2
  | _, [] => []
  | d, [row] => elev2 d [row]
  | d, row :: rest => p2Add (elev2 d [row]) ([] :: toBern2Outer (d - 1) rest)

def toBern2 (ds dt : ℕ) (p : P2) : P2 :=
  (toBern2Outer ds p).map (toBern1 dt)

def allPos1 (d : ℕ) (b : P1) : Bool :=
  (b.length == d + 1) && b.all (fun c => decide (0 < c))

def allPos2 (ds dt : ℕ) (p : P2) : Bool :=
  (p.length == ds + 1) && p.all (allPos1 dt)

def checkDeg2 (ds dt : ℕ) (p : P2) : Bool :=
  (p.length ≤ ds + 1) && p.all (fun row => decide (row.length ≤ dt + 1))

def eval1 (p : P1) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | c :: rest => (c : ℝ) + x * eval1 rest x

def eval2 (p : P2) (s t : ℝ) : ℝ :=
  match p with
  | [] => 0
  | row :: rest => eval1 row t + s * eval2 rest s t

def evalBernR : ℕ → List ℝ → ℝ → ℝ
  | _, [], _ => 0
  | d, c :: rest, x => c * (1 - x) ^ d + x * evalBernR (d - 1) rest x

def evalBern1 (d : ℕ) (b : P1) (x : ℝ) : ℝ :=
  evalBernR d (b.map (fun c : ℤ => (c : ℝ))) x

def evalBern2 (ds dt : ℕ) (p : P2) (s t : ℝ) : ℝ :=
  evalBernR ds (p.map (fun row => evalBern1 dt row t)) s

lemma eval1_add (p q : P1) (x : ℝ) : eval1 (p1Add p q) x = eval1 p x + eval1 q x := by
  induction p generalizing q with
  | nil => simp [p1Add, eval1]
  | cons a p ih =>
    cases q with
    | nil => simp [p1Add, eval1]
    | cons b q => simp [p1Add, eval1, ih]; ring

lemma eval1_neg (p : P1) (x : ℝ) : eval1 (p1Neg p) x = -eval1 p x := by
  induction p with
  | nil => simp [p1Neg, eval1]
  | cons a p ih =>
    simp only [p1Neg, List.map_cons, eval1, Int.cast_neg]
    change -(a : ℝ) + x * eval1 (p1Neg p) x = -((a : ℝ) + x * eval1 p x)
    rw [ih]; ring

lemma eval1_scale (c : ℤ) (p : P1) (x : ℝ) : eval1 (p1Scale c p) x = (c : ℝ) * eval1 p x := by
  unfold p1Scale
  split_ifs with hc
  · simp [beq_iff_eq.mp hc, eval1]
  · induction p with
    | nil => simp [eval1]
    | cons a p ih => simp [eval1, ih]; ring

lemma eval1_mul (p q : P1) (x : ℝ) : eval1 (p1Mul p q) x = eval1 p x * eval1 q x := by
  induction p with
  | nil => simp [p1Mul, eval1]
  | cons a p ih => simp [p1Mul, eval1_add, eval1_scale, eval1, ih]; ring

lemma eval2_add (p q : P2) (s t : ℝ) : eval2 (p2Add p q) s t = eval2 p s t + eval2 q s t := by
  induction p generalizing q with
  | nil => simp [p2Add, eval2]
  | cons a p ih =>
    cases q with
    | nil => simp [p2Add, eval2]
    | cons b q => simp [p2Add, eval2, eval1_add, ih]; ring

lemma eval2_neg (p : P2) (s t : ℝ) : eval2 (p2Neg p) s t = -eval2 p s t := by
  induction p with
  | nil => simp [p2Neg, eval2]
  | cons a p ih =>
    simp only [p2Neg, List.map_cons, eval2, eval1_neg]
    change -eval1 a t + s * eval2 (p2Neg p) s t = -(eval1 a t + s * eval2 p s t)
    rw [ih]; ring

lemma eval2_sub (p q : P2) (s t : ℝ) : eval2 (p2Sub p q) s t = eval2 p s t - eval2 q s t := by
  simp [p2Sub, eval2_add, eval2_neg, sub_eq_add_neg]

lemma eval2_scale (c : ℤ) (p : P2) (s t : ℝ) : eval2 (p2Scale c p) s t = (c : ℝ) * eval2 p s t := by
  unfold p2Scale
  split_ifs with hc
  · simp [beq_iff_eq.mp hc, eval2]
  · induction p with
    | nil => simp [eval2]
    | cons a p ih => simp [eval2, eval1_scale, ih]; ring

lemma eval2_mul1 (a : P1) (q : P2) (s t : ℝ) : eval2 (p2Mul1 a q) s t = eval1 a t * eval2 q s t := by
  induction q with
  | nil => simp [p2Mul1, eval2]
  | cons b q ih =>
    simp only [p2Mul1, List.map_cons, eval2, eval1_mul]
    change eval1 a t * eval1 b t + s * eval2 (p2Mul1 a q) s t = eval1 a t * (eval1 b t + s * eval2 q s t)
    rw [ih]; ring

lemma eval2_mul (p q : P2) (s t : ℝ) : eval2 (p2Mul p q) s t = eval2 p s t * eval2 q s t := by
  induction p with
  | nil => simp [p2Mul, eval2]
  | cons a p ih => simp [p2Mul, eval2_add, eval2_mul1, eval2, eval1, ih]; ring

lemma eval2_sq (p : P2) (s t : ℝ) : eval2 (p2Sq p) s t = (eval2 p s t) ^ 2 := by
  simp [p2Sq, eval2_mul, sq]

lemma eval2_cube (p : P2) (s t : ℝ) : eval2 (p2Cube p) s t = (eval2 p s t) ^ 3 := by
  simp [p2Cube, eval2_mul, eval2_sq]; ring

lemma evalBern1_add (d : ℕ) (p q : P1) (x : ℝ) :
    evalBern1 d (p1Add p q) x = evalBern1 d p x + evalBern1 d q x := by
  induction p generalizing d q with
  | nil => simp [p1Add, evalBern1, evalBernR]
  | cons a p ih =>
    cases q with
    | nil => simp [p1Add, evalBern1, evalBernR]
    | cons b q =>
      simp only [p1Add, evalBern1, List.map_cons, evalBernR, Int.cast_add]
      have := ih (d - 1) q
      simp only [evalBern1] at this
      rw [this]; ring

lemma evalBern1_succ_zero (d : ℕ) (b : P1) (x : ℝ) :
    evalBern1 (d + 1) (0 :: b) x = x * evalBern1 d b x := by
  simp [evalBern1, evalBernR]

lemma evalBern1_mul_one_sub (d : ℕ) (b : P1) (x : ℝ) (hb : b.length ≤ d + 1) :
    evalBern1 (d + 1) b x = (1 - x) * evalBern1 d b x := by
  induction b generalizing d with
  | nil => simp [evalBern1, evalBernR]
  | cons a rest ih =>
    simp only [evalBern1, List.map_cons, evalBernR, Nat.add_sub_cancel]
    cases rest with
    | nil => simp [evalBernR, pow_succ]; ring
    | cons b bs =>
      have hlen : (b :: bs).length ≤ d := by simp only [List.length_cons] at hb ⊢; omega
      have hd1 : 1 ≤ d := by simp only [List.length_cons] at hlen; omega
      have hsub : d = (d - 1) + 1 := by omega
      have ih' := ih (d - 1) (by omega)
      simp only [evalBern1] at ih'
      rw [← hsub] at ih'
      rw [ih', pow_succ]; ring

lemma evalBern1_step (d : ℕ) (b : P1) (x : ℝ) (hb : b.length ≤ d + 1) :
    evalBern1 (d + 1) (step1 b) x = evalBern1 d b x := by
  unfold step1
  rw [evalBern1_add, evalBern1_mul_one_sub d b x hb, evalBern1_succ_zero]
  ring

lemma length_p1Add_le (p q : P1) : (p1Add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [p1Add]
  | cons a p ih =>
    cases q with
    | nil => simp [p1Add]
    | cons b q => simp only [p1Add, List.length_cons]; have := ih q; omega

lemma length_step1_le (b : P1) : (step1 b).length ≤ b.length + 1 := by
  unfold step1
  have := length_p1Add_le b (0 :: b)
  simp only [List.length_cons] at this
  omega

lemma evalBern1_elev1 (n d : ℕ) (b : P1) (x : ℝ) (hb : b.length ≤ d + 1) :
    evalBern1 (d + n) (elev1 n b) x = evalBern1 d b x := by
  induction n generalizing d b with
  | zero => simp [elev1]
  | succ m ih =>
    simp only [elev1]
    have h1 : d + (m + 1) = (d + 1) + m := by omega
    rw [h1, ih (d + 1) (step1 b) (by have := length_step1_le b; omega)]
    exact evalBern1_step d b x hb

lemma evalBern1_toBern1 (d : ℕ) (p : P1) (x : ℝ) (hp : p.length ≤ d + 1) :
    evalBern1 d (toBern1 d p) x = eval1 p x := by
  induction p generalizing d with
  | nil => simp [toBern1, evalBern1, evalBernR, eval1]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [toBern1, eval1, mul_zero, add_zero]
      have h := evalBern1_elev1 d 0 [c] x (by simp)
      simp only [Nat.zero_add, evalBern1, List.map_cons, List.map_nil, evalBernR, pow_zero, mul_one,
        mul_zero, add_zero] at h
      exact h
    | cons a as =>
      simp only [toBern1, eval1]
      rw [evalBern1_add]
      have h1 : evalBern1 d (elev1 d [c]) x = (c : ℝ) := by
        have h := evalBern1_elev1 d 0 [c] x (by simp)
        rw [Nat.zero_add] at h
        simpa [evalBern1, evalBernR] using h
      have hd1 : 1 ≤ d := by simp at hp; omega
      have hsub : d = (d - 1) + 1 := by omega
      have h2 : evalBern1 d (0 :: toBern1 (d - 1) (a :: as)) x =
          x * evalBern1 (d - 1) (toBern1 (d - 1) (a :: as)) x := by
        conv_lhs => rw [hsub]
        exact evalBern1_succ_zero (d - 1) _ x
      rw [h1, h2, ih (d - 1) (by simp at hp ⊢; omega)]
      rfl

lemma evalBern2_map_eval1_add (d : ℕ) (p q : P2) (s t : ℝ) :
    evalBernR d ((p2Add p q).map (fun row => eval1 row t)) s =
    evalBernR d (p.map (fun row => eval1 row t)) s + evalBernR d (q.map (fun row => eval1 row t)) s := by
  induction p generalizing d q with
  | nil => simp [p2Add, evalBernR]
  | cons a p ih =>
    cases q with
    | nil => simp [p2Add, evalBernR]
    | cons b q =>
      simp only [p2Add, List.map_cons, evalBernR, eval1_add]
      rw [ih (d - 1) q]; ring

lemma evalBern2_map_eval1_mul_one_sub (d : ℕ) (p : P2) (s t : ℝ) (hp : p.length ≤ d + 1) :
    evalBernR (d + 1) (p.map (fun row => eval1 row t)) s =
    (1 - s) * evalBernR d (p.map (fun row => eval1 row t)) s := by
  induction p generalizing d with
  | nil => simp [evalBernR]
  | cons a rest ih =>
    simp only [List.map_cons, evalBernR, Nat.add_sub_cancel]
    cases rest with
    | nil => simp [evalBernR, pow_succ]; ring
    | cons b bs =>
      have hd1 : 1 ≤ d := by simp at hp; omega
      have hsub : d = (d - 1) + 1 := by omega
      have ih' := ih (d - 1) (by simp at hp ⊢; omega)
      rw [← hsub] at ih'
      rw [ih', pow_succ]; ring

lemma evalBern2_map_eval1_step2 (d : ℕ) (p : P2) (s t : ℝ) (hp : p.length ≤ d + 1) :
    evalBernR (d + 1) ((step2 p).map (fun row => eval1 row t)) s =
    evalBernR d (p.map (fun row => eval1 row t)) s := by
  unfold step2
  rw [evalBern2_map_eval1_add, evalBern2_map_eval1_mul_one_sub d p s t hp]
  simp only [List.map_cons, evalBernR, eval1, zero_mul, zero_add, Nat.add_sub_cancel]
  ring

lemma length_p2Add_le (p q : P2) : (p2Add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [p2Add]
  | cons a p ih =>
    cases q with
    | nil => simp [p2Add]
    | cons b q => simp only [p2Add, List.length_cons]; have := ih q; omega

lemma length_step2_le (p : P2) : (step2 p).length ≤ p.length + 1 := by
  unfold step2; have := length_p2Add_le p ([] :: p); simp only [List.length_cons] at this; omega

lemma rowlen_p2Add (dt : ℕ) (p q : P2)
    (hp : ∀ r ∈ p, r.length ≤ dt + 1) (hq : ∀ r ∈ q, r.length ≤ dt + 1) :
    ∀ r ∈ p2Add p q, r.length ≤ dt + 1 := by
  induction p generalizing q with
  | nil => simpa [p2Add] using hq
  | cons a p ih =>
    cases q with
    | nil => simpa [p2Add] using hp
    | cons b q =>
      intro r hr
      simp only [p2Add, List.mem_cons] at hr
      rcases hr with rfl | hr
      · have h1 := length_p1Add_le a b
        have ha := hp a (by simp)
        have hb := hq b (by simp)
        omega
      · exact ih q (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])) r hr

lemma rowlen_step2 (dt : ℕ) (p : P2) (hp : ∀ r ∈ p, r.length ≤ dt + 1) :
    ∀ r ∈ step2 p, r.length ≤ dt + 1 := by
  unfold step2
  refine rowlen_p2Add dt p ([] :: p) hp ?_
  intro r hr; simp only [List.mem_cons] at hr
  rcases hr with rfl | hr
  · simp
  · exact hp r hr

lemma rowlen_elev2 (n dt : ℕ) (p : P2) (hp : ∀ r ∈ p, r.length ≤ dt + 1) :
    ∀ r ∈ elev2 n p, r.length ≤ dt + 1 := by
  induction n generalizing p with
  | zero => exact hp
  | succ m ih => exact ih (step2 p) (rowlen_step2 dt p hp)

lemma rowlen_toBern2Outer (ds dt : ℕ) (p : P2) (hp : ∀ r ∈ p, r.length ≤ dt + 1) :
    ∀ r ∈ toBern2Outer ds p, r.length ≤ dt + 1 := by
  induction p generalizing ds with
  | nil => simp [toBern2Outer]
  | cons row rest ih =>
    cases rest with
    | nil =>
      simp only [toBern2Outer]
      exact rowlen_elev2 ds dt [row] hp
    | cons b bs =>
      simp only [toBern2Outer]
      refine rowlen_p2Add dt (elev2 ds [row]) ([] :: toBern2Outer (ds - 1) (b :: bs))
        (rowlen_elev2 ds dt [row] (fun x hx => hp x (by simp_all))) ?_
      intro r hr; simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp
      · exact ih (ds - 1) (fun x hx => hp x (by simp [hx])) r hr

lemma evalBern2_map_eval1_elev2 (n d : ℕ) (p : P2) (s t : ℝ) (hp : p.length ≤ d + 1) :
    evalBernR (d + n) ((elev2 n p).map (fun row => eval1 row t)) s =
    evalBernR d (p.map (fun row => eval1 row t)) s := by
  induction n generalizing d p with
  | zero => simp [elev2]
  | succ m ih =>
    simp only [elev2]
    have h1 : d + (m + 1) = (d + 1) + m := by omega
    rw [h1, ih (d + 1) (step2 p) (by have := length_step2_le p; omega)]
    exact evalBern2_map_eval1_step2 d p s t hp

lemma evalBern2_outer_eq (ds : ℕ) (p : P2) (s t : ℝ) (hp : p.length ≤ ds + 1) :
    evalBernR ds ((toBern2Outer ds p).map (fun row => eval1 row t)) s = eval2 p s t := by
  induction p generalizing ds with
  | nil => simp [toBern2Outer, evalBernR, eval2]
  | cons row rest ih =>
    cases rest with
    | nil =>
      simp only [toBern2Outer, eval2, mul_zero, add_zero]
      have h := evalBern2_map_eval1_elev2 ds 0 [row] s t (by simp)
      simp only [Nat.zero_add, List.map_cons, List.map_nil, evalBernR, pow_zero, mul_one,
        mul_zero, add_zero] at h
      exact h
    | cons b bs =>
      simp only [toBern2Outer, eval2]
      rw [evalBern2_map_eval1_add]
      have h1 := evalBern2_map_eval1_elev2 ds 0 [row] s t (by simp)
      simp only [Nat.zero_add, List.map_cons, List.map_nil, evalBernR, pow_zero, mul_one,
        mul_zero, add_zero] at h1
      have hd1 : 1 ≤ ds := by simp at hp; omega
      have hsub : ds = (ds - 1) + 1 := by omega
      have h2 : evalBernR ds (([] :: toBern2Outer (ds - 1) (b :: bs)).map (fun r => eval1 r t)) s =
          s * evalBernR (ds - 1) ((toBern2Outer (ds - 1) (b :: bs)).map (fun r => eval1 r t)) s := by
        conv_lhs => rw [hsub]
        simp [evalBernR, eval1]
      rw [h1, h2, ih (ds - 1) (by simp at hp ⊢; omega)]
      rfl

lemma evalBern2_toBern2 (ds dt : ℕ) (p : P2) (s t : ℝ)
    (hdeg : checkDeg2 ds dt p = true) :
    evalBern2 ds dt (toBern2 ds dt p) s t = eval2 p s t := by
  simp only [checkDeg2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdeg
  unfold evalBern2 toBern2
  rw [List.map_map]
  have hcongr : (toBern2Outer ds p).map ((fun row => evalBern1 dt row t) ∘ toBern1 dt) =
      (toBern2Outer ds p).map (fun row => eval1 row t) := by
    refine List.map_congr_left (fun row hrow => ?_)
    exact evalBern1_toBern1 dt row t (rowlen_toBern2Outer ds dt p hdeg.2 row hrow)
  rw [hcongr]
  exact evalBern2_outer_eq ds p s t hdeg.1

lemma pos_of_evalBernR (d : ℕ) (xs : List ℝ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hlen : xs.length = d + 1) (hpos : ∀ r ∈ xs, 0 < r) :
    0 < evalBernR d xs x := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [evalBernR, pow_zero, mul_one, mul_zero, add_zero]
        exact hpos a (by simp)
      | cons _ _ => simp at hlen
  | succ m ih =>
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      simp only [evalBernR, Nat.add_sub_cancel]
      have ha : 0 < a := hpos a (by simp)
      have hrest : 0 < evalBernR m rest x :=
        ih rest (by simp at hlen; omega) (fun r hr => hpos r (by simp [hr]))
      have h1mx : 0 ≤ 1 - x := by linarith only [hx1]
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · simp [ha]
      · have h1 : 0 ≤ a * (1 - x) ^ (m + 1) := by positivity
        have h2 : 0 < x * evalBernR m rest x := mul_pos hx_pos hrest
        linarith only [h1, h2]

lemma pos_of_allPos2 (ds dt : ℕ) (p : P2) (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdeg : checkDeg2 ds dt p = true) (hpos : allPos2 ds dt (toBern2 ds dt p) = true) :
    0 < eval2 p s t := by
  rw [← evalBern2_toBern2 ds dt p s t hdeg]
  unfold evalBern2
  simp only [allPos2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpos
  refine pos_of_evalBernR ds _ s hs0 hs1 (by simp [hpos.1]) ?_
  intro r hr
  rw [List.mem_map] at hr
  obtain ⟨row, hrow, rfl⟩ := hr
  have hrow_pos := hpos.2 row hrow
  simp only [allPos1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hrow_pos
  unfold evalBern1
  refine pos_of_evalBernR dt _ t ht0 ht1 (by simp [hrow_pos.1]) ?_
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨c, hc, rfl⟩ := hy
  exact_mod_cast hrow_pos.2 c hc

/-- Lemma A.1 polynomial construction in `(s, t) ∈ [0, 1]^2` for Boxes 1 and 2. -/
def mkA1Poly (aP : P2) : P2 :=
  let s21 : P2 := [[21], [1]]
  let s28 : P2 := [[28], [1]]
  let s7m : P2 := [[7], [-1]]
  let p2S : P2 := [[], [1]]
  let pnumP : P2 := p2Add (p2Scale 7 (p2Mul aP s21)) (p2Scale 24 (p2Mul p2S s28))
  let pdenP : P2 := p2Mul aP (p2Mul s21 s28)
  let dP : P2 := p2Sub [[5920], [192]] (p2Mul [[55], [3]] aP)
  let x4P : P2 := p2Scale 4 (p2Add [[1480], [48]] (p2Scale 2 aP))
  let n1P : P2 := p2Sub (p2Mul s7m (p2Sub (p2Mul pdenP dP) (p2Mul x4P pnumP)))
                        (p2Scale 588 (p2Mul aP pnumP))
  let kP : P2 := p2Sub [[6048]] (p2Mul [[112], [9]] aP)
  p2Sub (p2Scale 1152 (p2Cube n1P))
        (p2Scale 7 (p2Mul s7m (p2Mul pnumP (p2Mul (p2Sq pdenP) (p2Mul (p2Sq dP) (p2Sq kP))))))

def box1A : P2 := [[24, 15], [0, -2]]
def box2A : P2 := [[39, 15], [-2, -2]]

lemma box1_deg : checkDeg2 18 7 (mkA1Poly box1A) = true := by decide
lemma box2_deg : checkDeg2 18 7 (mkA1Poly box2A) = true := by decide
lemma box1_pos : allPos2 18 7 (toBern2 18 7 (mkA1Poly box1A)) = true := by decide
lemma box2_pos : allPos2 18 7 (toBern2 18 7 (mkA1Poly box2A)) = true := by decide

/-- Factored real evaluation of the Lemma A.1 integer polynomial at `(s, ap)`. -/
def evalA1Core (s ap : ℝ) : ℝ :=
  let pnump : ℝ := 7 * ap * (21 + s) + 24 * s * (28 + s)
  let pdenp : ℝ := ap * (21 + s) * (28 + s)
  let dp_ : ℝ := 5920 + 192 * s - (55 + 3 * s) * ap
  let n1p : ℝ := (7 - s) * (pdenp * dp_ - 4 * (1480 + 48 * s + 2 * ap) * pnump) - 588 * ap * pnump
  let kp : ℝ := 6048 - (112 + 9 * s) * ap
  1152 * n1p ^ 3 - 7 * (7 - s) * pnump * pdenp ^ 2 * dp_ ^ 2 * kp ^ 2

lemma eval2_mkA1Poly (aP : P2) (s t : ℝ) :
    eval2 (mkA1Poly aP) s t = evalA1Core s (eval2 aP s t) := by
  unfold mkA1Poly evalA1Core
  simp only [eval2_sub, eval2_scale, eval2_add, eval2_mul, eval2_sq, eval2_cube, eval2, eval1,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, mul_zero, add_zero, zero_add, mul_one]
  ring

/-- Pure-variable scaling identity connecting `evalA1Core` to `F(v, a)`. -/
lemma lemma_A_1_scale_alg (v N1 Pnum Pden D_ K_ : ℝ) :
    1152 * ((7 * 1176 * 8064) * N1) ^ 3 -
      7 * (7 * (1 - v)) * (1176 * Pnum) * (1176 * Pden) ^ 2 * (8064 * D_) ^ 2 * (6048 * K_) ^ 2 =
    (1152 * 7 ^ 3 * 1176 ^ 3 * 8064 ^ 3 : ℝ) *
      (N1 ^ 3 - (9 / 16) * (1 - v) * Pnum * (Pden * D_) ^ 2 * K_ ^ 2) := by
  ring

/-- 2-box Bernstein positivity of `evalA1Core (7 * v) (96 * a)`. -/
lemma lemma_A_1_F_int_pos (v a : ℝ) (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7)
    (ha_lo : 1 / 4 ≤ a) (ha_hi : a ≤ 9 / (16 + 9 * v)) :
    0 < evalA1Core (7 * v) (96 * a) := by
  let s : ℝ := 7 * v
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith only [hv0]
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith only [hv7]
  have hv_eq : v = s / 7 := by dsimp only [s]; ring
  have ha_trap : a ≤ (27 - 2 * s) / 48 := by
    have hden_pos : 0 < 16 + 9 * v := by linarith only [hv0]
    have hle : 9 / (16 + 9 * v) ≤ (27 - 2 * s) / 48 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 48), hv_eq]
      have hid : (27 - 2 * s) * (16 + 9 * (s / 7)) - 9 * 48 = s * (19 - 18 * s) / 7 := by ring
      have hnn : 0 ≤ s * (19 - 18 * s) / 7 := by nlinarith only [hs0, hs1]
      linarith only [hid, hnn]
    exact ha_hi.trans hle
  have h15_pos : 0 < 15 - 2 * s := by linarith only [hs1]
  let t_full : ℝ := (48 * a - 12) / (15 - 2 * s)
  have htf0 : 0 ≤ t_full := div_nonneg (by linarith only [ha_lo]) (le_of_lt h15_pos)
  have htf1 : t_full ≤ 1 := by
    dsimp only [t_full]; rw [div_le_one h15_pos]; linarith only [ha_trap]
  have ha_from_tf : 96 * a = 24 + 2 * t_full * (15 - 2 * s) := by
    dsimp only [t_full]; field_simp [h15_pos.ne']; ring
  rcases le_or_gt t_full (1 / 2) with hle | hgt
  · let t : ℝ := 2 * t_full
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [htf0]
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith only [hle]
    have hpos := pos_of_allPos2 18 7 (mkA1Poly box1A) s t hs0 hs1 ht0 ht1 box1_deg box1_pos
    have hap_eq : eval2 box1A s t = 96 * a := by
      simp only [box1A, eval2, eval1, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, mul_zero, add_zero,
        zero_add]
      dsimp only [t]; linarith only [ha_from_tf]
    rw [eval2_mkA1Poly, hap_eq] at hpos
    exact hpos
  · let t : ℝ := 2 * t_full - 1
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hgt]
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith only [htf1]
    have hpos := pos_of_allPos2 18 7 (mkA1Poly box2A) s t hs0 hs1 ht0 ht1 box2_deg box2_pos
    have hap_eq : eval2 box2A s t = 96 * a := by
      simp only [box2A, eval2, eval1, Int.cast_ofNat, Int.cast_neg, mul_zero, add_zero]
      dsimp only [t]; linarith only [ha_from_tf]
    rw [eval2_mkA1Poly, hap_eq] at hpos
    exact hpos

/-- Exact positivity of `F(v, a)` on `0 ≤ v ≤ 1/7`, `1/4 ≤ a ≤ 9 / (16 + 9v)` via 2-box Bernstein certificate! -/
lemma lemma_A_1_F_pos (v a : ℝ) (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7)
    (ha_lo : 1 / 4 ≤ a) (ha_hi : a ≤ 9 / (16 + 9 * v)) :
    let Q : ℝ := (3 + v) / 4
    let X : ℝ := 185 / 252 + v / 6 + 2 * a / 21
    let P : ℝ := 1 / (4 + v) + v / (4 * a * (3 + v))
    let d0 : ℝ := (X - Q * a) / P
    let κ : ℝ := 16 / 9 + v
    0 < ((1 - v) * (d0 - X) - a) ^ 3 - (9 / 16) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 := by
  intro Q X P d0 κ
  have hFint_pos : 0 < evalA1Core (7 * v) (96 * a) := lemma_A_1_F_int_pos v a hv0 hv7 ha_lo ha_hi
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have h3v_pos : 0 < 3 + v := by linarith only [hv0]
  have h4v_pos : 0 < 4 + v := by linarith only [hv0]
  let s : ℝ := 7 * v
  let ap : ℝ := 96 * a
  have hv_eq : v = s / 7 := by dsimp only [s]; ring
  let Pnum : ℝ := 4 * a * (3 + v) + v * (4 + v)
  let Pden : ℝ := 4 * a * (3 + v) * (4 + v)
  let D_ : ℝ := X - Q * a
  let N1 : ℝ := (1 - v) * (Pden * D_ - X * Pnum) - a * Pnum
  let K_ : ℝ := 1 - κ * a
  have hPnum_pos : 0 < Pnum := by dsimp only [Pnum]; positivity
  have hPden_pos : 0 < Pden := by dsimp only [Pden]; positivity
  have hP_eq : P = Pnum / Pden := by
    dsimp only [P, Pnum, Pden]; field_simp [ha_pos.ne', h3v_pos.ne', h4v_pos.ne']
  have hscale :
      evalA1Core s ap =
      (1152 * 7 ^ 3 * 1176 ^ 3 * 8064 ^ 3 : ℝ) * Pnum ^ 3 *
        (((1 - v) * (d0 - X) - a) ^ 3 - (9 / 16) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2) := by
    have hd0_eq : d0 = Pden * D_ / Pnum := by
      dsimp only [d0, D_]; rw [hP_eq]; field_simp [hPnum_pos.ne', hPden_pos.ne']
    have hN1_eq : (1 - v) * (d0 - X) - a = N1 / Pnum := by
      rw [hd0_eq]; dsimp only [N1]; field_simp [hPnum_pos.ne']
    rw [hN1_eq, hd0_eq]
    have hclear : Pnum ^ 3 * ((N1 / Pnum) ^ 3 - (9 / 16) * (1 - v) * (Pden * D_ / Pnum) ^ 2 * K_ ^ 2) =
        N1 ^ 3 - (9 / 16) * (1 - v) * Pnum * (Pden * D_) ^ 2 * K_ ^ 2 := by
      field_simp [hPnum_pos.ne']
    have hK_eq : 1 - κ * a = K_ := rfl
    rw [hK_eq, mul_assoc (1152 * 7 ^ 3 * 1176 ^ 3 * 8064 ^ 3 : ℝ), hclear]
    unfold evalA1Core
    dsimp only
    have h7s : 7 - s = 7 * (1 - v) := by rw [hv_eq]; ring
    have h1 : 7 * ap * (21 + s) + 24 * s * (28 + s) = 1176 * Pnum := by dsimp only [Pnum, ap]; rw [hv_eq]; ring
    have h2 : ap * (21 + s) * (28 + s) = 1176 * Pden := by dsimp only [Pden, ap]; rw [hv_eq]; ring
    have h3 : 5920 + 192 * s - (55 + 3 * s) * ap = 8064 * D_ := by dsimp only [D_, X, Q, ap]; rw [hv_eq]; ring
    have hx4 : 4 * (1480 + 48 * s + 2 * ap) = 8064 * X := by dsimp only [X, ap]; rw [hv_eq]; ring
    have h588 : 588 * ap = 7 * 8064 * a := by dsimp only [ap]; ring
    have h4 : (7 - s) * (ap * (21 + s) * (28 + s) * (5920 + 192 * s - (55 + 3 * s) * ap) -
        4 * (1480 + 48 * s + 2 * ap) * (7 * ap * (21 + s) + 24 * s * (28 + s))) -
        588 * ap * (7 * ap * (21 + s) + 24 * s * (28 + s)) = (7 * 1176 * 8064) * N1 := by
      rw [h7s, h1, h2, h3, hx4, h588]; dsimp only [N1]; ring
    have h5 : 6048 - (112 + 9 * s) * ap = 6048 * K_ := by dsimp only [K_, κ, ap]; rw [hv_eq]; ring
    rw [h4, h7s, h1, h2, h3, h5]
    exact lemma_A_1_scale_alg v N1 Pnum Pden D_ K_
  have hfac_pos : 0 < (1152 * 7 ^ 3 * 1176 ^ 3 * 8064 ^ 3 : ℝ) * Pnum ^ 3 := by positivity
  exact pos_of_mul_pos_right (hscale ▸ hFint_pos) (le_of_lt hfac_pos)

/-- Helper 1 for Lemma A.1: rule out `a ≤ H0 = (1 - v) / (3 + v)`. -/
lemma lemma_A_1_a_gt_H0 (v T a dp d : ℝ)
    (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7) (hT_lo : 4 + v ≤ T)
    (hd_pos : 0 < d) (hw_ge : 2 / 5 ≤ dp / d) (hQT_le_dp : (T - 1) / (T - v) ≤ dp)
    (hUB : ∀ H : ℝ, a ≤ H → (1 - v) / (T - 1) ≤ H →
      dp ≤ (1 / T + v / (H * (T - 1) * (T - v))) * d + ((T - 1) / (T - v)) * H) :
    (1 - v) / (3 + v) < a := by
  let S : ℝ := 4 + v
  let H0 : ℝ := (1 - v) / (3 + v)
  have h3v_pos : 0 < 3 + v := by linarith only [hv0]
  have h4v_pos : 0 < 4 + v := by linarith only [hv0]
  have hS_pos : 0 < S := h4v_pos
  have h1mv_pos : 0 < 1 - v := by linarith only [hv7]
  have hH0_pos : 0 < H0 := div_pos h1mv_pos h3v_pos
  have hS1 : S - 1 = 3 + v := by dsimp only [S]; ring
  have hSv : S - v = 4 := by dsimp only [S]; ring
  have hSm1 : 0 < S - 1 := by rw [hS1]; exact h3v_pos
  have hSmv : 0 < S - v := by rw [hSv]; norm_num
  by_contra hle; push Not at hle
  have hH0_fl : (1 - v) / (T - 1) ≤ H0 := by
    dsimp only [H0]; exact div_le_div_of_nonneg_left (le_of_lt h1mv_pos) h3v_pos (by linarith only [hT_lo])
  have hub := hUB H0 hle hH0_fl
  have hQT_H0 : ((T - 1) / (T - v)) * H0 ≤ dp * H0 := mul_le_mul_of_nonneg_right hQT_le_dp (le_of_lt hH0_pos)
  have hPT_le_PS : 1 / T + v / (H0 * (T - 1) * (T - v)) ≤ 1 / S + v / (H0 * (S - 1) * (S - v)) := by
    have h1 : 1 / T ≤ 1 / S := one_div_le_one_div_of_le hS_pos hT_lo
    have h2 : v / (H0 * (T - 1) * (T - v)) ≤ v / (H0 * (S - 1) * (S - v)) := by
      refine div_le_div_of_nonneg_left hv0 (by positivity) ?_
      have hTm1 : 0 < T - 1 := by linarith only [hT_lo, hv0]
      have ha : H0 * (S - 1) ≤ H0 * (T - 1) := mul_le_mul_of_nonneg_left (by dsimp only [S]; linarith only [hT_lo]) (le_of_lt hH0_pos)
      exact mul_le_mul ha (by dsimp only [S]; linarith only [hT_lo]) (le_of_lt hSmv) (by positivity)
    linarith only [h1, h2]
  have h1mH0 : 0 < 1 - H0 := by
    dsimp only [H0]; rw [sub_pos, div_lt_one h3v_pos]; linarith only [hv0]
  have hdp_d : dp * (1 - H0) ≤ (1 / S + v / (H0 * (S - 1) * (S - v))) * d := by
    have h1 : (1 / T + v / (H0 * (T - 1) * (T - v))) * d ≤
        (1 / S + v / (H0 * (S - 1) * (S - v))) * d := mul_le_mul_of_nonneg_right hPT_le_PS (le_of_lt hd_pos)
    linarith only [hub, hQT_H0, h1]
  have hdiv : (2 / 5 : ℝ) * (1 - H0) ≤ 1 / S + v / (H0 * (S - 1) * (S - v)) := by
    have h1 : (2 / 5 : ℝ) * d ≤ dp := (le_div_iff₀ hd_pos).mp hw_ge
    have h2 : (2 / 5 : ℝ) * (1 - H0) * d ≤ dp * (1 - H0) := by nlinarith only [h1, h1mH0]
    nlinarith only [h2, hdp_d, hd_pos]
  have hpoly : 4 ≤ 4 * v + 79 * v ^ 2 + 21 * v ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt (by positivity : (0 : ℝ) < 20 * (1 - v) * (3 + v) * (4 + v)))
    have hL : 20 * (1 - v) * (3 + v) * (4 + v) * ((2 / 5 : ℝ) * (1 - H0)) =
        16 * (1 - v) * (1 + v) * (4 + v) := by
      dsimp only [H0]; field_simp [h3v_pos.ne']; ring
    have hR : 20 * (1 - v) * (3 + v) * (4 + v) * (1 / S + v / (H0 * (S - 1) * (S - v))) =
        20 * (1 - v) * (3 + v) + 5 * v * (3 + v) * (4 + v) := by
      rw [hS1, hSv]; dsimp only [S, H0]; field_simp [h1mv_pos.ne', h3v_pos.ne', h4v_pos.ne']; ring
    rw [hL, hR] at hmul
    linarith only [hmul]
  have hbad : 4 * v + 79 * v ^ 2 + 21 * v ^ 3 < 4 := by
    have hv2 : v ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := by nlinarith only [hv0, hv7]
    have hv3 : v ^ 3 ≤ (1 / 7 : ℝ) ^ 3 := by nlinarith only [hv0, hv7, hv2]
    linarith only [hv7, hv2, hv3]
  linarith only [hpoly, hbad]

/-- Helper 2 for Lemma A.1: reduce lower and upper bounds from `T ∈ [4 + v, 5]` to `S = 4 + v`. -/
lemma lemma_A_1_reduce_T (v T a dp dm d : ℝ)
    (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7) (hT_lo : 4 + v ≤ T) (hT_hi : T ≤ 5)
    (ha_gt_H0 : (1 - v) / (3 + v) < a) (ha_ge_quarter : 1 / 4 ≤ a) (ha_le_916 : a ≤ 9 / 16)
    (hd_eq : d = dp + dm) (hd_pos : 0 < d) (hdm_nn : 0 ≤ dm)
    (hLB : (T - 1) / (T - v) + (16 / 9 + v) * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) ≤ dp)
    (hUB : ∀ H : ℝ, a ≤ H → (1 - v) / (T - 1) ≤ H →
      dp ≤ (1 / T + v / (H * (T - 1) * (T - v))) * d + ((T - 1) / (T - v)) * H) :
    let S : ℝ := 4 + v
    let κ : ℝ := 16 / 9 + v
    ((S - 1) / (S - v) + κ * (a - 7 * v / 8) ^ 2 / (S * (S - 1)) ≤ dp) ∧
    (dp ≤ (1 / S + v / (a * (S - 1) * (S - v))) * d + ((S - 1) / (S - v)) * a) := by
  intro S κ
  have h3v_pos : 0 < 3 + v := by linarith only [hv0]
  have hS_pos : 0 < S := by dsimp only [S]; linarith only [hv0]
  have hSm1 : 0 < S - 1 := by dsimp only [S]; linarith only [hv0]
  have hSmv : 0 < S - v := by dsimp only [S]; norm_num
  have h1mv_pos : 0 < 1 - v := by linarith only [hv7]
  have hT_pos : 0 < T := by linarith only [hT_lo, hv0]
  have hTm1_pos : 0 < T - 1 := by linarith only [hT_lo, hv0]
  have hTmv_pos : 0 < T - v := by linarith only [hT_lo, hv0]
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith only [hv0]
  have ha_pos : 0 < a := by linarith only [ha_ge_quarter]
  have hQT_le_dp : (T - 1) / (T - v) ≤ dp := by
    have : 0 ≤ κ * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) := by positivity
    dsimp only [κ] at this; linarith only [hLB, this]
  have hQT_le_78 : (T - 1) / (T - v) ≤ 7 / 8 := by
    rw [div_le_div_iff₀ hTmv_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hT_hi, hv7]
  have hz_sq : (a - 7 * v / 8) ^ 2 ≤ (a - v * ((T - 1) / (T - v))) ^ 2 := by
    have h1 : 0 ≤ a - 7 * v / 8 := by linarith only [ha_ge_quarter, hv7]
    have h2 : a - 7 * v / 8 ≤ a - v * ((T - 1) / (T - v)) := by nlinarith only [hv0, hQT_le_78]
    nlinarith only [h1, h2]
  constructor
  · have h1 : (T - 1) / (T - v) + κ * (a - 7 * v / 8) ^ 2 / (T * (T - 1)) ≤ dp := by
      have : κ * (a - 7 * v / 8) ^ 2 / (T * (T - 1)) ≤
          κ * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sq (le_of_lt hκ_pos)) (by positivity)
      dsimp only [κ] at this ⊢; linarith only [hLB, this]
    have hmono : (S - 1) / (S - v) + κ * (a - 7 * v / 8) ^ 2 / (S * (S - 1)) ≤
        (T - 1) / (T - v) + κ * (a - 7 * v / 8) ^ 2 / (T * (T - 1)) := by
      have hdiff : ((T - 1) / (T - v) + κ * (a - 7 * v / 8) ^ 2 / (T * (T - 1))) -
          ((S - 1) / (S - v) + κ * (a - 7 * v / 8) ^ 2 / (S * (S - 1))) =
          (T - S) * ((1 - v) / ((T - v) * (S - v)) -
            κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) / (T * (T - 1) * S * (S - 1))) := by
        field_simp [hTmv_pos.ne', hSmv.ne', hT_pos.ne', hTm1_pos.ne', hS_pos.ne', hSm1.ne']; ring
      have hbr_nn : 0 ≤ (1 - v) / ((T - v) * (S - v)) -
          κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) / (T * (T - 1) * S * (S - 1)) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        have hLHS_ub : κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) ≤ 729 / 128 := by
          have hκ2 : κ ≤ 2 := by dsimp only [κ]; linarith only [hv7]
          have hz_le : a - 7 * v / 8 ≤ 9 / 16 := by linarith only [ha_le_916, hv0]
          have hz_nn : 0 ≤ a - 7 * v / 8 := by linarith only [ha_ge_quarter, hv7]
          have hz2 : (a - 7 * v / 8) ^ 2 ≤ 81 / 256 := by nlinarith only [hz_nn, hz_le]
          have hTS : T + S - 1 ≤ 9 := by dsimp only [S]; linarith only [hT_hi, hv7]
          have hTS_nn : 0 ≤ T + S - 1 := by dsimp only [S]; linarith only [hT_lo, hv0]
          have hkz2 : κ * (a - 7 * v / 8) ^ 2 ≤ 81 / 128 := by nlinarith only [hκ_pos, hκ2, hz2, sq_nonneg (a - 7 * v / 8)]
          nlinarith only [hkz2, hTS, hTS_nn]
        have hRHS_lb : (54 / 7 : ℝ) ≤ (1 - v) * (T - 1) * (S - 1) := by
          have h1 : (6 / 7 : ℝ) ≤ 1 - v := by linarith only [hv7]
          have h2 : (3 : ℝ) ≤ T - 1 := by linarith only [hT_lo, hv0]
          have h3 : (3 : ℝ) ≤ S - 1 := by dsimp only [S]; linarith only [hv0]
          have h12 : (18 / 7 : ℝ) ≤ (1 - v) * (T - 1) := by nlinarith only [h1, h2]
          nlinarith only [h12, h3]
        have hTv : (T - v) * (S - v) ≤ T * S := by nlinarith only [hv0, hT_pos, hS_pos, hTmv_pos, hSmv]
        have hTS_pos : 0 < T * S := mul_pos hT_pos hS_pos
        have hprod1 : κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) * ((T - v) * (S - v)) ≤ (729 / 128 : ℝ) * (T * S) := by
          have h0 : 0 ≤ (T - v) * (S - v) := by positivity
          have h1 : κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) * ((T - v) * (S - v)) ≤
              (729 / 128 : ℝ) * ((T - v) * (S - v)) := mul_le_mul_of_nonneg_right hLHS_ub h0
          nlinarith only [h1, hTv]
        have hprod2 : (54 / 7 : ℝ) * (T * S) ≤ (1 - v) * (T * (T - 1) * S * (S - 1)) := by
          have : (1 - v) * (T * (T - 1) * S * (S - 1)) = ((1 - v) * (T - 1) * (S - 1)) * (T * S) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hRHS_lb (le_of_lt hTS_pos)
        nlinarith only [hprod1, hprod2, hTS_pos]
      have hTS_nn : 0 ≤ T - S := by dsimp only [S]; linarith only [hT_lo]
      have hprod_nn : 0 ≤ (T - S) * ((1 - v) / ((T - v) * (S - v)) -
          κ * (a - 7 * v / 8) ^ 2 * (T + S - 1) / (T * (T - 1) * S * (S - 1))) :=
        mul_nonneg hTS_nn hbr_nn
      linarith only [hdiff, hprod_nn]
    linarith only [hmono, h1]
  · have ha_fl : (1 - v) / (T - 1) ≤ a := by
      have : (1 - v) / (T - 1) ≤ (1 - v) / (3 + v) :=
        div_le_div_of_nonneg_left (le_of_lt h1mv_pos) h3v_pos (by linarith only [hT_lo])
      linarith only [this, ha_gt_H0]
    have hub := hUB a le_rfl ha_fl
    have hv_le : v / (a * (T - 1) * (T - v)) ≤ v / (a * (S - 1) * (S - v)) := by
      refine div_le_div_of_nonneg_left hv0 (by positivity) ?_
      have ha : a * (S - 1) ≤ a * (T - 1) := mul_le_mul_of_nonneg_left (by dsimp only [S]; linarith only [hT_lo]) (le_of_lt ha_pos)
      exact mul_le_mul ha (by dsimp only [S]; linarith only [hT_lo]) (le_of_lt hSmv) (by positivity)
    have hmain_le : (1 / T) * d + ((T - 1) / (T - v)) * a ≤ (1 / S) * d + ((S - 1) / (S - v)) * a := by
      have hdiff : ((1 / S) * d + ((S - 1) / (S - v)) * a) - ((1 / T) * d + ((T - 1) / (T - v)) * a) =
          (T - S) * (d / (S * T) - (1 - v) * a / ((T - v) * (S - v))) := by
        field_simp [hS_pos.ne', hT_pos.ne', hTmv_pos.ne', hSmv.ne']; ring
      have hbr_nn : 0 ≤ d / (S * T) - (1 - v) * a / ((T - v) * (S - v)) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        have hd_ge34 : (3 / 4 : ℝ) ≤ d := by
          have h1 : (3 / 4 : ℝ) ≤ (T - 1) / (T - v) := by
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hTmv_pos]; linarith only [hT_lo, hv0]
          have h2 : dp ≤ d := by linarith only [hd_eq, hdm_nn]
          linarith only [h1, hQT_le_dp, h2]
        have hTv : (27 / 28 : ℝ) * T ≤ T - v := by linarith only [hT_lo, hv7]
        have hSv : (28 / 29 : ℝ) * S ≤ S - v := by dsimp only [S]; linarith only [hv7]
        have hprod_den : (27 / 29 : ℝ) * (S * T) ≤ (T - v) * (S - v) := by
          have h1 : (27 / 28 : ℝ) * T * ((28 / 29 : ℝ) * S) ≤ (T - v) * (S - v) :=
            mul_le_mul hTv hSv (by positivity) (le_of_lt hTmv_pos)
          linarith only [h1]
        have h1mva : (1 - v) * a ≤ 9 / 16 := by nlinarith only [ha_le_916, ha_pos, hv0]
        have hST_pos : 0 < S * T := mul_pos hS_pos hT_pos
        have hA : (1 - v) * a * (S * T) ≤ (9 / 16 : ℝ) * (S * T) :=
          mul_le_mul_of_nonneg_right h1mva (le_of_lt hST_pos)
        have hB : (81 / 116 : ℝ) * (S * T) ≤ d * ((T - v) * (S - v)) := by
          have h1 : (3 / 4 : ℝ) * ((27 / 29 : ℝ) * (S * T)) ≤ d * ((T - v) * (S - v)) :=
            mul_le_mul hd_ge34 hprod_den (by positivity) (le_of_lt hd_pos)
          linarith only [h1]
        nlinarith only [hA, hB, hST_pos]
      have hTS_nn : 0 ≤ T - S := by dsimp only [S]; linarith only [hT_lo]
      have : 0 ≤ (T - S) * (d / (S * T) - (1 - v) * a / ((T - v) * (S - v))) := mul_nonneg hTS_nn hbr_nn
      linarith only [hdiff, this]
    have hvd : (v / (a * (T - 1) * (T - v))) * d ≤ (v / (a * (S - 1) * (S - v))) * d :=
      mul_le_mul_of_nonneg_right hv_le (le_of_lt hd_pos)
    linarith only [hub, hmain_le, hvd]

/-- Helper 3 for Lemma A.1: cubic monotonicity `(A0 + c*Δ)^3 * d0^2 ≥ A0^3 * (d0 + Δ)^2`. -/
lemma lemma_A_1_cubic_mono (A0 c d0 Δ : ℝ)
    (hA0 : 0 < A0) (hd0 : 0 < d0) (hΔ : 0 ≤ Δ) (hc : 0 < c) (hlt : A0 < c * d0) :
    A0 ^ 3 * (d0 + Δ) ^ 2 ≤ (A0 + c * Δ) ^ 3 * d0 ^ 2 := by
  have hid : (A0 + c * Δ) ^ 3 * d0 ^ 2 - A0 ^ 3 * (d0 + Δ) ^ 2 =
      Δ * (A0 ^ 2 * d0 * (3 * c * d0 - 2 * A0) + A0 * (3 * (c * d0) ^ 2 - A0 ^ 2) * Δ +
        c ^ 3 * d0 ^ 2 * Δ ^ 2) := by ring
  have h1 : 0 < 3 * c * d0 - 2 * A0 := by linarith only [hA0, hlt]
  have h2 : 0 < 3 * (c * d0) ^ 2 - A0 ^ 2 := by nlinarith only [hA0, hlt]
  have hbr_nn : 0 ≤ A0 ^ 2 * d0 * (3 * c * d0 - 2 * A0) + A0 * (3 * (c * d0) ^ 2 - A0 ^ 2) * Δ +
      c ^ 3 * d0 ^ 2 * Δ ^ 2 := by positivity
  have hprod_nn := mul_nonneg hΔ hbr_nn
  linarith only [hid, hprod_nn]

/-- Lemma A.1 (Fan-Chen, cubed form without `Real.rpow`!):
compares second-moment exchange bounds with cubed Hölder inequality `(3.15)`. -/
lemma lemma_A_1 (v T a dp dm d : ℝ)
    (hv0 : 0 ≤ v) (hv7 : v ≤ 1 / 7)
    (hT_lo : 4 + v ≤ T) (hT_hi : T ≤ 5)
    (_ha0 : 0 ≤ a) (ha_ub : a ≤ 1 / (16 / 9 + v))
    (hd_eq : d = dp + dm) (hd_pos : 0 < d) (_hdp_nn : 0 ≤ dp) (hdm_nn : 0 ≤ dm)
    (hw_ge : 2 / 5 ≤ dp / d)
    (hLB : (T - 1) / (T - v) + (16 / 9 + v) * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) ≤ dp)
    (hUB : ∀ H : ℝ, a ≤ H → (1 - v) / (T - 1) ≤ H →
      dp ≤ (1 / T + v / (H * (T - 1) * (T - v))) * d + ((T - 1) / (T - v)) * H) :
    (9 / 16) * (1 - v) * d ^ 2 * (1 - (16 / 9 + v) * a) ^ 2 < ((1 - v) * dm - a) ^ 3 := by
  let S : ℝ := 4 + v
  let κ : ℝ := 16 / 9 + v
  let Q : ℝ := (3 + v) / 4
  let P : ℝ := 1 / (4 + v) + v / (4 * a * (3 + v))
  let X : ℝ := 185 / 252 + v / 6 + 2 * a / 21
  have h3v_pos : 0 < 3 + v := by linarith only [hv0]
  have h4v_pos : 0 < 4 + v := by linarith only [hv0]
  have h1mv_pos : 0 < 1 - v := by linarith only [hv7]
  have hT_pos : 0 < T := by linarith only [hT_lo, hv0]
  have hTm1_pos : 0 < T - 1 := by linarith only [hT_lo, hv0]
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith only [hv0]
  have hQT_le_dp : (T - 1) / (T - v) ≤ dp := by
    have : 0 ≤ κ * (a - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) := by positivity
    dsimp only [κ] at this; linarith only [hLB, this]
  have ha_gt_H0 : (1 - v) / (3 + v) < a :=
    lemma_A_1_a_gt_H0 v T a dp d hv0 hv7 hT_lo hd_pos hw_ge hQT_le_dp hUB
  have ha_ge_quarter : 1 / 4 ≤ a := by
    have h1 : (1 / 4 : ℝ) ≤ (1 - v) / (3 + v) := by
      rw [le_div_iff₀ h3v_pos]; linarith only [hv7]
    linarith only [h1, ha_gt_H0]
  have ha_pos : 0 < a := by linarith only [ha_ge_quarter]
  have ha_le_916 : a ≤ 9 / 16 := by
    have : 1 / κ ≤ 9 / 16 := by
      rw [div_le_div_iff₀ hκ_pos (by norm_num : (0 : ℝ) < 16)]; dsimp only [κ]; linarith only [hv0]
    exact ha_ub.trans this
  obtain ⟨hLB_S, hUB_S⟩ := lemma_A_1_reduce_T v T a dp dm d hv0 hv7 hT_lo hT_hi
    ha_gt_H0 ha_ge_quarter ha_le_916 hd_eq hd_pos hdm_nn hLB hUB
  have hS1 : S - 1 = 3 + v := by dsimp only [S]; ring
  have hSv : S - v = 4 := by dsimp only [S]; ring
  have hQ_eq : (S - 1) / (S - v) = Q := by rw [hS1, hSv]
  have hP_eq : 1 / S + v / (a * (S - 1) * (S - v)) = P := by
    rw [hS1, hSv]; dsimp only [S, P]; congr 1; field_simp [ha_pos.ne', h3v_pos.ne']
  have hdp_ge_X : X ≤ dp := by
    have hkap_div : (1 / 7 : ℝ) ≤ κ / (S * (S - 1)) := by
      rw [hS1]; dsimp only [κ, S]
      have hden : 0 < (4 + v) * (3 + v) := mul_pos h4v_pos h3v_pos
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) hden]
      have : v ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := by nlinarith only [hv0, hv7]
      linarith only [this]
    have hz_lin : 2 * (a - 7 * v / 8) / 3 - 1 / 9 ≤ (a - 7 * v / 8) ^ 2 := by
      nlinarith only [sq_nonneg (a - 7 * v / 8 - 1 / 3)]
    have h1a : (1 / 7 : ℝ) * (2 * (a - 7 * v / 8) / 3 - 1 / 9) ≤ (1 / 7 : ℝ) * (a - 7 * v / 8) ^ 2 :=
      mul_le_mul_of_nonneg_left hz_lin (by norm_num)
    have h1b : (1 / 7 : ℝ) * (a - 7 * v / 8) ^ 2 ≤ (κ / (S * (S - 1))) * (a - 7 * v / 8) ^ 2 :=
      mul_le_mul_of_nonneg_right hkap_div (sq_nonneg _)
    have h1 := h1a.trans h1b
    have h2 : Q + (1 / 7 : ℝ) * (2 * (a - 7 * v / 8) / 3 - 1 / 9) = X := by dsimp only [Q, X]; ring
    rw [hQ_eq] at hLB_S
    have h3 : (κ / (S * (S - 1))) * (a - 7 * v / 8) ^ 2 = κ * (a - 7 * v / 8) ^ 2 / (S * (S - 1)) := by ring
    linarith only [hLB_S, h1, h2, h3]
  have hdp_le_PQ : dp ≤ P * d + Q * a := by rwa [hQ_eq, hP_eq] at hUB_S
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hP_lt1 : P < 1 := by
    have h1 : 1 / (4 + v) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h4v_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hv0]
    have h2 : v / (4 * a * (3 + v)) ≤ 1 / 21 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 21)]
      have : (3 : ℝ) ≤ 4 * a * (3 + v) := by nlinarith only [ha_ge_quarter, hv0]
      nlinarith only [hv7, this]
    dsimp only [P]; linarith only [h1, h2]
  have hX_gt_Qa : Q * a < X := by
    dsimp only [Q, X]; nlinarith only [ha_le_916, ha_pos, hv0, hv7]
  let d0 : ℝ := (X - Q * a) / P
  have hd0_pos : 0 < d0 := div_pos (by linarith only [hX_gt_Qa]) hP_pos
  have hd_ge_d0 : d0 ≤ d := by
    dsimp only [d0]; rw [div_le_iff₀ hP_pos]; linarith only [hdp_ge_X, hdp_le_PQ]
  have hF_pos := lemma_A_1_F_pos v a hv0 hv7 ha_ge_quarter (by
    have : 1 / (16 / 9 + v) = 9 / (16 + 9 * v) := by
      have h1 : 16 + 9 * v ≠ 0 := by linarith only [hv0]
      have h2 : 16 / 9 + v ≠ 0 := hκ_pos.ne'
      field_simp [h2, h1]
    linarith only [ha_ub, this])
  let A0 : ℝ := (1 - v) * (d0 - X) - a
  let c : ℝ := (1 - v) * (1 - P)
  let Δ : ℝ := d - d0
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith only [hd_ge_d0]
  have hc_pos : 0 < c := by dsimp only [c]; nlinarith only [h1mv_pos, hP_lt1]
  have hA0_pos : 0 < A0 := by
    have hcube : 0 < A0 ^ 3 := by
      have hrhs : 0 ≤ (9 / 16 : ℝ) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 := by positivity
      dsimp only [A0, d0, Q, X, P, κ] at hF_pos hrhs ⊢
      linarith only [hF_pos, hrhs]
    by_contra hle; push Not at hle
    have : A0 ^ 3 ≤ 0 := by nlinarith only [hle, sq_nonneg A0]
    linarith only [hcube, this]
  have hc_d0_gt_A0 : A0 < c * d0 := by
    have hid : c * d0 - A0 = ((1 - v) * Q + 1) * a := by
      have hPd0 : P * d0 = X - Q * a := mul_div_cancel₀ _ hP_pos.ne'
      dsimp only [c, A0]; linear_combination -(1 - v) * hPd0
    have hQ_pos : 0 < Q := by dsimp only [Q]; linarith only [hv0]
    have : 0 < ((1 - v) * Q + 1) * a := by positivity
    linarith only [hid, this]
  have hmono_cube : A0 ^ 3 * d ^ 2 ≤ (A0 + c * Δ) ^ 3 * d0 ^ 2 := by
    have hd_rew : d = d0 + Δ := by dsimp only [Δ]; ring
    rw [hd_rew]
    exact lemma_A_1_cubic_mono A0 c d0 Δ hA0_pos hd0_pos hΔ_nn hc_pos hc_d0_gt_A0
  have hdm_lb : A0 + c * Δ ≤ (1 - v) * dm - a := by
    have hdm_ge : (1 - P) * d - Q * a ≤ dm := by linarith only [hd_eq, hdp_le_PQ]
    have hPd0 : P * d0 = X - Q * a := mul_div_cancel₀ _ hP_pos.ne'
    have hrew : A0 + c * Δ = (1 - v) * ((1 - P) * d - Q * a) - a := by
      dsimp only [A0, c, Δ]; linear_combination (1 - v) * hPd0
    rw [hrew]; nlinarith only [h1mv_pos, hdm_ge]
  have hA0_cΔ_nn : 0 ≤ A0 + c * Δ := by nlinarith only [hA0_pos, hc_pos, hΔ_nn]
  have hcube_le : (A0 + c * Δ) ^ 3 ≤ ((1 - v) * dm - a) ^ 3 :=
    pow_le_pow_left₀ hA0_cΔ_nn hdm_lb 3
  have hF_scaled : (9 / 16 : ℝ) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 * d ^ 2 < A0 ^ 3 * d ^ 2 := by
    have h1 : (9 / 16 : ℝ) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 < A0 ^ 3 := by
      dsimp only [A0, d0, Q, X, P, κ] at hF_pos ⊢; linarith only [hF_pos]
    exact mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hd_pos)
  have hstep : (9 / 16 : ℝ) * (1 - v) * d ^ 2 * (1 - κ * a) ^ 2 * d0 ^ 2 <
      ((1 - v) * dm - a) ^ 3 * d0 ^ 2 := by
    have hcomm : (9 / 16 : ℝ) * (1 - v) * d ^ 2 * (1 - κ * a) ^ 2 * d0 ^ 2 =
        (9 / 16 : ℝ) * (1 - v) * d0 ^ 2 * (1 - κ * a) ^ 2 * d ^ 2 := by ring
    have h2 : (A0 + c * Δ) ^ 3 * d0 ^ 2 ≤ ((1 - v) * dm - a) ^ 3 * d0 ^ 2 :=
      mul_le_mul_of_nonneg_right hcube_le (sq_nonneg d0)
    linarith only [hcomm, hF_scaled, hmono_cube, h2]
  exact lt_of_mul_lt_mul_right hstep (sq_nonneg d0)

end MMSProof
