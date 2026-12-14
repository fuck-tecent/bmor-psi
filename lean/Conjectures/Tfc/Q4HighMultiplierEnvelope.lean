import Mathlib

/- TFC Q4 high multiplier. Original verification from the frozen coefficients.
   Clenshaw recurrence produces the integer polynomial. For each specified
   inequality, signed affine substitution maps a unit interval to one cell.
   A Horner lower bound then proves the sign by exact integer arithmetic. -/

namespace Q4Poly

def step (a w b : ℤ) : List ℤ → List ℤ
  | [] => [b]
  | x::xs => (b + a*x) :: step a w (w*x) xs

def shift (a w : ℤ) : List ℤ → List ℤ
  | [] => []
  | x::xs => step a w (x * 1000^(xs.length+1)) (shift a w xs)

def low : List ℤ → ℤ
  | [] => 0
  | x::xs => x + min 0 (low xs)

def coeff : List ℤ :=
  [596515, 130205, -3394952, 16438208, 27183528, -328727856, -167988768, 3170651008, 726285952, -17886763776, -2173884416, 63922364416, 4506107904, -150501625856, -6424592384, 236627722240, 6158450688, -245968797696, -3767926784, 162274476032, 1308098560, -61543022592, -180355072, 10217324544, -8388608]

noncomputable def ev (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | x::xs => (x : ℝ) + t * ev t xs

theorem ev_step (z : ℝ) (a w b : ℤ) (p : List ℤ) :
    ev z (step a w b p) = b + ((a : ℝ) + w * z) * ev z p := by
  induction p generalizing b with
  | nil => simp [ev, step]
  | cons x xs ih =>
    rw [step, ev, ih, ev]
    push_cast
    ring

theorem ev_shift (t z : ℝ) (a w : ℤ) (h : 1000*t = a + w*z) (p : List ℤ) :
    ev z (shift a w p) = 1000 ^ p.length * ev t p := by
  induction p with
  | nil => simp [shift, ev]
  | cons x xs ih =>
    rw [shift, ev_step, ih, ← h, ev, List.length_cons]
    push_cast
    rw [pow_succ]
    ring

theorem ev_low (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (p : List ℤ) :
    (low p : ℝ) ≤ ev z p := by
  induction p with
  | nil => simp [low, ev]
  | cons x xs ih =>
    rw [low, ev]
    push_cast
    gcongr
    calc
      min 0 (low xs : ℝ) = 1 * min 0 (low xs : ℝ) := (one_mul _).symm
      _ ≤ z * min 0 (low xs : ℝ) :=
        mul_le_mul_of_nonpos_right hz1 (min_le_left _ _)
      _ ≤ z * ev z xs := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ih) hz

theorem cpos (t : ℝ) (a b : ℤ) (p : List ℤ)
    (h : 0 ≤ low (shift a (b-a) p))
    (ht : (a ≤ 1000*t ∧ 1000*t ≤ b) ∨ (b ≤ 1000*t ∧ 1000*t ≤ a)) :
    0 ≤ ev t p := by
  obtain ⟨z,hz,hz',he⟩ : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ 1000*t = a + ((b-a : ℤ) : ℝ)*z := by
    rw [Int.cast_sub]
    by_cases heq : (b : ℝ) = a
    · exact ⟨0, le_rfl, zero_le_one, by rcases ht with h|h <;> linarith⟩
    refine ⟨(1000*t-a)/((b:ℝ)-a), ?_, ?_, ?_⟩
    · rcases ht with h|h
      · apply div_nonneg <;> linarith
      · apply div_nonneg_of_nonpos <;> linarith
    · rcases lt_or_gt_of_ne heq with h|h
      · rw [div_le_iff_of_neg (by linarith : (b:ℝ)-a < 0)]
        rcases ht with g|g <;> linarith
      · rw [div_le_iff₀ (by linarith : 0 < (b:ℝ)-a)]
        rcases ht with g|g <;> linarith
    · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr heq)]
      ring
  have hn := ev_low z hz hz' (shift a (b-a) p)
  rw [ev_shift t z a (b-a) he] at hn
  have h0 := le_trans (show (0:ℝ) ≤ low (shift a (b-a) p) by exact_mod_cast h) hn
  exact nonneg_of_mul_nonneg_right h0 (by positivity)

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | x::xs, y::ys => (x+y) :: plus xs ys

theorem ev_plus (t : ℝ) (p q : List ℤ) :
    ev t (plus p q) = ev t p + ev t q := by
  induction p generalizing q with
  | nil => simp [ev, plus]
  | cons a p ih =>
    cases q with
    | nil => simp [ev, plus]
    | cons b q => rw [plus, ev, ev, ev, ih, Int.cast_add]; ring

def gen : List ℤ → List ℤ × List ℤ
  | [] => ([],[])
  | x::xs =>
    let r := gen xs
    (step (-1) 0 x r.2, plus r.1 (step 0 2 0 r.2))

open Polynomial.Chebyshev in
theorem ev_gen (t : ℝ) (p : List ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * (T ℝ (m+i : ℕ)).eval t) =
    ev t (gen p).1 * (T ℝ (m:ℤ)).eval t + ev t (gen p).2 * (T ℝ (m+1 : ℤ)).eval t := by
  induction p generalizing m with
  | nil => simp [ev, gen]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have hS (i : ℕ) : (x::xs).getD (i+1) 0 = xs.getD i 0 := by simp [List.getD]
    have ha (i : ℕ) : m + (i + 1) = m + 1 + i := by omega
    have hsum := Finset.sum_congr (s₁ := Finset.range xs.length) rfl (fun i _ =>
      show ((x::xs).getD (i+1) 0 : ℝ) * (T ℝ (m+(i+1) : ℕ)).eval t =
        (xs.getD i 0 : ℝ) * (T ℝ (m+1+i : ℕ)).eval t by rw [hS, ha i])
    rw [hsum]
    rw [ih (m+1), gen]
    simp only [ev_plus, ev_step, Nat.add_zero, Nat.cast_add, Nat.cast_one, List.getD,
      List.getElem?_cons_zero, Option.getD_some]
    rw [show (m:ℤ)+1+1 = m + 2 by ring, T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    push_cast
    ring

def genP (p : List ℤ) := plus (gen p).1 (0::(gen p).2)

open Polynomial.Chebyshev in
theorem ev_genP (t : ℝ) (p : List ℤ) :
    (∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * (T ℝ (i : ℤ)).eval t) =
    ev t (genP p) := by
  simpa [genP, ev_plus, ev, mul_comm] using (ev_gen t p 0)

def raw : List ℤ := [307184, 201317, -158649, -43458, 63969, 13070, -30873, -3921, 16338, 313, -9026, 1373, 5043, -2231, -2781, 2656, 1479, -2818, -737, 2804, 327, -2664, -110, 2436, -1]
theorem genP_coeff : genP raw = coeff ++ [0] := by decide +kernel

theorem join (t : ℝ) {a b c : ℤ} {p : List ℤ}
    (h : a ≤ 1000*t → 1000*t ≤ b → 0 ≤ ev t p)
    (g : b ≤ 1000*t → 1000*t ≤ c → 0 ≤ ev t p) :
    a ≤ 1000*t → 1000*t ≤ c → 0 ≤ ev t p := by
  intro u v
  rcases le_total (1000*t) (b:ℝ) with r|r
  · exact h u r
  · exact g r v

def upper := step (-1) 0 600000 coeff

theorem upper0 (t : ℝ) :
    (-1000 : ℤ) ≤ 1000*t → 1000*t ≤ (-769 : ℤ) → 0 ≤ ev t upper := by
  intro u v
  exact cpos t (-769) (-1000) upper (by decide +kernel) (Or.inr ⟨u,v⟩)

theorem upper1 (t : ℝ) :
    (-769 : ℤ) ≤ 1000*t → 1000*t ≤ (-487 : ℤ) → 0 ≤ ev t upper := by
  intro u v
  exact cpos t (-487) (-769) upper (by decide +kernel) (Or.inr ⟨u,v⟩)

theorem upper2 (t : ℝ) :
    (-487 : ℤ) ≤ 1000*t → 1000*t ≤ (-196 : ℤ) → 0 ≤ ev t upper := by
  intro u v
  exact cpos t (-196) (-487) upper (by decide +kernel) (Or.inr ⟨u,v⟩)

theorem upper3 (t : ℝ) :
    (-196 : ℤ) ≤ 1000*t → 1000*t ≤ (25 : ℤ) → 0 ≤ ev t upper := by
  intro u v
  exact cpos t 25 (-196) upper (by decide +kernel) (Or.inr ⟨u,v⟩)

theorem upper4 (t : ℝ) :
    (25 : ℤ) ≤ 1000*t → 1000*t ≤ (158 : ℤ) → 0 ≤ ev t upper := by
  intro u v
  exact cpos t 25 158 upper (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem upper5 (t : ℝ) :
    (158 : ℤ) ≤ 1000*t → 1000*t ≤ (397 : ℤ) → 0 ≤ ev t upper := by
  intro u v
  exact cpos t 158 397 upper (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem upper6 (t : ℝ) :
    (397 : ℤ) ≤ 1000*t → 1000*t ≤ (643 : ℤ) → 0 ≤ ev t upper := by
  intro u v
  exact cpos t 397 643 upper (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem upper7 (t : ℝ) :
    (643 : ℤ) ≤ 1000*t → 1000*t ≤ (864 : ℤ) → 0 ≤ ev t upper := by
  intro u v
  exact cpos t 643 864 upper (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem upper8 (t : ℝ) :
    (864 : ℤ) ≤ 1000*t → 1000*t ≤ (1000 : ℤ) → 0 ≤ ev t upper := by
  intro u v
  exact cpos t 864 1000 upper (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem upperAll (t : ℝ) :
    (-1000 : ℤ) ≤ 1000*t → 1000*t ≤ (1000 : ℤ) → 0 ≤ ev t upper :=
  join t (join t (join t (upper0 t) (upper1 t)) (join t (upper2 t) (upper3 t))) (join t (join t (upper4 t) (upper5 t)) (join t (upper6 t) (join t (upper7 t) (upper8 t))))

def left := plus [-86400000,-86400000] (step 125 (-125) 0 (step 1 (-1) 0 coeff))

theorem left0 (t : ℝ) :
    (-1000 : ℤ) ≤ 1000*t → 1000*t ≤ (-919 : ℤ) → 0 ≤ ev t left := by
  intro u v
  exact cpos t (-919) (-1000) left (by decide +kernel) (Or.inr ⟨u,v⟩)

theorem left1 (t : ℝ) :
    (-919 : ℤ) ≤ 1000*t → 1000*t ≤ (-789 : ℤ) → 0 ≤ ev t left := by
  intro u v
  exact cpos t (-789) (-919) left (by decide +kernel) (Or.inr ⟨u,v⟩)

theorem left2 (t : ℝ) :
    (-789 : ℤ) ≤ 1000*t → 1000*t ≤ (-612 : ℤ) → 0 ≤ ev t left := by
  intro u v
  exact cpos t (-612) (-789) left (by decide +kernel) (Or.inr ⟨u,v⟩)

theorem left3 (t : ℝ) :
    (-612 : ℤ) ≤ 1000*t → 1000*t ≤ (-426 : ℤ) → 0 ≤ ev t left := by
  intro u v
  exact cpos t (-426) (-612) left (by decide +kernel) (Or.inr ⟨u,v⟩)

theorem left4 (t : ℝ) :
    (-426 : ℤ) ≤ 1000*t → 1000*t ≤ (-247 : ℤ) → 0 ≤ ev t left := by
  intro u v
  exact cpos t (-247) (-426) left (by decide +kernel) (Or.inr ⟨u,v⟩)

theorem left5 (t : ℝ) :
    (-247 : ℤ) ≤ 1000*t → 1000*t ≤ (-91 : ℤ) → 0 ≤ ev t left := by
  intro u v
  exact cpos t (-247) (-91) left (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem left6 (t : ℝ) :
    (-91 : ℤ) ≤ 1000*t → 1000*t ≤ (-67 : ℤ) → 0 ≤ ev t left := by
  intro u v
  exact cpos t (-91) (-67) left (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem leftAll (t : ℝ) :
    (-1000 : ℤ) ≤ 1000*t → 1000*t ≤ (-67 : ℤ) → 0 ≤ ev t left :=
  join t (join t (left0 t) (join t (left1 t) (left2 t))) (join t (join t (left3 t) (left4 t)) (join t (left5 t) (left6 t)))

def middle := step 3 0 (-1700000) coeff

theorem middle0 (t : ℝ) :
    (-67 : ℤ) ≤ 1000*t → 1000*t ≤ (71 : ℤ) → 0 ≤ ev t middle := by
  intro u v
  exact cpos t (-67) 71 middle (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem middle1 (t : ℝ) :
    (71 : ℤ) ≤ 1000*t → 1000*t ≤ (185 : ℤ) → 0 ≤ ev t middle := by
  intro u v
  exact cpos t 71 185 middle (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem middleAll (t : ℝ) :
    (-67 : ℤ) ≤ 1000*t → 1000*t ≤ (185 : ℤ) → 0 ≤ ev t middle :=
  join t (middle0 t) (middle1 t)

def right := step 1 1 (-670900) coeff

theorem right0 (t : ℝ) :
    (185 : ℤ) ≤ 1000*t → 1000*t ≤ (341 : ℤ) → 0 ≤ ev t right := by
  intro u v
  exact cpos t 185 341 right (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem right1 (t : ℝ) :
    (341 : ℤ) ≤ 1000*t → 1000*t ≤ (519 : ℤ) → 0 ≤ ev t right := by
  intro u v
  exact cpos t 341 519 right (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem right2 (t : ℝ) :
    (519 : ℤ) ≤ 1000*t → 1000*t ≤ (695 : ℤ) → 0 ≤ ev t right := by
  intro u v
  exact cpos t 519 695 right (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem right3 (t : ℝ) :
    (695 : ℤ) ≤ 1000*t → 1000*t ≤ (837 : ℤ) → 0 ≤ ev t right := by
  intro u v
  exact cpos t 695 837 right (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem right4 (t : ℝ) :
    (837 : ℤ) ≤ 1000*t → 1000*t ≤ (947 : ℤ) → 0 ≤ ev t right := by
  intro u v
  exact cpos t 837 947 right (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem right5 (t : ℝ) :
    (947 : ℤ) ≤ 1000*t → 1000*t ≤ (1000 : ℤ) → 0 ≤ ev t right := by
  intro u v
  exact cpos t 947 1000 right (by decide +kernel) (Or.inl ⟨u,v⟩)

theorem rightAll (t : ℝ) :
    (185 : ℤ) ≤ 1000*t → 1000*t ≤ (1000 : ℤ) → 0 ≤ ev t right :=
  join t (join t (right0 t) (join t (right1 t) (right2 t))) (join t (right3 t) (join t (right4 t) (right5 t)))

theorem raw_eq (t : ℝ) :
    (∑ i ∈ Finset.range 25, (raw.getD i 0 : ℝ) *
      (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval t) = ev t coeff := by
  have hz (p : List ℤ) : ev t (p ++ [0]) = ev t p := by
    induction p with
    | nil => simp [ev]
    | cons a xs ih => rw [List.cons_append, ev, ih, ev]
  exact (ev_genP t raw).trans (by rw [genP_coeff, hz])

theorem bounds (t : ℝ) (h : t ∈ Set.Icc (-1 : ℝ) 1) :
    let y := ev t coeff / 100000
    0 ≤ y ∧ y ≤ 6 ∧
      (t ≤ -67/1000 → (864/125)*(1+t) ≤ (1-t)^2*y) ∧
      (-67/1000 ≤ t → t ≤ 37/200 → 17/3 ≤ y) ∧
      (37/200 ≤ t → 6709/1000 ≤ (1+t)*y) := by
  intro y
  rcases h with ⟨h1, h2⟩
  have hu := upperAll t (by norm_num; linarith) (by norm_num; linarith)
  have hl : t ≤ -67/1000 → (864/125)*(1+t) ≤ (1-t)^2*y := by
    intro ht
    have z := leftAll t (by norm_num; linarith) (by norm_num; linarith)
    rw [left, ev_plus, ev_step, ev_step] at z
    have e : ev t [-86400000,-86400000] = -86400000 - t*86400000 := by
      norm_num [ev]
      ring
    rw [e] at z
    push_cast at z
    unfold y
    linarith only [z]
  have hm : -67/1000 ≤ t → t ≤ 37/200 → 17/3 ≤ y := by
    intro ht ht'
    have z := middleAll t (by norm_num; linarith) (by norm_num; linarith)
    rw [middle, ev_step] at z
    push_cast at z
    unfold y
    linarith only [z]
  have hr : 37/200 ≤ t → 6709/1000 ≤ (1+t)*y := by
    intro ht
    have z := rightAll t (by norm_num; linarith) (by norm_num; linarith)
    rw [right, ev_step] at z
    push_cast at z
    unfold y
    linarith only [z]
  refine ⟨?_, ?_, hl, hm, hr⟩
  · rcases le_total t (-67/1000) with h|h
    · exact nonneg_of_mul_nonneg_right
        ((mul_nonneg (by norm_num) (by linarith : 0 ≤ 1+t)).trans (hl h))
        (sq_pos_of_pos (by linarith))
    rcases le_total t (37/200) with k|k
    · exact (by norm_num : (0:ℝ) ≤ 17/3).trans (hm h k)
    · exact nonneg_of_mul_nonneg_right
        ((by norm_num : (0:ℝ) ≤ 6709/1000).trans (hr k)) (by linarith)
  · rw [upper, ev_step] at hu
    push_cast at hu
    unfold y
    linarith only [hu]

end Q4Poly

theorem Conjectures.Tfc.Q4HighMultiplierEnvelope : (by
  classical
  exact
    let a : List ℤ := [307184, 201317, -158649, -43458, 63969, 13070, -30873, -3921, 16338, 313, -9026, 1373, 5043, -2231, -2781, 2656, 1479, -2818, -737, 2804, 327, -2664, -110, 2436, -1]
    let p : ℝ → ℝ := fun t =>
      (Finset.range 25).sum (fun d =>
        (a.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t) / 100000
    ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ p t ∧ p t ≤ 6 ∧
      (t ≤ -67/1000 → (864/125)*(1+t) ≤ (1-t)^2*p t) ∧
      (-67/1000 ≤ t → t ≤ 37/200 → 17/3 ≤ p t) ∧
      (37/200 ≤ t → 6709/1000 ≤ (1+t)*p t)) := by
  classical
  intro a p t ht
  have h : p t = Q4Poly.ev t Q4Poly.coeff / 100000 :=
    congrArg (fun x : ℝ => x / 100000) (Q4Poly.raw_eq t)
  rw [h]
  exact Q4Poly.bounds t ht
