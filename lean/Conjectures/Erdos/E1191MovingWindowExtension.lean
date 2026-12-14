import Mathlib

namespace Conjectures.Erdos.E1191MovingWindowExtension_aux

def Sidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a < b → c < d → b - a = d - c → a = c ∧ b = d

-- The shift by two prime lengths separates mixed differences from new ones.
def point (p i : ℕ) := 4 * p * i + 2 * p + Nat.mod (i * i) p

lemma block {p i j a b : ℕ} (ha : a < 4 * p) (hb : b < 4 * p)
    (h : 4 * p * i + a = 4 * p * j + b) : i = j ∧ a = b := by
  have hi : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have := Nat.mul_le_mul_left (4 * p) hij
      rw [Nat.mul_succ] at this
      omega
    · exact hij
    · have := Nat.mul_le_mul_left (4 * p) hij
      rw [Nat.mul_succ] at this
      omega
  subst j
  exact ⟨rfl, Nat.add_left_cancel h⟩

lemma rem_lt (a : ℕ) {p : ℕ} (hp : 0 < p) : Nat.mod a p < p :=
  Nat.mod_lt a hp

lemma rem_cast (a p : ℕ) : (Nat.mod a p : ZMod p) = a :=
  ZMod.natCast_mod a p

lemma bounds {p : ℕ} (hp : 0 < p) (i : ℕ) :
    4 * p * i + 2 * p ≤ point p i ∧ point p i < 4 * p * i + 3 * p := by
  unfold point
  have := rem_lt (i * i) hp
  omega

lemma gap {p i j : ℕ} (hp : 0 < p) (h : point p i < point p j) :
    point p i + p < point p j := by
  obtain ⟨hi, hi'⟩ := bounds hp i
  obtain ⟨hj, hj'⟩ := bounds hp j
  rcases lt_trichotomy i j with hij | hij | hij
  · have := Nat.mul_le_mul_left (4 * p) hij
    rw [Nat.mul_succ] at this
    omega
  · subst j
    omega
  · have := Nat.mul_le_mul_left (4 * p) hij
    rw [Nat.mul_succ] at this
    omega

lemma mixed {p i j k a : ℕ} (hp : 0 < p) (ha : a < p) :
    point p i + point p j ≠ point p k + a := by
  intro h
  unfold point at h
  have hi := rem_lt (i * i) hp
  have hj := rem_lt (j * j) hp
  have hk := rem_lt (k * k) hp
  have e : 4 * p * (i + j + 1) + (Nat.mod (i * i) p + Nat.mod (j * j) p) =
      4 * p * k + (2 * p + Nat.mod (k * k) p + a) := by
    rw [Nat.mul_succ, Nat.mul_add]
    omega
  have := (block (by omega) (by omega) e).2
  omega

-- Equality of the two sums gives both the sum and the sum of squares modulo p.
lemma parabola {p i j k l : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hi : i < p) (hj : j < p) (hl : l < p)
    (hne : point p i < point p j)
    (h : point p j + point p k = point p l + point p i) : j = l := by
  let : Fact p.Prime := ⟨hp⟩
  unfold point at h
  have ri := rem_lt (i * i) hp.pos
  have rj := rem_lt (j * j) hp.pos
  have rk := rem_lt (k * k) hp.pos
  have rl := rem_lt (l * l) hp.pos
  have e : 4 * p * (j + k) + (Nat.mod (j * j) p + Nat.mod (k * k) p) =
      4 * p * (l + i) + (Nat.mod (l * l) p + Nat.mod (i * i) p) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  obtain ⟨hs, ht⟩ := block (by omega) (by omega) e
  have s := congrArg (Nat.cast : ℕ → ZMod p) hs
  have t := congrArg (Nat.cast : ℕ → ZMod p) ht
  simp only [Nat.cast_add, rem_cast, Nat.cast_mul] at s t
  have z : (2 : ZMod p) * (j - (l : ZMod p)) * (j - (i : ZMod p)) = 0 := by
    linear_combination t + ((j : ZMod p) - k - l - i) * s
  have inj : ∀ a b : ℕ, a < p → b < p → (a : ZMod p) = b → a = b := by
    intro a b ha hb hab
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using
      congrArg ZMod.val hab
  have nz : (2 : ZMod p) ≠ 0 := by
    intro he
    have := inj 2 0 h2 hp.pos (by simpa using he)
    omega
  rcases mul_eq_zero.mp z with u | u
  · exact inj _ _ hj hl (sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left nz))
  · have := inj _ _ hj hi (sub_eq_zero.mp u)
    subst j
    omega

def Allowed (B : Finset ℕ) (p n x : ℕ) : Prop :=
  x ∈ B ∨ ∃ i < n, x = point p i

lemma old_or_far {B : Finset ℕ} {p a b : ℕ} (hp : 0 < p)
    (hb : ∀ x ∈ B, x < p) (ha : Allowed B p p a) (hb' : Allowed B p p b)
    (hab : a < b) : (a ∈ B ∧ b ∈ B) ∨ p < b - a := by
  rcases hb' with h | ⟨j, _, rfl⟩
  · rcases ha with g | ⟨i, _, rfl⟩
    · exact .inl ⟨g, h⟩
    · have := bounds hp i
      have := hb b h
      omega
  right
  rcases ha with g | ⟨i, _, rfl⟩
  · have := bounds hp j
    have := hb a g
    omega
  · have := gap hp hab
    omega

lemma extend {B S : Finset ℕ} {p n : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hb : ∀ x ∈ B, x < p) (hs : Sidon B) (hn : n ≤ p)
    (hS : ∀ x ∈ S, Allowed B p n x) : Sidon S := by
  have mem : ∀ x ∈ S, Allowed B p p x := by
    intro x hx
    rcases hS x hx with h | ⟨i, hi, e⟩
    · exact .inl h
    · exact .inr ⟨i, hi.trans_le hn, e⟩
  intro a ha b hba c hc d hd hab hcd e
  have A := mem a ha
  have B' := mem b hba
  have C := mem c hc
  have D := mem d hd
  rcases old_or_far hp.pos hb A B' hab with ⟨ha', hb'⟩ | h
  · rcases old_or_far hp.pos hb C D hcd with ⟨hc', hd'⟩ | h
    · exact hs _ ha' _ hb' _ hc' _ hd' hab hcd e
    · have := hb b hb'
      omega
  rcases B' with g | ⟨j, hj, rfl⟩
  · have := hb b g
    omega
  rcases D with g | ⟨l, hl, rfl⟩
  · have := hb d g
    omega
  rcases A with u | ⟨i, hi, rfl⟩ <;> rcases C with v | ⟨k, hk, rfl⟩
  · have := hb a u
    have := hb c v
    rcases lt_trichotomy (point p j) (point p l) with t | t | t
    · have := gap hp.pos t
      omega
    · omega
    · have := gap hp.pos t
      omega
  · exact (mixed (i := j) (j := k) (k := l) hp.pos (hb a u) (by omega)).elim
  · exact (mixed (i := l) (j := i) (k := j) hp.pos (hb c v) (by omega)).elim
  · have := parabola (k := k) hp h2 hi hj hl hab (by omega)
    subst l
    omega

noncomputable def curve (x : ℝ) := Real.sqrt (x / Real.log x) / 8

lemma curve_nonneg (x : ℝ) : 0 ≤ curve x := by
  unfold curve
  positivity

lemma curve_sq {x : ℝ} (hx : 0 < x) (hl : 0 < Real.log x) :
    64 * curve x ^ 2 * Real.log x = x := by
  unfold curve
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

lemma curve_mono {x y : ℝ} (hx : 0 < x) (hl : 1 ≤ Real.log x) (hxy : x ≤ y) :
    curve x ≤ curve y := by
  have hy := hx.trans_le hxy
  have hm := Real.log_le_log hx hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have t := (le_div_iff₀ hx).mp (show Real.log y - Real.log x + 1 ≤ y / x by linarith)
  unfold curve
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ (by linarith : 0 < Real.log x) (by linarith : 0 < Real.log y)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hl)]

lemma scale {X D x : ℝ} (hX : 0 < X) (hl : 1 ≤ Real.log X)
    (hD : D ^ 2 ≤ X * Real.log X) (hx : X ≤ x) :
    D ≤ 8 * curve x * Real.log x ∧ curve x * D ≤ x := by
  have hx' := hX.trans_le hx
  have hlog := hl.trans (Real.log_le_log hX hx)
  have hpos : 0 < Real.log x := by linarith
  have hs := curve_sq hx' hpos
  have hf := curve_nonneg x
  have hd : D ≤ 8 * curve x * Real.log x := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      D ^ 2 ≤ X * Real.log X := hD
      _ ≤ x * Real.log x := mul_le_mul hx (Real.log_le_log hX hx) (by linarith) hx'.le
      _ = (8 * curve x * Real.log x) ^ 2 := by
        linear_combination -Real.log x * hs
  refine ⟨hd, ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hd hf, hs, hx']

-- Two cell widths cost less than one unit on the curve.
lemma increment {X D x y : ℝ} (hX : 0 < X) (hl : 1 ≤ Real.log X)
    (hD : D ^ 2 ≤ X * Real.log X) (hx : X ≤ x) (hxy : x ≤ y)
    (hy : y ≤ x + 2 * D) : curve y < curve x + 1 := by
  have hx' := hX.trans_le hx
  have hy' := hx'.trans_le hxy
  have hm := Real.log_le_log hx' hxy
  have hlog := hl.trans (Real.log_le_log hX hx)
  have h1 := curve_sq hx' (by linarith)
  have h2 := curve_sq hy' (by linarith)
  have hd := (scale hX hl hD hx).1
  by_contra! h
  have t := pow_le_pow_left₀ (by linarith [curve_nonneg x]) h 2
  have u := mul_le_mul t hm (by linarith) (sq_nonneg _)
  nlinarith only [u, h1, h2, hd, hy, hlog, sub_nonneg.mpr hxy]

noncomputable def count (S : Finset ℕ) (y : ℝ) : ℝ :=
  ((S.filter (fun x : ℕ => (x : ℝ) ≤ y)).card : ℝ)

lemma full {S : Finset ℕ} {y : ℝ} (h : ∀ x ∈ S, (x : ℝ) ≤ y) :
    count S y = S.card := by
  unfold count
  rw [Finset.filter_true_of_mem h]

lemma below {S : Finset ℕ} {c : ℕ} {y : ℝ} (h : y < c) :
    count (insert c S) y = count S y := by
  unfold count
  rw [Finset.filter_insert, ite_eq_right (not_le.mpr h)]

lemma enough {X D y : ℝ} (hX : 0 < X) (hl : 1 ≤ Real.log X)
    (hd : 0 < D) (hD : D ^ 2 ≤ X * Real.log X) (hy : X ≤ y)
    {n a : ℝ} (hb : y ≤ D * (n + 1)) (h : curve y < a + 2 ∨ n ≤ a) :
    curve y < a + 2 := by
  rcases h with h | h
  · exact h
  have := (scale hX hl hD hy).2.trans hb
  rw [mul_comm D] at this
  linarith [le_of_mul_le_mul_right this hd]

-- After n cells, the lower estimate extends through the next cell.
-- Before the window starts we may still be filling all available slots.
def Tracks (X D : ℝ) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ y : ℝ, X ≤ y → count S y ≤ curve y ∧
    (y ≤ max X (D * (n + 1 : ℝ)) → curve y < count S y + 2 ∨ (n : ℝ) ≤ count S y)

lemma cell {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (4 * p : ℝ) * n ≤ point p n ∧ (point p n : ℝ) < 4 * p * (n + 1 : ℝ) := by
  have h := bounds hp n
  have h' : 4 * p * n ≤ point p n ∧ point p n < 4 * p * (n + 1) := by
    rw [Nat.mul_succ]
    omega
  exact_mod_cast h'

set_option maxHeartbeats 800000 in
lemma scan {X D : ℝ} {p : ℕ} {B : Finset ℕ}
    (hX : 0 < X) (hl : 1 ≤ Real.log X) (hd : 0 < D) (hD : D ^ 2 ≤ X * Real.log X)
    (hp : 0 < p) (he : D = 4 * p) (hb : ∀ b ∈ B, b < p)
    (hx : ∀ b ∈ B, (b : ℝ) ≤ X) (hf : (B.card : ℝ) ≤ curve X) (n : ℕ) :
    ∃ S : Finset ℕ, B ⊆ S ∧ (∀ x ∈ S, Allowed B p n x) ∧ Tracks X D n S := by
  induction n with
  | zero =>
    refine ⟨B, Finset.Subset.refl _, fun _ h => .inl h, ?_⟩
    intro y hy
    rw [full (fun b h => (hx b h).trans hy)]
    exact ⟨hf.trans (curve_mono hX hl hy), fun _ => .inr (by simp)⟩
  | succ n ih =>
    obtain ⟨S, hB, ha, ht⟩ := ih
    let c := point p n
    -- Use the left endpoint of the cell, clamped to the start of the window.
    let z := max X (D * n)
    have hz : X ≤ z := le_max_left _ _
    have hz' : D * n ≤ z := le_max_right _ _
    have hc : D * n ≤ c ∧ (c : ℝ) < D * (n + 1 : ℝ) := he.symm ▸ cell hp n
    have prev : ∀ x ∈ S, (x : ℝ) ≤ z ∧ x < c := by
      intro x h
      rcases ha x h with g | ⟨i, hi, rfl⟩
      · refine ⟨(hx x g).trans hz, ?_⟩
        have := hb x g
        have := bounds hp n
        unfold c
        omega
      · have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        have t := (cell hp i).2
        rw [← he] at t
        have v := t.trans_le (mul_le_mul_of_nonneg_left hi' hd.le)
        exact ⟨v.le.trans hz', by exact_mod_cast v.trans_le hc.1⟩
    have old : ∀ x ∈ S, Allowed B p (n + 1) x := by
      intro x h
      rcases ha x h with g | ⟨i, hi, e⟩
      · exact .inl g
      · exact .inr ⟨i, by omega, e⟩
    have early : ∀ y : ℝ, X ≤ y → y < c → curve y < count S y + 2 := by
      intro y hy h
      have u := (h.trans hc.2).le
      exact enough hX hl hd hD hy u ((ht y hy).2 (le_max_of_le_right u))
    have late : ∀ y : ℝ, X ≤ y → (c : ℝ) ≤ y →
        y ≤ max X (D * ((n + 1 : ℕ) + 1 : ℝ)) → curve y < curve z + 1 := by
      intro y hy hcy hy'
      refine increment hX hl hD hz (max_le hy (hc.1.trans hcy)) (hy'.trans ?_)
      push_cast
      apply max_le <;> linarith
    have allS : ∀ y : ℝ, z ≤ y → ∀ x ∈ S, (x : ℝ) ≤ y :=
      fun _ h x hx' => (prev x hx').1.trans h
    by_cases h : (S.card : ℝ) + 1 ≤ curve z
    · have fresh : c ∉ S := fun g => (lt_irrefl c) (prev c g).2
      refine ⟨insert c S, hB.trans (Finset.subset_insert _ _), ?_, ?_⟩
      · intro x hx'
        rcases Finset.mem_insert.mp hx' with rfl | g
        · exact .inr ⟨n, by omega, rfl⟩
        · exact old x g
      intro y hy
      rcases lt_or_ge y (c : ℝ) with u | u
      · rw [below u]
        exact ⟨(ht y hy).1, fun _ => .inl (early y hy u)⟩
      have zy := max_le hy (hc.1.trans u)
      have hall : ∀ x ∈ insert c S, (x : ℝ) ≤ y := by
        intro x hx'
        rcases Finset.mem_insert.mp hx' with rfl | g
        · exact u
        · exact allS y zy x g
      rw [full hall, Finset.card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
      refine ⟨h.trans (curve_mono (hX.trans_le hz) (hl.trans (Real.log_le_log hX hz)) zy), ?_⟩
      intro hy'
      have g := (ht z hz).2 (max_le_max le_rfl (by linarith))
      rw [full (allS z le_rfl)] at g
      push_cast
      rcases g with g | g
      · left
        linarith [late y hy u hy']
      · right
        linarith
    · refine ⟨S, hB, old, ?_⟩
      intro y hy
      refine ⟨(ht y hy).1, fun hy' => .inl ?_⟩
      rcases lt_or_ge y (c : ℝ) with u | u
      · exact early y hy u
      rw [full (allS y (max_le hy (hc.1.trans u)))]
      linarith [late y hy u hy']

lemma cubic {j : ℕ} (hj : 128 ≤ j) : j ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ 2]
    have h : 10 * (j + 1) ≤ 11 * j := by omega
    have h' := Nat.pow_le_pow_left h 3
    rw [mul_pow, mul_pow] at h'
    norm_num at h'
    omega

lemma logs (j : ℕ) :
    (j : ℝ) / 2 ≤ Real.log (2 ^ j) ∧ Real.log (2 ^ j) ≤ 7 / 10 * (j : ℝ) := by
  rw [Real.log_pow]
  constructor
  · nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) j]
  · nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) j]

lemma large {j : ℕ} (hj : 128 ≤ j) : (j : ℝ) ≤ 8 * curve (2 ^ j) := by
  have h : (128 : ℝ) ≤ j := by exact_mod_cast hj
  have ht : (j : ℝ) ^ 3 ≤ 2 ^ j := by exact_mod_cast cubic hj
  have hl := logs j
  have hs := curve_sq (show (0 : ℝ) < 2 ^ j by positivity) (by linarith)
  apply le_of_sq_le_sq _ (by have := curve_nonneg (2 ^ j); positivity)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < j by linarith)
  nlinarith only [ht, hs, mul_le_mul_of_nonneg_left
    (show Real.log (2 ^ j) ≤ (j : ℝ) by linarith) (sq_nonneg (curve (2 ^ j)))]

lemma dyadic {j m : ℕ} (hj : 128 ≤ j) (h : curve (2 ^ j) < (m : ℝ) + 2) :
    2 ^ j ≤ 64 * j * m ^ 2 := by
  have h' : (128 : ℝ) ≤ j := by exact_mod_cast hj
  have hl := logs j
  have hs := curve_sq (show (0 : ℝ) < 2 ^ j by positivity) (by linarith)
  have t : 7 * curve (2 ^ j) ≤ 8 * (m : ℝ) := by linarith [large hj]
  have u := pow_le_pow_left₀ (by linarith [large hj]) t 2
  have v : Real.log (2 ^ j) ≤ 49 / 64 * (j : ℝ) := by linarith
  have w : (2 : ℝ) ^ j ≤ 64 * j * (m : ℝ) ^ 2 := by
    nlinarith only [hs, mul_le_mul_of_nonneg_left v (sq_nonneg (curve (2 ^ j))),
      mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) j)]
  exact_mod_cast w

lemma prime_scale {r ℓ : ℕ} (hr : 128 ≤ r) (hw : 32 * 2 ^ ℓ ≤ r) :
    ∃ p : ℕ, p.Prime ∧ r ≤ 2 * p ∧ 2 ^ (r + ℓ) ≤ 4 * p * p ∧
      (4 * p : ℝ) ^ 2 ≤ 2 ^ r * Real.log (2 ^ r) := by
  let Y := 2 ^ (r + ℓ)
  have hu : r * r ≤ Y := by
    calc
      r * r ≤ r ^ 3 := by rw [pow_succ, sq]; nlinarith
      _ ≤ 2 ^ r := cubic hr
      _ ≤ Y := Nat.pow_le_pow_right (by decide) (by omega)
  have h := Nat.le_sqrt.mpr hu
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt Y / 2) (by omega)
  have hy : Nat.sqrt Y < 2 * p := by omega
  have hm : p ≤ Nat.sqrt Y := by omega
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · have := Nat.sqrt_lt.mp hy
    change Y ≤ _
    nlinarith
  · have h3 : (p : ℝ) * p ≤ 2 ^ (r + ℓ) := by exact_mod_cast Nat.le_sqrt.mp hm
    have h4 : (32 : ℝ) * 2 ^ ℓ ≤ r := by exact_mod_cast hw
    have h5 : (16 : ℝ) * 2 ^ ℓ ≤ Real.log (2 ^ r) := by linarith [(logs r).1]
    rw [pow_add] at h3
    nlinarith only [h3, mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 ^ r by positivity)]

lemma truncate {p n U T : ℕ} {B S : Finset ℕ} (hp : U < p) (ht : U ≤ T)
    (hn : 4 * p * n ≤ T) (hb : B ⊆ Finset.Icc 1 U) (hB : B ⊆ S)
    (ha : ∀ x ∈ S, Allowed B p n x) :
    S ⊆ Finset.Icc 1 T ∧ S.filter (fun x => x ≤ U) = B := by
  have range' : ∀ i < n, U < point p i ∧ point p i ≤ T := by
    intro i hi
    have := bounds (show 0 < p by omega) i
    have m := Nat.mul_le_mul_left (4 * p) hi
    rw [Nat.mul_succ] at m
    omega
  constructor
  · intro x hx
    rw [Finset.mem_Icc]
    rcases ha x hx with g | ⟨i, hi, rfl⟩
    · have := Finset.mem_Icc.mp (hb g)
      omega
    · have := range' i hi
      omega
  · ext x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hu⟩
      rcases ha x hx with g | ⟨i, hi, rfl⟩
      · exact g
      · exact ((range' i hi).1.not_ge hu).elim
    · exact fun g => ⟨hB g, (Finset.mem_Icc.mp (hb g)).2⟩

lemma at_power (S : Finset ℕ) (j : ℕ) :
    count S (2 ^ j) = ((S.filter (fun x => x ≤ 2 ^ j)).card : ℝ) := by
  unfold count
  have e : (fun x : ℕ => (x : ℝ) ≤ 2 ^ j) = (fun x : ℕ => x ≤ 2 ^ j) := by
    funext x
    apply propext
    exact_mod_cast Iff.rfl
  simp only [e]

-- The real filter in the statement first casts the whole finite set.
open scoped Classical in
lemma real_count (S : Finset ℕ) (y : ℝ) :
    ((S.filter (fun x => (x : ℝ) ≤ y)).card : ℝ) = count S y := by
  simp only [bind_pure_comp, Finset.fmap_def, Finset.filter_image]
  rw [Finset.card_image_of_injective _ Nat.cast_injective]
  rfl

end Conjectures.Erdos.E1191MovingWindowExtension_aux

open Conjectures.Erdos.E1191MovingWindowExtension_aux

set_option maxHeartbeats 800000 in
theorem Conjectures.Erdos.E1191MovingWindowExtension : (by
  classical
  exact ∀ (U : ℕ) (B : Finset ℕ),
    let sidon := fun S : Finset ℕ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a < b → c < d → b - a = d - c → a = c ∧ b = d
    let f := fun y : ℝ => Real.sqrt (y / Real.log y) / 8
    B ⊆ Finset.Icc 1 U → sidon B →
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r ℓ : ℕ, r₀ ≤ r → 32 * 2 ^ ℓ ≤ r →
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ (r + ℓ)) ∧
        S.filter (fun x => x ≤ U) = B ∧ sidon S ∧
        (∀ y : ℝ, (2 : ℝ) ^ r ≤ y → y ≤ (2 : ℝ) ^ (r + ℓ) →
          let N : ℝ := ((S.filter (fun x => (x : ℝ) ≤ y)).card : ℝ)
          N ≤ f y ∧ f y < N + 2) ∧
        ∀ j : ℕ, r ≤ j → j ≤ r + ℓ →
          2 ^ j ≤ 64 * j * (S.filter (fun x => x ≤ 2 ^ j)).card ^ 2) := by
  classical
  intro U B
  dsimp only
  intro hb hs
  refine ⟨128 + 2 * U + 8 * B.card, by omega, ?_⟩
  intro r ℓ hr hw
  have hr' : 128 ≤ r := by omega
  obtain ⟨p, hp, hrp, hcap, hD⟩ := prime_scale hr' hw
  let T : ℕ := 2 ^ (r + ℓ)
  let n := T / (4 * p)
  let X : ℝ := 2 ^ r
  let D : ℝ := 4 * p
  have hX : 0 < X := by unfold X; positivity
  have hl : 1 ≤ Real.log X := by
    have h : (128 : ℝ) ≤ r := by exact_mod_cast hr'
    unfold X
    linarith [(logs r).1]
  have hpos : 0 < 4 * p := by have := hp.pos; omega
  have hd : 0 < D := by unfold D; exact_mod_cast hpos
  have hn : 4 * p * n ≤ T := Nat.mul_div_le T _
  have hn' : n ≤ p := by
    apply le_of_mul_le_mul_left (hn.trans hcap) hpos
  have hlast : (T : ℝ) ≤ D * (n + 1 : ℝ) := by
    unfold D
    exact_mod_cast (Nat.lt_mul_div_succ T hpos).le
  have hU : U ≤ 2 ^ r := le_trans (by omega : U ≤ r) (Nat.lt_pow_self (by decide)).le
  have hb' : ∀ b ∈ B, b < p := by
    intro b h
    have := (Finset.mem_Icc.mp (hb h)).2
    omega
  have hx : ∀ b ∈ B, (b : ℝ) ≤ X := by
    intro b h
    unfold X
    exact_mod_cast ((Finset.mem_Icc.mp (hb h)).2.trans hU)
  have hf : (B.card : ℝ) ≤ curve X := by
    have h : (8 : ℝ) * B.card ≤ r := by exact_mod_cast (show 8 * B.card ≤ r by omega)
    unfold X
    linarith [large hr']
  obtain ⟨S, hB, ha, ht⟩ := scan hX hl hd hD hp.pos rfl hb' hx hf n
  have hUT : U ≤ T := hU.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hS, hcut⟩ := truncate (by omega : U < p) hUT hn hb hB ha
  refine ⟨S, hS, hcut, extend hp (by omega) hb' hs hn' ha, ?_⟩
  have track : ∀ y : ℝ, X ≤ y → y ≤ 2 ^ (r + ℓ) →
      count S y ≤ curve y ∧ curve y < count S y + 2 := by
    intro y hy hy'
    have hyT : y ≤ (T : ℝ) := by unfold T; push_cast; exact hy'
    have bound := hyT.trans hlast
    exact ⟨(ht y hy).1, enough hX hl hd hD hy bound
      ((ht y hy).2 (le_max_of_le_right bound))⟩
  constructor
  · intro y hy hy'
    rw [real_count]
    exact track y hy hy'
  · intro j hj hj'
    have h := (track (2 ^ j) (pow_le_pow_right₀ (by norm_num) hj)
      (pow_le_pow_right₀ (by norm_num) hj')).2
    rw [at_power] at h
    exact dyadic (hr'.trans hj) h
