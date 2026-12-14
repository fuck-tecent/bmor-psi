import Mathlib

namespace Conjectures.LonelyRunner.ClosedFaceDivisibilityTreeAux

open scoped BigOperators

section BasicDefs

def dot {n : ℕ} (h v : Fin n → ℤ) : ℤ := ∑ j, h j * v j

def gcdRows {n : ℕ} (A : List (Fin n → ℤ)) (v : Fin n → ℤ) : ℕ :=
  (A.map (fun h => (dot h v).natAbs)).foldl Nat.gcd 0

def meetEq {n D : ℕ} (k : ℕ) (A : Fin k → Fin n → ℤ) (b : Fin k → Fin D)
    (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin k, Int.fract (∑ j, (A i j : ℝ) * x j) = ((b i).val : ℝ) / (D : ℝ)

def inside {n : ℕ} (a D : ℕ) (face : Fin n → Fin 3) (x : Fin n → ℝ) : Prop :=
  ∀ j, if face j = 0 then (a : ℝ) / (D : ℝ) < x j ∧ x j < (1 : ℝ) - (a : ℝ) / (D : ℝ)
  else x j = (if face j = 1 then (a : ℝ) / (D : ℝ) else 1 - (a : ℝ) / (D : ℝ))

def compatTest {n D k : ℕ} (A : Fin k → Fin n → ℤ) (b : Fin k → Fin D)
    (v : Fin n → ℤ) : Prop :=
  let g := gcdRows (List.ofFn A) v
  ∀ i j : Fin k,
    (D : ℤ) * (g : ℤ) ∣
      ((b i).val : ℤ) * dot (A j) v - ((b j).val : ℤ) * dot (A i) v

end BasicDefs

section GcdLemmas

lemma foldl_gcd_eq (l : List ℕ) (acc : ℕ) :
    l.foldl Nat.gcd acc = Nat.gcd acc (l.foldl Nat.gcd 0) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.gcd_zero_left]
    rw [ih (Nat.gcd acc x), ih x, Nat.gcd_assoc]

lemma foldl_gcd_cons (x : ℕ) (xs : List ℕ) :
    (x :: xs).foldl Nat.gcd 0 = Nat.gcd x (xs.foldl Nat.gcd 0) := by
  simp only [List.foldl_cons, Nat.gcd_zero_left]
  exact foldl_gcd_eq xs x

lemma foldl_gcd_dvd {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    l.foldl Nat.gcd 0 ∣ x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [foldl_gcd_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih hmem)

lemma dvd_foldl_gcd {l : List ℕ} {d : ℕ} (h : ∀ x ∈ l, d ∣ x) :
    d ∣ l.foldl Nat.gcd 0 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [foldl_gcd_cons]
    exact Nat.dvd_gcd (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma foldl_gcd_pos_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (hpos : 0 < x) :
    0 < l.foldl Nat.gcd 0 := by
  have hdvd := foldl_gcd_dvd hx
  exact Nat.pos_of_dvd_of_pos hdvd hpos

lemma foldl_gcd_map_mul (l : List ℕ) (c : ℕ) :
    (l.map (c * ·)).foldl Nat.gcd 0 = c * l.foldl Nat.gcd 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [foldl_gcd_cons, foldl_gcd_cons, ih, Nat.gcd_mul_left]

lemma dot_smul_left {n : ℕ} (c : ℤ) (h v : Fin n → ℤ) :
    dot (fun j => c * h j) v = c * dot h v := by
  simp only [dot, Finset.mul_sum, mul_assoc]

lemma dot_sub_left {n : ℕ} (h₁ h₂ v : Fin n → ℤ) :
    dot (fun j => h₁ j - h₂ j) v = dot h₁ v - dot h₂ v := by
  simp only [dot, sub_mul, Finset.sum_sub_distrib]

lemma gcdRows_dvd {n : ℕ} {L : List (Fin n → ℤ)} {h : Fin n → ℤ} (hh : h ∈ L) (v : Fin n → ℤ) :
    (gcdRows L v : ℤ) ∣ dot h v := by
  have h1 : gcdRows L v ∣ (dot h v).natAbs :=
    foldl_gcd_dvd (List.mem_map.mpr ⟨h, hh, rfl⟩)
  have h2 : (gcdRows L v : ℤ) ∣ ((dot h v).natAbs : ℤ) := Int.natCast_dvd_natCast.mpr h1
  exact Int.dvd_natAbs.mp h2

lemma gcdRows_ofFn_dvd {n k : ℕ} (A : Fin k → Fin n → ℤ) (v : Fin n → ℤ) (i : Fin k) :
    (gcdRows (List.ofFn A) v : ℤ) ∣ dot (A i) v :=
  gcdRows_dvd (List.mem_ofFn.mpr ⟨i, rfl⟩) v

lemma gcdRows_scale {n : ℕ} (L : List (Fin n → ℤ)) (v : Fin n → ℤ) (D : ℕ) :
    gcdRows (L.map (fun r j => (D : ℤ) * r j)) v = D * gcdRows L v := by
  unfold gcdRows
  have hrew : (L.map (fun r j => (D : ℤ) * r j)).map (fun h => (dot h v).natAbs) =
      (L.map (fun r => (dot r v).natAbs)).map (D * ·) := by
    rw [List.map_map, List.map_map]
    congr 1; funext r
    simp only [Function.comp_apply, dot_smul_left, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hrew]
  exact foldl_gcd_map_mul _ D

lemma bezout_fin : ∀ (k : ℕ) (d : Fin k → ℤ),
    ∃ cs : Fin k → ℤ,
      ∑ i : Fin k, cs i * d i = (((List.ofFn (fun i => (d i).natAbs)).foldl Nat.gcd 0 : ℕ) : ℤ)
  | 0, d => ⟨Fin.elim0, by simp⟩
  | k + 1, d => by
    obtain ⟨cs_tail, htail⟩ := bezout_fin k (fun i => d i.succ)
    set g_tail := (List.ofFn (fun i : Fin k => (d i.succ).natAbs)).foldl Nat.gcd 0
    have hcons : (List.ofFn (fun i : Fin (k + 1) => (d i).natAbs)).foldl Nat.gcd 0 =
        Nat.gcd (d 0).natAbs g_tail := by
      rw [List.ofFn_succ, foldl_gcd_cons]
    have hbez : (Nat.gcd (d 0).natAbs g_tail : ℤ) =
        ((d 0).natAbs : ℤ) * Nat.gcdA (d 0).natAbs g_tail +
        (g_tail : ℤ) * Nat.gcdB (d 0).natAbs g_tail :=
      Nat.gcd_eq_gcd_ab (d 0).natAbs g_tail
    set sgn : ℤ := if 0 ≤ d 0 then 1 else -1
    have hsgn : sgn * d 0 = ((d 0).natAbs : ℤ) := by
      dsimp only [sgn]
      split_ifs with h0
      · rw [one_mul, Int.natAbs_of_nonneg h0]
      · push Not at h0
        rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (le_of_lt h0)]
    refine ⟨Fin.cons (sgn * Nat.gcdA (d 0).natAbs g_tail)
      (fun i => Nat.gcdB (d 0).natAbs g_tail * cs_tail i), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 : sgn * Nat.gcdA (d 0).natAbs g_tail * d 0 =
        ((d 0).natAbs : ℤ) * Nat.gcdA (d 0).natAbs g_tail := by
      calc sgn * Nat.gcdA (d 0).natAbs g_tail * d 0
          = (sgn * d 0) * Nat.gcdA (d 0).natAbs g_tail := by ring
        _ = ((d 0).natAbs : ℤ) * Nat.gcdA (d 0).natAbs g_tail := by rw [hsgn]
    have h2 : ∑ i : Fin k, Nat.gcdB (d 0).natAbs g_tail * cs_tail i * d i.succ =
        (g_tail : ℤ) * Nat.gcdB (d 0).natAbs g_tail := by
      calc ∑ i : Fin k, Nat.gcdB (d 0).natAbs g_tail * cs_tail i * d i.succ
          = Nat.gcdB (d 0).natAbs g_tail * ∑ i : Fin k, cs_tail i * d i.succ := by
            rw [Finset.mul_sum]; congr 1; ext i; ring
        _ = Nat.gcdB (d 0).natAbs g_tail * (g_tail : ℤ) := by rw [htail]
        _ = (g_tail : ℤ) * Nat.gcdB (d 0).natAbs g_tail := by ring
    rw [h1, h2, ← hbez, hcons]

lemma gcdRows_bezout {n k : ℕ} (A : Fin k → Fin n → ℤ) (v : Fin n → ℤ) :
    ∃ cs : Fin k → ℤ,
      ∑ i : Fin k, cs i * dot (A i) v = (gcdRows (List.ofFn A) v : ℤ) := by
  obtain ⟨cs, hcs⟩ := bezout_fin k (fun i => dot (A i) v)
  refine ⟨cs, ?_⟩
  rw [hcs]
  unfold gcdRows
  rw [List.map_ofFn]
  rfl

end GcdLemmas

section FractHelpers

lemma fract_eq_iff {x r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Int.fract x = r ↔ ∃ m : ℤ, x = (m : ℝ) + r := by
  constructor
  · intro h
    refine ⟨⌊x⌋, ?_⟩
    have := Int.floor_add_fract x
    linarith
  · rintro ⟨m, rfl⟩
    rw [Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hr0, hr1⟩]

lemma sum_row_trajectory {n : ℕ} (h v : Fin n → ℤ) (t : ℝ) :
    ∑ j : Fin n, (h j : ℝ) * ((v j : ℝ) * t) = (dot h v : ℝ) * t := by
  unfold dot
  push_cast
  rw [Finset.sum_mul]
  congr 1
  ext j
  ring

lemma meetEq_trajectory_iff {n D k : ℕ} (A : Fin k → Fin n → ℤ) (b : Fin k → Fin D)
    (v : Fin n → ℤ) (t : ℝ) :
    meetEq k A b (fun j => (v j : ℝ) * t) ↔
      ∀ i : Fin k, Int.fract ((dot (A i) v : ℝ) * t) = ((b i).val : ℝ) / (D : ℝ) := by
  unfold meetEq
  constructor <;> intro h i <;> simpa only [sum_row_trajectory] using h i

lemma fin_div_mem_Ico {D : ℕ} (hD : 0 < D) (b : Fin D) :
    0 ≤ (b.val : ℝ) / (D : ℝ) ∧ (b.val : ℝ) / (D : ℝ) < 1 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos), ?_⟩
  rw [div_lt_one hDpos]
  exact Nat.cast_lt.mpr b.isLt

lemma fract_eq_of_int_sub {x y : ℝ} (h : Int.fract x = Int.fract y) :
    ∃ m : ℤ, x - y = (m : ℝ) := by
  refine ⟨⌊x⌋ - ⌊y⌋, ?_⟩
  have hx := Int.floor_add_fract x
  have hy := Int.floor_add_fract y
  push_cast
  linarith

end FractHelpers

section Part1

lemma phase_unique_of_dvd {n D k : ℕ}
    (A : Fin k → Fin n → ℤ) (b : Fin k → Fin D) (v h : Fin n → ℤ)
    (hg : 0 < gcdRows (List.ofFn A) v)
    (z₁ z₂ : Fin D)
    (h1 : ∀ i : Fin k, (D : ℤ) * (gcdRows (List.ofFn A) v : ℤ) ∣
      (z₁.val : ℤ) * dot (A i) v - ((b i).val : ℤ) * dot h v)
    (h2 : ∀ i : Fin k, (D : ℤ) * (gcdRows (List.ofFn A) v : ℤ) ∣
      (z₂.val : ℤ) * dot (A i) v - ((b i).val : ℤ) * dot h v) :
    z₁ = z₂ := by
  set g := gcdRows (List.ofFn A) v
  obtain ⟨cs, hcs⟩ := gcdRows_bezout A v
  have hsub : ∀ i : Fin k, (D : ℤ) * (g : ℤ) ∣ ((z₁.val : ℤ) - (z₂.val : ℤ)) * dot (A i) v := by
    intro i
    have hd := dvd_sub (h1 i) (h2 i)
    convert hd using 1
    ring
  have hsum : (D : ℤ) * (g : ℤ) ∣ ∑ i : Fin k, cs i * (((z₁.val : ℤ) - (z₂.val : ℤ)) * dot (A i) v) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hsub i) (cs i)
  have hrew : ∑ i : Fin k, cs i * (((z₁.val : ℤ) - (z₂.val : ℤ)) * dot (A i) v) =
      ((z₁.val : ℤ) - (z₂.val : ℤ)) * (g : ℤ) := by
    calc ∑ i : Fin k, cs i * (((z₁.val : ℤ) - (z₂.val : ℤ)) * dot (A i) v)
        = ((z₁.val : ℤ) - (z₂.val : ℤ)) * ∑ i : Fin k, cs i * dot (A i) v := by
          rw [Finset.mul_sum]; congr 1; ext i; ring
      _ = ((z₁.val : ℤ) - (z₂.val : ℤ)) * (g : ℤ) := by rw [hcs]
  rw [hrew] at hsum
  have hgne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt hg)
  have hDdvd : (D : ℤ) ∣ (z₁.val : ℤ) - (z₂.val : ℤ) := by
    rcases hsum with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have : ((z₁.val : ℤ) - (z₂.val : ℤ) - (D : ℤ) * q) * (g : ℤ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | hg0
    · linarith
    · exact absurd hg0 hgne
  have hlt1 : (z₁.val : ℤ) < (D : ℤ) := Int.ofNat_lt.mpr z₁.isLt
  have hlt2 : (z₂.val : ℤ) < (D : ℤ) := Int.ofNat_lt.mpr z₂.isLt
  rcases hDdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : q ≤ -1 := by omega
      have : (D : ℤ) * q ≤ -(D : ℤ) := by nlinarith
      linarith
    · have hge : 1 ≤ q := by omega
      have : (D : ℤ) ≤ (D : ℤ) * q := by nlinarith
      linarith
  have heq : z₁.val = z₂.val := by
    have : (z₁.val : ℤ) = (z₂.val : ℤ) := by rw [hq0, mul_zero] at hq; linarith
    exact_mod_cast this
  exact Fin.ext heq

lemma part1_main {n D k : ℕ} (hD : 0 < D)
    (A : Fin k → Fin n → ℤ) (b : Fin k → Fin D) (v : Fin n → ℤ)
    (hg : 0 < gcdRows (List.ofFn A) v) :
    let g := gcdRows (List.ofFn A) v
    let trajectory : ℝ → Fin n → ℝ := fun t j => (v j : ℝ) * t
    let test : Prop := compatTest A b v
    ((∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ meetEq k A b (trajectory t)) ↔ test) ∧
    (test → ∃! c : Fin D, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (meetEq k A b (trajectory t) ↔ ∃ j : Fin g,
        t = (((c.val : ℝ) / (D : ℝ)) + (j.val : ℝ)) / (g : ℝ))) ∧
    (test → ∀ h : Fin n → ℤ, (g : ℤ) ∣ dot h v → ∃! z : Fin D,
      (∀ i : Fin k, (D : ℤ) * (g : ℤ) ∣
        (z.val : ℤ) * dot (A i) v - ((b i).val : ℤ) * dot h v) ∧
      (∀ t : ℝ, meetEq k A b (trajectory t) →
        Int.fract ((dot h v : ℝ) * t) = (z.val : ℝ) / (D : ℝ))) := by
  intro g trajectory test
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hgneZ : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt hg)
  have hDneZ : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt hD)
  -- Quotients q i = dot (A i) v / g
  have hdvd : ∀ i : Fin k, (g : ℤ) ∣ dot (A i) v := gcdRows_ofFn_dvd A v
  let q : Fin k → ℤ := fun i => dot (A i) v / (g : ℤ)
  have hq_mul : ∀ i : Fin k, (g : ℤ) * q i = dot (A i) v := fun i =>
    Int.mul_ediv_cancel' (hdvd i)
  obtain ⟨cs, hcs⟩ := gcdRows_bezout A v
  have hcs_q : ∑ i : Fin k, cs i * q i = 1 := by
    have hmul : (g : ℤ) * ∑ i : Fin k, cs i * q i = (g : ℤ) * 1 := by
      calc (g : ℤ) * ∑ i : Fin k, cs i * q i
          = ∑ i : Fin k, cs i * ((g : ℤ) * q i) := by
            rw [Finset.mul_sum]; congr 1; ext i; ring
        _ = ∑ i : Fin k, cs i * dot (A i) v := by
            congr 1; ext i; rw [hq_mul i]
        _ = (g : ℤ) * 1 := by rw [hcs, mul_one]
    exact mul_left_cancel₀ hgneZ hmul
  -- Candidate c : Fin D
  set S_b : ℤ := ∑ i : Fin k, cs i * ((b i).val : ℤ)
  have hmod_nonneg : 0 ≤ S_b % (D : ℤ) := Int.emod_nonneg S_b hDneZ
  have hmod_lt : S_b % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos S_b (Int.natCast_pos.mpr hD)
  let c : Fin D := ⟨(S_b % (D : ℤ)).toNat, by omega⟩
  have hc_cast : (c.val : ℤ) = S_b % (D : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hc_mod : (D : ℤ) ∣ S_b - (c.val : ℤ) := by
    refine ⟨S_b / (D : ℤ), ?_⟩
    rw [hc_cast]
    have := Int.mul_ediv_add_emod S_b (D : ℤ)
    linarith
  -- Key consequence of test: D ∣ c * q j - b j
  have htest_q : test → ∀ i j : Fin k,
      (D : ℤ) ∣ ((b i).val : ℤ) * q j - ((b j).val : ℤ) * q i := by
    intro htest i j
    rcases htest i j with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : ((b i).val : ℤ) * dot (A j) v - ((b j).val : ℤ) * dot (A i) v =
        (((b i).val : ℤ) * q j - ((b j).val : ℤ) * q i) * (g : ℤ) := by
      rw [← hq_mul j, ← hq_mul i]; ring
    have h2 : ((((b i).val : ℤ) * q j - ((b j).val : ℤ) * q i) - (D : ℤ) * m) * (g : ℤ) = 0 := by
      linarith
    rcases mul_eq_zero.mp h2 with h0 | hg0
    · linarith
    · exact absurd hg0 hgneZ
  have htest_c : test → ∀ j : Fin k, (D : ℤ) ∣ (c.val : ℤ) * q j - ((b j).val : ℤ) := by
    intro htest j
    have h1 : (D : ℤ) ∣ ∑ i : Fin k, cs i * (((b i).val : ℤ) * q j - ((b j).val : ℤ) * q i) :=
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (htest_q htest i j) (cs i)
    have h2 : ∑ i : Fin k, cs i * (((b i).val : ℤ) * q j - ((b j).val : ℤ) * q i) =
        S_b * q j - ((b j).val : ℤ) := by
      calc ∑ i : Fin k, cs i * (((b i).val : ℤ) * q j - ((b j).val : ℤ) * q i)
          = (∑ i : Fin k, cs i * ((b i).val : ℤ)) * q j -
            ((b j).val : ℤ) * (∑ i : Fin k, cs i * q i) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            congr 1; ext i; ring
        _ = S_b * q j - ((b j).val : ℤ) := by rw [hcs_q, mul_one]
    rw [h2] at h1
    have h3 : (D : ℤ) ∣ (S_b - (c.val : ℤ)) * q j := dvd_mul_of_dvd_left hc_mod (q j)
    have h4 := dvd_sub h1 h3
    convert h4 using 1
    ring
  -- Helper: from meetEq at any t : ℝ, (g : ℝ) * t = M + c / D for some M : ℤ
  have hmeet_to_coset : ∀ t : ℝ, meetEq k A b (trajectory t) →
      ∃ M : ℤ, (g : ℝ) * t = (M : ℝ) + (c.val : ℝ) / (D : ℝ) := by
    intro t ht
    rw [meetEq_trajectory_iff] at ht
    have hm : ∀ i : Fin k, ∃ m : ℤ, (dot (A i) v : ℝ) * t = (m : ℝ) + ((b i).val : ℝ) / (D : ℝ) := by
      intro i
      exact (fract_eq_iff (fin_div_mem_Ico hD (b i)).1 (fin_div_mem_Ico hD (b i)).2).mp (ht i)
    choose m hm using hm
    rcases hc_mod with ⟨Q, hQ⟩
    refine ⟨(∑ i : Fin k, cs i * m i) + Q, ?_⟩
    have hsum : (g : ℝ) * t = ∑ i : Fin k, (cs i : ℝ) * ((dot (A i) v : ℝ) * t) := by
      have : (g : ℝ) = ∑ i : Fin k, (cs i : ℝ) * (dot (A i) v : ℝ) := by
        exact_mod_cast hcs.symm
      rw [this, Finset.sum_mul]
      congr 1; ext i; ring
    rw [hsum]
    have hrew : ∑ i : Fin k, (cs i : ℝ) * ((dot (A i) v : ℝ) * t) =
        (∑ i : Fin k, (cs i : ℝ) * (m i : ℝ)) + (S_b : ℝ) / (D : ℝ) := by
      have hSb : (S_b : ℝ) = ∑ i : Fin k, (cs i : ℝ) * ((b i).val : ℝ) := by
        exact_mod_cast rfl
      rw [hSb, Finset.sum_div, ← Finset.sum_add_distrib]
      congr 1; ext i
      rw [hm i]; ring
    rw [hrew]
    have hQ' : (S_b : ℝ) = (c.val : ℝ) + (D : ℝ) * (Q : ℝ) := by
      have : S_b = (c.val : ℤ) + (D : ℤ) * Q := by linarith
      exact_mod_cast this
    rw [hQ']
    push_cast
    field_simp [ne_of_gt hDpos]
    ring
  -- Helper: from t = (c / D + j) / g (for any integer j : ℤ) and test, meetEq holds
  have hcoset_to_meet : test → ∀ j : ℤ,
      meetEq k A b (trajectory ((((c.val : ℝ) / (D : ℝ)) + (j : ℝ)) / (g : ℝ))) := by
    intro htest j
    rw [meetEq_trajectory_iff]
    intro i
    rcases htest_c htest i with ⟨m, hm⟩
    rw [fract_eq_iff (fin_div_mem_Ico hD (b i)).1 (fin_div_mem_Ico hD (b i)).2]
    refine ⟨m + q i * j, ?_⟩
    have hdot : (dot (A i) v : ℝ) = (g : ℝ) * (q i : ℝ) := by
      exact_mod_cast (hq_mul i).symm
    have hcm : (c.val : ℝ) * (q i : ℝ) = (D : ℝ) * (m : ℝ) + ((b i).val : ℝ) := by
      have : (c.val : ℤ) * q i = (D : ℤ) * m + ((b i).val : ℤ) := by linarith
      exact_mod_cast this
    rw [hdot]
    push_cast
    field_simp [ne_of_gt hDpos, ne_of_gt hgpos]
    nlinarith
  -- Now prove all 3 conjuncts!
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: (∃ t ∈ [0, 1), meetEq) ↔ test
    constructor
    · rintro ⟨t, _, _, ht⟩
      rw [meetEq_trajectory_iff] at ht
      have hm : ∀ i : Fin k, ∃ m : ℤ,
          (dot (A i) v : ℝ) * t = (m : ℝ) + ((b i).val : ℝ) / (D : ℝ) := fun i =>
        (fract_eq_iff (fin_div_mem_Ico hD (b i)).1 (fin_div_mem_Ico hD (b i)).2).mp (ht i)
      choose m hm using hm
      intro i j
      refine ⟨m j * q i - m i * q j, ?_⟩
      have hreal : ((((b i).val : ℤ) * dot (A j) v - ((b j).val : ℤ) * dot (A i) v : ℤ) : ℝ) =
          ((((D : ℤ) * (g : ℤ)) * (m j * q i - m i * q j) : ℤ) : ℝ) := by
        have hi : ((b i).val : ℝ) = (D : ℝ) * ((dot (A i) v : ℝ) * t - (m i : ℝ)) := by
          have := hm i
          field_simp [ne_of_gt hDpos] at this ⊢
          linarith
        have hj : ((b j).val : ℝ) = (D : ℝ) * ((dot (A j) v : ℝ) * t - (m j : ℝ)) := by
          have := hm j
          field_simp [ne_of_gt hDpos] at this ⊢
          linarith
        have hqi : (dot (A i) v : ℝ) = (g : ℝ) * (q i : ℝ) := by exact_mod_cast (hq_mul i).symm
        have hqj : (dot (A j) v : ℝ) = (g : ℝ) * (q j : ℝ) := by exact_mod_cast (hq_mul j).symm
        push_cast
        rw [hi, hj, hqi, hqj]
        ring
      exact_mod_cast hreal
    · intro htest
      refine ⟨((c.val : ℝ) / (D : ℝ)) / (g : ℝ), ?_, ?_, ?_⟩
      · exact div_nonneg (fin_div_mem_Ico hD c).1 (le_of_lt hgpos)
      · have h1 : (c.val : ℝ) / (D : ℝ) < 1 := (fin_div_mem_Ico hD c).2
        have h2 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
        rw [div_lt_one hgpos]
        linarith
      · have := hcoset_to_meet htest 0
        simpa using this
  · -- Conjunct 2: unique time coset c : Fin D
    intro htest
    refine ⟨c, ?_, ?_⟩
    · intro t ht0 ht1
      constructor
      · intro hmeet
        obtain ⟨M, hM⟩ := hmeet_to_coset t hmeet
        have hc01 := fin_div_mem_Ico hD c
        have hM_nonneg : (0 : ℤ) ≤ M := by
          have : (-1 : ℝ) < (M : ℝ) := by nlinarith
          have : (-1 : ℤ) < M := by exact_mod_cast this
          omega
        have hM_lt : M < (g : ℤ) := by
          have : (M : ℝ) < (g : ℝ) := by nlinarith
          exact_mod_cast this
        refine ⟨⟨M.toNat, by omega⟩, ?_⟩
        have hMcast : ((M.toNat : ℕ) : ℝ) = (M : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hM_nonneg
        rw [hMcast]
        rw [eq_div_iff (ne_of_gt hgpos)]
        linarith
      · rintro ⟨j, rfl⟩
        exact_mod_cast hcoset_to_meet htest (j.val : ℤ)
    · intro c' hc'
      set t0 : ℝ := ((c'.val : ℝ) / (D : ℝ)) / (g : ℝ)
      have ht0_nonneg : 0 ≤ t0 := div_nonneg (fin_div_mem_Ico hD c').1 (le_of_lt hgpos)
      have ht0_lt : t0 < 1 := by
        have h1 : (c'.val : ℝ) / (D : ℝ) < 1 := (fin_div_mem_Ico hD c').2
        have h2 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
        rw [div_lt_one hgpos]
        linarith
      have hmeet0 : meetEq k A b (trajectory t0) := by
        rw [hc' t0 ht0_nonneg ht0_lt]
        exact ⟨⟨0, hg⟩, by simp [t0]⟩
      obtain ⟨M, hM⟩ := hmeet_to_coset t0 hmeet0
      have hgt0 : (g : ℝ) * t0 = (c'.val : ℝ) / (D : ℝ) := by
        dsimp only [t0]
        field_simp [ne_of_gt hgpos]
      have hdiff : ((c'.val : ℝ) - (c.val : ℝ)) / (D : ℝ) = (M : ℝ) := by
        rw [sub_div]
        linarith
      have hM0 : M = 0 := by
        have hc01 := fin_div_mem_Ico hD c
        have hc'01 := fin_div_mem_Ico hD c'
        have hlt1 : (M : ℝ) < 1 := by linarith
        have hgt1 : (-1 : ℝ) < (M : ℝ) := by linarith
        have hlt1Z : M < 1 := by exact_mod_cast hlt1
        have hgt1Z : -1 < M := by exact_mod_cast hgt1
        omega
      have hce : (c'.val : ℝ) = (c.val : ℝ) := by
        rw [hM0] at hdiff
        simp only [Int.cast_zero] at hdiff
        have := (div_eq_zero_iff.mp hdiff).resolve_right (ne_of_gt hDpos)
        linarith
      exact Fin.ext (by exact_mod_cast hce)
  · -- Conjunct 3: unique phase extension z : Fin D
    intro htest h hdvd_h
    rcases hdvd_h with ⟨r, hr⟩
    set rc : ℤ := r * (c.val : ℤ)
    have hrmod_nonneg : 0 ≤ rc % (D : ℤ) := Int.emod_nonneg rc hDneZ
    have hrmod_lt : rc % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos rc (Int.natCast_pos.mpr hD)
    let z : Fin D := ⟨(rc % (D : ℤ)).toNat, by omega⟩
    have hz_cast : (z.val : ℤ) = rc % (D : ℤ) := Int.toNat_of_nonneg hrmod_nonneg
    have hz_mod : (D : ℤ) ∣ rc - (z.val : ℤ) := by
      refine ⟨rc / (D : ℤ), ?_⟩
      rw [hz_cast]
      have := Int.mul_ediv_add_emod rc (D : ℤ)
      linarith
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · intro i
      have h1 : (D : ℤ) ∣ ((z.val : ℤ) - rc) * q i := by
        have := dvd_neg.mpr hz_mod
        have hneg : -(rc - (z.val : ℤ)) = (z.val : ℤ) - rc := by ring
        rw [hneg] at this
        exact dvd_mul_of_dvd_left this (q i)
      have h2 : (D : ℤ) ∣ r * ((c.val : ℤ) * q i - ((b i).val : ℤ)) :=
        dvd_mul_of_dvd_right (htest_c htest i) r
      have h3 : (D : ℤ) ∣ (z.val : ℤ) * q i - ((b i).val : ℤ) * r := by
        have := dvd_add h1 h2
        convert this using 1
        dsimp only [rc]; ring
      rcases h3 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [hr, ← hq_mul i]
      calc (z.val : ℤ) * ((g : ℤ) * q i) - ((b i).val : ℤ) * ((g : ℤ) * r)
          = (g : ℤ) * ((z.val : ℤ) * q i - ((b i).val : ℤ) * r) := by ring
        _ = (g : ℤ) * ((D : ℤ) * m) := by rw [hm]
        _ = (D : ℤ) * (g : ℤ) * m := by ring
    · intro t hmeet
      obtain ⟨M, hM⟩ := hmeet_to_coset t hmeet
      rcases hz_mod with ⟨Q, hQ⟩
      rw [fract_eq_iff (fin_div_mem_Ico hD z).1 (fin_div_mem_Ico hD z).2]
      refine ⟨r * M + Q, ?_⟩
      have hr' : (dot h v : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hr
      have hQ' : (r : ℝ) * (c.val : ℝ) = (z.val : ℝ) + (D : ℝ) * (Q : ℝ) := by
        have : r * (c.val : ℤ) = (z.val : ℤ) + (D : ℤ) * Q := by
          dsimp only [rc] at hQ; linarith
        exact_mod_cast this
      rw [hr']
      push_cast
      calc (g : ℝ) * (r : ℝ) * t
          = (r : ℝ) * ((g : ℝ) * t) := by ring
        _ = (r : ℝ) * ((M : ℝ) + (c.val : ℝ) / (D : ℝ)) := by rw [hM]
        _ = (r : ℝ) * (M : ℝ) + ((r : ℝ) * (c.val : ℝ)) / (D : ℝ) := by ring
        _ = (r : ℝ) * (M : ℝ) + ((z.val : ℝ) + (D : ℝ) * (Q : ℝ)) / (D : ℝ) := by rw [hQ']
        _ = (r : ℝ) * (M : ℝ) + (Q : ℝ) + (z.val : ℝ) / (D : ℝ) := by
          field_simp [ne_of_gt hDpos]; ring
    · rintro z' ⟨hz'_dvd, _⟩
      exact phase_unique_of_dvd A b v h hg z' z hz'_dvd (by
        intro i
        have h1 : (D : ℤ) ∣ ((z.val : ℤ) - rc) * q i := by
          have := dvd_neg.mpr hz_mod
          have hneg : -(rc - (z.val : ℤ)) = (z.val : ℤ) - rc := by ring
          rw [hneg] at this
          exact dvd_mul_of_dvd_left this (q i)
        have h2 : (D : ℤ) ∣ r * ((c.val : ℤ) * q i - ((b i).val : ℤ)) :=
          dvd_mul_of_dvd_right (htest_c htest i) r
        have h3 : (D : ℤ) ∣ (z.val : ℤ) * q i - ((b i).val : ℤ) * r := by
          have := dvd_add h1 h2
          convert this using 1
          dsimp only [rc]; ring
        rcases h3 with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [hr, ← hq_mul i]
        calc (z.val : ℤ) * ((g : ℤ) * q i) - ((b i).val : ℤ) * ((g : ℤ) * r)
            = (g : ℤ) * ((z.val : ℤ) * q i - ((b i).val : ℤ) * r) := by ring
          _ = (g : ℤ) * ((D : ℤ) * m) := by rw [hm]
          _ = (D : ℤ) * (g : ℤ) * m := by ring)

end Part1

section CosineKernel

lemma cos_power_expand (u : ℝ) (M : ℕ) :
    ((((1 + Real.cos (2 * Real.pi * u)) / 2) ^ M : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (2 * M + 1),
        (((Nat.choose (2 * M) r : ℝ) / (4 : ℝ) ^ M : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (((r : ℤ) - (M : ℤ) : ℤ) : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
  have hcos2 : (1 + Real.cos (2 * Real.pi * u)) / 2 = (Real.cos (Real.pi * u)) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi * u)
    have hmul : 2 * (Real.pi * u) = 2 * Real.pi * u := by ring
    rw [hmul] at h
    linarith
  rw [hcos2, ← pow_mul]
  push_cast
  rw [Complex.cos]
  set α : ℂ := ((Real.pi : ℂ) * (u : ℂ)) * Complex.I
  rw [div_pow, add_pow, Finset.sum_div]
  have h2pow : (2 : ℂ) ^ (2 * M) = ((4 : ℝ) ^ M : ℂ) := by
    rw [pow_mul]
    norm_num
  rw [h2pow]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hexp : Complex.exp α ^ r * Complex.exp (-α) ^ (2 * M - r) =
      Complex.exp (((2 * Real.pi * (((r : ℤ) - (M : ℤ) : ℤ) : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hsub : ((2 * M - r : ℕ) : ℂ) = 2 * (M : ℂ) - (r : ℂ) := by
      rw [Nat.cast_sub hrle]; push_cast; ring
    dsimp only [α]
    rw [hsub]
    push_cast
    ring
  have hneg : -(↑Real.pi * ↑u) * Complex.I = -α := by dsimp only [α]; ring
  rw [hneg, hexp]
  push_cast
  ring

def kernelBox {n : ℕ} (Open : Finset (Fin n)) (M : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun j => if j ∈ Open then Finset.range (2 * M + 1) else {0})

noncomputable def kernelWeight {n : ℕ} (Open : Finset (Fin n)) (M : ℕ) (f : Fin n → ℕ) : ℝ :=
  ∏ j : Fin n, if j ∈ Open then (Nat.choose (2 * M) (f j) : ℝ) / (4 : ℝ) ^ M else 1

def kernelFreq {n : ℕ} (Open : Finset (Fin n)) (M : ℕ) (f : Fin n → ℕ) : Fin n → ℤ :=
  fun j => if j ∈ Open then (f j : ℤ) - (M : ℤ) else 0

noncomputable def kernelVal {n : ℕ} (Open : Finset (Fin n)) (x : Fin n → ℝ) (M : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, if j ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j - x j))) / 2) ^ M else 1

lemma kernelVal_eq_sum {n : ℕ} (Open : Finset (Fin n)) (x : Fin n → ℝ) (M : ℕ) (y : Fin n → ℝ) :
    kernelVal Open x M y =
      ∑ f ∈ kernelBox Open M, kernelWeight Open M f *
        Real.cos (2 * Real.pi * ∑ j : Fin n, (kernelFreq Open M f j : ℝ) * (y j - x j)) := by
  let R : Fin n → Finset ℕ := fun j => if j ∈ Open then Finset.range (2 * M + 1) else {0}
  let term : (j : Fin n) → ℕ → ℂ := fun j r =>
    ((if j ∈ Open then (Nat.choose (2 * M) r : ℝ) / (4 : ℝ) ^ M else 1 : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * ((if j ∈ Open then (r : ℤ) - (M : ℤ) else 0 : ℤ) : ℝ) * (y j - x j) : ℝ) : ℂ) * Complex.I)
  have hfactor : ∀ j : Fin n,
      ((if j ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j - x j))) / 2) ^ M else 1 : ℝ) : ℂ) =
        ∑ r ∈ R j, term j r := by
    intro j
    by_cases hj : j ∈ Open
    · simp only [hj, ↓reduceIte, R, term]
      exact cos_power_expand (y j - x j) M
    · simp [hj, R, term]
  have hC : ((kernelVal Open x M y : ℝ) : ℂ) =
      ∑ f ∈ kernelBox Open M, ((kernelWeight Open M f : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ∑ j : Fin n, (kernelFreq Open M f j : ℝ) * (y j - x j) : ℝ) : ℂ) * Complex.I) := by
    unfold kernelVal
    rw [Complex.ofReal_prod]
    calc (∏ j : Fin n, ((if j ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j - x j))) / 2) ^ M else 1 : ℝ) : ℂ))
        = ∏ j : Fin n, ∑ r ∈ R j, term j r := Finset.prod_congr rfl fun j _ => hfactor j
      _ = ∑ f ∈ Fintype.piFinset R, ∏ j : Fin n, term j (f j) := Finset.prod_univ_sum R term
      _ = ∑ f ∈ kernelBox Open M, ((kernelWeight Open M f : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ∑ j : Fin n, (kernelFreq Open M f j : ℝ) * (y j - x j) : ℝ) : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          dsimp only [term]
          rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
          congr 1
          · unfold kernelWeight; rw [Complex.ofReal_prod]
          · congr 1
            rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold kernelFreq
            push_cast
            ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma kernelWeight_nonneg {n : ℕ} (Open : Finset (Fin n)) (M : ℕ) (f : Fin n → ℕ) :
    0 ≤ kernelWeight Open M f := by
  unfold kernelWeight
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs
  · positivity
  · norm_num

def centerFun {n : ℕ} (Open : Finset (Fin n)) (M : ℕ) : Fin n → ℕ :=
  fun j => if j ∈ Open then M else 0

lemma centerFun_mem {n : ℕ} (Open : Finset (Fin n)) (M : ℕ) :
    centerFun Open M ∈ kernelBox Open M := by
  unfold kernelBox centerFun
  rw [Fintype.mem_piFinset]
  intro j
  split_ifs
  · exact Finset.mem_range.mpr (by omega)
  · simp

lemma kernelFreq_centerFun {n : ℕ} (Open : Finset (Fin n)) (M : ℕ) :
    kernelFreq Open M (centerFun Open M) = 0 := by
  ext j
  unfold kernelFreq centerFun
  split_ifs <;> simp

lemma choose_middle_div_four_pow (M : ℕ) :
    (1 : ℝ) / (2 * (M : ℝ) + 1) ≤ (Nat.choose (2 * M) M : ℝ) / (4 : ℝ) ^ M := by
  have hsum : ∑ r ∈ Finset.range (2 * M + 1), Nat.choose (2 * M) r = 4 ^ M := by
    have h1 := Nat.sum_range_choose (2 * M)
    have h2 : 2 ^ (2 * M) = 4 ^ M := by rw [pow_mul]; norm_num
    omega
  have hle : 4 ^ M ≤ (2 * M + 1) * Nat.choose (2 * M) M := by
    rw [← hsum]
    calc ∑ r ∈ Finset.range (2 * M + 1), Nat.choose (2 * M) r
        ≤ ∑ _r ∈ Finset.range (2 * M + 1), Nat.choose (2 * M) M := by
          refine Finset.sum_le_sum fun r _ => ?_
          simpa using Nat.choose_le_middle r (2 * M)
      _ = (2 * M + 1) * Nat.choose (2 * M) M := by simp
  have hleR : ((4 : ℝ) ^ M) ≤ (2 * (M : ℝ) + 1) * (Nat.choose (2 * M) M : ℝ) := by
    exact_mod_cast hle
  have hpos1 : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2]
  linarith

lemma kernelWeight_center_ge {n : ℕ} (Open : Finset (Fin n)) (M : ℕ) :
    ((1 : ℝ) / (2 * (M : ℝ) + 1)) ^ n ≤ kernelWeight Open M (centerFun Open M) := by
  have hconst : ((1 : ℝ) / (2 * (M : ℝ) + 1)) ^ n =
      ∏ _j : Fin n, ((1 : ℝ) / (2 * (M : ℝ) + 1)) := by
    simp
  rw [hconst]
  unfold kernelWeight centerFun
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => ?_)
  split_ifs with hj
  · exact choose_middle_div_four_pow M
  · have : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
    rw [div_le_one this]
    linarith

lemma cos_le_cos_of_abs_in_Ioo {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (h1 : ε < |δ|) (h2 : |δ| < 1 - ε) :
    Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * ε) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : Real.cos (2 * Real.pi * δ) = Real.cos (2 * Real.pi * |δ|) := by
    have : |2 * Real.pi * δ| = 2 * Real.pi * |δ| := by
      rw [abs_mul, abs_of_pos (by linarith)]
    rw [← this, Real.cos_abs]
  rw [habs]
  by_cases hhalf : |δ| ≤ 1 / 2
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  · push Not at hhalf
    have hsym : Real.cos (2 * Real.pi * |δ|) = Real.cos (2 * Real.pi * (1 - |δ|)) := by
      have h : 2 * Real.pi - 2 * Real.pi * |δ| = 2 * Real.pi * (1 - |δ|) := by ring
      rw [← h, Real.cos_two_pi_sub]
    rw [hsym]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)

lemma kernelVal_le_of_not_open {n a D : ℕ} (Open : Finset (Fin n))
    (x : Fin n → ℝ) (M : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hx : ∀ j ∈ Open, (a : ℝ) / (D : ℝ) < x j - ε ∧ x j + ε < 1 - (a : ℝ) / (D : ℝ))
    (y : Fin n → ℝ)
    (hfail : ∃ j ∈ Open, ¬ ((a : ℝ) / (D : ℝ) < Int.fract (y j) ∧
      Int.fract (y j) < 1 - (a : ℝ) / (D : ℝ))) :
    kernelVal Open x M y ≤ ((1 + Real.cos (2 * Real.pi * ε)) / 2) ^ M := by
  rcases hfail with ⟨j₀, hj₀, hnot⟩
  have hbase_bounds : ∀ u : ℝ, 0 ≤ (1 + Real.cos (2 * Real.pi * u)) / 2 ∧
      (1 + Real.cos (2 * Real.pi * u)) / 2 ≤ 1 := fun u =>
    ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * u)],
     by linarith [Real.cos_le_one (2 * Real.pi * u)]⟩
  have hfac_bounds : ∀ j : Fin n,
      0 ≤ (if j ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j - x j))) / 2) ^ M else 1) ∧
      (if j ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j - x j))) / 2) ^ M else 1) ≤ 1 := by
    intro j
    split_ifs
    · exact ⟨pow_nonneg (hbase_bounds _).1 M, pow_le_one₀ (hbase_bounds _).1 (hbase_bounds _).2⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hj₀_cos : Real.cos (2 * Real.pi * (y j₀ - x j₀)) ≤ Real.cos (2 * Real.pi * ε) := by
    set r := Int.fract (y j₀)
    have hr0 : 0 ≤ r := Int.fract_nonneg (y j₀)
    have hr1 : r < 1 := Int.fract_lt_one (y j₀)
    have hper : Real.cos (2 * Real.pi * (y j₀ - x j₀)) = Real.cos (2 * Real.pi * (r - x j₀)) := by
      have hfl : (⌊y j₀⌋ : ℝ) + r = y j₀ := Int.floor_add_fract (y j₀)
      have harg : 2 * Real.pi * (y j₀ - x j₀) =
          2 * Real.pi * (r - x j₀) + (⌊y j₀⌋ : ℤ) * (2 * Real.pi) := by
        calc 2 * Real.pi * (y j₀ - x j₀)
            = 2 * Real.pi * (((⌊y j₀⌋ : ℝ) + r) - x j₀) := by rw [hfl]
          _ = 2 * Real.pi * (r - x j₀) + (⌊y j₀⌋ : ℤ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    rw [hper]
    have hx0 := hx j₀ hj₀
    have haD_nonneg : (0 : ℝ) ≤ (a : ℝ) / (D : ℝ) := by positivity
    have hδ : ε < |r - x j₀| ∧ |r - x j₀| < 1 - ε := by
      by_cases hlt : (a : ℝ) / (D : ℝ) < r
      · have hge : 1 - (a : ℝ) / (D : ℝ) ≤ r := by
          by_contra hc; push Not at hc; exact hnot ⟨hlt, hc⟩
        have hpos : 0 < r - x j₀ := by linarith
        rw [abs_of_pos hpos]
        exact ⟨by linarith, by linarith⟩
      · push Not at hlt
        have hneg : r - x j₀ < 0 := by linarith
        rw [abs_of_neg hneg]
        exact ⟨by linarith, by linarith⟩
    exact cos_le_cos_of_abs_in_Ioo hε0 hε1 hδ.1 hδ.2
  have hj₀_fac : ((1 + Real.cos (2 * Real.pi * (y j₀ - x j₀))) / 2) ^ M ≤
      ((1 + Real.cos (2 * Real.pi * ε)) / 2) ^ M := by
    exact pow_le_pow_left₀ (hbase_bounds _).1 (by linarith) M
  unfold kernelVal
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hrest : ∏ j ∈ Finset.univ.erase j₀,
      (if j ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j - x j))) / 2) ^ M else 1) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (hfac_bounds j).1) (fun j _ => (hfac_bounds j).2)
  have hfirst_nonneg : 0 ≤ (if j₀ ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j₀ - x j₀))) / 2) ^ M else 1) :=
    (hfac_bounds j₀).1
  calc (if j₀ ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j₀ - x j₀))) / 2) ^ M else 1) *
        ∏ j ∈ Finset.univ.erase j₀,
          (if j ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j - x j))) / 2) ^ M else 1)
      ≤ (if j₀ ∈ Open then ((1 + Real.cos (2 * Real.pi * (y j₀ - x j₀))) / 2) ^ M else 1) * 1 :=
        mul_le_mul_of_nonneg_left hrest hfirst_nonneg
    _ = ((1 + Real.cos (2 * Real.pi * (y j₀ - x j₀))) / 2) ^ M := by simp [hj₀]
    _ ≤ ((1 + Real.cos (2 * Real.pi * ε)) / 2) ^ M := hj₀_fac

lemma exists_M_kernel_bound (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ M : ℕ, ρ ^ M < ((1 : ℝ) / (2 * (M : ℝ) + 1)) ^ n := by
  by_cases h0 : ρ = 0
  · refine ⟨1, ?_⟩
    rw [h0, zero_pow (by omega)]
    positivity
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm h0)
    set r : ℝ := 1 / ρ
    have hr : 1 < r := by
      dsimp only [r]
      rw [one_lt_div hρpos]
      exact hρ1
    have htend : Filter.Tendsto (fun M : ℕ => ((M : ℝ) ^ n) / r ^ M) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt n hr
    have hmul : Filter.Tendsto (fun M : ℕ => (3 : ℝ) ^ n * (((M : ℝ) ^ n) / r ^ M))
        Filter.atTop (nhds ((3 : ℝ) ^ n * 0)) := htend.const_mul _
    rw [mul_zero] at hmul
    have hev : ∀ᶠ M : ℕ in Filter.atTop, (3 : ℝ) ^ n * (((M : ℝ) ^ n) / r ^ M) < 1 :=
      (tendsto_order.mp hmul).2 1 zero_lt_one
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
    set M := max M₀ 1
    have hM1 : 1 ≤ M := le_max_right M₀ 1
    have hM_lt : (3 : ℝ) ^ n * (((M : ℝ) ^ n) / r ^ M) < 1 := hM₀ M (le_max_left M₀ 1)
    have h2M1 : 2 * (M : ℝ) + 1 ≤ 3 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      linarith
    have hpow_le : (2 * (M : ℝ) + 1) ^ n ≤ (3 : ℝ) ^ n * (M : ℝ) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2M1 n
    have hrM : r ^ M = (ρ ^ M)⁻¹ := by
      dsimp only [r]
      rw [one_div, inv_pow]
    have hprod_lt : (2 * (M : ℝ) + 1) ^ n * ρ ^ M < 1 := by
      calc (2 * (M : ℝ) + 1) ^ n * ρ ^ M
          ≤ ((3 : ℝ) ^ n * (M : ℝ) ^ n) * ρ ^ M :=
            mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hρ0 M)
        _ = (3 : ℝ) ^ n * (((M : ℝ) ^ n) / r ^ M) := by
            rw [hrM, div_inv_eq_mul]; ring
        _ < 1 := hM_lt
    refine ⟨M, ?_⟩
    rw [div_pow, one_pow, lt_div_iff₀ (by positivity)]
    linarith [mul_comm (ρ ^ M) ((2 * (M : ℝ) + 1) ^ n)]

lemma integral_cos_circle (m : ℤ) (θ : ℝ) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((m : ℝ) * t - θ)) =
      if m = 0 then Real.cos (2 * Real.pi * θ) else 0 := by
  split_ifs with hm
  · subst hm
    have hfn : (fun t : ℝ => Real.cos (2 * Real.pi * ((0 : ℝ) * t - θ))) =
        fun _ => Real.cos (2 * Real.pi * θ) := by
      funext t
      have : 2 * Real.pi * ((0 : ℝ) * t - θ) = -(2 * Real.pi * θ) := by ring
      rw [this, Real.cos_neg]
    simp only [Int.cast_zero, hfn, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  · set c : ℝ := 2 * Real.pi * (m : ℝ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR
    set F : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * ((m : ℝ) * t - θ)) / c
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.cos (2 * Real.pi * ((m : ℝ) * t - θ))) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * ((m : ℝ) * s - θ)) c t := by
        have h1 : HasDerivAt (fun s : ℝ => (m : ℝ) * s - θ) (m : ℝ) t := by
          simpa using ((hasDerivAt_id t).const_mul (m : ℝ)).sub_const θ
        simpa [c] using h1.const_mul (2 * Real.pi)
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * ((m : ℝ) * s - θ)))
          (Real.cos (2 * Real.pi * ((m : ℝ) * t - θ)) * c) t :=
        (Real.hasDerivAt_sin _).comp t hlin
      simpa [F, mul_div_cancel_right₀ _ hc] using hsin.div_const c
    have hint : IntervalIntegrable (fun t : ℝ => Real.cos (2 * Real.pi * ((m : ℝ) * t - θ)))
        MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hsin_eq : Real.sin (2 * Real.pi * ((m : ℝ) * 1 - θ)) =
        Real.sin (2 * Real.pi * ((m : ℝ) * 0 - θ)) := by
      have harg : 2 * Real.pi * ((m : ℝ) * 1 - θ) =
          2 * Real.pi * ((m : ℝ) * 0 - θ) + (m : ℤ) * (2 * Real.pi) := by ring
      rw [harg, Real.sin_add_int_mul_two_pi]
    rw [hsin_eq, sub_self]

lemma avg_cos_coset {g : ℕ} (hg : 0 < g) (d : ℤ) (θ : ℝ) :
    (∑ m : Fin g, Real.cos (2 * Real.pi * ((d : ℝ) * (m.val : ℝ) / (g : ℝ) + θ))) / (g : ℝ) =
      if (g : ℤ) ∣ d then Real.cos (2 * Real.pi * θ) else 0 := by
  have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  split_ifs with hdvd
  · rcases hdvd with ⟨r, rfl⟩
    have hterm : ∀ m : Fin g,
        Real.cos (2 * Real.pi * ((((g : ℤ) * r : ℤ) : ℝ) * (m.val : ℝ) / (g : ℝ) + θ)) =
          Real.cos (2 * Real.pi * θ) := by
      intro m
      have harg : 2 * Real.pi * ((((g : ℤ) * r : ℤ) : ℝ) * (m.val : ℝ) / (g : ℝ) + θ) =
          2 * Real.pi * θ + ((r * (m.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [ne_of_gt hgpos]
        ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hgpos]
  · set ζ : ℂ := Complex.exp (((2 * Real.pi * (d : ℝ) / (g : ℝ) : ℝ) : ℂ) * Complex.I)
    have hζ_pow : ζ ^ g = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (g : ℂ) * (((2 * Real.pi * (d : ℝ) / (g : ℝ) : ℝ) : ℂ) * Complex.I) =
          (d : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg)
        field_simp [hgC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨k, hk⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hrew : ((2 * Real.pi * (d : ℝ) / (g : ℝ) : ℝ) : ℂ) * Complex.I =
          ((d : ℝ) / (g : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hrew] at hk
      have hdiv : ((d : ℝ) / (g : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI hk
      have hdivR : (d : ℝ) / (g : ℝ) = (k : ℝ) := by exact_mod_cast hdiv
      have hmulR : (d : ℝ) = (g : ℝ) * (k : ℝ) := by
        rwa [div_eq_iff (ne_of_gt hgpos), mul_comm] at hdivR
      have hmulZ : d = (g : ℤ) * k := by exact_mod_cast hmulR
      exact hdvd ⟨k, hmulZ⟩
    have hgeom : ∑ m ∈ Finset.range g, ζ ^ m = 0 := by
      have h := geom_sum_mul ζ g
      rw [hζ_pow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne)
    have hsumC : ∑ m : Fin g,
        Complex.exp (((2 * Real.pi * ((d : ℝ) * (m.val : ℝ) / (g : ℝ) + θ) : ℝ) : ℂ) * Complex.I) = 0 := by
      have hrew : ∀ m : Fin g,
          Complex.exp (((2 * Real.pi * ((d : ℝ) * (m.val : ℝ) / (g : ℝ) + θ) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) * ζ ^ m.val := by
        intro m
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [hrew, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m => ζ ^ m), hgeom, mul_zero]
    have hre := congrArg Complex.re hsumC
    rw [Complex.re_sum, Complex.zero_re] at hre
    simp only [Complex.exp_ofReal_mul_I_re] at hre
    rw [hre, zero_div]

lemma fract_mul_add_one {v : ℤ} {t : ℝ} :
    Int.fract ((v : ℝ) * (t + 1)) = Int.fract ((v : ℝ) * t) := by
  have : (v : ℝ) * (t + 1) = (v : ℝ) * t + (v : ℤ) := by ring
  rw [this, Int.fract_add_intCast]

lemma inside_of_fract_shift {n a D : ℕ} {face : Fin n → Fin 3} {v : Fin n → ℤ} {t : ℝ}
    (ht0 : 0 ≤ t) (h : inside a D face (fun j => Int.fract ((v j : ℝ) * t))) :
    ∃ t' : ℝ, 0 < t' ∧ inside a D face (fun j => Int.fract ((v j : ℝ) * t')) := by
  refine ⟨t + 1, by linarith, ?_⟩
  simpa only [fract_mul_add_one] using h

lemma rowSpan_dot_zero {n k : ℕ} {A : Fin k → Fin n → ℤ} {v h : Fin n → ℤ}
    (hA : ∀ i : Fin k, dot (A i) v = 0) (hh : h ∈ Submodule.span ℤ (Set.range A)) :
    dot h v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨i, rfl⟩
    exact hA i
  · simp [dot]
  · intro x y _ _ hx hy
    have : dot (x + y) v = dot x v + dot y v := by
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [this, hx, hy, add_zero]
  · intro c x _ hx
    have : dot (c • x) v = c * dot x v := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, hx, mul_zero]

lemma rowSpan_dot_int {n k : ℕ} {A : Fin k → Fin n → ℤ} {x : Fin n → ℝ} {h : Fin n → ℤ}
    (hA : ∀ i : Fin k, ∃ m : ℤ, ∑ j : Fin n, (A i j : ℝ) * x j = (m : ℝ))
    (hh : h ∈ Submodule.span ℤ (Set.range A)) :
    ∃ m : ℤ, ∑ j : Fin n, (h j : ℝ) * x j = (m : ℝ) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨i, rfl⟩
    exact hA i
  · exact ⟨0, by simp⟩
  · rintro u w _ _ ⟨mu, hmu⟩ ⟨mw, hmw⟩
    refine ⟨mu + mw, ?_⟩
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hmu, hmw]
  · rintro c u _ ⟨mu, hmu⟩
    refine ⟨c * mu, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hmu]

lemma rowSpan_dvd {n k : ℕ} {A : Fin k → Fin n → ℤ} {v h : Fin n → ℤ} {g : ℤ}
    (hA : ∀ i : Fin k, g ∣ dot (A i) v) (hh : h ∈ Submodule.span ℤ (Set.range A)) :
    g ∣ dot h v := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨i, rfl⟩
    exact hA i
  · simp [dot]
  · intro x y _ _ hx hy
    have : dot (x + y) v = dot x v + dot y v := by
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [this]
    exact dvd_add hx hy
  · intro c x _ hx
    have : dot (c • x) v = c * dot x v := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this]
    exact dvd_mul_of_dvd_right hx c

lemma rowSpan_phase_diff_int {n k : ℕ} {A : Fin k → Fin n → ℤ} {v h : Fin n → ℤ}
    {x : Fin n → ℝ} {t0 : ℝ}
    (hA : ∀ i : Fin k, ∃ m : ℤ, (dot (A i) v : ℝ) * t0 - ∑ j : Fin n, (A i j : ℝ) * x j = (m : ℝ))
    (hh : h ∈ Submodule.span ℤ (Set.range A)) :
    ∃ m : ℤ, (dot h v : ℝ) * t0 - ∑ j : Fin n, (h j : ℝ) * x j = (m : ℝ) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨i, rfl⟩
    exact hA i
  · exact ⟨0, by simp [dot]⟩
  · rintro u w _ _ ⟨mu, hmu⟩ ⟨mw, hmw⟩
    refine ⟨mu + mw, ?_⟩
    have hdot : dot (u + w) v = dot u v + dot w v := by
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsum : ∑ j : Fin n, ((u + w) j : ℝ) * x j =
        (∑ j : Fin n, (u j : ℝ) * x j) + ∑ j : Fin n, (w j : ℝ) * x j := by
      simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hdot, hsum]
    push_cast
    linarith
  · rintro c u _ ⟨mu, hmu⟩
    refine ⟨c * mu, ?_⟩
    have hdot : dot (c • u) v = c * dot u v := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hsum : ∑ j : Fin n, ((c • u) j : ℝ) * x j = (c : ℝ) * ∑ j : Fin n, (u j : ℝ) * x j := by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
    rw [hdot, hsum]
    push_cast
    calc (c : ℝ) * (dot u v : ℝ) * t0 - (c : ℝ) * ∑ j : Fin n, (u j : ℝ) * x j
        = (c : ℝ) * ((dot u v : ℝ) * t0 - ∑ j : Fin n, (u j : ℝ) * x j) := by ring
      _ = (c : ℝ) * (mu : ℝ) := by rw [hmu]

lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      funext t; exact Finset.sum_insert hi
    have hint_s : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) MeasureTheory.volume a b := by
      have hfun_s : (fun t => ∑ j ∈ s, f j t) = ∑ j ∈ s, f j := by
        funext t; simp [Finset.sum_apply]
      rw [hfun_s]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [hfun, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hint_s,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

lemma exists_eps_of_inside {n a D : ℕ} {face : Fin n → Fin 3} {x : Fin n → ℝ}
    (hinside : inside a D face x) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ j ∈ Finset.univ.filter (fun j : Fin n => face j = 0),
        (a : ℝ) / (D : ℝ) < x j - ε ∧ x j + ε < 1 - (a : ℝ) / (D : ℝ) := by
  set Open := Finset.univ.filter (fun j : Fin n => face j = 0)
  by_cases hOpen : Open.Nonempty
  · set δ : Fin n → ℝ := fun j => min (x j - (a : ℝ) / (D : ℝ)) ((1 - (a : ℝ) / (D : ℝ)) - x j) / 2
    set ε : ℝ := min (1 / 4) (Open.inf' hOpen δ)
    have hδpos : ∀ j ∈ Open, 0 < δ j := by
      intro j hj
      have hfj : face j = 0 := (Finset.mem_filter.mp hj).2
      have hxj := hinside j
      simp only [hfj, ↓reduceIte] at hxj
      dsimp only [δ]
      have : 0 < min (x j - (a : ℝ) / (D : ℝ)) ((1 - (a : ℝ) / (D : ℝ)) - x j) :=
        lt_min (by linarith) (by linarith)
      linarith
    have hinf_pos : 0 < Open.inf' hOpen δ :=
      (Finset.lt_inf'_iff hOpen).mpr hδpos
    refine ⟨ε, lt_min (by norm_num) hinf_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    intro j hj
    have hfj : face j = 0 := (Finset.mem_filter.mp hj).2
    have hxj := hinside j
    simp only [hfj, ↓reduceIte] at hxj
    have hεle : ε ≤ δ j := le_trans (min_le_right _ _) (Finset.inf'_le δ hj)
    have hδ1 : δ j ≤ (x j - (a : ℝ) / (D : ℝ)) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hδ2 : δ j ≤ ((1 - (a : ℝ) / (D : ℝ)) - x j) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hOpen
    refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    intro j hj
    rw [hOpen] at hj
    cases hj

lemma regimeA_witness {n a D k : ℕ} (hD : 0 < D) {face : Fin n → Fin 3}
    (hallOpen : ∀ j : Fin n, face j = 0)
    (A : Fin k → Fin n → ℤ) (x : Fin n → ℝ)
    (hinside : inside a D face x)
    (hmeet : meetEq k A (fun _ => ⟨0, hD⟩) x) :
    ∃ M : ℕ, ∀ v : Fin n → ℤ,
      (∀ i : Fin k, dot (A i) v = 0) →
      (∀ f ∈ kernelBox (Finset.univ : Finset (Fin n)) M,
        kernelFreq Finset.univ M f ∉ Submodule.span ℤ (Set.range A) →
        dot (kernelFreq Finset.univ M f) v ≠ 0) →
      ∃ t : ℝ, 0 < t ∧ inside a D face (fun j => Int.fract ((v j : ℝ) * t)) := by
  obtain ⟨ε, hε0, hε1, hxε⟩ := exists_eps_of_inside hinside
  have hOpen_eq : Finset.univ.filter (fun j : Fin n => face j = 0) = Finset.univ := by
    ext j; simp [hallOpen j]
  rw [hOpen_eq] at hxε
  set ρ : ℝ := (1 + Real.cos (2 * Real.pi * ε)) / 2
  have hρ0 : 0 ≤ ρ := by
    dsimp only [ρ]; linarith [Real.neg_one_le_cos (2 * Real.pi * ε)]
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    have hcos_lt : Real.cos (2 * Real.pi * ε) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
    linarith
  obtain ⟨M, hM⟩ := exists_M_kernel_bound n hρ0 hρ1
  refine ⟨M, fun v hAv hno => ?_⟩
  -- Suppose for contradiction no t ∈ [0, 1] hits inside
  by_contra hno_hit
  have hfail_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ j ∈ (Finset.univ : Finset (Fin n)),
        ¬ ((a : ℝ) / (D : ℝ) < Int.fract ((v j : ℝ) * t) ∧
          Int.fract ((v j : ℝ) * t) < 1 - (a : ℝ) / (D : ℝ)) := by
    intro t ht0 _
    by_contra hall
    push Not at hall
    have hin : inside a D face (fun j => Int.fract ((v j : ℝ) * t)) := by
      intro j
      simp only [hallOpen j, ↓reduceIte]
      exact hall j (Finset.mem_univ j)
    exact hno_hit (inside_of_fract_shift ht0 hin)
  -- Upper bound on integral
  have hK_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      kernelVal Finset.univ x M (fun j => (v j : ℝ) * t) ≤ ρ ^ M := by
    intro t ht
    exact kernelVal_le_of_not_open Finset.univ x M ε hε0 hε1 hxε _ (hfail_all t ht.1 ht.2)
  have hK_cont : Continuous (fun t : ℝ => kernelVal Finset.univ x M (fun j => (v j : ℝ) * t)) := by
    unfold kernelVal
    simp only [Finset.mem_univ, ↓reduceIte]
    fun_prop
  have hint_le : (∫ t in (0 : ℝ)..1, kernelVal Finset.univ x M (fun j => (v j : ℝ) * t)) ≤ ρ ^ M := by
    calc ∫ t in (0 : ℝ)..1, kernelVal Finset.univ x M (fun j => (v j : ℝ) * t)
        ≤ ∫ _t in (0 : ℝ)..1, ρ ^ M := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (hK_cont.intervalIntegrable 0 1) intervalIntegrable_const hK_le
      _ = ρ ^ M := by simp
  -- Exact evaluation of integral via Fourier expansion
  have hA_int : ∀ i : Fin k, ∃ m : ℤ, ∑ j : Fin n, (A i j : ℝ) * x j = (m : ℝ) := by
    intro i
    have hi := hmeet i
    simp only [Nat.cast_zero, zero_div] at hi
    obtain ⟨m, hm⟩ := (fract_eq_iff le_rfl zero_lt_one).mp hi
    exact ⟨m, by linarith⟩
  have hint_eq : (∫ t in (0 : ℝ)..1, kernelVal Finset.univ x M (fun j => (v j : ℝ) * t)) =
      ∑ f ∈ kernelBox Finset.univ M, kernelWeight Finset.univ M f *
        (if dot (kernelFreq Finset.univ M f) v = 0 then
          Real.cos (2 * Real.pi * ∑ j : Fin n, (kernelFreq Finset.univ M f j : ℝ) * x j)
        else 0) := by
    have hfun : (fun t : ℝ => kernelVal Finset.univ x M (fun j => (v j : ℝ) * t)) =
        fun t => ∑ f ∈ kernelBox Finset.univ M, kernelWeight Finset.univ M f *
          Real.cos (2 * Real.pi * ((dot (kernelFreq Finset.univ M f) v : ℝ) * t -
            ∑ j : Fin n, (kernelFreq Finset.univ M f j : ℝ) * x j)) := by
      funext t
      rw [kernelVal_eq_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 2
      have : ∑ j : Fin n, (kernelFreq Finset.univ M f j : ℝ) * ((v j : ℝ) * t - x j) =
          (dot (kernelFreq Finset.univ M f) v : ℝ) * t -
          ∑ j : Fin n, (kernelFreq Finset.univ M f j : ℝ) * x j := by
        rw [← sum_row_trajectory, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [this]
    rw [hfun, intervalIntegral_sum]
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_circle]
    · intro f _
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
  -- Lower bound on integral
  have hterm_nonneg : ∀ f ∈ kernelBox (Finset.univ : Finset (Fin n)) M,
      0 ≤ kernelWeight Finset.univ M f *
        (if dot (kernelFreq Finset.univ M f) v = 0 then
          Real.cos (2 * Real.pi * ∑ j : Fin n, (kernelFreq Finset.univ M f j : ℝ) * x j)
        else 0) := by
    intro f hf
    by_cases hmem : kernelFreq Finset.univ M f ∈ Submodule.span ℤ (Set.range A)
    · have hd0 : dot (kernelFreq Finset.univ M f) v = 0 := rowSpan_dot_zero hAv hmem
      obtain ⟨m, hm⟩ := rowSpan_dot_int hA_int hmem
      simp only [hd0, ↓reduceIte, hm]
      have hcos1 : Real.cos (2 * Real.pi * (m : ℝ)) = 1 := by
        have : 2 * Real.pi * (m : ℝ) = 0 + (m : ℤ) * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_int_mul_two_pi, Real.cos_zero]
      rw [hcos1, mul_one]
      exact kernelWeight_nonneg _ _ _
    · simp only [hno f hf hmem, ↓reduceIte, mul_zero, le_rfl]
  have hcenter_val : kernelWeight (Finset.univ : Finset (Fin n)) M (centerFun Finset.univ M) *
      (if dot (kernelFreq (Finset.univ : Finset (Fin n)) M (centerFun Finset.univ M)) v = 0 then
        Real.cos (2 * Real.pi * ∑ j : Fin n,
          (kernelFreq (Finset.univ : Finset (Fin n)) M (centerFun Finset.univ M) j : ℝ) * x j)
      else 0) = kernelWeight (Finset.univ : Finset (Fin n)) M (centerFun Finset.univ M) := by
    rw [kernelFreq_centerFun]
    simp [dot]
  have hint_ge : ((1 : ℝ) / (2 * (M : ℝ) + 1)) ^ n ≤
      ∫ t in (0 : ℝ)..1, kernelVal Finset.univ x M (fun j => (v j : ℝ) * t) := by
    rw [hint_eq]
    calc ((1 : ℝ) / (2 * (M : ℝ) + 1)) ^ n
        ≤ kernelWeight Finset.univ M (centerFun Finset.univ M) :=
          kernelWeight_center_ge Finset.univ M
      _ = _ := hcenter_val.symm
      _ ≤ _ := Finset.single_le_sum hterm_nonneg (centerFun_mem Finset.univ M)
  linarith

def ExtendsPinned {n : ℕ} (a D : ℕ) (face : Fin n → Fin 3)
    (k : ℕ) (A : Fin k → Fin n → ℤ) (b : Fin k → Fin D) : Prop :=
  ∀ j : Fin n, face j ≠ 0 → ∃ i : Fin k,
    A i = Pi.single j 1 ∧
    ((b i).val : ℝ) / (D : ℝ) =
      (if face j = 1 then (a : ℝ) / (D : ℝ) else 1 - (a : ℝ) / (D : ℝ))

lemma regimeB_witness {n a D k : ℕ} (hD : 0 < D) {face : Fin n → Fin 3}
    (A : Fin k → Fin n → ℤ) (b : Fin k → Fin D)
    (hext : ExtendsPinned a D face k A b)
    (x : Fin n → ℝ)
    (hinside : inside a D face x)
    (hmeet : meetEq k A b x) :
    ∃ M : ℕ, ∀ v : Fin n → ℤ,
      0 < gcdRows (List.ofFn A) v →
      compatTest A b v →
      (∀ f ∈ kernelBox (Finset.univ.filter (fun j : Fin n => face j = 0)) M,
        kernelFreq (Finset.univ.filter (fun j : Fin n => face j = 0)) M f ∉
          Submodule.span ℤ (Set.range A) →
        ¬ ((gcdRows (List.ofFn A) v : ℤ) ∣
          dot (kernelFreq (Finset.univ.filter (fun j : Fin n => face j = 0)) M f) v)) →
      ∃ t : ℝ, 0 < t ∧ inside a D face (fun j => Int.fract ((v j : ℝ) * t)) := by
  set Open := Finset.univ.filter (fun j : Fin n => face j = 0)
  by_cases hOpen : Open.Nonempty
  · obtain ⟨ε, hε0, hε1, hxε⟩ := exists_eps_of_inside hinside
    set ρ : ℝ := (1 + Real.cos (2 * Real.pi * ε)) / 2
    have hρ0 : 0 ≤ ρ := by
      dsimp only [ρ]; linarith [Real.neg_one_le_cos (2 * Real.pi * ε)]
    have hρ1 : ρ < 1 := by
      dsimp only [ρ]
      have hcos_lt : Real.cos (2 * Real.pi * ε) < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
      linarith
    obtain ⟨M, hM⟩ := exists_M_kernel_bound n hρ0 hρ1
    refine ⟨M, fun v hg hcompat hno => ?_⟩
    set g := gcdRows (List.ofFn A) v
    have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
    obtain ⟨_, hcoset_ex, _⟩ := part1_main hD A b v hg
    obtain ⟨c, hc, _⟩ := hcoset_ex hcompat
    let tm : Fin g → ℝ := fun m => (((c.val : ℝ) / (D : ℝ)) + (m.val : ℝ)) / (g : ℝ)
    have htm_bounds : ∀ m : Fin g, 0 ≤ tm m ∧ tm m < 1 := by
      intro m
      have hc01 := fin_div_mem_Ico hD c
      dsimp only [tm]
      refine ⟨div_nonneg (by positivity) (le_of_lt hgpos), ?_⟩
      rw [div_lt_one hgpos]
      have hm1 : (m.val : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast m.isLt
      linarith
    have htm_meet : ∀ m : Fin g, meetEq k A b (fun j => (v j : ℝ) * tm m) := by
      intro m
      exact (hc (tm m) (htm_bounds m).1 (htm_bounds m).2).mpr ⟨m, rfl⟩
    by_contra hno_hit
    have hfail_all : ∀ m : Fin g,
        ∃ j ∈ Open, ¬ ((a : ℝ) / (D : ℝ) < Int.fract ((v j : ℝ) * tm m) ∧
          Int.fract ((v j : ℝ) * tm m) < 1 - (a : ℝ) / (D : ℝ)) := by
      intro m
      by_contra hall
      push Not at hall
      have hin : inside a D face (fun j => Int.fract ((v j : ℝ) * tm m)) := by
        intro j
        by_cases hfj : face j = 0
        · simp only [hfj, ↓reduceIte]
          exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩)
        · simp only [hfj, ↓reduceIte]
          obtain ⟨i, hAi, hbi⟩ := hext j hfj
          have hm_i := (meetEq_trajectory_iff A b v (tm m)).mp (htm_meet m) i
          have hdot_e : dot (A i) v = v j := by
            rw [hAi]
            simp [dot, Pi.single_apply]
          rw [hdot_e] at hm_i
          exact hm_i.trans hbi
      exact hno_hit (inside_of_fract_shift (htm_bounds m).1 hin)
    -- Upper bound on coset average
    have havg_le : (∑ m : Fin g, kernelVal Open x M (fun j => (v j : ℝ) * tm m)) / (g : ℝ) ≤ ρ ^ M := by
      have hsum_le : ∑ m : Fin g, kernelVal Open x M (fun j => (v j : ℝ) * tm m) ≤
          ∑ _m : Fin g, ρ ^ M :=
        Finset.sum_le_sum fun m _ =>
          kernelVal_le_of_not_open Open x M ε hε0 hε1 hxε _ (hfail_all m)
      calc (∑ m : Fin g, kernelVal Open x M (fun j => (v j : ℝ) * tm m)) / (g : ℝ)
          ≤ (∑ _m : Fin g, ρ ^ M) / (g : ℝ) :=
            div_le_div_of_nonneg_right hsum_le (le_of_lt hgpos)
        _ = ρ ^ M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hgpos]
    -- Exact evaluation of coset average
    set t0 : ℝ := ((c.val : ℝ) / (D : ℝ)) / (g : ℝ)
    have ht0_eq : t0 = tm ⟨0, hg⟩ := by simp [t0, tm]
    have ht0_meet : meetEq k A b (fun j => (v j : ℝ) * t0) := by
      rw [ht0_eq]; exact htm_meet ⟨0, hg⟩
    have hA_diff : ∀ i : Fin k,
        ∃ m : ℤ, (dot (A i) v : ℝ) * t0 - ∑ j : Fin n, (A i j : ℝ) * x j = (m : ℝ) := by
      intro i
      have h1 := (meetEq_trajectory_iff A b v t0).mp ht0_meet i
      have h2 := hmeet i
      exact fract_eq_of_int_sub (h1.trans h2.symm)
    have havg_eq : (∑ m : Fin g, kernelVal Open x M (fun j => (v j : ℝ) * tm m)) / (g : ℝ) =
        ∑ f ∈ kernelBox Open M, kernelWeight Open M f *
          (if (g : ℤ) ∣ dot (kernelFreq Open M f) v then
            Real.cos (2 * Real.pi * ((dot (kernelFreq Open M f) v : ℝ) * t0 -
              ∑ j : Fin n, (kernelFreq Open M f j : ℝ) * x j))
          else 0) := by
      have hrew : ∀ m : Fin g,
          kernelVal Open x M (fun j => (v j : ℝ) * tm m) =
            ∑ f ∈ kernelBox Open M, kernelWeight Open M f *
              Real.cos (2 * Real.pi * ((dot (kernelFreq Open M f) v : ℝ) * (m.val : ℝ) / (g : ℝ) +
                ((dot (kernelFreq Open M f) v : ℝ) * t0 -
                  ∑ j : Fin n, (kernelFreq Open M f j : ℝ) * x j))) := by
        intro m
        rw [kernelVal_eq_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        congr 2
        have hsum_j : ∑ j : Fin n, (kernelFreq Open M f j : ℝ) * ((v j : ℝ) * tm m - x j) =
            (dot (kernelFreq Open M f) v : ℝ) * tm m -
            ∑ j : Fin n, (kernelFreq Open M f j : ℝ) * x j := by
          rw [← sum_row_trajectory, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hsum_j]
        dsimp only [tm, t0]
        ring
      simp only [hrew]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc, avg_cos_coset hg]
    -- Lower bound on coset average
    have hterm_nonneg : ∀ f ∈ kernelBox Open M,
        0 ≤ kernelWeight Open M f *
          (if (g : ℤ) ∣ dot (kernelFreq Open M f) v then
            Real.cos (2 * Real.pi * ((dot (kernelFreq Open M f) v : ℝ) * t0 -
              ∑ j : Fin n, (kernelFreq Open M f j : ℝ) * x j))
          else 0) := by
      intro f hf
      by_cases hmem : kernelFreq Open M f ∈ Submodule.span ℤ (Set.range A)
      · have hdvd : (g : ℤ) ∣ dot (kernelFreq Open M f) v :=
          rowSpan_dvd (gcdRows_ofFn_dvd A v) hmem
        obtain ⟨m, hm⟩ := rowSpan_phase_diff_int hA_diff hmem
        simp only [hdvd, ↓reduceIte, hm]
        have hcos1 : Real.cos (2 * Real.pi * (m : ℝ)) = 1 := by
          have : 2 * Real.pi * (m : ℝ) = 0 + (m : ℤ) * (2 * Real.pi) := by ring
          rw [this, Real.cos_add_int_mul_two_pi, Real.cos_zero]
        rw [hcos1, mul_one]
        exact kernelWeight_nonneg _ _ _
      · simp only [hno f hf hmem, ↓reduceIte, mul_zero, le_rfl]
    have hcenter_val : kernelWeight Open M (centerFun Open M) *
        (if (g : ℤ) ∣ dot (kernelFreq Open M (centerFun Open M)) v then
          Real.cos (2 * Real.pi * ((dot (kernelFreq Open M (centerFun Open M)) v : ℝ) * t0 -
            ∑ j : Fin n, (kernelFreq Open M (centerFun Open M) j : ℝ) * x j))
        else 0) = kernelWeight Open M (centerFun Open M) := by
      rw [kernelFreq_centerFun]
      simp [dot]
    have havg_ge : ((1 : ℝ) / (2 * (M : ℝ) + 1)) ^ n ≤
        (∑ m : Fin g, kernelVal Open x M (fun j => (v j : ℝ) * tm m)) / (g : ℝ) := by
      rw [havg_eq]
      calc ((1 : ℝ) / (2 * (M : ℝ) + 1)) ^ n
          ≤ kernelWeight Open M (centerFun Open M) :=
            kernelWeight_center_ge Open M
        _ = _ := hcenter_val.symm
        _ ≤ _ := Finset.single_le_sum hterm_nonneg (centerFun_mem Open M)
    linarith
  · -- Open = ∅: all coordinates are pinned!
    rw [Finset.not_nonempty_iff_eq_empty] at hOpen
    refine ⟨0, fun v hg hcompat _ => ?_⟩
    obtain ⟨h1, _, _⟩ := part1_main hD A b v hg
    obtain ⟨t, ht0, _, htmeet⟩ := h1.mpr hcompat
    refine inside_of_fract_shift ht0 ?_
    intro j
    have hfj : face j ≠ 0 := by
      intro h0
      have : j ∈ Open := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩
      rw [hOpen] at this
      cases this
    simp only [hfj, ↓reduceIte]
    obtain ⟨i, hAi, hbi⟩ := hext j hfj
    have hm_i := (meetEq_trajectory_iff A b v t).mp htmeet i
    have hdot_e : dot (A i) v = v j := by
      rw [hAi]
      simp [dot, Pi.single_apply]
    rw [hdot_e] at hm_i
    exact hm_i.trans hbi

end CosineKernel

section DivisibilityTree

inductive DTree (n : ℕ) where
  | leaf : Bool → DTree n
  | branch : List (Fin n → ℤ) → (Fin n → ℤ) → DTree n → DTree n → DTree n

def atomTest {n : ℕ} (L : List (Fin n → ℤ)) (h v : Fin n → ℤ) : Prop :=
  if L = [] then dot h v = 0 else (gcdRows L v : ℤ) ∣ dot h v

open Classical in
noncomputable def evalTree {n : ℕ} : DTree n → (Fin n → ℤ) → Bool
  | .leaf b, _ => b
  | .branch L h tT tF, v => if atomTest L h v then evalTree tT v else evalTree tF v

def treeTests {n : ℕ} : DTree n → List (List (Fin n → ℤ) × (Fin n → ℤ))
  | .leaf _ => []
  | .branch L h tT tF => (L, h) :: (treeTests tT ++ treeTests tF)

def evalWithEnv {n : ℕ} : DTree n → ((List (Fin n → ℤ) × (Fin n → ℤ)) → Bool) → Bool
  | .leaf b, _ => b
  | .branch L h tT tF, env => if env (L, h) then evalWithEnv tT env else evalWithEnv tF env

lemma evalWithEnv_eq_evalTree {n : ℕ} (t : DTree n) (v : Fin n → ℤ)
    (env : (List (Fin n → ℤ) × (Fin n → ℤ)) → Bool)
    (henv : ∀ p ∈ treeTests t, env p = true ↔ atomTest p.1 p.2 v) :
    evalWithEnv t env = evalTree t v := by
  induction t with
  | leaf b => rfl
  | branch L h tT tF ihT ihF =>
    simp only [evalWithEnv, evalTree]
    have hhead : env (L, h) = true ↔ atomTest L h v :=
      henv (L, h) List.mem_cons_self
    have hT : ∀ p ∈ treeTests tT, env p = true ↔ atomTest p.1 p.2 v := fun p hp =>
      henv p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
    have hF : ∀ p ∈ treeTests tF, env p = true ↔ atomTest p.1 p.2 v := fun p hp =>
      henv p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
    by_cases hcond : atomTest L h v
    · have hb : env (L, h) = true := hhead.mpr hcond
      simp only [hb, hcond, ↓reduceIte]
      exact ihT hT
    · have hb : env (L, h) = false := Bool.eq_false_iff.mpr fun ht => hcond (hhead.mp ht)
      simp only [hb, hcond, Bool.false_eq_true, ↓reduceIte]
      exact ihF hF

lemma compile_tree {n : ℕ} (t : DTree n) :
    ∃ (s : ℕ) (tests : Fin s → List (Fin n → ℤ) × (Fin n → ℤ))
      (accept : (Fin s → Bool) → Bool),
      ∀ (v : Fin n → ℤ) (bits : Fin s → Bool),
        (∀ i : Fin s, bits i = true ↔ atomTest (tests i).1 (tests i).2 v) →
        accept bits = evalTree t v := by
  let lst := treeTests t
  let s := lst.length
  let tests : Fin s → List (Fin n → ℤ) × (Fin n → ℤ) := fun i => lst[i]
  let envOfBits : (Fin s → Bool) → (List (Fin n → ℤ) × (Fin n → ℤ)) → Bool :=
    fun bits p =>
      match (List.finRange s).find? (fun i => decide (tests i = p)) with
      | some i => bits i
      | none => false
  let accept : (Fin s → Bool) → Bool := fun bits => evalWithEnv t (envOfBits bits)
  refine ⟨s, tests, accept, fun v bits hbits => ?_⟩
  apply evalWithEnv_eq_evalTree
  intro p hp
  have hex : ∃ i : Fin s, tests i = p := by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨idx, hidx⟩, rfl⟩
  dsimp only [envOfBits]
  cases hfind : (List.finRange s).find? (fun i => decide (tests i = p)) with
  | none =>
    exfalso
    rcases hex with ⟨i, hi⟩
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp [hi] at hnone
  | some j =>
    have hdec : decide (tests j = p) = true :=
      List.find?_some (p := fun i => decide (tests i = p)) hfind
    have hj : tests j = p := of_decide_eq_true hdec
    rw [hbits j, hj]

def branchAll {n : ℕ} :
    List (List (Fin n → ℤ) × (Fin n → ℤ)) → DTree n → DTree n → DTree n
  | [], tT, _ => tT
  | (L, h) :: rest, tT, tF => .branch L h (branchAll rest tT tF) tF

open Classical in
lemma evalTree_branchAll {n : ℕ} (ps : List (List (Fin n → ℤ) × (Fin n → ℤ)))
    (tT tF : DTree n) (v : Fin n → ℤ) :
    evalTree (branchAll ps tT tF) v =
      if (∀ p ∈ ps, atomTest p.1 p.2 v) then evalTree tT v else evalTree tF v := by
  induction ps with
  | nil => simp [branchAll]
  | cons p rest ih =>
    rcases p with ⟨L, h⟩
    simp only [branchAll, evalTree]
    by_cases h1 : atomTest L h v
    · simp only [h1, ↓reduceIte, ih]
      have hiff : (∀ q ∈ (L, h) :: rest, atomTest q.1 q.2 v) ↔
          (∀ q ∈ rest, atomTest q.1 q.2 v) := by
        simp [h1]
      simp only [hiff]
    · simp only [h1, ↓reduceIte]
      have hnot : ¬ ∀ q ∈ (L, h) :: rest, atomTest q.1 q.2 v := fun hall =>
        h1 (hall (L, h) List.mem_cons_self)
      simp only [hnot, ↓reduceIte]

def branchAnyWith {n : ℕ} (L : List (Fin n → ℤ)) :
    List (Fin n → ℤ) → ((Fin n → ℤ) → DTree n) → DTree n → DTree n
  | [], _, fallback => fallback
  | h :: rest, child, fallback => .branch L h (child h) (branchAnyWith L rest child fallback)

lemma evalTree_branchAnyWith_of_exists {n : ℕ} (L : List (Fin n → ℤ))
    (cands : List (Fin n → ℤ)) (child : (Fin n → ℤ) → DTree n) (fallback : DTree n)
    (v : Fin n → ℤ) (hex : ∃ h ∈ cands, atomTest L h v) :
    ∃ h ∈ cands, atomTest L h v ∧
      evalTree (branchAnyWith L cands child fallback) v = evalTree (child h) v := by
  induction cands with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons h rest ih =>
    simp only [branchAnyWith, evalTree]
    by_cases h1 : atomTest L h v
    · refine ⟨h, List.mem_cons_self, h1, ?_⟩
      simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      have hex' : ∃ h' ∈ rest, atomTest L h' v := by
        rcases hex with ⟨h', hh', hat⟩
        rcases List.mem_cons.mp hh' with rfl | hmem
        · exact absurd hat h1
        · exact ⟨h', hmem, hat⟩
      obtain ⟨h', hh', hat, heq⟩ := ih hex'
      exact ⟨h', List.mem_cons_of_mem _ hh', hat, heq⟩

lemma evalTree_branchAnyWith_of_forall_not {n : ℕ} (L : List (Fin n → ℤ))
    (cands : List (Fin n → ℤ)) (child : (Fin n → ℤ) → DTree n) (fallback : DTree n)
    (v : Fin n → ℤ) (hno : ∀ h ∈ cands, ¬ atomTest L h v) :
    evalTree (branchAnyWith L cands child fallback) v = evalTree fallback v := by
  induction cands with
  | nil => rfl
  | cons h rest ih =>
    simp only [branchAnyWith, evalTree]
    have h1 : ¬ atomTest L h v := hno h List.mem_cons_self
    simp only [h1, ↓reduceIte]
    exact ih fun h' hh' => hno h' (List.mem_cons_of_mem _ hh')

def branchPhase {n D : ℕ}
    (phaseTests : Fin D → List (List (Fin n → ℤ) × (Fin n → ℤ)))
    (child : Fin D → DTree n) : List (Fin D) → DTree n
  | [] => .leaf false
  | z :: rest => branchAll (phaseTests z) (child z) (branchPhase phaseTests child rest)

lemma evalTree_branchPhase {n D : ℕ}
    (phaseTests : Fin D → List (List (Fin n → ℤ) × (Fin n → ℤ)))
    (child : Fin D → DTree n) (zs : List (Fin D)) (v : Fin n → ℤ) (z₀ : Fin D)
    (hmem : z₀ ∈ zs)
    (hpass : ∀ p ∈ phaseTests z₀, atomTest p.1 p.2 v)
    (huniq : ∀ z ∈ zs, (∀ p ∈ phaseTests z, atomTest p.1 p.2 v) → z = z₀) :
    evalTree (branchPhase phaseTests child zs) v = evalTree (child z₀) v := by
  induction zs with
  | nil => cases hmem
  | cons z rest ih =>
    simp only [branchPhase, evalTree_branchAll]
    split_ifs with hz
    · rw [huniq z List.mem_cons_self hz]
    · have hmem' : z₀ ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd hpass hz
        · exact hr
      exact ih hmem' (fun z' hz' hp => huniq z' (List.mem_cons_of_mem _ hz') hp)

def rowSpan {n k : ℕ} (A : Fin k → Fin n → ℤ) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range A)

lemma rowSpan_lt_snoc {n k : ℕ} (A : Fin k → Fin n → ℤ) (h : Fin n → ℤ)
    (hh : h ∉ rowSpan A) :
    rowSpan A < rowSpan (Fin.snoc A h) := by
  have hle : rowSpan A ≤ rowSpan (Fin.snoc A h) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castSucc i, by simp⟩
  have hmem : h ∈ rowSpan (Fin.snoc A h) :=
    Submodule.subset_span ⟨Fin.last k, by simp⟩
  exact lt_of_le_of_ne hle (fun heq => hh (heq ▸ hmem))

lemma meetEq_fract_of_trajectory {n D k : ℕ} (A : Fin k → Fin n → ℤ) (b : Fin k → Fin D)
    (v : Fin n → ℤ) (s : ℝ)
    (h : meetEq k A b (fun j => (v j : ℝ) * s)) :
    meetEq k A b (fun j => Int.fract ((v j : ℝ) * s)) := by
  intro i
  have hrew : ∑ j : Fin n, (A i j : ℝ) * Int.fract ((v j : ℝ) * s) =
      (∑ j : Fin n, (A i j : ℝ) * ((v j : ℝ) * s)) +
        ((-(∑ j : Fin n, A i j * ⌊(v j : ℝ) * s⌋) : ℤ) : ℝ) := by
    push_cast
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc (A i j : ℝ) * Int.fract ((v j : ℝ) * s)
        = (A i j : ℝ) * ((v j : ℝ) * s - (⌊(v j : ℝ) * s⌋ : ℝ)) := rfl
      _ = (A i j : ℝ) * ((v j : ℝ) * s) - (A i j : ℝ) * (⌊(v j : ℝ) * s⌋ : ℝ) := by ring
  rw [hrew, Int.fract_add_intCast]
  exact h i

lemma fract_mul_fract_eq {v : ℤ} {s : ℝ} :
    Int.fract ((v : ℝ) * Int.fract s) = Int.fract ((v : ℝ) * s) := by
  have hfl := Int.floor_add_fract s
  have hrew : (v : ℝ) * s = (v : ℝ) * Int.fract s + ((v * ⌊s⌋ : ℤ) : ℝ) := by
    calc (v : ℝ) * s = (v : ℝ) * ((⌊s⌋ : ℝ) + Int.fract s) := by rw [hfl]
      _ = (v : ℝ) * Int.fract s + ((v * ⌊s⌋ : ℤ) : ℝ) := by push_cast; ring
  rw [hrew, Int.fract_add_intCast]

lemma exists_tree_regimeA {n a D : ℕ} (hD : 0 < D) (face : Fin n → Fin 3)
    (hallOpen : ∀ j : Fin n, face j = 0) :
    ∀ (L : Submodule ℤ (Fin n → ℤ)) (k : ℕ) (A : Fin k → Fin n → ℤ),
      rowSpan A = L →
      ∃ t : DTree n, ∀ v : Fin n → ℤ,
        (∀ i : Fin k, dot (A i) v = 0) →
        (evalTree t v = true ↔
          ∃ s : ℝ, 0 < s ∧ inside a D face (fun j => Int.fract ((v j : ℝ) * s))) := by
  classical
  intro L
  induction L using (wellFounded_gt (α := Submodule ℤ (Fin n → ℤ))).induction with
  | h L ih =>
    intro k A hAL
    by_cases hfeas : ∃ x : Fin n → ℝ, inside a D face x ∧ meetEq k A (fun _ => ⟨0, hD⟩) x
    · obtain ⟨x, hinside, hmeet⟩ := hfeas
      obtain ⟨M, hM⟩ := regimeA_witness hD hallOpen A x hinside hmeet
      let cands : List (Fin n → ℤ) :=
        (((kernelBox (Finset.univ : Finset (Fin n)) M).image (kernelFreq Finset.univ M)).filter
          (fun h => h ∉ rowSpan A)).toList
      have hchild_ex : ∀ h : Fin n → ℤ, h ∉ rowSpan A →
          ∃ t : DTree n, ∀ v : Fin n → ℤ,
            (∀ i : Fin (k + 1), dot (Fin.snoc (α := fun _ => Fin n → ℤ) A h i) v = 0) →
            (evalTree t v = true ↔
              ∃ s : ℝ, 0 < s ∧ inside a D face (fun j => Int.fract ((v j : ℝ) * s))) := by
        intro h hh
        have hlt : L < rowSpan (Fin.snoc A h) := hAL ▸ rowSpan_lt_snoc A h hh
        exact ih (rowSpan (Fin.snoc A h)) hlt (k + 1) (Fin.snoc A h) rfl
      let child : (Fin n → ℤ) → DTree n := fun h =>
        if hh : h ∉ rowSpan A then Classical.choose (hchild_ex h hh) else .leaf false
      refine ⟨branchAnyWith [] cands child (.leaf true), fun v hAv => ?_⟩
      by_cases hex : ∃ h ∈ cands, atomTest [] h v
      · obtain ⟨h, hh_mem, hat, heval⟩ := evalTree_branchAnyWith_of_exists [] cands child (.leaf true) v hex
        have hdot0 : dot h v = 0 := by simpa [atomTest] using hat
        have hnot_span : h ∉ rowSpan A := by
          have := Finset.mem_toList.mp hh_mem
          exact (Finset.mem_filter.mp this).2
        have hspec := Classical.choose_spec (hchild_ex h hnot_span)
        have hsnoc : ∀ i : Fin (k + 1), dot (Fin.snoc (α := fun _ => Fin n → ℤ) A h i) v = 0 := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [Fin.snoc_last] using hdot0
          · intro j
            simpa [Fin.snoc_castSucc] using hAv j
        rw [heval]
        dsimp only [child]
        split_ifs
        exact hspec v hsnoc
      · push Not at hex
        rw [evalTree_branchAnyWith_of_forall_not [] cands child (.leaf true) v hex]
        simp only [evalTree, true_iff]
        apply hM v hAv
        intro f hf hnot_span
        have hmem : kernelFreq (Finset.univ : Finset (Fin n)) M f ∈ cands := by
          rw [Finset.mem_toList, Finset.mem_filter]
          exact ⟨Finset.mem_image_of_mem _ hf, hnot_span⟩
        have hnot_at := hex _ hmem
        simpa [atomTest] using hnot_at
    · refine ⟨.leaf false, fun v hAv => ?_⟩
      simp only [evalTree, Bool.false_eq_true, false_iff]
      rintro ⟨s, _, hinside_s⟩
      apply hfeas
      refine ⟨fun j => Int.fract ((v j : ℝ) * s), hinside_s, ?_⟩
      apply meetEq_fract_of_trajectory A (fun _ => ⟨0, hD⟩) v s
      rw [meetEq_trajectory_iff]
      intro i
      simp [hAv i]

lemma extendsPinned_snoc {n a D k : ℕ} {face : Fin n → Fin 3}
    {A : Fin k → Fin n → ℤ} {b : Fin k → Fin D}
    (hext : ExtendsPinned a D face k A b) (h : Fin n → ℤ) (z : Fin D) :
    ExtendsPinned a D face (k + 1) (Fin.snoc A h) (Fin.snoc b z) := by
  intro j hfj
  obtain ⟨i, hAi, hbi⟩ := hext j hfj
  exact ⟨Fin.castSucc i, by simpa [Fin.snoc_castSucc] using hAi, by simpa [Fin.snoc_castSucc] using hbi⟩

lemma extendsPinned_pos_gcd {n a D k : ℕ} {face : Fin n → Fin 3}
    {A : Fin k → Fin n → ℤ} {b : Fin k → Fin D}
    (hPinned : ∃ j₀ : Fin n, face j₀ ≠ 0)
    (hext : ExtendsPinned a D face k A b)
    (v : Fin n → ℤ) (hv : ∀ j, 0 < v j) :
    0 < gcdRows (List.ofFn A) v := by
  obtain ⟨j₀, hfj₀⟩ := hPinned
  obtain ⟨i, hAi, _⟩ := hext j₀ hfj₀
  have hdot : dot (A i) v = v j₀ := by
    rw [hAi]; simp [dot, Pi.single_apply]
  have hpos : 0 < (dot (A i) v).natAbs := by
    rw [hdot]
    exact Int.natAbs_pos.mpr (ne_of_gt (hv j₀))
  have hmem : (dot (A i) v).natAbs ∈ (List.ofFn A).map (fun h => (dot h v).natAbs) :=
    List.mem_map.mpr ⟨A i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
  exact foldl_gcd_pos_of_mem hmem hpos

lemma extendsPinned_ne_nil {n a D k : ℕ} {face : Fin n → Fin 3}
    {A : Fin k → Fin n → ℤ} {b : Fin k → Fin D}
    (hPinned : ∃ j₀ : Fin n, face j₀ ≠ 0)
    (hext : ExtendsPinned a D face k A b) :
    List.ofFn A ≠ [] := by
  obtain ⟨j₀, hfj₀⟩ := hPinned
  obtain ⟨i, _, _⟩ := hext j₀ hfj₀
  intro hnil
  have hmem : A i ∈ List.ofFn A := List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [hnil] at hmem
  cases hmem

lemma exists_tree_regimeB {n a D : ℕ} (hD : 0 < D) (face : Fin n → Fin 3)
    (hPinned : ∃ j₀ : Fin n, face j₀ ≠ 0) :
    ∀ (L : Submodule ℤ (Fin n → ℤ)) (k : ℕ) (A : Fin k → Fin n → ℤ) (b : Fin k → Fin D),
      rowSpan A = L →
      ExtendsPinned a D face k A b →
      ∃ t : DTree n, ∀ v : Fin n → ℤ,
        (∀ j, 0 < v j) →
        compatTest A b v →
        (∀ s : ℝ, inside a D face (fun j => Int.fract ((v j : ℝ) * s)) →
          meetEq k A b (fun j => (v j : ℝ) * s)) →
        (evalTree t v = true ↔
          ∃ s : ℝ, 0 < s ∧ inside a D face (fun j => Int.fract ((v j : ℝ) * s))) := by
  classical
  intro L
  induction L using (wellFounded_gt (α := Submodule ℤ (Fin n → ℤ))).induction with
  | h L ih =>
    intro k A b hAL hext
    by_cases hfeas : ∃ x : Fin n → ℝ, inside a D face x ∧ meetEq k A b x
    · obtain ⟨x, hinside, hmeet⟩ := hfeas
      obtain ⟨M, hM⟩ := regimeB_witness hD A b hext x hinside hmeet
      set Open := Finset.univ.filter (fun j : Fin n => face j = 0)
      let cands : List (Fin n → ℤ) :=
        (((kernelBox Open M).image (kernelFreq Open M)).filter
          (fun h => h ∉ rowSpan A)).toList
      have hne_nil : List.ofFn A ≠ [] := extendsPinned_ne_nil hPinned hext
      let L_D : List (Fin n → ℤ) := (List.ofFn A).map (fun r j => (D : ℤ) * r j)
      have hLD_ne_nil : L_D ≠ [] := by
        dsimp only [L_D]
        intro hnil
        exact hne_nil (List.map_eq_nil_iff.mp hnil)
      have hchild_ex : ∀ (h : Fin n → ℤ) (_ : h ∉ rowSpan A) (z : Fin D),
          ∃ t : DTree n, ∀ v : Fin n → ℤ,
            (∀ j, 0 < v j) →
            compatTest (Fin.snoc A h) (Fin.snoc b z) v →
            (∀ s : ℝ, inside a D face (fun j => Int.fract ((v j : ℝ) * s)) →
              meetEq (k + 1) (Fin.snoc A h) (Fin.snoc b z) (fun j => (v j : ℝ) * s)) →
            (evalTree t v = true ↔
              ∃ s : ℝ, 0 < s ∧ inside a D face (fun j => Int.fract ((v j : ℝ) * s))) := by
        intro h hh z
        have hlt : L < rowSpan (Fin.snoc A h) := hAL ▸ rowSpan_lt_snoc A h hh
        exact ih (rowSpan (Fin.snoc A h)) hlt (k + 1) (Fin.snoc A h) (Fin.snoc b z)
          rfl (extendsPinned_snoc hext h z)
      let phaseTests : (Fin n → ℤ) → Fin D → List (List (Fin n → ℤ) × (Fin n → ℤ)) :=
        fun h z => (List.finRange k).map fun i =>
          (L_D, fun j => (z.val : ℤ) * A i j - ((b i).val : ℤ) * h j)
      let childZ : (Fin n → ℤ) → Fin D → DTree n := fun h z =>
        if hh : h ∉ rowSpan A then Classical.choose (hchild_ex h hh z) else .leaf false
      let childH : (Fin n → ℤ) → DTree n := fun h =>
        branchPhase (phaseTests h) (childZ h) (List.finRange D)
      refine ⟨branchAnyWith (List.ofFn A) cands childH (.leaf true), fun v hv hcompat himp => ?_⟩
      have hg : 0 < gcdRows (List.ofFn A) v := extendsPinned_pos_gcd hPinned hext v hv
      by_cases hex : ∃ h ∈ cands, atomTest (List.ofFn A) h v
      · obtain ⟨h, hh_mem, hat, heval⟩ :=
          evalTree_branchAnyWith_of_exists (List.ofFn A) cands childH (.leaf true) v hex
        have hdvd_h : (gcdRows (List.ofFn A) v : ℤ) ∣ dot h v := by
          simpa [atomTest, hne_nil] using hat
        have hnot_span : h ∉ rowSpan A := by
          have := Finset.mem_toList.mp hh_mem
          exact (Finset.mem_filter.mp this).2
        obtain ⟨h1, _, h3⟩ := part1_main hD A b v hg
        obtain ⟨z₀, ⟨hz₀_dvd, hz₀_fract⟩, _⟩ := h3 hcompat h hdvd_h
        have hphase_iff : ∀ z : Fin D,
            (∀ p ∈ phaseTests h z, atomTest p.1 p.2 v) ↔
              ∀ i : Fin k, (D : ℤ) * (gcdRows (List.ofFn A) v : ℤ) ∣
                (z.val : ℤ) * dot (A i) v - ((b i).val : ℤ) * dot h v := by
          intro z
          constructor
          · intro hall i
            have hp := hall (L_D, fun j => (z.val : ℤ) * A i j - ((b i).val : ℤ) * h j)
              (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
            simp only [atomTest, hLD_ne_nil, ↓reduceIte, L_D, gcdRows_scale,
              dot_sub_left, dot_smul_left, Nat.cast_mul] at hp
            exact hp
          · intro hall p hp
            rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
            simp only [atomTest, hLD_ne_nil, ↓reduceIte, L_D, gcdRows_scale,
              dot_sub_left, dot_smul_left, Nat.cast_mul]
            exact hall i
        have hpass : ∀ p ∈ phaseTests h z₀, atomTest p.1 p.2 v := (hphase_iff z₀).mpr hz₀_dvd
        have huniq : ∀ z ∈ List.finRange D,
            (∀ p ∈ phaseTests h z, atomTest p.1 p.2 v) → z = z₀ := by
          intro z _ hz
          exact phase_unique_of_dvd A b v h hg z z₀ ((hphase_iff z).mp hz) hz₀_dvd
        have heval_z : evalTree (childH h) v = evalTree (childZ h z₀) v :=
          evalTree_branchPhase (phaseTests h) (childZ h) (List.finRange D) v z₀
            (List.mem_finRange z₀) hpass huniq
        have hsnoc_meet : ∀ s : ℝ, meetEq k A b (fun j => (v j : ℝ) * s) →
            meetEq (k + 1) (Fin.snoc A h) (Fin.snoc b z₀) (fun j => (v j : ℝ) * s) := by
          intro s hs
          rw [meetEq_trajectory_iff]
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [Fin.snoc_last] using hz₀_fract s hs
          · intro j
            simpa [Fin.snoc_castSucc] using (meetEq_trajectory_iff A b v s).mp hs j
        have hsnoc_imp : ∀ s : ℝ, inside a D face (fun j => Int.fract ((v j : ℝ) * s)) →
            meetEq (k + 1) (Fin.snoc A h) (Fin.snoc b z₀) (fun j => (v j : ℝ) * s) :=
          fun s hs => hsnoc_meet s (himp s hs)
        have hsnoc_compat : compatTest (Fin.snoc A h) (Fin.snoc b z₀) v := by
          have hg' : 0 < gcdRows (List.ofFn (Fin.snoc A h)) v :=
            extendsPinned_pos_gcd hPinned (extendsPinned_snoc hext h z₀) v hv
          obtain ⟨h1', _, _⟩ := part1_main hD (Fin.snoc A h) (Fin.snoc b z₀) v hg'
          obtain ⟨t0, ht0_0, ht0_1, ht0_meet⟩ := h1.mpr hcompat
          exact h1'.mp ⟨t0, ht0_0, ht0_1, hsnoc_meet t0 ht0_meet⟩
        have hspec := Classical.choose_spec (hchild_ex h hnot_span z₀)
        rw [heval, heval_z]
        dsimp only [childZ]
        split_ifs
        exact hspec v hv hsnoc_compat hsnoc_imp
      · push Not at hex
        rw [evalTree_branchAnyWith_of_forall_not (List.ofFn A) cands childH (.leaf true) v hex]
        simp only [evalTree, true_iff]
        apply hM v hg hcompat
        intro f hf hnot_span
        have hmem : kernelFreq Open M f ∈ cands := by
          rw [Finset.mem_toList, Finset.mem_filter]
          exact ⟨Finset.mem_image_of_mem _ hf, hnot_span⟩
        have hnot_at := hex _ hmem
        simpa [atomTest, hne_nil] using hnot_at
    · refine ⟨.leaf false, fun v _ _ himp => ?_⟩
      simp only [evalTree, Bool.false_eq_true, false_iff]
      rintro ⟨s, _, hinside_s⟩
      apply hfeas
      refine ⟨fun j => Int.fract ((v j : ℝ) * s), hinside_s, ?_⟩
      exact meetEq_fract_of_trajectory A b v s (himp s hinside_s)

lemma part2_main {n a D : ℕ} (ha : 0 < a) (h2a : 2 * a < D) (face : Fin n → Fin 3) :
    ∃ (s : ℕ) (tests : Fin s → List (Fin n → ℤ) × (Fin n → ℤ))
      (accept : (Fin s → Bool) → Bool),
      ∀ (v : Fin n → ℤ), (∀ i, 0 < v i) →
        ∀ (bits : Fin s → Bool),
          (∀ i : Fin s, bits i = true ↔ atomTest (tests i).1 (tests i).2 v) →
          ((∃ t : ℝ, 0 < t ∧ inside a D face (fun j => Int.fract ((v j : ℝ) * t))) ↔
            accept bits = true) := by
  classical
  have hD : 0 < D := by omega
  have htree : ∃ t : DTree n, ∀ v : Fin n → ℤ, (∀ i, 0 < v i) →
      (evalTree t v = true ↔
        ∃ s : ℝ, 0 < s ∧ inside a D face (fun j => Int.fract ((v j : ℝ) * s))) := by
    by_cases hPinned : ∃ j₀ : Fin n, face j₀ ≠ 0
    · let pinnedList : List (Fin n) := (Finset.univ.filter (fun j : Fin n => face j ≠ 0)).toList
      let k₀ : ℕ := pinnedList.length
      let A₀ : Fin k₀ → Fin n → ℤ := fun i => Pi.single pinnedList[i] 1
      let b₀ : Fin k₀ → Fin D := fun i =>
        if face pinnedList[i] = 1 then ⟨a, by omega⟩ else ⟨D - a, by omega⟩
      have hext₀ : ExtendsPinned a D face k₀ A₀ b₀ := by
        intro j hfj
        have hj_mem : j ∈ pinnedList := by
          rw [Finset.mem_toList, Finset.mem_filter]
          exact ⟨Finset.mem_univ j, hfj⟩
        obtain ⟨idx, hidx, hj_eq⟩ := List.mem_iff_getElem.mp hj_mem
        refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
        · change Pi.single pinnedList[idx] 1 = Pi.single j 1
          rw [hj_eq]
        · change ((if face pinnedList[idx] = 1 then (⟨a, by omega⟩ : Fin D) else ⟨D - a, by omega⟩).val : ℝ) / (D : ℝ) = _
          rw [hj_eq]
          split_ifs with h1
          · rfl
          · have hle : a ≤ D := by omega
            have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_sub hle, sub_div, div_self hDne]
      have himp₀ : ∀ (v : Fin n → ℤ) (s : ℝ),
          inside a D face (fun j => Int.fract ((v j : ℝ) * s)) →
          meetEq k₀ A₀ b₀ (fun j => (v j : ℝ) * s) := by
        intro v s hs
        rw [meetEq_trajectory_iff]
        intro i
        set j := pinnedList[i]
        have hfj : face j ≠ 0 := by
          have hmem : j ∈ pinnedList := List.getElem_mem _
          rw [Finset.mem_toList, Finset.mem_filter] at hmem
          exact hmem.2
        have hdot_e : dot (A₀ i) v = v j := by
          dsimp only [A₀, j]; simp [dot, Pi.single_apply]
        rw [hdot_e]
        have hj_in := hs j
        simp only [hfj, ↓reduceIte] at hj_in
        rw [hj_in]
        dsimp only [b₀, j]
        split_ifs with h1
        · rfl
        · have hle : a ≤ D := by omega
          have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_sub hle, sub_div, div_self hDne]
      obtain ⟨t₀, ht₀⟩ := exists_tree_regimeB hD face hPinned (rowSpan A₀) k₀ A₀ b₀ rfl hext₀
      have hne_nil : List.ofFn A₀ ≠ [] := extendsPinned_ne_nil hPinned hext₀
      let L_D : List (Fin n → ℤ) := (List.ofFn A₀).map (fun r j => (D : ℤ) * r j)
      have hLD_ne_nil : L_D ≠ [] := by
        dsimp only [L_D]
        intro hnil
        exact hne_nil (List.map_eq_nil_iff.mp hnil)
      let compatList : List (List (Fin n → ℤ) × (Fin n → ℤ)) :=
        (List.finRange k₀).flatMap fun i =>
          (List.finRange k₀).map fun j =>
            (L_D, fun m => ((b₀ i).val : ℤ) * A₀ j m - ((b₀ j).val : ℤ) * A₀ i m)
      have hcompat_iff : ∀ v : Fin n → ℤ,
          (∀ p ∈ compatList, atomTest p.1 p.2 v) ↔ compatTest A₀ b₀ v := by
        intro v
        constructor
        · intro hall i j
          have hp := hall (L_D, fun m => ((b₀ i).val : ℤ) * A₀ j m - ((b₀ j).val : ℤ) * A₀ i m)
            (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
              List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
          simp only [atomTest, hLD_ne_nil, ↓reduceIte, L_D, gcdRows_scale,
            dot_sub_left, dot_smul_left, Nat.cast_mul] at hp
          exact hp
        · intro hc p hp
          rcases List.mem_flatMap.mp hp with ⟨i, _, hp'⟩
          rcases List.mem_map.mp hp' with ⟨j, _, rfl⟩
          simp only [atomTest, hLD_ne_nil, ↓reduceIte, L_D, gcdRows_scale,
            dot_sub_left, dot_smul_left, Nat.cast_mul]
          exact hc i j
      refine ⟨branchAll compatList t₀ (.leaf false), fun v hv => ?_⟩
      rw [evalTree_branchAll]
      split_ifs with hpass
      · exact ht₀ v hv ((hcompat_iff v).mp hpass) (himp₀ v)
      · have hc : ¬ compatTest A₀ b₀ v := fun h => hpass ((hcompat_iff v).mpr h)
        simp only [evalTree, Bool.false_eq_true, false_iff]
        rintro ⟨s, _, hs⟩
        have hs' : inside a D face (fun j => Int.fract ((v j : ℝ) * Int.fract s)) := by
          simpa only [fract_mul_fract_eq] using hs
        have hmeet' : meetEq k₀ A₀ b₀ (fun j => (v j : ℝ) * Int.fract s) := himp₀ v (Int.fract s) hs'
        have hg : 0 < gcdRows (List.ofFn A₀) v := extendsPinned_pos_gcd hPinned hext₀ v hv
        obtain ⟨h1, _, _⟩ := part1_main hD A₀ b₀ v hg
        exact hc (h1.mp ⟨Int.fract s, Int.fract_nonneg s, Int.fract_lt_one s, hmeet'⟩)
    · push Not at hPinned
      obtain ⟨t₀, ht₀⟩ := exists_tree_regimeA hD face hPinned (rowSpan (Fin.elim0 : Fin 0 → Fin n → ℤ))
        0 Fin.elim0 rfl
      refine ⟨t₀, fun v _ => ht₀ v (fun i => i.elim0)⟩
  obtain ⟨t, ht⟩ := htree
  obtain ⟨s, tests, accept, hcomp⟩ := compile_tree t
  refine ⟨s, tests, accept, fun v hv bits hbits => ?_⟩
  rw [hcomp v bits hbits]
  exact (ht v hv).symm

end DivisibilityTree

end Conjectures.LonelyRunner.ClosedFaceDivisibilityTreeAux

theorem Conjectures.LonelyRunner.ClosedFaceDivisibilityTree : (by
  classical
  exact ∀ (n a D : ℕ), 0 < n → 0 < a → 2 * a < D →
    let Row := Fin n → ℤ
    let dot : Row → Row → ℤ := fun h v => ∑ j, h j * v j
    let gcdRows : List Row → Row → ℕ := fun A v =>
      (A.map (fun h => (dot h v).natAbs)).foldl Nat.gcd 0
    let meetEq : (k : ℕ) → (Fin k → Row) → (Fin k → Fin D) → (Fin n → ℝ) → Prop :=
      fun k A b x => ∀ i : Fin k,
        Int.fract (∑ j, (A i j : ℝ) * x j) = ((b i).val : ℝ) / (D : ℝ)
    let inside : (Fin n → Fin 3) → (Fin n → ℝ) → Prop := fun face x =>
      ∀ j, if face j = 0 then (a : ℝ) / (D : ℝ) < x j ∧ x j < (1 : ℝ) - (a : ℝ) / (D : ℝ)
      else x j = (if face j = 1 then (a : ℝ) / (D : ℝ) else 1 - (a : ℝ) / (D : ℝ))
    (∀ (k : ℕ) (A : Fin k → Row) (b : Fin k → Fin D) (v : Row),
      let g := gcdRows (List.ofFn A) v
      let trajectory : ℝ → Fin n → ℝ := fun t j => (v j : ℝ) * t
      let test : Prop := ∀ i j : Fin k,
        (D : ℤ) * (g : ℤ) ∣
          ((b i).val : ℤ) * dot (A j) v - ((b j).val : ℤ) * dot (A i) v
      0 < g →
      ((∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ meetEq k A b (trajectory t)) ↔ test) ∧
      (test → ∃! c : Fin D, ∀ t : ℝ, 0 ≤ t → t < 1 →
        (meetEq k A b (trajectory t) ↔ ∃ j : Fin g,
          t = (((c.val : ℝ) / (D : ℝ)) + (j.val : ℝ)) / (g : ℝ))) ∧
      (test → ∀ h : Row, (g : ℤ) ∣ dot h v → ∃! z : Fin D,
        (∀ i : Fin k, (D : ℤ) * (g : ℤ) ∣
          (z.val : ℤ) * dot (A i) v - ((b i).val : ℤ) * dot h v) ∧
        (∀ t : ℝ, meetEq k A b (trajectory t) →
          Int.fract ((dot h v : ℝ) * t) = (z.val : ℝ) / (D : ℝ)))) ∧
    (∀ face : Fin n → Fin 3,
      (∀ (k : ℕ) (A : Fin k → Row) (b : Fin k → Fin D),
        (∃ x : Fin n → ℝ, inside face x ∧ meetEq k A b x) →
        ∃ x : Fin n → ℚ, inside face (fun j => (x j : ℝ)) ∧
          meetEq k A b (fun j => (x j : ℝ))) →
      ∃ (s : ℕ) (tests : Fin s → List Row × Row) (accept : (Fin s → Bool) → Bool),
        ∀ v : Row, (∀ i, 0 < v i) →
          let bits : Fin s → Bool := fun i =>
            decide (if (tests i).1 = [] then dot (tests i).2 v = 0
              else (gcdRows (tests i).1 v : ℤ) ∣ dot (tests i).2 v)
          ((∃ t : ℝ, 0 < t ∧ inside face (fun j => Int.fract ((v j : ℝ) * t))) ↔
            accept bits = true))) := by
  intro n a D hn ha h2a
  have hD : 0 < D := by omega
  dsimp only
  refine ⟨?_, ?_⟩
  · intro k A b v hg
    exact Conjectures.LonelyRunner.ClosedFaceDivisibilityTreeAux.part1_main hD A b v hg
  · intro face _
    obtain ⟨s, tests, accept, hspec⟩ :=
      Conjectures.LonelyRunner.ClosedFaceDivisibilityTreeAux.part2_main ha h2a face
    refine ⟨s, tests, accept, fun v hv => ?_⟩
    exact hspec v hv _ (fun i => Iff.of_eq decide_eq_true_eq)
