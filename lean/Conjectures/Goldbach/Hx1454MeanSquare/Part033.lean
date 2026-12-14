import Conjectures.Goldbach.Hx1454MeanSquare.Part002
import Conjectures.Goldbach.Hx1454MeanSquare.Part030
import Conjectures.Goldbach.Hx1454MeanSquare.Part032

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.RichLiftGraph -/
section
namespace HXMS19.RichLift

open Finset GraphBounds LiftGraph

noncomputable section

structure Grid (S B Y : ℝ) (X L : Finset ℕ) (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) where
  θ : ℕ → ℝ
  c : ℕ → ℝ
  scales : Scales S B Y
  labels : ∀ p ∈ L, Label S p
  kept : I ⊆ X ×ˢ L
  spacing : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 1 / Y ≤ err (θ i - θ j)
  centers : ∀ w ∈ I, c (g w) ∈ Set.Ico (0 : ℝ) 1
  radius : ∀ w ∈ I, err (w.2 * θ w.1 - c (g w)) ≤ 1 / (2 * 1024 * B)

variable {S B Y : ℝ} {X L : Finset ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
  {i j p q s t l f : ℕ} {x y z z' : ℕ × ℕ} {out : Row (ℕ × ℕ) ℕ}
  {r : ContactPath}

theorem edgeJ_reverse {α β : ℝ} (H : Scales S B Y)
    (he : |s * α - t * β - edgeJ s t α β| ≤ 3 / (1024 * Y)) :
    edgeJ t s β α = -edgeJ s t α β := by
  have hY : 1 ≤ Y := by
    rw [H.grid]
    exact one_le_mul_of_one_le_of_one_le H.one_le (H.one_le.trans H.bandwidth)
  have hs : 3 / (1024 * Y) < 1 / 2 := by
    rw [div_lt_iff₀ (by have := H.ypos; positivity)]
    linarith only [hY]
  obtain ⟨hl, hu⟩ := abs_lt.mp (he.trans_lt hs)
  apply round_eq_iff.mpr
  rw [Int.cast_neg]
  exact ⟨by linarith, by linarith⟩

namespace Grid

variable (D : Grid S B Y X L I g)

include D

theorem same_cell (hi : (i, s) ∈ I) (hj : (j, t) ∈ I) (he : g (i, s) = g (j, t)) :
    err (s * D.θ i - t * D.θ j) ≤ 1 / (1024 * B) := by
  have hb := D.scales.bpos
  have h₁ := D.radius _ hi
  rw [he] at h₁
  rw [← sub_sub_sub_cancel_right (s * D.θ i) (t * D.θ j) (D.c (g (j, t)))]
  exact (err_sub_le _ _).trans ((add_le_add h₁ (D.radius _ hj)).trans_eq (by field_simp; ring))

theorem twoCells : TwoCells I g := by
  intro i j p q hne hi hj hi' hj' he he'
  obtain ⟨hix, hp⟩ := mem_product.mp (D.kept hi)
  have hjx := (mem_product.mp (D.kept hj)).1
  have hq := (mem_product.mp (D.kept hi')).2
  by_contra hij
  exact (D.spacing i hix j hjx hij).not_gt (two_label_close D.scales
    (D.labels p hp) (D.labels q hq) hne (D.same_cell hi hj he) (D.same_cell hi' hj' he'))

theorem middle_unique (h : Supports I g L out) (hne : t ≠ l)
    (h₁ : (z, s, t) ∈ out x) (h₂ : (y, l, f) ∈ out z)
    (h₁' : (z', s, t) ∈ out x) (h₂' : (y, l, f) ∈ out z') : z = z' := by
  obtain ⟨_, _, _, _, _, a, b, e⟩ := h h₁
  obtain ⟨_, _, _, _, _, a', b', e'⟩ := h h₁'
  obtain ⟨_, _, _, c, d, _, _, u⟩ := h h₂
  obtain ⟨_, _, _, c', d', _, _, u'⟩ := h h₂'
  have ht := e.symm.trans e'
  have hl := u.trans u'.symm
  exact Prod.ext
    (D.twoCells hne a a' c c' (congrArg Prod.fst ht) (congrArg Prod.fst hl))
    (D.twoCells hne b b' d d' (congrArg Prod.snd ht) (congrArg Prod.snd hl))

def angle (h : p.Coprime q) (x : ℕ × ℕ) : ℝ :=
  lift h (D.θ x.1) (D.θ x.2) (D.c (g (x.1, p)))

theorem angle_mem (h : p.Coprime q) (hx : x ∈ vertices X I g (p, q)) :
    D.angle h x ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨_, _, a, b, _⟩ := mem_vertices.mp hx
  exact lift_mem (D.labels p (mem_product.mp (D.kept a)).2).prime.pos
    (D.labels q (mem_product.mp (D.kept b)).2).prime.pos h _ _ (D.centers _ a)

theorem projects (h : p.Coprime q) (hx : x ∈ vertices X I g (p, q)) :
    Projects Y p q (D.θ x.1) (D.θ x.2) (D.angle h x) := by
  obtain ⟨_, _, a, b, e⟩ := mem_vertices.mp hx
  have hb := D.radius _ b
  rw [← e] at hb
  exact crt_lift D.scales (D.labels p (mem_product.mp (D.kept a)).2)
    (D.labels q (mem_product.mp (D.kept b)).2) h (D.radius _ a) hb

theorem edge (h : p.Coprime q) (hr : Supports I g L out)
    (hx : x ∈ vertices X I g (p, q)) (hz : z ∈ vertices X I g (p, q))
    (he : (z, s, t) ∈ out x) :
    |s * D.angle h x - t * D.angle h z - edgeJ s t (D.angle h x) (D.angle h z)| ≤
      3 / (1024 * Y) := by
  obtain ⟨_, _, a, b, _⟩ := mem_vertices.mp hx
  obtain ⟨hs, ht, _, x₁, x₂, z₁, z₂, e⟩ := hr he
  exact edge_error D.scales (D.labels p (mem_product.mp (D.kept a)).2)
    (D.labels q (mem_product.mp (D.kept b)).2) h (D.labels s hs) (D.labels t ht)
    (D.projects h hx) (D.projects h hz)
    (D.same_cell x₁ z₁ (congrArg Prod.fst e)) (D.same_cell x₂ z₂ (congrArg Prod.snd e))

def J (h : p.Coprime q) (r : ContactPath) : ℤ :=
  r.l * edgeJ r.s r.t (D.angle h r.x) (D.angle h r.z) +
    r.t * edgeJ r.l r.f (D.angle h r.z) (D.angle h r.y)

theorem path (h : p.Coprime q) (hs : Supports I g L out) (hr : InRow out r)
    (hx : r.x ∈ vertices X I g (p, q)) (hz : r.z ∈ vertices X I g (p, q))
    (hy : r.y ∈ vertices X I g (p, q)) :
    |((products r).1 : ℝ) * D.angle h r.x - (products r).2 * D.angle h r.y - D.J h r| ≤
      12 / (1024 * B) := by
  obtain ⟨_, ht, hl, _⟩ := hs.labels hr
  exact path_error D.scales (D.labels _ ht) (D.labels _ hl) (D.edge h hs hx hz hr.1)
    (D.edge h hs hz hy hr.2.2.1)

end Grid

end

end HXMS19.RichLift
end

/- Goldbach19.RichDen -/
section
namespace HXMS19.RichDen

open Finset

noncomputable def W (A α : ℝ) (q h : ℤ) : ℝ :=
  (q : ℝ) + |A * ((q : ℝ) * α - h)|

variable {A α L P S Y : ℝ} {q h k u d : ℤ}

theorem le_W (A α : ℝ) (q h : ℤ) : (q : ℝ) ≤ W A α q h :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem W_pos (A α : ℝ) (h : ℤ) (hq : 0 < q) : 0 < W A α q h :=
  lt_of_lt_of_le (by exact_mod_cast hq) (le_W ..)

theorem W_mul (A α : ℝ) (q h : ℤ) (hd : 0 < d) :
    W A α (q * d) (h * d) = W A α q h * d := by
  unfold W
  push_cast
  rw [show A * (q * (d : ℝ) * α - h * (d : ℝ)) = A * (q * α - h) * d by ring,
    abs_mul, abs_of_pos (show 0 < (d : ℝ) by exact_mod_cast hd), add_mul]

theorem det_bound (hA : 0 < A) (α : ℝ) (hk : 0 < k) (hq : 0 < q) (u h : ℤ) :
    A * |((k * h - u * q : ℤ) : ℝ)| ≤ W A α k u * W A α q h := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  conv_lhs => rw [← abs_of_pos hA, ← abs_mul]
  push_cast
  rw [show A * (k * (h : ℝ) - u * (q : ℝ)) =
    q * (A * (k * α - u)) - k * (A * (q * α - h)) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul (q : ℝ), abs_mul (k : ℝ), abs_of_pos hq', abs_of_pos hk']
  unfold W
  nlinarith only [mul_nonneg hk'.le hq'.le,
    mul_nonneg (abs_nonneg (A * (k * α - u))) (abs_nonneg (A * (q * α - h)))]

private theorem int_zero {z : ℤ} (hA : 0 < A) (hz : A * |(z : ℝ)| < A) : z = 0 := by
  have h1 : |(z : ℝ)| < 1 := (mul_lt_mul_iff_right₀ hA).mp (by simpa using hz)
  have : |z| < 1 := by exact_mod_cast h1
  obtain ⟨_, _⟩ := abs_lt.mp this
  omega

theorem numerator_unique (hA : 0 < A) (hn : 2 * L < A) (hq : 0 < q)
    (hw : W A α q h ≤ L) (hw' : W A α q u ≤ L) : h = u := by
  apply sub_eq_zero.mp
  apply int_zero hA
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  conv_lhs => rw [← abs_of_pos hA, ← abs_mul, Int.cast_sub]
  rw [show A * ((h : ℝ) - u) = A * (q * α - u) - A * (q * α - h) by ring]
  apply lt_of_le_of_lt (abs_sub _ _)
  unfold W at hw hw'
  linarith

theorem reduce (hq : 0 < q) (h : ℤ) :
    ∃ d k u : ℤ, 0 < d ∧ 0 < k ∧ IsCoprime k u ∧ q = k * d ∧ h = u * d := by
  obtain ⟨g, a, b, hg, hab, ha, hb⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left h hq.ne')
  have hg' : 0 < (g : ℤ) := by exact_mod_cast hg
  refine ⟨g, a, b, hg', ?_, Int.isCoprime_iff_gcd_eq_one.mpr hab, ha, hb⟩
  apply (mul_lt_mul_iff_left₀ hg').mp
  simpa only [zero_mul, ← ha] using hq

private theorem block_inj {a b c e : ℤ} (hk : 0 < k) (hku : IsCoprime k u)
    (hb : (a - 1) / k = (c - 1) / k) (he : k * b - u * a = k * e - u * c) : a = c := by
  obtain ⟨m, ⟨hm, _⟩, _⟩ := PathArithmetic.determinant_fiber hku he
  have ha := (Int.le_ediv_iff_mul_le hk).mp (le_refl ((a - 1) / k))
  have hc := (Int.le_ediv_iff_mul_le hk).mp hb.le
  have ha' := (Int.ediv_lt_iff_lt_mul hk).mp (show (a - 1) / k < (a - 1) / k + 1 by omega)
  have hc' := (Int.ediv_lt_iff_lt_mul hk).mp (show (c - 1) / k < (a - 1) / k + 1 by omega)
  rw [add_mul, one_mul] at ha' hc'
  have : a - c = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show k ∣ a - c from ⟨m, hm⟩)
    (by omega)
  omega

private theorem card_blocks (T : Finset ℤ) (f : ℤ → ℤ) (hA : 0 < A)
    (hd : 0 < d) (hk : 0 < k) (hku : IsCoprime k u) (href : W A α k u * d ≤ L)
    (ht : ∀ q ∈ T, 0 < q ∧ q ≤ k * d ∧ W A α q (f q) ≤ L) :
    (T.card : ℝ) ≤ d + 2 * L ^ 2 / A := by
  let R := L ^ 2 / (A * d)
  let F (q : ℤ) := ((q - 1) / k, k * f q - u * q)
  let box := Ico (0 : ℤ) d ×ˢ Icc (-⌊R⌋) ⌊R⌋
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hR : 0 ≤ R := by unfold R; positivity
  have hm : Set.MapsTo F (T : Set ℤ) (box : Set (ℤ × ℤ)) := by
    intro q hq
    obtain ⟨hq0, hq1, hw⟩ := ht q hq
    apply mem_product.mpr
    refine ⟨mem_Ico.mpr ⟨(Int.le_ediv_iff_mul_le hk).mpr (by omega),
      (Int.ediv_lt_iff_lt_mul hk).mpr (by rw [mul_comm d]; omega)⟩, ?_⟩
    apply mem_Icc.mpr
    apply abs_le.mp
    apply Int.le_floor.mpr
    change ((|k * f q - u * q| : ℤ) : ℝ) ≤ R
    rw [Int.cast_abs]
    apply (le_div_iff₀ (mul_pos hA hd')).mpr
    calc
      _ = A * |((k * f q - u * q : ℤ) : ℝ)| * d := by ring
      _ ≤ W A α k u * W A α q (f q) * d :=
        mul_le_mul_of_nonneg_right (det_bound hA α hk hq0 u (f q)) hd'.le
      _ = (W A α k u * d) * W A α q (f q) := by ring
      _ ≤ L ^ 2 := by
        rw [sq]
        exact mul_le_mul href hw (W_pos _ _ _ hq0).le ((W_pos _ _ _ hq0).le.trans hw)
  have hi : Set.InjOn F (T : Set ℤ) := by
    intro a _ c _ he
    exact block_inj hk hku (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hf : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  have hbox : (box.card : ℤ) = d * (1 + 2 * ⌊R⌋) := by
    unfold box
    rw [card_product, Nat.cast_mul, Int.card_Ico_of_le _ _ hd.le, Int.card_Icc_of_le _ _ (by omega)]
    ring
  have ht' : (T.card : ℤ) ≤ d * (1 + 2 * ⌊R⌋) := hbox ▸
    Nat.cast_le.mpr (card_le_card_of_injOn F hm hi)
  calc
    (T.card : ℝ) ≤ d * (1 + 2 * (⌊R⌋ : ℝ)) := by exact_mod_cast ht'
    _ ≤ d * (1 + 2 * R) := by gcongr; exact Int.floor_le R
    _ = _ := by unfold R; field_simp

theorem card_denominators (T : Finset ℤ) (hA : 0 < A) (hP : 0 < P) (hL : 0 ≤ L)
    (height : ∀ k u : ℤ, 0 < k → P / 3 ≤ W A α k u)
    (ht : ∀ q ∈ T, 0 < q ∧ ∃ h : ℤ, W A α q h ≤ L) :
    (T.card : ℝ) ≤ 3 * L / P + 2 * L ^ 2 / A := by
  rcases T.eq_empty_or_nonempty with he | hn
  · rw [he, card_empty, Nat.cast_zero]; positivity
  choose! f hf using fun q hq => (ht q hq).2
  let r := T.max' hn
  have hr : r ∈ T := T.max'_mem hn
  obtain ⟨d, k, u, hd, hk, hku, hrd, hfd⟩ := reduce (ht r hr).1 (f r)
  have href : W A α k u * d ≤ L := by
    rw [← W_mul _ _ _ _ hd, ← hrd, ← hfd]
    exact hf r hr
  have hdL : (d : ℝ) ≤ 3 * L / P := by
    apply (le_div_iff₀ hP).mpr
    have hh := mul_le_mul_of_nonneg_right (height k u hk) (show 0 ≤ (d : ℝ) by positivity)
    linarith only [hh, href]
  refine (card_blocks T f hA hd hk hku href ?_).trans (add_le_add_left hdL _)
  intro q hq
  exact ⟨(ht q hq).1, hrd ▸ (show q ≤ r from T.le_max' q hq), hf q hq⟩

theorem card_reduced (T : Finset ℤ) (hA : 0 < A)
    (ht : ∀ q ∈ T, 0 < q ∧ ∃ h : ℤ, IsCoprime h q ∧ W A α q h ≤ L) :
    (T.card : ℝ) ≤ 1 + 2 * L ^ 2 / A := by
  rcases T.eq_empty_or_nonempty with he | hn
  · rw [he, card_empty, Nat.cast_zero]; positivity
  choose! f hf using fun q hq => (ht q hq).2
  let r := T.max' hn
  have hr : r ∈ T := T.max'_mem hn
  have h := card_blocks (L := L) (α := α) T f hA (show (0 : ℤ) < 1 by norm_num)
    (ht r hr).1 (hf r hr).1.symm (by simpa using (hf r hr).2) (by
      intro q hq
      exact ⟨(ht q hq).1, by simpa using (show q ≤ r from T.le_max' q hq), (hf q hq).2⟩)
  simpa using h

theorem small_unique (hL : L ^ 2 < A) (hk : 0 < k) (hq : 0 < q)
    (hku : IsCoprime u k) (hqh : IsCoprime h q)
    (hu : W A α k u ≤ L) (hw : W A α q h ≤ L) : k = q ∧ u = h := by
  have hA := (sq_nonneg L).trans_lt hL
  have he : k * h - u * q = 0 := by
    apply int_zero hA
    apply lt_of_le_of_lt (det_bound hA α hk hq u h)
    apply lt_of_le_of_lt _ hL
    rw [sq]
    exact mul_le_mul hu hw (W_pos _ _ _ hq).le ((W_pos _ _ _ hq).le.trans hw)
  apply PathArithmetic.positive_primitive_unique hku.symm hqh.symm hk hq
  rw [mul_comm q, sub_eq_zero.mp he]

theorem card_small (T : Finset ℤ) (hL : L ^ 2 < A)
    (ht : ∀ q ∈ T, 0 < q ∧ ∃ h : ℤ, IsCoprime h q ∧ W A α q h ≤ L) : T.card ≤ 1 := by
  apply card_le_one.mpr
  intro k hk q hq
  obtain ⟨hk0, u, hku, hu⟩ := ht k hk
  obtain ⟨hq0, h, hqh, hw⟩ := ht q hq
  exact (small_unique hL hk0 hq0 hku hqh hu hw).1

theorem cubic_threshold (hS : 0 ≤ S) (hY : S ^ 5 ≤ Y) (hA : Y * S < A) :
    (S ^ 3) ^ 2 < A := by
  apply lt_of_le_of_lt _ hA
  convert mul_le_mul_of_nonneg_right hY hS using 1
  ring

end HXMS19.RichDen
end

/- Goldbach19.ActualFiber -/
section
namespace HXMS19.Actual

open RichLift LiftGraph Finset

private theorem shifted_weight {B c : ℝ} {p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (K : ℕ) (q b : ℤ) :
    RichDen.W B c q ((p : ℤ) * r * b - q * K) =
      RichDen.W (B * p * r) ((c + K) / ((p : ℝ) * r)) q b := by
  unfold RichDen.W
  push_cast
  congr 2
  field_simp
  ring

private theorem residue_eq {p r : ℕ} {q k d u a b m n : ℤ} (h : p.Coprime r)
    (hd : 0 < d) (hku : IsCoprime k u) (he : q = k * d) (hu : (r : ℤ) = u * d)
    (hm : Int.ModEq p m n) (hw : (p : ℤ) * r * a - q * m = (p : ℤ) * r * b - q * n)
    (hb : m / ((p : ℤ) * u) = n / ((p : ℤ) * u)) : m = n := by
  have hdiv : u ∣ m - n := by
    apply hku.symm.dvd_of_dvd_mul_left
    refine ⟨(p : ℤ) * (a - b), ?_⟩
    apply mul_right_cancel₀ hd.ne'
    rw [he, hu] at hw
    linear_combination -hw
  have hpu : IsCoprime (p : ℤ) u := h.isCoprime.of_isCoprime_of_dvd_right ⟨d, hu⟩
  have hrem : n % ((p : ℤ) * u) = m % ((p : ℤ) * u) :=
    Int.modEq_iff_dvd.mpr (hpu.mul_dvd (Int.modEq_iff_dvd.mp hm.symm) hdiv)
  rw [← Int.emod_add_mul_ediv m ((p : ℤ) * u), ← hrem, hb, Int.emod_add_mul_ediv]

theorem fiber_bound {S B Y L : ℝ} {J A : Finset ℕ} {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ}
    {p r : ℕ} {q k d u : ℤ} (D : Grid S B Y J A I g)
    (hp : p ∈ A) (hr : r ∈ A) (h : p.Coprime r) (hq : 0 < q)
    (hd : 0 < d) (hku : IsCoprime k u) (he : q = k * d) (hu : (r : ℤ) = u * d)
    (hl : 2 * L < B) (T : Finset (ℕ × ℕ)) (i : ℕ)
    (hT : ∀ x ∈ T, x ∈ vertices J I g (p, r) ∧ x.1 = i ∧
      ∃ b : ℤ, RichDen.W (B * p * r) (D.angle h x) q b ≤ L) : T.card ≤ d.toNat := by
  have hp0 := (D.labels p hp).prime.pos
  have hr0 := (D.labels r hr).prime.pos
  have hu0 : 0 < u := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [zero_mul, ← hu]
    exact_mod_cast hr0
  have hpu : 0 < (p : ℤ) * u := mul_pos (by exact_mod_cast hp0) hu0
  let c := D.c (g (i, p))
  let m := round (p * D.θ i - c)
  let n (x : ℕ × ℕ) := round (r * D.θ x.2 - c)
  let K (x : ℕ × ℕ) := residue h m (n x)
  have hcrt (x) := crt hp0 hr0 h m (n x)
  have ha (x : ℕ × ℕ) (hx : x.1 = i) : D.angle h x = (c + K x) / ((p : ℝ) * r) := by
    simp only [Grid.angle, RichLift.lift, hx, K, m, n, c]
  let F (x : ℕ × ℕ) := (K x : ℤ) / ((p : ℤ) * u)
  have hm : Set.MapsTo F (T : Set (ℕ × ℕ)) (Ico (0 : ℤ) d : Finset ℤ) := by
    intro x _
    apply mem_Ico.mpr
    refine ⟨(Int.le_ediv_iff_mul_le hpu).mpr (by rw [zero_mul]; exact Int.natCast_nonneg _),
      (Int.ediv_lt_iff_lt_mul hpu).mpr ?_⟩
    have hk : (K x : ℤ) < (p : ℤ) * r := by exact_mod_cast (hcrt x).1
    rw [hu] at hk
    exact hk.trans_eq (by ring)
  have hi : Set.InjOn F (T : Set (ℕ × ℕ)) := by
    intro x hx y hy hf
    obtain ⟨vx, ix, a, hxa⟩ := hT x hx
    obtain ⟨vy, iy, b, hyb⟩ := hT y hy
    rw [ha x ix, ← shifted_weight hp0 hr0] at hxa
    rw [ha y iy, ← shifted_weight hp0 hr0] at hyb
    have hw := RichDen.numerator_unique D.scales.bpos hl hq hxa hyb
    have hk : K x = K y := Int.ofNat_inj.mp (residue_eq h hd hku he hu
      ((hcrt x).2.1.trans (hcrt y).2.1.symm) hw hf)
    have heq : D.angle h x = D.angle h y := by rw [ha x ix, ha y iy, hk]
    refine Prod.ext (ix.trans iy.symm) ?_
    by_contra hne
    apply (D.spacing _ (mem_vertices.mp vx).1.2 _ (mem_vertices.mp vy).1.2 hne).not_gt
    have hx' := (D.projects h vx).right
    rw [heq] at hx'
    rw [← sub_sub_sub_cancel_right (D.θ x.2) (D.θ y.2) (p * D.angle h y)]
    refine (err_sub_le _ _).trans_lt ((add_le_add hx' (D.projects h vy).right).trans_lt ?_)
    have := D.scales.ypos
    field_simp
    norm_num
  simpa only [Int.card_Ico, sub_zero] using card_le_card_of_injOn F hm hi

end HXMS19.Actual
end

/- Goldbach19.ActualProject -/
section
namespace HXMS19.Actual

open RichLift LiftGraph Finset

theorem project_weight {S B Y θ α : ℝ} {p r : ℕ} {q k d u : ℤ}
    (hs : Scales S B Y) (hp : Label S p) (hr : Label S r)
    (ht : err (θ - r * α) ≤ 1 / (2 * 1024 * Y))
    (hk : 0 < k) (hd : 0 < d) (hq : q = k * d) (hu : (r : ℤ) = u * d) (h : ℤ) :
    (k : ℝ) + Y * err ((k : ℝ) * θ) ≤
      (3 / 2) * RichDen.W (B * p * r) α q h / d := by
  have hy := hs.ypos
  have hr' := hs.spos.trans_le hr.lower
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq' : (q : ℝ) = k * (d : ℝ) := by exact_mod_cast hq
  have hu' : (r : ℝ) = u * (d : ℝ) := by exact_mod_cast hu
  have hq0 : 0 < (q : ℝ) := by rw [hq']; exact mul_pos (by exact_mod_cast hk) hd'
  have hA : Y * (r : ℝ) ≤ B * p * r := by
    rw [hs.grid, mul_comm S]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.lower hs.bpos.le) hr'.le
  have he : Y * err (θ - r * α) ≤ 1 / 2 := by
    apply (mul_le_mul_of_nonneg_left ht hy.le).trans
    field_simp
    norm_num
  let n := round (θ - r * α)
  have hb : Y * ((d : ℝ) * err (k * θ)) ≤
      (q : ℝ) / 2 + |B * p * r * (q * α - h)| := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (round_le (k * θ) (k * n + u * h)) hd'.le) hy.le).trans
    rw [← abs_of_pos hd', ← abs_mul, show (d : ℝ) * (k * θ - ((k * n + u * h : ℤ) : ℝ)) =
        q * (θ - r * α - n) + r * (q * α - h) by rw [hq', hu']; push_cast; ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hy.le).trans
    rw [mul_add, abs_mul (q : ℝ), abs_mul (r : ℝ), abs_mul (B * (p : ℝ) * r),
      abs_of_pos hq0, abs_of_pos hr', abs_of_pos ((mul_pos hy hr').trans_le hA),
      mul_left_comm Y, ← mul_assoc Y (r : ℝ)]
    exact add_le_add ((mul_le_mul_of_nonneg_left he hq0.le).trans_eq (by ring))
      (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
  rw [le_div_iff₀ hd', add_mul, ← hq', mul_assoc Y, mul_comm (err _)]
  unfold RichDen.W
  linarith only [hb, abs_nonneg (B * p * r * (q * α - h))]

end HXMS19.Actual
end

/- Goldbach19.RichDenVertex -/
section
namespace HXMS19.RichDen

open Finset

variable {Y A P G L α β θ φ ψ : ℝ} {p r : ℕ} {q h k u d n m : ℤ}

private theorem projected_error (hY : 0 < Y) (hA : Y * r ≤ A) (hq : 0 < q)
    (hp : |θ - r * α - n| ≤ 1 / (2 * 1024 * Y)) (h : ℤ) :
    Y * |q * θ - (((r : ℤ) * h + q * n : ℤ) : ℝ)| ≤
      q / 2 + |A * (q * α - h)| := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hA' := (mul_nonneg hY.le (Nat.cast_nonneg _)).trans hA
  have hp' : Y * |θ - r * α - n| ≤ 1 / 2 := by
    apply (mul_le_mul_of_nonneg_left hp hY.le).trans
    field_simp
    norm_num
  push_cast
  rw [show q * θ - (r * (h : ℝ) + q * (n : ℝ)) =
    q * (θ - r * α - n) + r * (q * α - h) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hY.le).trans
  rw [mul_add, abs_mul, abs_mul (r : ℝ), abs_mul A, abs_of_pos hq',
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r), abs_of_nonneg hA', mul_left_comm Y,
    ← mul_assoc Y (r : ℝ)]
  exact add_le_add ((mul_le_mul_of_nonneg_left hp' hq'.le).trans_eq (by ring))
    (mul_le_mul_of_nonneg_right hA (abs_nonneg _))

theorem lifted_height (hY : 0 < Y) (hA : Y * r ≤ A)
    (hp : |θ - r * α - round (θ - r * α)| ≤ 1 / (2 * 1024 * Y))
    (height : ∀ q : ℤ, 0 < q → P / 2 ≤ q + Y * |q * θ - round (q * θ)|) :
    ∀ q h : ℤ, 0 < q → P / 3 ≤ W A α q h := by
  intro q h hq
  have hh := (mul_le_mul_of_nonneg_left (round_le _ _) hY.le).trans
    (projected_error hY hA hq hp h)
  unfold W
  linarith only [height q hq, hh, abs_nonneg (A * (q * α - h))]

private theorem second_close (hY : 0 < Y) (hpr : (p : ℝ) ≤ 2 * r)
    (h₁ : |θ - r * α - n| ≤ 1 / (2 * 1024 * Y))
    (h₂ : |θ - r * β - m| ≤ 1 / (2 * 1024 * Y))
    (h₃ : |φ - p * α - round (φ - p * α)| ≤ 1 / (2 * 1024 * Y))
    (h₄ : |ψ - p * β - round (ψ - p * β)| ≤ 1 / (2 * 1024 * Y))
    (hnm : (r : ℤ) ∣ n - m) : |φ - ψ - round (φ - ψ)| < 1 / Y := by
  obtain ⟨w, hw⟩ := hnm
  have hw' : (n : ℝ) - m = r * (w : ℝ) := by exact_mod_cast hw
  let e := 1 / (2 * 1024 * Y)
  have hdiff : (r : ℝ) * |α - β + w| ≤ e + e := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r), ← abs_mul]
    rw [show (r : ℝ) * (α - β + w) = (θ - r * β - m) - (θ - r * α - n) by
        linear_combination -hw']
    exact (abs_sub _ _).trans (add_le_add h₂ h₁)
  have hdiff' : (p : ℝ) * |α - β + w| ≤ 2 * (e + e) := by
    apply (mul_le_mul_of_nonneg_right hpr (abs_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiff (by norm_num)
  let a := round (φ - p * α)
  let b := round (ψ - p * β)
  refine (round_le _ (a - b - (p : ℤ) * w)).trans_lt ?_
  push_cast
  rw [show φ - ψ - (a - (b : ℝ) - p * (w : ℝ)) =
    ((φ - p * α - a) - (ψ - p * β - b)) + p * (α - β + w) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul (p : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
  apply lt_of_le_of_lt (add_le_add ((abs_sub _ _).trans (add_le_add h₃ h₄)) hdiff')
  unfold e
  field_simp
  norm_num

private theorem recover_residue {a b : ℤ} (hu : 0 < u) (hku : IsCoprime k u)
    (hr : (r : ℤ) = u * d) (hj : u * a + k * n = u * b + k * m)
    (he : n / u % d = m / u % d) : (r : ℤ) ∣ n - m := by
  have hdiv : u ∣ n - m := hku.symm.dvd_of_dvd_mul_left
    (show u ∣ k * (n - m) from ⟨b - a, by linear_combination hj⟩)
  obtain ⟨z, hz⟩ := hdiv
  have hd : d ∣ n / u - m / u :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  rw [show n = m + u * z by omega, Int.add_mul_ediv_left _ _ hu.ne', add_sub_cancel_left] at hd
  rw [hr, hz]
  exact mul_dvd_mul_left u hd

private theorem folded_round (hY : 0 < Y) (hA : Y * r ≤ A) (hq : 0 < q)
    (hd : 0 < d) (hqk : q = k * d) (hru : (r : ℤ) = u * d) (hL : 2 * L < Y)
    (hp : |θ - r * α - n| ≤ 1 / (2 * 1024 * Y)) (hw : W A α q h ≤ L) :
    round (k * θ) = u * h + k * n ∧
      |k * θ - round (k * θ)| ≤ L / d / Y := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have hd0 := zero_lt_one.trans_le hd'
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsmall : L / d / Y < (1 : ℝ) / 2 := by
    have hL' := (W_pos _ _ _ hq).le.trans hw
    rw [div_lt_iff₀ hY]
    exact (div_le_self hL' hd').trans_lt (by linarith)
  have hb : |k * θ - ((u * h + k * n : ℤ) : ℝ)| ≤ L / d / Y := by
    rw [le_div_iff₀ hY, le_div_iff₀ hd0, mul_comm _ Y, mul_assoc, ← abs_of_pos hd0, ← abs_mul]
    have hh : Y * |q * θ - (((r : ℤ) * h + q * n : ℤ) : ℝ)| ≤ L := by
      unfold W at hw
      linarith only [projected_error hY hA hq hp h, hw, hq']
    apply le_trans _ hh
    apply le_of_eq
    rw [hqk, hru]
    push_cast
    ring_nf
  have he : round (k * θ) = u * h + k * n := by
    obtain ⟨ha, hb'⟩ := abs_lt.mp (hb.trans_lt hsmall)
    exact round_eq_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨he, (round_le _ _).trans hb⟩

open scoped Classical in

def Folded (J : Finset ℕ) (θ : ℕ → ℝ) (Y G : ℝ) : Prop :=
  ∀ k : ℤ, 0 < k → (k : ℝ) ≤ Y → ∀ b : ℝ, 0 ≤ b →
    ((J.filter fun i => |k * θ i - round (k * θ i)| ≤ b).card : ℝ) ≤
      G * (k + Y * b) / 4

variable {J : Finset ℕ} {T : Finset (ℕ × ℕ)} {angle : ℕ → ℝ} {lift : ℕ × ℕ → ℝ}

theorem card_vertices (hY : 0 < Y) (hG : 0 ≤ G) (hA : Y * r ≤ A)
    (hr : 0 < r) (hpr : (p : ℝ) ≤ 2 * r) (hL : 0 ≤ L) (hLY : 2 * L < Y)
    (hfold : Folded J angle Y G)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 1 / Y ≤ |angle i - angle j - round (angle i - angle j)|)
    (hsub : T ⊆ J ×ˢ J)
    (hl : ∀ x ∈ T, |angle x.1 - r * lift x - round (angle x.1 - r * lift x)| ≤
      1 / (2 * 1024 * Y))
    (ht : ∀ x ∈ T, |angle x.2 - p * lift x - round (angle x.2 - p * lift x)| ≤
      1 / (2 * 1024 * Y))
    (hq : 0 < q) (hw : ∀ x ∈ T, ∃ h : ℤ, W A (lift x) q h ≤ L) :
    (T.card : ℝ) ≤ G * L / 2 := by
  classical
  rcases T.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, card_empty, Nat.cast_zero]; positivity
  choose! f hf using hw
  obtain ⟨d, k, u, hd, hk, hku, hqk, hru⟩ := reduce hq (r : ℤ)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have hd0 := zero_lt_one.trans_le hd'
  have hu : 0 < u := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [zero_mul, ← hru]; exact_mod_cast hr
  have hkL : (k : ℝ) ≤ L / d := by
    rw [le_div_iff₀ hd0, ← Int.cast_mul, ← hqk]
    exact (le_W ..).trans (hf x₀ hx₀)
  let b : ℝ := L / d / Y
  let I := J.filter fun i => |k * angle i - round (k * angle i)| ≤ b
  let box : Finset (ℕ × ℤ) := I ×ˢ Ico (0 : ℤ) d
  let n (x : ℕ × ℕ) := round (angle x.1 - r * lift x)
  let enc (x : ℕ × ℕ) := (x.1, n x / u % d)
  have hround (x) (hx : x ∈ T) := folded_round hY hA hq hd hqk hru hLY (hl x hx) (hf x hx)
  have hm : Set.MapsTo enc (T : Set (ℕ × ℕ)) (box : Set (ℕ × ℤ)) := by
    intro x hx
    change (x.1, n x / u % d) ∈ I ×ˢ Ico (0 : ℤ) d
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (hsub hx)).1, (hround x hx).2⟩,
      mem_Ico.mpr ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩⟩
  have hi : Set.InjOn enc (T : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have hxy := congrArg Prod.fst he
    change x.1 = y.1 at hxy
    have hj : u * f x + k * n x = u * f y + k * n y := by
      exact (hround x hx).1.symm.trans ((congrArg (fun i => round (k * angle i)) hxy).trans
        (hround y hy).1)
    have hn := recover_residue hu hku hru hj (congrArg Prod.snd he)
    refine Prod.ext hxy ?_
    by_contra hne
    have hsep' := hsep _ (mem_product.mp (hsub hx)).2 _ (mem_product.mp (hsub hy)).2 hne
    have hy' : |angle x.1 - r * lift y - n y| ≤ 1 / (2 * 1024 * Y) := by
      rw [hxy]; exact hl y hy
    exact hsep'.not_gt (second_close hY hpr (hl x hx) hy' (ht x hx) (ht y hy) hn)
  have hc : (T.card : ℤ) ≤ (I.card : ℤ) * d := by
    have hb := Nat.cast_le (α := ℤ) |>.mpr (card_le_card_of_injOn enc hm hi)
    rwa [show box = I ×ˢ Ico (0 : ℤ) d from rfl, card_product, Nat.cast_mul,
      Int.card_Ico_of_le _ _ hd.le, sub_zero] at hb
  have hkY := hkL.trans ((div_le_self hL hd').trans (show L ≤ Y by linarith))
  have hb : (I.card : ℝ) ≤ G * (k + Y * b) / 4 := hfold k hk hkY b (by unfold b; positivity)
  calc
    (T.card : ℝ) ≤ (I.card : ℝ) * d := by exact_mod_cast hc
    _ ≤ G * (k + Y * b) / 4 * d := mul_le_mul_of_nonneg_right hb hd0.le
    _ ≤ G * (L / d + Y * b) / 4 * d := by gcongr
    _ = G * L / 2 := by unfold b; field_simp; ring

end HXMS19.RichDen
end
