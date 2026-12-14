import Mathlib

namespace QuadClip

private noncomputable def path (t x y z : ℝ) : ℝ :=
  min t (x * (1 - y)) + min t (y * (1 - z))

private noncomputable def total (t : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  ∑ i, min t (u i * (1 - u (i + 1)))

private theorem expand (t : ℝ) (u : Fin 4 → ℝ) :
    total t u = path t (u 0) (u 1) (u 2) + path t (u 2) (u 3) (u 0) := by
  unfold total path
  rw [Fin.sum_univ_four]
  exact add_assoc _ _ _

private theorem path_le (t x y z : ℝ) : path t x y z ≤ t + t := by
  exact add_le_add (min_le_left _ _) (min_le_left _ _)

private theorem path_start {t x y z : ℝ} (hy : 0 ≤ y) (hxz : 1 ≤ x + z) :
    path t x y z ≤ x := by
  unfold path
  have h := add_le_add (min_le_right t (x * (1 - y))) (min_le_right t (y * (1 - z)))
  nlinarith only [h, mul_nonneg hy (sub_nonneg.mpr hxz)]

private theorem path_peak {t x y z d : ℝ} (hz : z ≤ 1) (hxz : 1 ≤ x + z)
    (hd : x * (1 - d) = t) :
    path t x y z ≤ t + min t (d * (1 - z)) := by
  rw [← min_add_add_left t t (d * (1 - z))]
  refine le_min (path_le _ _ _ _) ?_
  unfold path
  rcases le_total y d with h | h
  · exact add_le_add (min_le_left _ _)
      ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz)))
  · have h' := add_le_add (min_le_right t (x * (1 - y))) (min_le_right t (y * (1 - z)))
    nlinarith only [hd, h', mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxz)]

private theorem short_side {t x y z w A B : ℝ}
    (ht : 0 ≤ t) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : 0 ≤ y) (hz : z ≤ 1) (hw : w ≤ 1)
    (hxz : 1 ≤ x + z) (hxt : x ≤ t) (hs : A ^ 2 = t ∨ A = 1 - t) :
    path t x y z + path t z w x ≤ 2 * t + A ^ 2 + B ^ 2 := by
  have h₁ : path t x y z ≤ x := path_start hy hxz
  rcases hs with hs | hs
  · linarith only [h₁, path_le t z w x, hxt, hs, sq_nonneg B]
  · have h₂ : path t z w x ≤ path t 1 w x := by
      unfold path
      exact add_le_add (min_le_min le_rfl (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hw)))
        le_rfl
    have h₃ : path t 1 w x ≤ t + min t ((1 - t) * (1 - x)) :=
      path_peak hx.2 (by linarith only [hx.1]) (by ring)
    have h₄ := min_le_right t ((1 - t) * (1 - x))
    rw [hs]
    have h₅ := mul_nonneg ht (sub_nonneg.mpr hxt)
    linear_combination h₁ + h₂ + h₃ + h₄ + h₅ + sq_nonneg B

private theorem residual {t p q : ℝ} (ht : 0 ≤ t) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r ^ 2 = min t (p * q) ∧
      (1 - p) * (1 - q) ≤ (1 - r) ^ 2 := by
  have hn := mul_nonneg hp.1 hq.1
  have hm : Real.sqrt (p * q) ≤ (p + q) / 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith only [hp.1, hq.1], by nlinarith only [sq_nonneg (p - q)]⟩
  have hu : Real.sqrt (p * q) ≤ 1 := by linarith only [hm, hp.2, hq.2]
  have hl := Real.sqrt_le_sqrt (min_le_right t (p * q))
  refine ⟨Real.sqrt (min t (p * q)), Real.sqrt_nonneg _, hl.trans hu,
    Real.sq_sqrt (le_min ht hn), ?_⟩
  calc
    (1 - p) * (1 - q) ≤ (1 - Real.sqrt (p * q)) ^ 2 := by
      nlinarith only [hm, Real.sq_sqrt hn]
    _ ≤ _ := (sq_le_sq₀ (sub_nonneg.mpr hu) (sub_nonneg.mpr (hl.trans hu))).mpr
      (sub_le_sub_left hl 1)

private theorem coord_le {t A r k : ℝ} (ha : 0 ≤ A) (hs : A ^ 2 = t ∨ A = 1 - t)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hk : 0 ≤ k) (hr2 : r ^ 2 ≤ t)
    (hprod : t ≤ (1 - r) * (1 - k)) : r ≤ A := by
  rcases hs with hs | hs
  · exact (sq_le_sq₀ hr ha).mp (hr2.trans_eq hs.symm)
  · nlinarith only [hprod, hs, mul_nonneg (sub_nonneg.mpr hr') hk]

private theorem square_bound {t A B r k : ℝ} (ht : 1 / 4 ≤ t)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : (1 - A) * (1 - B) = t)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hra : r ≤ A) (hka : k ≤ A) (hprod : t ≤ (1 - r) * (1 - k)) :
    r ^ 2 + k ^ 2 ≤ A ^ 2 + B ^ 2 := by
  rcases le_total (A + B) (r + k) with h | h
  · have hu : r + k ≤ 1 := by
      have h₁ : (1:ℝ) ^ 2 ≤ (2 - (r + k)) ^ 2 := by
        nlinarith only [ht, hprod, sq_nonneg (r - k)]
      have h₂ := (sq_le_sq₀ zero_le_one (show 0 ≤ 2 - (r + k) by
        linarith only [hr', hk'])).mp h₁
      linarith only [h₂]
    have h₃ : (1 - (r + k)) ^ 2 ≤ (1 - (A + B)) ^ 2 :=
      (sq_le_sq₀ (sub_nonneg.mpr hu) (sub_nonneg.mpr (h.trans hu))).mpr
        (sub_le_sub_left h 1)
    nlinarith only [h₃, hprod, hab]
  · rcases le_total r B with hrb | hrb
    · exact (add_le_add ((sq_le_sq₀ hr hb).mpr hrb) ((sq_le_sq₀ hk ha).mpr hka)).trans_eq
        (add_comm _ _)
    rcases le_total k B with hkb | hkb
    · exact add_le_add ((sq_le_sq₀ hr ha).mpr hra) ((sq_le_sq₀ hk hb).mpr hkb)
    have h₁ := mul_nonneg (sub_nonneg.mpr hra) (sub_nonneg.mpr hrb)
    have h₂ := mul_nonneg (sub_nonneg.mpr hka) (sub_nonneg.mpr hkb)
    have h₃ := mul_nonneg (add_nonneg ha hb) (sub_nonneg.mpr h)
    linear_combination h₁ + h₂ + h₃

private theorem flip_mem {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    1 - x ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

private theorem peak_exists {t x : ℝ} (ht : 0 < t) (hx : t ≤ x) :
    ∃ d ∈ Set.Icc (0:ℝ) 1, x * (1 - d) = t := by
  have hp := ht.trans_le hx
  refine ⟨1 - t / x, flip_mem ⟨div_nonneg ht.le hp.le, (div_le_one hp).mpr hx⟩, ?_⟩
  rw [sub_sub_cancel, mul_div_cancel₀ _ hp.ne']

private theorem oriented {t A B x y z w : ℝ}
    (ht : 1 / 4 ≤ t) (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : (1 - A) * (1 - B) = t)
    (hs : A ^ 2 = t ∨ A = 1 - t)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) (hxz : 1 ≤ x + z) :
    path t x y z + path t z w x ≤ 2 * t + A ^ 2 + B ^ 2 := by
  have hp : 0 < t := by linarith only [ht]
  rcases le_total x t with hxt | hxt
  · exact short_side hp.le hx hy.1 hz.2 hw.2 hxz hxt hs
  rcases le_total z t with hzt | hzt
  · rw [add_comm (path t x y z)]
    exact short_side hp.le hz hw.1 hx.2 hy.2 (by linarith only [hxz]) hzt hs
  obtain ⟨d, hd, hdx⟩ := peak_exists hp hxt
  obtain ⟨e, he, hez⟩ := peak_exists hp hzt
  obtain ⟨r, hr, hr', hr2, hrc⟩ := residual hp.le hd (flip_mem hz)
  obtain ⟨k, hk, hk', hk2, hkc⟩ := residual hp.le he (flip_mem hx)
  rw [sub_sub_cancel] at hrc hkc
  have hprod : t ≤ (1 - r) * (1 - k) := by
    apply (sq_le_sq₀ hp.le (mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hk'))).mp
    calc
      t ^ 2 = (x * (1 - d)) * (z * (1 - e)) := by rw [hdx, hez, sq]
      _ = ((1 - d) * z) * ((1 - e) * x) := by ring
      _ ≤ (1 - r) ^ 2 * (1 - k) ^ 2 :=
        mul_le_mul hrc hkc (mul_nonneg (sub_nonneg.mpr he.2) hx.1) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have hra := coord_le ha hs hr hr' hk (hr2.le.trans (min_le_left _ _)) hprod
  have hka := coord_le ha hs hk hk' hr (hk2.le.trans (min_le_left _ _))
    (hprod.trans_eq (mul_comm _ _))
  have hbnd := square_bound ht ha hb hab hr hr' hk hk' hra hka hprod
  have h₁ : path t x y z ≤ t + min t (d * (1 - z)) := path_peak hz.2 hxz hdx
  have h₂ : path t z w x ≤ t + min t (e * (1 - x)) :=
    path_peak hx.2 (by linarith only [hxz]) hez
  linarith only [h₁, h₂, hr2, hk2, hbnd]

private theorem reverse_path (t x y z : ℝ) :
    path t x y z = path t (1 - z) (1 - y) (1 - x) := by
  unfold path
  rw [sub_sub_cancel, sub_sub_cancel, mul_comm (1 - z), mul_comm (1 - y), add_comm]

private theorem upper {t A B : ℝ}
    (ht : 1 / 4 ≤ t) (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : (1 - A) * (1 - B) = t)
    (hs : A ^ 2 = t ∨ A = 1 - t)
    (u : Fin 4 → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    total t u ≤ 2 * t + A ^ 2 + B ^ 2 := by
  rw [expand]
  rcases le_total 1 (u 0 + u 2) with h | h
  · exact oriented ht ha hb hab hs (hu 0) (hu 1) (hu 2) (hu 3) h
  · rw [reverse_path t (u 0), reverse_path t (u 2) (u 3)]
    exact oriented ht ha hb hab hs (flip_mem (hu 2)) (flip_mem (hu 1))
      (flip_mem (hu 0)) (flip_mem (hu 3)) (by linarith only [h])

private def box (u : Fin 4 → ℝ) : Prop := ∀ i, u i ∈ Set.Icc (0:ℝ) 1

private def values (t : ℝ) (h : (Fin 4 → ℝ) → Prop) : Set ℝ :=
  {z | ∃ u, box u ∧ h u ∧ z = total t u}

private theorem box_vec {x y z w : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    box ![x,y,z,w] := by
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact hw

private theorem eval_vec (t x y z w : ℝ) :
    total t ![x,y,z,w] = min t (x * (1 - y)) + min t (y * (1 - z)) +
      (min t (z * (1 - w)) + min t (w * (1 - x))) := by
  exact expand t ![x,y,z,w]

private theorem flat (t x : ℝ) :
    total t (fun _ => x) = 4 * min t (x * (1 - x)) := by
  rw [expand]
  unfold path
  ring

private theorem half (t : ℝ) :
    total t (fun _ => 1 / 2) = min (4 * t) 1 := by
  rw [flat, show (1:ℝ) / 2 * (1 - 1 / 2) = 1 / 4 by norm_num]
  rcases le_total t (1 / 4) with h | h
  · rw [min_eq_left h, min_eq_left (show 4 * t ≤ 1 by linarith only [h])]
  · rw [min_eq_right h, min_eq_right (show 1 ≤ 4 * t by linarith only [h])]
    norm_num

private theorem flat_max (t : ℝ) :
    IsGreatest (values t (fun u => ∀ i, u i = u 0)) (min (4 * t) 1) := by
  refine ⟨⟨fun _ => 1 / 2, fun _ => ⟨by norm_num, by norm_num⟩, fun _ => rfl,
    (half t).symm⟩, ?_⟩
  rintro z ⟨u, _, h, rfl⟩
  have hu : u = fun _ => u 0 := funext h
  calc
    total t u = total t (fun _ => u 0) := congrArg (total t) hu
    _ = 4 * min t (u 0 * (1 - u 0)) := flat t (u 0)
    _ ≤ min (4 * t) 1 := by
      apply le_min
      · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      · nlinarith only [min_le_right t (u 0 * (1 - u 0)), sq_nonneg (2 * u 0 - 1)]

private theorem binary_path {t x y z : ℝ} (ht : 0 ≤ t) (hy : y = 0 ∨ y = 1) :
    path t x y z ≤ t := by
  unfold path
  rcases hy with h | h
  · rw [h, zero_mul, min_eq_right ht, add_zero]
    exact min_le_left _ _
  · rw [h, sub_self, mul_zero, min_eq_right ht, zero_add]
    exact min_le_left _ _

private theorem binary_max {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (values t (fun u => ∀ i, u i = 0 ∨ u i = 1)) (2 * t) := by
  have h₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨![1,0,1,0], box_vec h₁ h₀ h₁ h₀, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [eval_vec]
    simp only [sub_zero, sub_self, mul_one, zero_mul, min_eq_left ht.2,
      min_eq_right ht.1, add_zero, two_mul]
  · rintro z ⟨u, _, h, rfl⟩
    rw [expand, two_mul]
    exact add_le_add (binary_path ht.1 (h 1)) (binary_path ht.1 (h 3))

private def optimal (t : ℝ) (v : Fin 4 → ℝ) (m : ℝ) : Prop :=
  box v ∧ total t v = m ∧ ∀ u, box u → total t u ≤ m

private theorem small {t : ℝ} (ht : t ≤ 1 / 4) :
    optimal t (fun _ => 1 / 2) (4 * t) := by
  refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact (half t).trans (min_eq_left (by linarith only [ht]))
  · intro u _
    rw [expand]
    linarith only [path_le t (u 0) (u 1) (u 2), path_le t (u 2) (u 3) (u 0)]

private theorem middle {t s a : ℝ} (ht : 1 / 4 ≤ t) (hs : 0 ≤ s)
    (hsq : s ^ 2 = t) (hl : t < 1 - s) (ha : a = t / (1 - s)) :
    optimal t ![a,s,1-s,1-a] (3 * t + (1 - a) ^ 2) := by
  have hp : 0 < 1 - s := by linarith only [ht, hl]
  have hs' : 1 / 2 ≤ s := by
    apply (sq_le_sq₀ (show (0:ℝ) ≤ 1 / 2 by norm_num) hs).mp
    rw [hsq, show ((1:ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
    exact ht
  have hsa : s ≤ a := by
    rw [ha, le_div_iff₀ hp]
    nlinarith only [hsq, mul_nonneg hs (sub_nonneg.mpr hs')]
  have ha' : a ≤ 1 := by
    rw [ha]
    exact (div_le_one hp).mpr hl.le
  have hax : a * (1 - s) = t := by
    rw [ha, div_mul_cancel₀ _ hp.ne']
  have hA : a ∈ Set.Icc (0:ℝ) 1 := ⟨hs.trans hsa, ha'⟩
  have hS : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs, hsa.trans ha'⟩
  have hlast : (1 - a) ^ 2 ≤ t :=
    ((sq_le_sq₀ (sub_nonneg.mpr ha') hs).mpr (by linarith only [hs', hsa])).trans_eq hsq
  refine ⟨box_vec hA hS (flip_mem hS) (flip_mem hA), ?_, ?_⟩
  · rw [eval_vec, sub_sub_cancel, sub_sub_cancel, hax, mul_comm (1 - s) a, hax,
      ← sq s, hsq, ← sq (1 - a), min_eq_right hlast, min_self]
    ring
  · intro u hu
    have hab : (1 - s) * (1 - (1 - a)) = t := by
      rw [sub_sub_cancel, mul_comm, hax]
    have h := upper ht hs (sub_nonneg.mpr ha') hab (Or.inl hsq) u hu
    linarith only [h, hsq]

private theorem large {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ht' : 1 / 4 ≤ t) (hl : (1 - t) ^ 2 ≤ t) :
    optimal t ![0,1,1-t,t] (1 + t ^ 2) := by
  have h₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨box_vec h₀ h₁ (flip_mem ht) ht, ?_, ?_⟩
  · rw [eval_vec, zero_mul, sub_sub_cancel, one_mul, sub_zero, mul_one,
      ← sq (1 - t), min_eq_right ht.1, min_eq_right hl, min_self]
    ring
  · intro u hu
    have hab : (1 - (1 - t)) * (1 - (0:ℝ)) = t := by ring
    have h := upper ht' (sub_nonneg.mpr ht.2) le_rfl hab (Or.inr rfl) u hu
    nlinarith only [h]

private theorem golden :
    0 ≤ 1 - (3 - Real.sqrt 5) / 2 ∧
      (1 - (3 - Real.sqrt 5) / 2) ^ 2 = (3 - Real.sqrt 5) / 2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h : 1 ≤ Real.sqrt 5 :=
    (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg 5)).mp (by rw [hs]; norm_num)
  constructor
  · linarith only [h]
  · nlinarith only [hs]

private noncomputable def pick (t : ℝ) : Fin 4 → ℝ :=
  if t ≤ 1 / 4 then fun _ => 1 / 2
  else if t < (3 - Real.sqrt 5) / 2 then
    ![t / (1 - Real.sqrt t), Real.sqrt t, 1 - Real.sqrt t, 1 - t / (1 - Real.sqrt t)]
  else ![0,1,1-t,t]

private noncomputable def best (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 4 * t
  else if t < (3 - Real.sqrt 5) / 2 then 3 * t + (1 - t / (1 - Real.sqrt t)) ^ 2
  else 1 + t ^ 2

private theorem optimum (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    optimal t (pick t) (best t) := by
  unfold pick best
  by_cases h : t ≤ 1 / 4
  · rw [ite_eq_left h, ite_eq_left h]
    exact small h
  rw [ite_eq_right h, ite_eq_right h]
  have ht' : 1 / 4 ≤ t := le_of_not_ge h
  obtain ⟨hb, hb2⟩ := golden
  by_cases g : t < (3 - Real.sqrt 5) / 2
  · rw [ite_eq_left g, ite_eq_left g]
    have hs := Real.sqrt_nonneg t
    have hsq := Real.sq_sqrt ht.1
    have hl := (sq_lt_sq₀ hs hb).mp (hsq.trans_lt (g.trans_eq hb2.symm))
    exact middle ht' hs hsq (by linarith only [g, hl]) rfl
  · rw [ite_eq_right g, ite_eq_right g]
    have hg := le_of_not_gt g
    have hl := (sq_le_sq₀ (sub_nonneg.mpr ht.2) hb).mpr (sub_le_sub_left hg 1)
    exact large ht ht' ((hl.trans_eq hb2).trans hg)

private theorem solve (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    box (pick t) ∧ total t (pick t) = best t ∧
    IsGreatest (values t (fun _ => True)) (best t) ∧
    IsGreatest (values t (fun u => ∀ i, u i = u 0)) (min (4 * t) 1) ∧
    IsGreatest (values t (fun u => ∀ i, u i = 0 ∨ u i = 1)) (2 * t) := by
  obtain ⟨hv, he, hu⟩ := optimum t ht
  refine ⟨hv, he, ⟨⟨pick t, hv, trivial, he.symm⟩, ?_⟩, flat_max t, binary_max ht⟩
  rintro z ⟨u, h, _, rfl⟩
  exact hu u h

end QuadClip

theorem Conjectures.TwinPrimes.ClippingTheFourDirectedEdgeCapacities : (by
  classical
  exact
    let box := fun u : Fin 4 → ℝ => ∀ i, u i ∈ Set.Icc (0:ℝ) 1
    let cap := fun (u : Fin 4 → ℝ) i => u i*(1-u (i+1))
    ∀ t ∈ Set.Icc (0:ℝ) 1,
    let f := fun u => ∑ i, min t (cap u i)
    let val := fun h : (Fin 4 → ℝ) → Prop => {z | ∃ u, box u ∧ h u ∧ z=f u}
    let b := (3-Real.sqrt 5)/2
    let s := Real.sqrt t
    let a := t/(1-s)
    let v : Fin 4 → ℝ := if t ≤ 1/4 then fun _ => 1/2 else if t < b then ![a,s,1-s,1-a] else ![0,1,1-t,t]
    let M := if t ≤ 1/4 then 4*t else if t < b then 3*t+(1-a)^2 else 1+t^2
    box v ∧ f v=M ∧ IsGreatest (val (fun _ => True)) M ∧
    IsGreatest (val (fun u => ∀ i, u i=u 0)) (min (4*t) 1) ∧
    IsGreatest (val (fun u => ∀ i, u i=0 ∨ u i=1)) (2*t)) := by
  exact QuadClip.solve
