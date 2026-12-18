import Conjectures.Erdos.P100.Part002

namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def box {d : ℕ} (N : Fin d → ℕ) (k : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (-((k * N i : ℕ) : ℤ)) ((k * N i : ℕ) : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_box {d : ℕ} {N : Fin d → ℕ} {k : ℕ} {p : Fin d → ℤ} :
    p ∈ box N k ↔ ∀ i, |p i| ≤ (k : ℤ) * N i := by
  simp [box, abs_le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_card {d : ℕ} (N : Fin d → ℕ) (k : ℕ) :
    (box N k).card = ∏ i, (2 * (k * N i) + 1) := by
  have h (m : ℕ) : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [box, Fintype.card_piFinset, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_growth {d : ℕ} (N : Fin d → ℕ) (k : ℕ) :
    (box N k).card ≤ (k+1)^d * (box N 1).card := by
  rw [box_card, box_card]
  calc
    _ ≤ ∏ i, ((k+1) * (2 * (1 * N i) + 1)) := by
      apply Finset.prod_le_prod (fun i _ => ?_)
      nlinarith
    _ = _ := by rw [Finset.prod_mul_distrib]; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def prog {d : ℕ} (L : (Fin d → ℤ) →+ Plane) (N : Fin d → ℕ) (k : ℕ) :
    Finset Plane := (box N k).image L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_prog {d : ℕ} (L : (Fin d → ℤ) →+ Plane) (N : Fin d → ℕ) (a : ℕ) :
    0 ∈ prog L N a := Finset.mem_image.mpr ⟨0, mem_box.mpr (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity), map_zero L⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prog_add {d : ℕ} (L : (Fin d → ℤ) →+ Plane) (N : Fin d → ℕ) (a b : ℕ) :
    prog L N a + prog L N b ⊆ prog L N (a+b) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨p+q, mem_box.mpr (fun i => ?_), map_add L p q⟩
  rw [Pi.add_apply, Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (mem_box.mp hp i) (mem_box.mp hq i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prog_sub {d : ℕ} (L : (Fin d → ℤ) →+ Plane) (N : Fin d → ℕ) (a b : ℕ) :
    prog L N a - prog L N b ⊆ prog L N (a+b) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨p-q, mem_box.mpr (fun i => ?_), map_sub L p q⟩
  rw [Pi.sub_apply, Nat.cast_add, add_mul]
  have h := abs_add_le (p i) (-(q i))
  rw [abs_neg, ← sub_eq_add_neg] at h
  exact h.trans (add_le_add (mem_box.mp hp i) (mem_box.mp hq i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prog_nsmul {d : ℕ} (L : (Fin d → ℤ) →+ Plane) (N : Fin d → ℕ) {S : Finset Plane} {a : ℕ}
    (h : S ⊆ prog L N a) (m : ℕ) : m • S ⊆ prog L N (m*a) := by
  induction m with
  | zero => simpa using zero_prog L N 0
  | succ m ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact (Finset.add_subset_add ih h).trans (prog_add L N _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cover_growth {d : ℕ} (L : (Fin d → ℤ) →+ Plane) (N : Fin d → ℕ) (F V : Finset Plane)
    (hp : Set.InjOn L (box N 1 : Set (Fin d → ℤ)))
    (hc : F ⊆ V + prog L N 2) (m : ℕ) :
    (F + m • (prog L N 2 - prog L N 2)).card ≤ V.card * ((3+4*m)^d * (prog L N 1).card) := by
  have h : F + m • (prog L N 2 - prog L N 2) ⊆ V + prog L N (2+m*4) := by
    apply Finset.Subset.trans (Finset.add_subset_add hc (prog_nsmul L N (prog_sub L N 2 2) m))
    rw [add_assoc]
    exact Finset.add_subset_add_left (prog_add L N _ _)
  have he : (prog L N 1).card = (box N 1).card := Finset.card_image_of_injOn hp
  calc
    _ ≤ (V + prog L N (2+m*4)).card := Finset.card_le_card h
    _ ≤ V.card * (prog L N (2+m*4)).card := Finset.card_add_le
    _ ≤ V.card * (box N (2+m*4)).card := Nat.mul_le_mul_left _ Finset.card_image_le
    _ ≤ V.card * ((2+m*4+1)^d * (box N 1).card) := Nat.mul_le_mul_left _ (box_growth N _)
    _ = _ := by rw [he, show 2+m*4+1 = 3+4*m by omega]
end Diameter100.Scales
namespace Diameter100.Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gain_lower {W : ℝ} (hW : 1000 ≤ W) :
    W ^ 14 ≤ W ^ 50 / (1000 * W ^ 20) := by
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 1000 * W ^ 34 := by ring
    _ ≤ W ^ 16 * W ^ 34 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hW.trans (le_self_pow₀ (by linarith) (by decide))
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_log_bound {W : ℝ} (d t : ℕ) (hW : 1000 ≤ W) (hd : (d : ℝ) ≤ Real.log W)
    (h : (W ^ 14) ^ t ≤ W ^ 2 * (3 + 8 * (t : ℝ) * W ^ 50) ^ d) :
    (t : ℝ) ≤ 12 + 50 * Real.log W := by
  have hw : 0 < W := by positivity
  have hw1 : 1 < W := by linarith
  have hlog : 0 < Real.log W := Real.log_pos hw1
  let a := 11 * W ^ 50 * ((t : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have h50 : 1 ≤ W ^ 50 := one_le_pow₀ hw1.le
  have hab : 3 + 8 * (t : ℝ) * W ^ 50 ≤ a := by
    unfold a
    nlinarith only [h50, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (pow_nonneg hw.le 50)]
  have ha1 : 1 ≤ a := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (pow_nonneg hw.le 50); linarith
  have ha' : Real.log a ≤ 10 + 50 * Real.log W + t := by
    unfold a
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11)
    have h₂ := Real.log_le_sub_one_of_pos (by positivity : 0 < (t : ℝ) + 1)
    norm_num only [Nat.cast_ofNat]
    linarith
  have h' : (W ^ 14) ^ t ≤ W ^ 2 * a ^ d := h.trans (by gcongr)
  have hh := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hdl : (d : ℝ) * Real.log a ≤ Real.log W * (10 + 50 * Real.log W + t) :=
    mul_le_mul hd ha' (Real.log_nonneg ha1) hlog.le
  have hs : (14 * (t : ℝ)) * Real.log W ≤ (12 + 50 * Real.log W + t) * Real.log W := by
    nlinarith only [hh, hdl]
  have he := le_of_mul_le_mul_right hs hlog
  linarith only [he, Nat.cast_nonneg (α := ℝ) t]
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Cover (F : Finset Plane) (u : Circle) (W : ℝ) where
  rank : ℕ
  bound : (rank : ℝ) ≤ Real.log W
  widths : Fin rank → ℕ
  coords : (Fin rank → ℤ) →+ Plane
  proper : Set.InjOn coords (box widths 1 : Set (Fin rank → ℤ))
  size : ((prog coords widths 1).card : ℝ) ≤ W * F.card
  shifts : Finset Plane
  count : (shifts.card : ℝ) ≤ W
  source : F ⊆ shifts + prog coords widths 2
  rotated : ∀ x ∈ F, AdditivePacking.scale (u : ℂ) x ∈ shifts + prog coords widths 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_scales (F : Finset Plane) (u : Circle) (w t : ℕ) (r : ℕ → ℝ)
    (hw : 1000 ≤ w) (hF : F.Nonempty) (C : Cover F u w)
    (hu : 1 / (w : ℝ) ≤ |(u : ℂ).im|) (hr : ∀ i, 0 ≤ r i)
    (hwide : ∀ i < t, (w : ℝ) ^ 6 ≤ r i)
    (hstep : ∀ i, i+1 < t → (64 * (w : ℝ) ^ 57) * r i ≤ r (i+1))
    (hD : ∀ i < t, Dense F w (r i)) (hc : ∀ s, 1 ≤ s → DiskCap F s (w * s))
    (hs : ((F + (F + F)).card : ℝ) ≤ w * F.card) : (t : ℝ) ≤ 12 + 50 * Real.log w := by
  have hw' : (1000 : ℝ) ≤ w := by exact_mod_cast hw
  have hw₂ : (2 : ℝ) ≤ w := by linarith
  let H := w ^ 50
  have heH : (H : ℝ) = (w : ℝ) ^ 50 := Nat.cast_pow _ _
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  let P := prog C.coords C.widths 2
  have hh := scale_growth F (P - P) u H t w r hw₂ hH hF
    (by simpa using Finset.sub_mem_sub (zero_prog C.coords C.widths 2) (zero_prog C.coords C.widths 2))
    hu hr (fun i hi => (one_le_pow₀ (by linarith : 1 ≤ (w : ℝ))).trans (hwide i hi)) (by
      intro i hi
      rw [heH]
      convert hstep i hi using 1
      ring) (by
      intro i hi
      obtain ⟨b, D, hDF, hp, hb⟩ := hD i hi
      obtain ⟨B, v, h⟩ := covered_directions F C.shifts P D u b hw₂ (hwide i hi) hDF hp hb C.source C.rotated C.count hc
      exact ⟨B, b, v, h⟩) hc hs
  have hbox := cover_growth C.coords C.widths F C.shifts C.proper C.source (t * (2 * H))
  have hub : ((F + (t * (2 * H)) • (P-P)).card : ℝ) ≤
      C.shifts.card * ((3 + 8 * (t : ℝ) * (w : ℝ) ^ 50) ^ C.rank * (prog C.coords C.widths 1).card) := by
    have he : (↑(3 + 4 * (t * (2 * H))) : ℝ) = 3 + 8 * (t : ℝ) * (w : ℝ) ^ 50 := by
      push_cast
      rw [heH]
      ring
    rw [← he]
    exact_mod_cast hbox
  apply scale_log_bound C.rank t hw' C.bound
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hF.card_pos : 0 < (F.card : ℝ))
  calc
    _ ≤ (F.card : ℝ) * ((H : ℝ) / (1000 * (w : ℝ) ^ 20)) ^ t := by
      rw [heH]
      gcongr
      exact gain_lower hw'
    _ ≤ _ := hh
    _ ≤ _ := hub
    _ ≤ (w : ℝ) * ((3 + 8 * (t : ℝ) * (w : ℝ) ^ 50) ^ C.rank * (w * F.card)) := by
      gcongr
      · exact_mod_cast C.count
      · exact C.size
    _ = _ := by ring
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def indexAt (B : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < B.card then B.orderEmbOfFin rfl ⟨i,h⟩ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem index_mem (B : Finset ℕ) {i : ℕ} (hi : i < B.card) : indexAt B i ∈ B := by
  rw [indexAt, dite_eq_left hi]
  exact B.orderEmbOfFin_mem rfl _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem index_lt (B : Finset ℕ) {i j : ℕ} (h : i < j) (hj : j < B.card) :
    indexAt B i < indexAt B j := by
  rw [indexAt, dite_eq_left (h.trans hj), indexAt, dite_eq_left hj]
  exact (B.orderEmbOfFin rfl).strictMono (show (⟨i,h.trans hj⟩ : Fin B.card) < ⟨j,hj⟩ from h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_gap {n a b : ℕ} (hab : a < b) (he : a % n = b % n) : n + a ≤ b := by
  have hd := (Nat.modEq_iff_dvd' hab.le).mp (show a ≡ b [MOD n] from he)
  have hn := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def stride (w : ℕ) := 64 * (Nat.log 2 w + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stride_large (w : ℕ) (hw : 1000 ≤ w) :
    64 * (w : ℝ) ^ 57 ≤ (2 : ℝ) ^ stride w := by
  have h : w ≤ 2 ^ (Nat.log 2 w + 1) := (Nat.lt_pow_succ_log_self (by decide) w).le
  have hh : (w : ℝ) ≤ 2 ^ (Nat.log 2 w + 1) := by exact_mod_cast h
  have hw' : (1000 : ℝ) ≤ w := by exact_mod_cast hw
  have h7 : (64 : ℝ) ≤ (w : ℝ) ^ 7 := (show (64:ℝ) ≤ w by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))
  calc
    _ ≤ (w : ℝ) ^ 7 * (w : ℝ) ^ 57 := by gcongr
    _ = (w : ℝ) ^ 64 := by ring
    _ ≤ ((2 : ℝ) ^ (Nat.log 2 w + 1)) ^ 64 := by gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm, stride]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stride_bound (w : ℕ) :
    (stride w : ℝ) ≤ 64 * (2 * Real.log w + 1) := by
  have h := Real.natLog_le_logb w 2
  rw [Real.logb] at h
  norm_num only [Nat.cast_ofNat] at h
  have hl : 1 / (2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hr : Real.log w / Real.log 2 ≤ 2 * Real.log w := by
    apply (div_le_iff₀ (by positivity : 0 < Real.log 2)).mpr
    nlinarith only [mul_nonneg (Real.log_natCast_nonneg w) (sub_nonneg.mpr hl)]
  unfold stride
  push_cast
  linarith only [h.trans hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ScaleBound (F : Finset Plane) (w : ℕ) := ∀ (t : ℕ) (r : ℕ → ℝ), (∀ i, 0 ≤ r i) →
    (∀ i < t, (w:ℝ)^6 ≤ r i) → (∀ i, i+1 < t → (64*(w:ℝ)^57)*r i ≤ r (i+1)) →
    (∀ i < t, Dense F w (r i)) → (t:ℝ) ≤ 12+50*Real.log w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_count_of_separated (P : ℝ → Prop) (w : ℕ) (E : Finset ℕ)
    (hw : 1000 ≤ w) (hD : ∀ i ∈ E, P (2^i))
    (hb : ∀ (t : ℕ) (r : ℕ → ℝ), (∀ i, 0 ≤ r i) → (∀ i < t, (w:ℝ)^6 ≤ r i) →
      (∀ i, i+1 < t → (64*(w:ℝ)^57)*r i ≤ r (i+1)) → (∀ i < t, P (r i)) →
      (t:ℝ) ≤ 12+50*Real.log w) :
    (E.card : ℝ) ≤ 64 * (2 * Real.log w + 1) * (13 + 50 * Real.log w) := by
  classical
  let n := stride w
  let A := E.filter fun i => n ≤ i
  let B := E.filter fun i => ¬n ≤ i
  have hn : 0 < n := by unfold n stride; positivity
  have hsmall : B.card ≤ n := by
    rw [← Finset.card_range n]
    exact Finset.card_le_card fun i hi => Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have hL := stride_large w hw
  have hL' : (w : ℝ)^6 ≤ (2 : ℝ)^n := by
    apply le_trans _ hL
    have h₁ : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
    have h₆ := pow_le_pow_right₀ h₁ (by decide : 6 ≤ 57)
    linarith only [h₆, pow_nonneg (Nat.cast_nonneg (α := ℝ) w) 57]
  have hcount (a : ℕ) : ((A.filter fun i => i % n = a).card : ℝ) ≤ 12 + 50 * Real.log w := by
    let U := A.filter fun i => i % n = a
    let f := indexAt U
    let r := fun i => (2 : ℝ) ^ f i
    have hmem (i : ℕ) (hi : i < U.card) : f i ∈ E ∧ n ≤ f i ∧ f i % n = a := by
      obtain ⟨ha, he⟩ := Finset.mem_filter.mp (index_mem U hi)
      obtain ⟨he', hn⟩ := Finset.mem_filter.mp ha
      exact ⟨he', hn, he⟩
    apply hb U.card r (fun _ => by unfold r; positivity)
      (fun i hi => hL'.trans (pow_le_pow_right₀ (by norm_num) (hmem i hi).2.1)) _
      (fun i hi => hD _ (hmem i hi).1)
    intro i hi
    have hlow : i < U.card := by omega
    have h := residue_gap (index_lt U (Nat.lt_succ_self i) hi) ((hmem i hlow).2.2.trans (hmem (i+1) hi).2.2.symm)
    calc
      _ ≤ (2 : ℝ)^n * r i := mul_le_mul_of_nonneg_right hL (by unfold r; positivity)
      _ = (2 : ℝ)^(n + f i) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h
  have hbig := card_le_of_fibers A (Finset.range n) (fun i => i % n) _ (fun i _ =>
    Finset.mem_range.mpr (Nat.mod_lt i hn)) (fun a _ => hcount a)
  rw [Finset.card_range] at hbig
  have htotal : (E.card : ℝ) = A.card + (B.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := E) (fun i => n ≤ i)).symm
  rw [htotal]
  calc
    _ ≤ (n:ℝ) * (12 + 50 * Real.log w) + n := add_le_add hbig (Nat.cast_le.mpr hsmall)
    _ = (n:ℝ) * (13 + 50 * Real.log w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (stride_bound _) (by have := Real.log_natCast_nonneg w; positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_of_scale_bound (F : Finset Plane) (w : ℕ) (E : Finset ℕ)
    (hw : 1000 ≤ w) (hD : ∀ i ∈ E, Dense F w (2^i)) (hb : ScaleBound F w) :
    (E.card : ℝ) ≤ 64 * (2 * Real.log w + 1) * (13 + 50 * Real.log w) :=
  dyadic_count_of_separated (Dense F w) w E hw hD hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dense_exponents (F : Finset Plane) (u : Circle) (w : ℕ) (E : Finset ℕ)
    (hw : 1000 ≤ w) (hF : F.Nonempty) (C : Cover F u w)
    (hu : 1 / (w : ℝ) ≤ |(u : ℂ).im|) (hD : ∀ i ∈ E, Dense F w (2 ^ i))
    (hc : ∀ s, 1 ≤ s → DiskCap F s (w * s)) (hs : ((F + (F + F)).card : ℝ) ≤ w * F.card) :
    (E.card : ℝ) ≤ 64 * (2 * Real.log w + 1) * (13 + 50 * Real.log w) := by
  apply dyadic_of_scale_bound F w E hw hD
  intro t r hr hwide hstep hpop
  exact separated_scales F u w t r hw hF C hu hr hwide hstep hpop hc hs
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem difference_growth (Z : Finset Plane) (hZ : Z.Nonempty) {K : ℝ}
    (hd : ((Z-Z).card : ℝ) ≤ K * Z.card) (m n : ℕ) :
    ((m • Z - n • Z).card : ℝ) ≤ K ^ (m+n) * Z.card := by
  have hr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hZ Z m n
  have h : ((m • Z - n • Z).card : ℝ) ≤ (((Z-Z).card : ℝ) / Z.card) ^ (m+n) * Z.card := by
    simpa using (NNRat.cast_mono (K := ℝ) hr)
  have ratio := (div_le_iff₀ (Nat.cast_pos.mpr hZ.card_pos : 0 < (Z.card : ℝ))).mpr hd
  exact h.trans (by gcongr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triple_bound (F Z : Finset Plane) (hF : F ⊆ Z) (hZ : Z.Nonempty) {K : ℝ}
    (hd : ((Z-Z).card : ℝ) ≤ K * Z.card) :
    ((F + (F+F)).card : ℝ) ≤ K^3 * Z.card := by
  have h := difference_growth Z hZ hd 3 0
  have h3 : (3 : ℕ) • Z = Z + (Z+Z) := by rw [three_nsmul]
  apply (Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add hF (Finset.add_subset_add hF hF)))).trans
  simpa [h3] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem progression_shifts (Z : Finset Plane) {W K : ℝ} (hZ : Z.Nonempty)
    (hd : ((Z-Z).card:ℝ) ≤ K*Z.card) {d : ℕ} (N : Fin d → ℕ) (L : (Fin d → ℤ) →+ Plane)
    (hP : prog L N 1 ⊆ 2 • Z - 2 • Z) (hlarge : K^5*Z.card ≤ W*(prog L N 1).card) :
    ∃ V : Finset Plane, (V.card:ℝ) ≤ W ∧ Z ⊆ V+prog L N 2 := by
  let P := prog L N 1
  have hnon : P.Nonempty := ⟨0, zero_prog L N 1⟩
  have h3 : (3 : ℕ) • Z = Z + 2 • Z := by rw [show (3:ℕ) = 2+1 by decide, succ_nsmul, add_comm]
  have hsub : Z + P ⊆ 3 • Z - 2 • Z := by
    intro x hx
    obtain ⟨z, hz, p, hp, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp (hP hp)
    rw [← add_sub_assoc, h3]
    exact Finset.sub_mem_sub (Finset.add_mem_add hz ha) hb
  have hg : ((Z + P).card : ℝ) ≤ W * P.card :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ((difference_growth Z hZ hd 3 2).trans hlarge)
  obtain ⟨V, _, hv, hV⟩ := Finset.ruzsa_covering_add hnon hg
  have hall : Z ⊆ V + prog L N 2 := hV.trans (Finset.add_subset_add_left (prog_sub L N 1 1))
  exact ⟨V,hv,hall⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cover_of_progression (F Z : Finset Plane) (u : Circle) {W K : ℝ}
    (hZ : Z.Nonempty) (hF : F ⊆ Z) (hrot : ∀ x ∈ F, AdditivePacking.scale (u : ℂ) x ∈ Z)
    (hd : ((Z-Z).card : ℝ) ≤ K * Z.card)
    {d : ℕ} (N : Fin d → ℕ) (L : (Fin d → ℤ) →+ Plane) (hr : (d : ℝ) ≤ Real.log W)
    (hi : Set.InjOn L (box N 1 : Set (Fin d → ℤ))) (hP : prog L N 1 ⊆ 2 • Z - 2 • Z)
    (hlarge : K ^ 5 * Z.card ≤ W * (prog L N 1).card) (hsmall : K ^ 4 * Z.card ≤ W * F.card) :
    Nonempty (Cover F u W) := by
  obtain ⟨V,hv,hall⟩ := progression_shifts Z hZ hd N L hP hlarge
  exact ⟨⟨d, hr, N, L, hi, (Nat.cast_le.mpr (Finset.card_le_card hP)).trans
      ((difference_growth Z hZ hd 2 2).trans hsmall), V, hv, hF.trans hall,
      fun x hx => hall (hrot x hx)⟩⟩
end Diameter100.Scales
namespace Diameter100.Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem low_ratio {α : Type*} [DecidableEq α] (A F : Finset α) (cells : Finset (Finset α))
    {q : ℝ} (hq : 0 ≤ q) (hA : ∀ S ∈ cells, S ⊆ A)
    (hlam : ∀ S ∈ cells, ∀ T ∈ cells, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    ((F.filter fun x => ∃ S ∈ cells, x ∈ S ∧ ((F ∩ S).card : ℝ) ≤ q * S.card).card : ℝ)
      ≤ q * A.card := by
  classical
  let bad := cells.filter fun S => ((F ∩ S).card : ℝ) ≤ q * S.card
  let tops := bad.filter fun S => Erdos100Aux.rootMaximal (· ∈ bad) S
  have hbad {S : Finset α} (hS : S ∈ tops) : S ∈ bad := (Finset.mem_filter.mp hS).1
  have hcell {S : Finset α} (hS : S ∈ tops) : S ∈ cells := (Finset.mem_filter.mp (hbad hS)).1
  have hdis : (tops : Set (Finset α)).PairwiseDisjoint id := by
    intro S hS T hT hn
    obtain he | he | he := hlam S (hcell hS) T (hcell hT)
    · exact he
    · exact (hn (le_antisymm he ((Finset.mem_filter.mp hS).2.2 (hbad hT) he))).elim
    · exact (hn (le_antisymm ((Finset.mem_filter.mp hT).2.2 (hbad hS) he) he)).elim
  have hp : (F.filter fun x => ∃ S ∈ cells, x ∈ S ∧ ((F ∩ S).card : ℝ) ≤ q * S.card)
      ⊆ tops.biUnion (fun S => F ∩ S) := by
    intro x hx
    obtain ⟨hF, S, hS, hxs, hr⟩ := Finset.mem_filter.mp hx
    obtain ⟨T, hST, hT⟩ := bad.exists_le_maximal (Finset.mem_filter.mpr ⟨hS, hr⟩)
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hT.1, hT⟩, Finset.mem_inter.mpr ⟨hF, hST hxs⟩⟩
  have hU : tops.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨S, hS, h⟩ := Finset.mem_biUnion.mp hx
    exact hA S (hcell hS) h
  calc
    _ ≤ ((tops.biUnion (fun S => F ∩ S)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hp)
    _ ≤ ∑ S ∈ tops, ((F ∩ S).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ S ∈ tops, q * S.card := Finset.sum_le_sum (fun _ hS => (Finset.mem_filter.mp (hbad hS)).2)
    _ = q * (tops.biUnion id).card := by rw [Finset.card_biUnion hdis, Nat.cast_sum, Finset.mul_sum]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hU)) hq
end Diameter100.Scales
open scoped Classical in
noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

noncomputable def distinctDistances {X : Type*} [MetricSpace X] (points : Finset X) : ℕ :=
  (distanceSet points).card

noncomputable def minimalDistinctDistancesIn (X : Type*) [MetricSpace X] (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ points : Finset X, points.card = n ∧ distinctDistances points = m}

namespace OMA
open Filter Finset Asymptotics EuclideanGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def DistinctDistanceBound : Prop :=
  (fun n : ℕ ↦ (n : ℝ) / Real.log n) =O[atTop]
    (fun n : ℕ ↦ (minimalDistinctDistancesIn (EuclideanSpace ℝ (Fin 2)) n : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Point := EuclideanSpace ℝ (Fin 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Space := ℝ × ℝ × ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Pair := Point × Point
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure ESLine where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ESLine.atHeight (l : ESLine) (t : ℝ) : Space :=
  (t, l.x + t*l.u, l.y + t*l.v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ESLine.Contains (l : ESLine) (p : Space) : Prop := l.atHeight p.1 = p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def esLine (a b : Point) : ESLine :=
  ⟨a 0 + b 0, a 1 + b 1, b 1 - a 1, a 0 - b 0⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem point_ext {a b : Point} (hx : a 0 = b 0) (hy : a 1 = b 1) : a = b := by
  ext i
  fin_cases i <;> assumption
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem esLine_injective : Function.Injective (fun p : Pair ↦ esLine p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change esLine a b = esLine c d at he
  obtain ⟨hx,hy,hu,hv⟩ : a 0 + b 0 = c 0 + d 0 ∧ a 1 + b 1 = c 1 + d 1 ∧
      b 1 - a 1 = d 1 - c 1 ∧ a 0 - b 0 = c 0 - d 0 := by
    simpa [esLine, ESLine.mk.injEq] using he
  exact Prod.ext (point_ext (by linarith) (by linarith)) (point_ext (by linarith) (by linarith))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_meeting_height (a b c d : Point)
    (hlen : dist a b = dist c d) (hne : b - a ≠ d - c) :
    ∃ t : ℝ, (esLine a c).atHeight t = (esLine b d).atHeight t := by
  have hs := congrArg (fun r : ℝ ↦ r^2) hlen
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hs
  let U := (c 1 - a 1) - (d 1 - b 1)
  let V := (a 0 - c 0) - (b 0 - d 0)
  let X := (b 0 + d 0) - (a 0 + c 0)
  let Y := (b 1 + d 1) - (a 1 + c 1)
  have det : X*V = Y*U := by dsimp [X,Y,U,V]; nlinarith only [hs]
  have nz : U ≠ 0 ∨ V ≠ 0 := by
    by_contra! h
    apply hne
    apply point_ext
    · change b 0 - a 0 = d 0 - c 0
      dsimp [V] at h; linarith [h.2]
    · change b 1 - a 1 = d 1 - c 1
      dsimp [U] at h; linarith [h.1]
  suffices h : ∃ t : ℝ, t * U = X ∧ t * V = Y by
    obtain ⟨t,hx,hy⟩ := h
    dsimp [X,Y,U,V] at hx hy
    refine ⟨t, Prod.ext rfl (Prod.ext ?_ ?_)⟩ <;>
      simp only [esLine, ESLine.atHeight] <;> linarith only [hx,hy]
  by_cases hu : U = 0
  · have hv := nz.resolve_left (not_not_intro hu)
    have hx : X = 0 := (mul_eq_zero.mp (by simpa [hu] using det)).resolve_right hv
    exact ⟨Y / V, by simp [hu,hx], div_mul_cancel₀ _ hv⟩
  · refine ⟨X / U, div_mul_cancel₀ _ hu, ?_⟩
    field_simp
    linarith only [det]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def incidentPairs (A : Finset Point) (p : Space) : Finset Pair :=
  (A ×ˢ A).filter fun ab ↦ (esLine ab.1 ab.2).Contains p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem same_source {a b d : Point} {p : Space}
    (hb : (esLine a b).Contains p) (hd : (esLine a d).Contains p) : b = d := by
  have e := hb.trans hd.symm
  simp only [ESLine.atHeight, esLine, Prod.mk.injEq, true_and] at e
  have hx : b 0 - d 0 = -p.1 * (b 1 - d 1) := by linarith [e.1]
  have hy : b 1 - d 1 = p.1 * (b 0 - d 0) := by linarith [e.2]
  rw [hy] at hx
  have h : (1+p.1^2)*(b 0-d 0) = 0 := by linarith only [hx]
  have hx' := (mul_eq_zero.mp h).resolve_left (by positivity)
  rw [hx', mul_zero] at hy
  exact point_ext (sub_eq_zero.mp hx') (sub_eq_zero.mp hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidentPairs_card_le (A : Finset Point) (p : Space) :
    (incidentPairs A p).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro q hq
    exact (mem_product.mp (mem_filter.mp hq).1).1
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    change a = c at he
    subst c
    exact Prod.ext rfl (same_source (mem_filter.mp hab).2 (mem_filter.mp hcd).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RichPointBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : Finset Point, ∀ k : ℕ, 2 ≤ k → k ≤ A.card →
    ∀ B : Finset Space, (∀ p ∈ B, k ≤ (incidentPairs A p).card) →
      (B.card : ℝ) * (k : ℝ)^2 ≤ C * (A.card : ℝ)^3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def nontranslations (A : Finset Point) :=
  (A.offDiag ×ˢ A.offDiag).filter fun q ↦
    dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧ q.1.2 - q.1.1 ≠ q.2.2 - q.2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def meetingPoint (q : Pair × Pair) : Space :=
  let l := esLine q.1.1 q.2.1
  let m := esLine q.1.2 q.2.2
  l.atHeight (if h : ∃ t, l.atHeight t = m.atHeight t then h.choose else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem meeting_mem {A : Finset Point} {q : Pair × Pair}
    (hq : q ∈ nontranslations A) :
    ((q.1.1,q.2.1),(q.1.2,q.2.2)) ∈ (incidentPairs A (meetingPoint q)).offDiag := by
  obtain ⟨hp,hd,hn⟩ := mem_filter.mp hq
  obtain ⟨hp1,hp2⟩ := mem_product.mp hp
  obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hp1
  obtain ⟨hc,he,_⟩ := mem_offDiag.mp hp2
  have hh := exists_meeting_height _ _ _ _ hd hn
  have hm : meetingPoint q = (esLine q.1.1 q.2.1).atHeight hh.choose := by
    simp only [meetingPoint, dite_eq_left hh]
  rw [hm]
  refine mem_offDiag.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,rfl⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨hb,he⟩,hh.choose_spec.symm⟩,
    fun e ↦ hab (congrArg Prod.fst e)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nontranslations_le (A : Finset Point) :
    (nontranslations A).card ≤ ∑ p ∈ (nontranslations A).image meetingPoint,
      (incidentPairs A p).offDiag.card := by
  rw [card_eq_sum_card_image meetingPoint (nontranslations A)]
  apply sum_le_sum
  intro p _
  apply card_le_card_of_injOn (fun q : Pair × Pair ↦ ((q.1.1,q.2.1),(q.1.2,q.2.2)))
  · intro q hq
    obtain ⟨hm,rfl⟩ := mem_filter.mp hq
    exact meeting_mem hm
  · intro q _ r _ he
    simpa [Prod.ext_iff, and_assoc, and_left_comm, and_comm] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplicity_layers (r : ℕ) :
    r*r-r ≤ ∑ k ∈ Icc 2 r, 2*k := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hr : 1 ≤ r
    · rw [sum_Icc_succ_top (by omega)]
      rw [Nat.succ_mul, Nat.mul_succ]
      have : r ≤ r*r := by nlinarith
      omega
    · have : r = 0 := by omega
      subst r
      simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_of_rich {C : ℝ} (hC : 0 < C) (A : Finset Point)
    (h : ∀ k : ℕ, 2 ≤ k → k ≤ A.card → ∀ B : Finset Space,
      (∀ p ∈ B, k ≤ (incidentPairs A p).card) →
      (B.card : ℝ) * (k : ℝ)^2 ≤ C * (A.card : ℝ)^3) :
    ((nontranslations A).card : ℝ) ≤
      (2*C*(A.card : ℝ)^3) * (1 + Real.log (A.card : ℝ)) := by
  let B := (nontranslations A).image meetingPoint
  let m (p : Space) := (incidentPairs A p).card
  let K := Icc 2 A.card
  have layer (p : Space) : (incidentPairs A p).offDiag.card ≤
      ∑ k ∈ K, if k ≤ m p then 2*k else 0 := by
    rw [← sum_filter, offDiag_card]
    have e : K.filter (fun k ↦ k ≤ m p) = Icc 2 (m p) := by
      ext k
      simp only [K, mem_filter, mem_Icc]
      have := incidentPairs_card_le A p
      change m p ≤ A.card at this
      omega
    rw [e]
    exact multiplicity_layers _
  have count : (nontranslations A).card ≤ ∑ k ∈ K, (B.filter (fun p ↦ k ≤ m p)).card * (2*k) := by
    calc
      _ ≤ ∑ p ∈ B, (incidentPairs A p).offDiag.card := nontranslations_le A
      _ ≤ ∑ p ∈ B, ∑ k ∈ K, if k ≤ m p then 2*k else 0 := sum_le_sum fun p _ ↦ layer p
      _ = _ := by rw [sum_comm]; simp [← sum_filter]
  have countR : ((nontranslations A).card : ℝ) ≤
      ∑ k ∈ K, ((B.filter (fun p ↦ k ≤ m p)).card : ℝ) * (2*k) := by exact_mod_cast count
  calc
    _ ≤ _ := countR
    _ ≤ ∑ k ∈ K, (2*C*(A.card : ℝ)^3) * (k : ℝ)⁻¹ := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk2,hkn⟩ := mem_Icc.mp hk
      have hi := h k hk2 hkn (B.filter (fun p ↦ k ≤ m p)) fun _ hp ↦ (mem_filter.mp hp).2
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      rw [← div_eq_mul_inv, le_div_iff₀ hkpos]
      linarith only [hi]
    _ = (2*C*(A.card : ℝ)^3) * ∑ k ∈ K, (k : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := harmonic_le_one_add_log A.card
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
      apply le_trans _ hh
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
        exact mem_Icc.mpr ⟨by omega,h₂⟩
      · intros; positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equal_displacement_count (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    let P := A.offDiag
    ((P ×ˢ P).filter (fun q ↦ q.1.2 - q.1.1 = q.2.2 - q.2.1)).card ≤ A.card^3 := by
  classical
  dsimp only
  rw [pow_succ, pow_two, ← card_product, ← card_product]
  apply card_le_card_of_injOn (fun q ↦ (q.1, q.2.1))
  · intro q hq
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hq).1
    exact mem_product.mpr
      ⟨mem_product.mpr ⟨(mem_offDiag.mp hp).1, (mem_offDiag.mp hp).2.1⟩,
        (mem_offDiag.mp hq).1⟩
  · intro q hq q' hq' heq
    change (q.1, q.2.1) = (q'.1, q'.2.1) at heq
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    have hqE := (mem_filter.mp hq).2
    have hq'E := (mem_filter.mp hq').2
    rw [h₁, h₂] at hqE
    have h₃ : q.2.2 = q'.2.2 := sub_left_inj.mp (hqE.symm.trans hq'E)
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n →
  let P := S.offDiag
  (((P ×ˢ P).filter fun z ↦ dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card : ℝ) ≤
    C * (n : ℝ)^3 * Real.log n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def H2 : Prop := ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), let P := S.offDiag
  P.card^2 ≤ distinctDistances S *
    ((P ×ˢ P).filter fun z ↦ dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distance_reduction : H1 → H2 → OMA.DistinctDistanceBound := by
  classical
  rintro ⟨C,hC,inc⟩ energy
  refine IsBigO.of_bound (4*C) ?_
  filter_upwards [inc,eventually_ge_atTop 2] with n hinc hn
  let v := {m : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧ distinctDistances S = m}
  have nonempty : v.Nonempty := by
    obtain ⟨S,hS⟩ := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
    exact ⟨_,S,hS,rfl⟩
  obtain ⟨S,hS,hD⟩ := Nat.sInf_mem nonempty
  change distinctDistances S = minimalDistinctDistancesIn (EuclideanSpace ℝ (Fin 2)) n at hD
  let P := S.offDiag
  let E := (P ×ˢ P).filter fun z ↦ dist z.1.1 z.1.2 = dist z.2.1 z.2.2
  have he : (P.card:ℝ)^2 ≤ (distinctDistances S : ℝ) * E.card := by exact_mod_cast energy S
  have upper := mul_le_mul_of_nonneg_left (hinc S hS) (Nat.cast_nonneg (distinctDistances S) : 0 ≤ (_ : ℝ))
  have he' : (P.card:ℝ)^2 ≤ (distinctDistances S : ℝ) * (C*(n:ℝ)^3*Real.log n) := he.trans upper
  have cardP : (P.card : ℝ) = (n : ℝ) * ((n : ℝ)-1) := by
    dsimp [P]
    rw [offDiag_card,hS,← Nat.mul_sub_one]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) hlog.le),
    ← hD, abs_of_nonneg (Nat.cast_nonneg (distinctDistances S) : (0:ℝ) ≤ _)]
  apply (div_le_iff₀ hlog).mpr
  have low : (n:ℝ)^2/2 ≤ (P.card:ℝ) := by rw [cardP]; nlinarith
  have quad := (pow_le_pow_left₀ (by positivity) low 2).trans he'
  apply le_of_mul_le_mul_left (a := (n:ℝ)^3) _ (by positivity)
  nlinarith only [quad]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_cs : H2 := by
  unfold H2
  intro S P
  have hmaps : ∀ z ∈ P, (fun z : _ × _ => dist z.1 z.2) z ∈ distanceSet S :=
    fun z hz => Finset.mem_image_of_mem _ hz
  have h1 : P.card = ∑ r ∈ distanceSet S, (P.filter (fun z => dist z.1 z.2 = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have h2 : ((P ×ˢ P).filter fun z => dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card =
      ∑ r ∈ distanceSet S, (P.filter (fun z => dist z.1 z.2 = r)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z => dist z.1.1 z.1.2)
      (t := distanceSet S) ?_]
    · apply Finset.sum_congr rfl
      intro r _
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, he⟩, hr⟩
        exact ⟨⟨ha, hr⟩, hb, he.symm.trans hr⟩
      · rintro ⟨⟨ha, hra⟩, hb, hrb⟩
        exact ⟨⟨⟨ha, hb⟩, hra.trans hrb.symm⟩, hra⟩
    · intro z hz
      exact Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  rw [h2, h1]
  exact sq_sum_le_card_mul_sum_sq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem solution_of_incidence (rich : RichPointBound) :
    OMA.DistinctDistanceBound := by
  apply distance_reduction _ energy_cs
  obtain ⟨C,hC,rich⟩ := rich
  refine ⟨1+4*C, by positivity, ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)).eventually
        (eventually_ge_atTop _)
  filter_upwards [large] with n hn
  intro A hA
  subst n
  let E := (A.offDiag ×ˢ A.offDiag).filter fun q ↦ dist q.1.1 q.1.2 = dist q.2.1 q.2.2
  let T := (A.offDiag ×ˢ A.offDiag).filter fun q ↦ q.1.2-q.1.1 = q.2.2-q.2.1
  have sub : E ⊆ T ∪ nontranslations A := by
    intro q hq
    obtain ⟨hp,hd⟩ := mem_filter.mp hq
    by_cases he : q.1.2-q.1.1 = q.2.2-q.2.1
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hd,he⟩)
  have ct : E.card ≤ A.card^3 + (nontranslations A).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (equal_displacement_count A) _))
  have ct' : (E.card : ℝ) ≤ (A.card : ℝ)^3 + (nontranslations A).card := by exact_mod_cast ct
  have h₁ := energy_of_rich hC A (rich A)
  have h₂ := mul_le_mul_of_nonneg_left hn (show 0 ≤ (1+2*C)*(A.card : ℝ)^3 by positivity)
  change (E.card : ℝ) ≤ _
  linarith only [ct',h₁,h₂]
section Quadrics
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Poly₂ := MvPolynomial (Fin 2) ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def leftCoord (a : Point) : ℂ := ⟨a 0,-a 1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rightCoord (b : Point) : ℂ := ⟨b 0,b 1⟩
end Quadrics
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def OddZero (m : ℕ) : Prop :=
  ∀ F : (Fin (m+1) → ℝ) → (Fin m → ℝ), Continuous F →
    (∀ v, F (-v) = -F v) → ∃ v, v ≠ 0 ∧ F v = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def majority {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  ∑ u ∈ s.powerset.filter (fun u ↦ s.card < 2*u.card), ∏ a ∈ u, max (f a) 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem majority_pos {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 < majority s f ↔ s.card < 2*(s.filter fun a ↦ 0 < f a).card := by
  classical
  unfold majority
  rw [sum_pos_iff_of_nonneg (fun _ _ ↦ prod_nonneg fun _ _ ↦ le_max_right _ _)]
  constructor
  · rintro ⟨u,hu,hp⟩
    obtain ⟨hus,hm⟩ := mem_filter.mp hu
    apply lt_of_lt_of_le hm
    gcongr
    intro a ha
    refine mem_filter.mpr ⟨mem_powerset.mp hus ha,?_⟩
    by_contra! h
    have hz := prod_eq_zero (f := fun x ↦ max (f x) 0) ha (max_eq_right h)
    linarith
  · intro h
    refine ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),h⟩,?_⟩
    exact prod_pos fun a ha ↦ (mem_filter.mp ha).2.trans_le (le_max_left _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bisected_of_equal {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : majority s f = majority s (fun a ↦ -f a)) :
    2*(s.filter fun a ↦ 0 < f a).card ≤ s.card ∧
    2*(s.filter fun a ↦ f a < 0).card ≤ s.card := by
  classical
  have dis : Disjoint (s.filter fun a ↦ 0 < f a) (s.filter fun a ↦ f a < 0) := by
    refine disjoint_left.mpr fun a ha hb ↦ ?_
    exact (mem_filter.mp ha).2.not_gt (mem_filter.mp hb).2
  have total := card_le_card (union_subset (filter_subset (0 < f ·) s) (filter_subset (f · < 0) s))
  rw [card_union_of_disjoint dis] at total
  have iff' := (majority_pos s f).symm.trans ((show 0 < majority s f ↔
      0 < majority s (fun a ↦ -f a) by rw [h]).trans (majority_pos s _))
  simp only [neg_pos] at iff'
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polynomial_bisection_of_odd_zero {m r : ℕ} (bu : OddZero m)
    (S : Fin m → Finset (Fin r → ℝ)) (b : Fin (m+1) → MvPolynomial (Fin r) ℝ)
    (ind : LinearIndependent ℝ b) :
    ∃ v : Fin (m+1) → ℝ, let P := ∑ i, v i • b i
      P ≠ 0 ∧ ∀ j, 2*((S j).filter fun x ↦ 0 < eval x P).card ≤ (S j).card ∧
        2*((S j).filter fun x ↦ eval x P < 0).card ≤ (S j).card := by
  classical
  let w (v : Fin (m+1) → ℝ) (x : Fin r → ℝ) := ∑ i, v i * eval x (b i)
  let F (v : Fin (m+1) → ℝ) (j : Fin m) := majority (S j) (w v) - majority (S j) (w (-v))
  have cont : Continuous F := by
    apply continuous_pi
    intro j
    dsimp [F, majority, w]
    fun_prop
  have odd : ∀ v, F (-v) = -F v := by intro v; ext j; simp [F]
  obtain ⟨v,hv,hzero⟩ := bu F cont odd
  refine ⟨v,?_,?_⟩
  · intro h
    apply hv
    ext i
    exact (linearIndependent_iff'.mp ind univ v h i (mem_univ i))
  · intro j
    have h := congrFun hzero j
    change majority (S j) (w v) - majority (S j) (w (-v)) = 0 at h
    have neg : w (-v) = fun a ↦ -(w v a) := by funext a; simp [w, ← sum_neg_distrib]
    rw [neg] at h
    simpa [w] using bisected_of_equal (S j) (w v) (sub_eq_zero.mp h)
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Coord := Fin 3 → ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Poly₃ := MvPolynomial (Fin 3) ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polynomial_ham_sandwich {m d r : ℕ} (bu : OddZero m) (hm : m < (d+1)^r)
    (S : Fin m → Finset (Fin r → ℝ)) :
    ∃ P : MvPolynomial (Fin r) ℝ, P ≠ 0 ∧ P.totalDegree ≤ r*d ∧ ∀ j,
      2*((S j).filter fun x ↦ 0 < eval x P).card ≤ (S j).card ∧
      2*((S j).filter fun x ↦ eval x P < 0).card ≤ (S j).card := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (m+1) ↪ (Fin r → Fin (d+1))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let f (i : Fin (m+1)) : Fin r →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j ↦ (e i j).val)
  have hf : Function.Injective f := by
    intro i j h
    apply e.injective
    funext k
    exact Fin.ext (congrArg (fun s : Fin r →₀ ℕ ↦ s k) h)
  let b := (basisMonomials (Fin r) ℝ) ∘ f
  have ind : LinearIndependent ℝ b := (basisMonomials _ _).linearIndependent.comp f hf
  obtain ⟨v,hP,hb⟩ := polynomial_bisection_of_odd_zero bu S b ind
  refine ⟨_,hP,totalDegree_finsetSum_le ?_,hb⟩
  intro i _
  apply (totalDegree_smul_le ..).trans
  change ((basisMonomials (Fin r) ℝ) (f i)).totalDegree ≤ _
  rw [coe_basisMonomials, totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : Fin r, d := sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (e i j).isLt
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SignPartition {r : ℕ} (S : Finset (Fin r → ℝ)) (j : ℕ) (P : MvPolynomial (Fin r) ℝ) : Prop :=
  ∃ U : Fin (2^j) → Set (Fin r → ℝ), (∀ i, IsOpen (U i)) ∧
    (∀ i k, i ≠ k → Disjoint (U i) (U k)) ∧
    (∀ x, eval x P ≠ 0 ↔ ∃ i, x ∈ U i) ∧
    ∀ i, 2^j * (S.filter fun x ↦ x ∈ U i).card ≤ S.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def partitionDegree : ℕ → ℕ
  | 0 => 0
  | j+1 => partitionDegree j + 3 * 2^(j/3+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem partition_degree_bound (j : ℕ) :
    partitionDegree j + 18 = 6 * (3+j % 3) * 2^(j/3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [partitionDegree, pow_succ]
    by_cases hr : j % 3 = 2
    · rw [show (j+1) % 3 = 0 by omega, show (j+1)/3 = j/3+1 by omega, pow_succ]
      rw [hr] at ih
      omega
    · rw [show (j+1) % 3 = j % 3+1 by omega, show (j+1)/3 = j/3 by omega]
      linarith only [ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem partition_step_dim {r d : ℕ} {S : Finset (Fin r → ℝ)} {j : ℕ}
    {P : MvPolynomial (Fin r) ℝ}
    (part : SignPartition S j P) (bu : OddZero (2^j)) (hm : 2^j < (d+1)^r) :
    ∃ Q : MvPolynomial (Fin r) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ r*d ∧ SignPartition S (j+1) (P*Q) := by
  classical
  obtain ⟨U,ho,hd,hcov,hs⟩ := part
  let T (i : Fin (2^j)) := S.filter (fun x ↦ x ∈ U i)
  obtain ⟨Q,hQ,hdeg,hbis⟩ := polynomial_ham_sandwich bu hm T
  refine ⟨Q,hQ,hdeg,?_⟩
  let e : Fin (2^j) × Fin 2 ≃ Fin (2^(j+1)) := finProdFinEquiv
  let V (i : Fin (2^j)) (k : Fin 2) := U i ∩
    (if k = 0 then {x : Fin r → ℝ | 0 < eval x Q} else {x | eval x Q < 0})
  refine ⟨fun t ↦ V (e.symm t).1 (e.symm t).2,?_,?_,?_,?_⟩
  · intro t
    apply (ho _).inter
    split
    · exact isOpen_lt continuous_const Q.continuous_eval
    · exact isOpen_lt Q.continuous_eval continuous_const
  · intro t u htu
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    obtain ⟨⟨i',k'⟩,rfl⟩ := e.surjective u
    simp only [Equiv.symm_apply_apply]
    by_cases h : i = i'
    · subst i'
      have hkk : k ≠ k' := by rintro rfl; exact htu rfl
      fin_cases k <;> fin_cases k' <;>
        simp_all [V, Set.disjoint_left]
      all_goals intros; linarith
    · exact (hd i i' h).mono Set.inter_subset_left Set.inter_subset_left
  · intro x
    rw [map_mul, mul_ne_zero_iff, hcov]
    constructor
    · rintro ⟨⟨i,hi⟩,hx⟩
      rcases lt_or_gt_of_ne hx with hn|hp
      · exact ⟨e (i,1), by simp [V,hi,hn]⟩
      · exact ⟨e (i,0), by simp [V,hi,hp]⟩
    · rintro ⟨t,ht⟩
      obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
      simp only [Equiv.symm_apply_apply] at ht
      refine ⟨⟨i,ht.1⟩,?_⟩
      fin_cases k
      · exact ne_of_gt (by simpa [V] using ht.2)
      · exact ne_of_lt (by simpa [V] using ht.2)
  · intro t
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    simp only [Equiv.symm_apply_apply, pow_succ, Nat.mul_assoc]
    apply le_trans _ (hs i)
    apply Nat.mul_le_mul_left
    fin_cases k
    · simpa [V,T,filter_filter] using (hbis i).1
    · simpa [V,T,filter_filter] using (hbis i).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem partition_step {S : Finset Coord} {j : ℕ} {P : Poly₃}
    (part : SignPartition S j P) (bu : OddZero (2^j)) :
    ∃ Q : Poly₃, Q ≠ 0 ∧ Q.totalDegree ≤ 3*2^(j/3+1) ∧ SignPartition S (j+1) (P*Q) := by
  classical
  let d := 2^(j/3+1)
  have hm : 2^j < (d+1)^3 := by
    have h : 2^j ≤ d^3 := by
      dsimp [d]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact h.trans_lt (Nat.pow_lt_pow_left (by omega) (by decide))
  exact partition_step_dim part bu hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polynomial_partition_of_odd_zero (bu : ∀ m, OddZero m) (S : Finset Coord) (j : ℕ) :
    ∃ P : Poly₃, P ≠ 0 ∧ P.totalDegree ≤ 30*2^(j/3) ∧ SignPartition S j P := by
  classical
  suffices h : ∃ P : Poly₃, P ≠ 0 ∧ P.totalDegree ≤ partitionDegree j ∧ SignPartition S j P by
    obtain ⟨P,hP,hd,hpart⟩ := h
    refine ⟨P,hP,hd.trans ?_,hpart⟩
    have hb := partition_degree_bound j
    have hrem : j % 3 ≤ 2 := by omega
    nlinarith [Nat.mul_le_mul_right (2^(j/3)) (Nat.mul_le_mul_left 6 (Nat.add_le_add_left hrem 3))]
  induction j with
  | zero =>
    exact ⟨1,one_ne_zero,by simp [partitionDegree],fun _ ↦ Set.univ,fun _ ↦ isOpen_univ,
      fun i k h ↦ False.elim (h (Subsingleton.elim (α := Fin 1) i k)),by simp,by simp⟩
  | succ j ih =>
    obtain ⟨P,hP,hd,hpart⟩ := ih
    obtain ⟨Q,hQ,hdeg,hnew⟩ := partition_step hpart (bu _)
    exact ⟨P*Q,mul_ne_zero hP hQ,(totalDegree_mul ..).trans (Nat.add_le_add hd hdeg),hnew⟩
end OMA
namespace OMA
open Finset MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_wall_dichotomy {r : ℕ} (P : MvPolynomial (Fin r) ℝ) (a v : Fin r → ℝ) :
    (∀ t : ℝ, eval (fun i ↦ a i + t*v i) P = 0) ∨
    ∀ Z : Finset ℝ, (∀ t ∈ Z, eval (fun i ↦ a i + t*v i) P = 0) →
      Z.card ≤ P.totalDegree := by
  classical
  let f (i : Fin r) : Polynomial ℝ := Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)
  let F := eval₂Hom Polynomial.C f
  have hf (i) : (f i).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have degree : (F P).natDegree ≤ P.totalDegree := by
    conv_lhs => rw [P.as_sum, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    change (eval₂Hom Polynomial.C f (monomial s (P.coeff s))).natDegree ≤ _
    rw [eval₂Hom_monomial]
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, zero_add]
    apply (Polynomial.natDegree_prod_le ..).trans
    apply le_trans _ (le_totalDegree hs)
    apply sum_le_sum
    intro i _
    exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (s i) (hf i))
  have ev (t : ℝ) : (F P).eval t = eval (fun i ↦ a i + t*v i) P := by
    change Polynomial.evalRingHom t (eval₂Hom _ _ _) = _
    rw [map_eval₂Hom]
    apply eval₂Hom_congr
    · ext; simp
    · funext i
      simp [f]
      exact mul_comm _ _
    · rfl
  by_cases h : F P = 0
  · left; intro t; rw [← ev,h,Polynomial.eval_zero]
  · right; intro Z hZ
    apply le_trans _ degree
    apply Polynomial.card_le_degree_of_subset_roots
    intro t ht
    exact (Polynomial.mem_roots h).mpr ((ev t).trans (hZ t ht))
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_region_count {r : ℕ} {ι : Type*} [Fintype ι] (U : ι → Set (Fin r → ℝ))
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (P : MvPolynomial (Fin r) ℝ) (hc : ∀ x, eval x P ≠ 0 ↔ ∃ i, x ∈ U i)
    (a v : Fin r → ℝ) :
    (univ.filter (fun i ↦ ∃ t : ℝ, (fun j ↦ a j+t*v j) ∈ U i)).card ≤ P.totalDegree+1 := by
  classical
  let l (t : ℝ) (j : Fin r) := a j + t*v j
  let H := univ.filter (fun i ↦ ∃ t, l t ∈ U i)
  change H.card ≤ _
  have hcont : Continuous l := by unfold l; fun_prop
  obtain hall | hb := line_wall_dichotomy P a v
  · have emp : H = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨t,ht⟩ := (mem_filter.mp hi).2
      exact (hc _).2 ⟨i,ht⟩ (hall t)
    simp [emp]
  let Z := {t : ℝ | eval (l t) P = 0}
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨T,hT,ht⟩ := Set.Infinite.exists_subset_card_eq hinf (P.totalDegree+1)
    have := hb T (fun t h ↦ hT h)
    omega
  let R := hfin.toFinset
  have hR (t : ℝ) : t ∈ R ↔ eval (l t) P = 0 := hfin.mem_toFinset
  have hsize := hb R (fun t h ↦ (hR t).1 h)
  let rank (t : ℝ) := (R.filter (· < t)).card
  have same {t u : ℝ} {i j : ι} (htu : t ≤ u) (hi : l t ∈ U i) (hj : l u ∈ U j)
      (hr : rank t = rank u) : i = j := by
    have mono : R.filter (· < t) ⊆ R.filter (· < u) := by
      intro x hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hl.trans_le htu⟩
    have eqf := eq_of_subset_of_card_le mono hr.ge
    have outside (z : ℝ) (hz : z ∈ Set.Icc t u) : eval (l z) P ≠ 0 := by
      intro he
      have hzu : z < u := lt_of_le_of_ne hz.2 (by rintro rfl; exact (hc _).2 ⟨j,hj⟩ he)
      have mem : z ∈ R.filter (· < u) := mem_filter.mpr ⟨(hR z).2 he,hzu⟩
      rw [← eqf] at mem
      exact hz.1.not_gt (mem_filter.mp mem).2
    by_contra hij
    let V := ⋃ k : {k : ι // k ≠ i}, l ⁻¹' U k
    have hV : IsOpen V := isOpen_iUnion (fun k ↦ (ho _).preimage hcont)
    have dis : Disjoint (l ⁻¹' U i) V := by
      apply Set.disjoint_left.mpr
      intro x hx hVx
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hVx
      exact Set.disjoint_left.mp (hd i k k.2.symm) hx hk
    have cov : Set.Icc t u ⊆ (l ⁻¹' U i) ∪ V := by
      intro x hx
      obtain ⟨k,hk⟩ := (hc _).mp (outside _ hx)
      by_cases he : k = i
      · subst k; exact Or.inl hk
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,he⟩,hk⟩)
    have inU := isPreconnected_Icc.subset_left_of_subset_union ((ho i).preimage hcont) hV dis
      cov ⟨t,⟨le_rfl,htu⟩,hi⟩
    exact Set.disjoint_left.mp (hd i j hij) (inU (Set.right_mem_Icc.mpr htu)) hj
  let t (i : ι) : ℝ := if h : ∃ t, l t ∈ U i then h.choose else 0
  have hit (i : ι) (h : i ∈ H) : l (t i) ∈ U i := by
    have hi := (mem_filter.mp h).2
    simpa only [t, dite_eq_left hi] using hi.choose_spec
  have le : H.card ≤ (range (R.card+1)).card := by
    apply card_le_card_of_injOn (fun i ↦ rank (t i))
    · intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le ..))
    · intro i hi j hj he
      rcases le_total (t i) (t j) with h|h
      · exact same h (hit i hi) (hit j hj) he
      · exact (same h (hit j hj) (hit i hi) he.symm).symm
  rw [card_range] at le
  omega
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem partition_of_degree_budget (bu : ∀ m, OddZero m) (S : Finset (Fin 3 → ℝ))
    (D : ℕ) (hD : 0 < D) : ∃ (j : ℕ) (P : MvPolynomial (Fin 3) ℝ),
    P ≠ 0 ∧ P.totalDegree ≤ D ∧ 2^j ≤ D^3 ∧ D^3 ≤ 60^3 * 2^j ∧ SignPartition S j P := by
  classical
  by_cases h : 30 ≤ D
  · let k := Nat.log 2 (D/30)
    have hlow := Nat.pow_log_le_self 2 (by omega : D/30 ≠ 0)
    have hhigh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D/30)
    change 2^k ≤ D/30 at hlow
    change D/30 < 2^(k+1) at hhigh
    rw [pow_succ] at hhigh
    have lo : 30*2^k ≤ D := by omega
    have hi : D ≤ 60*2^k := by omega
    obtain ⟨P,hp,hd,hpart⟩ := polynomial_partition_of_odd_zero bu S (k*3)
    refine ⟨k*3,P,hp,hd.trans (by simpa using lo),?_,?_,hpart⟩
    · rw [pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    · simpa [pow_mul, mul_pow] using Nat.pow_le_pow_left hi 3
  · have hpart : SignPartition S 0 1 :=
      ⟨fun _ ↦ Set.univ,fun _ ↦ isOpen_univ,
        fun i k hk ↦ False.elim (hk (Subsingleton.elim (α := Fin 1) i k)),by simp,by simp⟩
    refine ⟨0,1,one_ne_zero,by simp,by simpa using Nat.one_le_pow 3 D hD,?_,hpart⟩
    simpa using Nat.pow_le_pow_left (show D ≤ 60 by omega) 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_line_region_count {r : ℕ} {ι κ : Type*} [Fintype ι] (L : Finset κ)
    (U : ι → Set (Fin r → ℝ)) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (P : MvPolynomial (Fin r) ℝ)
    (hc : ∀ x, eval x P ≠ 0 ↔ ∃ i, x ∈ U i) (a v : κ → Fin r → ℝ) :
    (∑ i, (L.filter (fun l ↦ ∃ t : ℝ, (fun j ↦ a l j+t*v l j) ∈ U i)).card) ≤
      L.card * (P.totalDegree+1) := by
  classical
  let hits (i : ι) (l : κ) := ∃ t : ℝ, (fun j ↦ a l j+t*v l j) ∈ U i
  change (∑ i, (L.filter (hits i)).card) ≤ _
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ L, (P.totalDegree+1) := by
      apply sum_le_sum
      intro l _
      simpa only [card_filter] using line_region_count U ho hd P hc (a l) (v l)
    _ = _ := by simp
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_count_linear {s l M A B : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hcap : s ≤ M) (hst : s ≤ A*l^2 + B*l) :
    s ≤ (Real.sqrt (2*A*M) + 2*B)*l := by
  have hm := hs.trans hcap
  by_cases h : s ≤ 2*B*l
  · nlinarith [mul_nonneg (Real.sqrt_nonneg (2*A*M)) hl]
  · have h₁ : s ≤ (2*A)*l^2 := by linarith
    have h₂ := mul_le_mul hcap h₁ hs hm
    have h₃ := Real.sq_sqrt (show 0 ≤ 2*A*M by positivity)
    have he : s^2 ≤ (Real.sqrt (2*A*M)*l)^2 := by
      nlinarith only [h₂,congrArg (fun x : ℝ ↦ x*l^2) h₃]
    have hle := le_of_sq_le_sq he (mul_nonneg (Real.sqrt_nonneg _) hl)
    nlinarith [mul_nonneg hb hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cellular_incidence_bound {ι κ : Type*} [Fintype ι]
    (S : Finset (Fin 3 → ℝ)) (L : Finset κ) (a v : κ → Fin 3 → ℝ)
    (k : ℕ) (A B M : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (rich : ∀ x ∈ S, k ≤ (L.filter fun l ↦ ∃ t : ℝ, x = (fun j ↦ a l j+t*v l j)).card)
    (st : ∀ T ⊆ S, ∀ F ⊆ L,
      (∀ x ∈ T, k ≤ (F.filter fun l ↦ ∃ t : ℝ, x = (fun j ↦ a l j+t*v l j)).card) →
      (T.card : ℝ) ≤ A*(F.card : ℝ)^2 + B*F.card)
    (U : ι → Set (Fin 3 → ℝ)) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (P : MvPolynomial (Fin 3) ℝ)
    (hc : ∀ x, eval x P ≠ 0 ↔ ∃ i, x ∈ U i)
    (hcap : ∀ i, ((S.filter fun x ↦ x ∈ U i).card : ℝ) ≤ M) :
    ((S.filter fun x ↦ eval x P ≠ 0).card : ℝ) ≤
      (Real.sqrt (2*A*M)+2*B) * (L.card * (P.totalDegree+1) : ℝ) := by
  classical
  let T (i : ι) := S.filter (fun x ↦ x ∈ U i)
  let F (i : ι) := L.filter (fun l ↦ ∃ t : ℝ, (fun j ↦ a l j+t*v l j) ∈ U i)
  let D := Real.sqrt (2*A*M)+2*B
  have cover : S.filter (fun x ↦ eval x P ≠ 0) = univ.biUnion T := by
    ext x
    simp only [T, mem_filter, hc, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hx,i,hi⟩
      exact ⟨i,hx,hi⟩
    · rintro ⟨i,hx,hi⟩
      exact ⟨hx,i,hi⟩
  have sc : (S.filter fun x ↦ eval x P ≠ 0).card ≤ ∑ i, (T i).card := by
    rw [cover]
    exact card_biUnion_le
  have bound (i : ι) : ((T i).card : ℝ) ≤ D * (F i).card := by
    apply cell_count_linear (by positivity) (by positivity) ha hb (hcap i)
    apply st _ (filter_subset ..) _ (filter_subset ..)
    intro x hx
    apply (rich x (mem_filter.mp hx).1).trans
    apply card_le_card
    intro l hl
    obtain ⟨hl,⟨t,ht⟩⟩ := mem_filter.mp hl
    apply mem_filter.mpr
    exact ⟨mem_filter.mpr ⟨hl,t,ht ▸ (mem_filter.mp hx).2⟩,t,ht⟩
  have lc := total_line_region_count L U ho hd P hc a v
  have lc' : (∑ i, ((F i).card : ℝ)) ≤ (L.card : ℝ)*(P.totalDegree+1) := by exact_mod_cast lc
  calc
    _ ≤ ∑ i, ((T i).card : ℝ) := by exact_mod_cast sc
    _ ≤ ∑ i, D * (F i).card := sum_le_sum fun i _ ↦ bound i
    _ = D * ∑ i, ((F i).card : ℝ) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left lc' (by dsimp [D]; positivity)
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ESLine.coords (l : ESLine) (t : ℝ) : Fin 3 → ℝ :=
  ![t,l.x+t*l.u,l.y+t*l.v]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def complexCoords (l : ESLine) (t : ℂ) : Fin 3 → ℂ :=
  ![t,(l.x : ℂ)+t*l.u,(l.y : ℂ)+t*l.v]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linear_subst_degree {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]
    (c : R →+* S) (g : σ → MvPolynomial τ S) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (P : MvPolynomial σ R) :
    (eval₂Hom (C.comp c) g P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul ..).trans
  rw [RingHom.comp_apply,totalDegree_C,zero_add]
  apply (totalDegree_finsetProd ..).trans
  apply le_trans _ (le_totalDegree hs)
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (s i) (hg i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev ComplexSurface := MvPolynomial (Fin 3) ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def sliceVars : Fin 3 → Poly₂ :=
  ![C Complex.I,X 0+X 1,C Complex.I*(X 0-X 1)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def heightSlice (P : ComplexSurface) : Poly₂ :=
  eval₂Hom C sliceVars P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heightSlice_degree (P : ComplexSurface) :
    (heightSlice P).totalDegree ≤ P.totalDegree := by
  apply linear_subst_degree (RingHom.id ℂ)
  intro i
  fin_cases i
  · simp [sliceVars]
  · exact (totalDegree_add ..).trans (by simp)
  · apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub ..).trans (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_heightSlice (P : ComplexSurface) (w : Fin 2 → ℂ) :
    eval w (heightSlice P) = eval ![Complex.I, w 0+w 1, Complex.I*(w 0-w 1)] P := by
  unfold heightSlice
  rw [map_eval₂Hom]
  apply eval₂Hom_congr
  · ext; simp
  · funext i
    fin_cases i <;> simp [sliceVars]
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slice_factor {P : ComplexSurface} (hz : heightSlice P = 0) :
    ∃ Q : ComplexSurface, P = (X 0-C Complex.I)*Q := by
  let e := finSuccEquiv ℂ 2
  have root : (e P).eval (C Complex.I) = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [eval_polynomial_eval_finSuccEquiv]
    let v : Fin 2 → ℂ := ![(w 0-Complex.I*w 1)/2,(w 0+Complex.I*w 1)/2]
    have hx : v 0 + v 1 = w 0 := by dsimp [v]; ring
    have hy : Complex.I*(v 0-v 1) = w 1 := by
      dsimp [v]
      linear_combination -(w 1)*Complex.I_mul_I
    have he := eval_heightSlice P v
    rw [hz,map_zero,hx,hy] at he
    convert he.symm using 2
    · apply congrArg eval
      funext i; fin_cases i <;> simp <;> rfl
    · simp
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr root
  refine ⟨e.symm q,e.injective ?_⟩
  rw [map_mul,map_sub,e.apply_symm_apply,hq]
  simp [e,finSuccEquiv_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_at_I {P : ComplexSurface} {l : ESLine}
    (h : ∀ t : ℝ, eval (complexCoords l t) P = 0) :
    eval (complexCoords l Complex.I) P = 0 := by
  let g : Fin 3 → Polynomial ℂ := ![Polynomial.X, Polynomial.C (l.x : ℂ) +
    Polynomial.X*Polynomial.C (l.u : ℂ), Polynomial.C (l.y : ℂ)+Polynomial.X*Polynomial.C (l.v : ℂ)]
  let q := eval₂Hom Polynomial.C g P
  have ev (t : ℂ) : q.eval t = eval (complexCoords l t) P := by
    change Polynomial.evalRingHom t (eval₂Hom _ _ _) = _
    rw [map_eval₂Hom]
    apply eval₂Hom_congr
    · ext; simp
    · funext i
      fin_cases i <;> simp [g,complexCoords] <;> exact mul_comm _ _
    · rfl
  have z : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨r,rfl⟩
    exact (ev (r : ℂ)).trans (h r)
  rw [← ev,z,Polynomial.eval_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_zero_count (A : Finset Point) (L : Finset Pair) (hL : L ⊆ A ×ˢ A)
    (P : Poly₂) (hP : P ≠ 0) (hv : ∀ q ∈ L, eval ![leftCoord q.1,rightCoord q.2] P = 0) :
    L.card ≤ P.totalDegree*(2*A.card) := by
  classical
  obtain h | ⟨q,hq⟩ := L.eq_empty_or_nonempty
  · simp [h]
  let S := A.image leftCoord ∪ A.image rightCoord
  have hs : S.Nonempty := ⟨_,mem_union_left _ (mem_image_of_mem _ (mem_product.mp (hL hq)).1)⟩
  let V := (Fintype.piFinset fun _ : Fin 2 ↦ S).filter (fun v ↦ eval v P = 0)
  have inj : L.card ≤ V.card := by
    apply card_le_card_of_injOn (fun ab : Pair ↦ ![leftCoord ab.1,rightCoord ab.2])
    · intro ab hab
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hv ab hab⟩
      intro i
      fin_cases i
      · exact mem_union_left _ (mem_image_of_mem _ (mem_product.mp (hL hab)).1)
      · exact mem_union_right _ (mem_image_of_mem _ (mem_product.mp (hL hab)).2)
    · intro ab _ cd _ he
      have h₀ := congrFun he 0
      have h₁ := congrFun he 1
      change leftCoord ab.1 = leftCoord cd.1 at h₀
      change rightCoord ab.2 = rightCoord cd.2 at h₁
      exact Prod.ext (point_ext (congrArg Complex.re h₀) (neg_inj.mp (congrArg Complex.im h₀)))
        (point_ext (congrArg Complex.re h₁) (congrArg Complex.im h₁))
  have hspos : 0 < (S.card : ℚ≥0) := by exact_mod_cast hs.card_pos
  have sz := schwartz_zippel_totalDegree hP S
  change (V.card : ℚ≥0) / (S.card : ℚ≥0)^2 ≤ _ at sz
  rw [div_le_div_iff₀ (by positivity) hspos] at sz
  have h' : (V.card : ℚ≥0)*S.card ≤ (P.totalDegree * (S.card : ℚ≥0))*S.card := by
    simpa [pow_two,mul_assoc] using sz
  have hV : V.card ≤ P.totalDegree * S.card := by exact_mod_cast le_of_mul_le_mul_right h' hspos
  exact inj.trans (hV.trans (Nat.mul_le_mul_left _ (by
    rw [two_mul]; exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem surface_cap_complex (P : ComplexSurface) (hP : P ≠ 0)
    (A : Finset Point) (L : Finset Pair) (hL : L ⊆ A ×ˢ A)
    (vanish : ∀ q ∈ L, ∀ t : ℝ, eval (complexCoords (esLine q.1 q.2) t) P = 0) :
    L.card ≤ P.totalDegree*(2*A.card) := by
  classical
  by_cases hz : heightSlice P = 0
  · obtain ⟨Q,he⟩ := slice_factor hz
    let F : ComplexSurface := X 0 - C Complex.I
    have hF : F.totalDegree ≠ 0 := by
      intro h
      have e := totalDegree_eq_zero_iff_eq_C.mp h
      have e₀ := congrArg (fun p : ComplexSurface ↦ eval (fun _ ↦ 0) p) e
      have e₁ := congrArg (fun p : ComplexSurface ↦ eval (fun _ ↦ 1) p) e
      simp only [F,map_sub,eval_X,eval_C] at e₀ e₁
      exact one_ne_zero (by linear_combination e₁ - e₀ : (1 : ℂ) = 0)
    have hQ : Q ≠ 0 := by rintro rfl; simp_all
    have deg : P.totalDegree = F.totalDegree + Q.totalDegree := by
      rw [he,totalDegree_mul_of_isDomain (by rintro h; simp [F,h] at hF) hQ]
    have lt : Q.totalDegree < P.totalDegree := by omega
    have small := surface_cap_complex Q hQ A L hL (by
      intro q hq t
      have ht := vanish q hq t
      rw [he,map_mul,map_sub,eval_X,eval_C] at ht
      apply (mul_eq_zero.mp ht).resolve_left
      intro h
      have bad := congrArg Complex.im (sub_eq_zero.mp h)
      simp [complexCoords] at bad)
    exact small.trans (Nat.mul_le_mul_right _ lt.le)
  · apply le_trans _ (Nat.mul_le_mul_right _ (heightSlice_degree P))
    apply grid_zero_count A L hL _ hz
    intro q hq
    rw [eval_heightSlice]
    convert trace_at_I (vanish q hq) using 2
    apply congrArg eval
    funext i
    fin_cases i <;> apply Complex.ext <;>
      simp [complexCoords,leftCoord,rightCoord,esLine,Complex.mul_re,Complex.mul_im] <;> ring
termination_by P.totalDegree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem surface_line_cap (P : MvPolynomial (Fin 3) ℝ) (hp : P ≠ 0) (A : Finset Point) :
    ((A ×ˢ A).filter (fun q ↦ ∀ t : ℝ, eval ((esLine q.1 q.2).coords t) P = 0)).card ≤
      P.totalDegree * (2*A.card) := by
  classical
  let Q := MvPolynomial.map Complex.ofRealHom P
  have hn : Q ≠ 0 := (map_injective _ Complex.ofReal_injective).ne (by simpa using hp)
  have hd : Q.totalDegree ≤ P.totalDegree := by
    unfold Q
    rw [map_eq_eval₂Hom_C_comp]
    apply linear_subst_degree Complex.ofRealHom X
    simp
  apply le_trans _ (Nat.mul_le_mul_right _ hd)
  apply surface_cap_complex Q hn _ _ (filter_subset ..)
  intro q hq t
  have h := (mem_filter.mp hq).2 t
  let l := esLine q.1 q.2
  have ec : complexCoords l (t : ℂ) = fun j ↦ ((l.coords t j : ℝ) : ℂ) := by
    funext i
    fin_cases i <;> simp [complexCoords,ESLine.coords]
  rw [show esLine q.1 q.2 = l from rfl, ec]
  change eval _ (MvPolynomial.map _ P) = _
  rw [eval_map]
  have eq := map_eval₂Hom (RingHom.id ℝ) (l.coords t) Complex.ofRealHom P
  change Complex.ofRealHom (eval (l.coords t) P) = _ at eq
  rw [h,map_zero] at eq
  exact eq.symm
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base (q : Pair) : Coord := ![0,(esLine q.1 q.2).x,(esLine q.1 q.2).y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dir (q : Pair) : Coord := ![1,(esLine q.1 q.2).u,(esLine q.1 q.2).v]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def onLine (x : Coord) (q : Pair) : Prop :=
  ∃ t : ℝ, x = (fun j ↦ base q j + t*dir q j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem param (q : Pair) (t : ℝ) :
    (fun j ↦ base q j + t*dir q j) = (esLine q.1 q.2).coords t := by
  funext j
  fin_cases j <;> simp [base,dir,ESLine.coords]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RichOn (S : Finset (Fin 3 → ℝ)) (F : Finset Pair) (k : ℕ) : Prop :=
  ∀ x ∈ S, k ≤ (F.filter (onLine x)).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PlanarIncidenceBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Finset Point) (F : Finset Pair), F ⊆ A ×ˢ A →
    ∀ (k : ℕ), 2 ≤ k → ∀ S : Finset (Fin 3 → ℝ), RichOn S F k →
      (S.card : ℝ) ≤ C/(k : ℝ)^3 * (F.card : ℝ)^2 + C/k * F.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def contained (P : Poly₃) (q : Pair) : Prop :=
  ∀ t : ℝ, eval ((esLine q.1 q.2).coords t) P = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transverse_count (P : Poly₃) (q : Pair) (hq : ¬ contained P q)
    (S : Finset Coord) (hz : ∀ x ∈ S, eval x P = 0) :
    (S.filter (fun x ↦ onLine x q)).card ≤ P.totalDegree := by
  classical
  have ht : ∀ x, onLine x q → x = (esLine q.1 q.2).coords (x 0) := by
    rintro x ⟨t,rfl⟩
    rw [param]
    rfl
  let T := S.filter (fun x ↦ onLine x q)
  let Z := T.image (fun x ↦ x 0)
  have inj : Z.card = T.card := by
    apply card_image_iff.mpr
    intro x hx y hy he
    exact (ht x (mem_filter.mp hx).2).trans ((congrArg (esLine q.1 q.2).coords he).trans (ht y (mem_filter.mp hy).2).symm)
  rw [← show T.card = (S.filter fun x ↦ onLine x q).card from rfl, ← inj]
  rcases line_wall_dichotomy P (base q) (dir q) with all|bound
  · exact (hq (fun t ↦ by simpa only [param] using all t)).elim
  · apply bound
    intro t h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [param,← ht x (mem_filter.mp hx).2]
    exact hz x (mem_filter.mp hx).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wall_split (P : Poly₃) (F : Finset Pair) (S : Finset Coord) (k : ℕ)
    (hk : 2 ≤ k) (rich : RichOn S F k) (hz : ∀ x ∈ S, eval x P = 0) :
    ∃ G : Finset Coord, S.card*k ≤ G.card*k + 3*P.totalDegree*F.card ∧
      RichOn G (F.filter (contained P)) (max 2 ((k+1)/2)) := by
  classical
  let W := F.filter (contained P)
  let V := F.filter (fun q ↦ ¬ contained P q)
  let G := S.filter (fun x ↦ 3*(V.filter (onLine x)).card < k)
  let B := S.filter (fun x ↦ ¬ 3*(V.filter (onLine x)).card < k)
  have split : G.card+B.card = S.card := card_filter_add_card_filter_not ..
  have inc : ∑ x ∈ B, (V.filter (onLine x)).card = ∑ q ∈ V, (B.filter (fun x ↦ onLine x q)).card := by
    simp_rw [card_filter]; rw [sum_comm]
  have bad : B.card*k ≤ 3*P.totalDegree*F.card := by
    calc
      _ = ∑ _ ∈ B, k := by simp
      _ ≤ ∑ x ∈ B, 3*(V.filter (onLine x)).card :=
        sum_le_sum fun x hx ↦ Nat.le_of_not_gt (mem_filter.mp hx).2
      _ = 3*∑ q ∈ V, (B.filter (fun x ↦ onLine x q)).card := by rw [← mul_sum,inc]
      _ ≤ 3*∑ _ ∈ V, P.totalDegree := Nat.mul_le_mul_left _ (sum_le_sum fun q hq ↦
        transverse_count P q (mem_filter.mp hq).2 B fun x hx ↦ hz x (mem_filter.mp hx).1)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
        have hv : V.card ≤ F.card := card_filter_le ..
        nlinarith only [Nat.mul_le_mul_right (3*P.totalDegree) hv]
  refine ⟨G,by rw [← split,add_mul]; omega,?_⟩
  intro x hx
  obtain ⟨hs,hgood⟩ := mem_filter.mp hx
  have total := card_filter_add_card_filter_not (s := F.filter (onLine x)) (contained P)
  have eq : (W.filter (onLine x)).card + (V.filter (onLine x)).card =
      (F.filter (onLine x)).card := by simpa [W,V,filter_filter,and_comm] using total
  have := rich x hs
  change max 2 ((k+1)/2) ≤ (W.filter (onLine x)).card
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_fraction {C n m k d s : ℝ} (hC : 1 ≤ C) (hn : 0 < n) (hk : 0 < k)
    (hm : 0 ≤ m) (hd : 1 ≤ d) (hs : 0 ≤ s) (hm₂ : m ≤ n^2)
    (lo : 64*n*k*d ≤ m) (hi : m ≤ 128*n*k*d)
    (large : 10^12*C*n*m ≤ s*k^2) :
    (Real.sqrt (2*(C/k^3)*(s*60^3/d^3))+2*(C/k))*(m*(d+1)) ≤ s/2 := by
  have hc : 0 ≤ C := by linarith
  have hd' : 0 < d := by linarith
  let u := Real.sqrt (2*(C/k^3)*(s*60^3/d^3))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 := Real.sq_sqrt (show 0 ≤ 2*(C/k^3)*(s*60^3/d^3) by positivity)
  change u^2 = _ at hu2
  field_simp at hu2
  have sumb : 512*60^3*C*m*m ≤ s*k^3*d := by
    calc
      _ ≤ 512*60^3*C*(128*n*k*d)*m := by gcongr
      _ ≤ (10^12*C*n*m)*(k*d) := by
        nlinarith only [show 0 ≤ C*n*m*(k*d) by positivity]
      _ ≤ (s*k^2)*(k*d) := by gcongr
      _ = _ := by ring
  have quad : (8*u*m*d)^2 ≤ s^2 := by
    apply le_of_mul_le_mul_right (a := k^3*d^3) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right sumb (show 0 ≤ s*d^2 by positivity),
      congrArg (fun r : ℝ ↦ 64*m^2*d^2*r) hu2,
      show 0 ≤ C*m^2*d^2*s by positivity]
  have root := le_of_sq_le_sq quad hs
  have dk : 64*k*d ≤ n := by
    apply le_of_mul_le_mul_left (a := n) _ hn
    nlinarith only [lo,hm₂]
  have lin : 16*(C/k)*m*d ≤ s := by
    apply le_of_mul_le_mul_right (a := k^2) _ (by positivity)
    have h : C/k*k = C := div_mul_cancel₀ _ hk.ne'
    nlinarith only [mul_le_mul_of_nonneg_right dk (show 0 ≤ C*m by positivity), large,
      congrArg (fun x : ℝ ↦ 16*x*m*d*k) h, show 0 ≤ C*n*m by positivity]
  change (u+2*(C/k))*(m*(d+1)) ≤ _
  nlinarith only [root,lin,mul_le_mul_of_nonneg_left hd (show 0 ≤ (u+2*(C/k))*m by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem induction_rich (bu : ∀ m, OddZero m) {C : ℝ} (hC : 1 ≤ C)
    (A : Finset Point)
    (st : ∀ F : Finset Pair, F ⊆ A ×ˢ A → ∀ k : ℕ, 2 ≤ k →
      ∀ S : Finset Coord, RichOn S F k →
        (S.card : ℝ) ≤ C/(k : ℝ)^3*(F.card : ℝ)^2 + C/k * F.card)
    (F : Finset Pair) (hF : F ⊆ A ×ˢ A) (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ A.card)
    (S : Finset Coord) (rich : RichOn S F k) :
    (S.card : ℝ)*(k : ℝ)^2 ≤ 10^12*C*A.card*F.card := by
  classical
  let n := A.card
  let m := F.card
  let s := S.card
  change (s : ℝ)*(k : ℝ)^2 ≤ 10^12*C*n*m
  have hn : 0 < n := by dsimp [n]; omega
  have kp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have cp : 0 < C := by linarith
  have mcap : m ≤ n^2 := by simpa [m,n,pow_two] using card_le_card hF
  by_cases small : m < 128*n*k
  · have sb := st F hF k hk S rich
    change (s : ℝ) ≤ C/(k : ℝ)^3*(m : ℝ)^2+C/k*m at sb
    have sm : (m : ℝ) ≤ 128*n*k := by exact_mod_cast small.le
    have kn : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hmul := (le_div_iff₀ (pow_pos kp 3)).mp (show (s : ℝ) ≤
        (C*m^2 + C*m*k^2)/(k : ℝ)^3 from by
      convert sb using 1; field_simp)
    apply le_of_mul_le_mul_right (a := (k : ℝ)) _ kp
    nlinarith only [hmul,mul_le_mul_of_nonneg_right sm (show 0 ≤ C*m by positivity),
      mul_le_mul_of_nonneg_right kn (show 0 ≤ C*m*k by positivity),
      show 0 ≤ C*n*m*k by positivity]
  push Not at small
  let b := 64*n*k
  let d := m/b
  have bp : 0 < b := by dsimp [b]; positivity
  have bm : b ≤ m := by dsimp [b]; nlinarith only [small,show 0 ≤ n*k by positivity]
  have dp : 0 < d := Nat.div_pos bm bp
  have lo : b*d ≤ m := by simpa [d,Nat.mul_comm] using Nat.div_mul_le_self m b
  have hi : m ≤ 2*b*d := by
    have hr := Nat.mod_lt m bp
    have he := Nat.mod_add_div m b
    have hb : b ≤ b*d := by simpa using Nat.mul_le_mul_left b dp
    dsimp [d] at hb ⊢
    nlinarith only [hr,he,hb]
  by_contra! large
  obtain ⟨j,P,hP,deg,_,budget,U,ho,dis,cov,cap⟩ := partition_of_degree_budget bu S d dp
  let M : ℝ := s*60^3/(d : ℝ)^3
  have rd : 0 < (d : ℝ) := by exact_mod_cast dp
  have cap' (i) : ((S.filter fun x ↦ x ∈ U i).card : ℝ) ≤ M := by
    apply (le_div_iff₀ (pow_pos rd 3)).mpr
    exact_mod_cast (show (S.filter fun x ↦ x ∈ U i).card * d^3 ≤ s*60^3 by
      calc
        _ ≤ (S.filter fun x ↦ x ∈ U i).card * (60^3*2^j) := Nat.mul_le_mul_left _ budget
        _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (60^3) (cap i)])
  let O := S.filter fun x ↦ eval x P ≠ 0
  let Z := S.filter fun x ↦ eval x P = 0
  have out := cellular_incidence_bound S F base dir k (C/(k:ℝ)^3) (C/k) M
    (by positivity) (by positivity) rich (fun T _ L hL ↦ st L (hL.trans hF) k hk T)
    U ho dis P cov cap'
  have out' : (O.card : ℝ) ≤ (s : ℝ)/2 := by
    apply out.trans
    apply le_trans _ (cell_fraction (d := (d : ℝ)) hC np kp (Nat.cast_nonneg m) (by exact_mod_cast (show 1 ≤ d from dp))
      (Nat.cast_nonneg s) (by exact_mod_cast mcap) (by exact_mod_cast lo)
      (by exact_mod_cast (show m ≤ 128*n*k*d by dsimp [b] at hi; nlinarith only [hi])) large.le)
    gcongr
  let W := F.filter (contained P)
  have wc : W.card ≤ d*(2*n) := by
    apply (card_le_card (filter_subset_filter _ hF)).trans
    exact (surface_line_cap P hP A).trans (Nat.mul_le_mul_right _ deg)
  have shrink : W.card*32 ≤ m := by
    have hk1 : 1 ≤ k := by omega
    have := Nat.mul_le_mul_right (64*n*d) hk1
    dsimp [b] at lo
    nlinarith only [Nat.mul_le_mul_right 32 wc,this,lo]
  have lt : W.card < F.card := by
    change W.card < m
    have hm := bp.trans_le bm
    omega
  let t := max 2 ((k+1)/2)
  have tk : t ≤ k := by dsimp [t]; omega
  have kt : k ≤ 2*t := by dsimp [t]; omega
  obtain ⟨G,hz,good⟩ := wall_split P F Z k hk (fun x hx ↦ rich x (mem_filter.mp hx).1)
    (fun x hx ↦ (mem_filter.mp hx).2)
  have ih := induction_rich bu hC A st W ((filter_subset ..).trans hF) t (le_max_left ..)
    (tk.trans hkn) G good
  have gbound : (G.card : ℝ)*(k : ℝ)^2 ≤ (s : ℝ)*k^2/8 := by
    have e : (k : ℝ)^2 ≤ (2*(t : ℝ))^2 := by gcongr; exact_mod_cast kt
    have w : (W.card : ℝ)*32 ≤ m := by exact_mod_cast shrink
    nlinarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg G.card),ih,
      mul_le_mul_of_nonneg_left w (show 0 ≤ 10^12*C*n by positivity),large.le]
  have dk : d*k ≤ n := by
    dsimp [b] at lo
    have := Nat.mul_le_mul_left (n*d*k) (by decide : 1 ≤ 64)
    have := Nat.le_of_mul_le_mul_left (c := n) (a := d*k) (b := n) (by nlinarith only [lo,mcap,this]) hn
    exact this
  have z' : Z.card*k ≤ G.card*k + 3*d*m := by
    apply hz.trans
    change _ ≤ G.card*k+3*d*F.card
    gcongr
  have zr : (Z.card : ℝ)*k^2 ≤ (G.card : ℝ)*k^2+3*(n : ℝ)*m := by
    exact_mod_cast (show Z.card*k^2 ≤ G.card*k^2+3*n*m by
      nlinarith only [Nat.mul_le_mul_right k z',Nat.mul_le_mul_right (3*m) dk])
  have sumN : Z.card+O.card = s := card_filter_add_card_filter_not ..
  have sumR : (Z.card : ℝ)+O.card = s := by exact_mod_cast sumN
  have baseN : (n : ℝ)*m ≤ C*n*m := by
    nlinarith only [mul_le_mul_of_nonneg_right hC (show 0 ≤ (n : ℝ)*m by positivity)]
  have ss : 0 < (s : ℝ)*(k : ℝ)^2 := lt_of_le_of_lt (by positivity) large
  nlinarith only [congrArg (fun x : ℝ ↦ x*k^2) sumR,gbound,zr,
    mul_le_mul_of_nonneg_right out' (sq_nonneg (k : ℝ)),large,baseN,ss]
termination_by F.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem solution_of_borsuk_ulam_and_planar_incidence (bu : ∀ m, OddZero m)
    (st : PlanarIncidenceBound) : OMA.DistinctDistanceBound := by
  apply solution_of_incidence
  obtain ⟨C,hC,st⟩ := st
  refine ⟨10^12*C, by positivity, ?_⟩
  intro A k hk hkn B hb
  let vec (p : Space) : Coord := ![p.1,p.2.1,p.2.2]
  have rich : RichOn (B.image vec) (A ×ˢ A) k := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    apply (hb p hp).trans
    apply card_le_card
    intro q hq
    obtain ⟨hq,ht⟩ := mem_filter.mp hq
    apply mem_filter.mpr
    refine ⟨hq,p.1,?_⟩
    rw [param]
    exact congrArg vec ht.symm
  have h := induction_rich bu hC A (st A) (A ×ˢ A) (Subset.rfl) k hk hkn (B.image vec) rich
  have inj : Function.Injective vec := by
    intro p q e
    exact Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (congrFun e 2))
  rw [card_image_iff.mpr inj.injOn,card_product,Nat.cast_mul] at h
  nlinarith only [h]
end OMA
namespace OMA
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev XY := ℝ × ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SzemerediTrotter : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (L S : Finset (ℝ × ℝ)) (k : ℕ), 2 ≤ k →
    (∀ p ∈ S, k ≤ (L.filter fun l ↦ p.2 = l.1+p.1*l.2).card) →
    (S.card : ℝ) ≤ C/(k : ℝ)^3*(L.card : ℝ)^2 + C/k*L.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def projectXY (c : ℝ) (p : XY) : ℝ := p.1+c*p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generic_projection (T : Finset XY) :
    ∃ c : ℝ, Set.InjOn (projectXY c) T := by
  classical
  let bad := (T ×ˢ T).image fun z ↦ (z.2.1-z.1.1)/(z.1.2-z.2.2)
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c,?_⟩
  intro x hx y hy he
  change x.1+c*x.2 = y.1+c*y.2 at he
  by_cases h : x.2 = y.2
  · exact Prod.ext (by linarith [show c*x.2=c*y.2 by rw [h]]) h
  · exfalso
    apply hc
    apply mem_image.mpr
    refine ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_incidence_of_szemeredi_trotter (st : SzemerediTrotter) : PlanarIncidenceBound := by
  classical
  obtain ⟨C,hC,st⟩ := st
  refine ⟨C,hC,?_⟩
  intro A F _ k hk S rich
  let xy (x : Coord) : XY := (x 1,x 2)
  let b (q : Pair) : XY := ((esLine q.1 q.2).x,(esLine q.1 q.2).y)
  let v (q : Pair) : XY := ((esLine q.1 q.2).u,(esLine q.1 q.2).v)
  let T := S.image xy ∪ F.image b ∪ F.image v
  obtain ⟨c,hc⟩ := generic_projection T
  let pt (x : Coord) : XY := (x 0,projectXY c (xy x))
  let line (q : Pair) : XY := (projectXY c (b q),projectXY c (v q))
  have pi' : Set.InjOn pt S := by
    intro x hx y hy he
    have hxy := hc (mem_union_left _ (mem_union_left _ (mem_image_of_mem xy hx)))
      (mem_union_left _ (mem_union_left _ (mem_image_of_mem xy hy))) (congrArg Prod.snd he)
    funext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  have li : Set.InjOn line F := by
    intro q hq r hr he
    have hb := hc (mem_union_left _ (mem_union_right _ (mem_image_of_mem b hq)))
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem b hr))) (congrArg Prod.fst he)
    have hv := hc (mem_union_right _ (mem_image_of_mem v hq))
      (mem_union_right _ (mem_image_of_mem v hr)) (congrArg Prod.snd he)
    apply esLine_injective
    obtain ⟨hx,hy⟩ := Prod.mk.inj hb
    obtain ⟨hu,hw⟩ := Prod.mk.inj hv
    cases e : esLine q.1 q.2
    cases f : esLine r.1 r.2
    simp_all
  have h := st (F.image line) (S.image pt) k hk (by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    apply (rich x hx).trans
    apply card_le_card_of_injOn line
    · intro q hq
      obtain ⟨hq,t,ht⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨mem_image_of_mem line hq,?_⟩
      rw [ht,param]
      dsimp [line,pt,xy,b,v,projectXY,ESLine.coords]
      ring
    · exact li.mono (filter_subset ..))
  simpa only [card_image_iff.mpr li,card_image_iff.mpr pi'] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem solution_of_borsuk_ulam_and_szemeredi_trotter (bu : ∀ m, OddZero m) (st : SzemerediTrotter) :
    OMA.DistinctDistanceBound :=
  solution_of_borsuk_ulam_and_planar_incidence bu (planar_incidence_of_szemeredi_trotter st)
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Coord₂ := Fin 2 → ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def planePartitionDegree : ℕ → ℕ
  | 0 => 0
  | j+1 => planePartitionDegree j + 2*2^(j/2+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plane_partition (bu : ∀ m, OddZero m) (S : Finset Coord₂) (j : ℕ) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 12*2^(j/2) ∧ SignPartition S j P := by
  have hd (i : ℕ) : planePartitionDegree i + 8 = 4*(2+i % 2)*2^(i/2) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [planePartitionDegree,pow_succ]
      by_cases hr : i % 2 = 1
      · rw [show (i+1) % 2 = 0 by omega,show (i+1)/2 = i/2+1 by omega,pow_succ]
        rw [hr] at ih
        omega
      · rw [show (i+1) % 2 = 1 by omega,show (i+1)/2 = i/2 by omega]
        rw [show i % 2 = 0 by omega] at ih
        omega
  suffices ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ planePartitionDegree j ∧ SignPartition S j P by
    obtain ⟨P,hp,hh,part⟩ := this
    refine ⟨P,hp,hh.trans ?_,part⟩
    nlinarith only [hd j,Nat.mul_le_mul_right (2^(j/2)) (show 4*(2+j % 2) ≤ 12 by omega)]
  induction j with
  | zero =>
    exact ⟨1,one_ne_zero,by simp [planePartitionDegree],fun _ ↦ Set.univ,fun _ ↦ isOpen_univ,
      fun i k h ↦ False.elim (h (Subsingleton.elim (α := Fin 1) i k)),by simp,by simp⟩
  | succ j ih =>
    obtain ⟨P,hp,hh,part⟩ := ih
    have m : 2^j < (2^(j/2+1)+1)^2 := by
      apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide : 2 ≠ 0))
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨Q,hq,hD,hnew⟩ := partition_step_dim part (bu _) m
    exact ⟨P*Q,mul_ne_zero hp hq,(totalDegree_mul ..).trans (Nat.add_le_add hh hD),hnew⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def graphPoint (l : XY) (t : ℝ) : Coord₂ := ![t,l.1+t*l.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def graphInc (p : Coord₂) (l : XY) : Prop := p 1 = l.1 + p 0*l.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_repr {p : Coord₂} {l : XY} (h : graphInc p l) : p = graphPoint l (p 0) := by
  funext i; fin_cases i
  · rfl
  · exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidence_pair_bound {X Y : Type*} (S : Finset X) (L : Finset Y)
    (R : X → Y → Prop) (uniq : ∀ a b, a ∈ S → b ∈ S → a ≠ b → ∀ l ∈ L, ∀ m ∈ L,
      R a l → R b l → R a m → R b m → l = m) :
    ∑ a ∈ S, (L.filter (R a)).card ≤ L.card+S.card^2 := by
  classical
  let T (l : Y) := S.filter (fun x ↦ R x l)
  have total : ∑ a ∈ S, (L.filter (R a)).card = ∑ l ∈ L, (T l).card := by
    simp only [card_filter,T]
    rw [sum_comm]
  have pairs : ∑ l ∈ L, (T l).offDiag.card ≤ S.card^2 := by
    rw [← card_biUnion]
    · apply (card_le_card (t := S ×ˢ S) ?_).trans (by rw [card_product,pow_two])
      intro ab hab
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp hab
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hl
      exact mem_product.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩
    · intro l hl m hm hne
      refine disjoint_left.mpr fun ab hab hab' ↦ ?_
      obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hab
      obtain ⟨ha',hb',_⟩ := mem_offDiag.mp hab'
      exact hne (uniq ab.1 ab.2 (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn
        l hl m hm (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp ha').2 (mem_filter.mp hb').2)
  rw [total]
  calc
    _ ≤ ∑ l ∈ L, (1+(T l).offDiag.card) := by
      apply sum_le_sum
      intro l _
      rw [offDiag_card]
      generalize (T l).card = n
      rcases n with _ | n
      · simp
      · nlinarith [Nat.sub_add_cancel (show n+1 ≤ (n+1)*(n+1) by nlinarith)]
    _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_left pairs L.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_through_two {p q : Coord₂} {l m : XY} (hne : p ≠ q)
    (hp : graphInc p l) (hq : graphInc q l) (hp' : graphInc p m) (hq' : graphInc q m) : l = m := by
  have h : p 0 ≠ q 0 := by
    intro eq
    exact hne ((graph_repr hp).trans ((congrArg (graphPoint l) eq).trans (graph_repr hq).symm))
  unfold graphInc at *
  have z : (p 0-q 0)*(l.2-m.2) = 0 := by linarith
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr h))
  exact Prod.ext (by rw [e] at hp; linarith) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_graphs_meet_once {p q : Coord₂} {l m : XY} (hne : l ≠ m)
    (hp : graphInc p l) (hq : graphInc q l) (hp' : graphInc p m) (hq' : graphInc q m) : p = q :=
  Classical.byContradiction fun he ↦ hne (graph_through_two he hp hq hp' hq')
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev RealPoly₂ := MvPolynomial (Fin 2) ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def planarWall (P : RealPoly₂) (l : XY) := ∀ t : ℝ, eval (graphPoint l t) P = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_alt (P : RealPoly₂) (l : XY) :
    planarWall P l ∨ ∀ T : Finset ℝ, (∀ t ∈ T, eval (graphPoint l t) P = 0) → T.card ≤ P.totalDegree := by
  have eq (t : ℝ) : (fun j ↦ ![(0 : ℝ),l.1] j + t*![1,l.2] j) = graphPoint l t := by
    funext i; fin_cases i <;> simp [graphPoint]
  simpa only [planarWall,eq] using line_wall_dichotomy P ![0,l.1] ![1,l.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plane_wall_cap (P : RealPoly₂) (hP : P ≠ 0) (L : Finset XY) :
    (L.filter (planarWall P)).card ≤ P.totalDegree := by
  classical
  obtain ⟨x,hx⟩ : ∃ x : Coord₂, eval x P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun x ↦ by simp [h])
  let R := {t : ℝ | eval (graphPoint (x 1,0) t) P = 0}
  have hfin : R.Finite := by
    obtain hall|h := graph_alt P (x 1,0)
    · have eq : graphPoint (x 1,0) (x 0) = x := by funext i; fin_cases i <;> simp [graphPoint]
      exact (hx (eq ▸ hall (x 0))).elim
    · by_contra hinf
      obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq hinf (P.totalDegree+1)
      have := h T (fun t ht ↦ hT ht)
      omega
  let bad := (L ×ˢ L).image (fun z ↦ (z.2.1-z.1.1)/(z.1.2-z.2.2))
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (bad ∪ hfin.toFinset)
  have ht' : t ∉ bad := fun h ↦ ht (mem_union_left _ h)
  have hx' : t ∉ R := fun h ↦ ht (mem_union_right _ (hfin.mem_toFinset.mpr h))
  let W := L.filter (planarWall P)
  let f (l : XY) := l.1+t*l.2
  have inj : Set.InjOn f W := by
    intro l hl m hm he
    change l.1+t*l.2=m.1+t*m.2 at he
    by_cases eq : l.2 = m.2
    · rw [eq] at he
      exact Prod.ext (by linarith) eq
    · exfalso
      apply ht'
      exact mem_image.mpr ⟨(l,m),mem_product.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hm).1⟩,
        (div_eq_iff (sub_ne_zero.mpr eq)).mpr (by linarith)⟩
  change W.card ≤ _
  rw [← card_image_iff.mpr inj]
  have ev (y : ℝ) : (fun j ↦ ![t,(0 : ℝ)] j + y*![0,1] j) = ![t,y] := by
    funext i; fin_cases i <;> simp
  obtain hall|h := line_wall_dichotomy P ![t,0] ![0,1]
  · apply False.elim (hx' ?_)
    have he := hall (x 1)
    simpa only [R, Set.mem_ofPred_eq,graphPoint, mul_zero, add_zero,ev] using he
  · apply h
    intro y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    rw [ev]
    exact (mem_filter.mp hl).2 t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_wall_points (P : RealPoly₂) (hP : P ≠ 0)
    (Z : Finset Coord₂) (L : Finset XY) (k : ℕ)
    (hz : ∀ p ∈ Z, eval p P = 0) (hr : ∀ p ∈ Z, k ≤ (L.filter (graphInc p)).card) :
    k*Z.card ≤ Z.card + 2*P.totalDegree*L.card := by
  classical
  let W := L.filter (planarWall P)
  let V := L.filter (fun l ↦ ¬planarWall P l)
  have counts (p : Coord₂) : (L.filter (graphInc p)).card =
      (W.filter (graphInc p)).card + (V.filter (graphInc p)).card := by
    simpa [W,V,filter_filter,and_comm] using
      (card_filter_add_card_filter_not (s := L.filter (graphInc p)) (planarWall P)).symm
  have cw : ∑ p ∈ Z, (W.filter (graphInc p)).card ≤ Z.card+W.card^2 := by
    have := incidence_pair_bound W Z (fun l p ↦ graphInc p l) (fun l m _ _ h p _ q _ ↦
      fun h₁ h₂ h₃ h₄ ↦ two_graphs_meet_once h h₁ h₃ h₂ h₄)
    simpa only [card_filter,sum_comm (s := W) (t := Z)] using this
  have cv : ∑ p ∈ Z, (V.filter (graphInc p)).card ≤ V.card*P.totalDegree := by
    have swap : ∑ p ∈ Z, (V.filter (graphInc p)).card =
        ∑ l ∈ V, (Z.filter fun p ↦ graphInc p l).card := by simp_rw [card_filter]; rw [sum_comm]
    rw [swap]
    calc
      _ ≤ ∑ _ ∈ V, P.totalDegree := by
        apply sum_le_sum
        intro l hl
        let T := Z.filter fun p ↦ graphInc p l
        have inj : Set.InjOn (fun p : Coord₂ ↦ p 0) T := by
          intro p hp q hq he
          exact (graph_repr (mem_filter.mp hp).2).trans
            ((congrArg (graphPoint l) he).trans (graph_repr (mem_filter.mp hq).2).symm)
        change T.card ≤ _
        rw [← card_image_iff.mpr inj]
        apply (graph_alt P l).resolve_left (mem_filter.mp hl).2
        intro t ht
        obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
        rw [← graph_repr (mem_filter.mp hp).2]
        exact hz p (mem_filter.mp hp).1
      _ = _ := by simp
  have ck : k*Z.card ≤ ∑ p ∈ Z, (L.filter (graphInc p)).card := by
    simpa [Nat.mul_comm] using sum_le_sum hr
  simp_rw [counts,sum_add_distrib] at ck
  have wD := plane_wall_cap P hP L
  change W.card ≤ _ at wD
  have wL : W.card ≤ L.card := card_filter_le ..
  have vL : V.card ≤ L.card := card_filter_le ..
  nlinarith only [ck,cw,cv,Nat.mul_le_mul wD wL,Nat.mul_le_mul_right P.totalDegree vL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plane_cellular_points (S : Finset Coord₂) (L : Finset XY) (k j : ℕ)
    (P : RealPoly₂) (part : SignPartition S j P)
    (hr : ∀ p ∈ S, k ≤ (L.filter (graphInc p)).card) (capK : 4*S.card ≤ k*2^j) :
    4*k*(S.filter fun p ↦ eval p P ≠ 0).card ≤ 4*L.card*(P.totalDegree+1)+k*S.card := by
  classical
  obtain ⟨U,ho,hd,hcov,hcap⟩ := part
  let T (i) := S.filter fun p ↦ p ∈ U i
  let F (i) := L.filter fun l ↦ ∃ t : ℝ, graphPoint l t ∈ U i
  have eq (l : XY) (t : ℝ) : (fun j ↦ ![(0:ℝ),l.1] j+t*![1,l.2] j) = graphPoint l t := by
    funext j; fin_cases j <;> simp [graphPoint]
  have budget : ∑ i, (F i).card ≤ L.card*(P.totalDegree+1) := by
    simpa only [eq,F] using total_line_region_count L U ho hd P hcov
      (fun l ↦ ![0,l.1]) (fun l ↦ ![1,l.2])
  have cell (i) : k*(T i).card ≤ (F i).card+(T i).card^2 := by
    apply le_trans _ (incidence_pair_bound (T i) (F i) graphInc (fun _ _ _ _ hn _ _ _ _ ↦
      graph_through_two hn))
    have deg (p) (hp : p ∈ T i) : k ≤ ((F i).filter (graphInc p)).card := by
      apply (hr p (mem_filter.mp hp).1).trans
      apply card_le_card
      intro l hl
      obtain ⟨hl,inc⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,p 0,graph_repr inc ▸ (mem_filter.mp hp).2⟩,inc⟩
    simpa [Nat.mul_comm] using sum_le_sum deg
  have hc (i) : 4*(T i).card ≤ k := by
    apply Nat.le_of_mul_le_mul_left (c := 2^j) _ (by positivity)
    nlinarith only [Nat.mul_le_mul_left 4 (hcap i),capK]
  let O := S.filter fun p ↦ eval p P ≠ 0
  have cov : O = univ.biUnion T := by
    ext p
    simp only [O,T,mem_filter,hcov,mem_biUnion,mem_univ,true_and]
    grind
  have cnt : ∑ i, (T i).card = O.card := by
    rw [cov,card_biUnion]
    intro i _ j _ hij
    exact disjoint_left.mpr fun p hi hj ↦ Set.disjoint_left.mp (hd i j hij)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have bounds (i) : 4*k*(T i).card ≤ 4*(F i).card + k*(T i).card := by
    nlinarith only [Nat.mul_le_mul_left 4 (cell i),Nat.mul_le_mul_right (T i).card (hc i)]
  have total := sum_le_sum (s := univ) (fun i _ ↦ bounds i)
  simp only [sum_add_distrib, ← mul_sum,cnt] at total
  have sub : O.card ≤ S.card := card_filter_le ..
  change 4*k*O.card ≤ _
  nlinarith only [total,Nat.mul_le_mul_left 4 budget,Nat.mul_le_mul_left k sub]
end OMA
namespace OMA
open Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_rich_bound (bu : ∀ m, OddZero m) (S : Finset Coord₂) (L : Finset XY)
    (k : ℕ) (hk : 2 ≤ k) (rich : ∀ p ∈ S, k ≤ (L.filter (graphInc p)).card) :
    (S.card : ℝ) ≤ 10^6/(k : ℝ)^3 * (L.card : ℝ)^2 + 10^6/k * L.card := by
  classical
  let s := S.card
  let m := L.card
  let a := 4*s/k+1
  let j := Nat.log 2 a + 1
  have kp : 0 < k := by omega
  have low : a < 2^j := Nat.lt_pow_succ_log_self (by decide) a
  have high : 2^j ≤ 2*a := by
    dsimp [j]
    rw [pow_succ]
    have ha : a ≠ 0 := Nat.succ_ne_zero _
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 ha)
  have jl : 4*s ≤ k*2^j := by
    have e := Nat.lt_mul_div_succ (4*s) kp
    exact e.le.trans (Nat.mul_le_mul_left k low.le)
  have jh : 2^j*k ≤ 8*s+2*k := by
    have e := Nat.div_mul_le_self (4*s) k
    dsimp [a] at high
    nlinarith only [Nat.mul_le_mul_right k high,e]
  obtain ⟨P,hP,deg,part⟩ := plane_partition bu S j
  let d := P.totalDegree
  let O := S.filter fun x ↦ eval x P ≠ 0
  let Z := S.filter fun x ↦ eval x P = 0
  have out := plane_cellular_points S L k j P part rich jl
  have wall := planar_wall_points P hP Z L k (fun x hx ↦ (mem_filter.mp hx).2)
    (fun x hx ↦ rich x (mem_filter.mp hx).1)
  have sum : Z.card + O.card = s := card_filter_add_card_filter_not ..
  change 4*k*O.card ≤ 4*m*(d+1)+k*s at out
  change k*Z.card ≤ Z.card+2*d*m at wall
  have inc : k*s ≤ 12*(d+1)*m := by
    nlinarith only [out,wall,congrArg (fun x ↦ k*x) sum,Nat.mul_le_mul_right s hk,
      sum,show 0 ≤ O.card by omega,show 0 ≤ m by omega]
  have d1 : d+1 ≤ 13*2^(j/2) := by
    change d ≤ _ at deg
    have one : 0 < 2^(j/2) := by positivity
    omega
  have dy : (2^(j/2))^2 ≤ 2^j := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sq : (d+1)^2*k ≤ 169*(8*s+2*k) := by
    have x := Nat.pow_le_pow_left d1 2
    nlinarith only [Nat.mul_le_mul_right k x,Nat.mul_le_mul_right (169*k) dy,jh]
  have finalN : s^2*k^3 ≤ 24336*m^2*(8*s+2*k) := by
    have x := Nat.pow_le_pow_left inc 2
    nlinarith only [Nat.mul_le_mul_right k x,Nat.mul_le_mul_right (144*m^2) sq]
  change (s : ℝ) ≤ _
  have kr : (0 : ℝ) < k := by exact_mod_cast kp
  have f : (s : ℝ)^2*k^3 ≤ 24336*(m : ℝ)^2*(8*s+2*k) := by exact_mod_cast finalN
  by_cases hs : s = 0
  · rw [hs,Nat.cast_zero]; positivity
  have sp : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  by_cases h : k ≤ s
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos kr 3)]
    apply le_of_mul_le_mul_left (a := (s : ℝ)) _ sp
    have hr : (k : ℝ) ≤ s := by exact_mod_cast h
    nlinarith only [f,mul_le_mul_of_nonneg_right hr (show 0 ≤ 48672*(m : ℝ)^2 by positivity),
      show 0 ≤ (m : ℝ)^2*s by positivity]
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ kr]
    have hr : (s : ℝ) ≤ k := by exact_mod_cast (by omega : s ≤ k)
    have q : ((s : ℝ)*k)^2 ≤ (10^6*(m : ℝ))^2 := by
      apply le_of_mul_le_mul_right (a := (k : ℝ)) _ kr
      nlinarith only [f,mul_le_mul_of_nonneg_right hr (show 0 ≤ 194688*(m : ℝ)^2 by positivity),
        show 0 ≤ (m : ℝ)^2*k by positivity]
    exact le_of_sq_le_sq q (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem szemeredi_trotter_of_borsuk_ulam (bu : ∀ m, OddZero m) : SzemerediTrotter := by
  classical
  refine ⟨10^6,by norm_num,?_⟩
  intro L S k hk rich
  let f (p : XY) : Coord₂ := ![p.1,p.2]
  have inj : Function.Injective f := fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)
  have h := planar_rich_bound bu (S.image f) L k hk (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact rich p hp)
  simpa only [card_image_iff.mpr inj.injOn] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem solution_of_borsuk_ulam (bu : ∀ m, OddZero m) :
    OMA.DistinctDistanceBound :=
  solution_of_borsuk_ulam_and_szemeredi_trotter bu (szemeredi_trotter_of_borsuk_ulam bu)
end OMA

