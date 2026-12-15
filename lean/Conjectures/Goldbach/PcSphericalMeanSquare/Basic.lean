import Conjectures.Goldbach.PcSphericalMeanSquare.BaseFixedShiftApDistribution2
import Mathlib

namespace SphMS
noncomputable section
open Finset

namespace PCSphere

def P_wt (x : ℕ) : ℝ :=
  if Nat.Prime x then Real.log (x : ℝ) else 0

def valD (b : ℕ) {h : ℕ} (x : Fin h → ℕ) : ℕ :=
  ∑ j : Fin h, x j * b ^ (j : ℕ)

def m_len (b dstep ℓ r : ℕ) : ℕ :=
  b - dstep * (ℓ + r)

def a_dig (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (j : Fin h) : ℤ :=
  (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)

def I_lo (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (j : Fin h) : ℕ :=
  Int.toNat (max 0 (a_dig b dstep σ ℓ r j - (b : ℤ) + 1))

def I_hi (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (j : Fin h) : ℕ :=
  Int.toNat (min ((b : ℤ) - 1) (a_dig b dstep σ ℓ r j))

def I_set (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (j : Fin h) : Finset ℕ :=
  Icc (I_lo b dstep σ ℓ r j) (I_hi b dstep σ ℓ r j)

def box_of (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) : Finset (Fin h → ℕ) :=
  Fintype.piFinset (I_set b dstep σ ℓ r)

def z_box (b dstep : ℕ) {h : ℕ} (ℓ r : Fin h → ℕ) : Finset (Fin h → ℕ) :=
  Fintype.piFinset (fun j : Fin h => range (m_len b dstep (ℓ j) (r j)))

def T_of (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) : ℤ :=
  ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)

def N_of (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) : ℤ :=
  if eps = -1 then ((b ^ h : ℕ) : ℤ) - 1 + T_of b dstep σ ℓ r else -T_of b dstep σ ℓ r

def x_map (b : ℕ) (s : ℤ) (z : ℕ) : ℕ :=
  if s = -1 then z else b - 1 - z

def y_map (b : ℕ) (eps s : ℤ) (w : ℕ) : ℕ :=
  if eps * s = 1 then w else b - 1 - w

def R_of (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) : ℝ :=
  (((box_of b dstep σ ℓ r).filter (fun x => Nat.Prime (valD b x) ∧
    let yZ := N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ); 2 ≤ yZ ∧ Nat.Prime yZ.natAbs)).card : ℝ)

def W_of (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) : ℝ :=
  (((box_of b dstep σ ℓ r).card : ℝ)⁻¹) * ∑ x ∈ box_of b dstep σ ℓ r, P_wt (valD b x) *
    (let yZ := N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ); if 0 ≤ yZ then P_wt yZ.natAbs else 0)

def J_of (b dstep : ℕ) {h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ) : ℝ :=
  let L : ℝ := Real.log ((b ^ h : ℕ) : ℝ)
  (((box_of b dstep σ ℓ r).card : ℝ)⁻¹) *
    ∑ x ∈ (box_of b dstep σ ℓ r).filter
      (fun x => 2 ≤ valD b x ∧ 2 ≤ N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)),
      L ^ 2 / (Real.log (valD b x : ℝ) * Real.log ((N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ) : ℤ) : ℝ))

theorem prime_regime_cases {b K : ℕ} (hb : 4001 ≤ b) (hp : Nat.Prime b)
    (hk1 : b / 100 ≤ K) (hk2 : K ≤ b / 50) : PCDist.Cases b 2 K :=
  Or.inr (Or.inr ⟨hb, hp.odd_of_ne_two (by omega), rfl, by omega, hk2⟩)

theorem prime_regime_caps {b K l : ℕ} (hk1 : 2 ≤ K) (hl : l + K ≤ b / 50) :
    PCDist.Caps b 2 K l :=
  ⟨fun h => by omega, fun h => by omega, fun _ => hl⟩

theorem m_len_bounds {b dstep K l r : ℕ} (hc : PCDist.Cases b dstep K)
    (hr : r ≤ K) (hl : PCDist.Caps b dstep K l) :
    100 ≤ b ∧ dstep * (l + r) < b ∧ 2 ≤ m_len b dstep l r ∧
      m_len b dstep l r ≤ b ∧ 24 * b ≤ 25 * m_len b dstep l r := by
  obtain ⟨hd, ha⟩ := PCDist.permitted hc hr hl
  obtain ⟨hb, h2, h3, h4⟩ := PCDist.dims ha
  exact ⟨hb, hd, h2, h3, h4⟩

theorem I_set_eq {b dstep : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {j : Fin h}
    (hs : σ j = 1 ∨ σ j = -1) (hd : dstep * (ℓ j + r j) < b) :
    I_lo b dstep σ ℓ r j = (if σ j = -1 then 0 else dstep * (ℓ j + r j)) ∧
    I_hi b dstep σ ℓ r j = (if σ j = -1 then b - 1 - dstep * (ℓ j + r j) else b - 1) ∧
    (I_set b dstep σ ℓ r j).card = m_len b dstep (ℓ j) (r j) := by
  have hne : (1 : ℤ) ≠ -1 := by decide
  unfold I_set I_lo I_hi a_dig m_len
  rcases hs with h1 | h1 <;> rw [h1]
  · simp only [one_mul, hne, ite_false]
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.card_Icc]
    omega
  · simp only [neg_one_mul, ite_true]
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.card_Icc]
    omega

theorem box_card_eq {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j, r j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j)) :
    (box_of b dstep σ ℓ r).card = ∏ j : Fin h, m_len b dstep (ℓ j) (r j) := by
  unfold box_of
  rw [Fintype.card_piFinset]
  refine prod_congr rfl fun j _ => ?_
  exact (I_set_eq (hs j) (m_len_bounds hc (hr j) (hl j)).2.1).2.2

theorem box_card_pos {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j, r j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j)) :
    0 < (box_of b dstep σ ℓ r).card := by
  rw [box_card_eq hc hs hr hl]
  refine prod_pos fun j _ => ?_
  have := (m_len_bounds hc (hr j) (hl j)).2.2.1
  omega

theorem x_map_mem_iff {b d : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (hd : d < b) {z : ℕ} :
    (z < b - d) →
      (if s = -1 then 0 else d) ≤ x_map b s z ∧
      x_map b s z ≤ (if s = -1 then b - 1 - d else b - 1) ∧
      x_map b s z < b := by
  intro hz
  have hne : (1 : ℤ) ≠ -1 := by decide
  unfold x_map
  rcases hs with rfl | rfl
  · simp only [hne, ite_false]
    omega
  · simp only [ite_true]
    omega

theorem x_map_inv {b d : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (hd : d < b) {x : ℕ}
    (hlo : (if s = -1 then 0 else d) ≤ x) (hhi : x ≤ (if s = -1 then b - 1 - d else b - 1)) :
    x_map b s x < b - d ∧ x_map b s (x_map b s x) = x := by
  have hne : (1 : ℤ) ≠ -1 := by decide
  unfold x_map
  rcases hs with rfl | rfl
  · simp only [hne, ite_false] at hlo hhi ⊢
    omega
  · simp only [ite_true] at hlo hhi ⊢
    rw [Nat.sub_right_comm] at hhi
    exact ⟨Nat.lt_of_le_of_lt hhi (Nat.sub_lt (Nat.sub_pos_of_lt hd) Nat.one_pos), trivial⟩

theorem geom_b_sum (b h : ℕ) (_hb : 1 ≤ b) :
    (∑ j : Fin h, ((b : ℤ) - 1) * (b : ℤ) ^ (j : ℕ)) = ((b ^ h : ℕ) : ℤ) - 1 := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    push_cast
    ring

theorem digit_pair_eq {b d : ℕ} {eps s : ℤ} (he : eps = -1 ∨ eps = 1)
    (hs : s = 1 ∨ s = -1) (hd : d < b) {z : ℕ} (hz : z < b - d) :
    let m := b - d
    let w := m - 1 - z
    y_map b eps s w < b ∧
      (if eps = -1 then
        ((x_map b s z : ℤ) + (y_map b eps s w : ℤ) = (b : ℤ) - 1 + s * (d : ℤ))
      else
        ((x_map b s z : ℤ) - (y_map b eps s w : ℤ) = s * (d : ℤ))) := by
  dsimp only
  unfold x_map y_map
  rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> simp <;> omega

theorem valD_eq_pcdist (b : ℕ) {h : ℕ} (x : Fin h → ℕ) :
    valD b x = PCDist.value b x := rfl

theorem valD_lt (b : ℕ) {h : ℕ} (x : Fin h → ℕ) (hx : ∀ j, x j < b) :
    valD b x < b ^ h :=
  PCDist.value_lt b x hx

theorem valD_y_eq {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j, r j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (he : eps = -1 ∨ eps = 1) (z : Fin h → ℕ)
    (hz : ∀ j, z j < m_len b dstep (ℓ j) (r j)) :
    let x : Fin h → ℕ := fun j => x_map b (σ j) (z j)
    let y : Fin h → ℕ := fun j => y_map b eps (σ j) (m_len b dstep (ℓ j) (r j) - 1 - z j)
    valD b x < b ^ h ∧ valD b y < b ^ h ∧
      (valD b y : ℤ) = N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ) := by
  intro x y
  have hmb : ∀ j, 100 ≤ b ∧ dstep * (ℓ j + r j) < b := fun j =>
    ⟨(m_len_bounds hc (hr j) (hl j)).1, (m_len_bounds hc (hr j) (hl j)).2.1⟩
  have hx_lt : ∀ j, x j < b := fun j =>
    (x_map_mem_iff (hs j) (hmb j).2 (hz j)).2.2
  have hy_pair : ∀ j, y j < b ∧
      (if eps = -1 then
        ((x j : ℤ) + (y j : ℤ) = (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ))
      else
        ((x j : ℤ) - (y j : ℤ) = σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ))) :=
    fun j => digit_pair_eq he (hs j) (hmb j).2 (hz j)
  refine ⟨valD_lt b x hx_lt, valD_lt b y (fun j => (hy_pair j).1), ?_⟩
  have hb1 : 1 ≤ b := by
    have := PCDist.base_large hc
    omega
  unfold N_of T_of
  have hvy_cast : ((valD b y : ℕ) : ℤ) = ∑ j : Fin h, (y j : ℤ) * (b : ℤ) ^ (j : ℕ) := by
    unfold valD
    push_cast
    rfl
  have hvx_cast : ((valD b x : ℕ) : ℤ) = ∑ j : Fin h, (x j : ℤ) * (b : ℤ) ^ (j : ℕ) := by
    unfold valD
    push_cast
    rfl
  rw [hvy_cast, hvx_cast]
  rcases he with rfl | rfl
  · simp only [ite_true]
    have hsum : ∑ j : Fin h, ((x j : ℤ) + (y j : ℤ)) * (b : ℤ) ^ (j : ℕ) =
        (∑ j : Fin h, ((b : ℤ) - 1) * (b : ℤ) ^ (j : ℕ)) +
        ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hpj := (hy_pair j).2
      simp only [ite_true] at hpj
      rw [hpj]
      ring
    rw [geom_b_sum b h hb1] at hsum
    have hsplit : ∑ j : Fin h, ((x j : ℤ) + (y j : ℤ)) * (b : ℤ) ^ (j : ℕ) =
        (∑ j : Fin h, (x j : ℤ) * (b : ℤ) ^ (j : ℕ)) +
        (∑ j : Fin h, (y j : ℤ) * (b : ℤ) ^ (j : ℕ)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    linarith
  · have hne : (1 : ℤ) ≠ -1 := by decide
    simp only [hne, ite_false, one_mul]
    have hsum : ∑ j : Fin h, ((x j : ℤ) - (y j : ℤ)) * (b : ℤ) ^ (j : ℕ) =
        ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ) := by
      refine sum_congr rfl fun j _ => ?_
      have hpj := (hy_pair j).2
      simp only [hne, ite_false] at hpj
      rw [hpj]
    have hsplit : ∑ j : Fin h, ((x j : ℤ) - (y j : ℤ)) * (b : ℤ) ^ (j : ℕ) =
        (∑ j : Fin h, (x j : ℤ) * (b : ℤ) ^ (j : ℕ)) -
        (∑ j : Fin h, (y j : ℤ) * (b : ℤ) ^ (j : ℕ)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    linarith

theorem mem_box_bounds {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j, r j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (he : eps = -1 ∨ eps = 1) {x : Fin h → ℕ} (hx : x ∈ box_of b dstep σ ℓ r) :
    valD b x < b ^ h ∧
      0 ≤ N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ) ∧
      (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs < b ^ h := by
  let z : Fin h → ℕ := fun j => x_map b (σ j) (x j)
  have hmem := Fintype.mem_piFinset.mp hx
  have hz : ∀ j, z j < m_len b dstep (ℓ j) (r j) ∧ x_map b (σ j) (z j) = x j := by
    intro j
    have hd := (m_len_bounds hc (hr j) (hl j)).2.1
    obtain ⟨hlo_eq, hhi_eq, _⟩ := I_set_eq (hs j) hd
    have hj := mem_Icc.mp (hmem j)
    rw [hlo_eq, hhi_eq] at hj
    exact x_map_inv (hs j) hd hj.1 hj.2
  have hx_eq : (fun j => x_map b (σ j) (z j)) = x := funext fun j => (hz j).2
  obtain ⟨h1, h2, h3⟩ := valD_y_eq hc hs hr hl he z (fun j => (hz j).1)
  rw [hx_eq] at h1 h3
  rw [← h3]
  exact ⟨h1, Int.natCast_nonneg _, by simpa only [Int.natAbs_natCast] using h2⟩

theorem W_le_scaled_R {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ}
    (hc : PCDist.Cases b dstep K) (_hpos : 0 < h) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j, r j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (he : eps = -1 ∨ eps = 1) :
    let L : ℝ := Real.log ((b ^ h : ℕ) : ℝ)
    W_of b dstep σ ℓ r eps ≤
      L ^ 2 * R_of b dstep σ ℓ r eps / ((box_of b dstep σ ℓ r).card : ℝ) := by
  intro L
  have hb : 100 ≤ b := PCDist.base_large hc
  have hX1 : (1 : ℝ) ≤ ((b ^ h : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow h b (by omega)
  have hL0 : 0 ≤ L := Real.log_nonneg hX1
  unfold W_of R_of
  rw [mul_comm (L ^ 2), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hvx, hy0, hvy⟩ := mem_box_bounds hc hs hr hl he hx
  dsimp only
  simp only [hy0, ite_true]
  unfold P_wt
  by_cases hpx : Nat.Prime (valD b x)
  · by_cases hpy : Nat.Prime (N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs
    · have hy2 : 2 ≤ N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ) := by
        have hp2 := hpy.two_le
        omega
      simp only [hpx, hpy, hy2, and_self, ite_true]
      have hlogx : Real.log (valD b x : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast hpx.pos) (by exact_mod_cast hvx.le)
      have hlogy : Real.log (((N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs : ℕ) : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast hpy.pos) (by exact_mod_cast hvy.le)
      have hx0 : 0 ≤ Real.log (valD b x : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpx.one_le)
      have hy0' : 0 ≤ Real.log (((N_of b dstep σ ℓ r eps + eps * (valD b x : ℤ)).natAbs : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpy.one_le)
      rw [sq]
      exact mul_le_mul hlogx hlogy hy0' hL0
    · simp [hpx, hpy]
  · simp [hpx]

theorem T_of_abs_lt {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j, r j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j)) :
    |T_of b dstep σ ℓ r| < ((b ^ h : ℕ) : ℤ) := by
  have hb1 : 1 ≤ b := by
    have := PCDist.base_large hc
    omega
  unfold T_of
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  have hle : ∑ j : Fin h, |σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)| ≤
      ∑ j : Fin h, ((b : ℤ) - 1) * (b : ℤ) ^ (j : ℕ) := by
    refine sum_le_sum fun j _ => ?_
    have hd := (m_len_bounds hc (hr j) (hl j)).2.1
    have habs_s : |σ j| = 1 := by rcases hs j with h1 | h1 <;> rw [h1] <;> norm_num
    rw [abs_mul, abs_mul, habs_s, one_mul, abs_of_nonneg (Int.natCast_nonneg _),
      abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (by omega) (pow_nonneg (Int.natCast_nonneg _) _)
  rw [geom_b_sum b h hb1] at hle
  omega

theorem N_of_natAbs_le {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr : ∀ j, r j ≤ K) (hl : ∀ j, PCDist.Caps b dstep K (ℓ j)) :
    (N_of b dstep σ ℓ r eps).natAbs ≤ 2 * b ^ h := by
  obtain ⟨hT1, hT2⟩ := abs_lt.mp (T_of_abs_lt hc hs hr hl)
  have hN : |N_of b dstep σ ℓ r eps| ≤ 2 * ((b ^ h : ℕ) : ℤ) := by
    unfold N_of
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  exact_mod_cast (Int.natCast_natAbs _).symm ▸ hN

theorem T_of_injective {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r₁ r₂ : Fin h → ℕ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr₁ : ∀ j, r₁ j ≤ K) (hr₂ : ∀ j, r₂ j ≤ K)
    (hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (heq : T_of b dstep σ ℓ r₁ = T_of b dstep σ ℓ r₂) : r₁ = r₂ := by
  by_contra hne
  have hex : (univ.filter (fun j : Fin h => r₁ j ≠ r₂ j)).Nonempty := by
    rw [filter_nonempty_iff]
    by_contra! hall
    exact hne (funext fun j => hall j (mem_univ j))
  let S := univ.filter (fun j : Fin h => r₁ j ≠ r₂ j)
  let jm := S.max' hex
  have hjm : r₁ jm ≠ r₂ jm := (mem_filter.mp (max'_mem S hex)).2
  have hgt : ∀ j : Fin h, jm < j → r₁ j = r₂ j := by
    intro j hlt
    by_contra hj
    exact not_lt_of_ge (le_max' S j (mem_filter.mpr ⟨mem_univ j, hj⟩)) hlt
  have hdiff0 : T_of b dstep σ ℓ r₁ - T_of b dstep σ ℓ r₂ = 0 := sub_eq_zero.mpr heq
  unfold T_of at hdiff0
  rw [← sum_sub_distrib] at hdiff0
  let term : Fin h → ℤ := fun j =>
    σ j * ((dstep * (ℓ j + r₁ j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ) -
    σ j * ((dstep * (ℓ j + r₂ j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
  change ∑ j : Fin h, term j = 0 at hdiff0
  have hhigh : ∀ j : Fin h, jm < j → term j = 0 := by
    intro j hlt
    dsimp only [term]
    rw [hgt j hlt, sub_self]
  have hsplit : ∑ j : Fin h, term j =
      term jm + ∑ j ∈ univ.filter (fun j : Fin h => j < jm), term j := by
    rw [← add_sum_erase _ _ (mem_univ jm)]
    congr 1
    symm
    refine sum_subset (fun j hj => mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hj).2, mem_univ j⟩) ?_
    intro j hj hnot
    have hne_j : j ≠ jm := (mem_erase.mp hj).1
    have hnot_lt : ¬ j < jm := fun hlt => hnot (mem_filter.mpr ⟨mem_univ j, hlt⟩)
    exact hhigh j (lt_of_le_of_ne (not_lt.mp hnot_lt) hne_j.symm)
  rw [hsplit] at hdiff0
  have hd_pos : 1 ≤ dstep := by
    unfold PCDist.Cases at hc
    omega
  have habs_jm : ((b ^ (jm : ℕ) : ℕ) : ℤ) ≤ |term jm| := by
    have hfac : term jm = σ jm * (dstep : ℤ) * ((r₁ jm : ℤ) - (r₂ jm : ℤ)) * (b : ℤ) ^ (jm : ℕ) := by
      dsimp only [term]
      push_cast
      ring
    have habs_s : |σ jm| = 1 := by rcases hs jm with h1 | h1 <;> rw [h1] <;> norm_num
    rw [hfac, abs_mul, abs_mul, abs_mul, habs_s, one_mul,
      abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _)]
    have hdr : (1 : ℤ) ≤ (dstep : ℤ) * |(r₁ jm : ℤ) - (r₂ jm : ℤ)| := by
      have : (1 : ℤ) ≤ |(r₁ jm : ℤ) - (r₂ jm : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hjm))
      nlinarith
    push_cast
    exact le_mul_of_one_le_left (pow_nonneg (Int.natCast_nonneg _) _) hdr
  have hlow_lt : |∑ j ∈ univ.filter (fun j : Fin h => j < jm), term j| <
      ((b ^ (jm : ℕ) : ℕ) : ℤ) := by
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
    let f_sub : Fin (jm : ℕ) → Fin h := fun i => ⟨i.1, Nat.lt_trans i.2 jm.2⟩
    have hsub_eq : univ.filter (fun j : Fin h => j < jm) = univ.image f_sub := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hj
        exact ⟨⟨(j : ℕ), hj⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact i.2
    have hinj : Set.InjOn f_sub ((univ : Finset (Fin (jm : ℕ))) : Set (Fin (jm : ℕ))) :=
      fun i _ k _ hik => Fin.ext (by simpa [f_sub] using congrArg (fun x : Fin h => (x : ℕ)) hik)
    rw [hsub_eq, sum_image hinj]
    have hle : ∑ i : Fin (jm : ℕ), |term (f_sub i)| ≤
        ∑ i : Fin (jm : ℕ), ((b : ℤ) - 1) * (b : ℤ) ^ (i : ℕ) := by
      refine sum_le_sum fun i _ => ?_
      have hd1 := (m_len_bounds hc (hr₁ (f_sub i)) (hl (f_sub i))).2.1
      have hd2 := (m_len_bounds hc (hr₂ (f_sub i)) (hl (f_sub i))).2.1
      have hfac : term (f_sub i) =
          σ (f_sub i) * (((dstep * (ℓ (f_sub i) + r₁ (f_sub i)) : ℕ) : ℤ) -
            ((dstep * (ℓ (f_sub i) + r₂ (f_sub i)) : ℕ) : ℤ)) * (b : ℤ) ^ (i : ℕ) := by
        dsimp only [term, f_sub]
        ring
      have habs_s : |σ (f_sub i)| = 1 := by rcases hs (f_sub i) with h1 | h1 <;> rw [h1] <;> norm_num
      rw [hfac, abs_mul, abs_mul, habs_s, one_mul,
        abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _)]
      have hdiff_le : |((dstep * (ℓ (f_sub i) + r₁ (f_sub i)) : ℕ) : ℤ) -
          ((dstep * (ℓ (f_sub i) + r₂ (f_sub i)) : ℕ) : ℤ)| ≤ (b : ℤ) - 1 := by
        rw [abs_le]
        constructor <;> omega
      exact mul_le_mul_of_nonneg_right hdiff_le (pow_nonneg (Int.natCast_nonneg _) _)
    have hb1 : 1 ≤ b := by
      have := PCDist.base_large hc
      omega
    rw [geom_b_sum b (jm : ℕ) hb1] at hle
    omega
  have heq_abs : |term jm| = |∑ j ∈ univ.filter (fun j : Fin h => j < jm), term j| := by
    have : term jm = -∑ j ∈ univ.filter (fun j : Fin h => j < jm), term j := by linarith
    rw [this, abs_neg]
  linarith

theorem N_of_injective {b dstep K : ℕ} {h : ℕ} {σ : Fin h → ℤ} {ℓ r₁ r₂ : Fin h → ℕ} {eps : ℤ}
    (hc : PCDist.Cases b dstep K) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (hr₁ : ∀ j, r₁ j ≤ K) (hr₂ : ∀ j, r₂ j ≤ K)
    (hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (heq : N_of b dstep σ ℓ r₁ eps = N_of b dstep σ ℓ r₂ eps) : r₁ = r₂ := by
  apply T_of_injective hc hs hr₁ hr₂ hl
  unfold N_of at heq
  split_ifs at heq <;> linarith

end PCSphere
end
end SphMS
