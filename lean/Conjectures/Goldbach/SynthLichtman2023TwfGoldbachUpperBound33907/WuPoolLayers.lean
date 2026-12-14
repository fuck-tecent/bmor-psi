import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolMoment

/-!
SPDX-License-Identifier: Apache-2.0
Exact nested moments on two simplices and the part excluded by the third mark.
Original proof by Tazocin with Codex assistance. Coefficients were generated
using rational polynomial arithmetic. Each identity is checked by ring.
-/
noncomputable section
namespace WuChen.Pool
open Filter
open scoped Topology

/- All intermediate volumes are computed by univariate power moments. -/
def full5T (N : ℕ) (x y z : ℝ) : ℝ :=
  avg N y (1-x-2*y-z) (fun t => poly5 x y z t)
def full5TVol (x y z : ℝ) : ℝ :=
  25000 - 87500*x - 168750*y - 87500*z + 140625*x^2 + 375000*x*y + 187500*x*z + 421875*y^2 + 375000*y*z + 140625*z^2 - 78125*x^3 - 328125*x^2*y - 140625*x^2*z - 421875*x*y^2 - 375000*x*y*z - 140625*x*z^2 - 421875*y^3 - 421875*y^2*z - 328125*y*z^2 - 78125*z^3
private def full5TCoeff (x y z _t : ℝ) :
    Fin 3 → ℝ :=
  ![40625 - 93750*x - 93750*y - 93750*z + 93750*x^2 + 93750*x*y + 93750*x*z + 93750*y^2 + 93750*y*z + 93750*z^2,
    -93750 + 93750*x + 93750*y + 93750*z,
    93750]

set_option maxHeartbeats 800000 in
private theorem full5T_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x y z : ℝ,
      b ≤ x → x < 1/5 → x ≤ y → y < (1-x)/4 → y ≤ z → z < 1-x-3*y →
      |full5T N x y z - full5TVol x y z| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound full5TCoeff (by
    intro i; fin_cases i <;> simp [full5TCoeff] <;> fun_prop)
  filter_upwards [bind_close 3 hC hε]
    with N h x y z hx hx' hy hy' hz hz'
  have hb := b_pos
  have hq := hc x y z 0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl zero_le_one
  refine h y (1-x-2*y-z) (by linarith) (by linarith) (by linarith) _ hq
    (fun t => poly5 x y z t) (fun t => poly5 x y z t)
    (full5TVol x y z) ?_ ?_ ?_
  · intro t
    norm_num [evalP,full5TCoeff,Fin.sum_univ_succ,poly5]; ring
  · norm_num [integP,moment,full5TVol,full5TCoeff,Fin.sum_univ_succ]; ring
  · intro _ _ _
    rw [sub_self,abs_zero]
    positivity

def full5Z (N : ℕ) (x y : ℝ) : ℝ :=
  avg N y (1-x-3*y) (fun z => full5T N x y z)
def full5ZVol (x y : ℝ) : ℝ :=
  34375/4 - 40625*x - 115625*y + 90625*x^2 + 396875*x*y + 606250*y^2 - 93750*x^3 - 609375*x^2*y - 1312500*x*y^2 - 1500000*y^3 + 140625/4*x^4 + 328125*x^3*y + 1031250*x^2*y^2 + 1500000*x*y^3 + 1500000*y^4
private def full5ZCoeff (x y _z _t : ℝ) :
    Fin 4 → ℝ :=
  ![25000 - 87500*x - 168750*y + 140625*x^2 + 375000*x*y + 421875*y^2 - 78125*x^3 - 328125*x^2*y - 421875*x*y^2 - 421875*y^3,
    -87500 + 187500*x + 375000*y - 140625*x^2 - 375000*x*y - 421875*y^2,
    140625 - 140625*x - 328125*y,
    -78125]

set_option maxHeartbeats 800000 in
private theorem full5Z_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : ℝ,
      b ≤ x → x < 1/5 → x ≤ y → y < (1-x)/4 →
      |full5Z N x y - full5ZVol x y| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound full5ZCoeff (by
    intro i; fin_cases i <;> simp [full5ZCoeff] <;> fun_prop)
  filter_upwards [bind_close 4 hC hε, full5T_close (show 0 < ε/4 by positivity)]
    with N h hnext x y hx hx' hy hy'
  have hb := b_pos
  have hq := hc x y 0 0
    (by linarith) (by linarith) (by linarith) (by linarith) le_rfl zero_le_one le_rfl zero_le_one
  refine h y (1-x-3*y) (by linarith) (by linarith) (by linarith) _ hq
    (fun z => full5T N x y z) (fun z => full5TVol x y z)
    (full5ZVol x y) ?_ ?_ ?_
  · intro z
    norm_num [evalP,full5ZCoeff,Fin.sum_univ_succ,full5TVol]; ring
  · norm_num [integP,moment,full5ZVol,full5ZCoeff,Fin.sum_univ_succ]; ring
  · intro z hz hz'
    exact hnext x y z hx hx' hy hy' hz hz'

def full5Y (N : ℕ) (x : ℝ) : ℝ :=
  avg N x ((1-x)/4) (fun y => full5Z N x y)
def full5YVol (x : ℝ) : ℝ :=
  3125/6 - 46875/4*x + 859375/8*x^2 - 12109375/24*x^3 + 9765625/8*x^4 - 9765625/8*x^5
private def full5YCoeff (x _y _z _t : ℝ) :
    Fin 5 → ℝ :=
  ![34375/4 - 40625*x + 90625*x^2 - 93750*x^3 + 140625/4*x^4,
    -115625 + 396875*x - 609375*x^2 + 328125*x^3,
    606250 - 1312500*x + 1031250*x^2,
    -1500000 + 1500000*x,
    1500000]

set_option maxHeartbeats 800000 in
private theorem full5Y_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      b ≤ x → x < 1/5 →
      |full5Y N x - full5YVol x| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound full5YCoeff (by
    intro i; fin_cases i <;> simp [full5YCoeff] <;> fun_prop)
  filter_upwards [bind_close 5 hC hε, full5Z_close (show 0 < ε/4 by positivity)]
    with N h hnext x hx hx'
  have hb := b_pos
  have hq := hc x 0 0 0
    (by linarith) (by linarith) le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one
  refine h x ((1-x)/4) (by linarith) (by linarith) (by linarith) _ hq
    (fun y => full5Z N x y) (fun y => full5ZVol x y)
    (full5YVol x) ?_ ?_ ?_
  · intro y
    norm_num [evalP,full5YCoeff,Fin.sum_univ_succ,full5ZVol]; ring
  · norm_num [integP,moment,full5YVol,full5YCoeff,Fin.sum_univ_succ]; ring
  · intro y hy hy'
    exact hnext x y hx hx' hy hy'

def full5 (N : ℕ) : ℝ :=
  avg N b (1/5) (fun x => full5Y N x)
def full5Vol : ℝ :=
  18819/781250
private def full5Coeff (_x _y _z _t : ℝ) :
    Fin 6 → ℝ :=
  ![3125/6,
    -46875/4,
    859375/8,
    -12109375/24,
    9765625/8,
    -9765625/8]

set_option maxHeartbeats 800000 in
private theorem full5_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |full5 N - full5Vol| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound full5Coeff (by
    intro i; fin_cases i <;> simp [full5Coeff] <;> fun_prop)
  filter_upwards [bind_close 6 hC hε, full5Y_close (show 0 < ε/4 by positivity)]
    with N h hnext
  have hb := b_pos
  have hsmall : b < 1/6 := by norm_num [b]
  have hq := hc 0 0 0 0
    le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one
  refine h b (1/5) (by linarith) (by linarith) (by linarith) _ hq
    (fun x => full5Y N x) (fun x => full5YVol x)
    (full5Vol) ?_ ?_ ?_
  · intro x
    norm_num [evalP,full5Coeff,Fin.sum_univ_succ,full5YVol]; ring
  · norm_num [integP,moment,full5Vol,full5Coeff,Fin.sum_univ_succ,b]
  · intro x hx hx'
    exact hnext x hx hx'

theorem full5_tendsto : Tendsto full5 atTop (𝓝 full5Vol) :=
  tendsto_of_close fun _ => full5_close

/- All intermediate volumes are computed by univariate power moments. -/
def cut5T (N : ℕ) (x y z : ℝ) : ℝ :=
  avg N y (1-x-2*y-z) (fun _ => 3125)
def cut5TVol (x y z : ℝ) : ℝ :=
  3125 - 3125*x - 9375*y - 3125*z
private def cut5TCoeff (_x _y _z _t : ℝ) :
    Fin 1 → ℝ :=
  ![3125]

private theorem cut5T_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x y z : ℝ,
      b ≤ x → x < (1-a)/4 → x ≤ y → y < (1-a-x)/3 → a ≤ z → z < 1-x-3*y →
      |cut5T N x y z - cut5TVol x y z| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound cut5TCoeff (by
    intro i; fin_cases i; simp [cut5TCoeff]; fun_prop)
  filter_upwards [bind_close 1 hC hε]
    with N h x y z hx hx' hy hy' hz hz'
  have hb := b_pos
  have hab : a + 4*b < 1 := by norm_num [a,b]
  have hat := b_lt_a
  have hq := hc x y z 0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl zero_le_one
  refine h y (1-x-2*y-z) (by linarith) (by linarith) (by linarith) _ hq
    (fun _ => 3125) (fun _ => 3125)
    (cut5TVol x y z) ?_ ?_ ?_
  · intro t
    norm_num [evalP,cut5TCoeff,Fin.sum_univ_succ]
  · norm_num [integP,moment,cut5TVol,cut5TCoeff,Fin.sum_univ_succ]; ring
  · intro _ _ _
    rw [sub_self,abs_zero]
    positivity

def cut5Z (N : ℕ) (x y : ℝ) : ℝ :=
  avg N a (1-x-3*y) (fun z => cut5T N x y z)
def cut5ZVol (x y : ℝ) : ℝ :=
  2283121/2560 - 37775/16*x - 113325/16*y + 3125/2*x^2 + 9375*x*y + 28125/2*y^2
private def cut5ZCoeff (x y _z _t : ℝ) :
    Fin 2 → ℝ :=
  ![3125 - 3125*x - 9375*y,
    -3125]

private theorem cut5Z_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : ℝ,
      b ≤ x → x < (1-a)/4 → x ≤ y → y < (1-a-x)/3 →
      |cut5Z N x y - cut5ZVol x y| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound cut5ZCoeff (by
    intro i; fin_cases i <;> simp [cut5ZCoeff] <;> fun_prop)
  filter_upwards [bind_close 2 hC hε, cut5T_close (show 0 < ε/4 by positivity)]
    with N h hnext x y hx hx' hy hy'
  have hb := b_pos
  have hab : a + 4*b < 1 := by norm_num [a,b]
  have hat := b_lt_a
  have hq := hc x y 0 0
    (by linarith) (by linarith) (by linarith) (by linarith) le_rfl zero_le_one le_rfl zero_le_one
  refine h a (1-x-3*y) (by linarith) (by linarith) (by linarith) _ hq
    (fun z => cut5T N x y z) (fun z => cut5TVol x y z)
    (cut5ZVol x y) ?_ ?_ ?_
  · intro z
    norm_num [evalP,cut5ZCoeff,Fin.sum_univ_succ,cut5TVol]; ring
  · norm_num [integP,moment,cut5ZVol,cut5ZCoeff,Fin.sum_univ_succ,a]; ring
  · intro z hz hz'
    exact hnext x y z hx hx' hy hy' hz hz'

def cut5Y (N : ℕ) (x : ℝ) : ℝ :=
  avg N x ((1-a-x)/3) (fun y => cut5Z N x y)
def cut5YVol (x : ℝ) : ℝ :=
  3449795831/46080000 - 2283121/1920*x + 37775/6*x^2 - 100000/9*x^3
private def cut5YCoeff (x _y _z _t : ℝ) :
    Fin 3 → ℝ :=
  ![2283121/2560 - 37775/16*x + 3125/2*x^2,
    -113325/16 + 9375*x,
    28125/2]

private theorem cut5Y_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      b ≤ x → x < (1-a)/4 →
      |cut5Y N x - cut5YVol x| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound cut5YCoeff (by
    intro i; fin_cases i <;> simp [cut5YCoeff] <;> fun_prop)
  filter_upwards [bind_close 3 hC hε, cut5Z_close (show 0 < ε/4 by positivity)]
    with N h hnext x hx hx'
  have hb := b_pos
  have hab : a + 4*b < 1 := by norm_num [a,b]
  have hat := b_lt_a
  have hq := hc x 0 0 0
    (by linarith) (by linarith) le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one
  refine h x ((1-a-x)/3) (by linarith) (by linarith) (by linarith) _ hq
    (fun y => cut5Z N x y) (fun y => cut5ZVol x y)
    (cut5YVol x) ?_ ?_ ?_
  · intro y
    norm_num [evalP,cut5YCoeff,Fin.sum_univ_succ,cut5ZVol]; ring
  · norm_num [integP,moment,cut5YVol,cut5YCoeff,Fin.sum_univ_succ,a]; ring
  · intro y hy hy'
    exact hnext x y hx hx' hy hy'

def cut5 (N : ℕ) : ℝ :=
  avg N b ((1-a)/4) (fun x => cut5Y N x)
def cut5Vol : ℝ :=
  12117361/2359296000
private def cut5Coeff (_x _y _z _t : ℝ) :
    Fin 4 → ℝ :=
  ![3449795831/46080000,
    -2283121/1920,
    37775/6,
    -100000/9]

private theorem cut5_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |cut5 N - cut5Vol| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound cut5Coeff (by
    intro i; fin_cases i <;> simp [cut5Coeff] <;> fun_prop)
  filter_upwards [bind_close 4 hC hε, cut5Y_close (show 0 < ε/4 by positivity)]
    with N h hnext
  have hb := b_pos
  have hab : a + 4*b < 1 := by norm_num [a,b]
  have hat := b_lt_a
  have hq := hc 0 0 0 0
    le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one
  refine h b ((1-a)/4) (by linarith) (by linarith) (by linarith) _ hq
    (fun x => cut5Y N x) (fun x => cut5YVol x)
    (cut5Vol) ?_ ?_ ?_
  · intro x
    norm_num [evalP,cut5Coeff,Fin.sum_univ_succ,cut5YVol]; ring
  · norm_num [integP,moment,cut5Vol,cut5Coeff,Fin.sum_univ_succ,a,b]
  · intro x hx hx'
    exact hnext x hx hx'

theorem cut5_tendsto : Tendsto cut5 atTop (𝓝 cut5Vol) :=
  tendsto_of_close fun _ => cut5_close

/- All intermediate volumes are computed by univariate power moments. -/
def full6U (N : ℕ) (x y z t : ℝ) : ℝ :=
  avg N y (1-x-2*y-z-t) (fun _ => poly6)
def full6UVol (x y z t : ℝ) : ℝ :=
  762939453125/14856594 - 762939453125/14856594*x - 762939453125/4952198*y - 762939453125/14856594*z - 762939453125/14856594*t
private def full6UCoeff (_x _y _z _t : ℝ) :
    Fin 1 → ℝ :=
  ![762939453125/14856594]

private theorem full6U_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x y z t : ℝ,
      b ≤ x → x < 1/6 → x ≤ y → y < (1-x)/5 → y ≤ z → z < 1-x-4*y → y ≤ t → t < 1-x-3*y-z →
      |full6U N x y z t - full6UVol x y z t| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound full6UCoeff (by
    intro i; fin_cases i; simp [full6UCoeff]; fun_prop)
  filter_upwards [bind_close 1 hC hε]
    with N h x y z t hx hx' hy hy' hz hz' ht ht'
  have hb := b_pos
  have hq := hc x y z t
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine h y (1-x-2*y-z-t) (by linarith) (by linarith) (by linarith) _ hq
    (fun _ => poly6) (fun _ => poly6)
    (full6UVol x y z t) ?_ ?_ ?_
  · intro u
    norm_num [evalP,full6UCoeff,Fin.sum_univ_succ,poly6,b]
  · norm_num [integP,moment,full6UVol,full6UCoeff,Fin.sum_univ_succ]; ring
  · intro _ _ _
    rw [sub_self,abs_zero]
    positivity

def full6T (N : ℕ) (x y z : ℝ) : ℝ :=
  avg N y (1-x-3*y-z) (fun t => full6U N x y z t)
def full6TVol (x y z : ℝ) : ℝ :=
  762939453125/29713188 - 762939453125/14856594*x - 1525878906250/7428297*y - 762939453125/14856594*z + 762939453125/29713188*x^2 + 1525878906250/7428297*x*y + 762939453125/14856594*x*z + 3051757812500/7428297*y^2 + 1525878906250/7428297*y*z + 762939453125/29713188*z^2
private def full6TCoeff (x y z _t : ℝ) :
    Fin 2 → ℝ :=
  ![762939453125/14856594 - 762939453125/14856594*x - 762939453125/4952198*y - 762939453125/14856594*z,
    -762939453125/14856594]

private theorem full6T_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x y z : ℝ,
      b ≤ x → x < 1/6 → x ≤ y → y < (1-x)/5 → y ≤ z → z < 1-x-4*y →
      |full6T N x y z - full6TVol x y z| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound full6TCoeff (by
    intro i; fin_cases i <;> simp [full6TCoeff] <;> fun_prop)
  filter_upwards [bind_close 2 hC hε, full6U_close (show 0 < ε/4 by positivity)]
    with N h hnext x y z hx hx' hy hy' hz hz'
  have hb := b_pos
  have hq := hc x y z 0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl zero_le_one
  refine h y (1-x-3*y-z) (by linarith) (by linarith) (by linarith) _ hq
    (fun t => full6U N x y z t) (fun t => full6UVol x y z t)
    (full6TVol x y z) ?_ ?_ ?_
  · intro t
    norm_num [evalP,full6TCoeff,Fin.sum_univ_succ,full6UVol]; ring
  · norm_num [integP,moment,full6TVol,full6TCoeff,Fin.sum_univ_succ]; ring
  · intro t ht ht'
    exact hnext x y z t hx hx' hy hy' hz hz' ht ht'

def full6Z (N : ℕ) (x y : ℝ) : ℝ :=
  avg N y (1-x-4*y) (fun z => full6T N x y z)
def full6ZVol (x y : ℝ) : ℝ :=
  762939453125/89139564 - 762939453125/29713188*x - 3814697265625/29713188*y + 762939453125/29713188*x^2 + 3814697265625/14856594*x*y + 19073486328125/29713188*y^2 - 762939453125/89139564*x^3 - 3814697265625/29713188*x^2*y - 19073486328125/29713188*x*y^2 - 95367431640625/89139564*y^3
private def full6ZCoeff (x y _z _t : ℝ) :
    Fin 3 → ℝ :=
  ![762939453125/29713188 - 762939453125/14856594*x - 1525878906250/7428297*y + 762939453125/29713188*x^2 + 1525878906250/7428297*x*y + 3051757812500/7428297*y^2,
    -762939453125/14856594 + 762939453125/14856594*x + 1525878906250/7428297*y,
    762939453125/29713188]

set_option maxHeartbeats 800000 in
private theorem full6Z_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : ℝ,
      b ≤ x → x < 1/6 → x ≤ y → y < (1-x)/5 →
      |full6Z N x y - full6ZVol x y| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound full6ZCoeff (by
    intro i; fin_cases i <;> simp [full6ZCoeff] <;> fun_prop)
  filter_upwards [bind_close 3 hC hε, full6T_close (show 0 < ε/4 by positivity)]
    with N h hnext x y hx hx' hy hy'
  have hb := b_pos
  have hq := hc x y 0 0
    (by linarith) (by linarith) (by linarith) (by linarith) le_rfl zero_le_one le_rfl zero_le_one
  refine h y (1-x-4*y) (by linarith) (by linarith) (by linarith) _ hq
    (fun z => full6T N x y z) (fun z => full6TVol x y z)
    (full6ZVol x y) ?_ ?_ ?_
  · intro z
    norm_num [evalP,full6ZCoeff,Fin.sum_univ_succ,full6TVol]; ring
  · norm_num [integP,moment,full6ZVol,full6ZCoeff,Fin.sum_univ_succ]; ring
  · intro z hz hz'
    exact hnext x y z hx hx' hy hy' hz hz'

def full6Y (N : ℕ) (x : ℝ) : ℝ :=
  avg N x ((1-x)/5) (fun y => full6Z N x y)
def full6YVol (x : ℝ) : ℝ :=
  152587890625/356558256 - 152587890625/14856594*x + 457763671875/4952198*x^2 - 915527343750/2476099*x^3 + 1373291015625/2476099*x^4
private def full6YCoeff (x _y _z _t : ℝ) :
    Fin 4 → ℝ :=
  ![762939453125/89139564 - 762939453125/29713188*x + 762939453125/29713188*x^2 - 762939453125/89139564*x^3,
    -3814697265625/29713188 + 3814697265625/14856594*x - 3814697265625/29713188*x^2,
    19073486328125/29713188 - 19073486328125/29713188*x,
    -95367431640625/89139564]

set_option maxHeartbeats 800000 in
private theorem full6Y_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      b ≤ x → x < 1/6 →
      |full6Y N x - full6YVol x| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound full6YCoeff (by
    intro i; fin_cases i <;> simp [full6YCoeff] <;> fun_prop)
  filter_upwards [bind_close 4 hC hε, full6Z_close (show 0 < ε/4 by positivity)]
    with N h hnext x hx hx'
  have hb := b_pos
  have hq := hc x 0 0 0
    (by linarith) (by linarith) le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one
  refine h x ((1-x)/5) (by linarith) (by linarith) (by linarith) _ hq
    (fun y => full6Z N x y) (fun y => full6ZVol x y)
    (full6YVol x) ?_ ?_ ?_
  · intro y
    norm_num [evalP,full6YCoeff,Fin.sum_univ_succ,full6ZVol]; ring
  · norm_num [integP,moment,full6YVol,full6YCoeff,Fin.sum_univ_succ]; ring
  · intro y hy hy'
    exact hnext x y hx hx' hy hy'

def full6 (N : ℕ) : ℝ :=
  avg N b (1/6) (fun x => full6Y N x)
def full6Vol : ℝ :=
  161051/2139349536
private def full6Coeff (_x _y _z _t : ℝ) :
    Fin 5 → ℝ :=
  ![152587890625/356558256,
    -152587890625/14856594,
    457763671875/4952198,
    -915527343750/2476099,
    1373291015625/2476099]

private theorem full6_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |full6 N - full6Vol| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := coeff_bound full6Coeff (by
    intro i; fin_cases i <;> simp [full6Coeff] <;> fun_prop)
  filter_upwards [bind_close 5 hC hε, full6Y_close (show 0 < ε/4 by positivity)]
    with N h hnext
  have hb := b_pos
  have hsmall : b < 1/6 := by norm_num [b]
  have hq := hc 0 0 0 0
    le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one
  refine h b (1/6) (by linarith) (by linarith) (by linarith) _ hq
    (fun x => full6Y N x) (fun x => full6YVol x)
    (full6Vol) ?_ ?_ ?_
  · intro x
    norm_num [evalP,full6Coeff,Fin.sum_univ_succ,full6YVol]; ring
  · norm_num [integP,moment,full6Vol,full6Coeff,Fin.sum_univ_succ,b]
  · intro x hx hx'
    exact hnext x hx hx'

theorem full6_tendsto : Tendsto full6 atTop (𝓝 full6Vol) :=
  tendsto_of_close fun _ => full6_close

theorem five_volume_bound : full5Vol - cut5Vol < 2*(9477/1000000) := by
  norm_num [full5Vol,cut5Vol]

theorem six_volume_bound : full6Vol < 6*(13/1000000) := by
  norm_num [full6Vol]

end WuChen.Pool
end
