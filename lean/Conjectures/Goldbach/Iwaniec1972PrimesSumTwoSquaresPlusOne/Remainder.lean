import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.RowBounds

open Filter Finset Real
namespace IwaniecShift

theorem remainder (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, ∀ᶠ D : ℕ in atTop,
    terminalMass D false D D - terminalMass (2*n) false D D ≤ ε*sieveEuler D := by
  obtain ⟨m,A,hA,H⟩ := geometric_rows
  obtain ⟨c,hc,hlim⟩ := sieveEuler_limit
  let r := (39/40:ℝ)
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hzero : Tendsto (fun k : ℕ => 40*A*r^k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (40*A)
  obtain ⟨k,hk⟩ := (hzero.eventually_lt_const (show 0 < ε*(c/2) by positivity)).exists
  let n := m+k
  refine ⟨n,?_⟩
  filter_upwards [eventually_ge_atTop (2*n),eventually_ge_atTop (2:ℕ),
    hlim.eventually_const_lt (show c/2 < c by linarith)] with D hDn h2 hE
  have hd : (1:ℝ)<D := by exact_mod_cast (show 1<D by omega)
  have hlog := log_pos hd
  have hs := sqrt_pos.mpr hlog
  let W := treeWeight false D D
  have hW := treeWeight_nonneg (b:=false) hd.le (show 1≤D by omega)
  have hweight : W ≤ 1/sqrt (log D) := by
    change (log D/(1+log D))/sqrt (1+log D) ≤ _
    exact div_le_div₀ zero_le_one ((div_le_one (by linarith)).mpr (by linarith))
      hs (sqrt_le_sqrt (by linarith))
  have htail (t j : ℕ) : terminalMass (m+j+t) false D D - terminalMass (m+j) false D D ≤
      (40*A*r^j)*W := by
    induction t generalizing j with
    | zero => simpa using (mul_nonneg (show 0≤40*A*r^j by positivity) hW)
    | succ t ih =>
      have h := ih (j+1)
      have hrow := H j false D D hd.le h2 (fun _ => le_rfl)
      change terminalMass (m+j+1) false D D - terminalMass (m+j) false D D ≤ (A*r^j)*W at hrow
      rw [show m+(j+1)+t=m+j+(t+1) by omega,show m+(j+1)=m+j+1 by omega,pow_succ] at h
      have he : (40*A*(r^j*r))*W + (A*r^j)*W = (40*A*r^j)*W := by
        change (40*A*(r^j*(39/40)))*W + _ = _
        ring
      linarith only [h,hrow,he]
  let j := 2*n-m
  have hj : k ≤ j := by dsimp [j,n]; omega
  have hj' : m+j = 2*n := by dsimp [j,n]; omega
  have H' := htail (D-2*n) j
  rw [hj',Nat.add_sub_of_le hDn] at H'
  have hp := pow_le_pow_of_le_one hr0 hr1.le hj
  have hscale : 40*A*r^j ≤ ε*(c/2) := (mul_le_mul_of_nonneg_left hp (by positivity)).trans hk.le
  have hE' : c/2 ≤ sieveEuler D*sqrt (log D) := hE.le
  calc
    _ ≤ _ := H'
    _ ≤ (ε*(c/2))*W := mul_le_mul_of_nonneg_right hscale hW
    _ ≤ (ε*(c/2))*(1/sqrt (log D)) := mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = ε*((c/2)/sqrt (log D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr hE') hε.le

end IwaniecShift
