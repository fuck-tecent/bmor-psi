import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APDefs
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair

/- Adapted from the Goldbach project authors' BlueLinnikSubpowerTripleVariance
   (ShiftSelLift and ShiftSelTransfer, Apache-2.0). The additional congruence
   restricts both the integer series and its finite period. -/
noncomputable section
open Finset MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap
namespace Five.AP

private theorem count_class {m : ℕ} (hm : 0 < m) (r : ℤ) (u : ℕ) :
    (∑ j ∈ range (m * u), if (m:ℤ) ∣ (j:ℤ) - r then (1:ℝ) else 0) = u := by
  let s := (r % (m:ℤ)).toNat
  have hr0 := Int.emod_nonneg r (by positivity : (m:ℤ) ≠ 0)
  have hrs := Int.emod_lt_of_pos r (by positivity : (0:ℤ) < m)
  have hs : s < m := by unfold s; omega
  have he : ∀ j : ℕ, ((m:ℤ) ∣ (j:ℤ) - r) ↔ j % m = s := by
    intro j
    rw [← Int.modEq_iff_dvd, Int.ModEq, ← Int.natCast_emod]
    unfold s
    omega
  simp only [he]
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ]
    congr 1
    simp only [Nat.mul_add_mod]
    rw [sum_eq_single_of_mem s (mem_range.mpr hs)]
    · simp [Nat.mod_eq_of_lt hs]
    · intro j hj hne
      rw [Nat.mod_eq_of_lt (mem_range.mp hj), ite_eq_right hne]

private theorem crt_loc {q v : ℕ} {h : ℤ} (hgh : (q.gcd v:ℤ) ∣ h) :
    ∃ r : ℤ, ∀ n : ℤ, ((q:ℤ) ∣ n ∧ (v:ℤ) ∣ n + h) ↔ (q.lcm v:ℤ) ∣ n - r := by
  obtain ⟨k, rfl⟩ := hgh
  let r := (q:ℤ) * (-(q.gcdA v) * k)
  have hq : (q:ℤ) ∣ r := dvd_mul_right _ _
  have hv : (v:ℤ) ∣ r + (q.gcd v:ℤ) * k := by
    refine ⟨q.gcdB v * k, ?_⟩
    unfold r
    rw [Nat.gcd_eq_gcd_ab]
    ring
  refine ⟨r, fun n => ?_⟩
  rw [← dvd_sub_left hq, ← dvd_sub_left hv, add_sub_add_right_eq_sub]
  simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]

private theorem ap_loc {M s q v : ℕ} {h : ℤ} (hqc : q.Coprime M) (hvc : v.Coprime M)
    (hgh : (q.gcd v:ℤ) ∣ h) :
    ∃ r : ℤ, ∀ n : ℤ, ((q:ℤ) ∣ n ∧ (v:ℤ) ∣ n+h ∧ (n:ZMod M) = s) ↔
      (↑(q.lcm v*M:ℕ):ℤ) ∣ n-r := by
  obtain ⟨r,hr⟩ := crt_loc hgh
  have hc : (q.lcm v).Coprime M :=
    Nat.Coprime.of_dvd_left (Nat.lcm_dvd (dvd_mul_right q v) (dvd_mul_left v q))
      (hqc.mul_left hvc)
  have hg : (↑((q.lcm v).gcd M):ℤ) ∣ r-(s:ℤ) := by rw [hc.gcd_eq_one]; simp
  obtain ⟨b,hb⟩ := crt_loc hg
  refine ⟨r+b,fun n => ?_⟩
  have hs : ((n:ZMod M) = s) ↔ (M:ℤ) ∣ n-s := by
    rw [eq_comm, ← Int.cast_natCast (R := ZMod M) s, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [← and_assoc, hr, hs, ← hc.lcm_eq_mul, ← sub_sub]
  simpa only [show n-r+(r-(s:ℤ)) = n-s by ring] using hb (n-r)

private theorem ap_density {M s q v T : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) (hv : 1 ≤ v)
    (hT : 1 ≤ T) (hqt : q*M ∣ T) (hvt : v*M ∣ T)
    (hqc : q.Coprime M) (hvc : v.Coprime M) (h : ℤ) :
    ShiftSum.density h q v / M =
      (∑ j ∈ range T, if (q:ℤ) ∣ j ∧ (v:ℤ) ∣ (j:ℤ) + h ∧ ((j:ℤ):ZMod M) = s
        then (1:ℝ) else 0) / T := by
  unfold ShiftSum.density
  split_ifs with hgh
  · obtain ⟨r,hr⟩ := ap_loc (s:=s) hqc hvc hgh
    simp only [hr]
    have hdiv := Nat.lcm_dvd hqt hvt
    rw [Nat.lcm_mul_right] at hdiv
    obtain ⟨u,rfl⟩ := hdiv
    rw [count_class (Nat.mul_pos (Nat.lcm_pos hq hv) hM), ← div_mul_eq_div_div]
    have ht' : (0:ℝ) < (↑(q.lcm v*M*u:ℕ):ℝ) := by exact_mod_cast hT
    apply (div_eq_div_iff (by positivity) ht'.ne').mpr
    push_cast
    rw [← mul_assoc, ← mul_assoc, ← Nat.cast_mul, Nat.gcd_mul_lcm]
    push_cast
    ring
  · have hn : ∀ j : ℕ, ¬ ((q:ℤ) ∣ j ∧ (v:ℤ) ∣ (j:ℤ) + h ∧ ((j:ℤ):ZMod M) = s) := by
      rintro j ⟨hj,hj',_⟩
      apply hgh
      have h1 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q v)).trans hj
      have h2 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q v)).trans hj'
      simpa only [add_sub_cancel_left] using dvd_sub h2 h1
    simp only [hn, ite_false]
    simp

private theorem coprime_of_mem {M s q v : ℕ} {n h : ℤ} (hs : s.Coprime M)
    (hh : IsUnit ((s:ZMod M)+h))
    (he : (q:ℤ) ∣ n ∧ (v:ℤ) ∣ n+h ∧ (n:ZMod M) = s) :
    q.Coprime M ∧ v.Coprime M := by
  have aux (a : ℕ) (m : ℤ) (hd : (a:ℤ) ∣ m) (ht : IsUnit (m:ZMod M)) : a.Coprime M := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    apply isUnit_of_dvd_unit _ ht
    obtain ⟨k,rfl⟩ := hd
    exact ⟨k, by push_cast; rfl⟩
  refine ⟨aux _ _ he.1 ?_,aux _ _ he.2.1 ?_⟩
  · rw [he.2.2, ZMod.isUnit_iff_coprime]
    exact hs
  · rw [Int.cast_add, he.2.2]
    exact hh

private theorem err_as_sum {M s q v T : ℕ} (hM : 1 ≤ M)
    (hq : 1 ≤ q) (hv : 1 ≤ v) (hT : 1 ≤ T) (hqt : q*M ∣ T) (hvt : v*M ∣ T)
    (w : 𝓢(ℝ,ℂ)) (X : ℕ) (h : ℤ) (hs : s.Coprime M) (hh : IsUnit ((s:ZMod M)+h)) :
    err M s w X h q v = actual M s w X h q v -
      ∑ j ∈ range T, if (q:ℤ) ∣ j ∧ (v:ℤ) ∣ (j:ℤ) + h ∧ ((j:ℤ):ZMod M) = s
        then (X:ℂ) * (∫ t : ℝ, w t) / T else 0 := by
  unfold err
  split_ifs with good
  · apply congrArg (actual M s w X h q v - ·)
    rw [show (X:ℂ) * (ShiftSum.density h q v:ℂ) / M * (∫ t : ℝ, w t) =
          (X:ℂ) * (∫ t : ℝ, w t) * ((ShiftSum.density h q v / M : ℝ):ℂ) by
          push_cast; ring,
        ap_density (s:=s) hM hq hv hT hqt hvt good.1 good.2 h]
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, sum_div, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split <;> simp [div_eq_mul_inv]
  · have hn : ∀ n : ℤ, ¬ ((q:ℤ) ∣ n ∧ (v:ℤ) ∣ n + h ∧ (n:ZMod M) = s) :=
      fun _ e => good (coprime_of_mem hs hh e)
    simp only [actual, hn, ite_false]
    simp

private theorem finite_lift (M s : ℕ) {ι : Type} (S : Finset ι) (n : ι → ℤ) (W : ι → ℂ)
    (L : ℕ) (h : ℤ) (α β : ℕ → ℝ) :
    bilinear L α β (fun q v => ∑ i ∈ S,
      if (q:ℤ) ∣ n i ∧ (v:ℤ) ∣ n i + h ∧ (n i:ZMod M) = s then W i else 0) =
      ∑ i ∈ S, (if (n i:ZMod M) = s then W i else 0) *
        (series L α (n i) : ℂ) * (series L β (n i + h) : ℂ) := by
  unfold bilinear series
  simp only [Complex.ofReal_sum, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := S)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
  by_cases hq : (q:ℤ) ∣ n i <;> by_cases hv : (v:ℤ) ∣ n i + h <;>
    simp [hq, hv]
  split <;> ring

private theorem actual_lift (M s : ℕ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {X L : ℕ} (hX : 1 ≤ X) (h : ℤ) (α β : ℕ → ℝ) :
    bilinear L α β (actual M s w X h) =
      ∑' n : ℤ, (if (n:ZMod M) = s then w ((n:ℝ)/X) else 0) *
        (series L α n : ℂ) * (series L β (n+h):ℂ) := by
  let S := Icc (-(2*(X:ℤ))) (2*X)
  have hw' : ∀ n : ℤ, n ∉ S → w ((n:ℝ)/X) = 0 := by
    intro n hn
    by_contra hne
    have hz : 0 < (X:ℝ) := by positivity
    have hb := hw _ hne
    rw [abs_div, abs_of_pos hz, div_le_iff₀ hz] at hb
    have hbn : |n| ≤ 2*(X:ℤ) := by exact_mod_cast hb
    exact hn (mem_Icc.mpr (abs_le.mp hbn))
  rw [tsum_eq_sum (s := S) (fun n hn => by simp [hw' n hn])]
  rw [← finite_lift M s S (fun n : ℤ => n) (fun n => w ((n:ℝ)/X)) L h α β]
  congr 1
  funext q v
  apply tsum_eq_sum
  intro n hn
  simp [hw' n hn]

private theorem lift_period {M s : ℕ} (hM : 1 ≤ M) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) {X L T : ℕ} (hX : 1 ≤ X) (hT : 1 ≤ T)
    (hm : ∀ d ∈ Icc 1 L, d*M ∣ T) (h : ℤ) (hs : s.Coprime M) (hh : IsUnit ((s:ZMod M)+h))
    (α β : ℕ → ℝ) :
    bilinear L α β (err M s w X h) =
      (∑' n : ℤ, if (n:ZMod M) = s then w ((n:ℝ)/X) *
        (series L α n : ℂ) * (series L β (n+h):ℂ) else 0) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
         if (j:ZMod M) = s then series L α j * series L β ((j:ℤ)+h) else 0 : ℝ) / T : ℝ) := by
  let C := (X:ℂ) * (∫ t:ℝ, w t)
  calc
    _ = bilinear L α β (actual M s w X h) -
        bilinear L α β (fun q v => ∑ j ∈ range T,
          if (q:ℤ) ∣ j ∧ (v:ℤ) ∣ (j:ℤ) + h ∧ ((j:ℤ):ZMod M) = s then C / T else 0) := by
      unfold bilinear
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun v hv => ?_
      rw [← mul_sub,err_as_sum hM (mem_Icc.mp hq).1 (mem_Icc.mp hv).1 hT
        (hm q hq) (hm v hv) w X h hs hh]
    _ = _ := by
      rw [actual_lift M s w hw hX,
        finite_lift M s (range T) (fun j : ℕ => (j:ℤ)) (fun _ => C / T) L h α β]
      congr 1
      · exact tsum_congr fun n => by split <;> simp
      · simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
          Int.cast_natCast, sum_div, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split <;> simp [C]
        ring

theorem raw_identity {M s : ℕ} (hM : 1 ≤ M) (u : ℝ → ℝ) (hu : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {X R T : ℕ} (hX : 1 ≤ X) (hR : 2 ≤ R) (hT : 1 ≤ T)
    (hm : ∀ d ∈ Icc 1 (R^2), d*M ∣ T) (h : ℤ)
    (hs : s.Coprime M) (hh : IsUnit ((s:ZMod M)+h)) :
    bilinear (R^2) (sqCoef u R) (sqCoef u R) (err M s w X h) =
      (∑' n : ℤ, if (n:ZMod M) = s then w ((n:ℝ)/X) * ((Bsum u R n.natAbs)^2:ℝ) *
        ((Bsum u R (n+h).natAbs)^2:ℝ) else 0) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        if (j:ZMod M) = s then
          (Bsum u R j)^2 * (Bsum u R ((j:ℤ)+h).natAbs)^2 else 0 : ℝ) / T : ℝ) := by
  rw [lift_period hM w hw hX hT hm h hs hh]
  simp only [series_eq u hR hu, Int.natAbs_natCast]

theorem normalized_identity (M s : ℕ) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (X R T : ℕ) (h : ℤ) :
    (∑' n : ℤ, if (n:ZMod M) = s then w ((n:ℝ)/X) * (F u R n:ℂ) * F u R (n+h) else 0) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        if (j:ZMod M) = s then F u R j * F u R ((j:ℤ)+h) else 0 : ℝ) / T : ℝ) =
    ((∑' n : ℤ, if (n:ZMod M) = s then w ((n:ℝ)/X) * ((Bsum u R n.natAbs)^2:ℝ) *
        ((Bsum u R (n+h).natAbs)^2:ℝ) else 0) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        if (j:ZMod M) = s then
          (Bsum u R j)^2 * (Bsum u R ((j:ℤ)+h).natAbs)^2 else 0 : ℝ) / T : ℝ)) /
          (G u R 2:ℂ)^2 := by
  unfold F
  simp only [Int.natAbs_natCast, Complex.ofReal_div, Complex.ofReal_sum]
  rw [sub_div]
  congr 1
  · rw [div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun n => by split <;> ring
  · simp only [div_eq_mul_inv, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split <;> push_cast <;> ring

end Five.AP
