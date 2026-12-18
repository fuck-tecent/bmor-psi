import Conjectures.Cuts.Refuteb010cd4d84a5fb301c4afcd9.Fractional
import Conjectures.Cuts.Refuteb010cd4d84a5fb301c4afcd9.Sampling

section

/-! Transfer the auxiliary congruences to a common translate. -/

open Finset Filter OMA32Rad2
noncomputable section

namespace Gn
namespace Translation

variable {x : ℕ} {P : Finset ℕ} {K A C L R : ℝ}

theorem scale_tends : Tendsto (fun x : ℕ => (x:ℝ) / Real.log x) atTop atTop := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [Function.comp_def,Real.exp_log (Nat.cast_pos.mpr hx)]

theorem period_range (hx : 2 ≤ x) (hP : ∀ p ∈ P, p.Prime) (s : Finset ℕ)
    (hs : s ∈ P.powerset) (hc : (∑ p ∈ s, cost x p) < ((x:ℝ) / Real.log x) / 10) :
    (OMA32Rad2.val s : ℝ) ≤ Real.exp ((x:ℝ)/10) := by
  have hp : ∀ i ∈ s, i.Prime := fun i hi => hP i (mem_powerset.mp hs hi)
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hh : 0 < (OMA32Rad2.val s : ℝ) := by exact_mod_cast val_pos hp
  apply (Real.log_le_log_iff hh (Real.exp_pos _)).mp
  rw [Real.log_exp,OMA32Rad2.val,Nat.cast_prod,
    Real.log_prod (fun i hi => by exact_mod_cast (hp i hi).ne_zero)]
  unfold cost at hc
  rw [← sum_div, div_right_comm (x:ℝ)] at hc
  exact (div_lt_div_iff_of_pos_right hl).mp hc |>.le

theorem prime_limit (hx : 2 ≤ x) (ha : A ≤ (x:ℝ) / Real.log x)
    {p : ℕ} (hp : p.Prime) (hw : cost x p ≤ A) : (p:ℝ) ≤ Real.exp (x:ℝ) := by
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  apply (Real.log_le_log_iff (by exact_mod_cast hp.pos) (Real.exp_pos _)).mp
  rw [Real.log_exp]
  exact (div_le_div_iff_of_pos_right hl).mp (hw.trans ha)

theorem sampling_length (hx : 10 ≤ x) :
    2 * Real.exp ((x:ℝ)/10)^3 ≤ (⌊Real.exp (x:ℝ)⌋₊ : ℝ) := by
  have hx' : (10:ℝ) ≤ x := by exact_mod_cast hx
  have hd : 1 ≤ Real.exp ((x:ℝ)/10)^3 := one_le_pow₀
    (Real.one_le_exp_iff.mpr (by positivity))
  have hfactor : 3 ≤ Real.exp ((x:ℝ) - 3 * ((x:ℝ)/10)) := by
    linarith [Real.add_one_le_exp ((x:ℝ) - 3 * ((x:ℝ)/10))]
  have h : 3 * Real.exp ((x:ℝ)/10)^3 ≤ Real.exp (x:ℝ) := by
    have h3 : Real.exp ((x:ℝ)/10)^3 = Real.exp (3*((x:ℝ)/10)) := by
      simpa using (Real.exp_nat_mul ((x:ℝ)/10) 3).symm
    rw [h3]
    exact (mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, sub_add_cancel])
  linarith [Nat.lt_floor_add_one (Real.exp (x:ℝ))]

theorem root_space (hP : ∀ p ∈ P, p.Prime)
    (hPX : ∀ p ∈ P, x^6 < p) (b : ℤ) :
    ∃ root : ℤ → Space P, ∀ j (p : P) (t : ℕ), t % p.val = (root j p).val →
      (p.val:ℤ) ∣ b + (primorial x:ℤ) * (t:ℤ) + j := by
  have hr (j : ℤ) (p : P) : ∃ r : Fin p.val, ∀ t : ℕ, t % p.val = r.val →
      (p.val:ℤ) ∣ b + (primorial x:ℤ) * (t:ℤ) + j := by
    have hp := hP p p.property
    have hl : x < p.val := lt_of_le_of_lt (Nat.le_self_pow (by decide : 6 ≠ 0) x)
      (hPX p p.property)
    have hcop : Nat.Coprime p.val (primorial x) :=
      hp.coprime_iff_not_dvd.mpr fun h => hl.not_ge (OMA32Rad.prime_le_of_dvd_primorial hp h)
    obtain ⟨r,hm,hd,_⟩ := exists_unique_root_Lform (primorial x) b (fun _ : Fin 1 => j)
      0 hp hcop
    refine ⟨⟨r, mem_range.mp hm⟩, ?_⟩
    intro t ht
    apply (dvd_Lform_mod_iff (primorial x) b (fun _ : Fin 1 => j) 0 p t).mp
    rw [ht]
    exact hd
  choose root hroot using hr
  exact ⟨root,hroot⟩

theorem energy_range (hL : 0 < L) (hKL : K * (2 * L) ≤ 1 / 20)
    (hA : 1 ≤ A) (hC : 1 ≤ C)
    {m x : ℝ} (hx : 1 ≤ x)
    (hbig : (2*C*A) * (2 * (L + A * (2*C*A) * C)) / L ≤ x)
    (hm : 0 ≤ m) (hmx : m ≤ x) (hmK : m ≤ K * R) (hR : 0 < R) :
    m * (L + (m * (2*C*A) / x^6) * (2 * (L + A * (2*C*A) * C))) ≤ R / 10 / 2 := by
  have hx' : 0 < x := by linarith
  have hA' : 0 < A := by linarith
  have hC' : 0 < C := by linarith
  have hh : (m * (2*C*A) / x^6) * (2 * (L + A * (2*C*A) * C)) ≤ L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),mul_assoc m]
    apply (mul_le_mul hmx ((div_le_iff₀ hL).mp hbig) (by positivity) hx'.le).trans
    rw [show x * (x * L) = L * x^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 2 ≤ 6)) hL.le
  calc
    _ ≤ m * (2*L) := by apply mul_le_mul_of_nonneg_left _ hm; linarith
    _ ≤ K * R * (2*L) := mul_le_mul_of_nonneg_right hmK (by positivity)
    _ = R * (K * (2*L)) := by ring
    _ ≤ R * (1/20) := mul_le_mul_of_nonneg_left hKL hR.le
    _ = _ := by ring

theorem moment_range (hC : 1 ≤ C) {m Z : ℝ} (hm : 0 ≤ m)
    (hZ : Z ≤ C) (hmK : m ≤ K * R) (hR : 0 < R) (hbig : 1600 * K * C < R) :
    16 * m * Z < (R / 10)^2 := by
  have hC' : 0 < C := by linarith
  calc
    _ ≤ 16 * m * C := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ ≤ 16 * (K*R) * C := by gcongr
    _ = (1600 * K * C) * (R/100) := by ring
    _ < R * (R/100) := mul_lt_mul_of_pos_right hbig (by positivity)
    _ = _ := by ring

end Translation

open Translation

theorem translate : Translate := by
  intro K hK
  let L := 1 / (100 * (K + 1))
  have hL : 0 < L := by unfold L; positivity
  have hL' : L ≤ 1 := by
    unfold L
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hKL : K * (2 * L) ≤ 1 / 20 := by
    unfold L
    field_simp
    linarith
  obtain ⟨A,C,hA,hC,hp⟩ := bands L hL hL'
  let U := (2*C*A) * (2 * (L + A * (2*C*A) * C)) / L
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hp, eventually_ge_atTop 10, hlog.eventually_ge_atTop K,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop U,
      scale_tends.eventually_ge_atTop A, scale_tends.eventually_gt_atTop (1600 * K * C)]
    with x hx hx10 hlo hxU hxA hxC
  obtain ⟨P,hP,hPX,hw,hprod,hstart,hmoment,hpc⟩ := hx
  intro J b hj
  have hx2 : 2 ≤ x := by omega
  have hx1 : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : 0 < (x:ℝ) := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx2)
  change K ≤ Real.log x at hlo
  let R := (x:ℝ) / Real.log x
  have hR : 0 < R := by unfold R; positivity
  have hmK : (J.card:ℝ) ≤ K * R := by
    rw [show K * R = K * x / Real.log x by unfold R; ring]
    exact (le_div_iff₀ hl).mpr hj
  have hmx : (J.card:ℝ) ≤ x := by
    refine hmK.trans ?_
    exact (mul_le_mul_of_nonneg_right hlo hR.le).trans_eq (mul_div_cancel₀ _ hl.ne')
  have hJP : J.card ≤ P.card := (Nat.cast_le.mp hmx).trans hpc
  have hm := Nat.cast_nonneg (α := ℝ) J.card
  have eh := energy_range hL hKL hA hC hx1 hxU hm hmx hmK hR
  have mh := moment_range hC hm hmoment hmK hR hxC
  have hsize : ∀ p ∈ P, (x:ℝ)^6 ≤ p := fun p hp => by exact_mod_cast (hPX p hp).le
  obtain ⟨root,hroot⟩ := root_space hP hPX b
  obtain ⟨F,hn,hf,he⟩ := sieveEnergy root hA hC hL hL' (by positivity : 0 < (x:ℝ)^6)
    hP hsize hw hprod hstart hJP eh
  obtain ⟨t,ht,hj⟩ := sieve_sample P hP J root (cost x) (R/10) (Real.exp ((x:ℝ)/10))
    ⌊Real.exp (x:ℝ)⌋₊ (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
      (sampling_length hx10) (period_range hx2 hP)
      (fun p _ => Bands.cost_nonnegative x p) mh F hn hf he
  obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
  refine ⟨t,ht1,(Nat.cast_le.mpr ht2).trans (Nat.floor_le (Real.exp_pos _).le),?_⟩
  intro j hj'
  obtain ⟨p,hp⟩ := hj j hj'
  have hp' := hP p p.property
  exact ⟨p,hp',prime_limit hx2 hxA hp' (hw p p.property).2,hroot j p t hp⟩

end Gn

end
end

theorem Conjectures.Cuts.Refuteb010cd4d84a5fb301c4afcd9 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 n
      let I := Finset.range (k)
      let P := (Finset.Ico 5 n).filter Nat.Prime
      let A := fun i : ℕ => P.filter (fun p => Nat.Prime (n+2*i-p))
      ∃ D : Finset ℕ, D ⊆ P ∧ (∀ i ∈ I, (A i ∩ D).Nonempty) ∧
        ∃ w : ℕ → ℝ, (∀ i ∈ I, 0 ≤ w i) ∧
          (∀ p ∈ P, (∑ i ∈ I, if p ∈ A i then w i else 0) ≤ 1) ∧
          (D.card : ℝ) ≤ 2 * ∑ i ∈ I, w i) := by
  exact Gn.refute Gn.translate Gn.short
