import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APDefs

/-!
Adapted from the BlueLinnikSubpowerTripleVariance authors' ShiftSumCRT
in ShiftedForms. A fixed residue condition introduces a second character.
The first inverse is taken modulo M*c and the second one modulo M.
-/

noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
namespace Five.AP

private theorem crt_residue {c d b : ℕ} [NeZero c] (a : ℤ)
    (hdc : d.Coprime c) (hbc : b.Coprime c) :
    ∃ r : ℤ, (r : ZMod c) = (a:ZMod c) * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹ ∧
      (↑(d*b:ℕ):ZMod c) * r = a := by
  let u := (a:ZMod c) * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹
  have hu : (↑(u.val:ℤ) : ZMod c) = u := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨u.val, hu, ?_⟩
  rw [hu, Nat.cast_mul]
  calc
    _ = (a:ZMod c) * ((d:ZMod c) * (d:ZMod c)⁻¹) *
        ((b:ZMod c) * (b:ZMod c)⁻¹) := by unfold u; ring
    _ = _ := by rw [ZMod.coe_mul_inv_eq_one _ hdc, ZMod.coe_mul_inv_eq_one _ hbc, mul_one, mul_one]

private theorem crt_iff {g c v : ℕ} {h r : ℤ} (hg : 1 ≤ g)
    (hgh : (g:ℤ) ∣ h) (hvc : v.Coprime c)
    (hr : (v:ZMod c) * r = ((h / g:ℤ) : ZMod c)) (u : ℤ) :
    (↑(g*c:ℕ):ℤ) ∣ (↑(g*v:ℕ):ℤ) * u - h ↔ (c:ℤ) ∣ u - r := by
  have he : (↑(g*v:ℕ):ℤ) * u - h = g * (v*u - h/g) := by
    rw [Nat.cast_mul, mul_sub, Int.mul_ediv_cancel' hgh, mul_assoc]
  rw [he, Nat.cast_mul, Int.mul_dvd_mul_iff_left (by omega),
    ← ZMod.intCast_eq_intCast_iff_dvd_sub, ← ZMod.intCast_eq_intCast_iff_dvd_sub,
    ← hr, Int.cast_mul, Int.cast_natCast]
  exact ((ZMod.isUnit_iff_coprime _ _).mpr hvc).mul_right_inj

private theorem split_iff {M s g c v : ℕ} {h r t : ℤ}
    (hg : 1 ≤ g) (hgh : (g:ℤ) ∣ h) (hgc : (g*c).Coprime M)
    (hvc : v.Coprime (M*c))
    (hr : (v:ZMod (M*c)) * r = ((h / g:ℤ) : ZMod (M*c)))
    (ht : (↑(g*c*v:ℕ):ZMod M) * t = s) (u : ℤ) :
    (↑(g*c:ℕ):ℤ) ∣ (↑(g*v:ℕ):ℤ) * u - h ∧
        (((↑(g*v:ℕ):ℤ) * u - h : ℤ) : ZMod M) = s ↔
      (↑(M*c:ℕ):ℤ) ∣ u - (r + c*t) := by
  let n := (↑(g*v:ℕ):ℤ) * u - h
  let y := (↑(g*c*v:ℕ):ℤ) * t
  have hy : (y : ZMod M) = s := by
    unfold y
    rw [Int.cast_mul, Int.cast_natCast, ht]
  have hd : (↑(g*c:ℕ):ℤ) ∣ y := by
    unfold y
    rw [Nat.cast_mul (g*c) v, mul_assoc]
    exact dvd_mul_right _ _
  have hco : IsCoprime (↑(g*c:ℕ):ℤ) (M:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa)
  have he : n - y = (↑(g*v:ℕ):ℤ) * (u - c*t) - h := by
    unfold n y
    push_cast
    ring
  calc
    _ ↔ (↑(g*c:ℕ):ℤ) ∣ n - y ∧ (M:ℤ) ∣ n - y := by
      rw [dvd_sub_left hd, ← ZMod.intCast_eq_intCast_iff_dvd_sub y n M, hy, eq_comm]
    _ ↔ (↑(g*(M*c):ℕ):ℤ) ∣ n - y := by
      rw [show (↑(g*(M*c):ℕ):ℤ) = (↑(g*c:ℕ):ℤ) * M by push_cast; ring]
      exact ⟨fun e => hco.mul_dvd e.1 e.2, fun e =>
        ⟨dvd_of_mul_right_dvd e, dvd_of_mul_left_dvd e⟩⟩
    _ ↔ _ := by
      rw [he, crt_iff hg hgh hvc hr, show u - c*t - r = u - (r + c*t) by ring]

private theorem reindex (F : ℤ → ℂ) {M s g c v : ℕ} {h R : ℤ}
    (hg : 1 ≤ g) (hc : 1 ≤ c) (hv : 1 ≤ v)
    (hr : ∀ u : ℤ, (↑(g*c:ℕ):ℤ) ∣ (↑(g*v:ℕ):ℤ) * u - h ∧
      (((↑(g*v:ℕ):ℤ) * u - h : ℤ) : ZMod M) = s ↔
      (↑(M*c:ℕ):ℤ) ∣ u - R) (hM : 1 ≤ M) :
    (∑' n : ℤ, if (↑(g*c:ℕ):ℤ) ∣ n ∧ (↑(g*v:ℕ):ℤ) ∣ n+h ∧ (n : ZMod M) = s then F n else 0) =
      ∑' j : ℤ, F ((↑(g*v:ℕ):ℤ) * (R+↑(M*c:ℕ)*j) - h) := by
  let f := fun n : ℤ => if (↑(g*c:ℕ):ℤ) ∣ n ∧ (↑(g*v:ℕ):ℤ) ∣ n+h ∧ (n : ZMod M) = s then F n else 0
  let loc := fun j : ℤ => (↑(g*v:ℕ):ℤ) * (R+↑(M*c:ℕ)*j) - h
  have hinj : Function.Injective loc := by
    intro j k he
    change (↑(g*v:ℕ):ℤ) * (R+↑(M*c:ℕ)*j) - h = (↑(g*v:ℕ):ℤ) * (R+↑(M*c:ℕ)*k) - h at he
    have hgv : (↑(g*v:ℕ):ℤ) ≠ 0 := by positivity
    exact mul_left_cancel₀ (by positivity : (↑(M*c:ℕ):ℤ) ≠ 0)
      (add_left_cancel (mul_left_cancel₀ hgv (sub_left_inj.mp he)))
  have hs : Function.support f ⊆ Set.range loc := by
    intro n hn
    have hd : (↑(g*c:ℕ):ℤ) ∣ n ∧ (↑(g*v:ℕ):ℤ) ∣ n+h ∧ (n : ZMod M) = s := by
      by_contra hh
      exact hn (ite_eq_right hh)
    obtain ⟨u, hu⟩ := hd.2.1
    have hu' := (hr u).mp (by rw [← hu, add_sub_cancel_right]; exact ⟨hd.1, hd.2.2⟩)
    obtain ⟨j, hj⟩ := hu'
    refine ⟨j, ?_⟩
    unfold loc
    rw [← hj, add_sub_cancel, ← hu, add_sub_cancel_right]
  refine (hinj.tsum_eq hs).symm.trans (tsum_congr fun j => ?_)
  unfold f loc
  apply ite_eq_left
  have hv' := (hr (R+↑(M*c:ℕ)*j)).mpr (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)
  exact ⟨hv'.1, by rw [sub_add_cancel]; exact dvd_mul_right _ _, hv'.2⟩

private theorem shifted_actual (w : 𝓢(ℝ, ℂ)) {X M s g c d b : ℕ} {h r t : ℤ}
    (hX : 1 ≤ X) (hM : 1 ≤ M) (hg : 1 ≤ g) (hc : 1 ≤ c) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hgh : (g:ℤ) ∣ h) (hgc : (g*c).Coprime M) (hvc : (d*b).Coprime (M*c))
    (hr : (↑(d*b:ℕ):ZMod (M*c)) * r = ((h / g:ℤ) : ZMod (M*c)))
    (ht : (↑(g*c*(d*b):ℕ):ZMod M) * t = s) :
    actual M s w X h (g*c) (g*(d*b)) =
      ∑' j : ℤ, w (((((r:ℝ) + c*t)/(↑(M*c:ℕ):ℝ) -
        (h:ℝ)/X * scale X g (M*c) d b) + j) / scale X g (M*c) d b) := by
  unfold actual
  rw [reindex (fun n => w ((n:ℝ) / X)) hg hc (Nat.mul_pos hd hb)
    (split_iff hg hgh hgc hvc hr ht) hM]
  refine tsum_congr fun j => ?_
  congr 1
  unfold scale
  push_cast
  field_simp
  ring

private theorem density_scale {X g c d b : ℕ} {h : ℤ}
    (hg : 1 ≤ g) (hgh : (g:ℤ) ∣ h) (hdc : d.Coprime c) (hbc : b.Coprime c) :
    (X:ℂ) * (density h (g*c) (g*(d*b)) : ℂ) = (scale X g c d b : ℂ) := by
  rw [density, Nat.gcd_mul_left, (hdc.mul_left hbc).symm.gcd_eq_one, mul_one,
    ite_eq_left hgh, scale]
  push_cast
  have hg' : (g:ℂ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  rw [show (g:ℂ)*c*(g*(d*b)) = g*(g*c*d*b) by ring,
    div_mul_eq_div_div, div_self hg', mul_one_div]

private theorem wave_angle {c d b : ℕ} [NeZero c] {a r : ℤ}
    (hr : (r:ZMod c) = (a:ZMod c) * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹) (k : ℕ) :
    wave a c d k b = Geom.expo ((k:ℝ)*r/c) := by
  have he : (a:ZMod c) * k * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹ =
      ((k*r:ℤ) : ZMod c) := by
    rw [Int.cast_mul, Int.cast_natCast, hr]
    ring
  rw [wave, dite_eq_right (NeZero.ne c), Dwork.Tau.phase, he, ZMod.stdAddChar_coe, Geom.expo]
  congr 1
  push_cast
  ring

private theorem density_ap {X g M c d b : ℕ} {h : ℤ}
    (hg : 1 ≤ g) (hgh : (g:ℤ) ∣ h) (hdc : d.Coprime c) (hbc : b.Coprime c) :
    (X:ℂ) * (density h (g*c) (g*(d*b)) : ℂ) / M = (scale X g (M*c) d b : ℂ) := by
  rw [density_scale hg hgh hdc hbc, scale, scale]
  push_cast
  rw [← div_mul_eq_div_div]
  congr 1
  ring

private theorem both_angle (w : 𝓢(ℝ, ℂ)) {M s g c d b : ℕ}
    [NeZero M] [NeZero c] {a r t : ℤ}
    (hr : (r:ZMod (M*c)) = (a:ZMod (M*c)) * (d:ZMod (M*c))⁻¹ * (b:ZMod (M*c))⁻¹)
    (ht : (t:ZMod M) = ((s:ℤ):ZMod M) * (↑(g*c*d:ℕ):ZMod M)⁻¹ * (b:ZMod M)⁻¹)
    (u z : ℝ) (k : ℕ) :
    both M s g w u z a c d b k =
      (𝓕 w) (k * z) * Geom.expo (k * (((r:ℝ) + c*t)/(↑(M*c:ℕ):ℝ) - u*z)) +
      (𝓕 w) (-(k * z)) * Geom.expo (-(k * (((r:ℝ) + c*t)/(↑(M*c:ℕ):ℝ) - u*z))) := by
  have hr' : ((-r:ℤ):ZMod (M*c)) =
      ((-a:ℤ):ZMod (M*c)) * (d:ZMod (M*c))⁻¹ * (b:ZMod (M*c))⁻¹ := by
    rw [Int.cast_neg, Int.cast_neg, hr, neg_mul, neg_mul]
  have ht' : ((-t:ℤ):ZMod M) = ((-(s:ℤ):ℤ):ZMod M) *
      (↑(g*c*d:ℕ):ZMod M)⁻¹ * (b:ZMod M)⁻¹ := by
    rw [Int.cast_neg, Int.cast_neg, ht, neg_mul, neg_mul]
  rw [both, twist, twist, amp, amp, wave_angle hr k, wave_angle hr' k,
    wave_angle ht k, wave_angle ht' k]
  simp only [Int.cast_neg, mul_assoc, ← Geom.expo_add]
  push_cast
  have hc : (c:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  congr 3 <;> field_simp <;> ring

/-- Poisson summation for the two divisibility conditions in one fixed residue class. -/
theorem progression (M s : ℕ) (hM : 1 ≤ M) (w : 𝓢(ℝ, ℂ)) {X g c d b : ℕ} {h : ℤ}
    (hX : 1 ≤ X) (hg : 1 ≤ g) (hc : 1 ≤ c) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hgh : (g:ℤ) ∣ h) (hdc : d.Coprime c) (hbc : b.Coprime c)
    (hgc : (g*c).Coprime M) (hgv : (g*(d*b)).Coprime M) :
    HasSum (fun k : ℕ => if k = 0 then (0:ℂ) else
      (scale X g (M*c) d b:ℂ) * both M s g w ((h:ℝ)/X) (scale X g (M*c) d b) (h/g) c d b k)
      (err M s w X h (g*c) (g*(d*b))) := by
  let _ : NeZero c := ⟨by omega⟩
  let _ : NeZero M := ⟨by omega⟩
  have hdb := (Nat.coprime_mul_iff_left.mp hgv).2
  obtain ⟨hdM,hbM⟩ := Nat.coprime_mul_iff_left.mp hdb
  obtain ⟨r, hr, he⟩ := crt_residue (h/g) (hdM.mul_right hdc) (hbM.mul_right hbc)
  obtain ⟨t, ht, hf⟩ := crt_residue (s:ℤ) (hgc.mul_left hdM) hbM
  rw [Nat.mul_assoc (g*c) d b, Int.cast_natCast] at hf
  have hz : 0 < scale X g (M*c) d b := by unfold scale; positivity
  rw [err, ite_eq_left ⟨hgc,hgv⟩, density_ap hg hgh hdc hbc,
    shifted_actual w hX hM hg hc hd hb hgh hgc (hdb.mul_right (hdc.mul_left hbc)) he hf]
  apply (poisson w hz (((r:ℝ) + c*t)/(↑(M*c:ℕ):ℝ) -
    (h:ℝ)/X * scale X g (M*c) d b)).congr_fun
  intro k
  rw [both_angle w hr ht]

end Five.AP
