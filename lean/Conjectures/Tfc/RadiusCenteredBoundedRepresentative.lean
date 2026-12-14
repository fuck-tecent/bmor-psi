import Mathlib

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace RadiusCBR

abbrev X := EuclideanSpace ℝ (Fin 3)
def K (x : X) := (2 * Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹

def V (u : X → ℝ) (x : X) : ℝ := ∫ y, K (x-y) * u y ^ 6

theorem Kpos (x : X) : 0 ≤ K x := by unfold K; positivity

theorem small (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hzx : z ≤ x) (hzy : z ≤ y)
    (a b c q : ℕ) (ha : a ≤ q) (hb : b ≤ q) (hs : a+b+c = q+q) :
    x^a * y^b * z^c ≤ x^q * y^q := by
  calc
    _ = x^a * y^b * (z^(q-a) * z^(q-b)) := by
      rw [← pow_add, show q-a+(q-b) = c by omega]
    _ ≤ x^a * y^b * (x^(q-a) * y^(q-b)) := by gcongr
    _ = _ := by
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le ha, Nat.add_sub_of_le hb]

theorem triple (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (a b c q : ℕ) (ha : a ≤ q) (hb : b ≤ q) (hc : c ≤ q) (hs : a+b+c = q+q) :
    x^a * y^b * z^c ≤ x^q * y^q + x^q * z^q + z^q * y^q := by
  have hxq := pow_nonneg hx q
  have hyq := pow_nonneg hy q
  have hzq := pow_nonneg hz q
  rcases le_total x y with hxy | hyx
  · rcases le_total z x with hzx | hxz
    · exact (small x y z hx hy hz hzx (hzx.trans hxy) a b c q ha hb hs).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · rw [show x^a * y^b * z^c = z^c * y^b * x^a by ring]
      exact (small z y x hz hy hx hxz hxy c b a q hc hb (by omega)).trans
        (le_add_of_nonneg_left (by positivity))
  · rcases le_total z y with hzy | hyz
    · exact (small x y z hx hy hz (hzy.trans hyx) hzy a b c q ha hb hs).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · rw [show x^a * y^b * z^c = x^a * z^c * y^b by ring]
      exact (small x z y hx hz hy hyx hyz a c b q ha hc (by omega)).trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

def Z (R : ℝ) (c : ℕ) : X → ℝ :=
  (ball (0:X) (2*R)).indicator (fun z => K z ^ (1 / (c:ℝ)))

theorem Zpos (R : ℝ) (c : ℕ) (x : X) : 0 ≤ Z R c x := by
  unfold Z
  exact indicator_nonneg (fun y _ => Real.rpow_nonneg (Kpos y) _) x

theorem Zpow {R : ℝ} {c : ℕ} (hc : 0 < c) {x y m : X}
    (hx : ‖x - m‖ < R) (hy : ‖y - m‖ < R) : Z R c (x-y) ^ c = K (x-y) := by
  have h : x-y ∈ ball (0:X) (2*R) := by
    rw [mem_ball, dist_zero_right]
    calc
      _ = ‖(x-m) - (y-m)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x-m‖ + ‖y-m‖ := norm_sub_le _ _
      _ < _ := by linarith
  have hc' : (c:ℝ) ≠ 0 := by positivity
  rw [Z, indicator_of_mem h, ← Real.rpow_mul_natCast (Kpos _), one_div, inv_mul_cancel₀ hc',
    Real.rpow_one]

theorem Zint (R : ℝ) (c q : ℕ) (hc : 0 < c) (hq : 0 < q) (h : 2*q < 3*c) :
    Integrable (fun x => Z R c x ^ q) volume := by
  let t : ℝ := (1 / (c:ℝ)) * (q:ℝ)
  have ht : 2*t < 3 := by
    have hh : (2:ℝ)*q < 3*c := by exact_mod_cast h
    dsimp [t]
    field_simp
    linarith
  have hd : 1 ≤ Module.finrank ℝ X := by simp [X]
  have hs : 2*t < (Module.finrank ℝ X : ℝ) := by simpa [X] using ht
  have hmeas : Measurable K := by unfold K; fun_prop
  have hi : IntegrableOn (fun x => K x ^ t) (ball (0:X) (2*R)) volume := by
    apply integrableOn_ball_of_norm_le_rpow hd hs
      (C := ((2 * Real.pi ^ 2)⁻¹) ^ t) _ ((hmeas.pow measurable_const).aestronglyMeasurable)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Kpos x) _)]
    unfold K
    rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (pow_nonneg (norm_nonneg x) 2),
      ← Real.rpow_natCast_mul (norm_nonneg x), Real.rpow_neg (norm_nonneg x)]
    norm_num
  apply (hi.integrable_indicator measurableSet_ball).congr
  filter_upwards [] with x
  by_cases hx : x ∈ ball (0:X) (2*R)
  · rw [Z, indicator_of_mem hx, indicator_of_mem hx, ← Real.rpow_mul_natCast (Kpos _)]
  · rw [Z, indicator_of_notMem hx, indicator_of_notMem hx, zero_pow hq.ne']

theorem euler {u : X → ℝ} {x : X} (hx : 0 < u x)
    (he : u x + u x ^ 9 = V u x * u x ^ 5) : u x ^ 4 ≤ V u x := by
  apply le_of_mul_le_mul_right _ (pow_pos hx 5)
  rw [← pow_add, ← he]
  exact le_add_of_nonneg_left hx.le

theorem improve {u : X → ℝ} {m : X} {R : ℝ}
    (hm : AEStronglyMeasurable u volume)
    (hn : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x-m‖ < R)
    (he : ∀ᵐ x ∂volume, u x + u x ^ 9 = V u x * u x ^ 5)
    (q a c : ℕ) (ha : a ≤ q) (hb : 6 ≤ q) (hc : c ≤ q)
    (heq : a+6+c = q+q) (hlt : 2*q < 3*c)
    (hu : Integrable (fun x => u x ^ q) volume) :
    Integrable (fun x => u x ^ (a+4)) volume := by
  have hc0 : 0 < c := by omega
  have hz := Zint R c q hc0 (by omega) hlt
  have hxz : Integrable (fun z : X × X => u z.1 ^ q * Z R c (z.1-z.2) ^ q)
      ((volume : Measure X).prod volume) := by
    have h := (measurePreserving_prod_sub (volume : Measure X) volume).integrable_comp_of_integrable
      (hu.mul_prod hz.comp_neg)
    simpa only [Function.comp_def, neg_sub] using h
  have hzy : Integrable (fun z : X × X => Z R c (z.1-z.2) ^ q * u z.2 ^ q)
      ((volume : Measure X).prod volume) := by
    exact (measurePreserving_sub_prod (volume : Measure X) volume).integrable_comp_of_integrable
      (hz.mul_prod hu)
  have hi := ((hu.mul_prod hu).add hxz).add hzy
  apply hi.integral_prod_left.mono' (hm.aemeasurable.pow_const (a+4)).aestronglyMeasurable
  filter_upwards [hn,hs,he,hi.prod_right_ae] with x hx hxs hxe hix
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx _)]
  rcases hx.eq_or_lt with hx0 | hx0
  · rw [← hx0, zero_pow (by omega)]
    apply integral_nonneg_of_ae
    filter_upwards [hn] with y hy
    simp only [Pi.add_apply]
    have hz' := Zpos R c (x-y)
    positivity
  · calc
      _ = u x ^ a * u x ^ 4 := pow_add _ _ _
      _ ≤ u x ^ a * V u x := mul_le_mul_of_nonneg_left (euler hx0 hxe) (pow_nonneg hx _)
      _ ≤ _ := by
        unfold V
        rw [← integral_const_mul]
        apply integral_mono_of_nonneg _ hix
        · filter_upwards [hn,hs] with y hy hys
          simp only [Pi.add_apply]
          rw [show u x ^ a * (K (x-y) * u y ^ 6) = u x ^ a * u y ^ 6 * K (x-y) by ring]
          have hz' := Zpos R c (x-y)
          rcases hy.eq_or_lt with hy0 | hy0
          · rw [← hy0, zero_pow (by decide : 6 ≠ 0), zero_pow (by omega : q ≠ 0), mul_zero,
              zero_mul, mul_zero, mul_zero, zero_add, add_zero]
            exact mul_nonneg (pow_nonneg hx _) (pow_nonneg hz' _)
          · rw [← Zpow hc0 (hxs.mp hx0) (hys.mp hy0)]
            exact triple _ _ _ hx hy hz' a 6 c q ha hb hc heq
        · filter_upwards [hn] with y hy
          simp only [Pi.zero_apply]
          have hk := Kpos (x-y)
          positivity


theorem double (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    z^14 * y^6 ≤ z^20 + y^20 := by
  rcases le_total y z with h | h
  · calc
      _ ≤ z^14 * z^6 := by gcongr
      _ = z^20 := (pow_add z 14 6).symm
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ y^14 * y^6 := by gcongr
      _ = y^20 := (pow_add y 14 6).symm
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem bound {u : X → ℝ} {m : X} {R : ℝ}
    (hm : MemLp u 10 volume)
    (hn : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x-m‖ < R)
    (he : ∀ᵐ x ∂volume, u x + u x ^ 9 = V u x * u x ^ 5) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume, u x ≤ M := by
  have h10 : Integrable (fun x => u x ^ 10) volume := by
    have hm' : MemLp u (↑(10:ℕ)) volume := by norm_num; exact hm
    apply (hm'.integrable_norm_pow (by decide)).congr
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  have boot := improve hm.aestronglyMeasurable hn hs he
  have h11 := boot 10 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) h10
  have h12 := boot 11 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) h11
  have h13 := boot 12 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) h12
  have h15 := boot 13 11 9 (by decide) (by decide) (by decide) (by decide) (by decide) h13
  have h17 := boot 15 13 11 (by decide) (by decide) (by decide) (by decide) (by decide) h15
  have h20 := boot 17 16 12 (by decide) (by decide) (by decide) (by decide) (by decide) h17
  have hz := Zint R 14 20 (by decide) (by decide) (by decide)
  let M := (∫ z, Z R 14 z ^ 20) + ∫ y, u y ^ 20
  refine ⟨max 1 M, le_trans zero_le_one (le_max_left _ _), ?_⟩
  filter_upwards [hn,hs,he] with x hx hxs hxe
  rcases le_or_gt (u x) 1 with h | h
  · exact le_max_of_le_left h
  have hx0 : 0 < u x := zero_lt_one.trans h
  apply le_max_of_le_right
  calc
    _ ≤ u x ^ 4 := le_self_pow₀ h.le (by decide)
    _ ≤ V u x := euler hx0 hxe
    _ ≤ ∫ y, Z R 14 (x-y) ^ 20 + u y ^ 20 := by
      apply integral_mono_of_nonneg _ ((hz.comp_sub_left x).add h20)
      · filter_upwards [hn,hs] with y hy hys
        simp only [Pi.add_apply]
        have hz' := Zpos R 14 (x-y)
        rcases hy.eq_or_lt with hy0 | hy0
        · rw [← hy0, zero_pow (by decide : 6 ≠ 0), mul_zero]
          positivity
        · rw [← Zpow (by decide : 0 < 14) (hxs.mp hx0) (hys.mp hy0)]
          exact double _ _ hy hz'
      · filter_upwards [hn] with y hy
        exact mul_nonneg (Kpos _) (pow_nonneg hy _)
    _ = M := by
      rw [integral_add (hz.comp_sub_left x) h20,
        integral_sub_left_eq_self (fun z => Z R 14 z ^ 20) volume x]


theorem ball_lt {r s : ℝ} (hr : 0 < r) (hrs : r < s) (x y : X) :
    volume (ball x r) < volume (ball y s) := by
  rw [Measure.addHaar_ball volume x hr.le, Measure.addHaar_ball volume y (hr.trans hrs).le]
  apply (ENNReal.mul_lt_mul_iff_left (measure_ball_pos volume (0:X) zero_lt_one).ne'
    measure_ball_lt_top.ne).mpr
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (pow_nonneg hr.le _)).mpr
  exact pow_lt_pow_left₀ hrs hr.le (by simp [X])

def rep (g : ℝ → ℝ) (M R r : ℝ) : ℝ := if r ≤ 0 then M else if r < R then g r else 0

theorem radial {u : X → ℝ} {m a : X} {R M : ℝ} {g : ℝ → ℝ}
    (hr : 0 < R) (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂volume, u x ≤ M)
    (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x-m‖ < R)
    (hg : Measurable g) (ha : AntitoneOn g (Ioi 0)) (hn : ∀ r ∈ Ioi (0:ℝ), 0 ≤ g r)
    (he : ∀ᵐ x ∂volume, u (x+a) = g ‖x‖) :
    ∃ f : ℝ → ℝ, Measurable f ∧ AntitoneOn f (Ici 0) ∧
      (∀ r, 0 ≤ f r) ∧ (∃ M : ℝ, ∀ r, f r ≤ M) ∧
      (∀ r ∈ Ioo (0:ℝ) R, 0 < f r) ∧ (∀ r, R ≤ r → f r = 0) ∧
      (∀ᵐ x ∂volume, u (x+a) = f ‖x‖) := by
  have hadd := (measurePreserving_add_right (volume : Measure X) a).quasiMeasurePreserving
  have h1 : ∀ᵐ x : X ∂volume, 0 < g ‖x‖ ↔ x ∈ ball (m-a) R := by
    filter_upwards [he, hadd.ae hs] with x hx hxs
    rw [← hx, hxs, mem_ball, dist_eq_norm, show x - (m-a) = x+a-m by abel]
  have h2 : ∀ r, 0 < r → g r ≤ M := by
    intro r hr'
    by_contra! h
    apply (measure_ball_pos volume (0:X) hr').not_ge
    rw [← measure_empty (μ := (volume : Measure X))]
    apply measure_mono_ae
    filter_upwards [he, hadd.ae hb, volume.ae_ne (0:X)] with x hx hxb hxn
    intro hxr
    rw [mem_ball, dist_zero_right] at hxr
    exact ((h.not_ge ((ha (norm_pos_iff.mpr hxn) hr' hxr.le).trans (hx ▸ hxb)))).elim
  have h3 : ∀ r ∈ Ioo (0:ℝ) R, 0 < g r := by
    intro r h
    by_contra! hrg
    apply (ball_lt h.1 h.2 0 (m-a)).not_ge
    apply measure_mono_ae
    filter_upwards [h1, volume.ae_ne (0:X)] with x hx hxn
    intro hxb
    rw [mem_ball, dist_zero_right]
    by_contra! hxr
    exact ((hx.mpr hxb).not_ge ((ha h.1 (norm_pos_iff.mpr hxn) hxr).trans hrg))
  have h4 : ∀ r, R < r → g r = 0 := by
    intro r h
    have hr' := hr.trans h
    refine le_antisymm ?_ (hn r hr')
    by_contra! hrg
    apply (ball_lt hr h (m-a) 0).not_ge
    apply measure_mono_ae
    filter_upwards [h1, volume.ae_ne (0:X)] with x hx hxn
    intro hxb
    rw [mem_ball, dist_zero_right] at hxb
    exact hx.mp (hrg.trans_le (ha (norm_pos_iff.mpr hxn) hr' hxb.le))
  have hpos : ∀ r, 0 ≤ rep g M R r := by
    intro r
    unfold rep
    split_ifs with h0 h <;> first | exact hM | exact le_rfl | exact hn r (lt_of_not_ge h0)
  have hbound : ∀ r, rep g M R r ≤ M := by
    intro r
    unfold rep
    split_ifs with h0 h <;> first | exact hM | exact le_rfl | exact h2 r (lt_of_not_ge h0)
  have hzero : ∀ r, R ≤ r → rep g M R r = 0 := by
    intro r h
    simp [rep, not_le.mpr (hr.trans_le h), not_lt.mpr h]
  refine ⟨rep g M R, ?_, ?_, hpos, ⟨M,hbound⟩, ?_, hzero, ?_⟩
  · unfold rep
    exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iio hg measurable_const)
  · intro r _ s _ hrs
    by_cases hr0 : r ≤ 0
    · rw [show rep g M R r = M by simp [rep,hr0]]
      exact hbound s
    have hr' := lt_of_not_ge hr0
    have hs' := hr'.trans_le hrs
    rcases lt_or_ge s R with hsR | hsR
    · simpa only [rep, ite_eq_right hr0, ite_eq_right hs'.not_ge, ite_eq_left hsR, ite_eq_left (hrs.trans_lt hsR)]
        using ha hr' hs' hrs
    · rw [hzero s hsR]
      exact hpos r
  · intro r h
    simpa [rep,h.1.not_ge,h.2] using h3 r h
  · have hsp : ∀ᵐ x : X ∂volume, x ∉ sphere (0:X) R := by
      exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere (volume : Measure X) (0:X) R)
    filter_upwards [he,hsp,volume.ae_ne (0:X)] with x hx hspx hxn
    have hne : ‖x‖ ≠ R := by simpa [mem_sphere] using hspx
    rw [hx, rep, ite_eq_right (norm_pos_iff.mpr hxn).not_ge]
    split_ifs with h
    · rfl
    · exact h4 _ (lt_of_le_of_ne (not_lt.mp h) hne.symm)

def rA (u : X → ℝ) := ∫ x, u x ^ 2
def rB (u : X → ℝ) := ∫ x, u x ^ 10
def rD (u : X → ℝ) := ∫ x, V u x * u x ^ 6
def rP (u : X → ℝ) := 3 * (rA u / 2 + rB u / 10) - rD u / 3
def rE (u : X → ℝ) := rA u / 2 + rB u / 10 - rD u / 12
def rAdm (u : X → ℝ) : Prop :=
  MemLp u 2 volume ∧ MemLp u 10 volume ∧ 0 < rA u ∧ rP u = 0
def rGround (u : X → ℝ) : Prop :=
  rAdm u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    (∀ᵐ x ∂volume, u x + u x ^ 9 = V u x * u x ^ 5) ∧
    (∀ v, rAdm v → rE u ≤ rE v)

theorem transferGround (u v : X → ℝ) (a : X) (hu : rGround u)
    (he : ∀ᵐ x ∂volume, u (x+a) = v x) : rGround v := by
  have hmp := measurePreserving_add_right (volume : Measure X) a
  have hv : ∀ x : X, V v x = V u (x+a) := by
    intro x
    unfold V
    rw [← integral_add_right_eq_self (μ := volume)
      (fun y : X => K (x+a-y) * u y ^ 6) a]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [add_sub_add_right_eq_sub, hy]
  have ham : ∀ n : ℕ, (∫ x, v x ^ n) = ∫ x, u x ^ n := by
    intro n
    rw [← integral_add_right_eq_self (μ := volume) (fun x : X => u x ^ n) a]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have hA : rA v = rA u := ham 2
  have hB : rB v = rB u := ham 10
  have hD : rD v = rD u := by
    unfold rD
    rw [← integral_add_right_eq_self (μ := volume) (fun x : X => V u x * u x ^ 6) a]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hv, hx]
  have heq : (u ∘ (fun x : X => x+a)) =ᵐ[volume] v := he
  refine ⟨⟨MemLp.ae_eq heq (hu.1.1.comp_measurePreserving hmp),
    MemLp.ae_eq heq (hu.1.2.1.comp_measurePreserving hmp), ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hA]
    exact hu.1.2.2.1
  · rw [rP, hA, hB, hD]
    exact hu.1.2.2.2
  · filter_upwards [he, hmp.quasiMeasurePreserving.ae hu.2.1] with x hx hn
    rw [← hx]
    exact hn
  · filter_upwards [he, hmp.quasiMeasurePreserving.ae hu.2.2.1] with x hx h
    rw [← hx, hv]
    exact h
  · intro w hw
    rw [rE, hA, hB, hD]
    exact hu.2.2.2 w hw


end RadiusCBR


theorem Conjectures.Tfc.RadiusCenteredBoundedRepresentative : (by
    classical
    exact
      let X := EuclideanSpace ℝ (Fin 3)
      let V := fun (u : X → ℝ) (x : X) =>
        ∫ y, (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2)⁻¹ * u y ^ 6
      let A := fun (u : X → ℝ) => ∫ x, u x ^ 2
      let B := fun (u : X → ℝ) => ∫ x, u x ^ 10
      let D := fun (u : X → ℝ) => ∫ x, V u x * u x ^ 6
      let P := fun (u : X → ℝ) => 3 * (A u / 2 + B u / 10) - D u / 3
      let E := fun (u : X → ℝ) => A u / 2 + B u / 10 - D u / 12
      let admissible := fun (u : X → ℝ) =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧
          MeasureTheory.MemLp u 10 MeasureTheory.volume ∧ 0 < A u ∧ P u = 0
      let ground := fun (u : X → ℝ) =>
        admissible u ∧ (∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure X), 0 ≤ u x) ∧
          (∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure X),
            u x + u x ^ 9 = V u x * u x ^ 5) ∧
          (∀ v, admissible v → E u ≤ E v)
      ∀ (u : X → ℝ) (c : X) (R : ℝ),
        0 < R → ground u →
        (∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure X), (0 < u x ↔ ‖x - c‖ < R)) →
        (∃ (a : X) (g : ℝ → ℝ), Measurable g ∧ AntitoneOn g (Set.Ioi 0) ∧
          (∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ g r) ∧
          (∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure X), u (x + a) = g ‖x‖)) →
        ∃ (a : X) (f : ℝ → ℝ), Measurable f ∧ AntitoneOn f (Set.Ici 0) ∧
          (∀ r, 0 ≤ f r) ∧
          (∃ M : ℝ, ∀ r, f r ≤ M) ∧
          (∀ r ∈ Set.Ioo (0 : ℝ) R, 0 < f r) ∧
          (∀ r, R ≤ r → f r = 0) ∧
          (∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure X), u (x + a) = f ‖x‖) ∧
          ground (fun x => f ‖x‖)) := by
  dsimp only
  intro u m R hr hu hs hg
  obtain ⟨a, g, hg, ha, hn, he⟩ := hg
  obtain ⟨M,hM,hb⟩ := RadiusCBR.bound hu.1.2.1 hu.2.1 hs hu.2.2.1
  obtain ⟨f,hfm,hfa,hfn,hfb,hfp,hfz,hfe⟩ :=
    RadiusCBR.radial hr hM hb hs hg ha hn he
  exact ⟨a, f, hfm, hfa, hfn, hfb, hfp, hfz, hfe,
    RadiusCBR.transferGround u (fun x => f ‖x‖) a hu hfe⟩


end
