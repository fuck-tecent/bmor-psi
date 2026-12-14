import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private lemma dvd_dist_of_modEq {p a b : ℕ} (h : Nat.ModEq p a b) : p ∣ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    exact (Nat.modEq_iff_dvd' hab).mp h
  · rw [Nat.dist_eq_sub_of_le_right hba]
    exact (Nat.modEq_iff_dvd' hba).mp h.symm

private lemma modEq_of_dvd_dist {p a b : ℕ} (h : p ∣ Nat.dist a b) : Nat.ModEq p a b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab] at h
    exact (Nat.modEq_iff_dvd' hab).mpr h
  · rw [Nat.dist_eq_sub_of_le_right hba] at h
    exact ((Nat.modEq_iff_dvd' hba).mpr h).symm

theorem Conjectures.TwinPrimes.ReducedClassCountForACoupledProduct : (
by
  classical
  exact
    ∀ r u M b : ℕ, r.Prime → u.Prime → 3 < r → 3 < u → r ≠ u →
      0 < M → Nat.Coprime M 6 → (b = 1 ∨ b = 3) →
      let d := u*(b*M)
      let m := Nat.lcm 6 d
      let A := (Finset.range m).filter (fun t =>
        Nat.Coprime t m ∧ Nat.ModEq 6 t 5 ∧ Nat.ModEq d (r*(t+2)) (2*u))
      A.card = if Nat.Coprime r M ∧ Nat.Coprime (Nat.dist r u) M ∧
        (b = 1 ∨ Nat.ModEq 3 r (2*u)) then 1 else 0
) := by
  classical
  intro r u M b hr hu hr3 hu3 hne hM hM6 hb
  dsimp only
  set d := u * (b * M) with hd_def
  set m := Nat.lcm 6 d with hm_def
  set A := (Finset.range m).filter (fun t =>
    Nat.Coprime t m ∧ Nat.ModEq 6 t 5 ∧ Nat.ModEq d (r * (t + 2)) (2 * u)) with hA_def
  have hu6 : Nat.Coprime u 6 := by
    refine hu.coprime_iff_not_dvd.mpr ?_
    intro hdu
    have hle : u ≤ 6 := Nat.le_of_dvd (by decide) hdu
    have h5 : u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases h5 with rfl | rfl | rfl
    · exact absurd hu (by decide)
    · exact absurd hdu (by decide)
    · exact absurd hu (by decide)
  have huM6 : Nat.Coprime (u * M) 6 := hu6.mul_left hM6
  have h6uM : Nat.Coprime 6 (u * M) := huM6.symm
  have h3uM : Nat.Coprime 3 (u * M) := h6uM.coprime_dvd_left (by decide : 3 ∣ 6)
  have h2uM : Nat.Coprime 2 (u * M) := h6uM.coprime_dvd_left (by decide : 2 ∣ 6)
  have hm_eq : m = 6 * (u * M) := by
    rcases hb with rfl | rfl
    · have hd1 : d = u * M := by simp [hd_def]
      rw [hm_def, hd1]
      exact h6uM.lcm_eq_mul
    · have hd3 : d = 3 * (u * M) := by rw [hd_def]; ring
      rw [hm_def, hd3, show (6 : ℕ) = 3 * 2 by decide, Nat.lcm_mul_left, h2uM.lcm_eq_mul]
      ring
  have huM_pos : 0 < u * M := Nat.mul_pos (by omega) hM
  have huM_dvd_d : u * M ∣ d := by
    refine ⟨b, ?_⟩
    rw [hd_def]
    ring
  have hru : Nat.Coprime r u := (Nat.coprime_primes hr hu).mpr hne
  have hrb : Nat.Coprime r b := by
    rcases hb with rfl | rfl
    · exact Nat.coprime_one_right r
    · refine hr.coprime_iff_not_dvd.mpr ?_
      intro h
      have := Nat.le_of_dvd (by decide) h
      omega
  split_ifs with hcond
  · rcases hcond with ⟨hrM, hdistM, hb3⟩
    have hruM : Nat.Coprime r (u * M) := hru.mul_right hrM
    have hrd : Nat.Coprime r d := hru.mul_right (hrb.mul_right hrM)
    have : NeZero (u * M) := ⟨huM_pos.ne'⟩
    let rInv : ℕ := ((ZMod.unitOfCoprime r hruM)⁻¹ : (ZMod (u * M))ˣ).val.val
    have hrInv : Nat.ModEq (u * M) (r * rInv) 1 := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hunit : (r : ZMod (u * M)) * (rInv : ZMod (u * M)) = 1 := by
        dsimp only [rInv]
        rw [← ZMod.coe_unitOfCoprime r hruM, ZMod.natCast_zmod_val]
        exact Units.mul_inv (ZMod.unitOfCoprime r hruM)
      simpa only [Nat.cast_mul, Nat.cast_one] using hunit
    have huM_ge2 : 2 ≤ u * M := by
      have : 4 * 1 ≤ u * M := Nat.mul_le_mul (by omega) hM
      omega
    let x0 : ℕ := 2 * u * rInv + (u * M - 2)
    have hx0 : Nat.ModEq (u * M) (r * (x0 + 2)) (2 * u) := by
      have hadd : x0 + 2 = 2 * u * rInv + u * M := by dsimp only [x0]; omega
      rw [hadd, mul_add]
      have h1 : Nat.ModEq (u * M) (r * (2 * u * rInv)) (2 * u) := by
        have hmul : r * (2 * u * rInv) = 2 * u * (r * rInv) := by ring
        rw [hmul]
        simpa only [mul_one] using hrInv.mul_left (2 * u)
      have h2 : Nat.ModEq (u * M) (r * (u * M)) 0 :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (u * M) r)
      simpa only [add_zero] using h1.add h2
    let crt := Nat.chineseRemainder h6uM 5 x0
    let t : ℕ := Nat.mod crt.val m
    have hm_pos : 0 < m := by rw [hm_eq]; positivity
    have ht_lt : t < m := Nat.mod_lt crt.val hm_pos
    have ht_mod_m : Nat.ModEq m t crt.val := Nat.mod_modEq crt.val m
    have ht6 : Nat.ModEq 6 t 5 :=
      (ht_mod_m.of_dvd (by rw [hm_eq]; exact dvd_mul_right 6 (u * M))).trans crt.property.1
    have htuM : Nat.ModEq (u * M) t x0 :=
      (ht_mod_m.of_dvd (by rw [hm_eq]; exact dvd_mul_left (u * M) 6)).trans crt.property.2
    have hmod_uM : Nat.ModEq (u * M) (r * (t + 2)) (2 * u) :=
      ((htuM.add_right 2).mul_left r).trans hx0
    have htd : Nat.ModEq d (r * (t + 2)) (2 * u) := by
      rcases hb with rfl | rfl
      · have hd1 : d = u * M := by simp [hd_def]
        rw [hd1]
        exact hmod_uM
      · have hd3 : d = 3 * (u * M) := by rw [hd_def]; ring
        rw [hd3]
        have hr3u : Nat.ModEq 3 r (2 * u) := by
          rcases hb3 with h | h
          · omega
          · exact h
        have ht3 : Nat.ModEq 3 (t + 2) 1 := by
          have ht3' : Nat.ModEq 3 t 5 := ht6.of_dvd (by decide : 3 ∣ 6)
          exact (ht3'.add_right 2).trans (by decide : Nat.ModEq 3 (5 + 2) 1)
        have hmod_3 : Nat.ModEq 3 (r * (t + 2)) (2 * u) := by
          have := ht3.mul_left r
          rw [mul_one] at this
          exact this.trans hr3u
        exact (Nat.modEq_and_modEq_iff_modEq_mul h3uM).mp ⟨hmod_3, hmod_uM⟩
    have ht_cop6 : Nat.Coprime t 6 := by
      rw [Nat.Coprime, ht6.gcd_eq]
      decide
    have ht_copu : Nat.Coprime t u := by
      refine (hu.coprime_iff_not_dvd.mpr ?_).symm
      intro hut
      have h1 : Nat.ModEq u (r * (t + 2)) (2 * u) := hmod_uM.of_dvd (dvd_mul_right u M)
      have h2 : Nat.ModEq u t 0 := Nat.modEq_zero_iff_dvd.mpr hut
      have h3 : Nat.ModEq u (r * (t + 2)) (r * 2) := by
        simpa only [zero_add] using (h2.add_right 2).mul_left r
      have h4 : Nat.ModEq u (2 * u) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left u 2)
      have h5 : u ∣ r * 2 := Nat.modEq_zero_iff_dvd.mp ((h3.symm.trans h1).trans h4)
      rcases hu.dvd_mul.mp h5 with hur | hu2
      · exact hne ((hr.dvd_iff_eq hu.ne_one).mp hur)
      · have := Nat.le_of_dvd (by decide) hu2
        omega
    have ht_copM : Nat.Coprime t M := by
      by_contra hnot
      set g := Nat.gcd t M with hg_def
      have hg1 : g ≠ 1 := hnot
      set p := g.minFac
      have hp : p.Prime := Nat.minFac_prime hg1
      have hpg : p ∣ g := Nat.minFac_dvd g
      have hpt : p ∣ t := hpg.trans (Nat.gcd_dvd_left t M)
      have hpM : p ∣ M := hpg.trans (Nat.gcd_dvd_right t M)
      have hp_ndvd_2 : ¬ p ∣ 2 := by
        intro hp2
        have hp6 : p ∣ 6 := hp2.trans (by decide : 2 ∣ 6)
        have : p ∣ Nat.gcd M 6 := Nat.dvd_gcd hpM hp6
        rw [hM6.gcd_eq_one] at this
        exact hp.not_dvd_one this
      have h2p : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_2).symm
      have h1 : Nat.ModEq p (r * (t + 2)) (2 * u) := hmod_uM.of_dvd (hpM.trans (dvd_mul_left M u))
      have h2 : Nat.ModEq p t 0 := Nat.modEq_zero_iff_dvd.mpr hpt
      have h3 : Nat.ModEq p (r * (t + 2)) (2 * r) := by
        have := (h2.add_right 2).mul_left r
        simpa only [zero_add, mul_comm r 2] using this
      have h4 : Nat.ModEq p (2 * r) (2 * u) := h3.symm.trans h1
      have h5 : Nat.ModEq p r u := Nat.ModEq.cancel_left_of_coprime h2p.symm h4
      have hpdist : p ∣ Nat.dist r u := dvd_dist_of_modEq h5
      have hpg2 : p ∣ Nat.gcd (Nat.dist r u) M := Nat.dvd_gcd hpdist hpM
      rw [hdistM.gcd_eq_one] at hpg2
      exact hp.not_dvd_one hpg2
    have ht_copm : Nat.Coprime t m := by
      rw [hm_eq]
      exact ht_cop6.mul_right (ht_copu.mul_right ht_copM)
    have ht_mem : t ∈ A := by
      rw [hA_def, Finset.mem_filter, Finset.mem_range]
      exact ⟨ht_lt, ht_copm, ht6, htd⟩
    refine Finset.card_eq_one.mpr ⟨t, ?_⟩
    ext s
    simp only [Finset.mem_singleton]
    constructor
    · intro hs
      rw [hA_def, Finset.mem_filter, Finset.mem_range] at hs
      rcases hs with ⟨hs_lt, _, hs6, hsd⟩
      have hst6 : Nat.ModEq 6 s t := hs6.trans ht6.symm
      have hstd_mul : Nat.ModEq d (r * (s + 2)) (r * (t + 2)) := hsd.trans htd.symm
      have hstd2 : Nat.ModEq d (s + 2) (t + 2) := Nat.ModEq.cancel_left_of_coprime hrd.symm hstd_mul
      have hstd : Nat.ModEq d s t := Nat.ModEq.add_right_cancel' 2 hstd2
      have hstuM : Nat.ModEq (u * M) s t := hstd.of_dvd huM_dvd_d
      have hstm : Nat.ModEq m s t := by
        rw [hm_eq]
        exact (Nat.modEq_and_modEq_iff_modEq_mul h6uM).mp ⟨hst6, hstuM⟩
      dsimp only [Nat.ModEq] at hstm
      rwa [Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt ht_lt] at hstm
    · rintro rfl
      exact ht_mem
  · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    intro t ht
    rw [hA_def, Finset.mem_filter, Finset.mem_range] at ht
    rcases ht with ⟨_, ht_copm, ht6, htd⟩
    have hrM : Nat.Coprime r M := by
      refine hr.coprime_iff_not_dvd.mpr ?_
      intro hrM_dvd
      have hrd_dvd : r ∣ d := hrM_dvd.trans (dvd_mul_of_dvd_right (dvd_mul_left M b) u)
      have h1 : Nat.ModEq r (r * (t + 2)) (2 * u) := htd.of_dvd hrd_dvd
      have h2 : Nat.ModEq r (r * (t + 2)) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right r (t + 2))
      have h3 : r ∣ 2 * u := Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h2)
      rcases hr.dvd_mul.mp h3 with hr2 | hru_dvd
      · have := Nat.le_of_dvd (by decide) hr2
        omega
      · exact hne ((hu.dvd_iff_eq hr.ne_one).mp hru_dvd).symm
    have hb3 : b = 1 ∨ Nat.ModEq 3 r (2 * u) := by
      rcases hb with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ?_
        have h3d : 3 ∣ d := by
          refine ⟨u * M, ?_⟩
          rw [hd_def]
          ring
        have h1 : Nat.ModEq 3 (r * (t + 2)) (2 * u) := htd.of_dvd h3d
        have ht3 : Nat.ModEq 3 (t + 2) 1 :=
          ((ht6.of_dvd (by decide : 3 ∣ 6)).add_right 2).trans (by decide : Nat.ModEq 3 (5 + 2) 1)
        have h2 : Nat.ModEq 3 (r * (t + 2)) r := by
          simpa only [mul_one] using ht3.mul_left r
        exact h2.symm.trans h1
    have hdistM : Nat.Coprime (Nat.dist r u) M := by
      by_contra hnot
      set g := Nat.gcd (Nat.dist r u) M with hg_def
      have hg1 : g ≠ 1 := hnot
      set p := g.minFac
      have hp : p.Prime := Nat.minFac_prime hg1
      have hpg : p ∣ g := Nat.minFac_dvd g
      have hpdist : p ∣ Nat.dist r u := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpM : p ∣ M := hpg.trans (Nat.gcd_dvd_right _ _)
      have hpd : p ∣ d := hpM.trans (dvd_mul_of_dvd_right (dvd_mul_left M b) u)
      have hpm : p ∣ m := by
        rw [hm_eq]
        exact hpM.trans (dvd_mul_of_dvd_right (dvd_mul_left M u) 6)
      have hru_mod : Nat.ModEq p r u := modEq_of_dvd_dist hpdist
      have h1 : Nat.ModEq p (r * (t + 2)) (2 * u) := htd.of_dvd hpd
      have h2 : Nat.ModEq p (2 * r) (2 * u) := hru_mod.mul_left 2
      have h3 : Nat.ModEq p (r * t + 2 * r) (0 + 2 * r) := by
        have h4 : r * (t + 2) = r * t + 2 * r := by ring
        rw [← h4, zero_add]
        exact h1.trans h2.symm
      have h4 : Nat.ModEq p (r * t) 0 := Nat.ModEq.add_right_cancel' (2 * r) h3
      have hprt : p ∣ r * t := Nat.modEq_zero_iff_dvd.mp h4
      rcases hp.dvd_mul.mp hprt with hpr | hpt
      · have : p ∣ Nat.gcd r M := Nat.dvd_gcd hpr hpM
        rw [hrM.gcd_eq_one] at this
        exact hp.not_dvd_one this
      · have : p ∣ Nat.gcd t m := Nat.dvd_gcd hpt hpm
        rw [ht_copm.gcd_eq_one] at this
        exact hp.not_dvd_one this
    exact hcond ⟨hrM, hdistM, hb3⟩
