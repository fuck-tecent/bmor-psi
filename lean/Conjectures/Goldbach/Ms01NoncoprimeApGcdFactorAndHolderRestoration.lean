import Mathlib

theorem Conjectures.Goldbach.Ms01NoncoprimeApGcdFactorAndHolderRestoration : (letI := Classical.propDecidable;
(∀ (r u l : ℕ) (b : ℤ),
  1 ≤ r → 1 ≤ u → 1 ≤ l → Nat.Coprime u l →
  let d : ℕ := Nat.gcd r l
  ((∃ v : ℤ, Int.ModEq (l : ℤ) (((r * u : ℕ) : ℤ) * v) b) → (d : ℤ) ∣ b) ∧
  ((d : ℤ) ∣ b → ∃! v0 : ℕ, v0 < l / d ∧
    ∀ v : ℤ, Int.ModEq (l : ℤ) (((r * u : ℕ) : ℤ) * v) b ↔
      Int.ModEq (((l / d : ℕ) : ℤ)) v (v0 : ℤ))) ∧
(∀ (p e J : ℕ), p.Prime →
  ((Finset.Icc 0 J).sum (fun j =>
    ((j + 1 : ℕ) : ℝ) * ((Nat.gcd (p ^ j) (p ^ e) : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ))) ≤
    4 * (((e + 1 : ℕ) : ℝ) ^ 2)) ∧
(∀ (S : Finset ℕ) (nu w : ℕ → ℝ) (g : ℕ → ℂ) (K : ℕ),
  2 ≤ K →
  (∀ n ∈ S, 0 ≤ nu n ∧ 0 ≤ w n ∧ ‖g n‖ ≤ w n) →
  ‖S.sum (fun n => ((nu n : ℝ) : ℂ) * g n)‖ ^ K ≤
    (S.sum nu) ^ (K - 1) * (S.sum (fun n => nu n * (w n) ^ K)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r u l b hr hu hl hcop
    dsimp only
    set d : ℕ := Nat.gcd r l
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r (by omega)
    have hdr : d ∣ r := Nat.gcd_dvd_left r l
    have hdl : d ∣ l := Nat.gcd_dvd_right r l
    have hdr_z : (d : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr hdr
    have hdl_z : (d : ℤ) ∣ (l : ℤ) := Int.ofNat_dvd.mpr hdl
    constructor
    · rintro ⟨v, hv⟩
      have hsub : (d : ℤ) ∣ b - ((r * u : ℕ) : ℤ) * v :=
        dvd_trans hdl_z (Int.modEq_iff_dvd.mp hv)
      have hterm : (d : ℤ) ∣ ((r * u : ℕ) : ℤ) * v := by
        push_cast
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdr_z (u : ℤ)) v
      have hadd := dvd_add hsub hterm
      simpa using hadd
    · intro hdb
      set r' : ℕ := r / d
      set l' : ℕ := l / d
      have hr_eq : d * r' = r := Nat.mul_div_cancel' hdr
      have hl_eq : d * l' = l := Nat.mul_div_cancel' hdl
      have hl'_pos : 0 < l' := Nat.div_pos (Nat.le_of_dvd (by omega) hdl) hd_pos
      have hcop_rl : Nat.Coprime r' l' := Nat.coprime_div_gcd_div_gcd hd_pos
      have hcop_ul : Nat.Coprime u l' :=
        hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdl)
      have hcop_mul : Nat.Coprime (r' * u) l' := hcop_rl.mul_left hcop_ul
      rcases hdb with ⟨b', hb⟩
      have hreduce : ∀ v : ℤ,
          Int.ModEq (l : ℤ) (((r * u : ℕ) : ℤ) * v) b ↔
          Int.ModEq (l' : ℤ) (((r' * u : ℕ) : ℤ) * v) b' := by
        intro v
        rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
        have hd_ne : (d : ℤ) ≠ 0 := by omega
        have hl_z : (l : ℤ) = (d : ℤ) * (l' : ℤ) := by
          exact_mod_cast hl_eq.symm
        have hr_z : (r : ℤ) = (d : ℤ) * (r' : ℤ) := by
          exact_mod_cast hr_eq.symm
        have hdiff : b - ((r * u : ℕ) : ℤ) * v =
            (d : ℤ) * (b' - ((r' * u : ℕ) : ℤ) * v) := by
          rw [hb]
          push_cast
          rw [hr_z]
          ring
        rw [hl_z, hdiff]
        exact mul_dvd_mul_iff_left hd_ne
      set a : ℕ := r' * u
      have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a l' + (l' : ℤ) * Nat.gcdB a l' := by
        have hg := Nat.gcd_eq_gcd_ab a l'
        rw [hcop_mul.gcd_eq_one] at hg
        simpa using hg
      set c : ℤ := Nat.gcdA a l'
      set k : ℤ := Nat.gcdB a l'
      have hl'_pos_z : (0 : ℤ) < (l' : ℤ) := Nat.cast_pos.mpr hl'_pos
      set v_int : ℤ := (c * b') % (l' : ℤ)
      have hv_nonneg : 0 ≤ v_int := Int.emod_nonneg _ (ne_of_gt hl'_pos_z)
      have hv_lt : v_int < (l' : ℤ) := Int.emod_lt_of_pos _ hl'_pos_z
      set v0 : ℕ := v_int.toNat
      have hv0_coe : (v0 : ℤ) = v_int := Int.toNat_of_nonneg hv_nonneg
      have hv0_lt : v0 < l' := by omega
      have hv0_mod : Int.ModEq (l' : ℤ) (v0 : ℤ) (c * b') := by
        rw [hv0_coe]
        exact Int.mod_modEq (c * b') (l' : ℤ)
      have hca_mod : Int.ModEq (l' : ℤ) ((a : ℤ) * c) 1 := by
        rw [Int.modEq_iff_dvd]
        refine ⟨k, ?_⟩
        linarith
      refine ⟨v0, ⟨hv0_lt, ?_⟩, ?_⟩
      · intro v
        rw [hreduce v]
        constructor
        · intro hv
          have h1 : Int.ModEq (l' : ℤ) (c * ((a : ℤ) * v)) (c * b') :=
            Int.ModEq.mul_left c hv
          have h2 : Int.ModEq (l' : ℤ) (((a : ℤ) * c) * v) (1 * v) :=
            Int.ModEq.mul_right v hca_mod
          have h3 : Int.ModEq (l' : ℤ) v (c * b') := by
            have h2' : Int.ModEq (l' : ℤ) v (c * ((a : ℤ) * v)) := by
              simpa [mul_comm, mul_left_comm, mul_assoc] using h2.symm
            exact h2'.trans h1
          exact h3.trans hv0_mod.symm
        · intro hv
          have h1 : Int.ModEq (l' : ℤ) v (c * b') := hv.trans hv0_mod
          have h2 : Int.ModEq (l' : ℤ) ((a : ℤ) * v) ((a : ℤ) * (c * b')) :=
            Int.ModEq.mul_left (a : ℤ) h1
          have h3 : Int.ModEq (l' : ℤ) (((a : ℤ) * c) * b') (1 * b') :=
            Int.ModEq.mul_right b' hca_mod
          have h2' : Int.ModEq (l' : ℤ) ((a : ℤ) * v) (((a : ℤ) * c) * b') := by
            simpa [mul_assoc] using h2
          simpa using h2'.trans h3
      · intro v1 ⟨hv1_lt, hv1_iff⟩
        have hmod : Int.ModEq (l' : ℤ) (v0 : ℤ) (v1 : ℤ) := by
          have h0 : Int.ModEq (l : ℤ) (((r * u : ℕ) : ℤ) * (v0 : ℤ)) b := by
            rw [hreduce (v0 : ℤ)]
            have h1 : Int.ModEq (l' : ℤ) ((a : ℤ) * (v0 : ℤ)) ((a : ℤ) * (c * b')) :=
              Int.ModEq.mul_left (a : ℤ) hv0_mod
            have h2 : Int.ModEq (l' : ℤ) (((a : ℤ) * c) * b') (1 * b') :=
              Int.ModEq.mul_right b' hca_mod
            have h1' : Int.ModEq (l' : ℤ) ((a : ℤ) * (v0 : ℤ)) (((a : ℤ) * c) * b') := by
              simpa [mul_assoc] using h1
            simpa using h1'.trans h2
          exact (hv1_iff (v0 : ℤ)).mp h0
        rcases Int.modEq_iff_dvd.mp hmod with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hqne
          rcases lt_or_gt_of_ne hqne with hql | hqg
          · nlinarith
          · nlinarith
        subst hq0
        omega
  · intro p e J hp
    have hpow_pos : ∀ k : ℕ, (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by
      intro k
      exact_mod_cast pow_pos hp.pos k
    have hsum1 : ∀ M : ℕ,
        (Finset.Icc 1 M).sum (fun k => (1 : ℝ) / (2 : ℝ) ^ k) =
          1 - 1 / (2 : ℝ) ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        have h2 : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero M two_ne_zero
        field_simp
        ring
    have hsum2 : ∀ M : ℕ,
        (Finset.Icc 1 M).sum (fun k => (k : ℝ) / (2 : ℝ) ^ k) =
          2 - ((M : ℝ) + 2) / (2 : ℝ) ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        have h2 : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero M two_ne_zero
        field_simp
        ring
    set f : ℕ → ℝ := fun j =>
      ((j + 1 : ℕ) : ℝ) * ((Nat.gcd (p ^ j) (p ^ e) : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ)
    have hsplit : (Finset.Icc 0 J).sum f =
        ((Finset.Icc 0 J).filter (fun j => j ≤ e)).sum f +
        ((Finset.Icc 0 J).filter (fun j => ¬ j ≤ e)).sum f :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 J) (fun j => j ≤ e) f).symm
    rw [hsplit]
    have hpart1 : ((Finset.Icc 0 J).filter (fun j => j ≤ e)).sum f ≤
        (((e + 1 : ℕ) : ℝ) ^ 2) := by
      have hle : ∀ j ∈ (Finset.Icc 0 J).filter (fun j => j ≤ e),
          f j ≤ ((e + 1 : ℕ) : ℝ) := by
        intro j hj
        have hje : j ≤ e := (Finset.mem_filter.mp hj).2
        have hgcd : Nat.gcd (p ^ j) (p ^ e) = p ^ j :=
          Nat.gcd_eq_left (Nat.pow_dvd_pow p hje)
        dsimp only [f]
        rw [hgcd, mul_div_cancel_right₀ _ (ne_of_gt (hpow_pos j))]
        exact_mod_cast Nat.succ_le_succ hje
      calc ((Finset.Icc 0 J).filter (fun j => j ≤ e)).sum f
          ≤ ((Finset.Icc 0 J).filter (fun j => j ≤ e)).sum (fun _ => ((e + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hle
        _ = (((Finset.Icc 0 J).filter (fun j => j ≤ e)).card : ℝ) * ((e + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.Icc 0 e).card : ℝ) * ((e + 1 : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsub : (Finset.Icc 0 J).filter (fun j => j ≤ e) ⊆ Finset.Icc 0 e := by
              intro j hj
              rw [Finset.mem_Icc]
              exact ⟨Nat.zero_le j, (Finset.mem_filter.mp hj).2⟩
            exact_mod_cast Finset.card_le_card hsub
        _ = (((e + 1 : ℕ) : ℝ) ^ 2) := by
            simp [sq]
    have hpart2 : ((Finset.Icc 0 J).filter (fun j => ¬ j ≤ e)).sum f ≤
        ((e + 1 : ℕ) : ℝ) + 2 := by
      have hset : (Finset.Icc 0 J).filter (fun j => ¬ j ≤ e) = Finset.Icc (e + 1) J := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hset]
      set g : ℕ → ℝ := fun k =>
        (((e + 1 : ℕ) : ℝ) + (k : ℝ)) / (2 : ℝ) ^ k
      have hle : ∀ j ∈ Finset.Icc (e + 1) J, f j ≤ g (j - e) := by
        intro j hj
        have hje : e < j := by
          rw [Finset.mem_Icc] at hj
          omega
        have hgcd : Nat.gcd (p ^ j) (p ^ e) = p ^ e :=
          Nat.gcd_eq_right (Nat.pow_dvd_pow p (le_of_lt hje))
        have hdecomp : j = e + (j - e) := by omega
        have hpj : ((p ^ j : ℕ) : ℝ) = ((p ^ e : ℕ) : ℝ) * ((p ^ (j - e) : ℕ) : ℝ) := by
          conv_lhs => rw [hdecomp, pow_add]
          push_cast
          rfl
        have hfj : f j = ((j + 1 : ℕ) : ℝ) / ((p ^ (j - e) : ℕ) : ℝ) := by
          dsimp only [f]
          rw [hgcd, hpj]
          have hpe : ((p ^ e : ℕ) : ℝ) ≠ 0 := ne_of_gt (hpow_pos e)
          field_simp
        rw [hfj]
        have hnum : ((j + 1 : ℕ) : ℝ) = ((e + 1 : ℕ) : ℝ) + ((j - e : ℕ) : ℝ) := by
          have : j + 1 = (e + 1) + (j - e) := by omega
          exact_mod_cast this
        rw [hnum]
        dsimp only [g]
        have h2le : (2 : ℝ) ^ (j - e) ≤ ((p ^ (j - e) : ℕ) : ℝ) := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          push_cast
          exact pow_le_pow_left₀ (by positivity) hp2 (j - e)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2le
      have hbij : (Finset.Icc (e + 1) J).sum (fun j => g (j - e)) =
          (Finset.Icc 1 (J - e)).sum g := by
        refine Finset.sum_bij (fun j _ => j - e) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj ⊢
          omega
        · intro j1 hj1 j2 hj2 h
          rw [Finset.mem_Icc] at hj1 hj2
          omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨e + k, ?_, ?_⟩
          · rw [Finset.mem_Icc]
            omega
          · omega
        · intro j _
          rfl
      have hsplitg : (Finset.Icc 1 (J - e)).sum g =
          ((e + 1 : ℕ) : ℝ) * (Finset.Icc 1 (J - e)).sum (fun k => (1 : ℝ) / (2 : ℝ) ^ k) +
          (Finset.Icc 1 (J - e)).sum (fun k => (k : ℝ) / (2 : ℝ) ^ k) := by
        have hadd : ∀ k ∈ Finset.Icc 1 (J - e),
            g k = ((e + 1 : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ k) + (k : ℝ) / (2 : ℝ) ^ k := by
          intro k _
          dsimp only [g]
          ring
        rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc (Finset.Icc (e + 1) J).sum f
          ≤ (Finset.Icc (e + 1) J).sum (fun j => g (j - e)) := Finset.sum_le_sum hle
        _ = (Finset.Icc 1 (J - e)).sum g := hbij
        _ = ((e + 1 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (J - e)) +
            (2 - (((J - e : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (J - e)) := by
            rw [hsplitg, hsum1, hsum2]
        _ ≤ ((e + 1 : ℕ) : ℝ) * 1 + 2 := by
            have h1 : 0 ≤ 1 / (2 : ℝ) ^ (J - e) := by positivity
            have h2 : 0 ≤ (((J - e : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (J - e) := by positivity
            have he : (0 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by positivity
            nlinarith
        _ = ((e + 1 : ℕ) : ℝ) + 2 := by ring
    have he1 : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by
      have : 1 ≤ e + 1 := by omega
      exact_mod_cast this
    nlinarith
  · intro S nu w g K hK hS
    have hnorm : ‖S.sum (fun n => ((nu n : ℝ) : ℂ) * g n)‖ ≤
        S.sum (fun n => nu n * w n) := by
      calc ‖S.sum (fun n => ((nu n : ℝ) : ℂ) * g n)‖
          ≤ S.sum (fun n => ‖((nu n : ℝ) : ℂ) * g n‖) := norm_sum_le S _
        _ ≤ S.sum (fun n => nu n * w n) := by
            apply Finset.sum_le_sum
            intro n hn
            rcases hS n hn with ⟨hnu, _, hgn⟩
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnu]
            exact mul_le_mul_of_nonneg_left hgn hnu
    have hpow : ‖S.sum (fun n => ((nu n : ℝ) : ℂ) * g n)‖ ^ K ≤
        (S.sum (fun n => nu n * w n)) ^ K :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm K
    refine le_trans hpow ?_
    set T : ℝ := S.sum nu
    have hT_nonneg : 0 ≤ T := Finset.sum_nonneg (fun n hn => (hS n hn).1)
    rcases eq_or_lt_of_le hT_nonneg with hT0 | hTpos
    · have hnu0 : ∀ n ∈ S, nu n = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun n hn => (hS n hn).1)).mp hT0.symm
      have hsum0 : S.sum (fun n => nu n * w n) = 0 :=
        Finset.sum_eq_zero (fun n hn => by rw [hnu0 n hn, zero_mul])
      rw [hsum0, zero_pow (by omega)]
      refine mul_nonneg (pow_nonneg hT_nonneg _) ?_
      exact Finset.sum_nonneg (fun n hn =>
        mul_nonneg (hS n hn).1 (pow_nonneg (hS n hn).2.1 K))
    · have hjensen := (convexOn_pow K).map_sum_le
        (t := S) (w := fun n => nu n / T) (p := w)
        (fun n hn => div_nonneg (hS n hn).1 (le_of_lt hTpos))
        (by rw [← Finset.sum_div]; exact div_self (ne_of_gt hTpos))
        (fun n hn => (hS n hn).2.1)
      have hlhs : S.sum (fun n => (nu n / T) • w n) =
          (S.sum (fun n => nu n * w n)) / T := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp only [smul_eq_mul]
        ring
      have hrhs : S.sum (fun n => (nu n / T) • (w n) ^ K) =
          (S.sum (fun n => nu n * (w n) ^ K)) / T := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp only [smul_eq_mul]
        ring
      rw [hlhs, hrhs, div_pow] at hjensen
      have hTK : 0 < T ^ K := pow_pos hTpos K
      have hmul := mul_le_mul_of_nonneg_right hjensen (le_of_lt hTK)
      rw [div_mul_cancel₀ _ (ne_of_gt hTK)] at hmul
      have hKeq : T ^ K = T ^ (K - 1) * T := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
      rw [hKeq] at hmul
      have hsimp : (S.sum (fun n => nu n * (w n) ^ K)) / T * (T ^ (K - 1) * T) =
          T ^ (K - 1) * (S.sum (fun n => nu n * (w n) ^ K)) := by
        have hTne : T ≠ 0 := ne_of_gt hTpos
        field_simp
      linarith
