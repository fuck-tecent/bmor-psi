import Conjectures.Cuts.Refute7e09c5e9b47cdc3215b05b19.Part004

section ConcreteCatalog



open Finset Real
open scoped Classical

namespace Green39.Assembly

noncomputable section

open OnePercent.Fourier

theorem exists_stop (p : ℕ) : ∃ i, x p i ≤ 5000 := by
  by_cases h : x p 0 ≤ 5000
  · exact ⟨0, h⟩
  · obtain ⟨i, _, hi⟩ := Transcripts.exists_last_active (lt_of_not_ge h)
    exact ⟨i + 1, hi⟩

def stageCount (p : ℕ) : ℕ := Nat.find (exists_stop p)

theorem zz01 {p i : ℕ} (hi : i < stageCount p) : 5000 < x p i :=
  lt_of_not_ge (Nat.find_min (exists_stop p) hi)

theorem zz2i (p : ℕ) : x p (stageCount p) ≤ 5000 :=
  Nat.find_spec (exists_stop p)

theorem stageCount_pos {p : ℕ} (h : 5000 < x p 0) : 0 < stageCount p := by
  by_contra! hz
  simpa [Nat.eq_zero_of_le_zero hz, h.not_ge] using zz2i p

theorem stageCount_le (p : ℕ) : (stageCount p : ℝ) ≤ 1 + x p 0 / 5000 := by
  have hx : 0 ≤ x p 0 := by
    unfold x Transcripts.level
    by_cases hp : p = 0
    · simp [hp]
    · apply log_nonneg
      have hk : 0 < p.sqrt := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hp)
      exact (one_le_div (Nat.cast_pos.mpr hk)).mpr (Nat.cast_le.mpr (Nat.sqrt_le_self p))
  cases h : stageCount p with
  | zero => simp only [Nat.cast_zero]; positivity
  | succ i =>
    have hi := zz01 (p := p) (i := i) (by omega)
    have hpow : (i : ℝ) < 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self : i < 2 ^ i)
    unfold x at hi
    rw [Transcripts.zz24, lt_div_iff₀ (by positivity)] at hi
    simp only [Nat.cast_succ]
    change (i : ℝ) + 1 ≤ 1 + Real.log ((p : ℝ) / ↑p.sqrt) / 5000
    linarith

variable {p : ℕ} [NeZero p]

theorem p_pos (p : ℕ) [NeZero p] : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)

theorem k_pos (p : ℕ) [NeZero p] : 0 < p.sqrt := Nat.sqrt_pos.mpr (p_pos p)

theorem x_le_initial (p : ℕ) [NeZero p] (i : ℕ) : x p i ≤ x p 0 := by
  apply Transcripts.zz4v _ (Nat.zero_le i)
  exact log_nonneg ((one_le_div (Nat.cast_pos.mpr (k_pos p))).mpr
    (Nat.cast_le.mpr (Nat.sqrt_le_self p)))

theorem eta_eq (y : ℝ) : eta y = (Transcripts.inverseEta y)⁻¹ := by
  rw [Transcripts.inv_inverseEta]
  unfold eta
  congr 1
  ring

def fittingCap (p : ℕ) : ℝ := 1 / (10 ^ 24 * (p.sqrt : ℝ))

def fittingWords (p i : ℕ) : ℕ := Fitting.wordBudget p (eta (x p i))

def fittingPeels (p i : ℕ) : ℕ := Fitting.peelBudget (eta (x p i)) (Transcripts.lossRate (x p i))

theorem fittingWords_le (p i : ℕ) : fittingWords p i ≤ Transcripts.runBudget p (x p i) := by
  unfold fittingWords Fitting.wordBudget Transcripts.runBudget
  rw [eta_eq, inv_pow, div_inv_eq_mul]
  exact Nat.add_le_add_right (Nat.floor_le_ceil _) _

theorem zz2k (p i : ℕ) : fittingPeels p i ≤ Transcripts.removalBudget (x p i) := by
  unfold fittingPeels Fitting.peelBudget Transcripts.removalBudget Transcripts.lossRate
  rw [eta_eq, div_inv_eq_mul, div_div_eq_mul_div, div_one]
  have h := Nat.floor_le_ceil
    (2 * Transcripts.inverseEta (x p i) * Real.log (2 * x p i ^ 2))
  omega

theorem zz1g (p : ℕ) [NeZero p] : Fintype.card (ZMod p × Bool) = 2 * p := by
  simp [Nat.mul_comm]

def cyclicDecoder (p : ℕ) [NeZero p] (i : ℕ) :
    Transcripts.Stage (Law p) (Transcripts.Instruction p) (Law p) (ZMod p) :=
  Transcripts.fittingStage (zz1g p) (Fitting.cyclicTests p) (eta (x p i)) (fittingCap p)



def concreteCatalog (p : ℕ) [NeZero p] : Catalog p where
  stages := stageCount p
  containers
    | 0 => {univ}
    | i + 1 => (cyclicDecoder p i).containerList univ (fittingWords p i) (fittingPeels p i)
  laws i := (cyclicDecoder p i).cappedLawList (2 * fittingCap p) (fittingWords p i)

theorem zz22 (p : ℕ) [NeZero p] (i : ℕ)
    (ws : List (List (Fitting.Instruction (ZMod p × Bool))))
    (hlen : ws.length ≤ fittingPeels p i) (hword : ∀ w ∈ ws, w.length ≤ fittingWords p i) :
    Fitting.recordedUnion (Fitting.cyclicTests p) (eta (x p i)) (fittingCap p) ws ∈
      (concreteCatalog p).containers (i + 1) :=
  Transcripts.recordedUnion_mem (zz1g p) _ _ _ ws hlen hword


theorem zz3r (i : ℕ) (w : List (Fitting.Instruction (ZMod p × Bool)))
    (hlen : w.length ≤ fittingWords p i)
    (hcap : Transcripts.IsCappedLaw (2 * fittingCap p)
      (Fitting.fittedLaw (eta (x p i)) (fittingCap p) w)) :
    Fitting.fittedLaw (eta (x p i)) (fittingCap p) w ∈ (concreteCatalog p).laws i := by
  apply (Transcripts.Stage.zz3f _).mpr
  refine ⟨hcap, Transcripts.encodeFittingWord (zz1g p) w, ?_, ?_⟩
  · simpa only [Transcripts.zz14] using hlen
  · unfold cyclicDecoder Transcripts.Stage.outputLaw
    rw [Transcripts.zz0h]
    rfl

theorem zz4r (p : ℕ) [NeZero p] : StageSpec (concreteCatalog p) := by
  refine ⟨by simp [concreteCatalog], fun _ => zz01, zz2i p, ?_, ?_, ?_⟩
  · intro i hi P hP
    cases i with
    | zero =>
      have hP' : P = univ := by simpa [concreteCatalog] using hP
      subst P
      have hk : (0 : ℝ) < p.sqrt := Nat.cast_pos.mpr (k_pos p)
      rw [card_univ, ZMod.card, x, Transcripts.level,
        exp_log (div_pos (Nat.cast_pos.mpr (p_pos p)) hk)]
      exact le_of_eq (by field_simp)
    | succ i =>
      have hx := zz01 (p := p) (i := i) (by
        change i + 1 ≤ stageCount p at hi
        omega)
      have hcap : fittingCap p = ((10 ^ 24 * p.sqrt : ℕ) : ℝ)⁻¹ := by
        norm_num [fittingCap, one_div]
      change P ∈ (cyclicDecoder p i).containerList univ (fittingWords p i) (fittingPeels p i) at hP
      have h := (cyclicDecoder p i).zz3d hx.le (zz2k p i)
        (k := p.sqrt) (fun word _ => by
          unfold cyclicDecoder
          rw [hcap]
          exact Transcripts.zz46 (Nat.mul_pos (by decide) (k_pos p))
            (zz1g p) _ _ word) hP
      simpa only [x, Transcripts.level, mul_comm] using h
  · intro i _ μ hμ
    have h := ((Transcripts.Stage.zz3f _).mp hμ).1
    exact ⟨h.1.1, h.1.2, fun z => by simpa only [fittingCap, mul_one_div] using h.2 z⟩
  · intro i hi _ _ V _ _ hV
    have hx := zz01 hi
    have hk : (0 : ℝ) < p.sqrt := Nat.cast_pos.mpr (k_pos p)
    have hη : 0 < eta (x p i) := exp_pos _
    have hη' : eta (x p i) ≤ 1 / 2 := by
      rw [eta_eq]
      exact Transcripts.zz40 (by linarith)
    have hξ : 0 < Transcripts.lossRate (x p i) := by
      unfold Transcripts.lossRate
      exact one_div_pos.mpr (sq_pos_of_pos (by linarith))
    rcases Fitting.zz48 V hk hV hη hη' hξ (by norm_num : (0 : ℝ) < 10 ^ 24) with
      ⟨F, hsub, hcard, w, hw, hsum, hcap, hfit⟩ | ⟨ws, hlen, hwords, _, hcut⟩
    · have hF : F.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hξ hk).trans_le hcard)
      refine Or.inl ⟨F, hsub, by simpa only [mul_comm] using hcard, _,
        zz3r i w hw ⟨⟨fun z => (hcap z).1, hsum⟩, fun z => (hcap z).2⟩,
        (zz2z _ _ hF _).mpr ?_⟩
      have hu : uniformLaw F = fun z => (Fitting.uniformOn F z : ℂ) := by
        funext z
        by_cases hz : z ∈ F <;> simp [uniformLaw, indicator, Fitting.uniformOn, hz, one_div]
      rw [hu]
      exact hfit
    · exact Or.inr ⟨_, zz22 p i ws hlen hwords,
        by simpa only [fittingCap, mul_comm] using hcut.le⟩



theorem zz0t (p : ℕ) [NeZero p] {i : ℕ} (hi : i < stageCount p) :
    (fittingWords p i : ℝ) ≤ 18 * Transcripts.inverseEta (x p i) ^ 2 * (1 + log (p : ℝ)) :=
  (Nat.cast_le.mpr (fittingWords_le p i)).trans
    (Transcripts.runBudget_le (p_pos p) (by linarith [zz01 hi]))

def lawExponent (p : ℕ) : ℝ :=
  7 * 18 * exp 2000 * (4 * (p.sqrt : ℝ)) ^ (11 / 25 : ℝ) * (1 + log (p : ℝ)) ^ 2

def containerExponent (p : ℕ) : ℝ :=
  48 * 18 * exp 3000 * (4 * (p.sqrt : ℝ)) ^ (33 / 50 : ℝ) * (1 + log (p : ℝ)) ^ 2 *
    (1 + log (1 + log (p : ℝ)))

def terminalCoefficient : ℝ :=
  24 * 18 * Transcripts.inverseEta 10000 ^ 3 * (1 + log (2 * (10000 : ℝ) ^ 2))

theorem zz15 (p : ℕ) [NeZero p] {i : ℕ} (hi : i < stageCount p) :
    Transcripts.logCard ((concreteCatalog p).laws i) ≤ lawExponent p := by
  exact (cyclicDecoder p i).zz38 (p_pos p) (k_pos p) (Nat.lt_succ_sqrt' p)
    (by norm_num : (1 : ℝ) ≤ 18) (zz01 hi) (x_le_initial p i)
    (zz0t p hi)

theorem zz1x (p : ℕ) [NeZero p] {i : ℕ} (hi : i < stageCount p) :
    Transcripts.logCard ((concreteCatalog p).containers (i + 1)) ≤ containerExponent p := by
  exact (cyclicDecoder p i).zz36 (p_pos p) (k_pos p) (Nat.lt_succ_sqrt' p)
    (by norm_num : (1 : ℝ) ≤ 18) (zz01 hi) (x_le_initial p i)
    (zz0t p hi) (zz2k p i)

theorem zz2b (p : ℕ) [NeZero p] (h : 0 < stageCount p) :
    Transcripts.logCard ((concreteCatalog p).containers (concreteCatalog p).stages) ≤
      terminalCoefficient * (1 + log (p : ℝ)) ^ 2 := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have hactive : i < stageCount p := by omega
  have hstop : x p (i + 1) ≤ 5000 := by
    simpa only [hi, Nat.succ_eq_add_one] using zz2i p
  have hlast := (Transcripts.last_level_bounds (zz01 hactive) hstop).2
  change Transcripts.logCard ((concreteCatalog p).containers (stageCount p)) ≤ _
  rw [hi]
  exact (cyclicDecoder p i).zz3m (p_pos p) (by norm_num : (1 : ℝ) ≤ 18)
    (zz01 hactive) hlast (zz0t p hactive) (zz2k p i)

theorem zz2e (p : ℕ) [NeZero p] :
    Transcripts.logCard ((range (concreteCatalog p).stages).biUnion (concreteCatalog p).laws) ≤
      log (1 + (stageCount p : ℝ)) + lawExponent p := by
  have hnonneg : 0 ≤ lawExponent p := by unfold lawExponent; positivity
  exact (Transcripts.logCard_biUnion_le _ _ hnonneg
    (fun _ hi => zz15 p (mem_range.mp hi))).trans_eq
    (by rw [card_range])

theorem zz1k {α : Type*} {s : Finset α} {a : ℝ}
    (h : Transcripts.logCard s ≤ a) : (s.card : ℝ) ≤ exp a := by
  have h' := (log_le_iff_le_exp (by positivity : 0 < 1 + (s.card : ℝ))).mp h
  linarith

theorem zz1a (p : ℕ) [NeZero p] :
    (∑ i ∈ range (concreteCatalog p).stages,
      (((concreteCatalog p).containers i).card : ℝ) * ((concreteCatalog p).laws i).card) ≤
      (stageCount p : ℝ) * exp (containerExponent p + lawExponent p) := by
  have hp : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast p_pos p)
  have he : 0 ≤ containerExponent p := by
    have hlog : 0 ≤ log (1 + log (p : ℝ)) := log_nonneg (by linarith)
    unfold containerExponent
    positivity
  calc
    _ ≤ ∑ _ ∈ range (concreteCatalog p).stages, exp (containerExponent p + lawExponent p) := by
      apply sum_le_sum
      intro i hi
      have hL := zz1k (zz15 p (mem_range.mp hi))
      have hC : (((concreteCatalog p).containers i).card : ℝ) ≤ exp (containerExponent p) := by
        cases i with
        | zero => simpa [concreteCatalog] using one_le_exp he
        | succ i =>
          apply zz1k
          apply zz1x p
          have h := mem_range.mp hi
          change i + 1 < stageCount p at h
          omega
      rw [exp_add]
      exact mul_le_mul hC hL (Nat.cast_nonneg _) (exp_pos _).le
    _ = _ := by simp [concreteCatalog, nsmul_eq_mul]

end

end Green39.Assembly

end ConcreteCatalog



section CatalogRates



open Filter Topology Finset Real
open scoped Classical

namespace Green39.Assembly

noncomputable section

theorem half_le_log_two : (1 / 2 : ℝ) ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  linarith

theorem initial_le_log (p : ℕ) [NeZero p] : x p 0 ≤ log (p : ℝ) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hk : (1 : ℝ) ≤ p.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hp
  exact log_le_log (div_pos (Nat.cast_pos.mpr hp) (zero_lt_one.trans_le hk))
    (div_le_self (Nat.cast_nonneg _) hk)

theorem log_stageCount_le (p : ℕ) [NeZero p] :
    log (1 + (stageCount p : ℝ)) ≤ 1 + log (p : ℝ) := by
  have h := stageCount_le p
  have hlog := initial_le_log p
  have hcount := log_le_sub_one_of_pos (show 0 < 1 + (stageCount p : ℝ) by positivity)
  linarith [log_natCast_nonneg p]

theorem zz3l {p : ℕ} (hk : 2 ≤ p.sqrt) :
    1 + log (p : ℝ) ≤ 6 * log (p.sqrt : ℝ) := by
  let k : ℝ := p.sqrt
  have hk' : 2 ≤ k := by
    change (2 : ℝ) ≤ (p.sqrt : ℝ)
    exact_mod_cast hk
  have hp : (p : ℝ) ≤ (k + 1) ^ 2 := by
    change (p : ℝ) ≤ ((p.sqrt : ℝ) + 1) ^ 2
    exact_mod_cast (Nat.lt_succ_sqrt' p).le
  have hp2 : (p : ℝ) ≤ (2 * k) ^ 2 := hp.trans
    (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hp0 : 0 < p := Nat.sqrt_pos.mp (by omega)
  have hlog := log_le_log (Nat.cast_pos.mpr hp0) hp2
  rw [log_pow, log_mul (by norm_num) (by positivity : k ≠ 0)] at hlog
  have hklog : log 2 ≤ log k := log_le_log (by norm_num) hk'
  norm_num at hlog
  change 1 + log (p : ℝ) ≤ 6 * log k
  linarith [half_le_log_two]

theorem log_sqrt_le_initial (p : ℕ) (hk : 0 < p.sqrt) : log (p.sqrt : ℝ) ≤ x p 0 := by
  have hk' : (0 : ℝ) < p.sqrt := Nat.cast_pos.mpr hk
  have hsq : (p.sqrt : ℝ) ^ 2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  apply log_le_log hk'
  apply (le_div_iff₀ hk').mpr
  simpa only [pow_two] using hsq

theorem zz4j :
    ∀ᶠ t : ℝ in atTop, 6 * log t ≤ t ^ (0.005 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.005)).bound
    (show (0 : ℝ) < 1 / 6 by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
  change ‖log t‖ ≤ 1 / 6 * ‖t ^ (0.005 : ℝ)‖ at ht
  rw [Real.norm_of_nonneg (log_nonneg ht1), Real.norm_of_nonneg (by positivity)] at ht
  linarith

theorem zz4f {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * t ^ a ≤ t ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℝ)] with t hC ht
  rw [show b = (b - a) + a by ring, rpow_add ht]
  exact mul_le_mul_of_nonneg_right hC (rpow_nonneg ht.le _)

def lawConstant : ℝ := 7 * 18 * exp 2000 * (4 : ℝ) ^ (11 / 25 : ℝ)

def containerConstant : ℝ := 48 * 18 * exp 3000 * (4 : ℝ) ^ (33 / 50 : ℝ)

theorem lawExponent_le {p : ℕ} (hlog : 1 + log (p : ℝ) ≤ (p.sqrt : ℝ) ^ (0.005 : ℝ)) :
    lawExponent p ≤ lawConstant * (p.sqrt : ℝ) ^ (0.45 : ℝ) := by
  let k : ℝ := p.sqrt
  have hsq := pow_le_pow_left₀ (by linarith [log_natCast_nonneg p] : 0 ≤ 1 + log (p : ℝ)) hlog 2
  have hnonneg : 0 ≤ lawConstant * k ^ (11 / 25 : ℝ) := by unfold lawConstant; positivity
  have hpow : (k ^ (0.005 : ℝ)) ^ (2 : ℕ) = k ^ (0.01 : ℝ) := by
    rw [← rpow_mul_natCast (by positivity), show (0.005 : ℝ) * (2 : ℕ) = 0.01 by norm_num]
  rw [hpow] at hsq
  unfold lawExponent
  rw [mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc]
  change lawConstant * k ^ (11 / 25 : ℝ) * (1 + log (p : ℝ)) ^ 2 ≤ _
  calc
    _ ≤ lawConstant * k ^ (11 / 25 : ℝ) * k ^ (0.01 : ℝ) :=
      mul_le_mul_of_nonneg_left hsq hnonneg
    _ = _ := by
      rw [mul_assoc, ← rpow_add' (by positivity : 0 ≤ k) (by norm_num : (11 / 25 : ℝ) + 0.01 ≠ 0)]
      rw [show (11 / 25 : ℝ) + (0.01 : ℝ) = 0.45 by norm_num]

theorem zz4p {p : ℕ}
    (hlog : 1 + log (p : ℝ) ≤ (p.sqrt : ℝ) ^ (0.005 : ℝ)) :
    containerExponent p ≤ containerConstant * (p.sqrt : ℝ) ^ (0.675 : ℝ) := by
  let k : ℝ := p.sqrt
  have hL : 0 ≤ 1 + log (p : ℝ) := by linarith [log_natCast_nonneg p]
  have ht := log_le_sub_one_of_pos (show 0 < 1 + log (p : ℝ) by linarith [log_natCast_nonneg p])
  have hcube := pow_le_pow_left₀ hL hlog 3
  have hpow : (k ^ (0.005 : ℝ)) ^ (3 : ℕ) = k ^ (0.015 : ℝ) := by
    rw [← rpow_mul_natCast (by positivity), show (0.005 : ℝ) * (3 : ℕ) = 0.015 by norm_num]
  rw [hpow] at hcube
  have hnonneg : 0 ≤ containerConstant * k ^ (33 / 50 : ℝ) := by unfold containerConstant; positivity
  unfold containerExponent
  rw [mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc]
  change containerConstant * k ^ (33 / 50 : ℝ) * (1 + log (p : ℝ)) ^ 2 *
    (1 + log (1 + log (p : ℝ))) ≤ _
  calc
    _ ≤ containerConstant * k ^ (33 / 50 : ℝ) * (1 + log (p : ℝ)) ^ 2 *
        (1 + log (p : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = containerConstant * k ^ (33 / 50 : ℝ) * (1 + log (p : ℝ)) ^ 3 := by ring
    _ ≤ containerConstant * k ^ (33 / 50 : ℝ) * k ^ (0.015 : ℝ) :=
      mul_le_mul_of_nonneg_left hcube hnonneg
    _ = _ := by
      rw [mul_assoc, ← rpow_add' (by positivity : 0 ≤ k) (by norm_num : (33 / 50 : ℝ) + 0.015 ≠ 0)]
      rw [show (33 / 50 : ℝ) + (0.015 : ℝ) = 0.675 by norm_num]

def terminalLogConstant : ℝ := 9 * terminalCoefficient

theorem zz0q : 0 ≤ terminalLogConstant := by
  have hlog : 0 ≤ log (2 * (10000 : ℝ) ^ 2) := log_nonneg (by norm_num)
  unfold terminalLogConstant terminalCoefficient Transcripts.inverseEta
  positivity

variable {ι : Type*} {l : Filter ι}


theorem zz1n (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hm : Tendsto m l atTop) :
    ∀ᶠ i in l,
      let C := concreteCatalog (m i)
      let k := ((m i).sqrt : ℝ)
      Transcripts.logCard (C.containers C.stages) ≤ terminalLogConstant * log (m i : ℝ) ^ (2 : ℝ) ∧
      (((range C.stages).biUnion C.laws).card : ℝ) ≤ exp (k ^ (0.46 : ℝ)) ∧
      (∑ j ∈ range C.stages, ((C.containers j).card : ℝ) * (C.laws j).card) ≤ exp (k ^ (0.70 : ℝ)) := by
  have hkNat : Tendsto (fun i => (m i).sqrt) l atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (hm.eventually_ge_atTop (b * b)).mono fun _ h => Nat.le_sqrt.mpr h
  have hkReal : Tendsto (fun i => ((m i).sqrt : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hkNat
  have hlaw := hkReal.eventually (zz4f (a := 0.45) (b := 0.46) (by norm_num) (1 + lawConstant))
  have hcost := hkReal.eventually
    (zz4f (a := 0.675) (b := 0.70) (by norm_num) (1 + containerConstant + lawConstant))
  have hactive := (tendsto_log_atTop.comp hkReal).eventually_gt_atTop 5000
  filter_upwards [hkNat.eventually_ge_atTop 2, hkReal.eventually zz4j, hlaw, hcost,
    hactive] with i hk hs hlaw hcost ha
  dsimp only
  let p := m i
  let k : ℝ := p.sqrt
  have hkP : 2 ≤ p.sqrt := hk
  have hk1 : 1 ≤ k := by
    change (1 : ℝ) ≤ (p.sqrt : ℝ)
    exact_mod_cast (show 1 ≤ p.sqrt from (by decide : 1 ≤ 2).trans hkP)
  have hL : 1 + log (p : ℝ) ≤ k ^ (0.005 : ℝ) := (zz3l hk).trans hs
  have hcount := (log_stageCount_le p).trans hL
  have hlaw' := lawExponent_le hL
  have hcost' := zz4p hL
  have hsmallLaw : k ^ (0.005 : ℝ) ≤ k ^ (0.45 : ℝ) :=
    rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hlawCost : k ^ (0.45 : ℝ) ≤ k ^ (0.675 : ℝ) :=
    rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hpos := stageCount_pos (ha.trans_le (log_sqrt_le_initial p ((by decide : 0 < 2).trans_le hkP)))
  refine ⟨?_, ?_, ?_⟩
  · have hplog : (1 / 2 : ℝ) ≤ log (p : ℝ) := half_le_log_two.trans
      (log_le_log (by norm_num) (by exact_mod_cast hk.trans (Nat.sqrt_le_self p)))
    have hcoeff : 0 ≤ terminalCoefficient := by
      have h := zz0q
      unfold terminalLogConstant at h
      linarith
    apply (zz2b p hpos).trans
    rw [rpow_two, terminalLogConstant]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + log (p : ℝ))
      (show 1 + log (p : ℝ) ≤ 3 * log (p : ℝ) by linarith) 2
    have hscaled := mul_le_mul_of_nonneg_left hsq hcoeff
    calc
      _ ≤ terminalCoefficient * (3 * log (p : ℝ)) ^ 2 := hscaled
      _ = _ := by ring
  · have hlogCount := zz2e p
    have hbound : log (1 + (stageCount p : ℝ)) + lawExponent p ≤ k ^ (0.46 : ℝ) := by
      apply (add_le_add (hcount.trans hsmallLaw) hlaw').trans
      rw [← one_add_mul]
      exact hlaw
    have hh := (log_le_iff_le_exp (by positivity)).mp (hlogCount.trans hbound)
    linarith
  · apply (zz1a p).trans
    have hlawBig : lawExponent p ≤ lawConstant * k ^ (0.675 : ℝ) :=
      hlaw'.trans (mul_le_mul_of_nonneg_left hlawCost (by unfold lawConstant; positivity))
    have hbound : log (1 + (stageCount p : ℝ)) + (containerExponent p + lawExponent p) ≤
        k ^ (0.70 : ℝ) := by
      apply (add_le_add ((hcount.trans hsmallLaw).trans hlawCost) (add_le_add hcost' hlawBig)).trans
      calc
        _ = (1 + containerConstant + lawConstant) * k ^ (0.675 : ℝ) := by
          change k ^ (0.675 : ℝ) + (containerConstant * k ^ (0.675 : ℝ) +
            lawConstant * k ^ (0.675 : ℝ)) = _
          ring
        _ ≤ _ := hcost
    calc
      _ ≤ (1 + (stageCount p : ℝ)) * exp (containerExponent p + lawExponent p) := by gcongr; linarith
      _ = exp (log (1 + (stageCount p : ℝ)) + (containerExponent p + lawExponent p)) := by
        rw [exp_add (log (1 + (stageCount p : ℝ))) (containerExponent p + lawExponent p),
          exp_log (by positivity)]
      _ ≤ _ := exp_le_exp.mpr hbound

end

end Green39.Assembly

end CatalogRates



section SmoothRate

open Filter Asymptotics
open scoped Topology

namespace Green39.Smooth
noncomputable section


def paperRate (N p k : ℝ) := N*(2*Real.exp (-k/320000000000000000) +
    p*Real.exp (10^24 - (10^24/2)*Real.sqrt k) +
    p*Real.exp (-(9:ℝ)/10000*Real.sqrt k))

theorem paperRate_le {N p k : ℝ} (hN : 0 ≤ N) (hp : 1 ≤ p)
    (hk : 10^16 ≤ Real.sqrt k) (hcost : N*p ≤ Real.exp (Real.sqrt k/10000)) :
    paperRate N p k ≤ 4*Real.exp (-(8:ℝ)/10000*Real.sqrt k) := by
  let r := Real.sqrt k
  have hr : (10:ℝ)^16 ≤ r := hk
  have hk0 : 0 ≤ k := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at hk
    norm_num at hk
  have hr2 : r^2 = k := Real.sq_sqrt hk0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg k
  have h₁ : -k/320000000000000000 ≤ -(9:ℝ)/10000*r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hr0]
  have h₂ : (10:ℝ)^24 - (10^24/2)*r ≤ -(9:ℝ)/10000*r := by linarith
  let e := Real.exp (-(9:ℝ)/10000*r)
  have he : 0 ≤ e := Real.exp_nonneg _
  calc
    paperRate N p k ≤ N*(2*e + p*e + p*e) := by
      unfold paperRate
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) (zero_le_one.trans hp))) le_rfl) hN
    _ ≤ 4*(N*p)*e := by
      have hpe := mul_le_mul_of_nonneg_right hp he
      nlinarith [mul_nonneg hN (sub_nonneg.mpr hpe)]
    _ ≤ 4*Real.exp (r/10000)*e := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring


end
end Green39.Smooth

end SmoothRate



section EquationFour

open Filter Asymptotics
open scoped BigOperators Classical Topology
open Green39.Concentration

namespace Green39.Smooth
noncomputable section


def eqFourFailure {p : ℕ} [NeZero p] {ι : Type*} (I : Finset ι) (μ : ι → ZMod p → ℝ) :=
  let k := p.sqrt
  let a := k/2
  splitProb Finset.univ a (k-a) (fun A B ↦ ∃ i ∈ I,
    (k:ℝ)/100000000 < l1 (μ i) (k-a) B ∨ ∃ v, (1:ℝ)/1000 <
      ∑ z ∈ B, excess (μ i) A ((51:ℝ)/(100*k)) v z)

theorem eqFourFailure_le {p : ℕ} [NeZero p] {ι : Type*} (I : Finset ι) (μ : ι → ZMod p → ℝ)
    (hp : 4 ≤ p) (hn : ∀ i ∈ I, ∀ x, 0 ≤ μ i x) (hm : ∀ i ∈ I, ∑ x, μ i x = 1)
    (hc : ∀ i ∈ I, ∀ x, μ i x ≤ 2/(10^24*(p.sqrt:ℝ))) :
    eqFourFailure I μ ≤ paperRate I.card p p.sqrt := by
  have hk : 2 ≤ p.sqrt := Nat.le_sqrt.mpr hp
  have hh : p ≤ 2*p.sqrt^2 := by
    have h := Nat.sqrt_le_add p
    nlinarith [Nat.mul_le_mul_right p.sqrt hk]
  have h := paper_equation_four I μ (k := p.sqrt) (a := p.sqrt/2) (b := p.sqrt-p.sqrt/2)
    hk (by omega) (by omega) (by omega) (by omega) (by rw [ZMod.card]; exact Nat.sqrt_le' p)
    (by rwa [ZMod.card]) hn hm hc
  simpa only [eqFourFailure, paperRate, ZMod.card] using h



end
end Green39.Smooth

end EquationFour



section CatalogLaw

open scoped BigOperators Classical Pointwise
open Finset Filter Real
open Green39.Assembly Green39.Split OnePercent.Fourier

namespace Green39.Smooth
noncomputable section

theorem ordered_eq_split {α : Type*} [DecidableEq α] (s : Finset α) (a b : ℕ)
    (E : Finset α → Finset α → Prop) :
    probability (orderedPairs s a b) (fun q ↦ E q.1 q.2) = splitProb s a b E := by
  rw [zz0y]
  unfold splitProb splitMean
  simp_rw [sm_event]
  rfl

theorem typical_failure_le {p : ℕ} [NeZero p] (hp : 4 ≤ p) (μ : Law p)
    (hn : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1) (hc : ∀ x, μ x ≤ 2/(10^24*(p.sqrt:ℝ))) :
    probability (orderedPairs (univ : Points p) (half p.sqrt) (rest p.sqrt))
      (fun q ↦ ¬typical μ q) ≤ paperRate 1 p p.sqrt := by
  let k := p.sqrt
  let c := (51:ℝ)/(100*k)
  let E (A B : Points p) := (k:ℝ)/100000000 < l1 μ (rest k) B ∨
    ∃ v, (1:ℝ)/1000 < ∑ z ∈ B, excess μ A c v z
  have h := eqFourFailure_le ({μ} : Finset (Law p)) id hp
    (by simpa using hn) (by simpa using hm) (by simpa using hc)
  have he : probability (orderedPairs (univ:Points p) (half k) (rest k))
      (fun q ↦ E q.1 q.2) ≤ paperRate 1 p k := by
    rw [ordered_eq_split]
    simpa [eqFourFailure,E,k,c,half,rest] using h
  refine (zz0b ?_).trans he
  intro q hq hbad
  have h2 := (mem_orderedPairs.mp hq).2.2.2.1
  by_contra hnot
  change ¬ (_ ∨ _) at hnot
  push Not at hnot
  apply hbad
  have hconv (u : ZMod p) : convolution (indicator q.2) μ u = conv μ q.2 u :=
    zz08 _ _ _
  have hsm (z : ZMod p) : smoothed q.1 μ z = conv (fun t ↦ μ (-t)) q.1 z := by
    simp only [zz3g,zz08,conv]
  constructor
  · rw [show (0.00000001:ℝ)*(p.sqrt:ℝ) = k/100000000 by dsimp [k]; ring]
    simpa only [hconv,h2,l1,ZMod.card] using hnot.1
  · intro v
    simpa only [excess,← hsm,show c = 0.51/(p.sqrt:ℝ) by dsimp [c,k]; ring,
      show (1:ℝ)/1000 = 0.001 by norm_num] using hnot.2 v

abbrev Primes := {p : ℕ // p.Prime}
local instance (p : Primes) : NeZero p.val := ⟨p.property.ne_zero⟩



theorem hsmooth_of_rate (C : (p : {n : ℕ // n.Prime}) → Catalog p.val)
    (hstage : ∀ᶠ p in atTop, StageSpec (C p))
    (hr : ∀ᶠ p : ℕ in atTop, paperRate 1 p p.sqrt ≤ exp (-((p.sqrt:ℝ)^(0.48:ℝ)))) :
    ∀ᶠ p in atTop, ∀ μ ∈ (range (C p).stages).biUnion (C p).laws,
      probability (orderedPairs (univ : Points p.val) (half p.val.sqrt) (rest p.val.sqrt))
        (fun q ↦ ¬typical μ q) ≤ exp (-((p.val.sqrt:ℝ)^(0.48:ℝ))) := by
  have hpr : Tendsto (fun p : {n : ℕ // n.Prime} ↦ p.val) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨n,hn,hp⟩ := Nat.exists_infinite_primes b
    exact (eventually_ge_atTop (⟨n,hp⟩ : {n : ℕ // n.Prime})).mono fun _ h ↦ hn.trans h
  filter_upwards [hstage, hpr.eventually_ge_atTop 4, hpr.eventually hr] with p hs h4 hrate μ hμ
  obtain ⟨i,hi,hiμ⟩ := mem_biUnion.mp hμ
  obtain ⟨hn,hm,hc⟩ := hs.capped i (mem_range.mp hi) μ hiμ
  exact (typical_failure_le h4 μ hn hm hc).trans hrate

end
end Green39.Smooth

end CatalogLaw



section SingletonRate

open Filter Real
namespace Green39.Smooth

theorem zz4y : ∀ᶠ p : ℕ in atTop,
    paperRate 1 p p.sqrt ≤ exp (-((p.sqrt : ℝ)^(0.48:ℝ))) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.mpr fun k => (eventually_ge_atTop (k^2)).mono ?_
    exact fun _ hp => Nat.le_sqrt'.mpr hp
  have hk : Tendsto (fun p : ℕ => (p.sqrt : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have hr := Real.tendsto_sqrt_atTop.comp hk
  have hl := hk.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/30000))
  have hm := hk.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2-0.48)).eventually_ge_atTop 2500)
  filter_upwards [hs.eventually_ge_atTop 4, hr.eventually_ge_atTop ((10:ℝ)^16), hl, hm] with p h4 hbig hlog hmargin
  let k : ℝ := p.sqrt
  have hk4 : 4 ≤ k := by dsimp [k]; exact_mod_cast h4
  have hk0 : 0 < k := by linarith
  have hp1 : 1 ≤ p := by have := Nat.sqrt_le_self p; omega
  have hp3 : p ≤ p.sqrt^3 := by
    have h := Nat.lt_succ_sqrt' p
    have hm₁ := Nat.mul_le_mul_left p.sqrt h4
    have hm₂ := Nat.mul_le_mul_left (p.sqrt^2) h4
    rw [Nat.succ_eq_add_one] at h
    nlinarith
  have hcost : (p:ℝ) ≤ exp (sqrt k/10000) := by
    change ‖log k‖ ≤ (1/30000:ℝ)*‖k^(1/2:ℝ)‖ at hlog
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg _),
      Real.norm_of_nonneg (log_nonneg (by linarith))] at hlog
    rw [← Real.exp_log (show 0 < (p:ℝ) by exact_mod_cast (show 0 < p by omega))]
    apply Real.exp_le_exp.mpr
    have hl' := Real.log_le_log (by exact_mod_cast (show 0 < p by omega) : (0:ℝ)<p)
      (show (p:ℝ) ≤ k^(3:ℕ) by dsimp [k]; exact_mod_cast hp3)
    rw [log_pow] at hl'
    norm_num at hl'
    linarith only [hl', hlog]
  have h := paperRate_le (N:=1) (p:=(p:ℝ)) (k:=k) (by norm_num) (by exact_mod_cast hp1) hbig (by simpa using hcost)
  have hz : (2500:ℝ)*k^(0.48:ℝ) ≤ sqrt k := by
    rw [sqrt_eq_rpow, show (1/2:ℝ) = (1/2-0.48)+0.48 by norm_num, rpow_add hk0]
    exact mul_le_mul_of_nonneg_right hmargin (rpow_nonneg hk0.le _)
  have hlog4 : log (4:ℝ) ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))]
  change (10:ℝ)^16 ≤ sqrt k at hbig
  apply h.trans
  conv_lhs => lhs; rw [← Real.exp_log (by norm_num : 0 < (4:ℝ))]
  rw [← exp_add]
  apply exp_le_exp.mpr
  linarith

end Green39.Smooth

end SingletonRate



section CatalogEndpoint

open Finset Filter Real
open scoped Classical
open Green39.Assembly Green39.Split

namespace Green39.Smooth
noncomputable section

local instance (p : {n : ℕ // n.Prime}) : NeZero p.val := ⟨p.property.ne_zero⟩



theorem hsmooth (C : (p : {n : ℕ // n.Prime}) → Catalog p.val)
    (hstage : ∀ᶠ p in atTop, StageSpec (C p)) :
    ∀ᶠ p in atTop, ∀ μ ∈ (range (C p).stages).biUnion (C p).laws,
      probability (orderedPairs (univ : Points p.val) (half p.val.sqrt) (rest p.val.sqrt))
        (fun q ↦ ¬typical μ q) ≤ exp (-((p.val.sqrt:ℝ)^(0.48:ℝ))) :=
  hsmooth_of_rate C hstage zz4y

end
end Green39.Smooth

end CatalogEndpoint



section Green39Result

open Filter Topology Finset Real
open scoped Classical

namespace Green39.OnePercentResult
open Green39.Assembly

local instance (p : Prime) : NeZero p.val := ⟨p.property.ne_zero⟩



theorem zz41 : Tendsto sliceCover atTop (𝓝 0) := by
  let C : (p : Prime) → Catalog p.val := fun p => concreteCatalog p.val
  have hstage : ∀ᶠ p in atTop, StageSpec (C p) :=
    Eventually.of_forall fun p => zz4r p.val
  have h := zz1n (fun p : Prime => p.val) prime_cofinal
  exact zz1b C zz0q hstage
    (h.mono fun _ hx => hx.1) (h.mono fun _ hx => hx.2.1)
    (h.mono fun _ hx => hx.2.2) (Green39.Smooth.hsmooth C hstage)


theorem disproof : ¬ (Green39.Variant101) :=
  exact_negation zz41

end Green39.OnePercentResult

end Green39Result



theorem OMA.disproof : ¬ (Green39.Variant101) :=
  Green39.OnePercentResult.disproof

