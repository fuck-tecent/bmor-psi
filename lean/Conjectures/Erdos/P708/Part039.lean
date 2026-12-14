import Conjectures.Erdos.P708.Part038

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

private noncomputable abbrev windowHarmonic := harmonic

-- SlimEuler.lean
section
namespace Erdos708.Slim
set_option maxHeartbeats 1400000 in
private theorem squeeze (a b : ℝ) (h : ∀ n : ℕ, 1000 ≤ n → a ≤ b + 1/(n:ℝ)) :
    a ≤ b := by
  by_contra! hlt
  have hd : 0 < a-b := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(a-b))
  let n := max 1000 m
  have hn : 1000 ≤ n := le_max_left _ _
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast (le_max_right 1000 m)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc := (div_lt_iff₀ hd).mp (hm.trans_le hm')
  rw [mul_comm] at hc
  have hi := (div_lt_iff₀ hn').mpr hc
  linarith only [hi,h n hn]
set_option maxHeartbeats 1400000 in
theorem euler_bracket {L : ℝ → ℝ} {H : ℕ → ℝ} {γ : ℝ}
    (hs : ∀ n : ℕ, H (n+1) = H n + 1/(n+1:ℝ))
    (hc : ∀ n : ℕ, 1000 ≤ n → γ ≤ H n - L n ∧ H n - L n ≤ γ+1/(n:ℝ))
    (hlog : ∀ x : ℝ, 1 ≤ x →
      let z := 1/(2*x+1)
      2*z ≤ L (x+1)-L x ∧ L (x+1)-L x ≤ 2*z+2*z^3/3+2*z^5/(1-z^2)) :
    H 1000 - L 1000 - 1/2000 + 1/16000000 ≤ γ ∧
      γ ≤ H 1000 - L 1000 - 1/2000 + 1/8000000 := by
  let q (c : ℝ) (n : ℕ) := H n - L n - 1/(2*(n:ℝ)) + 1/(c*(n:ℝ)^2)
  have hm : ∀ n : ℕ, 1000 ≤ n →
      q 16 1000 ≤ q 16 n ∧ q 8 n ≤ q 8 1000 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n hn ih =>
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have he := correction_step hn' (hlog _ hn').1 (hlog _ hn').2
      refine ⟨ih.1.trans ?_, le_trans ?_ ih.2⟩
      · unfold q
        rw [hs, Nat.cast_succ]
        linarith only [he.1]
      · unfold q
        rw [hs, Nat.cast_succ]
        linarith only [he.2]
  suffices hq : q 16 1000 ≤ γ ∧ γ ≤ q 8 1000 by
    unfold q at hq
    norm_num at hq ⊢
    exact hq
  constructor
  · apply squeeze
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hh : 1/(16*(n:ℝ)^2) ≤ 1/(2*(n:ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [hn']
    apply (hm n hn).1.trans
    unfold q
    linarith only [(hc n hn).2,hh]
  · apply squeeze
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hh : 1/(2*(n:ℝ)) ≤ 1/(n:ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [hn']
    have hp : 0 ≤ 1/(8*(n:ℝ)^2) := by positivity
    apply le_trans _ (add_le_add_left (hm n hn).2 (1/(n:ℝ)))
    unfold q
    linarith only [(hc n hn).1,hh,hp]
end Erdos708.Slim
end

-- FloorBracket.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
namespace Block
open Erdos708.Slim Real
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 100000 in
theorem euler_range : 57721564/100000000 ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ 57721571/100000000 := by
  have he (n : ℕ) : Hn n = (windowHarmonic n:ℝ) := by
    have he := harmonic_cast (n:ℝ)
    unfold harmonic rows at he
    rw [Nat.floor_natCast] at he
    exact he
  have b := Slim.euler_bracket (H:=Hn)
      (L:=Real.log) (γ:=Real.eulerMascheroniConstant) (by
        intro n
        rw [he,he,windowHarmonic,harmonic_succ]
        push_cast
        ring) (by
          intro n hn
          rw [he]
          have hp : 0 < n := by omega
          have hpos : (0:ℝ) < n := by exact_mod_cast hp
          have h1 := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
          rw [eulerMascheroniSeq',ite_eq_right hp.ne'] at h1
          refine ⟨h1.le,?_⟩
          have h2 := eulerMascheroniSeq_lt_eulerMascheroniConstant n
          unfold eulerMascheroniSeq at h2
          have h3 := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
          rw [Real.log_div (by positivity) hpos.ne',
            show ((n:ℝ)+1)/n-1=1/(n:ℝ) by field_simp;ring] at h3
          linarith only [h2,h3]
        ) Slim.actual_local
  have h₁ : 74854708605400000 ≤ hb 1000 ∧ hb 1000 ≤ 74854708605600000 := by decide +kernel
  have h₂ : 69077552789700000 ≤ lval 1000 1 ∧ hval 1000 1 ≤ 69077552790000000 := by decide +kernel
  have h₃ := hb_bounds 1000
  have h₄ := ln_bounds actual_series (a:=1000) (b:=1) (by decide) (by decide)
  have hl : (74854708605400000:ℝ) ≤ hb 1000 := by exact_mod_cast h₁.1
  have hr : (hb 1000:ℝ) ≤ 74854708605600000 := by exact_mod_cast h₁.2
  have hm : (69077552789700000:ℝ) ≤ lval 1000 1 := by exact_mod_cast h₂.1
  have hn : (hval 1000 1:ℝ) ≤ 69077552790000000 := by exact_mod_cast h₂.2
  simp only [S,Nat.cast_ofNat,Nat.cast_one,div_one] at h₃ h₄
  constructor <;> linarith only [b,h₃,h₄,hl,hr,hm,hn]
end Block
end
end Erdos708.FloorKernels
end

-- FloorSingle.lean
section
namespace Erdos708.FloorKernels.Block
open Finset
noncomputable section
set_option maxHeartbeats 900000 in
theorem tri_delta {t u : ℝ} (ht : 300 < t) (hu : 0 < u) :
    0 ≤ 1/2 - (1/(2*u)*t - triK u t) ∧
    1/2 - (1/(2*u)*t - triK u t) ≤ u/2400 := by
  have ht' : 0 < t := by linarith
  have hh : 0 < t/u := by positivity
  let f := t/u - floorK u t
  have h1 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le hh.le)
  have h2 : 0 ≤ 1-f := by
    have hc : t/u < floorK u t + 1 := Nat.lt_floor_add_one _
    unfold f
    linarith
  have he : 1/2 - (1/(2*u)*t - triK u t) = f*(1-f)*u/(2*t) := by
    unfold triK f
    field_simp
    ring
  rw [he]
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg h1 h2) hu.le) (by positivity),?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2*t)).mpr
  have hf : f*(1-f) ≤ 1/4 := by nlinarith [sq_nonneg (f-1/2)]
  nlinarith only [mul_le_mul_of_nonneg_right hf hu.le, mul_lt_mul_of_pos_right ht hu]
set_option maxHeartbeats 900000 in
theorem floor_delta {t u : ℝ} (ht : 300 < t) (hu : 0 < u) :
    0 ≤ 1/u*t - floorK u t ∧ 1/u*t - floorK u t ≤ 1 := by
  have ht' : 0 < t := by linarith
  rw [show 1/u*t = t/u by ring]
  have hx : t/u < floorK u t+1 := Nat.lt_floor_add_one _
  exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),by linarith⟩
set_option maxHeartbeats 900000 in
theorem single_tail (s : ℤ) {r : Row} (hr : 2 ≤ r.denom) {t : ℝ} (ht : 300 < t) :
    (s:ℝ) * (wt r * slope r.triangle (k r)*t - wt r * atom r.triangle (k r) t)
      ≤ atomTail s r := by
  have hu : 0 < k r := by
    have : 0 < r.denom := by omega
    unfold k
    positivity
  by_cases hb : r.triangle = true
  · simp only [slope,atom,atomTail,hb,↓reduceIte]
    obtain ⟨h1,h2⟩ := tri_delta ht hu
    have hh := mul_le_mul (le_max_right 0 (-(s:ℝ)*wt r)) h2 h1 (le_max_left _ _)
    linarith only [hh]
  simp only [slope,atom,atomTail,hb,Bool.false_eq_true,↓reduceIte]
  obtain ⟨h1,h2⟩ := floor_delta ht hu
  have hh := mul_le_mul (le_max_right 0 ((s:ℝ)*wt r)) h2 h1 (le_max_left _ _)
  linarith only [hh]
end
end Erdos708.FloorKernels.Block
end

-- FloorTailAtoms.lean
section
namespace Erdos708.FloorKernels.Block
open Finset
noncomputable section
set_option maxHeartbeats 900000 in
theorem sum_tail {D : List Row} (hd : good D) (s : ℤ) {t : ℝ} (ht : 300 < t) :
    (s:ℝ)*(sl D*t - value D t) ≤ tail D s := by
  induction D with
  | nil => simp [sl,value,tail]
  | cons r D ih =>
    have h1 := single_tail s (hd r (by simp)) ht
    have h2 := ih fun x hx ↦ hd x (List.mem_cons_of_mem _ hx)
    simp only [sl,value,tail,List.map_cons,List.sum_cons] at h2 ⊢
    linarith only [h1,h2]
set_option maxHeartbeats 900000 in
theorem atom_tail : TailBound := by
  intro D hd s hs r R f hf hsl t ht
  have hh := sum_tail hd s ht
  have he : 0 ≤ t - floorK 1 t ∧ t - floorK 1 t ≤ 1 := by
    simpa using floor_delta ht (by norm_num : (0:ℝ) < 1)
  have hm : (s:ℝ)*(r-sl D)*(t-floorK 1 t) ≤ 1/4000000 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_mul,abs_of_nonneg he.1]
    have hc := mul_le_mul hs hsl (abs_nonneg _) zero_le_one
    simpa using mul_le_mul hc he.2 he.1 (by norm_num)
  linarith only [hh,hm,hf t ht]
end
end Erdos708.FloorKernels.Block
end

-- FloorComplete.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
namespace Block
open Erdos708.Slim
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Eplus_cert : SignedCert Real.log id (1) 1 (0.11-Real.eulerMascheroniConstant) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series eplus_good Eplus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (1:ℝ) = (↑(1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail eplus_good (by norm_num) (by norm_num)
    (Epos) (R:=0) ?_ ?_ ?_ ?_
  · intro t ht
    norm_num
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Eminus_cert : SignedCert Real.log id (-1) 1 (-(-0.11-Real.eulerMascheroniConstant)) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series eminus_good Eminus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (-1:ℝ) = (↑(-1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail eminus_good (by norm_num) (by norm_num)
    (Eneg) (R:=0) ?_ ?_ ?_ ?_
  · intro t ht
    norm_num
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Fplus_cert : SignedCert Real.log (second Real.log) (1) Real.eulerMascheroniConstant (-0.231-28/250000) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series fplus_good Fplus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (1:ℝ) = (↑(1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail fplus_good (by norm_num) (by norm_num)
    (Fpos actual_series real_log_laws) (R:=58/100) ?_ ?_ ?_ ?_
  · intro t ht
    have hy := abs_le.mp (harmonic_remainder ht)
    norm_num [second]
    linarith only [hy]
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Fminus_cert : SignedCert Real.log (second Real.log) (-1) Real.eulerMascheroniConstant (-(-0.292+28/250000)) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series fminus_good Fminus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (-1:ℝ) = (↑(-1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail fminus_good (by norm_num) (by norm_num)
    (Fneg actual_series real_log_laws) (R:=58/100) ?_ ?_ ?_ ?_
  · intro t ht
    have hy := abs_le.mp (harmonic_remainder ht)
    norm_num [second]
    linarith only [hy]
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Pplus_cert : SignedCert Real.log (fun _ => 1) (1) 0 (1.081) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series pplus_good Pplus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (1:ℝ) = (↑(1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail pplus_good (by norm_num) (by norm_num)
    (Ppos) (R:=1) ?_ ?_ ?_ ?_
  · intro t ht
    norm_num
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Pminus_cert : SignedCert Real.log (fun _ => 1) (-1) 0 (-0.916) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series pminus_good Pminus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (-1:ℝ) = (↑(-1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail pminus_good (by norm_num) (by norm_num)
    (Pneg) (R:=-1) ?_ ?_ ?_ ?_
  · intro t ht
    norm_num
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]
end Block
open Block
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem complete_floor : FloorCertificate Real.log Real.eulerMascheroniConstant where
  first := ⟨Eplus_cert,Eminus_cert⟩
  harmonic := ⟨Fplus_cert,Fminus_cert⟩
  count := ⟨Pplus_cert,Pminus_cert⟩
end
end Erdos708.FloorKernels
end
