import Mathlib
import Conjectures.Erdos.SmoothTriplesPhaseMaskedCenteredSmoothShortSums.Fourier.PrincipalSmoothShortMeanPositivePart
import Conjectures.Erdos.SmoothTriplesPhaseMaskedCenteredSmoothShortSums.Fourier.NonprincipalSmoothShortMeanPrimeBand
import Conjectures.Erdos.SmoothTriplesShortMinorArcsTwoLengths

noncomputable section
namespace PrefixFourier
open Finset MeasureTheory Filter Real

def phase (t : ℝ) : ℂ := Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)

lemma phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

def label (X : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ Nat.smoothNumbers (⌊√X⌋₊ + 1) then 1 else 0

def s : ℝ := 1 - log 2

lemma s_range : 0 ≤ s ∧ s ≤ 1 := by
  unfold s
  constructor <;> linarith [log_two_lt_d9, log_pos (show (1:ℝ) < 2 by norm_num)]

def w (X : ℝ) (n : ℕ) : ℂ := ((label X n - s : ℝ) : ℂ)

lemma label_mul (X : ℝ) (a b : ℕ) : label X (a*b) = label X a * label X b := by
  classical
  have h : a*b ∈ Nat.smoothNumbers (⌊√X⌋₊ + 1) ↔
      a ∈ Nat.smoothNumbers (⌊√X⌋₊ + 1) ∧ b ∈ Nat.smoothNumbers (⌊√X⌋₊ + 1) :=
    ⟨fun t => ⟨Nat.mem_smoothNumbers_of_dvd t (dvd_mul_right _ _),
      Nat.mem_smoothNumbers_of_dvd t (dvd_mul_left _ _)⟩,
      fun t => Nat.mul_mem_smoothNumbers t.1 t.2⟩
  unfold label
  rw [if_congr h rfl rfl]
  split_ifs <;> simp_all

lemma label_one {X : ℝ} {a : ℕ} (ha : 0 < a) (h : (a:ℝ) ≤ √X) : label X a = 1 := by
  exact ite_eq_left (Nat.mem_smoothNumbers_of_lt ha (Nat.lt_succ_of_le (Nat.le_floor h)))

lemma w_le (X : ℝ) (n : ℕ) : ‖w X n‖ ≤ 1 := by
  unfold w label
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  split <;> constructor <;> linarith [s_range.1, s_range.2]

def win (g : ℕ → ℂ) (K v : ℕ) := ∑ n ∈ Ioc v (v+K), g n

def mass (g : ℕ → ℂ) (K N : ℕ) := ∑ v ∈ range N, ‖win g K v‖

lemma win_le {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (K v : ℕ) : ‖win g K v‖ ≤ K := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ => hg n)).trans ?_)
  simp

lemma win_shift (g : ℕ → ℂ) (K v : ℕ) :
    win g K v = ∑ m ∈ Icc 1 K, g (v + m) := by
  unfold win
  symm
  refine sum_bij' (fun m _ => v+m) (fun n _ => n-v) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_Icc, mem_Ioc] <;> intros
  · omega
  · omega
  · omega
  · omega
  · trivial

lemma integral_steps (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∫ t in (a:ℝ)..(b:ℝ), g ⌊t⌋₊) = ∑ v ∈ Ico a b, g v := by
  have he (v : ℕ) : (fun t : ℝ => g ⌊t⌋₊) =ᵐ[volume.restrict
      (Set.uIoc (v:ℝ) ((v+1:ℕ):ℝ))] (fun _ => g v) := by
    push_cast
    rw [Set.uIoc_of_le (by linarith)]
    have hn : ∀ᵐ t : ℝ ∂volume, t ≠ (v:ℝ) + 1 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae hn, ae_restrict_mem measurableSet_Ioc] with t ht hm
    rw [(Nat.floor_eq_iff (by linarith [hm.1, Nat.cast_nonneg (α := ℝ) v])).mpr
      (show (v:ℝ) ≤ t ∧ t < v+1 from ⟨hm.1.le, lt_of_le_of_ne hm.2 ht⟩)]
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun v : ℕ => (v:ℝ))
    hab (fun v _ => intervalIntegrable_const.congr_ae (he v).symm)]
  refine sum_congr rfl fun v _ => ?_
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp (he v)),
    intervalIntegral.integral_const]
  simp

lemma win_integral (g : ℕ → ℂ) (K a b : ℕ) (hab : a ≤ b) :
    (∫ t in (a:ℝ)..(b:ℝ), ‖∑ n ∈ Ioc ⌊t⌋₊ ⌊t+(K:ℝ)⌋₊, g n‖) =
    ∑ v ∈ Ico a b, ‖win g K v‖ := by
  rw [← integral_steps (fun v => ‖win g K v‖) a b hab]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by exact_mod_cast hab : (a:ℝ) ≤ b)] at ht
  dsimp only
  rw [Nat.floor_add_natCast ((Nat.cast_nonneg a).trans ht.1)]
  rfl


def ChrBound (X C : ℝ) : Prop :=
  ∀ Z H : ℝ, 0 < Z → |log (Z/X)| ≤ (log X) ^ (1/3 : ℝ) →
    100 ≤ H → log H ≤ (log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ log H →
    ∀ χ : DirichletCharacter ℂ q,
    (∫ t in Z..2*Z, ‖∑ n ∈ Ioc ⌊t⌋₊ ⌊t+H⌋₊, w X n * χ (n : ZMod q)‖) ≤
      C * Z * H * (log H) ^ (-4/5 : ℝ)

lemma chars (hp : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let a : ℕ → ℝ := fun n => if Nat.Coprime n q then f n - s else 0
    (∫ t in Z..2*Z, |∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n|) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ))) (hu : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let a : ℕ → ℂ := fun n => ((f n - s : ℝ) : ℂ) * χ (n : ZMod q)
    (∫ t in Z..2*Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n‖) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ChrBound X C := by
  classical
  obtain ⟨A,hA,ha⟩ := hp
  obtain ⟨B,hB,hb⟩ := hu
  refine ⟨A+B, by positivity, ?_⟩
  filter_upwards [ha,hb] with X h₁ h₂
  intro Z H hz hZ hh hH q hq hQ χ
  have hpos : 0 < H := by linarith
  have hl := log_pos (show 1 < H by linarith)
  by_cases hc : χ = 1
  · subst χ
    let a (n : ℕ) := if Nat.Coprime n q then label X n - s else 0
    have he (n : ℕ) : w X n * (1 : DirichletCharacter ℂ q) (n : ZMod q) = (a n : ℂ) := by
      unfold a w
      split
      next h => rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h), mul_one]
      next h => rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
                simp
    simp_rw [he, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    refine (h₁ Z H hz hZ hh hH q hq hQ).trans ?_
    gcongr
    linarith
  · refine (h₂ Z H hz hZ hh hH q hq hQ χ hc).trans ?_
    gcongr
    linarith

def subwin (g : ℕ → ℂ) (d K v : ℕ) :=
  ∑ n ∈ Ioc (v/d) ((v+K)/d), g n

lemma sub_integral (g : ℕ → ℂ) (d K a : ℕ) (hd : 0 < d) :
    (∑ v ∈ Ico a (2*a), ‖subwin g d K v‖) =
    (d:ℝ) * ∫ t in ((a:ℝ)/d)..2*((a:ℝ)/d),
      ‖∑ n ∈ Ioc ⌊t⌋₊ ⌊t+(K:ℝ)/d⌋₊, g n‖ := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [← integral_steps (fun v => ‖subwin g d K v‖) a _ (by omega)]
  have ha : ((2*a:ℕ):ℝ)/d = 2*((a:ℝ)/d) := by push_cast; ring
  rw [← ha, ← smul_eq_mul (d:ℝ), ← intervalIntegral.integral_comp_div
    (fun t => ‖∑ n ∈ Ioc ⌊t⌋₊ ⌊t+(K:ℝ)/d⌋₊, g n‖) hd']
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) a] :
    (a:ℝ) ≤ ((2*a:ℕ):ℝ))] at ht
  dsimp only
  rw [← add_div, Nat.floor_div_natCast, Nat.floor_div_natCast,
    Nat.floor_add_natCast ((Nat.cast_nonneg a).trans ht.1)]
  rfl

lemma unit_bound {r : ℕ} [NeZero r] (b : ℕ) (hb : Nat.Coprime b r)
    (g : ℕ → ℂ) (d K a : ℕ) (B : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ r,
      (∑ v ∈ Ico a (2*a), ‖subwin (fun n => g n * χ (n:ZMod r)) d K v‖) ≤ B) :
    (∑ v ∈ Ico a (2*a), ‖subwin (fun n => if b ≡ n [MOD r] then g n else 0) d K v‖) ≤ B := by
  classical
  have hr : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  apply le_of_mul_le_mul_left _ hr
  rw [mul_sum]
  calc
    _ ≤ ∑ v ∈ Ico a (2*a), ∑ χ : DirichletCharacter ℂ r,
          ‖subwin (fun n => g n * χ (n:ZMod r)) d K v‖ := by
      refine sum_le_sum fun v _ => ?_
      have he : (r.totient:ℂ) * subwin (fun n => if b ≡ n [MOD r] then g n else 0) d K v =
          ∑ χ : DirichletCharacter ℂ r,
          χ (b:ZMod r)⁻¹ * subwin (fun n => g n * χ (n:ZMod r)) d K v := by
        unfold subwin
        simp_rw [mul_sum]
        rw [sum_comm (s := univ)]
        refine sum_congr rfl fun n _ => ?_
        simp_rw [← mul_assoc, mul_comm _ (g n), mul_assoc, ← mul_sum]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ
          ((ZMod.isUnit_iff_coprime _ _).mpr hb)]
        simp only [ZMod.natCast_eq_natCast_iff]
        split <;> ring
      rw [← Complex.norm_natCast r.totient, ← norm_mul, he]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    _ ≤ (r.totient:ℝ) * B := by
      rw [sum_comm]
      refine (sum_le_sum (fun χ _ => h χ)).trans ?_
      rw [sum_const, card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul]


lemma rescale (X : ℝ) (d r b K v : ℕ) (hd : 0 < d) (hx : (d:ℝ) ≤ √X) :
    (∑ n ∈ Ioc v (v+K), if d*b ≡ n [MOD d*r] then w X n else 0) =
    subwin (fun n => if b ≡ n [MOD r] then w X n else 0) d K v := by
  unfold subwin
  rw [← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun n _ => d*n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn ⊢
    refine ⟨⟨?_, ?_⟩, hn.2.mul_left' _⟩
    · rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd).mp hn.1.1
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hn.1.2
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    have ht := (hn.2.dvd_iff (dvd_mul_right d r)).mp (dvd_mul_right d b)
    obtain ⟨k,rfl⟩ := ht
    refine ⟨k, ?_, rfl⟩
    simp only [mem_filter,mem_Ioc]
    rw [Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, mul_comm k]
    exact ⟨hn.1, Nat.ModEq.mul_left_cancel' hd.ne' hn.2⟩
  · intro n _
    unfold w
    rw [label_mul, label_one hd hx, one_mul]

lemma phase_mod {q b n : ℕ} (hq : 0 < q) (a : ℤ) (h : b ≡ n [MOD q]) :
    phase ((a:ℝ)/q*n) = phase ((a:ℝ)/q*b) := by
  obtain ⟨k,hk⟩ := h.dvd
  have e : (n:ℝ) - (b:ℝ) = (q:ℝ)*k := by exact_mod_cast hk
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have ht : (a:ℝ)/q*n = (a:ℝ)/q*b + ((a*k:ℤ):ℝ) := by
    rw [← sub_eq_iff_eq_add', ← mul_sub, e]
    push_cast
    field_simp
  rw [ht, phase_add]
  have hs (j : ℤ) : phase (j:ℝ) = 1 := by
    unfold phase
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I j using 2
    ring
  rw [hs,mul_one]

def wave (g : ℕ → ℂ) (α : ℝ) (n : ℕ) := g n * phase (α*n)

lemma separate (X : ℝ) {q : ℕ} (hq : 0 < q) (a : ℤ) (K v : ℕ) :
    ‖win (wave (w X) ((a:ℝ)/q)) K v‖ ≤
    ∑ b ∈ range q, ‖∑ n ∈ Ioc v (v+K), if b ≡ n [MOD q] then w X n else 0‖ := by
  have he : win (wave (w X) ((a:ℝ)/q)) K v =
      ∑ b ∈ range q, (∑ n ∈ Ioc v (v+K), if b ≡ n [MOD q] then w X n else 0) *
        phase ((a:ℝ)/q*b) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_eq_single_of_mem (n % q) (mem_range.mpr (Nat.mod_lt n hq))]
    · have hm : n % q ≡ n [MOD q] := Nat.mod_mod n q
      rw [ite_eq_left hm]
      exact congrArg (w X n * ·) (phase_mod hq a hm)
    · intro b hb hn
      have h : ¬ b ≡ n [MOD q] := fun t => hn ((Nat.mod_eq_of_lt (mem_range.mp hb)).symm.trans t)
      simp [h]
  rw [he]
  apply (norm_sum_le _ _).trans
  simp [phase_norm]

lemma dyadic {X C R : ℝ} (hc : ChrBound X C) (hC : 0 < C) 
    {q : ℕ} (hq : 0 < q) (hx : (q:ℝ) ≤ √X) (a : ℤ) (K u : ℕ)
    (h : ∀ d : ℕ, 0 < d → d ≤ q →
      let Z := (u:ℝ)/d
      let H := (K:ℝ)/d
      0 < Z ∧ |log (Z/X)| ≤ (log X) ^ (1/3 : ℝ) ∧ 100 ≤ H ∧
      log H ≤ (log X) ^ (1/1000 : ℝ) ∧ (q:ℝ) ≤ log H ∧ (log H) ^ (-4/5 : ℝ) ≤ R) :
    (∑ v ∈ Ico u (2*u), ‖win (wave (w X) ((a:ℝ)/q)) K v‖) ≤
      q * (C * u * K * R) := by
  refine (sum_le_sum (fun v _ => separate X hq a K v)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => C * u * K * R) ?_).trans ?_
  · intro b _
    let d := Nat.gcd b q
    have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hq
    have hdq := Nat.le_of_dvd hq (Nat.gcd_dvd_right b q)
    have hr : 0 < q/d := Nat.div_pos hdq hd
    have : NeZero (q/d) := ⟨hr.ne'⟩
    have hdx : (d:ℝ) ≤ √X := (Nat.cast_le.mpr hdq).trans hx
    have he (v : ℕ) : (∑ n ∈ Ioc v (v+K), if b ≡ n [MOD q] then w X n else 0) =
        subwin (fun n => if b/d ≡ n [MOD q/d] then w X n else 0) d K v := by
      have t := rescale X d (q/d) (b/d) K v hd hdx
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left b q),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right b q)] at t
      exact t
    simp_rw [he]
    apply unit_bound (b/d) (Nat.coprime_div_gcd_div_gcd hd)
    intro χ
    obtain ⟨hz,hZ,hh,hH,hQ,hR'⟩ := h d hd hdq
    rw [sub_integral _ _ _ _ hd]
    have hrq : ((q/d:ℕ):ℝ) ≤ log ((K:ℝ)/d) :=
      (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hQ
    refine (mul_le_mul_of_nonneg_left (hc _ _ hz hZ hh hH _ hr hrq χ)
      (Nat.cast_nonneg d)).trans ?_
    have hd' : 0 < (d:ℝ) := by positivity
    have hl : 0 < log ((K:ℝ)/d) := log_pos (by linarith)
    calc
      _ = C * u * ((K:ℝ)/d) * log ((K:ℝ)/d) ^ (-4/5:ℝ) := by field_simp
      _ ≤ _ := by
        have hkd : (K:ℝ)/d ≤ K := div_le_self (by positivity) (by exact_mod_cast hd)
        gcongr
  · simp


lemma wave_le {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (α : ℝ) (n : ℕ) :
    ‖wave g α n‖ ≤ 1 := by
  simpa [wave,phase_norm] using hg n

lemma combine {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (K N : ℕ)
    (A B : ℝ) (ha : 3 ≤ A) (hb : 0 ≤ B)
    (h : ∀ u : ℕ, A ≤ 2*(u:ℝ) → u ≤ N →
       (∑ v ∈ Ico u (2*u), ‖win g K v‖) ≤ u * B) :
    mass g K N ≤ A*K + 2*N*B := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hn : (N:ℝ) ≤ A
    · calc
        _ ≤ ∑ _v ∈ range N, (K:ℝ) := sum_le_sum (fun v _ => win_le hg K v)
        _ = (N:ℝ)*K := by simp
        _ ≤ A*K + 2*N*B := le_add_of_le_of_nonneg (by gcongr) (by positivity)
    have h3 : 3 ≤ N := by exact_mod_cast (show (3:ℝ) ≤ N by linarith)
    let u := (N+1)/2
    have hut : u < N := by unfold u; omega
    have hnu : N ≤ 2*u := by unfold u; omega
    have ht : 3*(u:ℝ) ≤ 2*N := by exact_mod_cast (show 3*u ≤ 2*N by unfold u; omega)
    have hh := ih u hut (fun v hv hv' => h v hv (hv'.trans hut.le))
    have hA : A ≤ 2*(u:ℝ) := le_trans (le_of_not_ge hn) (by exact_mod_cast hnu)
    calc
      _ ≤ mass g K (2*u) := sum_le_sum_of_subset_of_nonneg (range_mono hnu)
        (fun _ _ _ => norm_nonneg _)
      _ = mass g K u + ∑ v ∈ Ico u (2*u), ‖win g K v‖ := by
        unfold mass
        rw [sum_Ico_eq_sub _ (by omega)]
        abel
      _ ≤ A*K + 2*u*B + u*B := add_le_add hh (h u hA hut.le)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ht hb]

lemma join_win (g : ℕ → ℂ) (v D j : ℕ) :
    win g D v + win g j (v+D) = win g (D+j) v := by
  unfold win
  rw [← add_assoc, ← sum_union]
  · congr 1
    ext n
    simp only [mem_union,mem_Ioc]
    omega
  · rw [disjoint_left]
    simp only [mem_Ioc]
    omega

lemma shifted {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (v D j K : ℕ) (hj : j ≤ K) :
    ‖win g D v - win g D (v+j)‖ ≤ 2*(K:ℝ) := by
  have he : win g D v - win g D (v+j) = win g j v - win g j (v+D) := by
    rw [sub_eq_sub_iff_add_eq_add, join_win, join_win, add_comm D]
  rw [he]
  exact (norm_sub_le _ _).trans (by
    rw [two_mul]
    exact add_le_add ((win_le hg _ _).trans (Nat.cast_le.mpr hj))
      ((win_le hg _ _).trans (Nat.cast_le.mpr hj)))

lemma window_average {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (v D K : ℕ) :
    (K:ℝ) * ‖win g D v‖ ≤
      2*(K:ℝ)*K + ∑ m ∈ Icc 1 D, ‖win g K (v+m)‖ := by
  have he : (∑ j ∈ Icc 1 K, win g D (v+j)) = ∑ m ∈ Icc 1 D, win g K (v+m) := by
    simp_rw [win_shift]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => congrArg g (by omega)
  have hh : ‖(K:ℂ)*win g D v - ∑ j ∈ Icc 1 K, win g D (v+j)‖ ≤ 2*(K:ℝ)*K := by
    have eq : (K:ℂ)*win g D v = ∑ _j ∈ Icc 1 K, win g D v := by simp [nsmul_eq_mul]
    rw [eq, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj =>
      shifted hg v D j K (mem_Icc.mp hj).2).trans ?_)
    simp [mul_comm]
  rw [he] at hh
  rw [← Complex.norm_natCast K, ← norm_mul]
  simp only [Complex.norm_natCast]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hh (norm_sum_le _ _))

lemma average {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (N D K : ℕ) :
    (K:ℝ) * mass g D N ≤ (N:ℝ)*(2*K*K) + D * mass g K (N+D) := by
  unfold mass
  rw [mul_sum]
  refine (sum_le_sum (fun v _ => window_average hg v D K)).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
  apply add_le_add le_rfl
  refine (sum_le_sum (g := fun _ => ∑ v ∈ range (N+D), ‖win g K v‖) ?_).trans ?_
  · intro m hm
    have eq := sum_Ico_eq_sum_range (fun v => ‖win g K v‖) m (m+N)
    rw [Nat.add_sub_cancel_left] at eq
    simp_rw [add_comm m] at eq
    rw [← eq]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro v hv
    simp only [mem_Ico,mem_range,mem_Icc] at *
    omega
  · simp


lemma phase_err {x δ : ℝ} (hδ : δ ≤ 1) (hx : 16 * |x| ≤ δ) :
    ‖phase x - 1‖ ≤ δ := by
  have hn : ‖((2*π*x:ℝ):ℂ)*Complex.I‖ ≤ δ/2 := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    nlinarith [Real.pi_lt_four, abs_nonneg x]
  refine (Complex.norm_exp_sub_one_le (by linarith : ‖((2*π*x:ℝ):ℂ)*Complex.I‖ ≤ 1)).trans ?_
  linarith

lemma compare_win {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    (K v : ℕ) (α β δ : ℝ) (hd : δ ≤ 1) (he : 16*|α-β| * K ≤ δ) :
    ‖win (wave g α) K v‖ ≤ ‖win (wave g β) K v‖ + K*δ := by
  let c := phase ((α-β)*v)
  have he' : ‖win (wave g α) K v - win (wave g β) K v * c‖ ≤ K*δ := by
    unfold win
    rw [sum_mul, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => δ) ?_).trans ?_)
    · intro n hn
      obtain ⟨ht,hu⟩ := mem_Ioc.mp hn
      have hn1 : (v:ℝ) ≤ n := by exact_mod_cast ht.le
      have hn2 : (n:ℝ) ≤ v + (K:ℝ) := by exact_mod_cast hu
      have hsmall : 16 * |(α-β)*((n:ℝ)-v)| ≤ δ := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hn1), ← mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) he
      have eq : wave g α n = wave g β n * c * phase ((α-β)*((n:ℝ)-v)) := by
        unfold wave c
        rw [mul_assoc, mul_assoc, ← phase_add, ← phase_add]
        congr 2
        ring
      rw [eq, ← mul_sub_one, norm_mul, norm_mul, phase_norm, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (wave_le hg β n)).trans (phase_err hd hsmall)
    · simp
  have t := (norm_le_norm_sub_add _ _).trans (add_le_add he' (le_refl _))
  rw [norm_mul,phase_norm,mul_one,add_comm] at t
  exact t

lemma compare_mass {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    (K N : ℕ) (α β δ : ℝ) (hd : δ ≤ 1) (he : 16*|α-β| * K ≤ δ) :
    mass (wave g α) K N ≤ mass (wave g β) K N + N*(K*δ) := by
  refine (sum_le_sum (fun v _ => compare_win hg K v α β δ hd he)).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  exact le_rfl

lemma centered {X α : ℝ} {D N : ℕ} {B : ℝ}
    (h : ∀ g : ℕ → ℂ, g 1 = 1 → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) →
      (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b) →
      mass (wave g α) D N ≤ B) (hx : 1 ≤ √X) :
    mass (wave (w X) α) D N ≤ 2 * B := by
  classical
  have h₁ := h (fun n => (label X n:ℂ)) (by
    rw [label_one (by decide : 0 < 1) (by simpa using hx), Complex.ofReal_one])
    (by intro n _; unfold label; split <;> simp)
    (by intro a b _ _ _; rw [label_mul, Complex.ofReal_mul])
  have h₂ := h (fun _ => 1) rfl (by simp) (by simp)
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have he : win (wave (w X) α) D v =
      win (wave (fun n => (label X n:ℂ)) α) D v -
      (s:ℂ) * win (wave (fun _ => 1) α) D v := by
    unfold win wave w
    simp_rw [Complex.ofReal_sub, sub_mul, sum_sub_distrib, mul_sum, one_mul]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg s_range.1]
  exact mul_le_of_le_one_left (norm_nonneg _) s_range.2


def loss (L : ℝ) := L ^ (-9/100:ℝ)

def lengthK (L : ℝ) := ⌊exp (L ^ (98/100:ℝ))⌋₊

structure Large (L : ℝ) : Prop where
  base : 1000 ≤ L
  logSmall : 100 * log L ≤ L ^ (1/200:ℝ)
  lower : 1000 ≤ L ^ (95/100:ℝ)
  middle : 100 * L ^ (95/100:ℝ) ≤ L ^ (98/100:ℝ)
  upper : 100 * L ^ (98/100:ℝ) ≤ L ^ (199/200:ℝ)
  square : 2 * L ≤ L ^ (6/5:ℝ)

lemma power_growth (a b C : ℝ) (h : a < b) :
    ∀ᶠ L : ℝ in atTop, C * L^a ≤ L^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℝ)] with L hL hp
  calc
    _ ≤ L^(b-a) * L^a := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = L^b := by rw [← rpow_add hp, sub_add_cancel]

lemma large_eventually : ∀ᶠ L : ℝ in atTop, Large L := by
  filter_upwards [eventually_ge_atTop (1000:ℝ),
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).bound
      (by norm_num : (0:ℝ) < 1/100),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 95/100)).eventually
      (eventually_ge_atTop 1000),
    power_growth (95/100) (98/100) 100 (by norm_num),
    power_growth (98/100) (199/200) 100 (by norm_num),
    power_growth 1 (6/5) 2 (by norm_num)] with L h₀ h₁ h₂ h₃ h₄ h₅
  have hp : 1 ≤ L := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hp),
    abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ L) _)] at h₁
  rw [rpow_one] at h₅
  exact ⟨h₀, by linarith, h₂,h₃,h₄,h₅⟩

variable {L X Y : ℝ} {D : ℕ}

lemma Large.one (h : Large L) : 1 ≤ L := by linarith [h.base]

lemma Large.pos (h : Large L) : 0 < L := by linarith [h.base]

lemma Large.log_le (h : Large L) : 100 * log L ≤ L ^ (95/100:ℝ) :=
  h.logSmall.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))

lemma Large.loss_range (h : Large L) : 1/L ≤ loss L ∧ loss L ≤ 1 := by
  unfold loss
  rw [one_div, ← rpow_neg_one]
  exact ⟨rpow_le_rpow_of_exponent_le h.one (by norm_num),
    rpow_le_one_of_one_le_of_nonpos h.one (by norm_num)⟩

lemma Large.loss_pos (h : Large L) : 0 < loss L := by
  have := h.pos
  unfold loss
  positivity

lemma Large.logD (h : Large L)
    (hd : exp (L ^ (199/200:ℝ)) / 2 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ exp (2*L)) :
    0 < (D:ℝ) ∧ 50 * L ^ (98/100:ℝ) ≤ log (D:ℝ) ∧ log (D:ℝ) ≤ 2*L := by
  have hp : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hd
  have ht := log_le_log (by positivity) hd
  rw [Real.log_div (by positivity) (by norm_num), log_exp] at ht
  exact ⟨hp, by linarith [h.upper,h.middle,h.lower,log_two_lt_d9],
    (log_le_iff_le_exp hp).mpr hD⟩

lemma Large.logK (h : Large L) :
    0 < (lengthK L : ℝ) ∧
    50 * L ^ (95/100:ℝ) ≤ log (lengthK L:ℝ) ∧ log (lengthK L:ℝ) ≤ L ^ (98/100:ℝ) := by
  let x := L ^ (98/100:ℝ)
  have hx : 2 ≤ exp x := by
    have t := Real.add_one_le_exp x
    unfold x at *
    linarith [h.middle,h.lower]
  have ht : exp x/2 ≤ (lengthK L:ℝ) := by
    unfold lengthK
    change exp x/2 ≤ (⌊exp x⌋₊:ℝ)
    linarith [Nat.lt_floor_add_one (exp x)]
  have hp : 0 < (lengthK L:ℝ) := lt_of_lt_of_le (by positivity) ht
  have hh := log_le_log (by positivity) ht
  rw [Real.log_div (by positivity) (by norm_num),log_exp] at hh
  unfold x at hh
  exact ⟨hp,by linarith [h.middle,h.lower,log_two_lt_d9],
    (log_le_iff_le_exp hp).mpr (Nat.floor_le (by positivity))⟩

lemma Large.short (h : Large L)
    (hd : exp (L ^ (199/200:ℝ)) / 2 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ exp (2*L)) :
    (lengthK L:ℝ) ≤ D * loss L ∧
    16 * ((log (D:ℝ))^5 / D) * (lengthK L:ℝ) ≤ loss L := by
  obtain ⟨hp, ht, hu⟩ := h.logD hd hD
  obtain ⟨hk, _, hk'⟩ := h.logK
  have hl := h.pos
  have hd' : 1 ≤ log (D:ℝ) := by linarith [h.middle,h.lower]
  have hlog : log (log (D:ℝ)) ≤ log 2 + log L := by
    rw [← log_mul (by norm_num) hl.ne']
    exact log_le_log (by linarith) hu
  have hmain : 16 * (log (D:ℝ))^5 * (lengthK L:ℝ) * L ≤ D := by
    have hlp : 0 < log (D:ℝ) := by linarith
    apply (Real.log_le_log_iff (by positivity) hp).mp
    rw [log_mul (by positivity) hl.ne', log_mul (by positivity) hk.ne',
      log_mul (by norm_num) (by positivity), log_pow]
    norm_num
    linarith [h.middle,h.lower,h.log_le,log_two_lt_d9,log_le_self (by norm_num : (0:ℝ) ≤ 16)]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h.loss_range.1 hp.le)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hl]
    have ht' : 1 ≤ 16 * (log (D:ℝ))^5 := one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ hd')
    exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk.le ht') hl.le) hmain
  · refine le_trans ?_ h.loss_range.1
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hp hl, one_mul]
    exact hmain


lemma Large.Xbounds (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X) :
    0 < X ∧ L ≤ √X ∧ L^3 ≤ (log X) ^ (1/1000:ℝ) ∧
    (log X) ^ (1/1000:ℝ) ≤ (log X) ^ (1/3:ℝ) ∧ L^3 ≤ log X := by
  have hp := (exp_pos _).trans_le hx
  have hl := h.pos
  have hn := (Real.le_log_iff_exp_le hp).mpr hx
  have h₃ : L^3 ≤ log X := le_trans (pow_le_pow_right₀ h.one (by decide : 3 ≤ 10000)) hn
  have h₄ : 1 ≤ log X := (one_le_pow₀ h.one).trans h₃
  refine ⟨hp,(Real.le_sqrt hl.le hp.le).mpr ?_,?_,
    rpow_le_rpow_of_exponent_le h₄ (by norm_num),h₃⟩
  · exact (pow_le_pow_right₀ h.one (by decide : 2 ≤ 3)).trans (h₃.trans (log_le_self hp.le))
  · refine le_trans ?_ (rpow_le_rpow (by positivity) hn (by norm_num : (0:ℝ) ≤ 1/1000))
    rw [← rpow_natCast_mul hl.le, ← rpow_natCast L 3]
    exact rpow_le_rpow_of_exponent_le h.one (by norm_num)

lemma Large.cube (h : Large L) : 1000 * L^2 ≤ L^3 ∧ L ≤ L^2 := by
  constructor
  · rw [pow_succ L 2, mul_comm (L^2)]
    exact mul_le_mul_of_nonneg_right h.base (sq_nonneg L)
  · simpa using pow_le_pow_right₀ h.one (by decide : 1 ≤ 2)

lemma Large.Ybounds (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X) (hy : X/2 ≤ Y) :
    1 ≤ Y ∧ 3 ≤ Y/L ∧ exp (2*L) ≤ Y ∧ L^2 ≤ log Y := by
  obtain ⟨hp,_,_,_,hx'⟩ := h.Xbounds hx
  have hY : 0 < Y := by linarith
  have ht := log_le_log (by positivity) hy
  rw [log_div hp.ne' (by norm_num)] at ht
  have hl : L^2 ≤ log Y := by linarith [h.cube.1,h.cube.2,h.base,log_two_lt_d9]
  have h2 : 3*L ≤ L^2 := by nlinarith [h.base]
  have h3 : 3*L ≤ Y := h2.trans (hl.trans (log_le_self hY.le))
  exact ⟨by linarith [h.base],(le_div_iff₀ h.pos).mpr h3,
    (le_log_iff_exp_le hY).mp (by linarith [h.base]),hl⟩

lemma Large.modulus (h : Large L) (hd : (D:ℝ) ≤ exp (2*L)) {q : ℕ}
    (hq : (q:ℝ) ≤ √(log (D:ℝ))) (hp : 0 < (D:ℝ)) :
    (q:ℝ) ≤ L ^ (3/5:ℝ) ∧ (q:ℝ) ≤ L := by
  have hl := h.pos
  have hb : (q:ℝ) ≤ L ^ (3/5:ℝ) := by
    refine hq.trans ((Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩)
    refine ((log_le_iff_le_exp hp).mpr hd).trans (h.square.trans ?_)
    rw [← rpow_natCast (L ^ (3/5:ℝ)) 2, ← rpow_mul hl.le]
    norm_num
  exact ⟨hb, hb.trans (by simpa using
    rpow_le_rpow_of_exponent_le h.one (by norm_num : (3/5:ℝ) ≤ 1))⟩

lemma Large.location (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X)
    (hy : X/2 ≤ Y) (hY : Y ≤ X * exp (200*L))
    {u d : ℕ} (hu : Y/L ≤ 2*(u:ℝ)) (hu' : (u:ℝ) ≤ 3*Y) (hd : 0 < d) (hd' : (d:ℝ) ≤ L) :
    0 < (u:ℝ)/d ∧ |log (((u:ℝ)/d)/X)| ≤ (log X) ^ (1/3:ℝ) := by
  obtain ⟨hp,_,ha,hb,_⟩ := h.Xbounds hx
  have hl := h.pos
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by positivity
  have hu0 : 0 < (u:ℝ) := by linarith [(h.Ybounds hx hy).2.1]
  have hu1 := (div_le_iff₀ hl).mp hu
  have hz : 0 < (u:ℝ)/d := by positivity
  have hlow : X / ((u:ℝ)/d) ≤ 4*L^2 := by
    rw [div_div_eq_mul_div,div_le_iff₀ hu0]
    calc
      _ ≤ X * L := by gcongr
      _ ≤ (4*u*L)*L := by gcongr; linarith
      _ = _ := by ring
  have hhigh : ((u:ℝ)/d)/X ≤ 3 * exp (200*L) := by
    rw [div_le_iff₀ hp]
    exact (div_le_self hu0.le hd1).trans (by linarith)
  refine ⟨hz,le_trans ?_ (ha.trans hb)⟩
  rw [abs_le]
  constructor
  · have ht := (Real.log_le_self (by positivity : 0 ≤ X / ((u:ℝ)/d))).trans hlow
    rw [log_div hp.ne' hz.ne'] at ht
    rw [log_div hz.ne' hp.ne']
    linarith [h.cube.1,sq_nonneg L]
  · have ht := log_le_log (by positivity) hhigh
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht
    linarith [h.cube.1,h.cube.2,h.base,log_le_self (by norm_num : (0:ℝ) ≤ 3)]

lemma Large.duration (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X)
    {q d : ℕ} (hq : (q:ℝ) ≤ L ^ (3/5:ℝ)) (hd : 0 < d) (hd' : d ≤ q) :
    let H := (lengthK L:ℝ)/d
    100 ≤ H ∧ log H ≤ (log X) ^ (1/1000:ℝ) ∧ (q:ℝ) ≤ log H ∧
    (log H) ^ (-4/5:ℝ) ≤ L ^ (-76/100:ℝ) := by
  intro H
  obtain ⟨hk, hk₁, hk₂⟩ := h.logK
  have hm := rpow_le_rpow_of_exponent_le h.one (by norm_num : (98/100:ℝ) ≤ 1)
  rw [rpow_one] at hm
  have hdp : 0 < (d:ℝ) := by positivity
  have hql : (q:ℝ) ≤ L := hq.trans (by simpa using rpow_le_rpow_of_exponent_le h.one (by norm_num : (3/5:ℝ) ≤ 1))
  have hdl := log_le_log hdp ((Nat.cast_le.mpr hd').trans hql)
  have he : log H = log (lengthK L:ℝ) - log (d:ℝ) := log_div hk.ne' hdp.ne'
  have hlow : L ^ (95/100:ℝ) ≤ log H := by linarith [h.log_le,h.lower]
  have hhi : log H ≤ L := by linarith [log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast hd)]
  have hl := h.pos
  refine ⟨le_trans (by linarith [h.lower]) (log_le_self (by unfold H; positivity)),
    hhi.trans (h.cube.2.trans ((pow_le_pow_right₀ h.one (by decide : 2 ≤ 3)).trans
      (h.Xbounds hx).2.2.1)), ?_, ?_⟩
  · exact hq.trans ((rpow_le_rpow_of_exponent_le h.one (by norm_num : (3/5:ℝ) ≤ 95/100)).trans hlow)
  · refine (rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num : (-4/5:ℝ) ≤ 0)).trans ?_
    rw [← rpow_mul hl.le]
    norm_num


lemma Large.minor_rate (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X) (hy : X/2 ≤ Y)
    (hd : exp (L ^ (199/200:ℝ)) / 2 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ exp (2*L))
    {N : ℕ} (hn : Y ≤ N) :
    log (log (D:ℝ)) / (log (D:ℝ)) ^ (1/10:ℝ) +
      1 / (log (N:ℝ)) ^ (1/700:ℝ) ≤ 2 * loss L := by
  obtain ⟨hx0,_,_,_,_⟩ := h.Xbounds hx
  obtain ⟨_,ha,hb⟩ := h.logD hd hD
  have hl := h.pos
  have hx1 := (le_log_iff_exp_le hx0).mpr hx
  have hn1 := log_le_log (by positivity) (hy.trans hn)
  rw [log_div hx0.ne' (by norm_num)] at hn1
  have h₁ : L^100 ≤ log (N:ℝ) := by
    have ht : 2 * L^100 ≤ L^10000 := calc
      _ ≤ L * L^100 := mul_le_mul_of_nonneg_right (by linarith [h.base]) (by positivity)
      _ = L^101 := by rw [pow_succ L 100, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ h.one (by decide)
    linarith [log_two_lt_d9,one_le_pow₀ (n:=100) h.one]
  have h₂ : L ^ (95/100:ℝ) ≤ log (D:ℝ) := by linarith [h.middle,h.lower]
  have ht : 0 < log (D:ℝ) := by linarith [h.lower]
  have h₃ : log (log (D:ℝ)) ≤ L ^ (1/200:ℝ) := by
    have hs := log_le_log ht hb
    rw [log_mul (by norm_num) hl.ne'] at hs
    have hi := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [h.base] : 2 ≤ L)
    linarith [h.logSmall,log_nonneg h.one]
  have hd1 : L ^ (95/1000:ℝ) ≤ (log (D:ℝ)) ^ (1/10:ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) h₂ (by norm_num : (0:ℝ) ≤ 1/10))
    rw [← rpow_mul hl.le]
    norm_num
  have hn2 : L ^ (9/100:ℝ) ≤ (log (N:ℝ)) ^ (1/700:ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) h₁ (by norm_num : (0:ℝ) ≤ 1/700))
    rw [← rpow_natCast_mul hl.le]
    exact rpow_le_rpow_of_exponent_le h.one (by norm_num)
  rw [two_mul]
  apply add_le_add
  · have ht2 : 0 < L ^ (95/1000:ℝ) := by positivity
    refine le_trans (b := L ^ (1/200:ℝ) / L ^ (95/1000:ℝ)) (by gcongr) ?_
    rw [← rpow_sub hl]
    unfold loss
    norm_num
  · refine (one_div_le_one_div_of_le (by positivity) hn2).trans ?_
    rw [one_div, ← rpow_neg hl.le]
    unfold loss
    norm_num

lemma Large.major_rate (h : Large L) {q : ℕ} (hq : (q:ℝ) ≤ L ^ (3/5:ℝ)) :
    (q:ℝ) * L ^ (-76/100:ℝ) ≤ loss L := by
  have hl := h.pos
  refine (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ L ^ (-76/100:ℝ))).trans ?_
  rw [← rpow_add hl]
  exact rpow_le_rpow_of_exponent_le h.one (by norm_num)


lemma major {C : ℝ} (hc : ChrBound X C) (hC : 0 < C)
    (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X) (hy : X/2 ≤ Y) (hY : Y ≤ X * exp (200*L))
    (hd : exp (L ^ (199/200:ℝ)) / 2 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ exp (2*L))
    {N : ℕ} (hn : (N:ℝ) ≤ 2*Y) (α : ℝ) (q : ℕ) (hq : 1 ≤ q) (hQ : (q:ℝ) ≤ √(log (D:ℝ)))
    (a : ℤ) (he : |α - (a:ℝ)/q| ≤ (log (D:ℝ))^5 / D) :
    mass (wave (w X) α) D N ≤ (8 + 6*C) * Y * D * loss L := by
  let K := lengthK L
  let J := N+D
  let β := (a:ℝ)/q
  have hl := h.pos
  have hδ := h.loss_pos
  have hk : 0 < (K:ℝ) := h.logK.1
  have hp := (h.logD hd hD).1
  obtain ⟨hy1,hy2,hy3,_⟩ := h.Ybounds hx hy
  have hy0 : 0 < Y := by linarith
  have hj : (J:ℝ) ≤ 3*Y := by unfold J; push_cast; linarith
  obtain ⟨hq₁,hq₂⟩ := h.modulus hD hQ hp
  have hqX := hq₂.trans (h.Xbounds hx).2.1
  have hrat : mass (wave (w X) β) K J ≤ Y/L*K + 2*J*(C*K*loss L) := by
    refine combine (wave_le (w_le X) _) K J (Y/L) _ hy2 (by positivity) ?_
    intro u hu hu'
    have hu₁ := (Nat.cast_le.mpr hu').trans hj
    refine le_trans (dyadic (R := L ^ (-76/100:ℝ)) hc hC hq hqX a K u ?_) ?_
    · intro d hdp hdq
      obtain ⟨hz,hZ⟩ := h.location hx hy hY hu hu₁ hdp ((Nat.cast_le.mpr hdq).trans hq₂)
      exact ⟨hz,hZ,h.duration hx hq₁ hdp hdq⟩
    · calc
        _ = (u:ℝ)*(C*K*(q * L ^ (-76/100:ℝ))) := by ring
        _ ≤ _ := by
          have ht := h.major_rate hq₁
          gcongr
  obtain ⟨hks,herr⟩ := h.short hd hD
  have herr' : 16 * |α-β| * K ≤ loss L := by
    refine le_trans ?_ herr
    unfold β K
    gcongr
  have hα := (compare_mass (w_le X) K J α β _ h.loss_range.2 herr').trans
    (add_le_add hrat (le_refl _))
  have hsmall : mass (wave (w X) α) K J ≤ (4+6*C)*Y*K*loss L := by
    refine hα.trans ?_
    have ht : Y/L ≤ Y*loss L := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left h.loss_range.1 hy0.le
    calc
      _ ≤ Y*loss L*K + 2*(3*Y)*(C*K*loss L) + (3*Y)*(K*loss L) := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hk
  refine (average (wave_le (w_le X) α) N D K).trans ?_
  calc
    _ ≤ 2*Y*(2*(D * loss L)*K) + D*((4+6*C)*Y*K*loss L) := by
      change (N:ℝ)*(2*K*K) + D * mass (wave (w X) α) K J ≤ _
      change (K:ℝ) ≤ D * loss L at hks
      gcongr
    _ = _ := by ring

def Minor (D : ℕ) (α : ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ √(log (D:ℝ)) →
    ∀ a : ℤ, (log (D:ℝ))^5 / D < |α - (a:ℝ)/q|

def MinorBound (D B : ℝ) : Prop :=
  ∀ X : ℝ, D ≤ X →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
    ∀ α : ℝ, (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ √(log D) →
      ∀ a : ℤ, (log D)^5 / D < |α - (a : ℝ)/(q : ℝ)|) →
    (∫ t in (0 : ℝ)..X, ‖∑ n ∈ Ioc ⌊t⌋₊ ⌊t+D⌋₊, wave f α n‖) ≤
       B * X * D * (log (log D) / (log D) ^ (1/10 : ℝ) + 1 / (log X) ^ (1/700 : ℝ))

lemma minor {B : ℝ} (hb : MinorBound D B) (hB : 0 < B)
    (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X) (hy : X/2 ≤ Y)
    (hd : exp (L ^ (199/200:ℝ)) / 2 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ exp (2*L))
    {N : ℕ} (hn : Y ≤ N) (hn' : (N:ℝ) ≤ 2*Y) (α : ℝ) (hm : Minor D α) :
    mass (wave (w X) α) D N ≤ 8*B * Y * D * loss L := by
  have hh : (D:ℝ) ≤ N := hD.trans ((h.Ybounds hx hy).2.2.1.trans hn)
  have hs := h.one.trans (h.Xbounds hx).2.1
  have hδ := h.loss_pos
  have hy0 : 0 < Y := by linarith [(h.Ybounds hx hy).1]
  have ha : mass (wave (w X) α) D N ≤ 2*(B*N*D*(2*loss L)) := by
    refine centered ?_ hs
    intro g h₁ h₂ h₃
    have hi := hb _ hh g h₁ h₂ h₃ α hm
    have he := win_integral (wave g α) D 0 N (Nat.zero_le _)
    rw [Nat.cast_zero, Nat.Ico_zero_eq_range] at he
    unfold mass
    rw [← he]
    exact hi.trans (mul_le_mul_of_nonneg_left (h.minor_rate hx hy hd hD hn) (by positivity))
  refine ha.trans ?_
  calc
    _ ≤ 2*(B*(2*Y)*D*(2*loss L)) := by gcongr
    _ = _ := by ring

lemma prefix_mass (X α Y : ℝ) (D : ℕ) :
    (∑ v ∈ Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Icc 1 D, w X (v+m) * phase (α*m)‖) ≤
      mass (wave (w X) α) D (⌊Y⌋₊+1) := by
  refine le_trans (b := ∑ v ∈ Icc 1 ⌊Y⌋₊, ‖win (wave (w X) α) D v‖) ?_ ?_
  · refine sum_le_sum fun v _ => ?_
    rw [win_shift]
    have he : (∑ m ∈ Icc 1 D, wave (w X) α (v+m)) =
        (∑ m ∈ Icc 1 D, w X (v+m) * phase (α*m)) * phase (α*v) := by
      rw [sum_mul]
      refine sum_congr rfl fun m _ => ?_
      unfold wave
      rw [Nat.cast_add,mul_add,add_comm (α * (v:ℝ)), phase_add, mul_assoc]
    rw [he,norm_mul,phase_norm,mul_one]
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    exact fun v hv => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hv).2)


end PrefixFourier
end

open PrefixFourier Filter

theorem Conjectures.Erdos.SmoothTriplesPhaseMaskedCenteredSmoothShortSums.Fourier : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ X Y : ℝ, Real.exp (L ^ (10000 : ℕ)) ≤ X → X/2 ≤ Y → Y ≤ X * Real.exp (200*L) →
    ∀ D : ℕ, Real.exp (L ^ (199/200 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ Real.exp (2*L) → ∀ α : ℝ,
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let e : ℝ → ℂ := fun t => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    (∑ v ∈ Finset.Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Finset.Icc 1 D,
       ((f (v+m) - s : ℝ) : ℂ) * e (α * (m : ℝ))‖) ≤
       C * Y * (D : ℝ) * L ^ (-9/100 : ℝ)) := by
  classical
  obtain ⟨C, hC, hc⟩ := chars Conjectures.Erdos.SmoothTriplesPhaseMaskedCenteredSmoothShortSums.Fourier.PrincipalSmoothShortMeanPositivePart
    Conjectures.Erdos.SmoothTriplesPhaseMaskedCenteredSmoothShortSums.Fourier.NonprincipalSmoothShortMeanPrimeBand
  obtain ⟨B, hB, hb⟩ := Conjectures.Erdos.SmoothTriplesShortMinorArcsTwoLengths
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 hc
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1 hb
  refine ⟨8+6*C+8*B, by positivity, ?_⟩
  filter_upwards [large_eventually, eventually_ge_atTop x₀,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 199/200)).eventually
      (eventually_ge_atTop (2*d₀))] with L h hxL hdL
  intro X Y hx hy hY D hd hD α
  have hx₁ : x₀ ≤ X := by
    have t : L ≤ L^10000 := by
      simpa using pow_le_pow_right₀ h.one (by decide : 1 ≤ 10000)
    exact hxL.trans (t.trans (((by linarith [Real.add_one_le_exp (L^10000)]) : L^10000 ≤ Real.exp (L^10000)).trans hx))
  have hd₁ : d₀ ≤ (D:ℝ) := by
    have ht := Real.add_one_le_exp (L ^ (199/200:ℝ))
    linarith
  let N := ⌊Y⌋₊+1
  have hy₁ := (h.Ybounds hx hy).1
  have hy₀ : 0 < Y := by linarith
  have hn : Y ≤ N := by
    unfold N
    push_cast
    exact (Nat.lt_floor_add_one Y).le
  have hn' : (N:ℝ) ≤ 2*Y := by
    unfold N
    push_cast
    linarith [Nat.floor_le hy₀.le]
  have hδ := h.loss_pos
  refine (prefix_mass X α Y D).trans ?_
  change mass (wave (w X) α) D N ≤ (8+6*C+8*B)*Y*D*loss L
  by_cases hm : Minor D α
  · refine (minor (hd₀ _ hd₁) hB h hx hy hd hD hn hn' α hm).trans ?_
    gcongr ?_ * Y * (D:ℝ) * loss L
    linarith
  · unfold Minor at hm
    push Not at hm
    obtain ⟨q,hq,hQ,a,ha⟩ := hm
    refine (major (hx₀ _ hx₁) hC h hx hy hY hd hD hn' α q hq hQ a ha).trans ?_
    gcongr ?_ * Y * (D:ℝ) * loss L
    linarith

