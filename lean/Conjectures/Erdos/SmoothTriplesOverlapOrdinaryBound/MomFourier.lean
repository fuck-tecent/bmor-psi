import Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBounds
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomPrincipalFinal
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomNonprincipal

/- Adapted from SmoothTriplesAllTwelveResidueSmoothPairLimits/Fourier.lean.
   Use the multiplicative overlap weight with its empirical mean.
   Window estimates, large-parameter bounds and minor arcs use the upstream lemmas. -/
noncomputable section
namespace OrdinaryPairInput
namespace FourierCore
open Finset MeasureTheory Filter Real
open PrefixFourier (phase phase_norm phase_add phase_mod win win_shift subwin sub_integral
  unit_bound mass wave combine wave_le compare_mass average win_integral lengthK loss
  Large Minor MinorBound large_eventually)

variable (β : ℝ)


lemma w_le (hb₀ : 0 ≤ β) (X : ℝ) (hx : 0 < X) (n : ℕ) :
    ‖seqC X β n‖ ≤ 1 := by
  unfold seqC
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  obtain ⟨h₁,h₂⟩ := F_range X β hb₀ n
  obtain ⟨h₃,h₄⟩ := center_range X β hb₀ hx
  constructor <;> linarith

def ChrBound (X C : ℝ) : Prop :=
  ∀ Z H : ℝ, 0 < Z → |log (Z/X)| ≤ (log X) ^ (1/3 : ℝ) →
    100 ≤ H → log H ≤ (log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ log H →
    ∀ χ : DirichletCharacter ℂ q,
    (∫ t in Z..2*Z, ‖∑ n ∈ Ioc ⌊t⌋₊ ⌊t+H⌋₊, seqC X β n * χ (n : ZMod q)‖) ≤
      C * Z * H * (log H) ^ (-4/5 : ℝ)

lemma chars (hp : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    let s : ℝ := center X β
    let f : ℕ → ℝ := F X β
    let a : ℕ → ℝ := fun n => if Nat.Coprime n q then f n - s else 0
    (∫ t in Z..2*Z, |∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n|) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ))) (hu : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    let s : ℝ := center X β
    let f : ℕ → ℝ := F X β
    let a : ℕ → ℂ := fun n => ((f n - s : ℝ) : ℂ) * χ (n : ZMod q)
    (∫ t in Z..2*Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n‖) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, ChrBound β X C := by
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
    let a (n : ℕ) := if Nat.Coprime n q then F X β n - center X β else 0
    have he (n : ℕ) : seqC X β n * (1 : DirichletCharacter ℂ q) (n : ZMod q) = (a n : ℂ) := by
      unfold a seqC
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

lemma rescale (X : ℝ) (d r b K v : ℕ) (hd : 0 < d) (hx : (d:ℝ) ≤ √(log X)) :
    (∑ n ∈ Ioc v (v+K), if d*b ≡ n [MOD d*r] then seqC X β n else 0) =
    subwin (fun n => if b ≡ n [MOD r] then seqC X β n else 0) d K v := by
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
  · intro n hn
    have hn' : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
    unfold seqC
    rw [F_small X β d n hd ((Real.log_le_self (Nat.cast_nonneg d)).trans hx) hn']

lemma separate (X : ℝ) {q : ℕ} (hq : 0 < q) (a : ℤ) (K v : ℕ) :
    ‖win (wave (seqC X β) ((a:ℝ)/q)) K v‖ ≤
    ∑ b ∈ range q, ‖∑ n ∈ Ioc v (v+K), if b ≡ n [MOD q] then seqC X β n else 0‖ := by
  have he : win (wave (seqC X β) ((a:ℝ)/q)) K v =
      ∑ b ∈ range q, (∑ n ∈ Ioc v (v+K), if b ≡ n [MOD q] then seqC X β n else 0) *
        phase ((a:ℝ)/q*b) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_eq_single_of_mem (n % q) (mem_range.mpr (Nat.mod_lt n hq))]
    · have hm : n % q ≡ n [MOD q] := Nat.mod_mod n q
      rw [ite_eq_left hm]
      exact congrArg (seqC X β n * ·) (phase_mod hq a hm)
    · intro b hb hn
      have h : ¬ b ≡ n [MOD q] := fun t => hn ((Nat.mod_eq_of_lt (mem_range.mp hb)).symm.trans t)
      simp [h]
  rw [he]
  apply (norm_sum_le _ _).trans
  simp [phase_norm]

lemma dyadic {X C R : ℝ} (hc : ChrBound β X C) (hC : 0 < C)
    {q : ℕ} (hq : 0 < q) (hx : (q:ℝ) ≤ √(log X)) (a : ℤ) (K u : ℕ)
    (h : ∀ d : ℕ, 0 < d → d ≤ q →
      let Z := (u:ℝ)/d
      let H := (K:ℝ)/d
      0 < Z ∧ |log (Z/X)| ≤ (log X) ^ (1/3 : ℝ) ∧ 100 ≤ H ∧
      log H ≤ (log X) ^ (1/1000 : ℝ) ∧ (q:ℝ) ≤ log H ∧ (log H) ^ (-4/5 : ℝ) ≤ R) :
    (∑ v ∈ Ico u (2*u), ‖win (wave (seqC X β) ((a:ℝ)/q)) K v‖) ≤
      q * (C * u * K * R) := by
  refine (sum_le_sum (fun v _ => separate β X hq a K v)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => C * u * K * R) ?_).trans ?_
  · intro b _
    let d := Nat.gcd b q
    have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hq
    have hdq := Nat.le_of_dvd hq (Nat.gcd_dvd_right b q)
    have hr : 0 < q/d := Nat.div_pos hdq hd
    have : NeZero (q/d) := ⟨hr.ne'⟩
    have hdx : (d:ℝ) ≤ √(log X) := (Nat.cast_le.mpr hdq).trans hx
    have he (v : ℕ) : (∑ n ∈ Ioc v (v+K), if b ≡ n [MOD q] then seqC X β n else 0) =
        subwin (fun n => if b/d ≡ n [MOD q/d] then seqC X β n else 0) d K v := by
      have t := rescale β X d (q/d) (b/d) K v hd hdx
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

lemma centered (hb₀ : 0 ≤ β) {X α : ℝ} {D N : ℕ} {B : ℝ}
    (h : ∀ g : ℕ → ℂ, g 1 = 1 → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) →
      (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b) →
      mass (wave g α) D N ≤ B) (hx : 0 < X) :
    mass (wave (seqC X β) α) D N ≤ 2 * B := by
  classical
  have hc := center_range X β hb₀ hx
  have h₁ := h (fun n => (F X β n:ℂ)) (by rw [F_one, Complex.ofReal_one])
    (by
      intro n _
      obtain ⟨hn,hu⟩ := F_range X β hb₀ n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      exact hu)
    (by
      intro a b ha hb hab
      rw [F_mul X β a b hab ha hb, Complex.ofReal_mul])
  have h₂ := h (fun _ => 1) rfl (by simp) (by simp)
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have he : win (wave (seqC X β) α) D v =
      win (wave (fun n => (F X β n:ℂ)) α) D v -
      (center X β:ℂ) * win (wave (fun _ => 1) α) D v := by
    unfold win wave seqC
    simp_rw [Complex.ofReal_sub, sub_mul, sum_sub_distrib, mul_sum, one_mul]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hc.2

variable {L X Y : ℝ} {D : ℕ}

lemma threshold (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X) :
    L ≤ √(log X) :=
  (Real.le_sqrt h.pos.le (Real.log_nonneg ((Real.one_le_exp (pow_nonneg h.pos.le _)).trans hx))).mpr
    ((pow_le_pow_right₀ h.one (by decide : 2 ≤ 3)).trans (h.Xbounds hx).2.2.2.2)

lemma major (hb₀ : 0 ≤ β) {C : ℝ} (hc : ChrBound β X C) (hC : 0 < C)
    (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X) (hy : X/2 ≤ Y) (hY : Y ≤ X * exp (200*L))
    (hd : exp (L ^ (199/200:ℝ)) / 2 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ exp (2*L))
    {N : ℕ} (hn : (N:ℝ) ≤ 2*Y) (α : ℝ) (q : ℕ) (hq : 1 ≤ q) (hQ : (q:ℝ) ≤ √(log (D:ℝ)))
    (a : ℤ) (he : |α - (a:ℝ)/q| ≤ (log (D:ℝ))^5 / D) :
    mass (wave (seqC X β) α) D N ≤ (8 + 6*C) * Y * D * loss L := by
  let K := lengthK L
  let J := N+D
  let freq := (a:ℝ)/q
  have hl := h.pos
  have hδ := h.loss_pos
  have hk : 0 < (K:ℝ) := h.logK.1
  have hp := (h.logD hd hD).1
  obtain ⟨hy1,hy2,hy3,_⟩ := h.Ybounds hx hy
  have hy0 : 0 < Y := by linarith
  have hj : (J:ℝ) ≤ 3*Y := by unfold J; push_cast; linarith
  obtain ⟨hq₁,hq₂⟩ := h.modulus hD hQ hp
  have hqX := hq₂.trans (threshold h hx)
  have hrat : mass (wave (seqC X β) freq) K J ≤ Y/L*K + 2*J*(C*K*loss L) := by
    refine combine (wave_le (w_le β hb₀ X (h.Xbounds hx).1) _) K J (Y/L) _ hy2 (by positivity) ?_
    intro u hu hu'
    have hu₁ := (Nat.cast_le.mpr hu').trans hj
    refine le_trans (dyadic β (R := L ^ (-76/100:ℝ)) hc hC hq hqX a K u ?_) ?_
    · intro d hdp hdq
      obtain ⟨hz,hZ⟩ := h.location hx hy hY hu hu₁ hdp ((Nat.cast_le.mpr hdq).trans hq₂)
      exact ⟨hz,hZ,h.duration hx hq₁ hdp hdq⟩
    · calc
        _ = (u:ℝ)*(C*K*(q * L ^ (-76/100:ℝ))) := by ring
        _ ≤ _ := by
          have ht := h.major_rate hq₁
          gcongr
  obtain ⟨hks,herr⟩ := h.short hd hD
  have herr' : 16 * |α-freq| * K ≤ loss L := by
    refine le_trans ?_ herr
    unfold freq K
    gcongr
  have hα := (compare_mass (w_le β hb₀ X (h.Xbounds hx).1) K J α freq _ h.loss_range.2 herr').trans
    (add_le_add hrat (le_refl _))
  have hsmall : mass (wave (seqC X β) α) K J ≤ (4+6*C)*Y*K*loss L := by
    refine hα.trans ?_
    have ht : Y/L ≤ Y*loss L := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left h.loss_range.1 hy0.le
    calc
      _ ≤ Y*loss L*K + 2*(3*Y)*(C*K*loss L) + (3*Y)*(K*loss L) := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hk
  refine (average (wave_le (w_le β hb₀ X (h.Xbounds hx).1) α) N D K).trans ?_
  calc
    _ ≤ 2*Y*(2*(D * loss L)*K) + D*((4+6*C)*Y*K*loss L) := by
      change (N:ℝ)*(2*K*K) + D * mass (wave (seqC X β) α) K J ≤ _
      change (K:ℝ) ≤ D * loss L at hks
      gcongr
    _ = _ := by ring

lemma minor (hb₀ : 0 ≤ β) {B : ℝ} (hb : MinorBound D B) (hB : 0 < B)
    (h : Large L) (hx : exp (L ^ (10000:ℕ)) ≤ X) (hy : X/2 ≤ Y)
    (hd : exp (L ^ (199/200:ℝ)) / 2 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ exp (2*L))
    {N : ℕ} (hn : Y ≤ N) (hn' : (N:ℝ) ≤ 2*Y) (α : ℝ) (hm : Minor D α) :
    mass (wave (seqC X β) α) D N ≤ 8*B * Y * D * loss L := by
  have hh : (D:ℝ) ≤ N := hD.trans ((h.Ybounds hx hy).2.2.1.trans hn)
  have hs := (h.Xbounds hx).1
  have hδ := h.loss_pos
  have hy0 : 0 < Y := by linarith [(h.Ybounds hx hy).1]
  have ha : mass (wave (seqC X β) α) D N ≤ 2*(B*N*D*(2*loss L)) := by
    refine centered β hb₀ ?_ hs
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
    (∑ v ∈ Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Icc 1 D, seqC X β (v+m) * phase (α*m)‖) ≤
      mass (wave (seqC X β) α) D (⌊Y⌋₊+1) := by
  refine le_trans (b := ∑ v ∈ Icc 1 ⌊Y⌋₊, ‖win (wave (seqC X β) α) D v‖) ?_ ?_
  · refine sum_le_sum fun v _ => ?_
    rw [win_shift]
    have he : (∑ m ∈ Icc 1 D, wave (seqC X β) α (v+m)) =
        (∑ m ∈ Icc 1 D, seqC X β (v+m) * phase (α*m)) * phase (α*v) := by
      rw [sum_mul]
      refine sum_congr rfl fun m _ => ?_
      unfold wave
      rw [Nat.cast_add,mul_add,add_comm (α * (v:ℝ)), phase_add, mul_assoc]
    rw [he,norm_mul,phase_norm,mul_one]
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    exact fun v hv => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hv).2)


end FourierCore
open FourierCore Filter
open PrefixFourier (mass wave loss Minor large_eventually)

theorem fourier (t : ℝ) (ht : 0 ≤ t) : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ X Y : ℝ, Real.exp (L ^ (10000 : ℕ)) ≤ X → X/2 ≤ Y → Y ≤ X * Real.exp (200*L) →
    ∀ D : ℕ, Real.exp (L ^ (199/200 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ Real.exp (2*L) → ∀ α : ℝ,
    let e : ℝ → ℂ := fun t => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    (∑ v ∈ Finset.Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Finset.Icc 1 D,
       seqC X t (v+m) * e (α * (m : ℝ))‖) ≤
       C * Y * (D : ℝ) * L ^ (-9/100 : ℝ)) := by
  classical
  obtain ⟨C, hC, hc⟩ := chars t (principal t ht)
    (nonprincipal t ht)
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
  refine (prefix_mass t X α Y D).trans ?_
  change mass (wave (seqC X t) α) D N ≤ (8+6*C+8*B)*Y*D*loss L
  by_cases hm : Minor D α
  · refine (minor t ht (hd₀ _ hd₁) hB h hx hy hd hD hn hn' α hm).trans ?_
    gcongr ?_ * Y * (D:ℝ) * loss L
    linarith
  · unfold Minor at hm
    push Not at hm
    obtain ⟨q,hq,hQ,k,hk⟩ := hm
    refine (major t ht (hx₀ _ hx₁) hC h hx hy hY hd hD hn' α q hq hQ k hk).trans ?_
    gcongr ?_ * Y * (D:ℝ) * loss L
    linarith

end OrdinaryPairInput
