import Conjectures.Erdos.P82.Part005

section SourceAngleRatio
namespace Bounty.Regular82.Angle
noncomputable section
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_deletion {t h r u : ℕ} (hu : u ≤ h) (hr : u ≤ r) (hh : h ≤ t) :
    (t-r).choose (h-u) ≤ t.choose h := by
  have h1 := Nat.choose_le_choose (h-u) (show t-r ≤ t-u by omega)
  have h2 := Nat.choose_le_choose (t-h) (show t-u ≤ t by omega)
  rw [Nat.choose_symm hh] at h2
  rw [← Nat.choose_symm (show h-u ≤ t-u by omega), show t-u-(h-u)=t-h by omega] at h1
  exact h1.trans h2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fair_ratio {t h r u : ℕ} (hu : u ≤ h) (hr : u ≤ r) (ht : h-u ≤ t-r)
    (hrt : r ≤ t) :
    0 ≤ B (1/2) (t-r) (h-u) / B (1/2) t h ∧
    B (1/2) (t-r) (h-u) / B (1/2) t h ≤ 2^r := by
  have hh : h ≤ t := by omega
  have hp := B_pos (p := 1/2) (by norm_num) (by norm_num) hh
  have hq := B_pos (p := 1/2) (by norm_num) (by norm_num) ht
  refine ⟨(div_pos hq hp).le, (div_le_iff₀ hp).mpr ?_⟩
  rw [fairB _ _ ht, fairB _ _ hh, show (2:ℝ)^t = 2^r * 2^(t-r) by
    rw [← pow_add, Nat.add_sub_of_le hrt]]
  have hc : (↑((t-r).choose (h-u)):ℝ) ≤ t.choose h := by exact_mod_cast choose_deletion hu hr hh
  field_simp
  exact hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loss (t : ℕ) : ℝ := 36 * √(t:ℝ) * (4/5:ℝ)^(t-3)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_nonneg (t : ℕ) : 0 ≤ loss t := by unfold loss; positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_bound {t h r u : ℕ} {p : ℝ} (ht : 0 < t) (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (he : p * t = h) (hr : r ≤ 3) (hu : u ≤ r) :
    (2*p)^u * (2*(1-p))^(r-u) * (4/5:ℝ)^(t-r) / (2 * B p t h) ≤ loss t := by
  have hh : h ≤ t := by exact_mod_cast (show (h:ℝ) ≤ t by nlinarith)
  have hb := B_pos (p := p) (by linarith) (by linarith) hh
  have hp' : 0 < p := by linarith
  have hq' : 0 < 1-p := by linarith
  have ha : (2*p)^u * (2*(1-p))^(r-u) ≤ 8 := by
    calc
      _ ≤ (2:ℝ)^u * 2^(r-u) := by gcongr <;> linarith
      _ = (2:ℝ)^r := by rw [← pow_add, Nat.add_sub_of_le hu]
      _ ≤ (2:ℝ)^3 := by gcongr <;> norm_num
      _ = 8 := by norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 8 * (4/5:ℝ)^(t-3) := mul_le_mul ha
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (by positivity) (by norm_num)
    _ ≤ _ := by
      unfold loss
      nlinarith only [mul_le_mul_of_nonneg_right (scale ht hp hq he).1
        (show 0 ≤ (4/5:ℝ)^(t-3) by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_loss {t h : ℕ} {p : ℝ} (ht : 0 < t) (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (he : p * t = h) :
    ‖M p t h 0 - 1‖ ≤ loss t := by
  have hh : h ≤ t := by exact_mod_cast (show (h:ℝ) ≤ t by nlinarith)
  exact (M_zero hp hq hh).trans (by simpa using
    (loss_bound (r := 0) (u := 0) ht hp hq he (by omega) le_rfl))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_diff {J : Type*} (s : Finset J) (f g : J → ℂ) (a : J → ℝ) {δ : ℝ}
    (hd : 0 ≤ δ) (ha : ∀ j, 1 ≤ a j) (hg : ∀ j, ‖g j‖ ≤ a j)
    (hf : ∀ j, ‖f j - g j‖ ≤ δ) :
    ‖(∏ j ∈ s, f j) - ∏ j ∈ s, g j‖ ≤
      s.card * δ * ((1+δ)^s.card * ∏ j ∈ s, a j) := by
  classical
  have h0 (j : J) : 0 ≤ a j := (norm_nonneg _).trans (hg j)
  have h1 (j : J) : ‖f j‖ ≤ (1 + δ) * a j := by
    apply (norm_le_insert' _ (g j)).trans
    nlinarith [hf j, hg j, mul_le_mul_of_nonneg_left (ha j) hd]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let A := (1+δ)^s.card * ∏ l ∈ s, a l
    have hA : 0 ≤ A := mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => h0 l)
    have h2 : ‖∏ l ∈ s, g l‖ ≤ (1+δ) * a j * A := by
      rw [norm_prod]
      apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hg l)).trans
      apply le_trans _ (le_mul_of_one_le_left hA (one_le_mul_of_one_le_of_one_le
        (by linarith) (ha j)))
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun l _ => h0 l)
        (one_le_pow₀ (by linarith))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj,
      Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, pow_succ,
      show f j * (∏ l ∈ s, f l) - g j * (∏ l ∈ s, g l) =
        f j * ((∏ l ∈ s, f l) - ∏ l ∈ s, g l) + (f j - g j) * (∏ l ∈ s, g l) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    apply (add_le_add
      (mul_le_mul (h1 j) ih (norm_nonneg _) ((norm_nonneg _).trans (h1 j)))
      (mul_le_mul (hf j) h2 (norm_nonneg _) hd)).trans_eq
    unfold A
    ring
end
end Bounty.Regular82.Angle
end SourceAngleRatio
section SourceFourierRows
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {Ω F I H J : Type*} [Fintype Ω] [Fintype H] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_sum (w : Ω → ℝ) (S : Ω → F) (s : F) (hs : 0 < mass w S s) :
    ∑ x, prior w S s x = 1 := by
  have h := cond_prior w S s (fun _ => 1)
  rw [cond, show slice w S s (fun _ => 1) = mass w S s from rfl, div_self hs.ne'] at h
  simpa using h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_pos (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (S : Ω → F) (s : F)
    (hs : 0 < mass w S s) (x : Ω) : 0 ≤ prior w S s x := by
  unfold prior
  refine div_nonneg ?_ hs.le
  split
  · exact hw _
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ratioProd (t : ℕ) (h : J → ℕ) (T : Finset J) (e : Ω → I ⊕ H → J → ℝ) (x : Ω) : ℝ :=
  ∏ j ∈ T, Angle.B (1/2) (t - Fintype.card H)
    (h j - (univ.filter fun i : H => e x (.inr i) j = 1).card) / Angle.B (1/2) t (h j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowError (t k u : ℕ) := k * Angle.loss t * ((1 + Angle.loss t)^k * 8^u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratios (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (S : Ω → F) (s : F) (hs : 0 < mass w S s)
    (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (e : Ω → I ⊕ H → J → ℝ)
    (p : J → ℝ) (t : ℕ) (h : J → ℕ) (T : Finset J)
    (hrow : ∀ x, ‖(∏ j, rowValue (fun j => Angle.M (p j) t (h j)) T
        (fun i => e x (.inr i)) j) - ↑(ratioProd t h T e x)‖ ≤
          rowError t (Fintype.card J) T.card) :
    ‖(∑ x, ((prior w S s x * f x : ℝ) : ℂ) *
       ∏ j, rowValue (fun j => Angle.M (p j) t (h j)) T (fun i => e x (.inr i)) j) -
      ↑(∑ x, prior w S s x * f x * ratioProd t h T e x)‖ ≤
        rowError t (Fintype.card J) T.card := by
  let R := rowError t (Fintype.card J) T.card
  rw [Complex.ofReal_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, prior w S s x * R := by
      refine sum_le_sum ?_
      intro x _
      have hp' := prior_pos w hw S s hs x
      rw [Complex.ofReal_mul _ (ratioProd _ _ _ _ _), ← mul_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp']
      refine mul_le_mul (mul_le_of_le_one_right hp' (hf x)) ?_ (norm_nonneg _) hp'
      exact hrow x
    _ = _ := by rw [← sum_mul, prior_sum w S s hs, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem numerator_cond (w : Ω → ℝ) (S : Ω → F) (s : F) (f : Ω → ℝ) (E : Ω → Prop) :
    (∑ x, eventWeight (prior w S s) E x * f x) =
      cond w S s (fun x => if E x then f x else 0) := by
  rw [cond_prior]
  refine sum_congr rfl ?_
  intro x _
  unfold eventWeight
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_control {p : ℝ} {t h : ℕ} (ht : 12 ≤ t)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (heq : p*t = h) :
    ‖Angle.M p t h 0‖ ≤ 1 + Angle.loss t := by
  refine (norm_le_norm_sub_add (Angle.M p t h 0) 1).trans ?_
  rw [norm_one, add_comm]
  exact add_le_add le_rfl (Angle.zero_loss (by omega) hp hq heq)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_control {p : ℝ} {t h l : ℕ} (ht : 12 ≤ t)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (heq : p*t = h)
    (hsmall : 240 * (|2*p-1| + 32/Real.sqrt t) ≤ 1/16) (hl : 0 < l) (hlt : l ≤ t) :
    ‖Angle.M p t h l‖ ≤ ((97/100:ℝ)^3) ^ l * (1/16) := by
  refine (Angle.M_pos (by omega) hp hq heq hl hlt).trans ?_
  have hpow : (9/10:ℝ) ^ l = (9/10:ℝ) ^ (l-1) * (9/10) := by
    rw [← pow_succ, Nat.sub_add_cancel hl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (9/10:ℝ) ≤ (97/100)^3) l)
    (by norm_num : (0:ℝ) ≤ 1/16))
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end
end Bounty.Regular82.Fourier
end SourceFourierRows
section SourceTransformCompare
namespace Bounty.Regular82.Transform
open Finset Bounty.Regular82.Fourier
open scoped Classical
noncomputable section
variable {I H L J Y X F : Type} [Fintype L] [Fintype I] [Fintype H] [Fintype Y]
    [AddCommMonoid F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RawBound (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F) (ε : J → Y → ℝ)
    (t : ℕ) (h : J → ℕ) (T : Finset J) (f : (H → Y) → ℝ) (b loss : ℝ) : Prop :=
  let π := prior (Spectrum.joint (splitLaw e μ)) (total p) s
  |(∑ x, eventWeight π (fun x => count ε x = h) x * restrictTest f x) / b -
    ∑ x, π x * restrictTest f x * ratioProd t h T (signs ε) x| ≤ loss
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem raw_relabel (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F) (ε : J → Y → ℝ)
    (t : ℕ) (h : J → ℕ) (T : Finset J) (f : (H → Y) → ℝ) (b loss : ℝ)
    (hraw : RawBound e μ p s ε t h T f b loss) :
    |(∑ x, eventWeight (prior (Spectrum.joint μ) (total p) s)
        (fun x => count ε x = h) x * f (pick e x)) / b -
      ∑ x, prior (Spectrum.joint μ) (total p) s x * f (pick e x) *
        testRatio t h T ε (pick e x)| ≤ loss := by
  rw [← numerator_relabel e μ p s ε h f, ← ratio_relabel e μ p s ε t h T f]
  exact hraw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem constant_bound (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F)
    (hs : 0 < mass (Spectrum.joint μ) (total p) s) (ε : J → Y → ℝ)
    (t : ℕ) (h : J → ℕ) (b η : ℝ) (hraw : RawBound e μ p s ε t h ∅ (fun _ => 1) b η) :
    |eventMass (prior (Spectrum.joint μ) (total p) s) (fun x => count ε x = h) / b - 1| ≤ η := by
  have ha := raw_relabel e μ p s ε t h ∅ (fun _ => 1) b η hraw
  simpa only [testRatio, prod_empty, mul_one, prior_sum _ _ _ hs, eventMass] using ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comparison {I₀ H₀ : Type} [Fintype I₀] [Fintype H₀]
    (e₀ : I₀ ⊕ H₀ ≃ L) (e : I ⊕ H ≃ L) (μ : L → Y → ℝ) (p : Y → F) (s : F)
    (hμ : ∀ i y, 0 ≤ μ i y) (hs : 0 < mass (Spectrum.joint μ) (total p) s)
    (ε : J → Y → ℝ) (t : ℕ) (h : J → ℕ) (T : Finset J) (f : (H → Y) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) {b η loss : ℝ} (hb : 0 < b) (hη : η < 1)
    (hden : RawBound e₀ μ p s ε t h ∅ (fun _ => 1) b η)
    (hnum : RawBound e μ p s ε t h T f b loss) :
    let π := prior (Spectrum.joint μ) (total p) s
    let E := fun x : L → Y => count ε x = h
    |eventMass π E / b - 1| ≤ η ∧ 0 < eventMass π E ∧
      (∃ x, E x ∧ 0 < π x) ∧
      |(∑ x, posterior π E x * f (pick e x)) -
        ∑ x, π x * f (pick e x) * testRatio t h T ε (pick e x)| ≤ η + loss := by
  intro π E
  have hd := constant_bound e₀ μ p s hs ε t h b η hden
  have hp := positive_mass π E hb hη hd
  refine ⟨hd, hp, possible π E hp, ?_⟩
  exact compare_post π (prior_pos _ (Spectrum.joint_nonneg μ hμ) _ _ hs) E
    (fun x => f (pick e x)) (fun x => testRatio t h T ε (pick e x))
    (fun x => hf _) hb hη hd (raw_relabel e μ p s ε t h T f b loss hnum)
variable [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Estimate (μ : Selection.Law (I → Y)) (x : J → X) (e : J → Y → ℝ)
    (h : J → ℕ) (loss : ℝ) (q : MarkedQC.Query J I X Y) : Prop :=
  Moment.Numerator μ (fun y => count e y = h) (Moment.scale (Fintype.card I) h) loss
    (fun y => q.f x (fun i => y i))
    (fun y => testRatio (Fintype.card I) h q.T e (fun i : ↥q.idx => y i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem query_estimate (μ : Selection.Law (I → Y)) (x : J → X) (e : J → Y → ℝ)
    (h : J → ℕ) (loss : ℝ) (q : MarkedQC.Query J I X Y)
    (ν : I → Y → ℝ) (p : Y → F) (s : F)
    (hμ : μ.wt = prior (Spectrum.joint ν) (total p) s)
    (hraw : RawBound q.split ν p s e (Fintype.card I) h q.T (q.f x)
      (Moment.scale (Fintype.card I) h) loss) :
    Estimate μ x e h loss q := by
  rw [Estimate, Moment.Numerator, hμ]
  exact raw_relabel q.split ν p s e (Fintype.card I) h q.T (q.f x) _ _ hraw
end
end Bounty.Regular82.Transform
end SourceTransformCompare
section SourceMomentInversion
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {V I J : Type} [Fintype I] [Fintype J] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Estimates (G : SimpleGraph V) (A : Bool → V → V → ZMod 2) (o : J → Bool)
    (bank : V → Prop) (μ : Law (I → V)) (x : J → V) (e : J → V → ℝ)
    (h : J → ℕ) (ε : ℝ) : Prop :=
  ∀ τ : Test I J,
    Numerator μ (fun y => Transform.count e y = h) (scale (Fintype.card I) h) ε
      (fun y => Test.value G A o bank τ x (fun i => y i))
      (testFactor h e (Test.idx τ) (Test.rows τ))
omit [Fintype I] [Fintype J] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_sign (A : Bool → V → V → ZMod 2) (o : J → Bool) (x : J → V)
    (e : J → V → ℝ) (he : ∀ j v, e j v = 1 ↔ A (o j) (x j) v ≠ 0)
    (y : I → V) (i : I) (j : J) :
    bits A o x y i j = if e j (y i) = 1 then 1 else 0 := by
  simp only [bits,refBit,he]
  by_cases hx : A (o j) (x j) (y i) = 0 <;> simp [hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem raw_constant {Ω : Type} [Fintype Ω] (μ : Law Ω)
    (C : Ω → Prop) (b ε : ℝ)
    (he : Numerator μ C b ε (fun _ => 1) (fun _ => 1)) :
    |Fourier.eventMass μ.wt C / b - 1| ≤ ε := by
  simpa only [Numerator, mul_one, μ.total, Fourier.eventMass] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tests_to_inversion (G : SimpleGraph V) (A : Bool → V → V → ZMod 2)
    (o : J → Bool) (bank : V → Prop) (μ : Law (I → V)) (x : J → V) (e : J → V → ℝ)
    (h : J → ℕ) {ε : ℝ} (he : ∀ j v, e j v = 1 ↔ A (o j) (x j) v ≠ 0)
    (hh : ∀ j, 0 < h j)
    (hcb : ∀ τ : Test I J, Transform.Estimate μ x e h ε (query G A o bank τ)) :
    |Fourier.eventMass μ.wt (countEvent (bits A o x) h) / scale (Fintype.card I) h - 1| ≤ ε ∧
    Inversion μ (countEvent (bits A o x) h) (scale (Fintype.card I) h) ε
      (Assembly.yAdj G id) (bits A o x) (fault bank) (mismatch G A o x) h := by
  let B := bits (I := I) A o x
  let C := countEvent B h
  let b := scale (Fintype.card I) h
  have hB := bits_sign (I := I) A o x e he
  have hests : Estimates G A o bank μ x e h ε := hcb
  unfold Estimates at hests
  rw [count_event_eq e B hB h] at hests
  have plain (τ : Test I J) (ht : Test.rows τ = ∅) :
      Numerator μ C b ε (fun y => Test.value G A o bank τ x (fun i => y i)) (fun _ => 1) := by
    have hv := hests τ
    rw [ht, factor_empty] at hv
    exact hv
  have single (τ : Test I J) (i : I) (j : J) (hi : Test.idx τ = {i}) (ht : Test.rows τ = {j}) :
      Numerator μ C b ε (fun y => Test.value G A o bank τ x (fun l => y l))
        (fun y => ratio (Fintype.card I) (h j) (B y i j)) := by
    have hv := hests τ
    have hfac : testFactor h e (Test.idx τ) (Test.rows τ) =
        fun y => ratio (Fintype.card I) (h j) (B y i j) := by
      rw [hi, ht, factor_single h e B hB hh]
    rw [hfac] at hv
    exact hv
  refine ⟨raw_constant μ C b ε (plain (.inl (.inl (.inl ()))) rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨i,l⟩|i)
    · have hv := plain (.inl (.inl (.inr (i,l)))) rfl
      have heq : eventTest (fault (I := I) bank (.inl (i,l))) =
          fun y => Test.value G A o bank (.inl (.inl (.inr (i,l)))) x (fun u => y u) := by
        funext y
        by_cases hs : i ≠ l ∧ y i = y l <;> simp [eventTest, fault, Test.value, hs]
      rw [heq]
      exact hv
    · exact plain (.inl (.inr (.inl i))) rfl
  · intro j i
    have hv := single (.inl (.inr (.inr (j,i)))) i j rfl rfl
    have heq : eventTest (mismatch G A o x j i) =
        fun y => Test.value G A o bank (.inl (.inr (.inr (j,i)))) x (fun u => y u) := by
      funext y
      by_cases hs : Pool.adj G (x j) (y i) ≠ A (o j) (x j) (y i) <;>
        simp [eventTest, mismatch, Test.value, hs]
    rw [heq]
    exact hv
  · intro i j
    exact single (.inr (.inl (.inl (i,j)))) i j rfl rfl
  · intro i j l hjl
    have hv := hests (.inr (.inl (.inr (i,j,l))))
    have hfac := factor_double h e B hB hh i j l hjl
    change Numerator μ C b ε (fun y => B y i j * B y i l)
      (testFactor h e {i} {j,l}) at hv
    rw [hfac] at hv
    exact hv
  · intro i l _
    exact plain (.inr (.inr (.inl (i,l)))) rfl
  · intro i l n _ _
    exact plain (.inr (.inr (.inr (i,l,n)))) rfl
end
end Moment
end Bounty.Regular82
end SourceMomentInversion
section SourceConditionTrim
namespace Bounty.Regular82.Condition
open Finset Pool
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_toFinset (S : Set V) : S.toFinset.card = S.ncard := by
  rw [← Set.ncard_coe_finset]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_one (S : Set V) : (∑ _x ∈ S.toFinset, (1 : ℝ)) = S.ncard := by
  rw [sum_const, nsmul_eq_mul, mul_one, card_toFinset]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_event (S : Set V) (P : V → Prop) :
    (∑ x ∈ S.toFinset, if P x then (1 : ℝ) else 0) = {x | x ∈ S ∧ P x}.ncard := by
  rw [← sum_filter]
  have e : S.toFinset.filter P = {x | x ∈ S ∧ P x}.toFinset := by ext; simp
  rw [e, sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem keep_card (S : Set V) (keep : V → Prop) (f : V → ℝ)
    (hf : ∀ x ∈ S, f x ≤ 1) (hbad : ∀ x ∈ S, ¬ keep x → f x ≤ 0) :
    ∑ x ∈ S.toFinset, f x ≤ ({x | x ∈ S ∧ keep x}.ncard : ℝ) := by
  rw [← sum_event]
  apply sum_le_sum
  intro x hx
  have hx' := Set.mem_toFinset.mp hx
  by_cases h : keep x
  · simpa [h] using hf x hx'
  · simpa [h] using hbad x hx' h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def eligible (S : Set V) (χ : V → ℝ) (bank : V → Prop) (risk : V → ℝ) (θ : ℝ) :=
  {x | x ∈ S ∧ χ x = 1 ∧ ¬bank x ∧ risk x ≤ θ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eligible_large (S : Set V) (χ : V → ℝ) (bank : V → Prop)
    (risk : V → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hχ : ∀ x ∈ S, χ x = 1 ∨ χ x = -1)
    (hbal : |∑ x ∈ S.toFinset, χ x| ≤ (S.ncard : ℝ) / 4)
    (hr : ∀ x ∈ S, 0 ≤ risk x)
    (hcost : (∑ x ∈ S.toFinset, if bank x then (1:ℝ) else 0) +
       (∑ x ∈ S.toFinset, risk x) / θ ≤ (S.ncard : ℝ) / 8) :
    (S.ncard : ℝ) / 4 ≤ ((eligible S χ bank risk θ).ncard : ℝ) := by
  let keep := fun x => χ x = 1 ∧ ¬bank x ∧ risk x ≤ θ
  let f := fun x => (1 + χ x) / 2 - (if bank x then (1:ℝ) else 0) - risk x / θ
  have hbank (x : V) : (0:ℝ) ≤ if bank x then 1 else 0 := by split <;> norm_num
  have h1 : ∀ x ∈ S, f x ≤ 1 := by
    intro x hx
    unfold f
    rcases hχ x hx with h|h <;> linarith [hbank x, div_nonneg (hr x hx) hθ.le]
  have h0 : ∀ x ∈ S, ¬keep x → f x ≤ 0 := by
    intro x hx h
    have hn := div_nonneg (hr x hx) hθ.le
    unfold f
    rcases hχ x hx with hp|hm
    · by_cases hb : bank x
      · rw [ite_eq_left hb]; linarith
      · have hbig : θ < risk x := lt_of_not_ge fun hh => h ⟨hp,hb,hh⟩
        linarith [hbank x, (one_lt_div hθ).mpr hbig]
    · linarith [hbank x]
  have hs := keep_card S keep f h1 h0
  unfold f at hs
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div, sum_add_distrib,
    sum_one] at hs
  change (S.ncard : ℝ) / 4 ≤ ({x | x ∈ S ∧ keep x}.ncard : ℝ)
  linarith [(abs_le.mp hbal).1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem markov_keep (S : Set V) (risk : V → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hr : ∀ x ∈ S, 0 ≤ risk x) :
    (S.ncard : ℝ) - (∑ x ∈ S.toFinset, risk x) / θ ≤
      ({x | x ∈ S ∧ risk x ≤ θ}.ncard : ℝ) := by
  rw [← sum_one, sum_div, ← sum_sub_distrib]
  apply keep_card
  · intro x hx
    exact sub_le_self _ (div_nonneg (hr x hx) hθ.le)
  · intro x _ hh
    exact sub_nonpos.mpr ((one_le_div hθ).mpr (lt_of_not_ge hh).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_family {I : Type} [Fintype I] (S : Set V) (risk : I → V → ℝ)
    (hr : ∀ i, ∀ x ∈ S, 0 ≤ risk i x) {θ a : ℝ} (hθ : 0 < θ)
    (hcost : ∀ i, ∑ x ∈ S.toFinset, risk i x ≤ a) :
    (S.ncard : ℝ) - Fintype.card I * a / θ ≤
      ({x | x ∈ S ∧ ∀ i, risk i x ≤ θ}.ncard : ℝ) := by
  let f := fun x => ∑ i, risk i x
  have hf : ∀ x ∈ S, 0 ≤ f x := fun x hx => sum_nonneg fun i _ => hr i x hx
  have hc : ∑ x ∈ S.toFinset, f x ≤ Fintype.card I * a := by
    unfold f
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun i _ => hcost i)
  have sub : {x | x ∈ S ∧ f x ≤ θ} ⊆ {x | x ∈ S ∧ ∀ i, risk i x ≤ θ} := by
    rintro x ⟨hx,ht⟩
    exact ⟨hx, fun i => (single_le_sum (s := univ) (f := fun j => risk j x)
      (fun j _ => hr j x hx) (mem_univ i)).trans ht⟩
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hc hθ.le) _).trans
    ((markov_keep S f hθ hf).trans (by exact_mod_cast Set.ncard_le_ncard sub))
end
end Bounty.Regular82.Condition
end SourceConditionTrim
section SourcePoolNorm
namespace Bounty.Regular82.Pool
open Real Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S T S' T' R : Set V}
  {A : V → V → ZMod 2} {K H : V → V → ℝ} {ε δ η r : ℝ}
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem RankLE.restrict (h : RankLE S T A r) (hs : S' ⊆ S) (ht : T' ⊆ T) :
    RankLE S' T' A r := by
  obtain ⟨d, hd, f, g, he⟩ := h
  exact ⟨d, hd, f, g, fun x hx y hy => he x (hs hx) y (ht hy)⟩
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem RankLE.mono (h : RankLE S T A r) (hr : r ≤ ε) : RankLE S T A ε := by
  obtain ⟨d, hd, hf⟩ := h
  exact ⟨d, hd.trans hr, hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_trim (hs : S' ⊆ S) (f : V → ℝ) (hf : ∀ x, x ∉ S' → f x = 0) :
    ∑ x ∈ S.toFinset, f x = ∑ x ∈ S'.toFinset, f x := by
  symm
  exact Finset.sum_subset (Set.toFinset_subset_toFinset.mpr hs)
    (fun x _ hx => hf x (by simpa using hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sq_trim (hs : S' ⊆ S) (f : V → ℝ) :
    (∑ x ∈ S.toFinset, (S'.indicator f x)^2) = ∑ x ∈ S'.toFinset, (f x)^2 := by
  rw [sum_trim hs _ (by intro x hx; simp [hx])]
  exact Finset.sum_congr rfl fun x hx => by simp [Set.mem_toFinset.mp hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem NormLE.restrict (h : NormLE S T K ε) (hs : S' ⊆ S) (ht : T' ⊆ T)
    (hb : ε * √(S.ncard * (T.ncard : ℝ)) ≤ η * √(S'.ncard * (T'.ncard : ℝ))) :
    NormLE S' T' K η := by
  intro f g
  have h₁ := h (S'.indicator f) (T'.indicator g)
  rw [sq_trim hs, sq_trim ht] at h₁
  have he : (∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset,
      S'.indicator f x * K x y * T'.indicator g y) =
      (∑ x ∈ S'.toFinset, ∑ y ∈ T'.toFinset, f x * K x y * g y) := by
    rw [sum_trim hs _ (by intro x hx; simp [hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [sum_trim ht _ (by intro y hy; simp [hy])]
    exact Finset.sum_congr rfl fun y hy => by
      simp [Set.mem_toFinset.mp hx, Set.mem_toFinset.mp hy]
  rw [he] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)) (sqrt_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem NormLE.mono (h : NormLE S T K ε) (he : ε ≤ η) :
    NormLE S T K η :=
  h.restrict (Set.Subset.refl _) (Set.Subset.refl _) (mul_le_mul_of_nonneg_right he (sqrt_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem NormLE.add (h : NormLE S T K ε) (h' : NormLE S T H η) :
    NormLE S T (fun x y => K x y + H x y) (ε + η) := by
  intro f g
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (h f g) (h' f g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normLE_of_sq (hε : 0 ≤ ε)
    (h : (∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, K x y ^ 2) ≤ ε^2 * S.ncard * T.ncard) :
    NormLE S T K ε := by
  intro f g
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (S.toFinset ×ˢ T.toFinset)
    (fun p => K p.1 p.2) (fun p => f p.1 * g p.2)
  simp only [Finset.sum_product, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul] at hc
  have he : (∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, f x * K x y * g y) =
      ∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, K x y * (f x * g y) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact hc.trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem NormLE.actual (h : NormLE S T (sign A) ε) (hδ : 0 ≤ δ)
    (he : MeanLE G S T A δ) : NormLE S T (actualSign G) (ε + 2 * √δ) := by
  have hd : NormLE S T (fun x y => actualSign G x y - sign A x y) (2 * √δ) := by
    apply normLE_of_sq (by positivity)
    have he' : ∀ x y, (actualSign G x y - sign A x y)^2 ≤ 4 * error G A x y := by
      intro x y
      unfold actualSign sign error
      by_cases ha : adj G x y = A x y
      · simp [ha]
      · rw [ite_eq_right ha]
        split_ifs <;> norm_num
    calc
      _ ≤ ∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, 4 * error G A x y :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => he' x y
      _ = 4 * (∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, error G A x y) := by
        simp only [Finset.mul_sum]
      _ ≤ 4 * (δ * S.ncard * T.ncard) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by rw [mul_pow, Real.sq_sqrt hδ]; ring
  simpa only [add_sub_cancel] using h.add hd
end
end Bounty.Regular82.Pool
end SourcePoolNorm
section SourcePoolTrim
namespace Bounty.Regular82.Pool
open Real Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S T S' T' R : Set V}
  {A : V → V → ZMod 2} {K H : V → V → ℝ} {ε δ η r : ℝ}
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem error_nonneg (G : SimpleGraph V) (A : V → V → ZMod 2) (x y : V) :
    0 ≤ error G A x y := by unfold error; split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ncard_mono (h : S ⊆ T) : (S.ncard : ℝ) ≤ (T.ncard : ℝ) := by
  exact_mod_cast Set.ncard_le_ncard h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sdiff_size (S T : Set V) :
    (S.ncard : ℝ) ≤ ((S \ T).ncard : ℝ) + T.ncard := by
  exact_mod_cast Set.ncard_le_ncard_sdiff_add_ncard S T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sides (hs : 2 ≤ S.ncard) (ht : 2 ≤ T.ncard) :
    ∃ S' T' : Set V, S' ⊆ S ∧ T' ⊆ T ∧ Disjoint S' T' ∧
      (S.ncard : ℝ) ≤ 3 * S'.ncard ∧ (T.ncard : ℝ) ≤ 3 * T'.ncard := by
  rcases le_total S.ncard T.ncard with h|h
  · obtain ⟨U,hU,eU⟩ := Set.exists_subset_card_eq (show S.ncard / 2 ≤ S.ncard by omega)
    refine ⟨U,T \ U,hU,Set.sdiff_subset,Set.disjoint_left.mpr (fun x hx h' => h'.2 hx),?_,?_⟩
    · exact_mod_cast (show S.ncard ≤ 3 * U.ncard by omega)
    · have := Set.ncard_le_ncard_sdiff_add_ncard T U
      exact_mod_cast (show T.ncard ≤ 3 * (T \ U).ncard by omega)
  · obtain ⟨U,hU,eU⟩ := Set.exists_subset_card_eq (show T.ncard / 2 ≤ T.ncard by omega)
    refine ⟨S \ U,U,Set.sdiff_subset,hU,Set.disjoint_left.mpr (fun x hx => hx.2),?_,?_⟩
    · have := Set.ncard_le_ncard_sdiff_add_ncard S U
      exact_mod_cast (show S.ncard ≤ 3 * (S \ U).ncard by omega)
    · exact_mod_cast (show T.ncard ≤ 3 * U.ncard by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MeanLE.restrict (h : MeanLE G S T A δ) (hs : S' ⊆ S) (ht : T' ⊆ T)
    (hb : δ * S.ncard * T.ncard ≤ η * S'.ncard * T'.ncard) : MeanLE G S' T' A η := by
  refine le_trans ?_ (le_trans h hb)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Set.toFinset_subset_toFinset.mpr hs)
    (fun x _ _ => Finset.sum_nonneg fun y _ => error_nonneg G A x y))
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Set.toFinset_subset_toFinset.mpr ht) (fun y _ _ => error_nonneg G A x y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem RefSplit.disjoint {s t : ℝ} (h : RefSplit G R s t r δ)
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hδ : 0 ≤ δ) :
    ∃ S T : Set V, S ⊆ R ∧ T ⊆ R ∧ Disjoint S T ∧ s ≤ 3 * S.ncard ∧ t ≤ 3 * T.ncard ∧
      ∃ A : V → V → ZMod 2, RankLE S T A r ∧ MeanLE G S T A (9 * δ) := by
  obtain ⟨S,T,hS,hT,hs',ht',A,hr,he⟩ := h
  obtain ⟨S',T',hU,hW,hd,h₁,h₂⟩ := sides
    (show 2 ≤ S.ncard by exact_mod_cast hs.trans hs')
    (show 2 ≤ T.ncard by exact_mod_cast ht.trans ht')
  refine ⟨S',T',hU.trans hS,hW.trans hT,hd,hs'.trans h₁,ht'.trans h₂,A,
    hr.restrict hU hW,he.restrict hU hW ?_⟩
  calc
    _ ≤ δ * (3 * S'.ncard) * (3 * T'.ncard) := by gcongr
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_bad (S : Set V) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hδ : 0 < δ) (he : (∑ x ∈ S.toFinset, f x) ≤ δ * (η * S.ncard)) :
    ({x | x ∈ S ∧ δ < f x}.ncard : ℝ) ≤ η * S.ncard := by
  let B := {x | x ∈ S ∧ δ < f x}
  have hb : B ⊆ S := fun _ hx => hx.1
  apply le_of_mul_le_mul_left _ hδ
  calc
    δ * B.ncard = ∑ _x ∈ B.toFinset, δ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', mul_comm]
    _ ≤ ∑ x ∈ B.toFinset, f x :=
      Finset.sum_le_sum fun x hx => (Set.mem_toFinset.mp hx).2.le
    _ ≤ ∑ x ∈ S.toFinset, f x := Finset.sum_le_sum_of_subset_of_nonneg
      (Set.toFinset_subset_toFinset.mpr hb) (fun x _ _ => hf x)
    _ ≤ _ := he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MeanLE.trim (h : MeanLE G S T A δ) (hs : 0 < (S.ncard : ℝ))
    (hη : 0 < η) (he : 2 * δ ≤ η) :
    ∃ U ⊆ T, (T.ncard : ℝ) ≤ 2 * U.ncard ∧ ColLE G S U A η := by
  let f y := ∑ x ∈ S.toFinset, error G A x y
  let B := {y | y ∈ T ∧ η * S.ncard < f y}
  have hb : (B.ncard : ℝ) ≤ 1/2 * T.ncard := by
    apply small_bad T f (fun y => Finset.sum_nonneg fun x _ => error_nonneg G A x y)
      (mul_pos hη hs)
    unfold f
    rw [Finset.sum_comm]
    have hd : δ ≤ η / 2 := by linarith
    exact le_trans h (calc
      _ ≤ η / 2 * S.ncard * T.ncard := by gcongr
      _ = _ := by ring)
  refine ⟨T \ B,Set.sdiff_subset,?_,fun y hy => le_of_not_gt fun hy' => hy.2 ⟨hy.1,hy'⟩⟩
  linarith [sdiff_size T B]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ColLE.mean (h : ColLE G S T A δ) (ht : T' ⊆ T) :
    MeanLE G S T' A δ := by
  unfold MeanLE
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _y ∈ T'.toFinset, δ * S.ncard :=
      Finset.sum_le_sum fun y hy => h y (ht (Set.mem_toFinset.mp hy))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ColLE.restrict (h : ColLE G S T A η) (hs : S' ⊆ S) (ht : T' ⊆ T)
    (he : η * S.ncard ≤ δ * S'.ncard) : ColLE G S' T' A δ := by
  intro y hy
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Set.toFinset_subset_toFinset.mpr hs) (fun x _ _ => error_nonneg G A x y))
    ((h y (ht hy)).trans he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ColLE.trim {m : ℕ} (h : ColLE G S T A (δ/8)) (hδ : 0 < δ)
    (hm : m ≤ 3) (Q : Fin m → Set V)
    (hq : ∀ i, Q i ⊆ T) (hs : ∀ i, 0 < ((Q i).ncard : ℝ)) :
    ∃ U ⊆ S, (S.ncard : ℝ) ≤ 2 * U.ncard ∧ ∀ i, RowLE G U (Q i) A δ ∧ ColLE G U (Q i) A δ := by
  let f i x := ∑ y ∈ (Q i).toFinset, error G A x y
  let B i := {x | x ∈ S ∧ δ * (Q i).ncard < f i x}
  have hb : ∀ i, ((B i).ncard : ℝ) ≤ 1/8 * S.ncard := by
    intro i
    apply small_bad S (f i) (fun x => Finset.sum_nonneg fun y _ => error_nonneg G A x y)
      (mul_pos hδ (hs i))
    exact le_trans (h.mean (hq i)) (by apply le_of_eq; ring)
  let U := S \ ⋃ i, B i
  have hU : U ⊆ S := Set.sdiff_subset
  have hsize : (S.ncard : ℝ) ≤ 2 * U.ncard := by
    have hsum : ((⋃ i, B i).ncard : ℝ) ≤ 1/2 * S.ncard := by
      calc
        _ ≤ ∑ i, ((B i).ncard : ℝ) := by exact_mod_cast Set.ncard_iUnion_le_of_fintype B
        _ ≤ ∑ _i : Fin m, 1/8 * (S.ncard : ℝ) := Finset.sum_le_sum fun i _ => hb i
        _ = (m : ℝ) * (1/8 * S.ncard) := by simp
        _ ≤ 3 * (1/8 * (S.ncard : ℝ)) := by gcongr; exact_mod_cast hm
        _ ≤ _ := by linarith [(show 0 ≤ (S.ncard : ℝ) by positivity)]
    unfold U
    linarith [sdiff_size S (⋃ i, B i)]
  refine ⟨U,hU,hsize,fun i => ⟨?_,?_⟩⟩
  · intro x hx
    exact le_of_not_gt fun hx' => hx.2 (Set.mem_iUnion.mpr ⟨i,hx.1,hx'⟩)
  · apply h.restrict hU (hq i)
    calc
      _ ≤ δ/8 * (2 * U.ncard) := by gcongr
      _ ≤ δ * U.ncard := by nlinarith [mul_nonneg hδ.le (show 0 ≤ (U.ncard : ℝ) by positivity)]
end
end Bounty.Regular82.Pool
end SourcePoolTrim
section SourceConditionClasses
namespace Bounty.Regular82.Condition
open Finset Pool Function Real
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T R : Set V}
  {A : V → V → ZMod 2} {δ θ v ε : ℝ} {m : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_rows (h : MeanLE G S T A δ) (ht : 0 < (T.ncard : ℝ))
    (hθ : 0 < θ) (hδ : 2 * δ ≤ θ) :
    ∃ U ⊆ S, (S.ncard : ℝ) / 2 ≤ U.ncard ∧ RowLE G U T A θ := by
  let f := fun x => ∑ y ∈ T.toFinset, error G A x y
  have hf : ∀ x ∈ S, 0 ≤ f x := fun x _ => sum_nonneg fun y _ => error_nonneg G A x y
  refine ⟨{x | x ∈ S ∧ f x ≤ θ * T.ncard}, fun _ hx => hx.1, ?_, fun _ hx => hx.2⟩
  refine le_trans ?_ (markov_keep S f (mul_pos hθ ht) hf)
  have hcost : (∑ x ∈ S.toFinset, f x) / (θ * T.ncard) ≤ (S.ncard : ℝ) / 2 := by
    rw [div_le_iff₀ (mul_pos hθ ht)]
    exact le_trans h (calc
      _ ≤ θ / 2 * S.ncard * T.ncard := by gcongr; linarith
      _ = _ := by ring)
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_columns (h : RowLE G S T A θ)
    (Q : Fin m → Set V) (hQ : ∀ i, Q i ⊆ S)
    (hsize : ∀ i, 0 < ((Q i).ncard : ℝ))
    (hv : 0 < v) (hθ : 2 * m * θ ≤ v) :
    ∃ W ⊆ T, (T.ncard : ℝ) / 2 ≤ W.ncard ∧ ∀ i, ColLE G (Q i) W A v := by
  let f := fun i y => (∑ x ∈ (Q i).toFinset, error G A x y) / (Q i).ncard
  have hf : ∀ i, ∀ y ∈ T, 0 ≤ f i y :=
    fun i y _ => div_nonneg (sum_nonneg fun x _ => error_nonneg G A x y) (hsize i).le
  have hc (i : Fin m) : ∑ y ∈ T.toFinset, f i y ≤ θ * T.ncard := by
    unfold f
    rw [← sum_div, div_le_iff₀ (hsize i), sum_comm]
    calc
      _ ≤ ∑ _x ∈ (Q i).toFinset, θ * T.ncard :=
        sum_le_sum fun x hx => h x (hQ i (Set.mem_toFinset.mp hx))
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', mul_comm]
  refine ⟨{y | y ∈ T ∧ ∀ i, f i y ≤ v}, fun _ hy => hy.1, ?_, ?_⟩
  · refine le_trans ?_ (trim_family T f hf hv hc)
    rw [Fintype.card_fin]
    have hcost : m * (θ * T.ncard) / v ≤ (T.ncard : ℝ) / 2 := by
      rw [div_le_iff₀ hv]
      linarith only [mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α := ℝ) T.ncard)]
    linarith
  · exact fun i _ hy => (div_le_iff₀ (hsize i)).mp (hy.2 i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Classes (G : SimpleGraph V) (S : Set V) (Q : Fin m → Set V) (size ε : ℝ) : Prop :=
  (∀ i, Q i ⊆ S) ∧ (∀ i, size ≤ ((Q i).ncard : ℝ)) ∧
  Pairwise (Disjoint on Q) ∧ ∀ i j, i < j → NormLE (Q i) (Q j) (actualSign G) ε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_crop {k : ℕ} {a : ℝ} (h : Ordinary G S k a ε) (hm : m ≤ k) :
    Ordinary G S m a ε := by
  obtain ⟨Q, hQ, hs, hd, hp⟩ := h
  let j : Fin m → Fin k := Fin.castLE hm
  refine ⟨fun i => Q (j i), fun i => hQ _, fun i => hs _, ?_, ?_⟩
  · intro i l hil
    exact hd (show j i ≠ j l from fun he => hil (Fin.ext (congrArg (@Fin.val k) he)))
  · intro i l hil
    exact hp (j i) (j l) hil
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_sides {a s η ξ : ℝ} (hS : S ⊆ R) (hT : T ⊆ R)
    (hs : 0 < s) (hsS : s ≤ (S.ncard : ℝ) / 2) (hsT : s ≤ (T.ncard : ℝ) / 2)
    (ha : 0 < a)
    (gp : ∀ U ⊆ R, s ≤ (U.ncard : ℝ) → Ordinary G U m (a * U.ncard) ε)
    (hedit : MeanLE G S T A δ) (hθ : 0 < θ) (hδ : 2 * δ ≤ θ)
    (hv : 0 < v) (hb : 2 * m * θ ≤ v)
    (hop : NormLE S T (sign A) ξ) (hη : 0 ≤ η)
    (hn : ξ * √(S.ncard * (T.ncard : ℝ)) ≤
      η * √((a * (S.ncard / 2)) * (a * (T.ncard / 2)))) (hfit : η + 2 * √v ≤ ε) :
    ∃ Q P : Fin m → Set V,
      Classes G S Q (a * (S.ncard / 2)) ε ∧ Classes G T P (a * (T.ncard / 2)) ε ∧
      ∀ i j, NormLE (Q i) (P j) (actualSign G) ε := by
  obtain ⟨U,hU,hsU,hr⟩ := trim_rows hedit (by linarith) hθ hδ
  obtain ⟨Q,hQ,hq,hdq,hpq⟩ := gp U (hU.trans hS) (hsS.trans hsU)
  have hq' (i : Fin m) := (mul_le_mul_of_nonneg_left hsU ha.le).trans (hq i)
  have hpos (i : Fin m) := (mul_pos ha (hs.trans_le hsS)).trans_le (hq' i)
  obtain ⟨W,hW,hsW,hc⟩ := trim_columns hr Q hQ hpos hv hb
  obtain ⟨P,hP,hp,hdp,hpp⟩ := gp W (hW.trans hT) (hsT.trans hsW)
  have hp' (i : Fin m) := (mul_le_mul_of_nonneg_left hsW ha.le).trans (hp i)
  refine ⟨Q,P,⟨fun i => (hQ i).trans hU,hq',hdq,hpq⟩,
    ⟨fun i => (hP i).trans hW,hp',hdp,hpp⟩,?_⟩
  intro i j
  have norm : NormLE (Q i) (P j) (sign A) η := by
    apply hop.restrict ((hQ i).trans hU) ((hP j).trans hW)
    refine hn.trans ?_
    gcongr
    · exact hq' i
    · exact hp' j
  exact (norm.actual hv.le ((hc i).mean (hP j))).mono hfit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quarter_pair {U W : Set V} (hU : U ⊆ S) (hW : W ⊆ T)
    (hs : (S.ncard : ℝ) / 4 ≤ U.ncard) (ht : (T.ncard : ℝ) / 4 ≤ W.ncard)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (he : MeanLE G S T A δ) (hop : NormLE S T (sign A) ε) :
    MeanLE G U W A (16 * δ) ∧ NormLE U W (sign A) (4 * ε) := by
  have h : (S.ncard : ℝ) * T.ncard ≤ 16 * (U.ncard * (W.ncard : ℝ)) := by
    calc
      _ ≤ (4 * (U.ncard : ℝ)) * (4 * W.ncard) := by gcongr <;> linarith
      _ = _ := by ring
  constructor
  · exact he.restrict hU hW (by linarith only [mul_le_mul_of_nonneg_left h hδ])
  · apply hop.restrict hU hW
    have h' := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
      show √(16:ℝ) = 4 by norm_num] at h'
    linarith only [mul_le_mul_of_nonneg_left h' hε]
end
end Bounty.Regular82.Condition
end SourceConditionClasses
section SourceCondition
namespace Bounty.Regular82.Condition
open Finset Selection
open scoped Classical
noncomputable section
variable {X W S : Type} [Fintype X] [Fintype W] [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def atom (μ : Law X) (key : X → W) (z : W) : ℝ :=
  μ.prob fun x => key x = z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def restricted (μ : Law X) (key : X → W) (f : X → ℝ) (z : W) : ℝ :=
  μ.mean fun x => if key x = z then f x else 0
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_nonneg (μ : Law X) (key : X → W) (z : W) : 0 ≤ atom μ key z :=
  μ.prob_nonneg _
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_pos (μ : Law X) (key : X → W) {x : X} (hx : 0 < μ.wt x) :
    0 < atom μ key (key x) := by
  unfold atom Law.prob Law.mean
  apply sum_pos'
  · intro y _
    by_cases hy : key y = key x <;> simp [hy, μ.nonneg y]
  · exact ⟨x, mem_univ _, by simpa using hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_restricted (μ : Law X) (key : X → W) (f : X → ℝ) :
    ∑ z, restricted μ key f z = μ.mean f := by
  unfold restricted
  rw [← Law.mean_sum]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_atom (μ : Law X) (key : X → W) :
    ∑ z, atom μ key z = 1 := by
  simpa only [Law.mean_const, atom, Law.prob, restricted] using
    sum_restricted μ key (fun _ => 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_observable (μ : Law X) (key : X → W) (f : W → ℝ) :
    μ.mean (fun x => f (key x)) = ∑ z, atom μ key z * f z := by
  rw [← sum_restricted μ key]
  apply sum_congr rfl
  intro z _
  unfold atom Law.prob restricted
  rw [← Law.mean_mul]
  apply congrArg μ.mean
  funext x
  by_cases h : key x = z <;> simp [h]
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_given_eq (μ : Law X) (key : X → W) (f : X → ℝ) (z : W)
    (h : 0 < atom μ key z) :
    (μ.given (fun x => key x = z) h).mean f = restricted μ key f z / atom μ key z := by
  unfold restricted Law.mean
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  by_cases e : key x = z <;> simp [Law.given, atom, e, div_mul_eq_mul_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def posterior (μ : Law X) (key : X → W) (f : X → ℝ) (z : W) : ℝ :=
  restricted μ key f z / atom μ key z
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_nonneg (μ : Law X) (key : X → W) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (z : W) : 0 ≤ restricted μ key f z :=
  μ.mean_nonneg fun x => by split; exact hf x; exact le_rfl
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem posterior_nonneg (μ : Law X) (key : X → W) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (z : W) : 0 ≤ posterior μ key f z :=
  div_nonneg (restricted_nonneg μ key f hf z) (atom_nonneg μ key z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cancel_mass_le {a b : ℝ} (hb : 0 ≤ b) : a * (b / a) ≤ b := by
  by_cases ha : a = 0
  · simpa [ha] using hb
  · exact le_of_eq (mul_div_cancel₀ b ha)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_posterior_le (μ : Law X) (key : X → W) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    μ.mean (fun x => posterior μ key f (key x)) ≤ μ.mean f := by
  rw [mean_observable μ key, ← sum_restricted μ key f]
  exact sum_le_sum fun z _ => cancel_mass_le (restricted_nonneg μ key f hf z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def inverseAtom (μ : Law X) (word : X → W) (total : X → S) (z : W × S) : ℝ :=
  atom μ word z.1 / atom μ (fun x => (word x, total x)) z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_inverse_le (μ : Law X) (word : X → W) (total : X → S) :
    μ.mean (fun x => inverseAtom μ word total (word x, total x)) ≤ Fintype.card S := by
  let key := fun x => (word x, total x)
  rw [mean_observable μ key (inverseAtom μ word total)]
  calc
    _ ≤ ∑ z : W × S, atom μ word z.1 :=
      sum_le_sum fun z _ => cancel_mass_le (atom_nonneg μ word z.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [← mul_sum, sum_atom]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem below_one (μ : Law X) (f : X → ℝ) (h : μ.mean f < 1) :
    ∃ x, 0 < μ.wt x ∧ f x < 1 := by
  by_contra! hf
  apply h.not_ge
  rw [← μ.total]
  apply sum_le_sum
  intro x _
  by_cases hx : 0 < μ.wt x
  · exact le_mul_of_one_le_right hx.le (hf x hx)
  · simp [le_antisymm (le_of_not_gt hx) (μ.nonneg x)]
end
end Bounty.Regular82.Condition
end SourceCondition
section SourceConditionOperator
namespace Bounty.Regular82.Condition
open Finset Selection Pool Real
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype V] [Fintype W]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def onSet (S : Set V) (h : S.Nonempty) : Law V :=
  let hp := Trace.uniform_prob S.toFinset (by simpa using h)
  ⟨Trace.uniform S.toFinset, hp.1, hp.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem onSet_mean (S : Set V) (h : S.Nonempty) (f : V → ℝ) :
    (onSet S h).mean f = (∑ x ∈ S.toFinset, f x) / S.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  exact Trace.uniform_sum _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem size_pos {S : Set V} (h : S.Nonempty) : 0 < (S.ncard : ℝ) := by
  rw [Set.ncard_eq_toFinset_card']
  exact_mod_cast Finset.card_pos.mpr (show S.toFinset.Nonempty by simpa using h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flat_atom [DecidableEq W] (S : Set V) (h : S.Nonempty) (word : V → W)
    {δ : ℝ} (hflat : Trace.Flat S.toFinset word δ) (w : W) :
    1 - δ ≤ atom (onSet S h) word w * Fintype.card W ∧
    atom (onSet S h) word w * Fintype.card W ≤ 1 + δ := by
  have he : atom (onSet S h) word w = ∑ x with word x = w, Trace.uniform S.toFinset x := by
    unfold atom Law.prob Law.mean
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : word x = w <;> simp [hx, onSet]
  rw [he]
  exact hflat.prob (by simpa using h) w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem operator_sq {S T : Set V} {K : V → V → ℝ} {ε : ℝ}
    (hop : NormLE S T K ε) (f : V → ℝ) (hf : ∀ x ∈ S, f x ^ 2 ≤ 1) :
    (∑ y ∈ T.toFinset, (∑ x ∈ S.toFinset, f x * K x y)^2) ≤
        ε ^ 2 * (S.ncard : ℝ) ^ 2 * T.ncard := by
  let u := fun y => ∑ x ∈ S.toFinset, f x * K x y
  let a := ∑ y ∈ T.toFinset, u y ^ 2
  have e : (∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, f x * K x y * u y) = a := by
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_mul]
    exact (sq (u y)).symm
  have h := hop f u
  rw [e] at h
  have hn : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg hn] at h
  have hs : ∑ x ∈ S.toFinset, f x ^ 2 ≤ (S.ncard : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ S.toFinset, (1:ℝ) := sum_le_sum fun x hx => hf x (Set.mem_toFinset.mp hx)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card']
  change a ≤ _
  rcases hn.eq_or_lt with hzero|hp
  · rw [← hzero]; positivity
  apply le_of_mul_le_mul_right _ hp
  have hs' := pow_le_pow_left₀ hn h 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hs'
  rw [← sq]
  refine hs'.trans ?_
  calc
    _ ≤ ε ^ 2 * (S.ncard * (T.ncard : ℝ)) * S.ncard * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hn
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem operator_uniform {S T : Set V} (hs : S.Nonempty) (ht : T.Nonempty)
    {K : V → V → ℝ} {ε : ℝ} (hop : NormLE S T K ε)
    (f : V → ℝ) (hf : ∀ x ∈ S, f x ^ 2 ≤ 1) :
    (onSet T ht).mean (fun y => ((onSet S hs).mean fun x => f x * K x y) ^ 2) ≤ ε ^ 2 := by
  rw [onSet_mean, div_le_iff₀ (size_pos ht)]
  simp_rw [onSet_mean, div_pow]
  rw [← sum_div, div_le_iff₀ (pow_pos (size_pos hs) 2)]
  exact (operator_sq hop f hf).trans_eq (by ring)
end
end Bounty.Regular82.Condition
end SourceConditionOperator
section SourceSpectrumOperator
namespace Bounty.Regular82.Spectrum
open Finset Function
open scoped Classical
noncomputable section
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def energy (μ : X → ℝ) (f : X → ℝ) : ℝ := ∑ x, μ x * f x ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def act (ν : Y → ℝ) (U : X → Y → ℝ) (f : Y → ℝ) (x : X) : ℝ :=
  ∑ y, ν y * (U x y * f y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def op (μ : X → ℝ) (ν : Y → ℝ) (U : X → Y → ℝ) (R : ℝ) : Prop :=
  ∀ f, energy μ (act ν U f) ≤ R * energy ν f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_nonneg (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : X → ℝ) :
    0 ≤ energy μ f := sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_le_one (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hn : ∑ x, μ x = 1)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) : energy μ f ≤ 1 := by
  refine le_trans (sum_le_sum fun x _ => ?_) hn.le
  exact mul_le_of_le_one_right (hμ x) (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_cs (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f g : X → ℝ) :
    (∑ x, μ x * (f x * g x)) ^ 2 ≤ energy μ f * energy μ g := by
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
    (fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
    (fun _ _ => by ring_nf; exact le_rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op.transpose {μ : X → ℝ} {ν : Y → ℝ} {U : X → Y → ℝ} {R : ℝ}
    (h : op μ ν U R) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hr : 0 ≤ R) :
    op ν μ (fun y x => U x y) R := by
  intro g
  let f := act μ (fun y x => U x y) g
  change energy ν f ≤ _
  have he : energy ν f = ∑ x, μ x * (g x * act ν U f x) := by
    unfold energy
    simp_rw [sq]
    conv_lhs => arg 2; ext y; arg 2; rhs; unfold f act
    simp_rw [act, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  rcases (energy_nonneg ν hν f).eq_or_lt with hzero | hp
  · rw [← hzero]
    exact mul_nonneg hr (energy_nonneg μ hμ g)
  apply le_of_mul_le_mul_right _ hp
  calc
    energy ν f * energy ν f = (∑ x, μ x * (g x * act ν U f x))^2 := by rw [← he, sq]
    _ ≤ energy μ g * energy μ (act ν U f) := weighted_cs μ hμ _ _
    _ ≤ energy μ g * (R * energy ν f) :=
      mul_le_mul_of_nonneg_left (h f) (energy_nonneg μ hμ _)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op.reweight {μ μ' : X → ℝ} {ν : Y → ℝ} {U : X → Y → ℝ} {R D : ℝ}
    (h : op μ ν U R) (hd : 0 ≤ D) (hμ : ∀ x, μ' x ≤ D * μ x) :
    op μ' ν U (D * R) := by
  intro f
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h f) hd)
  unfold energy
  rw [mul_sum]
  exact sum_le_sum fun x _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hμ x) (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op.mixture {μ : X → ℝ} {ν : Y → ℝ} {U : X → Y → ℝ} {R : ℝ}
    (h : op μ ν U R) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hn : ∑ y, ν y = 1) (hr : 0 ≤ R)
    (w : W → ℝ) (hw : ∀ z, 0 ≤ w z) (hw' : ∑ z, w z = 1)
    (b : X → W → ℝ) (hb : ∀ x z, |b x z| ≤ 1)
    (g : W → Y → ℝ) (hg : ∀ z y, |g z y| ≤ 1) :
    energy μ (fun x => ∑ z, w z * (b x z * act ν U (g z) x)) ≤ R := by
  have hpoint (x : X) : (∑ z, w z * (b x z * act ν U (g z) x))^2 ≤
      ∑ z, w z * act ν U (g z) x ^ 2 :=
    (weighted_cs w hw (b x) (fun z => act ν U (g z) x)).trans
      (mul_le_of_le_one_left (energy_nonneg w hw _) (energy_le_one w hw hw' _ (hb x)))
  calc
    _ ≤ ∑ x, μ x * ∑ z, w z * act ν U (g z) x ^ 2 := by
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hμ x)
    _ = ∑ z, w z * energy μ (act ν U (g z)) := by
      simp_rw [energy, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ ≤ ∑ z, w z * R := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ((h (g z)).trans ?_) (hw z)
      exact mul_le_of_le_one_right hr (energy_le_one ν hν hn _ (hg z))
    _ = _ := by rw [← sum_mul, hw', one_mul]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumOperator
section SourceTilt
namespace Bounty.Regular82.Tilt
open Real
noncomputable section
variable {I V P : Type} [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Law (μ : I → V → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ μ i x
  total : ∀ i, ∑ x, μ i x = 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Feasible (base μ : I → V → ℝ) (d : ℝ) : Prop extends Law μ where
  log_nonneg : 0 ≤ d
  dom : ∀ i x, μ i x ≤ exp d * base i x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Optimizer (base μ : I → V → ℝ) (Z : (I → V → ℝ) → ℝ) (K γ d : ℝ) :
    Prop extends Feasible base μ d where
  log_le : d ≤ 2 / γ
  lower : 1 / 6 ≤ Z μ
  compare : ∀ ν r, Feasible base ν r → Z ν ≤ 2 * Z μ * exp (γ * K * (r - d))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_optimizer {base : I → V → ℝ} {Z : (I → V → ℝ) → ℝ} {K γ : ℝ}
    (hbase : Law base) (hK : 5 ≤ K) (hγ : 0 < γ)
    (hz : 1 / 3 ≤ Z base) (hu : ∀ μ, Law μ → Z μ ≤ exp K) :
    ∃ μ d, Optimizer base μ Z K γ d := by
  have hK' : 0 < K := by linarith
  let S := {y : ℝ | ∃ μ d, Feasible base μ d ∧ y = Z μ * exp (-(γ * K * d))}
  have hbaseS : Z base ∈ S := by
    exact ⟨base, 0, ⟨hbase, le_rfl, by simp⟩, by simp⟩
  have hb : BddAbove S := by
    refine ⟨exp K, ?_⟩
    rintro _ ⟨μ, d, h, rfl⟩
    have hd := h.log_nonneg
    calc
      _ ≤ exp K * exp (-(γ * K * d)) :=
        mul_le_mul_of_nonneg_right (hu _ h.toLaw) (exp_pos _).le
      _ ≤ exp K := mul_le_of_le_one_right (exp_pos _).le
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hsup : 1 / 3 ≤ sSup S := hz.trans (le_csSup hb hbaseS)
  obtain ⟨y, ⟨μ, d, hf, hy⟩, hgt⟩ :=
    exists_lt_of_lt_csSup (Set.nonempty_of_mem hbaseS) (show sSup S / 2 < sSup S by linarith)
  have hd := hf.log_nonneg
  have hlow : 1 / 6 ≤ Z μ * exp (-(γ * K * d)) := by linarith
  have ha : 1 / 6 * exp (γ * K * d) ≤ Z μ := by
    rw [exp_neg, ← div_eq_mul_inv] at hlow
    exact (le_div_iff₀ (exp_pos _)).mp hlow
  refine ⟨μ, d, hf, ?_, ?_, ?_⟩
  · have hx : exp (γ * K * d) ≤ exp (K + K) := by
      rw [exp_add]
      have hexp : 6 ≤ exp K := by linarith [add_one_le_exp K]
      have he := hu μ hf.toLaw
      nlinarith [mul_nonneg (show 0 ≤ exp K - 6 by linarith) (exp_pos K).le]
    have hx' := exp_le_exp.mp hx
    apply (le_div_iff₀ hγ).mpr
    apply le_of_mul_le_mul_left _ hK'
    nlinarith
  · exact le_trans (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 1/6)
      (one_le_exp_iff.mpr (by positivity))) ha
  · intro ν r hν
    have hv : Z ν * exp (-(γ * K * r)) ≤ sSup S :=
      le_csSup hb (show _ ∈ S from ⟨ν, r, hν, rfl⟩)
    have hh : Z ν * exp (-(γ * K * r)) ≤ 2 * (Z μ * exp (-(γ * K * d))) := by
      linarith
    rw [exp_neg, ← div_eq_mul_inv] at hh
    rw [mul_sub, sub_eq_add_neg, exp_add]
    apply ((div_le_iff₀ (exp_pos _)).mp hh).trans
    exact le_of_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def avg (μ : I → V → ℝ) (f : V → ℝ) (i : I) : ℝ := ∑ x, μ i x * f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cen (μ : I → V → ℝ) (f : V → ℝ) (i : I) (x : V) : ℝ := f x - avg μ f i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def normalizer (μ : I → V → ℝ) (f : V → ℝ) (t : ℝ) (i : I) : ℝ :=
  ∑ x, μ i x * exp (t * cen μ f i x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tilt (μ : I → V → ℝ) (f : V → ℝ) (t : ℝ) (i : I) (x : V) : ℝ :=
  μ i x * exp (t * cen μ f i x) / normalizer μ f t i
variable {base μ : I → V → ℝ} {f : V → ℝ} {t z d : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_range (hμ : Law μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    avg μ f i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.nonneg i x) (hf x).1), ?_⟩
  exact (Finset.sum_le_sum (fun x _ => mul_le_of_le_one_right
    (hμ.nonneg i x) (hf x).2)).trans (hμ.total i).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cen_bound (hμ : Law μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (ht : |t| ≤ z)
    (i : I) (x : V) : |t * cen μ f i x| ≤ z := by
  have ha := avg_range hμ hf i
  have hx := hf x
  rw [abs_mul]
  apply le_trans _ ht
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_le_iff.mpr
    ⟨by linarith [ha.1, hx.2], by linarith [ha.2, hx.1]⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_sum (hμ : Law μ) (f : V → ℝ) (t c : ℝ) (i : I) :
    ∑ x, μ i x * (t * cen μ f i x + c) = c := by
  simp only [cen, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_left_comm (μ i _) t, ← Finset.mul_sum, ← Finset.sum_mul, hμ.total, one_mul, avg]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalizer_lower (hμ : Law μ) (f : V → ℝ) (t : ℝ) (i : I) :
    1 ≤ normalizer μ f t i := by
  exact (centered_sum hμ f t 1 i).ge.trans (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (add_one_le_exp _) (hμ.nonneg i x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalizer_upper (hμ : Law μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (ht : |t| ≤ z) (hz : z ≤ 1) (i : I) : normalizer μ f t i ≤ exp (z^2) := by
  refine le_trans ?_ (add_one_le_exp _)
  refine le_trans ?_ (centered_sum hμ f t (z^2 + 1) i).le
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ.nonneg i x)
  have hb := cen_bound hμ hf ht i x
  have sq := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le (hb.trans hz))).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_law (hμ : Law μ) (f : V → ℝ) (t : ℝ) : Law (tilt μ f t) := by
  constructor
  · intro i x
    exact div_nonneg (mul_nonneg (hμ.nonneg i x) (exp_pos _).le)
      (zero_le_one.trans (normalizer_lower hμ f t i))
  · intro i
    have h : 0 < normalizer μ f t i := lt_of_lt_of_le zero_lt_one (normalizer_lower hμ f t i)
    unfold tilt
    rw [← Finset.sum_div]
    exact div_self h.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_dom (hμ : Law μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (ht : |t| ≤ z) (i : I) (x : V) : tilt μ f t i x ≤ exp z * μ i x := by
  unfold tilt
  apply (div_le_self (mul_nonneg (hμ.nonneg i x) (exp_pos _).le)
    (normalizer_lower hμ f t i)).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ((le_abs_self _).trans (cen_bound hμ hf ht i x))) (hμ.nonneg i x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_feasible (hμ : Feasible base μ d) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (ht : |t| ≤ z) : Feasible base (tilt μ f t) (d + z) := by
  refine ⟨tilt_law hμ.toLaw f t, add_nonneg hμ.log_nonneg ((abs_nonneg t).trans ht), ?_⟩
  intro i x
  rw [add_comm d z, exp_add, mul_assoc]
  exact (tilt_dom hμ.toLaw hf ht i x).trans
    (mul_le_mul_of_nonneg_left (hμ.dom i x) (exp_pos _).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_lower (hμ : Law μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (ht : |t| ≤ z) (hz : z ≤ 1) (i : I) (x : V) :
    μ i x * exp (t * cen μ f i x - z^2) ≤ tilt μ f t i x := by
  rw [exp_sub, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (hμ.nonneg i x) (exp_pos _).le)
    (lt_of_lt_of_le zero_lt_one (normalizer_lower hμ f t i))
    (normalizer_upper hμ hf ht hz i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_tilt [Fintype P] (hμ : Law μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (ht : |t| ≤ z) (hz : z ≤ 1) (g : P → I) (X : P → V) :
    (∏ j, μ (g j) (X j)) *
      exp (t * ∑ j, cen μ f (g j) (X j) - (Fintype.card P : ℝ) * z^2) ≤
      ∏ j, tilt μ f t (g j) (X j) := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ => mul_nonneg (hμ.nonneg (g j) (X j)) (exp_pos _).le)
    (fun j _ => tilt_lower hμ hf ht hz (g j) (X j))
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h
end
end Bounty.Regular82.Tilt
end SourceTilt
section SourceTiltMass
namespace Bounty.Regular82.Tilt
open Real Parity
open scoped Classical
noncomputable section
variable {I V J : Type} [Fintype I] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Event (I V : Type) := ∀ n : I → ℕ, (Pos n → V) → Prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeff (w : ℕ → ℝ) (n : I → ℕ) : ℝ :=
  (∏ i, w (n i)) * (2 : ℝ) ^ (∑ i, n i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def term (w : ℕ → ℝ) (G : SimpleGraph V) (μ : I → V → ℝ)
    (n : I → ℕ) (X : Pos n → V) : ℝ :=
  if ok G X then mass w μ n X else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def em (w : ℕ → ℝ) (G : SimpleGraph V) (B : Finset (I → ℕ)) (μ : I → V → ℝ)
    (E : Event I V) : ℝ := ∑ n ∈ B, ∑ X, if E n X then term w G μ n X else 0
variable {w : ℕ → ℝ} {G : SimpleGraph V} {B : Finset (I → ℕ)} {μ base : I → V → ℝ}
    {E F : Event I V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_nonneg (hw : ∀ j, 0 ≤ w j) (n : I → ℕ) : 0 ≤ coeff w n :=
  mul_nonneg (Finset.prod_nonneg fun i _ => hw (n i)) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_nonneg (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (n : I → ℕ) (X : Pos n → V) :
    0 ≤ mass w μ n X :=
  mul_nonneg (coeff_nonneg hw n) (Finset.prod_nonneg fun _ _ => hμ.nonneg _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem term_nonneg (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (n : I → ℕ) (X : Pos n → V) :
    0 ≤ term w G μ n X := by
  unfold term
  split
  · exact mass_nonneg hw hμ n X
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem term_le (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (n : I → ℕ) :
    ∑ X, term w G μ n X ≤ coeff w n := by
  refine le_trans ?_ (mass_sum w μ hμ.total n).le
  refine Finset.sum_le_sum fun X _ => ?_
  unfold term
  split
  · exact le_rfl
  · exact mass_nonneg hw hμ n X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem term_summable (hw : ∀ j, 0 ≤ w j) (hμ : Law μ)
    (hs : Summable (coeff (I := I) w)) : Summable (fun n => ∑ X, term w G μ n X) :=
  .of_nonneg_of_le (fun n => Finset.sum_nonneg fun X _ => term_nonneg hw hμ n X)
    (term_le hw hμ) hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Z_upper (hw : ∀ j, 0 ≤ w j) (hμ : Law μ)
    (hs : Summable (coeff (I := I) w)) : Z w μ G ≤ ∑' n : I → ℕ, coeff w n :=
  (term_summable (G := G) hw hμ hs).tsum_le_tsum (term_le hw hμ) hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem em_le_Z (hw : ∀ j, 0 ≤ w j) (hμ : Law μ)
    (hs : Summable (coeff (I := I) w)) : em w G B μ E ≤ Z w μ G := by
  refine le_trans ?_ ((term_summable (G := G) hw hμ hs).sum_le_tsum B
    (fun n _ => Finset.sum_nonneg fun X _ => term_nonneg hw hμ n X))
  refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun X _ => ?_
  split
  · exact le_rfl
  · exact term_nonneg hw hμ n X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem em_mono (hw : ∀ j, 0 ≤ w j) (hμ : Law μ)
    (h : ∀ n ∈ B, ∀ X, E n X → F n X) : em w G B μ E ≤ em w G B μ F := by
  refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun X _ => ?_
  have h0 := term_nonneg (G := G) hw hμ n X
  split_ifs with he hf hf
  · exact le_rfl
  · exact (hf (h n hn X he)).elim
  · exact h0
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem em_or (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) :
    em w G B μ (fun n X => E n X ∨ F n X) ≤ em w G B μ E + em w G B μ F := by
  unfold em
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  have h0 := term_nonneg (G := G) hw hμ n X
  by_cases he : E n X <;> by_cases hf : F n X <;> simp [he, hf, h0]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem em_exists [Fintype J] (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (A : J → Event I V) :
    em w G B μ (fun n X => ∃ j, A j n X) ≤ ∑ j, em w G B μ (A j) := by
  unfold em
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_le_sum fun X _ => ?_
  have h0 := term_nonneg (G := G) hw hμ n X
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ if A j n X then term w G μ n X else 0 :=
    fun j _ => by split <;> simp [h0]
  split
  · next he =>
      obtain ⟨j, hj⟩ := he
      simpa [hj] using Finset.single_le_sum hnn (Finset.mem_univ j)
  · exact Finset.sum_nonneg hnn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem em_average [Fintype J] (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (A : J → Event I V)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (r : ℝ) :
    r * em w G B μ (fun n X => r < ∑ j, if A j n X then p j else 0) ≤
      ∑ j, p j * em w G B μ (A j) := by
  unfold em
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_le_sum fun X _ => ?_
  have h0 := term_nonneg (G := G) hw hμ n X
  split
  · next he =>
      refine le_trans (mul_le_mul_of_nonneg_right he.le h0) ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by by_cases hj : A j n X <;> simp [hj]
  · rw [mul_zero]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (by split <;> simp [h0])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deviation (μ : I → V → ℝ) (f : V → ℝ) (n : I → ℕ) (X : Pos n → V) : ℝ :=
  ∑ j, cen μ f j.1 (X j)
variable {K δ : ℝ} {f : V → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_ratio (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (_hδ : 0 < δ) (hδ' : δ ≤ 1) {t : ℝ} (ht : |t| = δ / 8)
    {n : I → ℕ} (hn : (Fintype.card (Pos n) : ℝ) ≤ 2 * K) (X : Pos n → V)
    (hb : δ^2 * K / 16 ≤ t * deviation μ f n X) :
    term w G μ n X ≤ exp (-(δ^2 * K / 32)) * term w G (tilt μ f t) n X := by
  unfold term
  split
  · have h := prod_tilt hμ hf ht.le (by linarith) (fun j : Pos n => j.1) X
    have ha : δ^2 * K / 32 ≤ t * (∑ j, cen μ f j.1 (X j)) -
        (Fintype.card (Pos n) : ℝ) * (δ / 8)^2 := by
      unfold deviation at hb
      linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (δ / 8))]
    rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
    unfold mass
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha)
        (Finset.prod_nonneg fun j _ => hμ.nonneg j.1 (X j))).trans h)
      (coeff_nonneg hw n)
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_tail (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) {t : ℝ} (ht : |t| = δ / 8)
    (hB : ∀ n ∈ B, (Fintype.card (Pos n) : ℝ) ≤ 2 * K) :
    em w G B μ (fun n X => E n X ∧ δ^2 * K / 16 ≤ t * deviation μ f n X) ≤
      exp (-(δ^2 * K / 32)) * em w G B (tilt μ f t) E := by
  unfold em
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  split
  · next h =>
      simp only [h.1, ↓reduceIte]
      exact tail_ratio hw hμ hf hδ hδ' ht (hB n hn) X h.2
  · refine mul_nonneg (exp_pos _).le ?_
    split
    · exact term_nonneg hw (tilt_law hμ f t) n X
    · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def atypical (μ : I → V → ℝ) (f : V → ℝ) (δ K : ℝ) : Event I V :=
  fun n X => δ * K / 2 < |deviation μ f n X|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem concentration {d A : ℝ} (hw : ∀ j, 0 ≤ w j)
    (ho : Optimizer base μ (fun ν => Z w ν G) K (δ / 10000) d)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hB : ∀ n ∈ B, (Fintype.card (Pos n) : ℝ) ≤ 2 * K)
    (hA : 0 ≤ A) (hE : ∀ ν, Law ν → (∀ i x, ν i x ≤ exp (δ / 8) * μ i x) →
      em w G B ν E ≤ A * Z w ν G) :
    em w G B μ (fun n X => E n X ∧ atypical μ f δ K n X) ≤
      4 * A * Z w μ G * exp (-(δ^2 * K * (1 / 32 - 1 / 80000))) := by
  let T (t : ℝ) : Event I V :=
    fun n X => E n X ∧ δ^2 * K / 16 ≤ t * deviation μ f n X
  have hbound (t : ℝ) (ht : |t| = δ / 8) :
      em w G B μ (T t) ≤
        2 * A * Z w μ G * exp (-(δ^2 * K * (1 / 32 - 1 / 80000))) := by
    have hopt := ho.compare _ _ (tilt_feasible ho.toFeasible hf ht.le)
    have hmark := hE _ (tilt_law ho.toLaw f t) (tilt_dom ho.toLaw hf ht.le)
    refine le_trans (one_tail hw ho.toLaw hf hδ hδ' ht hB) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (hmark.trans (mul_le_mul_of_nonneg_left hopt hA)) (exp_pos _).le) ?_
    rw [show -(δ^2 * K * (1 / 32 - 1 / 80000)) =
      -(δ^2 * K / 32) + δ / 10000 * K * (d + δ / 8 - d) by ring, exp_add]
    exact le_of_eq (by ring)
  have hz : |δ / 8| = δ / 8 := abs_of_pos (by positivity)
  refine le_trans (em_mono hw ho.toLaw (F := fun n X => T (δ/8) n X ∨ T (-(δ/8)) n X) ?_)
    ((em_or hw ho.toLaw).trans ((add_le_add (hbound _ hz)
      (hbound _ ((abs_neg _).trans hz))).trans (le_of_eq (by ring))))
  rintro n hn X ⟨he,hbad⟩
  rcases lt_abs.mp hbad with h | h
  · exact Or.inl ⟨he, by nlinarith [mul_lt_mul_of_pos_left h hδ]⟩
  · exact Or.inr ⟨he, by nlinarith [mul_lt_mul_of_pos_left h hδ]⟩
end
end Bounty.Regular82.Tilt
end SourceTiltMass
section SourceTiltMeans
namespace Bounty.Regular82.Tilt
open Real Parity
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def adj (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adj_range (G : SimpleGraph V) (x y : V) : adj G x y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold adj
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def row (G : SimpleGraph V) (q : V → ℝ) (x : V) : ℝ :=
  ∑ y, q y * (1 - 2 * adj G x y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Op (G : SimpleGraph V) (p q : V → ℝ) (ε : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ x, p x * row G (fun y => q y * f y) x ^ 2 ≤ ε^2 * ∑ y, q y * (f y)^2
variable {G : SimpleGraph V} {μ base : I → V → ℝ}
  {p q : V → ℝ} {d ε δ K : ℝ} {exc : I → Prop}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_bound (hb : Law base) (hμ : Feasible base μ d)
    (hp : ∀ x, p x ≤ exp d * q x) (j : I) (hop : Op G q (base j) ε) :
    ∑ x, p x * row G (μ j) x ^ 2 ≤ exp d * (ε^2 * exp d) := by
  let f (x : V) := μ j x / base j x
  have he (x : V) : base j x * f x = μ j x := by
    by_cases hx : base j x = 0
    · have hz := hμ.dom j x
      rw [hx, mul_zero] at hz
      rw [hx, zero_mul, le_antisymm hz (hμ.nonneg j x)]
    · exact mul_div_cancel₀ _ hx
  have hf (x : V) : f x ≤ exp d := by
    rcases (hb.nonneg j x).eq_or_lt with hx | hx
    · simp [f, ← hx, (exp_pos _).le]
    · exact (div_le_iff₀ hx).mpr (hμ.dom j x)
  have hn : (∑ y, base j y * f y ^ 2) ≤ exp d := by
    calc
      _ ≤ ∑ y, μ j y * exp d := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [sq, ← mul_assoc, he]
        exact mul_le_mul_of_nonneg_left (hf x) (hμ.nonneg j x)
      _ = exp d := by rw [← Finset.sum_mul, hμ.total, one_mul]
  have hr := hop f
  simp only [he] at hr
  calc
    _ ≤ ∑ x, exp d * (q x * row G (μ j) x ^ 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hp x) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hr.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg ε))) (exp_pos d).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exception (G : SimpleGraph V) (μ : I → V → ℝ) (exc : I → Prop) (δ : ℝ) (x : V) :
    Prop := ∃ j, ¬ exc j ∧ δ / 10 < |row G (μ j) x|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowLoss (m : ℕ) (d ε δ : ℝ) : ℝ :=
  m * (exp d * (ε^2 * exp d)) / (δ/10)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exception_bound (hb : Law base) (hμ : Feasible base μ d) (hδ : 0 < δ)
    (hn : ∀ x, 0 ≤ p x) (hp : ∀ x, p x ≤ exp d * q x)
    (hop : ∀ j, ¬ exc j → Op G q (base j) ε) :
    (∑ x, if exception G μ exc δ x then p x else 0) ≤ rowLoss (Fintype.card I) d ε δ := by
  unfold rowLoss
  rw [le_div_iff₀ (by positivity : 0 < (δ / 10)^2), Finset.sum_mul]
  let R (j : I) (x : V) := if exc j then 0 else p x * row G (μ j) x ^ 2
  have hr (j : I) (x : V) : 0 ≤ R j x := by
    unfold R
    split
    · exact le_rfl
    · exact mul_nonneg (hn x) (sq_nonneg _)
  calc
    _ ≤ ∑ x, ∑ j, R j x := by
      refine Finset.sum_le_sum fun x _ => ?_
      split
      · next h =>
          obtain ⟨j, hj, ht⟩ := h
          refine le_trans ?_ (Finset.single_le_sum (fun i _ => hr i x) (Finset.mem_univ j))
          simp only [R, hj, ↓reduceIte]
          apply mul_le_mul_of_nonneg_left _ (hn x)
          exact (sq_le_sq.mpr (by simpa only [abs_of_pos (by positivity : 0 < δ / 10)] using ht.le))
      · rw [zero_mul]
        exact Finset.sum_nonneg fun j _ => hr j x
    _ ≤ ∑ _j : I, exp d * (ε^2 * exp d) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : exc j
      · simp only [R, hj, ↓reduceIte, Finset.sum_const_zero]
        positivity
      · simpa only [R, hj, ↓reduceIte] using row_bound hb hμ hp j (hop j hj)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_eq (hμ : Law μ) (j : I) (x : V) :
    row G (μ j) x = 1 - 2 * avg μ (adj G x) j := by
  unfold row avg
  simp only [mul_sub, mul_one, mul_left_comm (μ j _) (2 : ℝ), Finset.sum_sub_distrib,
    ← Finset.mul_sum, hμ.total]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def degree (G : SimpleGraph V) (x : V) (n : I → ℕ) (X : Pos n → V) : ℝ :=
  ∑ j, adj G x (X j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deg_eq (n : I → ℕ) (X : Pos n → V) (j : Pos n) :
    degree G (X j) n X = (deg G X j : ℝ) := by
  simp [degree, adj, deg, Finset.sum_boole]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def misses (G : SimpleGraph V) (x : V) (δ K : ℝ) : Event I V :=
  fun n X => δ * K < |degree G x n X - (Fintype.card (Pos n) : ℝ) / 2|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_control (hμ : Law μ) (hδ : 0 < δ)
    {n : I → ℕ} (hn : (Fintype.card (Pos n) : ℝ) ≤ 2 * K)
    (hs : (∑ j : Pos n, if exc j.1 then (1 : ℝ) else 0) ≤ δ * K / 2)
    (X : Pos n → V) (x : V) (hr : ¬ exception G μ exc δ x)
    (ht : ¬ atypical μ (adj G x) δ K n X) : ¬ misses G x δ K n X := by
  have hm (j : Pos n) : |avg μ (adj G x) j.1 - 1/2| ≤
      δ / 20 + (if exc j.1 then (1 : ℝ) else 0) / 2 := by
    split
    · have ha := avg_range hμ (adj_range G x) j.1
      exact abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · next hj =>
        have he : |row G (μ j.1) x| ≤ δ / 10 :=
          le_of_not_gt fun h => hr ⟨j.1,hj,h⟩
        rw [row_eq hμ] at he
        exact abs_le.mpr ⟨by linarith [(abs_le.mp he).2], by linarith [(abs_le.mp he).1]⟩
  have hu : |∑ j : Pos n, (avg μ (adj G x) j.1 - 1/2)| ≤ δ * K / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hm j)).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
    linarith [mul_le_mul_of_nonneg_left hn hδ.le, mul_nonneg hδ.le
      (show 0 ≤ K by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Pos n))])]
  have he : degree G x n X - (Fintype.card (Pos n) : ℝ) / 2 =
      deviation μ (adj G x) n X + ∑ j : Pos n, (avg μ (adj G x) j.1 - 1/2) := by
    simp only [degree, deviation, cen, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  unfold atypical at ht
  unfold misses
  rw [he]
  exact not_lt.mpr ((abs_add_le _ _).trans ((add_le_add (le_of_not_gt ht) hu).trans
    (le_of_eq (by ring))))
end
end Bounty.Regular82.Tilt
end SourceTiltMeans
section SourceConditionTilt
namespace Bounty.Regular82.Condition
open Finset Pool Real
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {S T : Set V}
  {K : V → V → ℝ} {ε : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bilinear_sq (h : NormLE S T K ε) (g : V → ℝ) :
    (∑ x ∈ S.toFinset, (∑ y ∈ T.toFinset, K x y * g y)^2) ≤
      ε^2 * (S.ncard * (T.ncard : ℝ)) * ∑ y ∈ T.toFinset, g y ^ 2 := by
  let f := fun x => ∑ y ∈ T.toFinset, K x y * g y
  let a := ∑ x ∈ S.toFinset, f x ^ 2
  have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, f x * K x y * g y) = a := by
    simp only [mul_assoc, ← mul_sum]
    exact sum_congr rfl fun x _ => (sq (f x)).symm
  have ht := h f g
  rw [he, abs_of_nonneg ha] at ht
  change a ≤ _
  rcases ha.eq_or_lt with heq|hp
  · rw [← heq]; positivity
  have hh := pow_le_pow_left₀ ha ht 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hh
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  exact hh.trans_eq (by unfold a; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unif (S : Set V) : V → ℝ := Trace.uniform S.toFinset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unif_sum (S : Set V) (f : V → ℝ) :
    (∑ x, unif S x * f x) = (∑ x ∈ S.toFinset, f x) / S.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  exact Trace.uniform_sum _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op_uniform (h : NormLE S T K ε) (hs : S.Nonempty) (ht : T.Nonempty) :
    Spectrum.op (unif S) (unif T) K (ε ^ 2) := by
  intro g
  unfold Spectrum.energy Spectrum.act
  simp_rw [unif_sum, div_pow]
  rw [← sum_div, div_le_iff₀ (size_pos hs), div_le_iff₀ (pow_pos (size_pos ht) 2)]
  refine (bilinear_sq h g).trans_eq ?_
  have hp := size_pos ht
  field_simp
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_actual (G : SimpleGraph V) (x y : V) :
    actualSign G x y = 1 - 2 * Tilt.adj G x y := by
  by_cases h : G.Adj x y <;> norm_num [actualSign, Pool.sign, adj, Tilt.adj, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_op (h : NormLE S T (actualSign G) ε) (hs : S.Nonempty) (ht : T.Nonempty) :
    Tilt.Op G (unif S) (unif T) ε := by
  intro g
  have he : Tilt.row G (fun y => unif T y * g y) =
      Spectrum.act (unif T) (actualSign G) g := by
    funext x
    apply sum_congr rfl
    intro y _
    rw [sign_actual]
    ring
  rw [he]
  exact op_uniform h hs ht g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_symm (h : NormLE S T (actualSign G) ε) :
    NormLE T S (actualSign G) ε := by
  intro f g
  have h' := h g f
  rw [sum_comm]
  have he : (∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, f y * actualSign G y x * g x) =
      ∑ x ∈ S.toFinset, ∑ y ∈ T.toFinset, g x * actualSign G x y * f y := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have e : actualSign G y x = actualSign G x y := by
      rw [sign_actual, sign_actual]
      by_cases hh : G.Adj y x
      · simp [Tilt.adj, hh, hh.symm]
      · have hn : ¬G.Adj x y := fun h => hh h.symm
        simp [Tilt.adj, hh, hn]
    rw [e]; ring
  rw [he, mul_comm (T.ncard : ℝ) (S.ncard : ℝ)]
  exact h'.trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unif_atom {S : Set V} {L : ℝ} (hs : exp L ≤ S.ncard) (x : V) :
    unif S x ≤ exp (-L) := by
  unfold unif Trace.uniform
  split
  · rw [← Set.ncard_eq_toFinset_card', exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (exp_pos L) hs
  · exact (exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_inputs (Q : I → Set V) {L : ℝ}
    (hs : ∀ i, exp L ≤ ((Q i).ncard : ℝ))
    (hop : ∀ i j, i ≠ j → NormLE (Q i) (Q j) (actualSign G) ε) :
    Tilt.Law (fun i => unif (Q i)) ∧
    (∀ i x, unif (Q i) x ≤ exp (-L)) ∧
    (∀ i j, i ≠ j → Tilt.Op G (unif (Q i)) (unif (Q j)) ε) ∧
    (∀ j, Tilt.Op G (fun _ => 0) (unif (Q j)) ε) := by
  have hn (i : I) : (Q i).Nonempty := by
    by_contra he
    have hu := hs i
    rw [Set.not_nonempty_iff_eq_empty.mp he] at hu
    simp [(exp_pos L).not_ge] at hu
  have hp (i : I) := Trace.uniform_prob (Q i).toFinset (by simpa using hn i)
  refine ⟨⟨fun i => (hp i).1, fun i => (hp i).2⟩,fun i => unif_atom (hs i),
    fun i j h => actual_op (hop i j h) (hn i) (hn j),?_⟩
  intro j f
  simp only [zero_mul, sum_const_zero]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => mul_nonneg ((hp j).1 x) (sq_nonneg _))
end
end Bounty.Regular82.Condition
end SourceConditionTilt
section SourceConditionFamilies
namespace Bounty.Regular82.Condition
open Finset Pool Real
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Set V}
  {A : V → V → ZMod 2} {N : ℕ} {a e : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem class_op {S : Set V} {Q : Fin N → Set V} (h : Classes G S Q a e)
    (i j : Fin N) (hij : i ≠ j) : NormLE (Q i) (Q j) (actualSign G) e := by
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · exact h.2.2.2 i j hlt
  · exact actual_symm (h.2.2.2 j i hgt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def merge (P M : Fin N → Set V) (i : Bool × Fin N) := if i.1 then P i.2 else M i.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem merge_norm {S T : Set V} {P M : Fin N → Set V} {b : ℝ}
    (hp : Classes G S P a e) (hm : Classes G T M b e)
    (hc : ∀ i j, NormLE (P i) (M j) (actualSign G) e)
    (i j : Bool × Fin N) (hij : i ≠ j) :
    NormLE (merge P M i) (merge P M j) (actualSign G) e := by
  rcases i with ⟨_|_,i⟩ <;> rcases j with ⟨_|_,j⟩
  · exact class_op hm i j (fun h => hij (by rw [h]))
  · exact actual_symm (hc j i)
  · exact hc i j
  · exact class_op hp i j (fun h => hij (by rw [h]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem merge_disjoint {S T : Set V} {P M : Fin N → Set V} {b : ℝ}
    (hp : Classes G S P a e) (hm : Classes G T M b e) (hd : Disjoint S T) :
    Pairwise (fun i j => Disjoint (merge P M i) (merge P M j)) := by
  rintro ⟨_|_,i⟩ ⟨_|_,j⟩ hij
  · exact hm.2.2.1 (show i ≠ j from fun h => hij (by rw [h]))
  · exact hd.symm.mono (hm.1 i) (hp.1 j)
  · exact hd.mono (hp.1 i) (hm.1 j)
  · exact hp.2.2.1 (show i ≠ j from fun h => hij (by rw [h]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure ClassBudget (N : ℕ) (size s a ε η θ v ξ E : ℝ) : Prop where
  s_pos : 0 < s
  room : s ≤ size / 8
  a_pos : 0 < a
  e_nonneg : 0 ≤ ε
  eta_nonneg : 0 ≤ η
  theta_pos : 0 < θ
  trim_plus : 2 * (16 * η) ≤ θ
  v_pos : 0 < v
  trim_minus : 2 * N * θ ≤ v
  xi_nonneg : 0 ≤ ξ
  restrict : 4 * ε ≤ ξ * √((a / 2) * (a / 2))
  actual : ξ + 2 * √v ≤ E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem paired_families {Q : Bool → Finset V} {U : Bool → Set V}
    {size s ε η θ v ξ E : ℝ} (hb : ClassBudget N size s a ε η θ v ξ E)
    (hq : ∀ u, (Q u : Set V) ⊆ R) (hd : Disjoint (Q true) (Q false))
    (hsize : ∀ u, size ≤ ((Q u).card : ℝ))
    (hu : ∀ u, U u ⊆ ↑(Q u)) (hlarge : ∀ u, ((Q u).card : ℝ) / 4 ≤ (U u).ncard)
    (he : MeanLE G ↑(Q true) ↑(Q false) A η)
    (hop : NormLE ↑(Q true) ↑(Q false) (Pool.sign A) ε)
    (gp : ∀ X ⊆ R, s ≤ (X.ncard : ℝ) → Ordinary G X N (a * X.ncard) E) :
    ∃ C : Bool × Fin N → Set V,
      (∀ i, C i ⊆ U i.1) ∧
      (∀ i, a / 8 * (Q i.1).card ≤ ((C i).ncard : ℝ)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → NormLE (C i) (C j) (actualSign G) E) := by
  have ht (u) : s ≤ ((U u).ncard : ℝ) / 2 := by linarith [hb.room,hsize u,hlarge u]
  obtain ⟨h₁,h₂⟩ := quarter_pair (hu true) (hu false)
    (by rw [Set.ncard_coe_finset]; exact hlarge true)
    (by rw [Set.ncard_coe_finset]; exact hlarge false) hb.eta_nonneg hb.e_nonneg he hop
  have hn (l r : ℝ) : 4 * ε * √(l * r) ≤ ξ * √((a * (l/2)) * (a * (r/2))) := by
    have ha := hb.a_pos
    calc
      _ ≤ ξ * √((a/2)*(a/2)) * √(l*r) :=
        mul_le_mul_of_nonneg_right hb.restrict (sqrt_nonneg _)
      _ = _ := by
        rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
        congr 2
        ring
  obtain ⟨P,M,hp,hm,hc⟩ := two_sides ((hu true).trans (hq true)) ((hu false).trans (hq false))
    hb.s_pos (ht true) (ht false) hb.a_pos gp h₁ hb.theta_pos hb.trim_plus
    hb.v_pos hb.trim_minus h₂ hb.xi_nonneg (hn _ _) hb.actual
  have hd' : Disjoint (U true) (U false) := by
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp hd (hu true hx) (hu false hy)
  have hs (u) : a / 8 * (Q u).card ≤ a * ((U u).ncard / 2) := by
    linarith only [mul_le_mul_of_nonneg_left (hlarge u) hb.a_pos.le]
  refine ⟨merge P M,?_,?_,merge_disjoint hp hm hd',merge_norm hp hm hc⟩
  · rintro ⟨_|_,j⟩
    · exact hm.1 j
    · exact hp.1 j
  · rintro ⟨_|_,j⟩
    · exact (hs false).trans (hm.2.1 j)
    · exact (hs true).trans (hp.2.1 j)
end
end Bounty.Regular82.Condition
end SourceConditionFamilies
section SourceConditionProduct
namespace Bounty.Regular82.Condition
open Finset Selection
open scoped Classical
noncomputable section
variable {X W S I : Type} [Fintype X] [Fintype W] [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem law_ext {μ ν : Law X} (h : ∀ x, μ.wt x = ν.wt x) : μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def words (word : X → W) (y : I → X) : I → W := fun i => word (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def iid (I : Type) [Fintype I] (μ : Law X) : Law (I → X) :=
  Law.product fun _ : I => μ
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem words_weight (μ : Law X) (word : X → W) (w : I → W) (y : I → X) :
    (if words word y = w then (iid I μ).wt y else 0) =
      ∏ i, if word (y i) = w i then μ.wt (y i) else 0 := by
  by_cases h : words word y = w
  · have e : ∀ i, word (y i) = w i := fun i => congrFun h i
    simp [e, h, iid, Law.product]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    change word (y i) ≠ w i at hi
    rw [prod_eq_zero (mem_univ i) (by simp [hi])]
    simp [h]
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem words_mass (μ : Law X) (word : X → W) (w : I → W) :
    atom (iid I μ) (words word) w = ∏ i, atom μ word (w i) := by
  let f := fun i x => if word x = w i then μ.wt x else 0
  have e : ∀ i, atom μ word (w i) = ∑ x, f i x := by
    intro i
    unfold atom Law.prob Law.mean
    apply sum_congr rfl
    intro x _
    by_cases h : word x = w i <;> simp [f, h]
  simp_rw [e]
  rw [Fintype.prod_sum f]
  unfold atom Law.prob Law.mean
  apply sum_congr rfl
  intro y _
  unfold f
  rw [← words_weight]
  by_cases h : words word y = w <;> simp [h]
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem given_wt (μ : Law X) (word : X → W) (w : W) (h : 0 < atom μ word w) (x : X) :
    (μ.given (fun y => word y = w) h).wt x =
    (if word x = w then μ.wt x else 0) / atom μ word w := by
  by_cases hx : word x = w <;> simp [Law.given, hx, atom]
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem words_given (μ : Law X) (word : X → W) (w : I → W)
    (h : 0 < atom (iid I μ) (words word) w)
    (hp : ∀ i, 0 < atom μ word (w i)) :
    (iid I μ).given (fun y => words word y = w) h =
    Law.product (fun i => μ.given (fun x => word x = w i) (hp i)) := by
  apply law_ext
  intro y
  rw [given_wt (iid I μ) (words word) w h]
  change _ = ∏ i, (μ.given (fun x => word x = w i) (hp i)).wt (y i)
  simp_rw [given_wt μ word]
  rw [words_mass, prod_div_distrib]
  apply congrArg (fun t => t / ∏ i, atom μ word (w i))
  by_cases h' : words word y = w <;> simpa [h'] using words_weight μ word w y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem words_event [Nonempty W] (μ : Law X) (word : X → W) (event : (I → W) → Prop)
    {b : ℝ} (hword : ∀ w, atom μ word w * Fintype.card W ≤ b) :
    (iid I μ).prob (fun y => event (words word y)) ≤
      b ^ Fintype.card I * (Law.uniform (I → W)).prob event := by
  let f := fun w => if event w then (1 : ℝ) else 0
  have hmass : ∀ w : I → W, atom (iid I μ) (words word) w ≤
      b ^ Fintype.card I * (Law.uniform (I → W)).wt w := by
    intro w
    rw [words_mass]
    change _ ≤ b ^ Fintype.card I * (Fintype.card (I → W) : ℝ)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Fintype.card_fun, Nat.cast_pow]
    have h := prod_le_prod₀ (s := (univ : Finset I))
      (fun i _ => mul_nonneg (atom_nonneg μ word (w i)) (Nat.cast_nonneg (Fintype.card W)))
      (fun i _ => hword (w i))
    simpa only [prod_mul_distrib, prod_const, card_univ] using h
  change (iid I μ).mean (fun y => f (words word y)) ≤
      b ^ Fintype.card I * (Law.uniform (I → W)).mean f
  rw [mean_observable _ (words word) f, Law.mean, mul_sum]
  apply sum_le_sum
  intro w _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hmass w) (by unfold f; split <;> norm_num)
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem given_pair (μ : Law X) (word : X → W) (total : X → S) (w : W) (s : S)
    (h : 0 < atom μ (fun x => (word x, total x)) (w,s)) :
    ∃ hw : 0 < atom μ word w, ∃ hs : 0 < atom (μ.given (fun x => word x = w) hw) total s,
      atom (μ.given (fun x => word x = w) hw) total s =
        atom μ (fun x => (word x, total x)) (w,s) / atom μ word w ∧
      μ.given (fun x => (word x, total x) = (w,s)) h =
        (μ.given (fun x => word x = w) hw).given (fun x => total x = s) hs := by
  have hw : 0 < atom μ word w := by
    exact h.trans_le (μ.prob_mono fun _ hx => congrArg Prod.fst hx)
  have he : atom (μ.given (fun x => word x = w) hw) total s =
      atom μ (fun x => (word x, total x)) (w,s) / atom μ word w := by
    simpa only [atom, Prod.mk.injEq] using
      μ.prob_given (fun x => word x = w) hw (fun x => total x = s)
  have hs := he.symm ▸ div_pos h hw
  refine ⟨hw, hs, he, ?_⟩
  apply law_ext
  intro x
  rw [given_wt μ (fun x => (word x, total x)) (w,s) h, given_wt _ total s hs,
    given_wt μ word w hw]
  rw [he]
  by_cases e : word x = w <;> by_cases e' : total x = s <;> simp [e,e']
  field_simp
end
end Bounty.Regular82.Condition
end SourceConditionProduct
section SourceConditionFibres
namespace Bounty.Regular82.Condition
open Finset Selection Pool Real
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype V] [Fintype W]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cell (T : Set V) (word : V → W) (w : W) : Set V :=
  {y | y ∈ T ∧ word y = w}
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_mass {T : Set V} (ht : T.Nonempty) (word : V → W) (w : W) :
    atom (onSet T ht) word w = (cell T word w).ncard / (T.ncard : ℝ) := by
  unfold atom Law.prob
  rw [onSet_mean, sum_event]
  rfl
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_positive {T : Set V} (ht : T.Nonempty) (word : V → W) (w : W)
    (hw : 0 < atom (onSet T ht) word w) : (cell T word w).Nonempty := by
  by_contra hc
  rw [cell_mass, Set.not_nonempty_iff_eq_empty.mp hc] at hw
  simp at hw
omit [Fintype W] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem law_on_cell {T : Set V} (ht : T.Nonempty) (word : V → W) (w : W)
    (hw : 0 < atom (onSet T ht) word w) :
    (onSet T ht).given (fun y => word y = w) hw =
    onSet (cell T word w) (cell_positive ht word w hw) := by
  apply law_ext
  intro y
  rw [given_wt _ word w hw, cell_mass]
  have hT := size_pos ht
  have hC := size_pos (cell_positive ht word w hw)
  have hwt (D : Set V) (h : D.Nonempty) :
      (onSet D h).wt y = if y ∈ D then (D.ncard : ℝ)⁻¹ else 0 := by
    simp only [onSet, Trace.uniform, Set.mem_toFinset, ← Set.ncard_eq_toFinset_card']
  rw [hwt, hwt]
  by_cases h₁ : y ∈ T <;> by_cases h₂ : word y = w <;>
    simp only [show y ∈ cell T word w ↔ y ∈ T ∧ word y = w from Iff.rfl,
      h₁, h₂, and_true, and_false, ↓reduceIte, zero_div]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem all_words_positive [DecidableEq W] {T : Set V} (ht : T.Nonempty)
    (word : V → W) {δ : ℝ} (hflat : Trace.Flat T.toFinset word δ) (hd : δ < 1) (w : W) :
    0 < atom (onSet T ht) word w := by
  have h := (sub_pos.mpr hd).trans_le (flat_atom T ht word hflat w).1
  exact pos_of_mul_pos_left h (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_size [DecidableEq W] {T : Set V} (ht : T.Nonempty)
    (word : V → W) {δ : ℝ} (hflat : Trace.Flat T.toFinset word δ) (w : W) :
    (1 - δ) / Fintype.card W * T.ncard ≤ ((cell T word w).ncard : ℝ) := by
  let _ : Nonempty W := ⟨w⟩
  have h := (flat_atom T ht word hflat w).1
  rw [cell_mass] at h
  exact (le_div_iff₀ (size_pos ht)).mp ((div_le_iff₀ (by positivity)).mpr h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_fraction {S T U D : Set V} {K : V → V → ℝ} {a b ε η : ℝ}
    (hop : NormLE S T K ε) (hU : U ⊆ S) (hD : D ⊆ T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a * S.ncard ≤ (U.ncard : ℝ))
    (hd : b * T.ncard ≤ (D.ncard : ℝ))
    (hη : 0 ≤ η) (hc : ε ≤ η * √(a * b)) : NormLE U D K η := by
  apply hop.restrict hU hD
  calc
    _ ≤ η * √(a * b) * √(S.ncard * (T.ncard : ℝ)) := by gcongr
    _ = η * √((a * S.ncard) * (b * T.ncard)) := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      congr 2
      ring
    _ ≤ _ := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_to_each_word [DecidableEq W] {S T U : Set V} {K : V → V → ℝ}
    {a δ ε η : ℝ} (ht : T.Nonempty) (word : V → W)
    (hflat : Trace.Flat T.toFinset word δ) (hd : δ < 1) (hop : NormLE S T K ε)
    (hU : U ⊆ S) (ha : 0 ≤ a) (hu : a * S.ncard ≤ (U.ncard : ℝ))
    (hη : 0 ≤ η) (hc : ε ≤ η * √(a * ((1 - δ) / Fintype.card W))) (w : W) :
    NormLE U (cell T word w) K η := by
  exact restrict_fraction hop hU (fun _ hx => hx.1) ha
    (div_nonneg (sub_nonneg.mpr hd.le) (by positivity)) hu (cell_size ht word hflat w) hη hc
end
end Bounty.Regular82.Condition
end SourceConditionFibres
