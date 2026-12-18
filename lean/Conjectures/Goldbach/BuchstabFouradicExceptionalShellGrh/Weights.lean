import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Heights
import Conjectures.Goldbach.GmDirichletZeroCount

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

def counting (B H x : ℝ) := 7 + B*x + H*x*log (1+x)
def decayF (x : ℝ) := 1/(1+x^2)
def potential (B H x : ℝ) :=
  -(7+B*x)/(1+x^2) + B*arctan x - 3*H*(log (1+x)+1)/(1+x)

def slope (B H m x : ℝ) :=
  2*x*(7+B*x-m)/(1+x^2)^2 + 3*H*log (1+x)/(1+x)^2

lemma potential_deriv (B H m : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t => potential B H t + m*decayF t) (slope B H m x) x := by
  have h := hasDerivAt_id' x
  have hp : 0 < 1+x^2 := by positivity
  have hq : 0 < 1+x := by positivity
  have h₁ := (((h.const_mul B).const_add 7).neg).div ((h.pow 2).const_add 1) hp.ne'
  have h₂ := (Real.hasDerivAt_arctan x).const_mul B
  have h₃ := ((((h.const_add 1).log hq.ne').add_const 1).const_mul (3*H)).div
    (h.const_add 1) hq.ne'
  have h₄ := ((hasDerivAt_const x (1:ℝ)).div ((h.pow 2).const_add 1) hp.ne').const_mul m
  convert ((h₁.add h₂).sub h₃).add h₄ using 1
  · rfl
  simp only [slope,Pi.pow_apply,Pi.neg_apply,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one]
  field_simp
  ring

lemma counting_mono {B H : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ H) {a x : ℝ}
    (ha : 0 ≤ a) (hx : a ≤ x) :
    counting B H a ≤ counting B H x := by
  have hl := log_nonneg (show 1 ≤ 1+a by linarith)
  have ht := Real.log_le_log (by positivity : 0 < 1+a) (show 1+a ≤ 1+x by linarith)
  have hx' := ha.trans hx
  unfold counting
  gcongr

lemma slope_pos {B H m x : ℝ} (hh : 0 ≤ H) (hx : 0 ≤ x)
    (hm : m ≤ counting B H x) : 0 ≤ slope B H m x := by
  unfold counting at hm
  have hl := log_nonneg (show 1 ≤ 1+x by linarith)
  have ht : 2*x^2*(1+x)^2 ≤ 3*(1+x^2)^2 := by
    linarith only [sq_nonneg (x^2-2*x),show 0 ≤ (1:ℝ) by norm_num]
  unfold slope
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hh hl),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ x*(1+x)^2 by positivity)]

theorem potential_step {B H m a b : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ H)
    (ha : 0 ≤ a) (hab : a ≤ b) (hm : m ≤ counting B H a) :
    potential B H a + m*decayF a ≤ potential B H b + m*decayF b := by
  have hd (x : ℝ) (hx : x ∈ Set.Ici a) :=
    potential_deriv B H m (ha.trans (Set.mem_Ici.mp hx))
  have ht : MonotoneOn (fun t => potential B H t + m*decayF t) (Set.Ici a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=slope B H m) (convex_Ici a)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    intro x hx
    have h := Set.mem_Ici.mp (interior_subset hx)
    exact slope_pos hh (ha.trans h) (hm.trans (counting_mono hb hh ha h))
  exact ht (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hab) hab

lemma potential_last {B H m x : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hx : 0 ≤ x) (hm : m ≤ counting B H x) :
    potential B H x + m*decayF x ≤ B*(π/2) := by
  have ht : m*decayF x ≤ (7+B*x)/(1+x^2) + 3*H*(log (1+x)+1)/(1+x) := by
    unfold counting at hm
    unfold decayF
    have hl := log_nonneg (show 1 ≤ 1+x by linarith)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ 1+x by positivity),
      mul_nonneg (mul_nonneg hh hl) (show 0 ≤ 3*(1+x^2)-x*(1+x) by nlinarith [sq_nonneg (x-1)]),
      mul_nonneg hh (show 0 ≤ 1+x^2 by positivity)]
  unfold potential
  rw [neg_div]
  linarith only [ht,mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two x).le hb]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

variable {B H : ℝ}

theorem finite_stieltjes (hb : 0 ≤ B) (hh : 0 ≤ H)
    (m t : ℂ → ℝ) (ht : ∀ z, 0 ≤ t z)
    (A : Finset ℂ)
    (hc : ∀ S ⊆ A, ∀ x : ℝ, 0 ≤ x → (∀ z ∈ S, t z ≤ x) → ∑ z ∈ S, m z ≤ counting B H x)
    (b : ℝ) (h0 : 0 ≤ b) (hA : ∀ z ∈ A, t z ≤ b) :
    (∑ z ∈ A, m z*decayF (t z)) + potential B H 0 ≤
      potential B H b + (∑ z ∈ A, m z)*decayF b := by
  induction A using Finset.strongInductionOn generalizing b with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hne
    · simpa using potential_step hb hh (le_refl (0:ℝ)) h0
        (by simp [counting] : (0:ℝ) ≤ counting B H 0)
    obtain ⟨z,hz,hmax⟩ := A.exists_max_image t hne
    apply le_trans _ (potential_step hb hh (ht z) (hA z hz) (hc A (Subset.refl _) _ (ht z) hmax))
    have hu := ih (A.erase z) (erase_ssubset hz) (fun S hS => hc S (hS.trans (erase_subset _ _)))
      (t z) (ht z) (fun w hw => hmax w (mem_erase.mp hw).2)
    rw [← add_sum_erase _ _ hz,← add_sum_erase _ m hz]
    linarith only [hu]

theorem finite_mass_lemma (hb : 0 ≤ B) (hh : 0 ≤ H)
    (m t : ℂ → ℝ) (ht : ∀ z, 0 ≤ t z)
    (A : Finset ℂ)
    (hc : ∀ S ⊆ A, ∀ x : ℝ, 0 ≤ x → (∀ z ∈ S, t z ≤ x) → ∑ z ∈ S, m z ≤ counting B H x) :
    (∑ z ∈ A, m z*decayF (t z)) ≤ 7+B*(π/2)+3*H := by
  let b := ∑ z ∈ A, t z
  have h0 : 0 ≤ b := sum_nonneg (fun z _ => ht z)
  have hA (z) (hz : z ∈ A) : t z ≤ b := single_le_sum (fun w _ => ht w) hz
  have h := (finite_stieltjes hb hh m t ht A hc b h0 hA).trans
    (potential_last hb hh h0 (hc A (Subset.refl _) b h0 hA))
  have hp : potential B H 0 = -7 - 3*H := by simp [potential]
  rw [hp] at h
  linarith only [h]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

lemma gm_upper {T : ℝ} (ht : 2 ≤ T) :
    T/π * log (T/(2*π*exp 1)) + (0.35*log T+6.5) ≤ 7 + T/π*log T := by
  have hp : 0 < T := by linarith
  have hl : 2 ≤ log (2*π*exp 1) := by
    rw [Real.le_log_iff_exp_le (by positivity),show (2:ℝ) = 1+1 by norm_num,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [pi_gt_three,exp_one_lt_d9]) (exp_pos _).le
  rw [log_div hp.ne' (by positivity)]
  apply le_of_mul_le_mul_left _ pi_pos
  field_simp
  rw [mul_comm (2:ℝ) π] at hl
  linarith only [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hp) pi_pos.le,
    mul_le_mul_of_nonneg_right pi_lt_four.le hp.le,pi_pos,hp, mul_le_mul_of_nonneg_left hl hp.le]

lemma gm_small :
    2/π * log (2/(2*π*exp 1)) + (0.35*log 2+6.5) ≤ 7 := by
  have hh : 2/(2*π*exp 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_three,exp_one_gt_d9]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2/π)
    (log_nonpos (by positivity) hh),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma gm_count (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (S : Finset ℂ) (hs : ∀ ρ ∈ S, isZero χ ρ)
    {T : ℝ} (ht : 2 ≤ T) (hx : ∀ ρ ∈ S, |ρ.im| ≤ T) :
    ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ:ℝ) ≤
      T/π * log (T/(2*π*exp 1)) + (0.35*log T+6.5) := by
  obtain ⟨U,hU,hc⟩ := Conjectures.Goldbach.GmDirichletZeroCount 1 χ hχ T ht
  have hsub : S ⊆ U := by
    intro ρ hρ
    obtain ⟨h₁,h₂,h₃⟩ := hs ρ hρ
    exact (hU ρ).mpr ⟨h₁,h₂,hx ρ hρ,h₃⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
  simp only [Nat.cast_one,one_mul,Nat.cast_sum] at hc
  linarith only [(abs_le.mp hc).2]

lemma gm_scaled (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (S : Finset ℂ) (hs : ∀ ρ ∈ S, isZero χ ρ)
    {u : ℝ} (hu : 3/4 ≤ u) {x : ℝ} (hx : 0 ≤ x) (ha : ∀ ρ ∈ S, |ρ.im|/u ≤ x) :
    ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ:ℝ) ≤
      counting (u/π*log (2*u)) (u/π) x := by
  have hp : 0 < u := by linarith
  have ht : ∀ ρ ∈ S, |ρ.im| ≤ u*x := by
    intro ρ hρ
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (ha ρ hρ)
  unfold counting
  rcases le_total 2 (u*x) with h|h
  · apply ((gm_count χ hχ S hs h ht).trans (gm_upper h)).trans
    have hlog := log_le_log (by linarith : 0 < u*x)
      (show u*x ≤ 2*u*(1+x) by nlinarith)
    rw [Real.log_mul (by positivity : 2*u ≠ 0) (by positivity)] at hlog
    have hh := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ u*x/π)
    apply le_trans (add_le_add (le_refl _) hh)
    exact le_of_eq (by ring)
  apply ((gm_count χ hχ S hs le_rfl (fun ρ hρ => (ht ρ hρ).trans h)).trans gm_small).trans
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity)
    (log_nonneg (by linarith))) hx)) (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (log_nonneg (by linarith))))
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

lemma zoom_far {Z : ℝ} (hz : 0 < Z) (b : ℝ) (hu : 8 ≤ center Z b) :
    √(radiusF Z b) ≤ 11/10*zoom Z b := by
  have hp := zoom_one Z b
  have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 23/10*√(Z*|b|))
    (show 23/10*√(Z*|b|) ≤ zoom Z b from le_max_right ..) 2
  rw [mul_pow,sq_sqrt (by positivity)] at h₂
  unfold center at hu
  rw [sqrt_le_iff]
  refine ⟨by linarith,?_⟩
  have hq : 2*π*Z*|b| ≤ 6/5*zoom Z b^2 := by
    linarith only [mul_le_mul_of_nonneg_right pi_lt_d2.le (show 0 ≤ Z*|b| by positivity),
      h₂,sq_nonneg (zoom Z b)]
  have hs : (10:ℝ)^2 ≤ radiusF Z b^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  apply le_of_sq_le_sq _ (sq_nonneg _)
  linarith only [pow_le_pow_left₀ (by positivity) hq 2,hs,radius_sq hz b]

lemma zeta_price {Z b : ℝ} (hz : Large Z) (hb : height Z 1 b ≤ √Z/(23/10)) :
    √(radiusF Z b)*(7/center Z b + log (2*center Z b)/2 + 1) ≤
      37/100*log Z*zoom Z b := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hl := base_log hz
  have hu : 3/4 ≤ center Z b := by unfold center; linarith [radius_one hp b]
  have hu' : 0 < center Z b := by linarith
  have hm := zoom_one Z b
  have hm' : 0 ≤ zoom Z b := by linarith
  have ht := log_nonneg (by linarith : 1 ≤ 2*center Z b)
  have hn : 0 ≤ 7/center Z b + log (2*center Z b)/2 + 1 := by positivity
  rcases le_total (center Z b) 8 with h|h
  · apply (mul_le_mul_of_nonneg_right (radius_zoom hp b) hn).trans
    have hs : log (2*center Z b) ≤ 4 := by
      rw [log_le_iff_le_exp (by positivity), show (4:ℝ) = (4:ℕ)*1 by norm_num,exp_nat_mul]
      exact le_trans (by linarith : 2*center Z b ≤ 2.7182818283^4)
        (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hm'
    linarith only [hl,hs,div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 7) (by norm_num) hu]
  have hc : ((1:ℕ):ℝ) ≤ cap Z := by
    have hh := sqrt_le_sqrt (large_one hz)
    rw [sqrt_one] at hh
    unfold cap
    norm_num
    linarith
  have hd := radius_cost hp hc hb
  simp only [Nat.cast_one,one_mul] at hd
  have hs : log (2*center Z b) ≤ 3+log Z/2 := by
    have he : 2*center Z b ≤ exp 3*√Z := by
      have h3 : 16 ≤ exp 3 := by
        rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,exp_nat_mul]
        exact le_trans (by norm_num : (16:ℝ) ≤ 2.7182818283^3)
          (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
      linarith only [hd,mul_le_mul_of_nonneg_right pi_lt_four.le (sqrt_nonneg Z),
        mul_le_mul_of_nonneg_right h3 (sqrt_nonneg Z)]
    simpa only [log_mul (exp_pos _).ne' (sqrt_pos.mpr hp).ne',log_exp,log_sqrt hp.le] using
      log_le_log (by positivity) he
  apply (mul_le_mul_of_nonneg_right (zoom_far hp b h) hn).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hm'
  linarith only [hl,hs,div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 7) (by norm_num) h]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

theorem principal_pole (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (A : Finset ℂ) (ha : ∀ ρ ∈ A, isZero χ ρ)
    {u : ℝ} (hu : 3/4 ≤ u) :
    poleMass χ u A ≤ 7/u + log (2*u)/2 + 1 := by
  have hp : 0 < u := by linarith
  let t := fun ρ : ℂ => |ρ.im|/u
  let m := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ:ℝ)
  have hs := finite_mass_lemma (show 0 ≤ u/π*log (2*u) from
    mul_nonneg (by positivity) (log_nonneg (by linarith))) (by positivity : 0 ≤ u/π)
    m t (fun ρ => by unfold t; positivity) A
    (fun S hS _ hx h => gm_scaled χ hχ S (fun ρ hρ => ha ρ (hS hρ)) hu hx h)
  have he : u*poleMass χ u A = ∑ ρ ∈ A, m ρ*decayF (t ρ) := by
    rw [poleMass,mul_sum]
    apply sum_congr rfl
    intro ρ _
    unfold m decayF t poisson
    rw [div_pow,sq_abs]
    field_simp
  apply le_of_mul_le_mul_left _ hp
  rw [he]
  apply hs.trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_right pi_gt_three.le hp.le]

theorem zeta_mass {Z b : ℝ} (hz : Large Z)
    (hb : height Z 1 b ≤ √Z/(23/10))
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (A : Finset ℂ) (hA : ∀ ρ ∈ A, isZero χ ρ) :
    zeroMass χ Z b A ≤ 493/1000*unitM Z b := by
  have h1 := radius_one (zero_lt_one.trans_le (large_one hz)) b
  have hu : 3/4 ≤ center Z b := by unfold center; linarith
  apply zero_from_pole hz
  exact (mul_le_mul_of_nonneg_left (principal_pole χ hχ A hA hu)
    (sqrt_nonneg _)).trans (zeta_price hz hb)

theorem weight_budget {Z b : ℝ} (hz : Large Z) {d : ℕ} [NeZero d]
    (hd : (d:ℝ) ≤ cap Z) (hb : height Z d b ≤ √Z/(23/10))
    (χ : DirichletCharacter ℂ d) (hχ : χ.IsPrimitive)
    (A : Finset ℂ) (hA : ∀ ρ ∈ A, isZero χ ρ) :
    zeroMass χ Z b A ≤ 493/1000*unitM Z b := by
  by_cases h : d = 1
  · subst d
    exact zeta_mass hz hb χ hχ A hA
  have hne : χ ≠ 1 := by
    intro hc
    rw [hc,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at hχ
    omega
  have hm : d ≠ 2 := by
    intro ht
    subst d
    apply hne
    ext x
    have hx : x = 1 := Subsingleton.elim x 1
    subst x
    simp
  have h0 := NeZero.ne d
  exact nontrivial_mass hz (by omega) hd hb χ hχ A hA

def EdgeTest (Z : ℝ) :=
  ∀ (d : ℕ) [NeZero d], (d:ℝ) ≤ cap Z →
  ∀ (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
  ∀ b : ℝ, height Z d b ≤ √Z/(23/10) →
  ∀ u v : ℝ, u < 0 → 0 < v → edge χ Z b u v ≤ 193/10000*unitM Z b

theorem zeros_of_edges {Z : ℝ} (hz : Large Z) (ha : EdgeTest Z) : ZeroCriterion Z := by
  intro d inst hd χ hχ b hb
  refine ⟨493/1000*unitM Z b,193/10000*unitM Z b,?_,
    weight_budget hz hd hb χ hχ,ha d hd χ hχ b hb,?_⟩
  · unfold allowance unitM zoom
    exact le_of_eq (by ring)
  simpa only [unitM,zoom,abs_neg] using ha d hd χ hχ (-b) (by simpa [height] using hb)

theorem shell_of_edges {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y)
    (ha : EdgeTest (scale Y)) :
    E Y - E (Y/4) ≤ 145/100*√Y*log Y^3 :=
  shell_of_zeros hy (zeros_of_edges (scale_large hy) ha)
end
end PrimePairSieve.Shell
