import Conjectures.Cuts.Refute7e09c5e9b47cdc3215b05b19.Part003

section AssemblyEndpoint



open Filter Topology Finset Real
open scoped Classical Pointwise
namespace Green39.Assembly
noncomputable section

local instance (p : Prime) : NeZero p.val := ⟨p.property.ne_zero⟩

def sliceCover (p : Prime) : ℝ := Concentration.sliceProbability (univ : Points p.val) p.val.sqrt (cover p.val)




theorem zz1b (C : (p : Prime) → Catalog p.val) {L : ℝ} (hL : 0 ≤ L)
    (hstage : ∀ᶠ p in atTop, StageSpec (C p))
    (hterm : ∀ᶠ p in atTop, log (1 + (((C p).containers (C p).stages).card:ℝ)) ≤
      L * log (p.val:ℝ)^ (2:ℝ))
    (hlaws : ∀ᶠ p in atTop, ((allLaws (C p)).card:ℝ) ≤ exp ((p.val.sqrt:ℝ)^(0.46:ℝ)))
    (hcost : ∀ᶠ p in atTop,
      (∑ i ∈ range (C p).stages, (((C p).containers i).card:ℝ)*((C p).laws i).card) ≤
        exp ((p.val.sqrt:ℝ)^(0.70:ℝ)))
    (hsmooth : ∀ᶠ p : Prime in atTop, ∀ μ ∈ allLaws (C p),
      Split.probability (space p.val) (fun q => ¬typical μ q) ≤ exp (-((p.val.sqrt:ℝ)^(0.48:ℝ)))) :
    Tendsto sliceCover atTop (𝓝 0) := by
  let Ps := fun p : Prime => (C p).containers (C p).stages
  have hsize : ∀ᶠ p in atTop, ∀ P ∈ Ps p, (P.card:ℝ) ≤ exp 5000 * p.val.sqrt := by
    filter_upwards [hstage] with p hs P hP
    exact (hs.containerSize _ le_rfl P hP).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs.stop) (Nat.cast_nonneg _))
  have ht := Terminal.zz1f Ps (ζ:=0.02) (exp_pos _).le
    (by norm_num) hL (by norm_num) hsize hterm
  let bad (p : Prime) := Concentration.sliceProbability (univ : Points p.val) p.val.sqrt (fun A => ¬ terminalOK (C p) A)
  have hb : Tendsto bad atTop (𝓝 0) := by
    have ht' := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=Prime))).sub ht
    convert ht' using 1
    · funext p
      have h := Terminal.zz04 (univ : Points p.val)
        (k:=p.val.sqrt) (by simpa using Nat.sqrt_le_self p.val) (terminalOK (C p))
      change _ = 1 - Concentration.sliceProbability _ _ (terminalOK (C p))
      unfold bad
      linarith
    · norm_num
  let k := fun p : Prime => (p.val.sqrt:ℝ)
  have hsu := exp_decay 0.48 0.5 (by norm_num) (by norm_num)
  have hhi := exp_decay 1 467 (by norm_num) (by norm_num)
  simp only [Real.rpow_one] at hhi
  have hupper := ((balance_decay.add hb).add hsu).add hhi
  simp only [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall fun p => by unfold sliceCover; unfold Concentration.sliceProbability; positivity
  · have hsp := prime_cofinal.eventually (OnePercent.Fourier.zz0u 8 (by norm_num))
    filter_upwards [hstage,hlaws,hcost,hsmooth,prime_root.eventually_ge_atTop 100000,hsp,
      prime_root_real.eventually (power_margin (a:=0.46) (b:=0.48) (by norm_num) 2),
      prime_root_real.eventually (power_margin (a:=0.70) (b:=1) (by norm_num) 1)]
      with p spec hl hc hs hk hsp hmargin hcost'
    have hk0 : 0 < p.val.sqrt := by omega
    have hx : 0 ≤ log ((p.val:ℝ) / p.val.sqrt) := log_nonneg
      ((one_le_div (Nat.cast_pos.mpr hk0)).mpr (Nat.cast_le.mpr (Nat.sqrt_le_self _)))
    have hpar (i : ℕ) (_ : i < (C p).stages) : 8*log (4*(p.val:ℝ)) <
        (sMax p.val.sqrt:ℝ)*eta (x p.val i)^2 :=
      hsp _ (Transcripts.zz4v hx (Nat.zero_le i))
    unfold sliceCover
    apply (cover_upper spec hk hpar _ hs).trans
    have hp := (numerical (p:=p.val) hk (Nat.lt_succ_sqrt' p.val)).1
    have h₁ : 2*(p.val:ℝ)*exp (-(k p)/200000000) ≤ 4*(k p)^2* exp (-(k p)/200000000) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      dsimp [k]; nlinarith [sq_nonneg (p.val.sqrt:ℝ)]
    have h₂ : ((allLaws (C p)).card:ℝ)*exp (-(k p ^ (0.48:ℝ))) ≤ exp (-0.5*k p ^ (0.48:ℝ)) := by
      apply (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans
      rw [←exp_add]; apply exp_le_exp.mpr; dsimp [k]; linarith
    have h₃ := mul_le_mul_of_nonneg_right hc (exp_pos (-468*k p)).le
    rw [←exp_add] at h₃
    have h₄ : exp (k p ^ (0.70:ℝ) + -468*k p) ≤ exp (-467*k p) := by
      apply exp_le_exp.mpr; simp only [rpow_one,one_mul] at hcost'; dsimp [k]; linarith
    exact add_le_add (add_le_add (add_le_add h₁ (le_refl (bad p))) h₂) (h₃.trans h₄)

end
end Green39.Assembly

end AssemblyEndpoint



section AssemblyUpstream



open Finset Filter Topology
open scoped Pointwise Classical
namespace Green39.Assembly
noncomputable section

theorem upstream_eq_slice (p k c : ℕ) [NeZero p] (hk : k ≤ p) :
    (proportionCoverable p k c : ℝ) = Concentration.sliceProbability
      (univ : Finset (ZMod p)) k (fun A => ∃ T : Finset (ZMod p), T.card ≤ c ∧ A+T=univ) := by
  rw [proportionCoverable, dif_neg (NeZero.ne p),if_neg (not_lt_of_ge hk)]
  unfold Concentration.sliceProbability
  push_cast
  congr 2
  apply congrArg Finset.card
  ext A
  simp only [mem_filter]

theorem exact_negation
    (h : Tendsto (fun p : {q : ℕ // q.Prime} =>
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let k := p.val.sqrt
      Concentration.sliceProbability (univ : Finset (ZMod p.val)) k
        (fun A => ∃ T : Finset (ZMod p.val), T.card ≤ ⌊1.01*(k:ℝ)⌋₊ ∧ A+T=univ)) atTop (𝓝 0)) :
    ¬ Green39.Variant101 := by
  intro hup
  unfold Green39.Variant101 at hup
  let : Nonempty {q : ℕ // q.Prime} := ⟨⟨2,Nat.prime_two⟩⟩
  apply zero_ne_one (tendsto_nhds_unique h _)
  convert hup using 1
  funext p
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  exact (upstream_eq_slice _ _ _ (Nat.sqrt_le_self p.val)).symm

end
end Green39.Assembly

end AssemblyUpstream



section Fitting







namespace Green39.Fitting
open Finset Real
noncomputable section
variable {ι : Type*} [Fintype ι]

def testMean (m f : ι → ℝ) : ℝ := ∑ x, m x * f x
def normalizer (m f : ι → ℝ) (t : ℝ) : ℝ := ∑ x, m x * exp (t * f x)
def tilt (m f : ι → ℝ) (t : ℝ) (x : ι) : ℝ :=
  m x * exp (t * f x) / normalizer m f t
def potential (ν m : ι → ℝ) : ℝ := -∑ x, ν x * log (m x)

variable [Nonempty ι]

theorem zz1z {m : ι → ℝ} (hm : ∀ x, 0 < m x) (f : ι → ℝ) (t : ℝ) :
    0 < normalizer m f t := by
  exact sum_pos (fun i _ => mul_pos (hm i) (exp_pos _)) univ_nonempty

theorem tilt_pos {m : ι → ℝ} (hm : ∀ x, 0 < m x) (f : ι → ℝ) (t : ℝ) (x : ι) :
    0 < tilt m f t x :=
  div_pos (mul_pos (hm x) (exp_pos _)) (zz1z hm f t)

theorem sum_tilt {m : ι → ℝ} (hm : ∀ x, 0 < m x) (f : ι → ℝ) (t : ℝ) :
    ∑ x, tilt m f t x = 1 := by
  simp only [tilt, ← sum_div]
  exact div_self (zz1z hm f t).ne'

theorem log_normalizer_le {m f : ι → ℝ} (hm : ∀ x, 0 < m x)
    (hs : ∑ x, m x = 1) (hf : ∀ x, |f x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    log (normalizer m f t) ≤ t * testMean m f + t^2 := by
  have hb (x : ι) : exp (t*f x) ≤ 1 + t*f x + t^2 := by
    have hab : |t*f x| ≤ t := by
      rw [abs_mul,abs_of_nonneg ht]
      simpa using mul_le_mul_of_nonneg_left (hf x) ht
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (hab.trans ht'))).2
    have hsq := sq_le_sq.mpr (show |t*f x| ≤ |t| by simpa [abs_of_nonneg ht] using hab)
    linarith
  have hbound : normalizer m f t ≤ 1 + t*testMean m f + t^2 := calc
    _ ≤ ∑ x, m x * (1+t*f x+t^2) := sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hb i) (hm i).le)
    _ = ∑ x, (m x + t*(m x*f x) + m x*t^2) := by
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by simp only [sum_add_distrib,←mul_sum,←sum_mul,hs,one_mul,testMean]
  linarith [log_le_sub_one_of_pos (zz1z hm f t)]

theorem potential_tilt {m ν : ι → ℝ} (hm : ∀ x, 0 < m x) (hν : ∑ x, ν x = 1)
    (f : ι → ℝ) (t : ℝ) :
    potential ν (tilt m f t) = potential ν m - t*testMean ν f + log (normalizer m f t) := by
  have he (x : ι) : ν x * log (tilt m f t x) =
      ν x * log (m x) + t*(ν x * f x) - ν x * log (normalizer m f t) := by
    rw [tilt,log_div (mul_pos (hm x) (exp_pos _)).ne' (zz1z hm f t).ne',
      log_mul (hm x).ne' (exp_pos _).ne',log_exp]
    ring
  simp only [potential,he,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul,hν,one_mul,testMean]
  ring


theorem update_decrement {m ν f : ι → ℝ} (hm : ∀ x, 0 < m x)
    (hs : ∑ x, m x = 1) (hν : ∑ x, ν x = 1) (hf : ∀ x, |f x| ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (hgap : η/2 ≤ testMean ν f - testMean m f) :
    potential ν (tilt m f (η/4)) ≤ potential ν m - η^2/16 := by
  rw [potential_tilt hm hν]
  have h := log_normalizer_le hm hs hf (t := η/4) (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hgap hη]

omit [Nonempty ι] in
theorem potential_nonneg {ν m : ι → ℝ} (hν : ∀ x, 0 ≤ ν x) (hm : ∀ x, 0 < m x)
    (hs : ∑ x, m x = 1) : 0 ≤ potential ν m := by
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro x _
  have hle : m x ≤ 1 := hs ▸ single_le_sum (f := m) (fun i _ => (hm i).le) (mem_univ x)
  exact mul_nonpos_of_nonneg_of_nonpos (hν x) (log_nonpos (hm x).le hle)

omit [Nonempty ι] in
theorem uniform_potential {ν : ι → ℝ} (hν : ∑ x, ν x = 1) :
    potential ν (fun _ => (Fintype.card ι : ℝ)⁻¹) = log (Fintype.card ι : ℝ) := by
  simp [potential, ←sum_mul, hν]


def trajectory (f : ℕ → ι → ℝ) (η : ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => (Fintype.card ι : ℝ)⁻¹
  | n+1 => tilt (trajectory f η n) (f n) (η/4)

theorem trajectory_law (f : ℕ → ι → ℝ) (η : ℝ) (n : ℕ) :
    (∀ i, 0 < trajectory f η n i) ∧ ∑ i, trajectory f η n i = 1 := by
  induction n with
  | zero =>
    have hpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    constructor
    · intro i
      exact inv_pos.mpr hpos
    · simp [trajectory,hpos.ne']
  | succ n ih =>
    exact ⟨tilt_pos ih.1 _ _, sum_tilt ih.1 _ _⟩



end
end Green39.Fitting

end Fitting



section CappedFit



namespace Green39.Fitting
open Finset Real
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def keep (J : Finset ι) (m : ι → ℝ) (x : ι) : ℝ := if x ∈ J then 0 else m x
def dropMass (J : Finset ι) (m : ι → ℝ) (x : ι) : ℝ := if x ∈ J then m x else 0
def clipped (J : Finset ι) (m : ι → ℝ) (x : ι) : ℝ := keep J m x / ∑ y, keep J m y

omit [Fintype ι] in
theorem split_mass (J : Finset ι) (m : ι → ℝ) (x : ι) :
    keep J m x + dropMass J m x = m x := by by_cases hx : x ∈ J <;> simp [keep,dropMass,hx]

omit [DecidableEq ι] in
theorem zz4g {m f : ι → ℝ} (hm : ∀ x, 0 ≤ m x) (hf : ∀ x, |f x| ≤ 1) :
    |testMean m f| ≤ ∑ x, m x := calc
  _ ≤ ∑ x, |m x * f x| := abs_sum_le_sum_abs _ _
  _ ≤ _ := by
    apply sum_le_sum
    intro x _
    rw [abs_mul,abs_of_nonneg (hm x)]
    simpa using mul_le_mul_of_nonneg_left (hf x) (hm x)


theorem clipped_test {m f : ι → ℝ} (J : Finset ι) (hm : ∀ x, 0 ≤ m x)
    (hs : ∑ x, m x = 1) (hf : ∀ x, |f x| ≤ 1) (hl : (∑ x, dropMass J m x) < 1) :
    |testMean (clipped J m) f - testMean m f| ≤ 2*∑ x, dropMass J m x := by
  let r := ∑ x, keep J m x
  let h := ∑ x, dropMass J m x
  have hk (x : ι) : 0 ≤ keep J m x := by simp [keep]; split <;> simp_all
  have hd (x : ι) : 0 ≤ dropMass J m x := by simp [dropMass]; split <;> simp_all
  have hm1 : r + h = 1 := by
    simpa [r,h,←sum_add_distrib,split_mass] using hs
  have hr : 0 < r := by change h < 1 at hl; linarith
  have hh : 0 ≤ h := sum_nonneg fun x _ => hd x
  have hmean : testMean m f = testMean (keep J m) f + testMean (dropMass J m) f := by
    simp only [testMean,←sum_add_distrib,←add_mul,split_mass]
  have hcmean : testMean (clipped J m) f = testMean (keep J m) f / r := by
    simp only [testMean,clipped,←sum_div,r,div_mul_eq_mul_div]
  have heq : testMean (clipped J m) f - testMean m f =
      (h/r)*testMean (keep J m) f - testMean (dropMass J m) f := by
    rw [hcmean,hmean]
    field_simp [hr.ne']
    linear_combination (testMean (keep J m) f) * (-hm1)
  rw [heq]
  calc
    _ ≤ |h/r * testMean (keep J m) f| + |testMean (dropMass J m) f| := abs_sub _ _
    _ ≤ h/r*r + h := by
      rw [abs_mul,abs_of_nonneg (div_nonneg hh hr.le)]
      exact add_le_add (mul_le_mul_of_nonneg_left (zz4g hk hf) (div_nonneg hh hr.le))
        (zz4g hd hf)
    _ = _ := by change h/r*r + h = 2*h; field_simp; ring

theorem clipped_law {m : ι → ℝ} {cap : ℝ} (hm : ∀ x, 0 ≤ m x) (hs : ∑ x, m x = 1)
    (hc : 0 ≤ cap) (J : Finset ι) (hout : ∀ x ∉ J, m x ≤ cap)
    (hl : (∑ x, dropMass J m x) ≤ 1/2) :
    (∑ x, clipped J m x = 1) ∧ ∀ x, 0 ≤ clipped J m x ∧ clipped J m x ≤ 2*cap := by
  have hh : (∑ x, keep J m x) + (∑ x, dropMass J m x) = 1 := by
    rw [←sum_add_distrib]; simpa only [split_mass] using hs
  have hr : 1 / 2 ≤ ∑ x, keep J m x := by linarith
  have hp : 0 < ∑ x, keep J m x := by linarith
  constructor
  · simp [clipped,←sum_div,hp.ne']
  · intro x
    have ha : 0 ≤ keep J m x := by by_cases h : x ∈ J <;> simp [keep,h,hm]
    have hb : keep J m x ≤ cap := by by_cases h : x ∈ J <;> simp [keep,h,hout,hc]
    exact ⟨div_nonneg ha hp.le,(div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg hc (sub_nonneg.mpr hr)])⟩

end
end Green39.Fitting

end CappedFit



section FitSearch



namespace Green39.Fitting
open Finset Real
noncomputable section
variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

def heavy (cap : ℝ) (m : ι → ℝ) : Finset ι := univ.filter (fun i => cap < m i)
abbrev Instruction (σ : Type*) := Option (Bool × σ)

def testAt (g : σ → ι → ℝ) (cap : ℝ) (m : ι → ℝ) : Instruction σ → ι → ℝ
  | none, i => if i ∈ heavy cap m then -1 else 0
  | some (true,j), i => g j i
  | some (false,j), i => -g j i

def decode (g : σ → ι → ℝ) (η cap : ℝ) : List (Instruction σ) → ι → ℝ
  | [] => fun _ => (Fintype.card ι : ℝ)⁻¹
  | c :: cs =>
    let m := decode g η cap cs
    tilt m (testAt g cap m c) (η/4)

def stop (ν : ι → ℝ) (g : σ → ι → ℝ) (η cap : ℝ) (m : ι → ℝ) : Prop :=
  let J := heavy cap m
  η/2 ≤ ∑ i, dropMass J ν i ∨
    ((∑ i, clipped J m i = 1) ∧ (∀ i, 0 ≤ clipped J m i ∧ clipped J m i ≤ 2*cap) ∧
    ∀ j, |testMean ν (g j) - testMean (clipped J m) (g j)| ≤ 3*η)

theorem testAt_bound {g : σ → ι → ℝ} (hg : ∀ j i, |g j i| ≤ 1)
    (cap : ℝ) (m : ι → ℝ) (c : Instruction σ) (i : ι) : |testAt g cap m c i| ≤ 1 := by
  cases c with
  | none => by_cases h : i ∈ heavy cap m <;> simp [testAt,h]
  | some c => rcases c with ⟨b,j⟩; cases b <;> simpa [testAt] using hg j i

theorem heavy_mean (q m : ι → ℝ) (g : σ → ι → ℝ) (cap : ℝ) :
    testMean q (testAt g cap m none) = -(∑ i, dropMass (heavy cap m) q i) := by
  unfold testMean
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ heavy cap m <;> simp [testAt,dropMass,h]

theorem stop_or_update {m ν : ι → ℝ} {g : σ → ι → ℝ} {η cap : ℝ}
    (hg : ∀ j i, |g j i| ≤ 1) (hm : ∀ i, 0 < m i) (hs : ∑ i, m i = 1)
    (hc : 0 ≤ cap) (he : 0 ≤ η) (he' : η ≤ 1/2) :
    stop ν g η cap m ∨ ∃ c : Instruction σ,
      η/2 ≤ testMean ν (testAt g cap m c) - testMean m (testAt g cap m c) := by
  classical
  by_cases ht : η/2 ≤ ∑ i, dropMass (heavy cap m) ν i
  · exact Or.inl (Or.inl ht)
  by_cases hw : η < ∑ i, dropMass (heavy cap m) m i
  · refine Or.inr ⟨none,?_⟩
    rw [heavy_mean,heavy_mean]
    linarith
  have hsmall := le_of_not_gt hw
  by_cases htests : ∀ j, |testMean ν (g j)-testMean m (g j)| ≤ η/2
  · have h := clipped_law (fun i => (hm i).le) hs hc (heavy cap m)
        (fun x hx => le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)))
        (hsmall.trans he')
    refine Or.inl (Or.inr ⟨h.1,h.2,fun j => ?_⟩)
    have hh := clipped_test (heavy cap m) (fun i => (hm i).le) hs (hg j) (by linarith)
    have hb := abs_sub_le (testMean ν (g j)) (testMean m (g j)) (testMean (clipped (heavy cap m) m) (g j))
    rw [abs_sub_comm (testMean m (g j))] at hb
    linarith [htests j]
  · push Not at htests
    obtain ⟨j,hj⟩ := htests
    rcases lt_abs.mp hj with h | h
    · refine Or.inr ⟨some (true,j),?_⟩
      change η/2 ≤ testMean ν (g j) - testMean m (g j)
      exact h.le
    · refine Or.inr ⟨some (false,j),?_⟩
      simp only [testAt,testMean,mul_neg,sum_neg_distrib] at *
      linarith

variable [Nonempty ι]

theorem decode_law (g : σ → ι → ℝ) (η cap : ℝ) (cs : List (Instruction σ)) :
    (∀ i, 0 < decode g η cap cs i) ∧ ∑ i, decode g η cap cs i = 1 := by
  induction cs with
  | nil => exact trajectory_law (fun _ _ => 0) η 0
  | cons c cs ih => exact ⟨tilt_pos ih.1 _ _,sum_tilt ih.1 _ _⟩



theorem finite_search {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (hνs : ∑ i, ν i = 1)
    {g : σ → ι → ℝ} (hg : ∀ j i, |g j i| ≤ 1) {η cap : ℝ} (he : 0 < η)
    (he' : η ≤ 1/2) (hc : 0 ≤ cap) (B : ℕ) (hB : 16*log (Fintype.card ι) < B*η^2) :
    ∃ cs : List (Instruction σ), cs.length ≤ B ∧ stop ν g η cap (decode g η cap cs) := by
  classical
  by_contra! hx
  have extend (j : ℕ) (hj : j ≤ B) : ∃ cs : List (Instruction σ), cs.length = j ∧
      potential ν (decode g η cap cs) + j*(η^2/16) ≤ log (Fintype.card ι) := by
    induction j with
    | zero => exact ⟨[],rfl,by simp [decode,uniform_potential hνs]⟩
    | succ j ih =>
      have hj' : j ≤ B := by omega
      obtain ⟨cs,hlen,hold⟩ := ih hj'
      obtain ⟨hm,hs⟩ := decode_law g η cap cs
      obtain ⟨c,hgap⟩ := (stop_or_update hg hm hs hc he.le he').resolve_left
        (hx cs (hlen ▸ hj'))
      have hd := update_decrement hm hs hνs (testAt_bound hg cap _ c) he.le (by linarith) hgap
      refine ⟨c::cs,by simp [hlen],?_⟩
      simp only [decode,Nat.cast_succ]
      linarith
  obtain ⟨cs,_,h⟩ := extend B le_rfl
  obtain ⟨hm,hs⟩ := decode_law g η cap cs
  linarith [potential_nonneg hν hm hs]

end
end Green39.Fitting

end FitSearch



section FitStage



namespace Green39.Fitting
open Finset Real
noncomputable section
variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

def uniformOn (F : Finset ι) (i : ι) : ℝ := if i ∈ F then (F.card : ℝ)⁻¹ else 0

omit [Fintype ι] in
theorem uniformOn_nonneg (F : Finset ι) (i : ι) : 0 ≤ uniformOn F i := by
  by_cases hi : i ∈ F <;> simp [uniformOn,hi]

theorem uniformOn_sum {F : Finset ι} (hF : F.Nonempty) : ∑ i, uniformOn F i = 1 := by
  classical
  simp [uniformOn,Finset.sum_ite_mem, (show (F.card : ℝ) ≠ 0 by exact_mod_cast hF.card_pos.ne')]

theorem uniformOn_drop (F J : Finset ι) :
    ∑ i, dropMass J (uniformOn F) i = ((J ∩ F).card : ℝ) / (F.card : ℝ) := by
  classical
  have h (i : ι) : dropMass J (uniformOn F) i =
      if i ∈ J ∩ F then (F.card : ℝ)⁻¹ else 0 := by
    by_cases hi : i ∈ J <;> by_cases hf : i ∈ F <;> simp [dropMass,uniformOn,hi,hf]
  simp only [h,Finset.sum_ite_mem,Finset.univ_inter,sum_const,nsmul_eq_mul,div_eq_mul_inv]

def Fitted (F : Finset ι) (g : σ → ι → ℝ) (η cap : ℝ) (μ : ι → ℝ) : Prop :=
  (∑ i, μ i = 1) ∧ (∀ i, 0 ≤ μ i ∧ μ i ≤ 2*cap) ∧
  ∀ j, |testMean (uniformOn F) (g j) - testMean μ (g j)| ≤ 3*η

def recordedUnion (g : σ → ι → ℝ) (η cap : ℝ) : List (List (Instruction σ)) → Finset ι
  | [] => ∅
  | w :: ws => heavy cap (decode g η cap w) ∪ recordedUnion g η cap ws

variable [Nonempty ι]



theorem stage_stageChoice {g : σ → ι → ℝ} (hg : ∀ j i, |g j i| ≤ 1)
    {η cap θ : ℝ} (he : 0 < η) (he' : η ≤ 1/2) (hc : 0 ≤ cap) (ht : 0 < θ)
    (B : ℕ) (hB : 16*log (Fintype.card ι) < B*η^2)
    (n : ℕ) (V : Finset ι) (hN : (1-η/2)^n * V.card < θ) :
    (∃ F ⊆ V, θ ≤ F.card ∧ ∃ w : List (Instruction σ), w.length ≤ B ∧
      Fitted F g η cap (clipped (heavy cap (decode g η cap w)) (decode g η cap w))) ∨
    (∃ ws : List (List (Instruction σ)), ws.length ≤ n ∧ (∀ w ∈ ws, w.length ≤ B) ∧
      ((V \ recordedUnion g η cap ws).card : ℝ) < θ) := by
  classical
  induction n generalizing V with
  | zero => exact Or.inr ⟨[],by simp,by simp,by simpa [recordedUnion] using hN⟩
  | succ n ih =>
    by_cases hv : (V.card : ℝ) < θ
    · exact Or.inr ⟨[],by simp,by simp,by simpa [recordedUnion] using hv⟩
    have hp : V.Nonempty := by
      apply card_pos.mp
      exact_mod_cast ht.trans_le (le_of_not_gt hv)
    obtain ⟨w,hw,hstop⟩ := finite_search (uniformOn_nonneg V) (uniformOn_sum hp) hg he he' hc B hB
    let J := heavy cap (decode g η cap w)
    rcases hstop with hpeel | hfit
    · change η / 2 ≤ ∑ i, dropMass J (uniformOn V) i at hpeel
      rw [uniformOn_drop] at hpeel
      have hsize := (le_div_iff₀ (show 0 < (V.card : ℝ) by exact_mod_cast hp.card_pos)).mp hpeel
      have hcard : (V \ J).card + (J ∩ V).card = V.card := by
        rw [inter_comm J V]
        exact card_sdiff_add_card_inter V J
      have hleft : ((V \ J).card : ℝ) ≤ (1-η/2)*V.card := by
        have hh : ((V \ J).card : ℝ) + (J ∩ V).card = V.card := by exact_mod_cast hcard
        linarith
      have hnext : (1-η/2)^n * (V \ J).card < θ := by
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hleft
          (pow_nonneg (by linarith : 0 ≤ 1-η/2) _))
        simpa [pow_succ,mul_assoc] using hN
      rcases ih (V \ J) hnext with ⟨F,hF,hF',w',hw',hf'⟩ | ⟨ws,hws,hs,hsmall⟩
      · exact Or.inl ⟨F,hF.trans sdiff_subset,hF',w',hw',hf'⟩
      · refine Or.inr ⟨w::ws,by simpa using hws,?_,?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hw
          · exact hs u hu
        · have heq : V \ recordedUnion g η cap (w::ws) = (V \ J) \ recordedUnion g η cap ws := by
            ext i
            simp [recordedUnion,J]
            tauto
          simpa only [heq] using hsmall
    · exact Or.inl ⟨V,Subset.rfl,le_of_not_gt hv,w,hw,hfit⟩

end
end Green39.Fitting

end FitStage



section FitFourier



namespace Green39.Fitting
open Finset Real
noncomputable section
variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

def realTests (χ : σ → ι → ℂ) (j : σ × Bool) (i : ι) : ℝ :=
  if j.2 then (χ j.1 i).re else (χ j.1 i).im

def transform (χ : σ → ι → ℂ) (m : ι → ℝ) (j : σ) : ℂ :=
  ∑ i, χ j i * (m i : ℂ)

omit [Fintype ι] [DecidableEq ι] in
theorem realTests_bound {χ : σ → ι → ℂ} (h : ∀ j i, ‖χ j i‖ ≤ 1) :
    ∀ j i, |realTests χ j i| ≤ 1 := by
  rintro ⟨j,b⟩ i
  cases b
  · exact (Complex.abs_im_le_norm _).trans (h j i)
  · exact (Complex.abs_re_le_norm _).trans (h j i)

omit [DecidableEq ι] in
theorem transform_re (χ : σ → ι → ℂ) (m : ι → ℝ) (j : σ) :
    (transform χ m j).re = testMean m (realTests χ (j,true)) := by
  simp [transform,testMean,realTests,Complex.re_sum,Complex.mul_re,mul_comm]

omit [DecidableEq ι] in
theorem transform_im (χ : σ → ι → ℂ) (m : ι → ℝ) (j : σ) :
    (transform χ m j).im = testMean m (realTests χ (j,false)) := by
  simp [transform,testMean,realTests,Complex.im_sum,Complex.mul_im,mul_comm]

theorem zz45 {F : Finset ι} {χ : σ → ι → ℂ} {η cap : ℝ} {μ : ι → ℝ}
    (he : 0 ≤ η) (hf : Fitted F (realTests χ) η cap μ) (j : σ) :
    ‖transform χ (uniformOn F) j - transform χ μ j‖ ≤ 5*η := by
  let z := transform χ (uniformOn F) j - transform χ μ j
  have hr : |z.re| ≤ 3*η := by simpa only [z,Complex.sub_re,transform_re] using hf.2.2 (j,true)
  have hi : |z.im| ≤ 3*η := by simpa only [z,Complex.sub_im,transform_im] using hf.2.2 (j,false)
  have hrs := sq_le_sq.mpr (show |z.re| ≤ |3*η| by simpa [abs_of_nonneg (by positivity : 0 ≤ 3*η)] using hr)
  have his := sq_le_sq.mpr (show |z.im| ≤ |3*η| by simpa [abs_of_nonneg (by positivity : 0 ≤ 3*η)] using hi)
  have hz := Complex.sq_norm z
  rw [Complex.normSq_apply] at hz
  change ‖z‖ ≤ 5*η
  nlinarith [norm_nonneg z,sq_nonneg η]

theorem cyclic_transform {p : ℕ} [NeZero p] (m : ZMod p → ℝ) (j : ZMod p) :
    transform (fun t i : ZMod p => ZMod.stdAddChar (-(i*t))) m j =
      ZMod.dft (fun i => (m i : ℂ)) j := by
  simp only [transform,ZMod.dft_apply,smul_eq_mul]

omit [DecidableEq ι] in
theorem heavy_card {m : ι → ℝ} (hm : ∀ x, 0 ≤ m x) (hs : ∑ x, m x = 1)
    {cap : ℝ} (hc : 0 < cap) : ((heavy cap m).card : ℝ) ≤ 1/cap := by
  apply (le_div_iff₀ hc).mpr
  calc
    _ = ∑ _ ∈ heavy cap m, cap := by simp
    _ ≤ ∑ i ∈ heavy cap m, m i := by
       apply sum_le_sum
       intro i hi
       exact (mem_filter.mp hi).2.le
    _ ≤ ∑ i, m i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hm i)
    _ = _ := hs

theorem recordedUnion_card [Nonempty ι] (g : σ → ι → ℝ) (η : ℝ) {cap : ℝ}
    (hc : 0 < cap) (ws : List (List (Instruction σ))) :
    ((recordedUnion g η cap ws).card : ℝ) ≤ ws.length / cap := by
  induction ws with
  | nil => simp [recordedUnion]
  | cons w ws ih =>
    let J := heavy cap (decode g η cap w)
    have hsub : (recordedUnion g η cap (w::ws)).card ≤ J.card + (recordedUnion g η cap ws).card :=
      card_union_le _ _
    obtain ⟨hm,hs⟩ := decode_law g η cap w
    have hJ := heavy_card (fun i => (hm i).le) hs hc
    calc
      ((recordedUnion g η cap (w::ws)).card : ℝ)
          ≤ (J.card : ℝ) + (recordedUnion g η cap ws).card := by exact_mod_cast hsub
      _ ≤ 1/cap + ws.length/cap := add_le_add hJ ih
      _ = _ := by simp [add_div,add_comm]

def cyclicTests (p : ℕ) [NeZero p] := realTests (fun t i : ZMod p => ZMod.stdAddChar (-(i*t)))

def fittedLaw {p : ℕ} [NeZero p] (η cap : ℝ) (w : List (Instruction (ZMod p × Bool))) :
    ZMod p → ℝ :=
  let m := decode (cyclicTests p) η cap w
  clipped (heavy cap m) m



theorem cyclic_stage {p : ℕ} [NeZero p] {η cap θ : ℝ} (he : 0 < η)
    (he' : η ≤ 1/2) (hc : 0 < cap) (ht : 0 < θ)
    (B n : ℕ) (hB : 16*log p < B*η^2) (V : Finset (ZMod p))
    (hN : (1-η/2)^n * V.card < θ) :
    (∃ F ⊆ V, θ ≤ F.card ∧ ∃ w : List (Instruction (ZMod p × Bool)), w.length ≤ B ∧
      let μ := fittedLaw η cap w
      (∑ i, μ i = 1) ∧ (∀ i, 0 ≤ μ i ∧ μ i ≤ 2*cap) ∧ ∀ j : ZMod p,
      ‖ZMod.dft (fun i => (uniformOn F i : ℂ)) j - ZMod.dft (fun i => (μ i : ℂ)) j‖ ≤ 5*η) ∨
    (∃ ws : List (List (Instruction (ZMod p × Bool))), ws.length ≤ n ∧ (∀ w ∈ ws, w.length ≤ B) ∧
      let P := recordedUnion (cyclicTests p) η cap ws
      (P.card : ℝ) ≤ n/cap ∧ ((V \ P).card : ℝ) < θ) := by
  have hg : ∀ j i, |cyclicTests p j i| ≤ 1 := by
    apply realTests_bound
    intro j i
    simp
  have hh := stage_stageChoice hg he he' hc.le ht B (by simpa [ZMod.card] using hB) n V hN
  rcases hh with ⟨F,hFV,hs,w,hw,hf⟩ | ⟨ws,hn,hlen,hrem⟩
  · refine Or.inl ⟨F,hFV,hs,w,hw,hf.1,hf.2.1,?_⟩
    intro j
    simpa only [fittedLaw,cyclic_transform] using zz45 he.le hf j
  · refine Or.inr ⟨ws,hn,hlen,?_,hrem⟩
    exact (recordedUnion_card (cyclicTests p) η hc ws).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hn) hc.le)


end
end Green39.Fitting

end FitFourier



section FitParameters



namespace Green39.Fitting
open Real
noncomputable section

def wordBudget (p : ℕ) (η : ℝ) : ℕ := ⌊16*log p / η^2⌋₊ + 1
def peelBudget (η ξ : ℝ) : ℕ := ⌊(2/η)*log (2/ξ)⌋₊ + 1

theorem wordBudget_spec (p : ℕ) {η : ℝ} (he : 0 < η) :
    16*log p < (wordBudget p η : ℝ)*η^2 := by
  apply (div_lt_iff₀ (sq_pos_of_pos he)).mp
  simpa [wordBudget] using Nat.lt_floor_add_one (16*log p/η^2)

theorem peelBudget_spec {η ξ : ℝ} (he : 0 < η) (he' : η ≤ 1/2) (hξ : 0 < ξ) :
    (1-η/2)^(peelBudget η ξ) < ξ/2 := by
  let n := peelBudget η ξ
  have hn : (2/η)*log (2/ξ) < (n : ℝ) := by
    simpa [n,peelBudget] using Nat.lt_floor_add_one ((2/η)*log (2/ξ))
  have hlog : log (2/ξ) < (n : ℝ)*η/2 := by
    have hh := mul_lt_mul_of_pos_right hn he
    field_simp [ne_of_gt he] at hh
    linarith
  have hx : 1-η/2 ≤ exp (-(η/2)) := by linarith [add_one_le_exp (-(η/2))]
  calc
    _ ≤ exp (-(η/2))^n := pow_le_pow_left₀ (by linarith) hx _
    _ = exp ((n:ℝ)*(-(η/2))) := (exp_nat_mul _ _).symm
    _ < exp (-log (2/ξ)) := exp_lt_exp.mpr (by linarith)
    _ = _ := by rw [exp_neg,exp_log (by positivity)]; field_simp


theorem zz48 {p : ℕ} [NeZero p] (V : Finset (ZMod p)) {k η ξ K : ℝ}
    (hk : 0 < k) (hV : V.card ≤ 2*k) (he : 0 < η) (he' : η ≤ 1/2)
    (hξ : 0 < ξ) (hK : 0 < K) :
    (∃ F ⊆ V, ξ*k ≤ F.card ∧ ∃ w : List (Instruction (ZMod p × Bool)),
      w.length ≤ wordBudget p η ∧
      let μ := fittedLaw η (1/(K*k)) w
      (∑ i, μ i = 1) ∧ (∀ i, 0 ≤ μ i ∧ μ i ≤ 2*(1/(K*k))) ∧ ∀ j : ZMod p,
      ‖ZMod.dft (fun i => (uniformOn F i : ℂ)) j - ZMod.dft (fun i => (μ i : ℂ)) j‖ ≤ 5*η) ∨
    (∃ ws : List (List (Instruction (ZMod p × Bool))), ws.length ≤ peelBudget η ξ ∧
      (∀ w ∈ ws, w.length ≤ wordBudget p η) ∧
      let P := recordedUnion (cyclicTests p) η (1/(K*k)) ws
      (P.card : ℝ) ≤ (peelBudget η ξ : ℝ) / (1/(K*k)) ∧ ((V \ P).card : ℝ) < ξ*k) := by
  apply cyclic_stage he he' (by positivity) (by positivity) _ _ (wordBudget_spec p he) V
  calc
    _ ≤ (1-η/2)^peelBudget η ξ * (2*k) :=
      mul_le_mul_of_nonneg_left hV (pow_nonneg (by linarith) _)
    _ < (ξ/2)*(2*k) := mul_lt_mul_of_pos_right (peelBudget_spec he he' hξ) (by positivity)
    _ = _ := by ring

end
end Green39.Fitting

end FitParameters



section TranscriptCount



namespace Green39.Transcripts

open Finset


abbrev Instruction (p : ℕ) := (Fin 4 × Fin p) ⊕ Unit

theorem zz3v (p : ℕ) : Fintype.card (Instruction p) = 4 * p + 1 := by
  simp

variable {A : Type*} [DecidableEq A]


def words (alphabet : Finset A) : ℕ → Finset (List A)
  | 0 => {[]}
  | n + 1 => insert [] ((alphabet ×ˢ words alphabet n).image fun aw => aw.1 :: aw.2)

theorem mem_words {alphabet : Finset A} {n : ℕ} {w : List A} :
    w ∈ words alphabet n ↔ w.length ≤ n ∧ ∀ a ∈ w, a ∈ alphabet := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp [words, ih, forall_eq_or_imp, and_assoc, and_left_comm, and_comm]


def wordCount (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + a * wordCount a n


theorem card_words (alphabet : Finset A) (n : ℕ) :
    (words alphabet n).card = wordCount alphabet.card n := by
  induction n with
  | zero => simp [words, wordCount]
  | succ n ih =>
    have hnil : [] ∉ (alphabet ×ˢ words alphabet n).image
        (fun aw : A × List A => aw.1 :: aw.2) := by simp
    have hinj : Function.Injective (fun aw : A × List A => aw.1 :: aw.2) := by
      rintro ⟨a, w⟩ ⟨b, v⟩ h
      simpa using h
    rw [words, card_insert_of_notMem hnil, card_image_of_injective _ hinj,
      card_product, ih, wordCount, Nat.add_comm]

theorem zz4h (a n : ℕ) : wordCount a n ≤ (a + 1) ^ n := by
  induction n with
  | zero => simp [wordCount]
  | succ n ih =>
    rw [wordCount]
    calc
      1 + a * wordCount a n ≤ (a + 1) ^ n + a * (a + 1) ^ n :=
        Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) (Nat.mul_le_mul_left a ih)
      _ = (a + 1) ^ (n + 1) := by rw [pow_succ]; ring



structure Stage (State A Law Point : Type*) where
  reset : State
  step : State → A → State
  law : State → Law
  heavy : State → Finset Point

variable {State Law Point : Type*}

def Stage.replay (stage : Stage State A Law Point) (record : List A) : State :=
  record.foldl stage.step stage.reset

def Stage.outputLaw (stage : Stage State A Law Point) (record : List A) : Law :=
  stage.law (stage.replay record)

def Stage.outputHeavy (stage : Stage State A Law Point) (record : List A) : Finset Point :=
  stage.heavy (stage.replay record)

variable [DecidableEq Point]


def Stage.outputContainer (stage : Stage State A Law Point) : List (List A) → Finset Point
  | [] => ∅
  | record :: rest => stage.outputHeavy record ∪ stage.outputContainer rest

def Stage.lawList [DecidableEq Law] (stage : Stage State A Law Point)
    (alphabet : Finset A) (runBudget : ℕ) : Finset Law :=
  (words alphabet runBudget).image stage.outputLaw

def Stage.containerList (stage : Stage State A Law Point)
    (alphabet : Finset A) (runBudget removalBudget : ℕ) : Finset (Finset Point) :=
  (words (words alphabet runBudget) removalBudget).image stage.outputContainer

theorem Stage.outputContainer_mem (stage : Stage State A Law Point)
    {alphabet : Finset A} {runBudget removalBudget : ℕ} {records : List (List A)}
    (hlen : records.length ≤ removalBudget)
    (hword : ∀ record ∈ records, record.length ≤ runBudget ∧ ∀ a ∈ record, a ∈ alphabet) :
    stage.outputContainer records ∈ stage.containerList alphabet runBudget removalBudget :=
  mem_image_of_mem _ (mem_words.mpr ⟨hlen, fun record hr => mem_words.mpr (hword record hr)⟩)

omit [DecidableEq Point] in
theorem Stage.card_lawList_le [DecidableEq Law] (stage : Stage State A Law Point)
    (alphabet : Finset A) (runBudget : ℕ) :
    (stage.lawList alphabet runBudget).card ≤ wordCount alphabet.card runBudget :=
  card_words alphabet runBudget ▸ card_image_le

theorem Stage.zz4a (stage : Stage State A Law Point)
    (alphabet : Finset A) (runBudget removalBudget : ℕ) :
    (stage.containerList alphabet runBudget removalBudget).card ≤
      wordCount (wordCount alphabet.card runBudget) removalBudget := by
  unfold Stage.containerList
  exact card_image_le.trans (by rw [card_words, card_words])

omit [DecidableEq A] in
theorem Stage.zz3t (stage : Stage State A Law Point)
    (records : List (List A)) (heavyBudget : ℕ)
    (h : ∀ record ∈ records, (stage.outputHeavy record).card ≤ heavyBudget) :
    (stage.outputContainer records).card ≤ records.length * heavyBudget := by
  induction records with
  | nil => simp [Stage.outputContainer]
  | cons record rest ih =>
    rw [Stage.outputContainer, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (card_union_le _ _).trans (by
      have hfirst := h record List.mem_cons_self
      have hrest := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      omega)

theorem Stage.zz33 (stage : Stage State A Law Point)
    (alphabet : Finset A) (runBudget removalBudget heavyBudget : ℕ)
    (h : ∀ record ∈ words alphabet runBudget, (stage.outputHeavy record).card ≤ heavyBudget)
    {container : Finset Point} (hmem : container ∈ stage.containerList alphabet runBudget removalBudget) :
    container.card ≤ removalBudget * heavyBudget := by
  obtain ⟨records, hrecords, rfl⟩ := mem_image.mp hmem
  obtain ⟨hlen, hwords⟩ := mem_words.mp hrecords
  exact (stage.zz3t records heavyBudget
    (fun record hr => h record (hwords record hr))).trans (Nat.mul_le_mul_right _ hlen)

end Green39.Transcripts

end TranscriptCount



section TranscriptBounds



namespace Green39.Transcripts

open Finset Real

noncomputable section

def logCard {V : Type*} (s : Finset V) : ℝ := log (1 + (s.card : ℝ))

theorem zz0n {v a : ℝ} (hv : 0 ≤ v) (ha : 1 ≤ a)
    (n : ℕ) (h : v ≤ a ^ n) :
    log (1 + v) ≤ log 2 + (n : ℝ) * log a := by
  have hp : 1 ≤ a ^ n := one_le_pow₀ ha
  have ha' : 0 < a := zero_lt_one.trans_le ha
  calc
    log (1 + v) ≤ log (2 * a ^ n) := log_le_log (by positivity) (by linarith)
    _ = _ := by rw [log_mul (by norm_num) (pow_ne_zero _ ha'.ne'), log_pow]

variable {State A Law Point : Type*} [DecidableEq A]

theorem Stage.logCard_lawList_le [DecidableEq Law] (stage : Stage State A Law Point)
    (alphabet : Finset A) (L : ℕ) :
    logCard (stage.lawList alphabet L) ≤ log 2 + (L : ℝ) * log (1 + alphabet.card) := by
  apply zz0n (Nat.cast_nonneg _)
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact_mod_cast (stage.card_lawList_le alphabet L).trans
    (by simpa only [Nat.add_comm] using zz4h alphabet.card L)

theorem Stage.zz37 [DecidableEq Point] (stage : Stage State A Law Point)
    (alphabet : Finset A) (L R : ℕ) :
    logCard (stage.containerList alphabet L R) ≤
      log 2 + (R : ℝ) * (log 2 + (L : ℝ) * log (1 + alphabet.card)) := by
  let W := wordCount alphabet.card L
  have hcard : ((stage.containerList alphabet L R).card : ℝ) ≤ (1 + (W : ℝ)) ^ R := by
    exact_mod_cast (stage.zz4a alphabet L R).trans (by
      simpa only [Nat.add_comm] using zz4h W R)
  have hword : (W : ℝ) ≤ (1 + (alphabet.card : ℝ)) ^ L := by
    exact_mod_cast (by simpa only [Nat.add_comm] using zz4h alphabet.card L :
      W ≤ (1 + alphabet.card) ^ L)
  calc
    logCard (stage.containerList alphabet L R) ≤ log 2 + (R : ℝ) * log (1 + W) :=
      zz0n (Nat.cast_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _))
        R hcard
    _ ≤ _ := by
      have hlog := zz0n (Nat.cast_nonneg _)
        (le_add_of_nonneg_right (Nat.cast_nonneg _)) L hword
      have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) R)
      exact add_le_add (le_refl _) hmul

theorem logCard_mono {V : Type*} {s t : Finset V} (h : s ⊆ t) : logCard s ≤ logCard t := by
  have hc : (s.card : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast card_le_card h
  exact log_le_log (by positivity) (by linarith only [hc])


theorem logCard_biUnion_le {I V : Type*} [DecidableEq V]
    (indices : Finset I) (f : I → Finset V) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ indices, logCard (f i) ≤ B) :
    logCard (indices.biUnion f) ≤ log (1 + (indices.card : ℝ)) + B := by
  have hcount i (hi : i ∈ indices) : ((f i).card : ℝ) ≤ exp B :=
    (by linarith : ((f i).card : ℝ) ≤ 1 + (f i).card).trans
      ((log_le_iff_le_exp (by positivity)).mp (h i hi))
  have hsum : ((indices.biUnion f).card : ℝ) ≤ (indices.card : ℝ) * exp B := calc
    _ ≤ ∑ i ∈ indices, ((f i).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := indices) (t := f))
    _ ≤ ∑ _i ∈ indices, exp B := sum_le_sum hcount
    _ = _ := by simp
  have hexp : 1 ≤ exp B := one_le_exp hB
  calc
    logCard (indices.biUnion f) ≤ log ((1 + (indices.card : ℝ)) * exp B) := by
      apply log_le_log (by positivity)
      linarith
    _ = _ := by rw [log_mul (by positivity) (exp_pos B).ne', log_exp]

def inverseEta (x : ℝ) : ℝ := exp (1000 + (11 / 50 : ℝ) * x)

theorem inv_inverseEta (x : ℝ) : (inverseEta x)⁻¹ = exp (-1000 - (11 / 50 : ℝ) * x) := by
  rw [inverseEta, ← exp_neg]
  congr 1
  ring

def runBudget (p : ℕ) (x : ℝ) : ℕ := ⌈16 * log (p : ℝ) * inverseEta x ^ 2⌉₊ + 1

def removalBudget (x : ℝ) : ℕ := 2 + ⌈2 * inverseEta x * log (2 * x ^ 2)⌉₊

theorem zz2j : Monotone inverseEta := by
  intro x y hxy
  unfold inverseEta
  exact exp_le_exp.mpr (by linarith)

theorem zz06 {x : ℝ} (hx : 0 ≤ x) : 1 ≤ inverseEta x := by
  unfold inverseEta
  exact one_le_exp (by positivity)

theorem zz40 {x : ℝ} (hx : 0 ≤ x) :
    (inverseEta x)⁻¹ ≤ 1 / 2 := by
  have he : 2 ≤ inverseEta x := by
    unfold inverseEta
    linarith [add_one_le_exp (1000 + (11 / 50 : ℝ) * x)]
  rw [← one_div, div_le_iff₀ (by linarith : 0 < inverseEta x)]
  linarith


theorem runBudget_le {p : ℕ} {x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    (runBudget p x : ℝ) ≤ 18 * inverseEta x ^ 2 * (1 + log (p : ℝ)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog := log_nonneg hp'
  have hsq : 1 ≤ inverseEta x ^ 2 := one_le_pow₀ (zz06 hx)
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ 16 * log (p : ℝ) * inverseEta x ^ 2 by positivity)
  unfold runBudget
  push_cast
  nlinarith only [hceil, hsq, mul_nonneg hlog (sq_nonneg (inverseEta x))]

theorem zz11 : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem zz09 {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log (2 * x ^ 2) := by
  exact log_nonneg (by nlinarith [sq_nonneg (x - 1)])

theorem zz3u {x : ℝ} (hx : 1 ≤ x) :
    (removalBudget x : ℝ) < 3 + 2 * inverseEta x * log (2 * x ^ 2) := by
  have he : 0 ≤ inverseEta x := (zero_le_one.trans (zz06 (by linarith)))
  have hc := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he)
    (zz09 hx))
  unfold removalBudget
  push_cast
  linarith


theorem log_alphabet_le {p : ℕ} (hp : 0 < p) :
    log (1 + ((univ : Finset (Instruction p)).card : ℝ)) ≤ 6 * (1 + log (p : ℝ)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by positivity
  rw [card_univ, zz3v]
  push_cast
  calc
    log (1 + (4 * (p : ℝ) + 1)) ≤ log (6 * (p : ℝ)) := log_le_log (by positivity) (by linarith)
    _ = log 6 + log (p : ℝ) := log_mul (by norm_num) hp0.ne'
    _ ≤ _ := by linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 6), log_nonneg hp']

theorem zz2u {p L : ℕ} {C E x : ℝ}
    (hp : 0 < p) (hC : 1 ≤ C) (hx : 0 ≤ x) (hE : inverseEta x ≤ E)
    (hL : (L : ℝ) ≤ C * (inverseEta x) ^ 2 * (1 + log (p : ℝ))) :
    log 2 + (L : ℝ) * log (1 + ((univ : Finset (Instruction p)).card : ℝ)) ≤
      7 * C * E ^ 2 * (1 + log (p : ℝ)) ^ 2 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hW : 1 ≤ 1 + log (p : ℝ) := by linarith [log_nonneg hp']
  have hE0 : 0 ≤ inverseEta x := zero_le_one.trans (zz06 hx)
  have hE' : 1 ≤ E := (zz06 hx).trans hE
  have hL' : (L : ℝ) ≤ C * E ^ 2 * (1 + log (p : ℝ)) := by
    refine hL.trans ?_
    gcongr
  have hbase : 1 ≤ C * E ^ 2 * (1 + log (p : ℝ)) ^ 2 := by
    calc
      1 = (1 : ℝ) * 1 ^ 2 * 1 ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  have hprod := mul_le_mul hL' (log_alphabet_le hp)
    (log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by positivity)
  nlinarith only [hprod, zz11, hbase]

variable {p : ℕ} {S V P : Type*}


theorem Stage.zz3z [DecidableEq V]
    (stage : Stage S (Instruction p) V P) {L : ℕ} {C E x : ℝ}
    (hp : 0 < p) (hC : 1 ≤ C) (hx : 0 ≤ x) (hE : inverseEta x ≤ E)
    (hL : (L : ℝ) ≤ C * (inverseEta x) ^ 2 * (1 + log (p : ℝ))) :
    logCard (stage.lawList univ L) ≤ 7 * C * E ^ 2 * (1 + log (p : ℝ)) ^ 2 :=
  (stage.logCard_lawList_le univ L).trans (zz2u hp hC hx hE hL)



theorem Stage.zz0j [DecidableEq P]
    (stage : Stage S (Instruction p) V P) {L R : ℕ} {C D E B x : ℝ}
    (hp : 0 < p) (hC : 1 ≤ C) (hD : 1 ≤ D) (hx : 0 ≤ x) (hE : inverseEta x ≤ E)
    (hB : 0 ≤ B) (hL : (L : ℝ) ≤ C * (inverseEta x) ^ 2 * (1 + log (p : ℝ)))
    (hR : (R : ℝ) ≤ D * E * (1 + B)) :
    logCard (stage.containerList univ L R) ≤
      8 * C * D * E ^ 3 * (1 + log (p : ℝ)) ^ 2 * (1 + B) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hW : 1 ≤ 1 + log (p : ℝ) := by linarith [log_nonneg hp']
  have hE' : 1 ≤ E := (zz06 hx).trans hE
  have hlog : 0 ≤ log (1 + ((univ : Finset (Instruction p)).card : ℝ)) :=
    log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hrun := zz2u hp hC hx hE hL
  have hbase' : 1 ≤ C * D * E ^ 3 * (1 + log (p : ℝ)) ^ 2 * (1 + B) := by
    have hB1 : 1 ≤ 1 + B := by linarith
    calc
      1 = (1 : ℝ) * 1 * 1 ^ 3 * 1 ^ 2 * 1 := by norm_num
      _ ≤ _ := by gcongr
  refine (stage.zz37 univ L R).trans ?_
  have hs := mul_le_mul hR hrun
    (add_nonneg (log_nonneg (by norm_num)) (mul_nonneg (Nat.cast_nonneg _) hlog))
    (by positivity)
  nlinarith only [hs, zz11, hbase']

theorem zz25 {x E B : ℝ} {R : ℕ} (hx : 1 ≤ x)
    (hE : inverseEta x ≤ E) (hB : log (2 * x ^ 2) ≤ B)
    (hR : R ≤ removalBudget x) :
    (R : ℝ) ≤ 3 * E * (1 + B) := by
  have hE' : 1 ≤ E := (zz06 (by linarith)).trans hE
  have hB' : 0 ≤ B := (zz09 hx).trans hB
  have hr : (R : ℝ) ≤ removalBudget x := by exact_mod_cast hR
  have hm := mul_le_mul hE hB (zz09 hx) (by positivity)
  nlinarith only [hr, hm, hE', mul_nonneg (by positivity : 0 ≤ E) hB',
    zz3u hx]


theorem zz0m {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (hsqrt : p < (k + 1) ^ 2) :
    log ((p : ℝ) / k) ≤ log (4 * (k : ℝ)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (p : ℝ) < ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hsqrt
  apply log_le_log (by positivity)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < k)).mpr
  calc
    (p : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := hs.le
    _ ≤ (2 * (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = _ := by ring

theorem inverseEta_log_sq {y : ℝ} (hy : 0 < y) :
    inverseEta (log y) ^ 2 = exp 2000 * y ^ (11 / 25 : ℝ) := by
  rw [inverseEta, ← exp_nat_mul, rpow_def_of_pos hy, ← exp_add]
  congr 1
  push_cast
  ring

theorem inverseEta_log_cube {y : ℝ} (hy : 0 < y) :
    inverseEta (log y) ^ 3 = exp 3000 * y ^ (33 / 50 : ℝ) := by
  rw [inverseEta, ← exp_nat_mul, rpow_def_of_pos hy, ← exp_add]
  congr 1
  push_cast
  ring

theorem zz4m {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log (2 * x ^ 2) ≤ log (2 * y ^ 2) := by
  apply log_le_log (by positivity)
  gcongr

theorem zz3x {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hupper : x ≤ log ((p : ℝ) / k)) :
    log (2 * x ^ 2) ≤ 1 + 2 * log (1 + log (p : ℝ)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : log ((p : ℝ) / k) ≤ log (p : ℝ) := by
    apply log_le_log (by positivity)
    exact div_le_self (by positivity) hk'
  rw [log_mul (by norm_num) (pow_ne_zero _ hx.ne'), log_pow]
  norm_num
  have hlx := log_le_log hx (show x ≤ 1 + log (p : ℝ) by linarith)
  linarith [zz11]


theorem Stage.logCard_laws_power [DecidableEq V]
    (stage : Stage S (Instruction p) V P) {k L : ℕ} {C x : ℝ}
    (hp : 0 < p) (hk : 0 < k) (hsqrt : p < (k + 1) ^ 2) (hC : 1 ≤ C)
    (hx : 5000 < x) (hupper : x ≤ log ((p : ℝ) / k))
    (hL : (L : ℝ) ≤ C * inverseEta x ^ 2 * (1 + log (p : ℝ))) :
    logCard (stage.lawList univ L) ≤
      7 * C * exp 2000 * (4 * (k : ℝ)) ^ (11 / 25 : ℝ) * (1 + log (p : ℝ)) ^ 2 := by
  have hE := zz2j (hupper.trans (zz0m hp hk hsqrt))
  have h := stage.zz3z hp hC (by linarith) hE hL
  rw [inverseEta_log_sq (by positivity : 0 < 4 * (k : ℝ))] at h
  convert h using 1
  ring



theorem Stage.zz36 [DecidableEq P]
    (stage : Stage S (Instruction p) V P) {k L R : ℕ} {C x : ℝ}
    (hp : 0 < p) (hk : 0 < k) (hsqrt : p < (k + 1) ^ 2) (hC : 1 ≤ C)
    (hx : 5000 < x) (hupper : x ≤ log ((p : ℝ) / k))
    (hL : (L : ℝ) ≤ C * inverseEta x ^ 2 * (1 + log (p : ℝ)))
    (hR : R ≤ removalBudget x) :
    logCard (stage.containerList univ L R) ≤
      48 * C * exp 3000 * (4 * (k : ℝ)) ^ (33 / 50 : ℝ) *
        (1 + log (p : ℝ)) ^ 2 * (1 + log (1 + log (p : ℝ))) := by
  have hE := zz2j (hupper.trans (zz0m hp hk hsqrt))
  have hB := zz3x hp hk (by linarith : 0 < x) hupper
  have hR' := zz25 (by linarith : 1 ≤ x) hE hB hR
  have h := stage.zz0j hp hC (by norm_num : (1 : ℝ) ≤ 3)
    (by linarith) hE ((zz09 (by linarith)).trans hB) hL hR'
  rw [inverseEta_log_cube (by positivity : 0 < 4 * (k : ℝ))] at h
  convert h using 1
  ring



theorem Stage.zz3m [DecidableEq P]
    (stage : Stage S (Instruction p) V P) {L R : ℕ} {C x : ℝ}
    (hp : 0 < p) (hC : 1 ≤ C) (hx : 5000 < x) (hstop : x ≤ 10000)
    (hL : (L : ℝ) ≤ C * inverseEta x ^ 2 * (1 + log (p : ℝ)))
    (hR : R ≤ removalBudget x) :
    logCard (stage.containerList univ L R) ≤
      24 * C * (inverseEta 10000) ^ 3 * (1 + log (2 * (10000 : ℝ) ^ 2)) *
        (1 + log (p : ℝ)) ^ 2 := by
  have hE := zz2j hstop
  have hB := zz4m (by linarith : 0 < x) hstop
  have hR' := zz25 (by linarith : 1 ≤ x) hE hB hR
  have h := stage.zz0j hp hC (by norm_num : (1 : ℝ) ≤ 3)
    (by linarith) hE (zz09 (by norm_num)) hL hR'
  convert h using 1
  ring


theorem zz4n {x : ℝ} (hx : 5000 ≤ x) :
    (10 : ℝ) ^ 24 * (removalBudget x : ℝ) < exp (x / 2) := by
  have hx0 : 0 < x := by linarith
  have hpow (n : ℕ) : log ((2 : ℝ) ^ n) ≤ n := by
    rw [log_pow]
    simpa using mul_le_mul_of_nonneg_left zz11 (Nat.cast_nonneg n)
  have hlog10 : log 10 ≤ 4 :=
    (log_le_log (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≤ 2 ^ (4 : ℕ))).trans
      (hpow 4)
  have hlog5000 : log 5000 ≤ 13 :=
    (log_le_log (by norm_num : (0 : ℝ) < 5000)
      (by norm_num : (5000 : ℝ) ≤ 2 ^ (13 : ℕ))).trans (hpow 13)
  have hlogK : log ((10 : ℝ) ^ 24) ≤ 96 := by
    rw [log_pow]
    norm_num
    linarith
  have hlogx : log x ≤ x / 100 := by
    have hquot := log_le_sub_one_of_pos
      (div_pos hx0 (by norm_num : (0 : ℝ) < 5000))
    rw [log_div hx0.ne' (by norm_num)] at hquot
    linarith
  have hn : 0 ≤ log (2 * x ^ 2) := zz09 (by linarith)
  have hQ : 0 < 5 + 2 * log (2 * x ^ 2) := by linarith
  have hlogQ : log (5 + 2 * log (2 * x ^ 2)) ≤ 7 + x / 25 := by
    apply (log_le_self hQ.le).trans
    rw [log_mul (by norm_num) (pow_ne_zero _ hx0.ne'), log_pow]
    norm_num
    linarith only [zz11, hlogx]
  have hE : 1 ≤ inverseEta x := zz06 hx0.le
  have hE0 : 0 < inverseEta x := zero_lt_one.trans_le hE
  have hK : 0 < (10 : ℝ) ^ 24 := by positivity
  have hbound : (10 : ℝ) ^ 24 * inverseEta x * (5 + 2 * log (2 * x ^ 2)) < exp (x / 2) := by
    apply (log_lt_iff_lt_exp (mul_pos (mul_pos hK hE0) hQ)).mp
    rw [log_mul (mul_pos hK hE0).ne' hQ.ne', log_mul hK.ne' hE0.ne', inverseEta, log_exp]
    calc
      log ((10 : ℝ) ^ 24) + (1000 + 11 / 50 * x) + log (5 + 2 * log (2 * x ^ 2)) ≤
          96 + (1000 + 11 / 50 * x) + (7 + x / 25) := by gcongr
      _ < x / 2 := by linarith only [hx]
  calc
    (10 : ℝ) ^ 24 * (removalBudget x : ℝ) <
        (10 : ℝ) ^ 24 * (3 + 2 * inverseEta x * log (2 * x ^ 2)) :=
      mul_lt_mul_of_pos_left (zz3u (by linarith)) hK
    _ ≤ (10 : ℝ) ^ 24 * (inverseEta x * (5 + 2 * log (2 * x ^ 2))) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hE]) hK.le
    _ = (10 : ℝ) ^ 24 * inverseEta x * (5 + 2 * log (2 * x ^ 2)) := by ring
    _ < exp (x / 2) := hbound


theorem Stage.zz3d [DecidableEq P]
    (stage : Stage S (Instruction p) V P) {k L R : ℕ} {x : ℝ}
    (hx : 5000 ≤ x) (hR : R ≤ removalBudget x)
    (hheavy : ∀ record ∈ words univ L, (stage.outputHeavy record).card ≤ 10 ^ 24 * k)
    {container : Finset P} (hmem : container ∈ stage.containerList univ L R) :
    (container.card : ℝ) ≤ exp (x / 2) * (k : ℝ) := by
  have hc := stage.zz33 univ L R _ hheavy hmem
  have hc' : (container.card : ℝ) ≤ (R : ℝ) * ((10 : ℝ) ^ 24 * (k : ℝ)) := by
    exact_mod_cast hc
  have hr : (R : ℝ) ≤ (removalBudget x : ℝ) := by exact_mod_cast hR
  have hs := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (10 : ℝ) ^ 24 by positivity)).trans
    (zz4n hx).le
  calc
    (container.card : ℝ) ≤ (R : ℝ) * ((10 : ℝ) ^ 24 * (k : ℝ)) := hc'
    _ = ((10 : ℝ) ^ 24 * (R : ℝ)) * (k : ℝ) := by ring
    _ ≤ exp (x / 2) * (k : ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)

end

end Green39.Transcripts

end TranscriptBounds



section FittingReplay




namespace Green39.Transcripts

open Finset

noncomputable section

variable {P : Type*} [Fintype P]

def IsLaw (m : P → ℝ) : Prop := (∀ a, 0 ≤ m a) ∧ ∑ a, m a = 1

def IsCappedLaw (cap : ℝ) (m : P → ℝ) : Prop := IsLaw m ∧ ∀ a, m a ≤ cap

def uniformState : P → ℝ := fun _ => (Fintype.card P : ℝ)⁻¹


def heavyAt (cap : ℝ) (m : P → ℝ) : Finset P := by
  classical
  exact univ.filter fun a => cap < m a

theorem mem_heavyAt {cap : ℝ} {m : P → ℝ} {a : P} :
    a ∈ heavyAt cap m ↔ cap < m a := by
  classical
  simp [heavyAt]

theorem heavyAt_card_le {B : ℕ} {m : P → ℝ} (hB : 0 < B) (hm : IsLaw m) :
    (heavyAt (B : ℝ)⁻¹ m).card ≤ B := by
  let J := heavyAt (B : ℝ)⁻¹ m
  have hB' : (0 : ℝ) < B := by positivity
  have hsum : (J.card : ℝ) * (B : ℝ)⁻¹ ≤ 1 := calc
    _ = ∑ _a ∈ J, (B : ℝ)⁻¹ := by simp [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ J, m a := sum_le_sum fun _ ha => (mem_heavyAt.mp ha).le
    _ ≤ ∑ a, m a := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => hm.1 a)
    _ = 1 := hm.2
  rw [← div_eq_mul_inv, div_le_iff₀ hB', one_mul] at hsum
  exact_mod_cast hsum


omit [Fintype P] in

def Stage.cappedLawList {S : Type*} {p : ℕ}
    (stage : Stage S (Instruction p) (P → ℝ) P) (cap : ℝ) (L : ℕ) : Finset (P → ℝ) := by
  classical
  exact (stage.lawList univ L).filter (IsCappedLaw cap)

theorem Stage.zz3f {S : Type*} {p : ℕ}
    (stage : Stage S (Instruction p) (P → ℝ) P) {cap : ℝ} {L : ℕ} {m : P → ℝ} :
    m ∈ stage.cappedLawList cap L ↔
      IsCappedLaw cap m ∧ ∃ record : List (Instruction p), record.length ≤ L ∧
        stage.outputLaw record = m := by
  classical
  simp only [Stage.cappedLawList, Stage.lawList, mem_filter, mem_image, mem_words,
    mem_univ, implies_true, and_true]
  exact and_comm

theorem Stage.zz38 {S : Type*} {p k L : ℕ}
    (stage : Stage S (Instruction p) (P → ℝ) P) {C x cap : ℝ}
    (hp : 0 < p) (hk : 0 < k) (hsqrt : p < (k + 1) ^ 2) (hC : 1 ≤ C)
    (hx : 5000 < x) (hupper : x ≤ Real.log ((p : ℝ) / k))
    (hL : (L : ℝ) ≤ C * inverseEta x ^ 2 * (1 + Real.log (p : ℝ))) :
    logCard (stage.cappedLawList cap L) ≤
      7 * C * Real.exp 2000 * (4 * (k : ℝ)) ^ (11 / 25 : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 := by
  classical
  exact (logCard_mono (filter_subset _ _)).trans
    (stage.logCard_laws_power hp hk hsqrt hC hx hupper hL)


end

end Green39.Transcripts

end FittingReplay



section FittingBridge



namespace Green39.Transcripts

open Finset

noncomputable section

variable {P σ : Type*} [Fintype P] [DecidableEq P] [Fintype σ]

def instructionEquiv {p : ℕ} (hσ : Fintype.card σ = 2 * p) :
    Fitting.Instruction σ ≃ Instruction p :=
  Fintype.equivOfCardEq (by
    rw [zz3v]
    simp only [Fitting.Instruction, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, hσ]
    omega)


def encodeFittingWord {p : ℕ} (hσ : Fintype.card σ = 2 * p)
    (word : List (Fitting.Instruction σ)) : List (Instruction p) :=
  word.reverse.map (instructionEquiv hσ)

theorem zz14 {p : ℕ} (hσ : Fintype.card σ = 2 * p)
    (word : List (Fitting.Instruction σ)) :
    (encodeFittingWord hσ word).length = word.length := by
  simp [encodeFittingWord]

def fittingStage {p : ℕ} (hσ : Fintype.card σ = 2 * p) (tests : σ → P → ℝ) (η cap : ℝ) :
    Stage (P → ℝ) (Instruction p) (P → ℝ) P where
  reset := uniformState
  step := fun m instruction =>
    Fitting.tilt m (Fitting.testAt tests cap m ((instructionEquiv hσ).symm instruction)) (η / 4)
  law := fun m => Fitting.clipped (Fitting.heavy cap m) m
  heavy := Fitting.heavy cap

theorem zz0h {p : ℕ} (hσ : Fintype.card σ = 2 * p)
    (tests : σ → P → ℝ) (η cap : ℝ) (word : List (Fitting.Instruction σ)) :
    (fittingStage hσ tests η cap).replay (encodeFittingWord hσ word) =
      Fitting.decode tests η cap word := by
  induction word with
  | nil => rfl
  | cons instruction word ih =>
    simp only [encodeFittingWord, List.reverse_cons, List.map_append, Stage.replay, List.foldl_append,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    change (fittingStage hσ tests η cap).step
      ((fittingStage hσ tests η cap).replay (encodeFittingWord hσ word))
        (instructionEquiv hσ instruction) = _
    rw [ih]
    simp [fittingStage, Fitting.decode]

theorem zz1m {p : ℕ} (hσ : Fintype.card σ = 2 * p)
    (tests : σ → P → ℝ) (η cap : ℝ) (records : List (List (Fitting.Instruction σ))) :
    (fittingStage hσ tests η cap).outputContainer (records.map (encodeFittingWord hσ)) =
      Fitting.recordedUnion tests η cap records := by
  induction records with
  | nil => rfl
  | cons word records ih =>
    simp only [List.map_cons, Stage.outputContainer, Stage.outputHeavy, zz0h,
      Fitting.recordedUnion, ih]
    rfl

theorem recordedUnion_mem {p L R : ℕ} (hσ : Fintype.card σ = 2 * p)
    (tests : σ → P → ℝ) (η cap : ℝ)
    (records : List (List (Fitting.Instruction σ))) (hR : records.length ≤ R)
    (hL : ∀ word ∈ records, word.length ≤ L) :
    Fitting.recordedUnion tests η cap records ∈
      (fittingStage hσ tests η cap).containerList univ L R := by
  rw [← zz1m hσ tests η cap records]
  apply Stage.outputContainer_mem
  · simpa using hR
  · intro word hw
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hw
    exact ⟨(zz14 hσ source).trans_le (hL source hsource),
      fun _ _ => mem_univ _⟩


theorem zz46 {p H : ℕ} [Nonempty P] (hH : 0 < H)
    (hσ : Fintype.card σ = 2 * p) (tests : σ → P → ℝ) (η : ℝ)
    (word : List (Instruction p)) :
    ((fittingStage hσ tests η (H : ℝ)⁻¹).outputHeavy word).card ≤ H := by
  let decodedWord := (word.map (instructionEquiv hσ).symm).reverse
  have hword : encodeFittingWord hσ decodedWord = word := by
    simp [encodeFittingWord, decodedWord, List.map_map, Function.comp_def]
  rw [← hword, Stage.outputHeavy, zz0h]
  let m := Fitting.decode tests η (H : ℝ)⁻¹ decodedWord
  change (Fitting.heavy (H : ℝ)⁻¹ m).card ≤ H
  have hheavy : Fitting.heavy (H : ℝ)⁻¹ m = heavyAt (H : ℝ)⁻¹ m := by
    ext a
    simp [Fitting.heavy, mem_heavyAt]
  rw [hheavy]
  obtain ⟨hpos, hsum⟩ := Fitting.decode_law tests η (H : ℝ)⁻¹ decodedWord
  exact heavyAt_card_le hH ⟨fun a => (hpos a).le, hsum⟩



end

end Green39.Transcripts

end FittingBridge



