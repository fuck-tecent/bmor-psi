import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part025

section
open Finset

open Filter
open scoped Classical BigOperators

variable {T : SqAnTower} {W A E : Type} [Fintype W] [DecidableEq W] [Fintype A]
    [Nonempty A] [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    {j m k : ℕ} {α D U C C' M loss γ ε F : ℝ} {p : SqRdSetup} {ρ : A → ℤ}

abbrev SqAnTower.Draw (T : SqAnTower) (A : Type) (α : ℝ) (j : ℕ) :=
  T.Sample A (SqMdQ α T.t) (SqMdB α T.t) j

theorem SqAnTower.test_at (T : SqAnTower) (hj : j < T.J) (v : A → E)
    (hs : T.TestScale α D U C C' k) (hk : 20000 ≤ k) (hF : 3*k ≤ 2*T.F) (hf : 1 ≤ F)
    (hc : SqTwRough T.cut m)
    (hv : SqMdSpread ρ m (T.t^k) γ)
    (hr : SqMdReady (SqMdQ α T.t) (SqMdB α T.t) (T.t^k) γ)
    (ha : (Fintype.card A:ℝ)*Real.log T.t ≤ C*T.t)
    (ha' : (T.t:ℝ) ≤ C'*Fintype.card A*Real.log T.t)
    (he : Module.finrank ℝ E ≤ Fintype.card A)
    (hn : (Fintype.card W:ℝ) ≤ D*(T.t:ℝ)^2) :
    SqAnProb (fun x : W → T.Draw A α j =>
      ¬ T.Test j m k (T.t^10000) α D U 4 F ρ v x) ≤ SqMdSampleErr T.t := by
  have ht := Nat.zero_lt_two.trans_le hs.time
  exact T.test_probability hj v ht hF (SqAnTower.Q_coprime hc hs.order _) hv hr
    (hs.size _ _ _ ha ha' he hn) (by
      rw [← pow_add,show (10000:ℕ)+10000 = 20000 by decide]
      exact pow_le_pow_right₀ (show 1 ≤ T.t from ht) hk) hf

def SqAnTower.Joint (T : SqAnTower) (p : SqRdSetup) (M loss D U F : ℝ) (m k : ℕ)
    (hj : j < T.J) (ρ : A → ℤ) (v : A → E) (x : W → T.Draw A p.α j) : Prop :=
  T.Round p M loss (Fintype.card A) (Fintype.card W) hj x ∧
  T.Test j m k (T.t^10000) p.α D U 4 F ρ v x

theorem SqAnTower.joint_at (T : SqAnTower) (hj : j < T.J) (v : A → E)
    (hp : T.RoundBound p M C C' loss ε D)
    (hs : T.TestScale p.α D U C C' k) (hk : 20000 ≤ k) (hF : 3*k ≤ 2*T.F) (hf : 1 ≤ F)
    (hc : SqTwRough T.cut m)
    (hv : SqMdSpread ρ m (T.t^k) γ)
    (hr : SqMdReady (SqMdQ p.α T.t) (SqMdB p.α T.t) (T.t^k) γ)
    (ha : (Fintype.card A:ℝ)*Real.log T.t ≤ C*T.t)
    (ha' : (T.t:ℝ) ≤ C'*Fintype.card A*Real.log T.t)
    (he : Module.finrank ℝ E ≤ Fintype.card A)
    (hn : (Fintype.card W:ℝ) ≤ D*(T.t:ℝ)^2) :
    SqAnProb (fun x : W → T.Draw A p.α j =>
      ¬ T.Joint p M loss D U F m k hj ρ v x) ≤ ε + SqMdSampleErr T.t := by
  have h₁ := hp _ _ ha ha' hn (A:=A) (W:=W) rfl rfl j hj
  have h₂ := T.test_at hj v hs hk hF hf hc hv hr ha ha' he hn
  exact (SqAnProb_and _ _).trans (add_le_add h₁ h₂)

end


section
open Finset

open Filter
open scoped Classical BigOperators

variable {T : SqAnTower} {p : SqRdSetup} {J H k : ℕ} {D U C C' M loss γ ε F : ℝ}



structure SqAnTower.Laws (T : SqAnTower) (p : SqRdSetup) (M C C' loss ε D U : ℝ) (k : ℕ) :
    Prop where
  stage : ∀ d N : ℕ, (d:ℝ)*Real.log T.t ≤ C*T.t →
    (T.t:ℝ) ≤ C'*d*Real.log T.t → (N:ℝ) ≤ D*(T.t:ℝ)^2 →
    SqRdStage p (SqRdAt p M T.t d N) T.t (SqMdB p.α T.t) (SqRdTrial p M T.t d N)
      (SqRdFlatLength T.t) (SqRdStepCost p.α T.t)
  round : T.RoundBound p M C C' loss (ε/2) D
  test : T.TestScale p.α D U C C' k
  error : SqMdSampleErr T.t ≤ ε/2
  room : 3*k ≤ 2*T.F
  cap : 20000 ≤ k
  jump : SqRdLadder p.α T.t T.V T.Q
  levels : SqAnIntegerLevels T.Q T.R T.V (SqRdStepCost p.α T.t)
  logFinal : Real.log (T.Q T.V) ≤ (T.t:ℝ)^(1-p.α/3000)

theorem SqAnTower.laws_eventually (h : SqRdRegime p M C C')
    (hcurve : SqRdCurve.{0,0} p.Λ p.u p.a) (hc : 0 < C')
    (hr : 2*C*(p.α/1000) ≤ 1/100000) (hD : 0 ≤ D) (U : ℝ)
    (hl : 0 < loss) (hu : loss ≤ 1/4) (hε : 0 < ε) (J : ℕ)
    (hk : 20000 ≤ k) (hF : 3*k ≤ 2*H) :
    ∀ᶠ t : ℕ in atTop, (SqAnTower.actual p.α t J H).Laws p M C C' loss ε D U k := by
  have ha := h.fixed.exponent
  have hα : p.α ≤ 1 := by linarith only [h.fixed.exponentUpper]
  filter_upwards [
    SqAnTower.round_probability h hcurve hc hl hu (half_pos hε) D J (by omega : 4 ≤ H),
    SqAnTower.test_scale ha hα h.fixed.dimension hr hD U C' (by omega : 5 ≤ k) J H,
    SqMdSampleErr_eventually 1, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/ε),
    sqMJumpEventually ha hα (show 0 < 2*(J:ℝ)+1 by positivity),
    SqRdLadder.power h.fixed.exponentUpper H,h.events hl hu (4*J),SqRd_envelope hc C D]
      with t hp hs he ht hh hv hev hen
  let T := SqAnTower.actual p.α t J H
  have ht' : 1 ≤ t := (by decide : 1 ≤ 2).trans hs.time
  have hj : SqRdLadder p.α t T.V T.Q :=
    SqAnTower.plan_ladder hh (by linarith [Nat.cast_nonneg (α:=ℝ) J]) J T.K H
  refine ⟨fun d N h₁ h₂ h₃ => (hev d N (hen d N h₁ h₂ h₃) h₂).test,hp,hs,he.trans ?_,hF,hk,hj,hv T.V T.Q hj,
    SqAnTower.actual_total hh ht' (by positivity) (by linarith) H⟩
  change 2/ε ≤ (t:ℝ) at ht
  rw [pow_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [(div_le_iff₀ hε).mp ht]

variable {W A E : Type} [Fintype W] [DecidableEq W] [Fintype A]
    [Nonempty A] [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    {j m : ℕ} {ρ : A → ℤ}

theorem SqAnTower.joint_probability (T : SqAnTower) (hj : j < T.J) (v : A → E)
    (hs : T.Laws p M C C' loss ε D U k) (hf : 1 ≤ F) (hc : SqTwRough T.cut m)
    (hv : SqMdSpread ρ m (T.t^k) γ)
    (hr : SqMdReady (SqMdQ p.α T.t) (SqMdB p.α T.t) (T.t^k) γ)
    (ha : (Fintype.card A:ℝ)*Real.log T.t ≤ C*T.t)
    (ha' : (T.t:ℝ) ≤ C'*Fintype.card A*Real.log T.t)
    (he : Module.finrank ℝ E ≤ Fintype.card A)
    (hn : (Fintype.card W:ℝ) ≤ D*(T.t:ℝ)^2) :
    SqAnProb (fun x : W → T.Draw A p.α j =>
      ¬ T.Joint p M loss D U F m k hj ρ v x) ≤ ε :=
  (T.joint_at hj v hs.round hs.test hs.cap hs.room hf hc hv hr ha ha' he hn).trans
    (by linarith only [hs.error])

end


section
open Finset

open scoped Classical BigOperators

variable {T : SqAnTower} {p : SqRdSetup} {k : ℕ} {D U C C' M loss γ ε η F : ℝ}

theorem SqAnLayer_union {J : Type} [Fintype J] [DecidableEq J]
    {Ω : J → Type} [∀ j, Fintype (Ω j)] [∀ j, Nonempty (Ω j)]
    (good : ∀ j, Ω j → Prop) (h : ∀ j, SqAnProb (fun x => ¬ good j x) ≤ ε) :
    SqAnProb (fun x : ∀ j, Ω j => ¬ ∀ j, good j (x j)) ≤ Fintype.card J * ε := by
  refine (SqAnProb_mono (fun _ hx => not_forall.mp hx)).trans
    (SqAnProb_union_le (fun j (x : ∀ l, Ω l) => ¬ good j (x j)) ?_)
  intro j
  rw [SqAnProb,SqAnCoordinate (Ω:=Ω) j (fun y => SqAnInd (¬good j y))]
  exact h j

variable {W A E : Type} [Fintype W] [DecidableEq W] [Fintype A]
    [Nonempty A] [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    {j m : ℕ} {ρ : A → ℤ}



theorem SqAnTower.joint_exists (T : SqAnTower) (hj : j < T.J) (v : A → E)
    (hs : T.Laws p M C C' loss ε D U k) (hf : 1 ≤ F) (hc : SqTwRough T.cut m)
    (hv : SqMdSpread ρ m (T.t^k) γ)
    (hr : SqMdReady (SqMdQ p.α T.t) (SqMdB p.α T.t) (T.t^k) γ)
    (ha : (Fintype.card A:ℝ)*Real.log T.t ≤ C*T.t)
    (ha' : (T.t:ℝ) ≤ C'*Fintype.card A*Real.log T.t)
    (he : Module.finrank ℝ E ≤ Fintype.card A)
    (hn : (Fintype.card W:ℝ) ≤ D*(T.t:ℝ)^2)
    {good : (W → T.Draw A p.α j) → Prop}
    (hu : SqAnProb (fun x => ¬good x) ≤ η) (hε : ε + η < 1) :
    ∃ x, T.Joint p M loss D U F m k hj ρ v x ∧ good x := by
  let : Nonempty (T.Draw A p.α j) :=
    T.nonempty A _ j (Nat.zero_lt_two.trans_le hr.digits)
  have hp := T.joint_probability hj v hs hf hc hv hr ha ha' he hn
  have hh := (SqAnProb_and (T.Joint p M loss D U F m k hj ρ v) good).trans (add_le_add hp hu)
  obtain ⟨x,hx⟩ := SqAnProb_bad (hh.trans_lt hε)
  exact ⟨x,not_not.mp hx⟩

end




section
open Finset
open scoped BigOperators Classical

section

variable {W Ω E : Type*} [AddCommGroup E] [Module ℝ E] {V : Ω → E}
  {X : W → Ω} {S I : Finset W} {M : Ω → Prop} {r : ℝ} {p h : ℕ}

lemma SqMdFrequent_delete (hf : SqMdFrequent M X S) (D : Finset W)
    (hd : (D.card:ℝ) ≤ S.card/100) :
    ∃ I ⊆ S, Disjoint I D ∧ (∀ i ∈ I, M (X i)) ∧ 6*(S.card:ℝ)/100 ≤ I.card := by
  let T := S.filter fun i => M (X i)
  have hc : T.card ≤ (T \ D).card + D.card :=
    (card_le_card (show T ⊆ T \ D ∪ D from fun i hi => by
      by_cases h : i ∈ D
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))).trans (card_union_le _ _)
  have hc' : (T.card:ℝ) ≤ (T \ D).card + (D.card:ℝ) := by exact_mod_cast hc
  change 7*(S.card:ℝ)/100 ≤ T.card at hf
  exact ⟨T \ D,sdiff_subset.trans (filter_subset _ _),sdiff_disjoint,
    fun _ hi => (mem_filter.mp (mem_sdiff.mp hi).1).2,by linarith⟩

lemma SqMdRareSlabs_distance (hs : SqMdRareSlabs M V r X S) (hi : I ⊆ S)
    (hm : ∀ i ∈ I, M (X i)) (hc : 6*(S.card:ℝ)/100 ≤ I.card) (hr : 0 ≤ r)
    (f : E →ₗ[ℝ] ℝ) :
    (S.card:ℝ)/20 * r ≤ ∑ i ∈ I, |1 - f (V (X i))| := by
  let P (i : W) := |1 - f (V (X i))| ≤ r
  let T := I.filter fun i => ¬ P i
  have hh : ((I.filter P).card:ℝ) ≤ S.card/100 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hs f)
    intro i h
    obtain ⟨hI,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi hI,hm i hI,hp⟩
  have he : ((I.filter P).card:ℝ) + T.card = I.card := by
    exact_mod_cast (show (I.filter P).card + T.card = I.card from
      card_filter_add_card_filter_not _)
  have hl : (S.card:ℝ)/20 ≤ T.card := by linarith
  calc
    _ ≤ (T.card:ℝ)*r := mul_le_mul_of_nonneg_right hl hr
    _ = ∑ _i ∈ T, r := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, |1 - f (V (X i))| :=
      sum_le_sum fun _ h => le_of_not_ge (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)


theorem SqMdRareSlabs_grade {A m : ℝ} (hs : SqMdRareSlabs M V (A*p/m) X S)
    (hi : I ⊆ S) (hM : ∀ i ∈ I, M (X i)) (hc : 6*(S.card:ℝ)/100 ≤ I.card)
    (ha : 100 ≤ A) (hm : 0 < m) (hh : 0 < h) (hw : 99*m/100 ≤ h*S.card)
    (f : E →ₗ[ℝ] ℝ) :
    4*(p:ℝ)/h ≤ ∑ i ∈ I, |1 - f (V (X i))| := by
  have ha' : 0 < A := by linarith
  refine le_trans ?_ (SqMdRareSlabs_distance hs hi hM hc (by positivity) f)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hm]
  have h₁ := mul_le_mul_of_nonneg_right hw (show 0 ≤ A*p by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ m*p by positivity)
  linarith [show 0 ≤ m*p by positivity]

end
end




section
open Finset
open scoped BigOperators Classical

variable {B H M j l p k P o d : ℕ}

lemma sqMSteps_gap (hB : 0 < B) (hp : 0 < p) (h : p ≤ H)
    (hg : p ≤ B*(l-j)) : p ∣ sqMSteps B H l / sqMSteps B H j := by
  obtain ⟨i,hi,hu,hd⟩ := sqMJump_hits hB hp h j
  have he : (p-1)/B < l-j := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [mul_comm];omega)
  unfold sqMPeriod at hu
  exact dvd_trans hd (sqMSteps_interval B H hi (by omega))

lemma sqMSteps_normalize (B H : ℕ) {i : ℕ} (hi : i ≤ j) (hj : j ≤ l) :
    sqMSteps B H l / sqMSteps B H i =
      (sqMSteps B H j / sqMSteps B H i) * (sqMSteps B H l / sqMSteps B H j) := by
  apply Nat.eq_of_mul_eq_mul_left (sqMSteps_pos B H i)
  rw [Nat.mul_div_cancel' (sqMSteps_dvd B H (hi.trans hj)),←mul_assoc,
      Nat.mul_div_cancel' (sqMSteps_dvd B H hi),Nat.mul_div_cancel' (sqMSteps_dvd B H hj)]

lemma sqMSteps_normalizedJump (B H : ℕ) {i : ℕ} (hi : i ≤ j) (hj : j < l) :
    sqMJump B H j ∣ (sqMSteps B H l / sqMSteps B H i) / (sqMSteps B H j / sqMSteps B H i) := by
  have hh := Nat.div_pos (Nat.le_of_dvd (sqMSteps_pos B H j) (sqMSteps_dvd B H hi))
    (sqMSteps_pos B H i)
  rw [sqMSteps_normalize B H hi hj.le,Nat.mul_div_cancel_left _ hh]
  exact sqMSteps_jump B H hj

lemma sqMSteps_isolate (hj : j < l) (hP : 0 < P) (hB : P ≤ B^2)
    (ho : o ∣ SqCgOrder P (sqMSteps B H l / sqMSteps B H j)) (ho' : 1 < o) :
    Nat.Prime o ∧ B < o ∧ o ∣ P ∧ P/o ≤ B ∧
      ∀ n : ℕ, j < n → P/o ∣ sqMSteps B H n / sqMSteps B H j := by
  obtain ⟨hp,h,hdiv,hc,_⟩ := sqMJump_isolate hP hB (sqMSteps_jump B H hj) ho ho'
  refine ⟨hp,h,hdiv,hc,fun n hn => dvd_trans ?_ (sqMSteps_jump B H hn)⟩
  have hpos := Nat.div_pos (Nat.le_of_dvd hP hdiv) hp.pos
  simpa only [pow_one] using sqMJump_power hpos hc (k:=1) (by rw [pow_one]; nlinarith) H j

lemma sqMJumpBase_size {α : ℝ} (hα : α ≤ 1) {R : ℕ} (hR : 0 < R) :
    R^1006 ≤ (sqMJumpBase α (R^1000))^2 := by
  have hr : 1 ≤ R^1000 := Nat.one_le_of_lt (by positivity)
  have he := sqMJumpBase_square hα hr
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)] at he
  have hv : (R:ℝ)^(1006:ℕ) ≤ (R:ℝ)^(((1000:ℕ):ℝ)*(17/10)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (by norm_num)
  exact_mod_cast hv.trans he
end




section
open Finset
open scoped BigOperators Classical

section

variable {W : Type} {J Ω E : Type*} [Fintype W] [Fintype J] [DecidableEq J]
  [AddCommGroup E] [Module ℝ E] {R i y p C : ℕ} {D m A F α K : ℝ}
  {T : Finset W} {level : Ω → J} {a : J → ℕ} {L : J → Ω → ℤ}
  {s : W → Ω} {Y : J → W → ℕ} {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle}
  {d : J → J → ℕ} {j₀ : J} {G : Finset UnitAddCircle} {V : Ω → E}

omit [Fintype W] [Fintype J] [DecidableEq J] in
lemma SqMdRareSlabs_dvd {Z : Finset J} {q : ℕ} {r : ℝ}
    (h : SqMdRareSlabs (SqMdMask level L d j₀ Z p y) V r s T) (hp : p ∣ q) :
    SqMdRareSlabs (SqMdMask level L d j₀ Z q y) V r s T := by
  intro f
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h f)
  intro k hk
  obtain ⟨hk,⟨⟨hz,he⟩,hr⟩⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hk,⟨hz,(Int.natCast_dvd_natCast.mpr hp).trans he⟩,hr⟩

noncomputable def SqMdRatio (α : ℝ) (t : ℕ) (a : J → ℕ) (j k : J) :=
  SqMdStepsRatio (sqMJumpBase α t) (sqMJumpTop α t) (a j) (a k)

def SqMdWeightsNeeded (α F : ℝ) (t p : ℕ) (m : ℝ) : Prop :=
  p ≤ sqMJumpTop α t ∨ (0 ≤ F ∧ F*t ≤ m)

variable (h : SqMdChosen P g ζ R i level a s T L d Y j₀ G y)
  (hp : SqMdIsolated G.card y p (sqMJumpBase α (R^1000)) (sqMJumpTop α (R^1000)) (a j₀))
  (hb : SqMdRetained level L d V C (SqMdB α (R^1000)) A m
    (SqMdPoolCap (α/1000) (D*(4+1)) (R^1000)) s T)
  (hr : 0 < R) (hc : R^1006 ≤ C)
  (hn : (Fintype.card W:ℝ) ≤ D*((R^1000:ℕ):ℝ)^2)
  (hm : ((R^1000:ℕ):ℝ) ≤ m)

include h hp hb hr hc hn hm

theorem SqMdChosen_far : (p:ℝ) < 100*D*((R^1000:ℕ):ℝ) := by
  have : Nonempty J := ⟨j₀⟩
  have hG := h.actual.cap.trans hc
  have hpc := (Nat.le_of_dvd (SqCgPos h.actual.group) hp.modulus).trans hG
  exact SqMdRetained_far hb (SqMdFrequent_dvd h.frequent hp.modulus) hp.prime
    hp.residue hpc (h.actual.residue.le.trans hG) (Nat.cast_pos.mpr (pow_pos hr _)) hm hn

theorem SqMdChosen_slabs (hcost : SqMdPrices (R^1000) α D A 4 K)
    (hl : R^100 ≤ 2*Fintype.card J)
    (ha : Function.Injective a)
    (hstep : ∀ j, a j₀ ≤ a j → d j₀ j = SqMdRatio α (R^1000) a j₀ j)
    (hα : 0 < α) (hd : 0 ≤ D) (hA : 0 < A)
    (hF : 10^10*D*A ≤ F^2) (hw : SqMdWeightsNeeded α F (R^1000) p m) :
    (p:ℝ) < m / (100*A) ∧ SqMdRareSlabs
      (SqMdMask level L d j₀ (SqMdLater T (level ∘ s) a i R) G.card y) V (A*p/m) s T := by
  have : Nonempty J := ⟨j₀⟩
  have hG := h.actual.cap.trans hc
  have hpc := (Nat.le_of_dvd (SqCgPos h.actual.group) hp.modulus).trans hG
  have h' := SqMdRetained_windows (F:=F) hb (SqMdFrequent_dvd h.frequent hp.modulus)
    hcost hp.prime hp.residue hpc (h.actual.residue.le.trans hG)
    hα hd hA (by norm_num) hn hm
  suffices hh : (p:ℝ) < m / (100*A) ∧ SqMdRareSlabs
      (SqMdMask level L d j₀ (SqMdLater T (level ∘ s) a i R) p y) V (A*p/m) s T from
    ⟨hh.1,SqMdRareSlabs_dvd hh.2 hp.modulus⟩
  apply h'
  by_cases htop : p ≤ sqMJumpTop α (R^1000)
  · exact Or.inl ⟨(Nat.cast_le.mpr htop).trans (Nat.floor_le (by positivity)),
      SqMdChosen_span h hr hp.modulus hp.residue ha (Nat.le_ceil _) hl hp.large.le htop hstep⟩
  obtain ⟨hF',hm'⟩ := Or.resolve_left hw htop
  exact Or.inr ⟨le_of_not_ge (fun hh => htop (Nat.le_floor hh)),hF',hm',hF⟩

end
end





section
open Finset
open scoped BigOperators Classical

section

variable {W : Type} {J Ω E : Type*} [Fintype W] [Fintype J] [DecidableEq J]
  [AddCommGroup E] [Module ℝ E] {R i y p C h : ℕ} {D m A F α K : ℝ}
  {T : Finset W} {level : Ω → J} {a : J → ℕ} {L : J → Ω → ℤ}
  {s : W → Ω} {Y : J → W → ℕ} {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle}
  {d : J → J → ℕ} {j₀ : J} {G : Finset UnitAddCircle} {V : Ω → E}

def SqMdWeighted (M : Ω → Prop) (s : W → Ω) (T : Finset W)
    (V : Ω → E) (p h : ℕ) : Prop :=
  ∀ D : Finset W, (D.card:ℝ) ≤ T.card/100 →
    ∃ I ⊆ T, Disjoint I D ∧ (∀ k ∈ I, M (s k)) ∧ 6*(T.card:ℝ)/100 ≤ I.card ∧
      ∀ f : E →ₗ[ℝ] ℝ, 4*(p:ℝ)/h ≤ ∑ k ∈ I, |1 - f (V (s k))|

omit [Fintype W] in
lemma SqMdWeighted_of_slabs {M : Ω → Prop} (hf : SqMdFrequent M s T)
    (hs : SqMdRareSlabs M V (A*p/m) s T)
    (ha : 100 ≤ A) (hm : 0 < m) (hh : 0 < h) (hw : 99*m/100 ≤ h*T.card) :
    SqMdWeighted M s T V p h := by
  intro D hd
  obtain ⟨I,hi,hd',hM,hc⟩ := SqMdFrequent_delete hf D hd
  exact ⟨I,hi,hd',hM,hc,SqMdRareSlabs_grade hs hi hM hc ha hm hh hw⟩

structure SqMdCases (α D A F : ℝ) (R i : ℕ) (level : Ω → J)
    (a : J → ℕ) (s : W → Ω) (T : Finset W) (L : J → Ω → ℤ) (d : J → J → ℕ)
    (j₀ : J) (G : Finset UnitAddCircle) (y : ℕ) (V : Ω → E) (m : ℝ) (h p : ℕ) : Prop where
  isolate : SqMdIsolated G.card y p (sqMJumpBase α (R^1000)) (sqMJumpTop α (R^1000)) (a j₀)
  lower : R^915 < p
  upper : (p:ℝ) < 100*D*((R^1000:ℕ):ℝ)
  cases : (sqMJumpTop α (R^1000) < p ∧ m < F*((R^1000:ℕ):ℝ)) ∨
    ((p:ℝ) < m / (100*A) ∧ SqMdWeighted
      (SqMdMask level L d j₀ (SqMdLater T (level ∘ s) a i R) G.card y) s T V p h)

theorem SqMdCases_of_chosen
    (hx : SqMdChosen P g ζ R i level a s T L d Y j₀ G y)
    (hb : SqMdRetained level L d V C (SqMdB α (R^1000)) A m
      (SqMdPoolCap (α/1000) (D*(4+1)) (R^1000)) s T)
    (hcost : SqMdPrices (R^1000) α D A 4 K)
    (hr : 0 < R) (hc : R^1006 ≤ C)
    (hn : (Fintype.card W:ℝ) ≤ D*((R^1000:ℕ):ℝ)^2) (hm : ((R^1000:ℕ):ℝ) ≤ m)
    (hl : R^100 ≤ 2*Fintype.card J) (hD : 200*D ≤ R)
    (ha : Function.Injective a)
    (hstep : ∀ j, a j₀ ≤ a j → d j₀ j = SqMdRatio α (R^1000) a j₀ j)
    (hα : 0 < α) (hα' : α ≤ 1) (hd : 0 ≤ D) (hA : 100 ≤ A)
    (hF : 10^10*D*A ≤ F^2) (hF' : 0 ≤ F) (hh : 0 < h) (hw : 99*m/100 ≤ h*T.card) :
    SqMdCases α D A F R i level a s T L d j₀ G y V m h (SqCgOrder G.card y) := by
  have hp := SqMdChosen_isolate (B:=sqMJumpBase α (R^1000)) (H:=sqMJumpTop α (R^1000))
    hx hb hr hc hn hm hl hD ha hα' (Nat.le_ceil _) hstep
  refine ⟨hp,hx.actual.order,SqMdChosen_far hx hp hb hr hc hn hm,?_⟩
  by_cases hg : SqMdWeightsNeeded α F (R^1000) (SqCgOrder G.card y) m
  · have hm' : 0 < m := (Nat.cast_pos.mpr (pow_pos hr _)).trans_le hm
    obtain ⟨hs,hu⟩ := SqMdChosen_slabs hx hp hb hr hc hn hm hcost hl ha hstep hα hd
      (by linarith) hF hg
    exact Or.inr ⟨hs,SqMdWeighted_of_slabs hx.frequent hu hA hm' hh hw⟩
  exact Or.inl ⟨lt_of_not_ge (fun he => hg (Or.inl he)),
    lt_of_not_ge (fun he => hg (Or.inr ⟨hF',he⟩))⟩

end
end




section
open Filter Finset

section

variable {α D A H : ℝ} {R C h : ℕ}

lemma SqMdDenominator_budget (hr : 0 < R) (hc : 20000 ≤ C) :
    R^1006 ≤ (R^1000)^C ∧ (R^1000)^10000 * (R^1000)^10000 ≤ (R^1000)^C := by
  constructor
  · rw [← pow_mul]
    exact pow_le_pow_right₀ (show 1 ≤ R from hr) (by omega)
  · rw [← pow_add,show (10000:ℕ)+10000 = 20000 by decide]
    exact pow_le_pow_right₀ (one_le_pow₀ (show 1 ≤ R from hr)) hc

structure SqMdDecisionScale (α D A H : ℝ) (R h C : ℕ) : Prop where
  level : SqMdReserve R D H (1/(50*(h:ℝ)))
  prices : SqMdPrices (R^1000) α D A 4 1
  distinct : 200*D ≤ R
  cap : R^1006 ≤ (R^1000)^C
  moduli : (R^1000)^10000 * (R^1000)^10000 ≤ (R^1000)^C
  slots : SqMdQ α (R^1000) ≤ R
  digit : SqMdB α (R^1000) ≤ R

theorem SqMdDecisionScale_eventually (ha : 0 < α) (ha' : α ≤ 1/1000)
    (hd : 0 ≤ D) (A : ℝ) (hH : 0 ≤ H) (hh : 0 < h) (hc : 20000 ≤ C) :
    ∀ᶠ R : ℕ in atTop, SqMdDecisionScale α D A H R h C := by
  have ht : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [SqMdReserve_eventually hd hH (show 0 < 1/(50*(h:ℝ)) by positivity),
    ht.eventually (SqMdPrices_eventually ha D A 4 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (200*D),
    SqMdThousand_draws ha ha', eventually_gt_atTop (0:ℕ)] with R hg hp hr hq hR
  obtain ⟨hb,hb'⟩ := SqMdDenominator_budget hR hc
  exact ⟨hg,hp,hr,hb,hb',hq.1,hq.2⟩

lemma SqMdDecisionScale_pos (h₁ : SqMdDecisionScale α D A H R h C) : 0 < R :=
  lt_of_lt_of_le (by decide : 0 < 1100) h₁.level.grade.large

end

section

variable {W : Type} {J Ω E : Type*} [Fintype W] [DecidableEq W] [Fintype J]
  [AddCommGroup E] [Module ℝ E] {R C h : ℕ} {D A F α ε : ℝ}
  {T T₀ T₁ : Finset W} {level : Ω → J} {L : J → Ω → ℤ}
  {s : W → Ω} {d : J → J → ℕ} {V : Ω → E} {masks : Finset (Finset W)}
  {J' : Type*} {hit : J → J' → Ω → Prop} {q D₀ : ℕ}

theorem SqMdOutcome_retained
    (ho : SqMdOutcome level L d V hit (R^1000) q (SqMdB α (R^1000)) C D₀ α D A 4 F s)
    (ht : (T₀.card:ℝ) = ((R^1000:ℕ):ℝ) ∨ (T₀.card:ℝ) = F*((R^1000:ℕ):ℝ))
    (hb : SqAmBalanced T₀ T₁ masks h ε) (hs : T ⊆ T₁) (ht' : T₁ ⊆ T₀)
    (hm : SqMdMasks level L d V ((R^1000)^C) s T₀ ⊆ masks)
    (he : ε ≤ 1/1000) (hh : 0 < h) (hn : T₀.Nonempty)
    (hw : 99*(T₀.card:ℝ)/100 ≤ h*T.card) :
    SqMdRetained level L d V ((R^1000)^C) (SqMdB α (R^1000)) A T₀.card
      (SqMdPoolCap (α/1000) (D*(4+1)) (R^1000)) s T :=
  SqMdClassTests_retained (ho.2 _ ht) hb hs ht' hm he hh hn hw

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {W : Type} {J Ω E I A : Type*} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
  [Fintype I] [AddCommGroup E] [Module ℝ E] {R C h i y : ℕ} {D A₀ H F α : ℝ}
  {T T₀ : Finset W} {level : Ω → J} {a : J → ℕ} {L : J → Ω → ℤ}
  {s : W → Ω} {V : Ω → E} {w : Ω → I → SqMdDraw A (SqMdB α (R^1000))}
  {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle} {Y : J → W → ℕ}
  {j₀ : J} {G : Finset UnitAddCircle}

structure SqMdList (α D A₀ H F : ℝ) (R h C : ℕ) (level : Ω → J) (a : J → ℕ)
    (s : W → Ω) (T₀ T : Finset W) (L : J → Ω → ℤ) (V : Ω → E)
    (w : Ω → I → SqMdDraw A (SqMdB α (R^1000))) : Prop where
  scale : SqMdDecisionScale α D A₀ H R h C
  positive : 0 < α
  exponent : α ≤ 1
  width : 100 ≤ A₀
  factor : 1 ≤ F
  cost : 10^10*D*A₀ ≤ F^2
  rank : Function.Injective a
  levels : R^100 ≤ 2*Fintype.card J
  upper : (Fintype.card J:ℝ) ≤ H*((R^1000:ℕ):ℝ)^(1/10:ℝ)
  count : (Fintype.card W:ℝ) ≤ D*((R^1000:ℕ):ℝ)^2
  slots : Fintype.card I = SqMdQ α (R^1000)
  size : (T₀.card:ℝ) = ((R^1000:ℕ):ℝ) ∨ (T₀.card:ℝ) = F*((R^1000:ℕ):ℝ)
  amp : 0 < h
  retained : 99*(T₀.card:ℝ)/100 ≤ h*T.card
  balance : ∃ T₁ masks ε, SqAmBalanced T₀ T₁ masks h ε ∧ T ⊆ T₁ ∧ T₁ ⊆ T₀ ∧
    SqMdMasks level L (SqMdRatio α (R^1000) a) V ((R^1000)^C) s T₀ ⊆ masks ∧ ε ≤ 1/1000
  empirical : SqMdOutcome level L (SqMdRatio α (R^1000) a) V (fun _ v x => SqMdHit v (w x))
    (R^1000) (Fintype.card I) (SqMdB α (R^1000)) C ((R^1000)^10000) α D A₀ 4 F s

variable (b : SqMdList α D A₀ H F R h C level a s T₀ T L V w)
include b

omit [DecidableEq J] in
lemma SqMdList_size : R^1000 ≤ T₀.card := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rcases b.size with h | h
  · exact h.ge
  · exact (le_mul_of_one_le_left (Nat.cast_nonneg _) b.factor).trans h.ge

omit [DecidableEq J] in
lemma SqMdList_retained :
    SqMdRetained level L (SqMdRatio α (R^1000) a) V ((R^1000)^C) (SqMdB α (R^1000)) A₀
      T₀.card (SqMdPoolCap (α/1000) (D*(4+1)) (R^1000)) s T := by
  obtain ⟨_,_,_,hb,ht,ht',hm,he⟩ := b.balance
  have hn := card_pos.mp ((pow_pos (SqMdDecisionScale_pos b.scale) _).trans_le (SqMdList_size b))
  exact SqMdOutcome_retained b.empirical b.size hb ht ht' hm he b.amp hn b.retained

theorem SqMdList_decide
    (hx : SqMdChosen P g ζ R i level a s T L (SqMdRatio α (R^1000) a) Y j₀ G y) :
    SqMdCases α D A₀ F R i level a s T L (SqMdRatio α (R^1000) a)
      j₀ G y V T₀.card h (SqCgOrder G.card y) :=
  SqMdCases_of_chosen hx (SqMdList_retained b) b.scale.prices
    (SqMdDecisionScale_pos b.scale) b.scale.cap b.count (Nat.cast_le.mpr (SqMdList_size b))
    b.levels b.scale.distinct b.rank (fun _ _ => rfl) b.positive b.exponent
    b.scale.level.grade.nonneg b.width b.cost (zero_le_one.trans b.factor) b.amp b.retained

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {W Ω X : Type} [AddCommGroup X] {J I A : Type*}
  [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
  {R i B u K : ℕ} {D H c r δ E : ℝ} {T : Finset W} {level : Ω → J} {a : J → ℕ}
  {L : J → Ω → ℤ} {s : W → Ω} {Y : J → W → ℕ} {w : Ω → I → SqMdDraw A B}
  {P : SqTrLaw} {g : P.ι → UnitAddCircle} {ψ : P.ι → A → ℝ}
  {d : J → J → ℕ} {d₀ : J → ℕ} {b : P.ι → X →+ UnitAddCircle} {M : X →+ ℤ}
  {f : P.ι → Ω → UnitAddCircle} {φ : P.ι → Ω → ℝ} {row : Ω → X}

theorem SqMdLastClass
    (hc : SqMdReserve R D H c)
    (hg : SqMdGrade P g ψ (R^1000) (Fintype.card I) B (R^998))
    (hlevels : (Fintype.card J:ℝ) ≤ H*((R^1000:ℕ):ℝ)^(1/10:ℝ))
    (ht : 40*c*((R^1000:ℕ):ℝ) ≤ T.card)
    (hu : 0 < u) (hsize : 1000*u ≤ T.card) (hcut : sqMCumul T (a ∘ (level ∘ s)) i ≤ 801*u)
    (hresult : sqMResult P b M R K r)
    (hf : sqMDisplay P g b f φ row (a ∘ level) i)
    (hl : SqMdAllLarge level L (fun _ v x => SqMdHit v (w x))
      (R^1000) (Fintype.card I) ((R^1000)^10000) D s)
    (hd : ∀ j, d j j = 1)
    (hstep : ∀ j k, i < a j → a j ≤ a k → d₀ k = d₀ j*d j k)
    (hy : ∀ k ∈ T, i < a (level (s k)) → L (level (s k)) (s k) = (Y (level (s k)) k:ℤ))
    (hm : ∀ k ∈ T, i < a (level (s k)) →
      M (row (s k)) = (d₀ (level (s k)):ℤ)*L (level (s k)) (s k))
    (hφ : ∀ x ∈ P.good, ∀ k ∈ T, i < a (level (s k)) →
      φ x (s k) = SqMdEval (ψ x) (w (s k)))
    (hsmall : ∀ k ∈ T, i < a (level (s k)) →
      |(M (row (s k)):ℝ)| * (sqMMaxError R K * r) ≤ δ)
    (he : ∀ x ∈ P.good, (∑ k ∈ T, ‖f x (s k)‖) ≤ E)
    (hδ : 0 ≤ δ) (hbudget : E+T.card*δ ≤ (R:ℝ)^10) :
    ∃ p z η j₀ G y, SqMdReadout P b M R K r p z η ∧
      SqMdChosen P g (fun x => d₀ j₀ • z x) R i level a s T L d Y j₀ G y := by
  obtain ⟨p,z,η,hread⟩ := SqMdReadout_exists hresult
  obtain ⟨j₀,h₀,hmin⟩ := SqMdFirst hcut hsize hu (SqMdReserve_loss hc hlevels ht)
  let S := SqMdKeep T (level ∘ s) a i R
  have hs : S ⊆ T := filter_subset _ _
  have hlate (k : W) (hk : k ∈ S) : i < a (level (s k)) :=
    (SqMdLater_mem.mp (mem_filter.mp hk).2).1
  have hY (k : W) (hk : k ∈ S) :
      M (row (s k)) = ((d₀ j₀*d j₀ (level (s k))*Y (level (s k)) k:ℕ):ℤ) := by
    have hc' := hstep j₀ (level (s k)) (SqMdLater_mem.mp h₀).1 (hmin _ (mem_filter.mp hk).2)
    rw [hm k (hs hk) (hlate k hk), hy k (hs hk) (hlate k hk),hc']
    push_cast
    rfl
  have hnorm (x : P.ι) (hx : x ∈ P.good) : (∑ k ∈ S, ‖f x (s k)‖) ≤ E :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans (he x hx)
  have he' : E+S.card*δ ≤ SqMdAnglePrice (R^1000) := by
    rw [SqMdThousand_angle]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card hs)) hδ)).trans hbudget
  have happ := SqMdReading_phase (d₀:=d₀ j₀) (d:=d j₀) (level:=level ∘ s) (Y:=Y)
    (w:=w ∘ s) hread hf (fun k hk => (hlate k hk).le) hY
    (fun x hx k hk => hφ x hx k (hs hk) (hlate k hk))
    (fun k hk => hsmall k (hs hk) (hlate k hk)) hnorm he'
  have hy' : ∀ j ∈ SqMdLater T (level ∘ s) a i R, ∀ k ∈ SqMdFiber T (level ∘ s) j,
      L j (s k) = (Y j k:ℤ) := by
    intro j hj k hk
    obtain ⟨hkt,hj'⟩ := mem_filter.mp hk
    subst j
    exact hy k hkt (SqMdLater_mem.mp hj).1
  obtain ⟨G,y,h⟩ := SqMdChosen_exists (ζ:=fun x => d₀ j₀ • z x) hc hg hlevels ht hsize hcut
    h₀ hmin (hd j₀) hread.pos hread.cap (SqCgDenoms_dilate hread.den (d₀ j₀)) hl hy' happ
  exact ⟨p,z,η,j₀,G,y,hread,h⟩

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {W Ω X : Type} [AddCommGroup X] {J I A E : Type*}
  [Fintype W] [DecidableEq W] [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
  [AddCommGroup E] [Module ℝ E]
  {R i h C u K : ℕ} {D A₀ H F α r δ e : ℝ} {T T₀ : Finset W} {level : Ω → J} {a : J → ℕ}
  {L : J → Ω → ℤ} {s : W → Ω} {Y : J → W → ℕ} {V : Ω → E}
  {w : Ω → I → SqMdDraw A (SqMdB α (R^1000))}
  {P : SqTrLaw} {g : P.ι → UnitAddCircle} {ψ : P.ι → A → ℝ}
  {b : P.ι → X →+ UnitAddCircle} {M : X →+ ℤ}
  {f : P.ι → Ω → UnitAddCircle} {φ : P.ι → Ω → ℝ} {row : Ω → X}

noncomputable def SqMdInitial (α : ℝ) (t i : ℕ) (a : J → ℕ) (j : J) :=
  SqMdStepsRatio (sqMJumpBase α t) (sqMJumpTop α t) i (a j)

theorem SqMdLast
    (hl : SqMdList α D A₀ H F R h C level a s T₀ T L V w)
    (hflat : sqMFlat P g (R^998)) (hgood : 1/2 ≤ P.prob P.good)
    (hψ : ∀ x ∈ P.good, (∑ v, (ψ x v)^2) ≤ 1/(R:ℝ)^960)
    (hu : 0 < u) (hsize : 1000*u ≤ T.card) (hcut : sqMCumul T (a ∘ (level ∘ s)) i ≤ 801*u)
    (hresult : sqMResult P b M R K r)
    (hf : sqMDisplay P g b f φ row (a ∘ level) i)
    (hy : ∀ k ∈ T, i < a (level (s k)) → L (level (s k)) (s k) = (Y (level (s k)) k:ℤ))
    (hm : ∀ k ∈ T, i < a (level (s k)) →
      M (row (s k)) = (SqMdInitial α (R^1000) i a (level (s k)):ℤ)*L (level (s k)) (s k))
    (hφ : ∀ x ∈ P.good, ∀ k ∈ T, i < a (level (s k)) →
      φ x (s k) = SqMdEval (ψ x) (w (s k)))
    (hsmall : ∀ k ∈ T, i < a (level (s k)) →
      |(M (row (s k)):ℝ)| * (sqMMaxError R K * r) ≤ δ)
    (he : ∀ x ∈ P.good, (∑ k ∈ T, ‖f x (s k)‖) ≤ e)
    (hδ : 0 ≤ δ) (hbudget : e+T.card*δ ≤ (R:ℝ)^10) :
    ∃ p₀ z η j₀ G y, SqMdReadout P b M R K r p₀ z η ∧
      SqMdChosen P g (fun x => SqMdInitial α (R^1000) i a j₀ • z x)
        R i level a s T L (SqMdRatio α (R^1000) a) Y j₀ G y ∧
      SqMdCases α D A₀ F R i level a s T L (SqMdRatio α (R^1000) a)
        j₀ G y V T₀.card h (SqCgOrder G.card y) := by
  have hr := SqMdDecisionScale_pos hl.scale
  have hg := SqMdGrade_root hr hflat hgood (hl.slots.le.trans hl.scale.slots)
    hl.scale.digit hψ
  have ht := SqMdReserve_retained hl.amp (SqMdList_size hl) hl.retained
  obtain ⟨p,z,η,j₀,G,y,hr',hx⟩ :=
    SqMdLastClass (d:=SqMdRatio α (R^1000) a) (d₀:=SqMdInitial α (R^1000) i a)
      hl.scale.level hg hl.upper ht hu hsize hcut hresult hf hl.empirical.1
      (fun j => SqMdStepsRatio_refl _ _ _) (fun j k hi hj => SqMdStepsRatio_trans _ _ hi.le hj)
      hy hm hφ hsmall he hδ hbudget
  exact ⟨p,z,η,j₀,G,y,hr',hx,SqMdList_decide hl hx⟩

end
end


section
open Finset

open scoped Classical BigOperators



structure SqAnTower.Root (T : SqAnTower) (α : ℝ) (R : ℕ) : Prop where
  positive : 0 < R
  time : T.t = R^1000
  base : T.base = sqMJumpBase α (R^1000)
  top : T.cut = sqMJumpTop α (R^1000)
  count : T.L = R^100

variable {T : SqAnTower} {α : ℝ} {R J F j i q B m : ℕ} {W A : Type}

theorem SqAnTower.actual_root (α : ℝ) (hR : 0 < R) (J F : ℕ) :
    (SqAnTower.actual α (R^1000) J F).Root α R := by
  refine ⟨hR,rfl,rfl,rfl,?_⟩
  rw [SqAnTower.actual_L α (pow_pos hR _),SqMdThousand R (n:=100) (by norm_num),
    ← Nat.cast_pow,Nat.ceil_natCast]

theorem SqAnTower.Root.weight (h : T.Root α R) (j : ℕ) :
    T.weight j = SqMdRatio α (R^1000) (T.index j) := by
  unfold SqAnTower.weight SqAnTower.ratio SqAnTower.Q
  rw [h.base,h.top]; rfl

theorem SqAnTower.Root.initial (h : T.Root α R) (j i : ℕ) (l : Fin T.L) :
    T.ratio i (T.index j l) = SqMdInitial α (R^1000) i (T.index j) l := by
  unfold SqAnTower.ratio SqAnTower.Q
  rw [h.base,h.top]; rfl

theorem SqAnTower.Root.card (h : T.Root α R) :
    Fintype.card (Fin T.L) = R^100 := (Fintype.card_fin _).trans h.count

theorem SqAnTower.Root.levels (h : T.Root α R) :
    (Fintype.card (Fin T.L):ℝ) = ((R^1000:ℕ):ℝ)^(1/10:ℝ) := by
  rw [h.card,SqMdThousand R (n:=100) (by norm_num),Nat.cast_pow]

theorem SqAnTower.display_iff (T : SqAnTower) (j i : ℕ)
    {P : SqTrLaw} {X : Type} [AddCommGroup X] (g : P.ι → UnitAddCircle)
    (b : P.ι → X →+ UnitAddCircle) (f : P.ι → T.Sample A q B j → UnitAddCircle)
    (φ : P.ι → T.Sample A q B j → ℝ) (row : T.Sample A q B j → X) :
    sqMDisplay P g b f φ row (T.index j ∘ Prod.snd) (T.level j i) ↔
      sqMDisplay P g b f φ row (fun w => w.2.val) i := by
  simp only [sqMDisplay,Function.comp_apply,SqAnTower.index,SqAnTower.level,
    Nat.add_le_add_iff_left]

theorem SqAnTower.cumul (T : SqAnTower) (j i : ℕ) (x : W → T.Sample A q B j)
    (S : Finset W) :
    sqMCumul S (T.index j ∘ (Prod.snd ∘ x)) (T.level j i) =
      sqMCumul S (fun k => (x k).2.val) i := by
  simp only [sqMCumul,Function.comp_apply,SqAnTower.index,SqAnTower.level,
    Nat.add_le_add_iff_left]

theorem SqAnTower.localLabel_nat (T : SqAnTower) (hj : j < T.J) (hm : 0 < m)
    (ht : 2 ≤ T.t) (hF : 2 ≤ T.F) (hq : q ≤ T.t) (hB : B ≤ T.t)
    (ρ : A → ℤ) (i : Fin T.L) (w : T.Sample A q B j) :
    T.localLabel j m ρ i w = ((T.localLabel j m ρ i w).toNat:ℤ) :=
  (Int.toNat_of_nonneg (T.localLabel_pos hj hm ht hF hq hB ρ i w).le).symm

end




section
open Finset Real
open scoped BigOperators Classical

variable {T : SqAnTower} {W J E : Type} [Fintype W] [DecidableEq W] [Fintype J]
    [Nonempty J] [DecidableEq J] [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    {j m G k P R h : ℕ} {D U C C' M loss γ F : ℝ} {p : SqRdSetup} {ρ : J → ℤ}

lemma sqMSampleBudget.tail (hb : sqMSampleBudget T.J T.F R h C D)
    (ht : T.t = R^1000) :
    Real.exp (-(sqMCount T.t h:ℝ)) ≤ 1/4 := by
  have hr := hb.height
  have hh : 3 ≤ sqMCount T.t h := by
    rw [ht]
    exact (show 3 ≤ R by omega).trans
      ((Nat.le_self_pow (by decide : 982 ≠ 0) _).trans hb.lower)
  rw [Real.exp_neg,←one_div]
  refine one_div_le_one_div_of_le (by norm_num) (le_trans ?_ (Real.add_one_le_exp _))
  have : (3:ℝ) ≤ sqMCount T.t h := by exact_mod_cast hh
  linarith

lemma sqMSampleBudget.collisions (hb : sqMSampleBudget T.J T.F R h C D)
    (ht : T.t = R^1000) {N : ℕ} (hn : (N:ℝ) ≤ D*(T.t:ℝ)^2) :
    (N:ℝ)^2*(1/(T.t:ℝ)^30) ≤ 1/4 := by
  have hR : R ≤ T.t := ht.symm ▸ Nat.le_self_pow (by decide : 1000 ≠ 0) R
  have hr := hb.height
  have hw : (4:ℝ) ≤ T.t := by exact_mod_cast (show 4 ≤ T.t by omega)
  have he : 1 ≤ (T.t:ℝ) := by linarith
  have hd : D ≤ T.t := hb.small.trans (Nat.cast_le.mpr hR)
  have hi : (N:ℝ) ≤ (T.t:ℝ)^3 :=
    hn.trans ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (pow_succ' _ 2).symm)
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hi 2) hw (by norm_num)
    (by positivity)).trans ?_
  rw [←pow_mul,←pow_succ]
  exact pow_le_pow_right₀ he (by decide)

theorem sqMCodeScale.sample (c : sqMCodeScale T (sqMLayerMod T G j) P R j)
    (hG : 0 < G) (v : J → E)
    (hs : T.Laws p M C C' loss (1/4) D U k) (hf : 1 ≤ F) (hp : 0 < p.α)
    (hb : sqMSampleBudget T.J T.F R h C D) (hK : T.L = R^100)
    (hv : SqMdSpread ρ (sqMLayerMod T G j) (T.t^k) γ)
    (hr : SqMdReady (SqMdQ p.α T.t) (SqMdB p.α T.t) (T.t^k) γ)
    (hd : SqMdQ p.α T.t ≤ T.t) (hB : SqMdB p.α T.t ≤ T.t)
    (ha : (Fintype.card J:ℝ)*Real.log T.t ≤ C*T.t)
    (ha' : (T.t:ℝ) ≤ C'*Fintype.card J*Real.log T.t)
    (he : Module.finrank ℝ E ≤ Fintype.card J)
    (hn : (Fintype.card W:ℝ) ≤ D*(T.t:ℝ)^2)
    {extra : (W → T.Draw J p.α j) → Prop} (hu : SqAnProb (fun x => ¬extra x) ≤ 1/8) :
    ∃ x : W → T.Draw J p.α j,
      T.Joint p M loss D U F (sqMLayerMod T G j) k c.layer ρ v x ∧
      extra x ∧ Function.Injective (sqMPhysical T G j ρ ∘ x) ∧ sqMRegularLayer T j R (sqMCount T.t h) x := by
  have : NeZero (SqMdB p.α T.t) := ⟨(Nat.zero_lt_two.trans_le hr.digits).ne'⟩
  have hq : Real.log (T.Q T.V) ≤ (T.t:ℝ) := hs.logFinal.trans (by
    exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr c.pos)
      (by linarith : 1-p.α/3000 ≤ 1)).trans_eq (Real.rpow_one _))
  have hn' : Fintype.card W ≤ sqMCount T.t h*R^1001 := by
    rw [c.time] at hn ⊢
    exact_mod_cast hn.trans hb.sample
  have hc : sqMNetCost T.J T.F C*T.t ≤ (sqMCount T.t h:ℝ)*(Real.log R-2) := by
    rw [c.time]
    exact hb.cost
  refine T.joint_exists c.layer v hs hf c.rough hv hr ha ha' he hn (η:=1/8+1/2)
    ((SqAnProb_and _ _).trans (add_le_add hu ((SqAnProb_and _ _).trans ?_))) (by norm_num)
  exact (add_le_add
    ((sqMPhysical_distinct hG c.layer c.pos ((by decide : 15 ≤ 1000).trans c.gap) ρ).trans
      (hb.collisions c.time hn))
    ((c.regular hK hq ha hd hB hn' hc).trans (hb.tail c.time))).trans (by norm_num)

end



section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {R : ℕ}

lemma sqMCodeSize.point (hs : sqMCodeSize J R d B) {x : J → ℝ}
    (hx : (∑ b, (x b)^2) ≤ 1/(R:ℝ)^960)
    (w : Fin d → SqMdDraw J B) : |SqMdEval x w| ≤ 1/32 := by
  have hr := hs.high
  have hr' : 0 < (R:ℝ) := by linarith
  have hi (a : J) : ‖x a‖ ≤ 1/(R:ℝ)^480 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Real.norm_eq_abs,sq_abs,
      div_pow,one_pow,←pow_mul]
    exact (single_le_sum (f:=fun i => (x i)^2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans hx
  rw [←SqAnWord_eval,←Real.norm_eq_abs]
  refine (SqAnDot_norm _ _ hi).trans ?_
  have hw := SqAnWord_length w
  rw [Fintype.card_fin] at hw
  have hq : (d:ℝ)*B ≤ (R:ℝ)^2 := by rw [pow_two];exact_mod_cast Nat.mul_le_mul hs.slots hs.digits
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  refine (mul_le_mul (hw.trans hq) (by linarith : 32 ≤ (R:ℝ)) (by norm_num)
    (by positivity)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ hs.one (by decide)

lemma sqMCodeSize.bound (c : sqMCodeScale T m P R j) (hs : sqMCodeSize J R d B) :
    d ≤ T.t ∧ B ≤ T.t := by
  have hh : R ≤ T.t := (Nat.le_self_pow (by decide : 1000 ≠ 0) _).trans_eq c.time.symm
  exact ⟨hs.slots.trans hh,hs.digits.trans hh⟩

lemma sqMCodeScale.torsion (c : sqMCodeScale T m P R j)
    (hk : 20000 ≤ k) (h : SqTwLocal A m (T.t^k) ρ) (hi : i ≤ T.K) :
    SqTwRough (sqMMaxDet R*R) (Nat.card (sqMCodeL h.kills (T.ratio (T.level j i) T.V)).ker) := by
  refine fun b hb hb' => sqMCode_rough h (c.coprime (c.valid hi).le) b hb (hb'.trans ?_)
  refine (Nat.mul_le_mul_right _ (SqAnMaxDet c.height)).trans ?_
  rw [←pow_succ,c.time,←pow_mul]
  exact Nat.pow_le_pow_right (Nat.le_of_succ_le c.height)
    ((by decide : 544500+1 ≤ 1000*20000).trans (Nat.mul_le_mul_left _ hk))

lemma sqMCount_retained {t h n L : ℕ} (hh : 0 < h) (ht : t ≤ n)
    (hs : 99*(n:ℝ)/100 ≤ h*L) :
    1000*(sqMCount t h + sqMCount t h) ≤ L := by
  have he : 99*n ≤ h*L*100 := by
    exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℝ) < 100)).mp hs
  have hm : sqMCount t h*(4000*h) ≤ t := Nat.div_mul_le_self _ _
  apply Nat.le_of_mul_le_mul_left _ hh
  linarith only [hm,ht,he,Nat.zero_le n]

lemma sqMCode_start {W : Type} {S : Finset W} {x : W → T.Sample J d B j} {u : ℕ}
    (hs : ∀ a ∈ S, u ≤ T.index j (x a).2)
    (hi : 0 < sqMCumul S (fun a => (x a).2.val) i) : u ≤ T.level j i := by
  obtain ⟨w,hw⟩ := card_pos.mp hi
  obtain ⟨hw',hv⟩ := mem_filter.mp hw
  exact (hs w hw').trans (Nat.add_le_add_left hv _)

end





section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {R : ℕ} [Nonempty J] {I : Type} [Fintype I]

lemma sqMCodeSize.independent (T : SqAnTower) (j : ℕ)
    (hi : i ≤ T.K) (x : J → ℝ) (w : T.SampleAt J d B j i) :
    SqMdEval x (T.atLevel J d B j i w).1.1 = SqMdEval x w.1.1 := by
  rw [T.atLevel_word j hi]

theorem sqMCodeSelect (h : SqTwLocal A m (T.t^k) ρ) (hk : 20000 ≤ k)
    (c : sqMCodeScale T m P R j) (hK : T.L = R^100)
    (hs : sqMCodeSize J R d B) (hc : sqMCodeReady T h.kills j P R d)
    {p : SqTrLaw} {a : p.ι → SqTwQuot A →+ UnitAddCircle} {n : p.ι → ℤ}
    {g : p.ι → UnitAddCircle} {x : p.ι → J → ℝ}
    (hx : ∀ t ∈ p.good, (∑ b, (x t b)^2) ≤ 1/(R:ℝ)^960)
    (hg : 1/2 ≤ p.prob p.good) (hflat : sqMFlat p g (R^998))
    {s : I → T.Sample J d B j} {S : Finset I} {r u : ℕ}
    (ho : sqMObserved (sqMCodeData T j) (fun w => w.2.val) s S T.K R r u
      ((R:ℝ)^6) (1/(R:ℝ)^975))
    (hf : ∀ t ∈ p.good, sqMObservedPhase (sqMCodeData T j) s S ((R:ℝ)^6/2)
      (sqMCodeTest T h.kills P j (a t) (n t) (g t) (x t)))
    (hu : 0 < u) (htot : 1000*u ≤ S.card) :
    ∃ i ≤ T.K, 200*u ≤ sqMCumul S (fun a => (s a).2.val) i ∧
       sqMCumul S (fun a => (s a).2.val) i ≤ 801*u ∧
       sqMResult p (fun t => sqMCodeAt T h.kills P (T.level j i) (a t) (n t))
        (sqMCodeL h.kills (T.ratio (T.level j i) T.V)) R
        (T.window P (T.level j i)) (T.pitch m P (T.level j i)) := by
  have : NeZero B := ⟨(Nat.zero_lt_two.trans_le hs.lower).ne'⟩
  have : ∀ i, NeZero (T.N j i) := fun i => ⟨(T.N_pos j i).ne'⟩
  have hb := hc.rate h.kills c h.pos hs p a n g x hx
  obtain ⟨hd,hB⟩ := hs.bound c
  have hrow (i : ℕ) (w : T.Sample J d B j) (hi : i ≤ w.2.val) :
      sqMCodeL h.kills _ (sqMCodeRow T h.kills j (T.level j i) w) =
        (T.ratio (T.level j i) (T.index j w.2):ℤ)*T.localLabel j m ρ w.2 w :=
    sqMCodeRow_label h.kills c.layer w (Nat.add_le_add_left hi _)
  refine sqMStratify (X:=fun i => sqMCode h.kills (T.ratio (T.level j i) T.V))
    (Ω:= T.Sample J d B j)
    (A:=sqMBackground (Fin d → SqMdDraw J B) T.K (T.N j)) (P:=p)
    (b:=fun i t => sqMCodeAt T h.kills P (T.level j i) (a t) (n t))
    (L:=fun i => sqMCodeL h.kills (T.ratio (T.level j i) T.V))
    (e:=fun i => T.pitch m P (T.level j i)) (W:=fun i => T.window P (T.level j i))
    (K:=T.K) (l:=fun w => w.2.val) (N:=T.N j) (q:=T.atLevel J d B j)
    (ψ:=fun t w => SqMdEval (x t) w.1)
    (δ:=1/(R:ℝ)^975) (f:=fun t => sqMCodeTest T h.kills P j (a t) (n t) (g t) (x t))
    (φ:=fun t w => SqMdEval (x t) w.1.1)
    (fun i => sqMCodeRow T h.kills j (T.level j i)) (T.slope P j)
    hs.large hu htot (fun w => Nat.le_of_lt_succ w.2.isLt)
    hK hg hflat (sqMCodeRestriction c h p a n) (fun _ hi => c.torsion hk h hi)
    hs.small.2.1 hs.small.2.2.1 ho hf ?_
    (fun i _ => sqMCodeTest_display (d:=d) (B:=B) h.kills P c.layer i p a n g x)
    ?_ ?_ (T.atLevel_mean J d B j) hb
  · intro l hl m' hm w
    refine (abs_sub _ _).trans ?_
    exact (add_le_add (hs.point (hx l hl) _) (hs.point (hx m' hm) _)).trans (by norm_num)
  · intro i hi w hw
    exact (T.later c.height c.time c.gap c.fine c.layer h.pos hd hB ρ (hrow i) w hw).1.trans
      hs.small.1
  intro i hi
  exact T.fiber (μ:=p) (φ:=fun t w => SqMdEval (x t) w.1.1)
    (ψ:=fun t w => SqMdEval (x t) w.1) c.height c.time hK ((by decide : 100 ≤ 1000).trans c.gap)
    c.fine c.layer h.pos hd hB hi ρ (hrow i)
    (fun t _ => sqMCodeSize.independent T j hi (x t)) hs.small.1

end





section
open Finset
open scoped Classical

section

variable {W : Type} {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    {I T : Finset W} {V : W → E} {p h : ℕ}

noncomputable def SqCgDualRows (T : Finset W) (V : W → E) :
    ((E →ₗ[ℝ] ℝ) × ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun z i := z.2 - z.1 (V i)
  map_add' x y := by
    ext i
    simp only [Prod.snd_add,Prod.fst_add,LinearMap.add_apply,Pi.add_apply]
    ring
  map_smul' t x := by
    ext i
    change t*x.2 - t*x.1 (V i) = t*(x.2 - x.1 (V i))
    rw [mul_sub]

noncomputable def SqCgDualGrade (E : Type*) [AddCommGroup E] [Module ℝ E] (p : ℕ) :
    ((E →ₗ[ℝ] ℝ) × ℝ) →ₗ[ℝ] ℝ :=
  (p:ℝ) • LinearMap.snd ℝ _ _

noncomputable def SqCgRad (I : Finset W) (h : ℕ) (i : T) : ℝ :=
  if i.val ∈ I then (h:ℝ)/4 else 0

lemma SqCgRad_sum (hi : I ⊆ T) (v : W → ℝ) :
    ∑ i : T, SqCgRad (T:=T) I h i * v i = (h:ℝ)/4 * ∑ i ∈ I, v i := by
  simp only [SqCgRad, ite_mul, zero_mul]
  change ∑ i ∈ T.attach, (if i.val ∈ I then (h:ℝ)/4 * v i.val else 0) = _
  rw [Finset.sum_attach T (fun i => if i ∈ I then (h:ℝ)/4 * v i else 0), ← sum_filter]
  have he : T.filter (· ∈ I) = I := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨hi h,h⟩⟩
  rw [he,mul_sum]

lemma SqCgScaleSlab (hh : 0 < h)
    (hs : ∀ f : E →ₗ[ℝ] ℝ, 4*(p:ℝ)/h ≤ ∑ i ∈ I, |1 - f (V i)|)
    (f : E →ₗ[ℝ] ℝ) (t : ℝ) :
    (p:ℝ)*t ≤ (h:ℝ)/4 * ∑ i ∈ I, |t - f (V i)| := by
  by_cases ht : 0 < t
  · have hh' : (0:ℝ) < h := by exact_mod_cast hh
    have hu := (div_le_iff₀ hh').mp (hs (t⁻¹ • f))
    have he : t * ∑ i ∈ I, |1 - (t⁻¹ • f) (V i)| = ∑ i ∈ I, |t - f (V i)| := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht, mul_sub, mul_one, LinearMap.smul_apply,
        smul_eq_mul, mul_inv_cancel_left₀ ht.ne']
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_left hu ht.le]
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt ht)).trans
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _))



theorem SqCgPolar (hi : I ⊆ T) (hh : 0 < h)
    (hs : ∀ f : E →ₗ[ℝ] ℝ, 4*(p:ℝ)/h ≤ ∑ i ∈ I, |1 - f (V i)|) :
    ∃ x : T → ℝ, (∀ i, |x i| ≤ (h:ℝ)/4) ∧ (∀ i, x i ≠ 0 → i.val ∈ I) ∧
      (∑ i, x i) = (p:ℝ) ∧ ∀ f : E →ₗ[ℝ] ℝ, ∑ i : T, x i * f (V i) = 0 := by
  have hr (i : T) : 0 ≤ SqCgRad I h i := by
    unfold SqCgRad
    split <;> positivity
  have hc (z : (E →ₗ[ℝ] ℝ) × ℝ) :
      SqCgDualGrade E p z ≤ ∑ i : T, SqCgRad I h i * |SqCgDualRows T V z i| := by
    change (p:ℝ)*z.2 ≤ ∑ i : T, SqCgRad I h i * |z.2 - z.1 (V i)|
    rw [SqCgRad_sum hi (fun i => |z.2 - z.1 (V i)|)]
    exact SqCgScaleSlab hh hs _ _
  obtain ⟨x,hx,hb⟩ := SqCv_weights hr hc
  refine ⟨x, fun i => (hb i).trans ?_, ?_, ?_, ?_⟩
  · unfold SqCgRad
    split <;> first | exact le_rfl | positivity
  · intro i hn
    by_contra hni
    have := hb i
    rw [SqCgRad, ite_eq_right hni] at this
    exact hn (abs_nonpos_iff.mp this)
  · simpa [SqCgDualRows,SqCgDualGrade] using hx (0,1)
  · intro f
    simpa [SqCgDualRows,SqCgDualGrade] using hx (-f,0)

variable {G : Type*} [AddCommGroup G] {s : SqTrSpectrum G T}
    {u : T → G} {ε C : ℝ}



theorem SqCgTrim (ha : s.Accurate u ε C) (hc : 400*C ≤ T.card) :
    ∃ D : Finset W, (D.card:ℝ) ≤ T.card/100 ∧
      ∀ a ∈ s.law.good, ∀ i : T, i.val ∉ D → |s.lift a i| ≤ 1/4 := by
  obtain ⟨U,hu,hprice,hsmall⟩ := ha.trim univ (1/4)
  refine ⟨(univ \ U).image Subtype.val, ?_, ?_⟩
  · have he := card_sdiff_of_subset hu
    have hd : ((univ \ U).card:ℝ) = (univ : Finset T).card - (U.card:ℝ) := by
      rw [he, Nat.cast_sub (card_le_card hu)]
    rw [card_image_of_injective _ Subtype.val_injective, hd]
    simp only [card_univ,Fintype.card_coe] at hprice ⊢
    linarith
  · intro a ha i hi
    apply hsmall a ha i
    by_contra hni
    exact hi (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hni⟩,rfl⟩)

theorem SqCgWeights {X : W → Ω} {Y : Ω → E} {M : Ω → Prop}
    (hw : SqMdWeighted M X T Y p h) (hh : 0 < h)
    (ha : s.Accurate u ε C) (hc : 400*C ≤ T.card) :
    ∃ x : T → ℝ, (∀ i, |x i| ≤ (h:ℝ)/4) ∧ (∑ i, x i) = (p:ℝ) ∧
      (∀ f : E →ₗ[ℝ] ℝ, ∑ i : T, x i * f (Y (X i)) = 0) ∧
      (∀ i, x i ≠ 0 → M (X i)) ∧
      ∀ a ∈ s.law.good, ∀ i : T, x i ≠ 0 → |s.lift a i| ≤ 1/4 := by
  obtain ⟨D,hD,hd⟩ := SqCgTrim ha hc
  obtain ⟨I,hi,hdisj,hm,_,hs⟩ := hw D hD
  obtain ⟨x,hx,hix,hg,hmain⟩ := SqCgPolar (V:=fun i => Y (X i)) hi hh hs
  exact ⟨x,hx,hg,hmain,fun i hn => hm _ (hix i hn),
    fun a ha i hn => hd a ha i (disjoint_left.mp hdisj (hix i hn))⟩

end
end




section
open Finset
variable {t d r C ρ : ℕ} {α D H X F : ℝ} {b : SqTgParams}

lemma SqTgPower_order {a b t k : ℕ} (hk : k ≠ 0) (h : a^k ≤ t) (ht : t = b^k) :
    a ≤ b :=
  (pow_le_pow_iff_left₀ (Nat.zero_le a) (Nat.zero_le b) hk).mp (h.trans_eq ht)

lemma SqTgScale_root (hα : α ≤ 1) (ht : t = ρ^1000)
    (h : SqTgScaleInput b t (SqTgScale α d t) d C) :
    SqTgScale α d t ≤ ρ := by
  have ha := h.scale
  have hp : 0 < SqTgScale α d t := by omega
  have ht1 : 1 ≤ t := hp.trans_le h.order
  have aux (k : ℕ) (hk : k ≠ 0) (hu : k ≤ 10000*(d+1)) (hρ : t = ρ^k) :
      SqTgScale α d t ≤ ρ := by
    have he := (Nat.pow_le_pow_right hp hu).trans
      ((SqTgScale_bounds ha).1.trans (SqTgQ_le hα ht1))
    exact SqTgPower_order hk he hρ
  exact aux 1000 (by decide) (by omega) ht

lemma SqTgWeight_mass {N : ℕ} (ht : t = ρ^1000)
    (hN : (N:ℝ) ≤ F*t) (hX : F*X^2 ≤ ρ) : N*X^2 ≤ (ρ:ℝ)^1001 := by
  rw [ht,Nat.cast_pow] at hN
  refine (mul_le_mul_of_nonneg_right hN (sq_nonneg _)).trans ?_
  rw [mul_right_comm,show (ρ:ℝ)^1001 = ρ*(ρ:ℝ)^1000 from pow_succ' _ _]
  exact mul_le_mul_of_nonneg_right hX (by positivity)

lemma SqTgWeight_size {N : ℕ} (hρ : (4:ℝ) ≤ ρ)
    (hr : (r:ℝ) ≤ ρ) (hd : 0 ≤ D) (hD : D ≤ ρ)
    (hn : N*X^2 ≤ (ρ:ℝ)^1001) (hH : H^2 ≤ 1) :
    H^2+(2*((r:ℝ)/4)+2*(r*((N:ℝ)*X^2*D))) ≤ ((ρ:ℝ)^502)^2 := by
  have h1 : (1:ℝ) ≤ ρ := by linarith
  have hu : (r:ℝ)*((N:ℝ)*X^2*D) ≤ (ρ:ℝ)^1003 := by
    refine (mul_le_mul hr (mul_le_mul hn hD hd (by positivity)) (by positivity)
      (Nat.cast_nonneg _)).trans_eq ?_
    rw [← pow_succ,← pow_succ']
  have he : (ρ:ℝ) ≤ (ρ:ℝ)^1003 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 1003 by decide)
  rw [← pow_mul,show 502*2 = 1003+1 by decide,pow_succ]
  linarith only [hu,hH,he,h1,hr,
    mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ (ρ:ℝ)^1003)]

lemma SqTgWeight_dot_cost {N : ℕ} (hρ : (1:ℝ) ≤ ρ)
    (hr : (r:ℝ) ≤ ρ) (hd : 0 ≤ D) (hD : D ≤ ρ)
    (hn : N*X^2 ≤ (ρ:ℝ)^1001) :
    (r:ℝ)^2*(1/(ρ:ℝ)^998)^2*((N:ℝ)*X^2*D) ≤ (1/(ρ:ℝ)^496)^2 := by
  have hp : (0:ℝ) < ρ := zero_lt_one.trans_le hρ
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2) (sq_nonneg _))
    (mul_le_mul hn hD hd (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  field_simp

variable {ι J I Γ E : Type*} [Fintype ι] [AddCommGroup Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : I → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S T : Finset I}
    {v : Fin r → E} {n : Fin r → I → ℤ} {x : S → ℝ}

lemma SqTgScale_row (hα : α ≤ 1) (ht : t = ρ^1000)
    (h : SqTgScaleInput b t (SqTgScale α d t) d C)
    (q : SqTgChosen b (SqTgSchedule b t (SqTgScale α d t) d C) A u T S n v)
    {i : I} (hi : i ∈ S) (j : Fin r) :
    |SqTgResid A u n v j i| ≤ ρ := by
  have hρ := SqTgScale_root hα ht h
  have h1 : (1:ℝ) ≤ ρ := by have := h.scale; exact_mod_cast (show 1 ≤ ρ by omega)
  exact SqTgEnergy_bound hi (Nat.cast_nonneg _) ((q.residual j).trans
    ((SqTgScale_residual h q.few.le).trans ((Nat.cast_le.mpr hρ).trans (by nlinarith))))

lemma SqTgWeighted_eta {η : Fin r → ℝ} (hρ : 0 < ρ)
    (hη : ∀ j, |η j| ≤ 1/(1000*((ρ^998:ℕ):ℝ))) :
    ∀ j, |η j| ≤ 1/(ρ:ℝ)^998 := by
  intro j
  refine (hη j).trans ?_
  rw [Nat.cast_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem SqTgWeighted_test (hα : α ≤ 1) (ht : t = ρ^1000)
    (h : SqTgScaleInput b t (SqTgScale α d t) d C)
    (q : SqTgChosen b (SqTgSchedule b t (SqTgScale α d t) d C) A u T S n v)
    (hx : ∀ i, |x i| ≤ X) (hN : (S.card:ℝ) ≤ F*t) (hX : F*X^2 ≤ ρ)
    (η : Fin r → ℝ) (hη : ∀ j, |η j| ≤ 1/(ρ:ℝ)^998) :
    |∑ i : S, x i * ∑ j, η j * SqTgResid A u n v j i| ≤ 1/(ρ:ℝ)^496 := by
  have hρ := SqTgScale_root hα ht h
  have hr : r ≤ SqTgScale α d t := q.few.le.trans h.cap
  have h1 : (1:ℝ) ≤ ρ := by have := h.scale; exact_mod_cast (show 1 ≤ ρ by omega)
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  exact (SqTgWeighted_dot q.residual hx η hη).trans
    (SqTgWeight_dot_cost h1 (Nat.cast_le.mpr (hr.trans hρ))
      (SqTgScale_residual_nonneg h _) ((SqTgScale_residual h q.few.le).trans (Nat.cast_le.mpr hρ))
      (SqTgWeight_mass ht hN hX))

variable {R : J → ι → ℤ} {s L : ℝ} {m : ι → ℝ} {a : ι → Γ} {e g : Γ}
    {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {w : I → ι → ℤ} {z : I → ℤ} {k : ℤ} {y : Fin r → SqAnSpace R}

theorem SqTgWeighted_grade_bound (hα : α ≤ 1) (ht : t = ρ^1000)
    (h : SqTgScaleInput b t (SqTgScale α d t) d C)
    (q : SqTgChosen b (SqTgSchedule b t (SqTgScale α d t) d C)
      W (SqAnRows a e g w z) T S n y)
    (ha : SqAnModel R m a e g W s L)
    (hx : ∀ i, |x i| ≤ X) (hN : (S.card:ℝ) ≤ F*t) (hX : F*X^2 ≤ ρ)
    (hgrade : ∑ i, x i = (k:ℝ))
    (hmain : ∀ p : SqAnKer R, ∑ i : S, x i*SqAnDot (w i) (fun j => p.val j) = 0)
    (hz : |∑ i : S, x i*(((z i:ℝ)+SqAnDot (w i) m)/L)| ≤ 1)
    (p : SqTgDual (SqAnSpace R) r) :
    |SqTgAdj W y p (SqTgRounded W y (k • g)) -
      ∑ i : S, x i*SqTgAdj W y p (SqTgRows (SqAnRows a e g w z) n i)| ≤ (ρ:ℝ)^502*‖p‖ := by
  have hρ := SqTgScale_root hα ht h
  have hr : r ≤ SqTgScale α d t := q.few.le.trans h.cap
  have h4 : (4:ℝ) ≤ ρ := by have := h.scale; exact_mod_cast (show 4 ≤ ρ by omega)
  exact SqTgWeighted_grade ha q.residual hx hgrade hmain hz (by positivity)
    (SqTgWeight_size h4 (Nat.cast_le.mpr (hr.trans hρ)) (SqTgScale_residual_nonneg h _)
      ((SqTgScale_residual h q.few.le).trans (Nat.cast_le.mpr hρ))
      (SqTgWeight_mass ht hN hX) (by norm_num)) p

end




section
open Finset
open scoped Classical

section


noncomputable def SqCgBasis (A : Type*) (i : A) : A → ℝ := Pi.single i 1

variable {W : Type} {A I J Ω E Γ : Type*} [Fintype I] [Fintype A]
    [AddCommGroup E] [Module ℝ E] {B : ℕ} {R : J → A → ℤ}
    {V : Ω → E} {draw : Ω → I → SqMdDraw A B}

noncomputable def SqCgFunctional (u : A → ℝ) : (A → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i * u i
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' t x := by simp [mul_sum,mul_assoc]

lemma SqCgFunctional_basis (u : A → ℝ) (i : A) :
    SqCgFunctional u (SqCgBasis A i) = u i := by
  change ∑ j, (Pi.single i (1:ℝ) : A → ℝ) j * u j = _
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by simp [hj])]
  simp



def SqCgFactors (R : J → A → ℤ) (V : Ω → E) (draw : Ω → I → SqMdDraw A B) : Prop :=
  ∀ y : SqAnKer R, ∃ f : E →ₗ[ℝ] ℝ, ∀ w,
    f (V w) = SqAnDot (SqAnWord (draw w)) (fun j => y.val j)

lemma SqCgFactors_of_letters {v : A → E}
    (hv : ∀ y : SqAnKer R, ∃ f : E →ₗ[ℝ] ℝ, ∀ i, f (v i) = y.val i) :
    SqCgFactors R (fun w => SqMdEval v (draw w)) draw := by
  intro y
  obtain ⟨f,hf⟩ := hv y
  refine ⟨f,fun w => ?_⟩
  rw [SqMdEval_lin,SqAnWord_eval,show f ∘ v = fun j => y.val j from funext hf]

lemma SqCgFactors_basis (R : J → A → ℤ) (draw : Ω → I → SqMdDraw A B) :
    SqCgFactors R (fun w => SqMdEval (SqCgBasis A) (draw w)) draw :=
  SqCgFactors_of_letters fun y =>
    ⟨SqCgFunctional (fun j => y.val j), SqCgFunctional_basis _⟩

variable [AddCommGroup Γ] {S : Finset W} {s : W → Ω} {h p : ℕ} {M : Ω → Prop}
    {u : S → Γ} {σ : SqTrSpectrum Γ S} {C ε : ℝ}


structure SqCgCombination (R : J → A → ℤ) (s : W → Ω) (S : Finset W)
    (draw : Ω → I → SqMdDraw A B) (M : Ω → Prop) (h p : ℕ)
    (σ : SqTrSpectrum Γ S) (x : S → ℝ) : Prop where
  bound : ∀ i, |x i| ≤ (h:ℝ)/4
  grade : ∑ i, x i = (p:ℝ)
  main : ∀ y : SqAnKer R,
    ∑ i : S, x i * SqAnDot (SqAnWord (draw (s i))) (fun j => y.val j) = 0
  mask : ∀ i, x i ≠ 0 → M (s i)
  short : ∀ a ∈ σ.law.good, ∀ i : S, x i ≠ 0 → |σ.lift a i| ≤ 1/4

theorem SqCgCombination_exists (hw : SqMdWeighted M s S V p h) (hh : 0 < h)
    (ha : σ.Accurate u ε C) (hc : 400*C ≤ S.card) (hv : SqCgFactors R V draw) :
    ∃ x, SqCgCombination R s S draw M h p σ x := by
  obtain ⟨x,hx,hg,hm,hu,hl⟩ := SqCgWeights hw hh ha hc
  refine ⟨x,hx,hg,?_,hu,hl⟩
  intro y
  obtain ⟨f,hf⟩ := hv y
  simpa only [hf] using hm f




noncomputable def SqCgTargets (g : Γ) (ρ : ℕ) (Z : Finset Γ) : Finset Γ :=
  ((range (ρ^1006 + 1)).image fun p : ℕ => (p:ℤ) • g) ∪ Z

lemma SqCgTargets_grade {ρ : ℕ} (g : Γ) (Z : Finset Γ) (hp : p ≤ ρ^1006) :
    (p:ℤ) • g ∈ SqCgTargets g ρ Z :=
  mem_union.mpr (.inl (mem_image.mpr ⟨p,mem_range.mpr (Nat.lt_succ_iff.mpr hp),rfl⟩))

lemma SqCgTargets_more (g : Γ) (ρ : ℕ) {Z : Finset Γ} {z : Γ} (hz : z ∈ Z) :
    z ∈ SqCgTargets g ρ Z := mem_union.mpr (.inr hz)

end
end





section
open Finset
open scoped Classical

section

noncomputable def SqCgError (R : ℕ) : ℝ := 1/(R:ℝ)^1100

structure SqCgSize (R h m : ℕ) (F : ℝ) : Prop where
  large : 1100 ≤ R
  amp : 0 < h
  factor : 1 ≤ F
  fixedBounds : F*(h:ℝ)^2 ≤ R
  lower : 99*((R^1000:ℕ):ℝ)/100 ≤ h*m
  upper : (m:ℝ) ≤ F*((R^1000:ℕ):ℝ)

variable {R r h m k n : ℕ} {F : ℝ}

lemma SqCgSize_list {W : Type} {J Ω E I A : Type*}
    [Fintype W] [DecidableEq W] [Fintype J] [Fintype I] [AddCommGroup E] [Module ℝ E]
    {C : ℕ} {D A₀ H α : ℝ} {S T : Finset W} {level : Ω → J} {a : J → ℕ}
    {L : J → Ω → ℤ} {s : W → Ω} {V : Ω → E}
    {w : Ω → I → SqMdDraw A (SqMdB α (R^1000))}
    (b : SqMdList α D A₀ H F R h C level a s T S L V w) (hc : F*(h:ℝ)^2 ≤ R) :
    SqCgSize R h S.card F := by
  refine ⟨b.scale.level.grade.large,b.amp,b.factor,hc,?_,?_⟩
  · have hh : ((R^1000:ℕ):ℝ) ≤ T.card := Nat.cast_le.mpr (SqMdList_size b)
    linarith only [hh,b.retained]
  · obtain ⟨_,_,_,_,hS,hT,_⟩ := b.balance
    refine (Nat.cast_le.mpr (card_le_card (hS.trans hT))).trans ?_
    rcases b.size with he|he
    · exact he.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) b.factor)
    · exact he.le

lemma SqCgLarge (hR : 1100 ≤ R) : (1100:ℝ) ≤ R := by exact_mod_cast hR

lemma SqCgInvPower (hR : 1100 ≤ R) (hk : 1 ≤ k) :
    1/(R:ℝ)^k ≤ 1/1100 := by
  have hr := SqCgLarge hR
  apply one_div_le_one_div_of_le (by norm_num)
  exact hr.trans (le_self_pow₀ (by linarith) (by omega))

lemma SqCgTagRate (hR : 1100 ≤ R) (hr : r ≤ R) :
    (r:ℝ) * (1/(R:ℝ)^998 * R) ≤ 1/128 := by
  have h0 := SqCgLarge hR
  have hp : (0:ℝ) < R := by linarith
  calc
    _ ≤ (R:ℝ)*(1/(R:ℝ)^998 * R) := by gcongr
    _ = 1/(R:ℝ)^996 := by field_simp
    _ ≤ _ := (SqCgInvPower hR (by decide : 1 ≤ 996)).trans (by norm_num)

lemma SqCgRoundRate (hR : 1100 ≤ R) (hr : r ≤ R) :
    (r:ℝ) * (1/(R:ℝ)^998 / 2) ≤ 1/128 := by
  refine le_trans ?_ (SqCgTagRate hR hr)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith [SqCgLarge hR]) (by positivity)

lemma SqCgNearRate (hR : 1100 ≤ R) {c g τ : UnitAddCircle}
    (hn : ‖c + g‖ ≤ 2/(R:ℝ)^470) (ht : ‖g - τ‖ ≤ 1/128) :
    ‖c + τ‖ ≤ 1/8 := by
  have he := norm_sub_le (c+g) (g-τ)
  rw [add_sub_assoc,sub_sub_cancel] at he
  rw [show (2:ℝ)/(R:ℝ)^470 = 1/(R:ℝ)^470 + 1/(R:ℝ)^470 by ring] at hn
  linarith only [he,hn,ht,SqCgInvPower hR (by decide : 1 ≤ 470)]

lemma SqCgSize_constant (hc : SqCgSize R h m F) :
    F*h ≤ R ∧ (h:ℝ) ≤ R := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hc.amp
  have hh : (h:ℝ) ≤ (h:ℝ)^2 := le_self_pow₀ h1 (by decide)
  have he := (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc.factor)).trans hc.fixedBounds
  exact ⟨he,(le_mul_of_one_le_left (Nat.cast_nonneg _) hc.factor).trans he⟩

lemma SqCgSize_tag (hc : SqCgSize R h m F) : F*((h:ℝ)/4)^2 ≤ R := by
  refine le_trans ?_ hc.fixedBounds
  have hf := zero_le_one.trans hc.factor
  gcongr
  linarith [Nat.cast_nonneg (α:=ℝ) h]

lemma SqCgSize_late (hc : SqCgSize R h m F) : 2*F*((h:ℝ)/4) ≤ ((R^1000:ℕ):ℝ) := by
  have hr := SqCgLarge hc.large
  rw [Nat.cast_pow]
  exact le_trans (by linarith only [(SqCgSize_constant hc).1,hr] : 2*F*((h:ℝ)/4) ≤ R)
    (le_self_pow₀ (by linarith) (by decide))

lemma SqCgSize_error (hc : SqCgSize R h m F) :
    (m:ℝ)*((h:ℝ)/4*(SqCgError R+SqCgError R)) ≤ 1/128 := by
  have hr := SqCgLarge hc.large
  have hpos : (0:ℝ) < R := by linarith
  have hu := hc.upper
  rw [Nat.cast_pow] at hu
  calc
    _ ≤ F*(R:ℝ)^1000*((h:ℝ)/4*(SqCgError R+SqCgError R)) :=
      mul_le_mul_of_nonneg_right hu (by unfold SqCgError; positivity)
    _ = F*h*(1/(R:ℝ)^100)/2 := by unfold SqCgError; field_simp; ring
    _ ≤ (R:ℝ)*(1/(R:ℝ)^100)/2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (SqCgSize_constant hc).1 (by positivity)) (by norm_num)
    _ = 1/(R:ℝ)^99/2 := by field_simp
    _ ≤ _ := by linarith only [SqCgInvPower hc.large (by decide : 1 ≤ 99)]

lemma SqCgSize_trim (hc : SqCgSize R h m F) (hk : SqTrCost k n ≤ (R:ℝ)^10) :
    400*SqTrCost k n ≤ m := by
  have hr := SqCgLarge hc.large
  have hh : (0:ℝ) < h := Nat.cast_pos.mpr hc.amp
  have hl := hc.lower
  rw [Nat.cast_pow] at hl
  apply le_of_mul_le_mul_left _ hh
  have he : (R:ℝ)*(R:ℝ)^11 ≤ (R:ℝ)^1000 := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have hh' : (h:ℝ)*(R:ℝ)^10 ≤ (R:ℝ)^11 := by
    rw [show (R:ℝ)^11 = R*(R:ℝ)^10 from pow_succ' _ _]
    exact mul_le_mul_of_nonneg_right (SqCgSize_constant hc).2 (by positivity)
  linarith only [hl,he,hh',mul_le_mul_of_nonneg_left hk hh.le,
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (R:ℝ)^11),
    show (0:ℝ) ≤ (R:ℝ)^11 by positivity]

end
end




section
open Finset
open scoped Classical

section

variable {W : Type} {Ω : Type*} {S : Finset W} {X : W → Ω} {R : ℕ} {α : ℝ}
    {Λ : Type} [AddCommGroup Λ] {J₀ : Type*} [Fintype J₀] [DecidableEq J₀]
    {j₀ : J₀} {p₀ i y H₀ : ℕ} {u : ℝ} {G : Finset UnitAddCircle}
    {level : Ω → J₀} {idx : J₀ → ℕ} {lbl : J₀ → Ω → ℤ}
    {row : Ω → Λ} {μ : Λ →+ ℤ} {Y : J₀ → W → ℕ}
    {law : SqTrLaw} {ζ γ : law.ι → UnitAddCircle} {η : law.ι → ℝ}
    {f : law.ι → Λ →+ UnitAddCircle}

lemma SqCgIntKill {z : UnitAddCircle} (hz : z ∈ G) (hg : SqCgGroup G)
    {m : ℤ} (hm : (G.card:ℤ) ∣ m) : m • z = 0 := by
  obtain ⟨a,rfl⟩ := hm
  rw [mul_comm,mul_smul,natCast_zsmul,SqCgGroup_killed hg hz,smul_zero]

lemma SqCgModOffset {z : UnitAddCircle} (hz : z ∈ G) (hg : SqCgGroup G)
    {m : ℤ} (hm : (G.card:ℤ) ∣ m - y) : m • z = y • z := by
  have he := SqCgIntKill hz hg hm
  rw [sub_smul,natCast_zsmul] at he
  exact sub_eq_zero.mp he

lemma SqCgReadMask (hx : SqMdChosen law γ (fun t => SqMdInitial α (R^1000) i idx j₀ • ζ t)
      R i level idx X S lbl (SqMdRatio α (R^1000) idx) Y j₀ G y)
    (hm : ∀ w ∈ S, i < idx (level (X w)) →
      μ (row (X w)) = (SqMdInitial α (R^1000) i idx (level (X w)):ℤ)*lbl (level (X w)) (X w))
    {t : law.ι} (ht : t ∈ law.good) {w : W} (hw : w ∈ S)
    (hmask : SqMdMask level lbl (SqMdRatio α (R^1000) idx) j₀
      (SqMdLater S (level ∘ X) idx i R) G.card y (X w)) :
    μ (row (X w)) • ζ t = y • (SqMdInitial α (R^1000) i idx j₀ • ζ t) := by
  have hj := (SqMdLater_mem.mp hx.first).1
  have hl := (SqMdLater_mem.mp hmask.1).1
  have hstep : SqMdInitial α (R^1000) i idx (level (X w)) =
      SqMdInitial α (R^1000) i idx j₀ * SqMdRatio α (R^1000) idx j₀ (level (X w)) :=
    SqMdStepsRatio_trans _ _ hj.le (hx.minimal _ hmask.1)
  have he := SqCgModOffset (hx.actual.mem t ht) hx.actual.group hmask.2
  rw [hm w hw hl,hstep,Nat.cast_mul,mul_assoc,mul_comm
    ((SqMdInitial α (R^1000) i idx j₀):ℤ),mul_smul,natCast_zsmul]
  exact he

theorem SqCgReadClose
    (hr : SqMdReadout law f μ R H₀ u p₀ ζ η)
    (hx : SqMdChosen law γ (fun t => SqMdInitial α (R^1000) i idx j₀ • ζ t)
      R i level idx X S lbl (SqMdRatio α (R^1000) idx) Y j₀ G y)
    (hm : ∀ w ∈ S, i < idx (level (X w)) →
      μ (row (X w)) = (SqMdInitial α (R^1000) i idx (level (X w)):ℤ)*lbl (level (X w)) (X w))
    (hsmall : ∀ w ∈ S, i < idx (level (X w)) →
      |(μ (row (X w)):ℝ)| * (sqMMaxError R H₀ * u) ≤ SqCgError R)
    {t : law.ι} (ht : t ∈ law.good) {w : W} (hw : w ∈ S)
    (hmask : SqMdMask level lbl (SqMdRatio α (R^1000) idx) j₀
      (SqMdLater S (level ∘ X) idx i R) G.card y (X w)) :
    ‖f t (row (X w)) - y • (SqMdInitial α (R^1000) i idx j₀ • ζ t)‖ ≤ SqCgError R := by
  rw [← SqCgReadMask hx hm ht hw hmask]
  exact (SqMdReadout_close hr ht _).trans (hsmall w hw (SqMdLater_mem.mp hmask.1).1)

end
end




section
open Finset

section

variable {T : SqAnTower} {u i j d B : ℕ} {A : Type}


lemma SqCgScales_start (hu : u ≤ T.V) :
    SqAnScales T.Q T.R u 0 = (T.start u:ℝ) := by
  rw [SqAnScales,Nat.add_zero,← SqAnTower.start_mul hu,Nat.cast_mul]
  have hq : (T.Q u:ℝ) ≠ 0 := by exact_mod_cast (T.Q_pos u).ne'
  field_simp

lemma SqCgScales_power (hu : u ≤ T.V) :
    SqAnScales T.Q T.R u 0 = (T.ratio u T.V:ℝ)*(T.t:ℝ)^T.exponent u := by
  rw [SqAnScales,Nat.add_zero,T.R_eq,← T.ratio_mul hu,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have hq : (T.Q u:ℝ) ≠ 0 := by exact_mod_cast (T.Q_pos u).ne'
  field_simp

lemma SqCgScales_pos (ht : 2 ≤ T.t) (hu : u ≤ T.V) :
    0 < SqAnScales T.Q T.R u 0 := by
  have hr := T.ratio_pos hu
  have ht' : 0 < T.t := by omega
  rw [SqCgScales_power hu]
  positivity

lemma SqCgScalarQ (ht : 2 ≤ T.t) (hF : 2 ≤ T.F) (hu : u < T.V) (hd : d ≤ T.t) :
    (d:ℝ)^2*T.ratio u T.V*(T.t:ℝ)^2 ≤ SqAnScales T.Q T.R u 0 := by
  rw [SqCgScales_power hu.le,mul_comm _ (T.ratio u T.V:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := SqAnTower.exponent_ge hu
  have hh : (1:ℝ) ≤ T.t := by exact_mod_cast (by omega : 1 ≤ T.t)
  refine le_trans ?_ (pow_le_pow_right₀ hh (by omega : 2+2 ≤ T.exponent u))
  rw [pow_add]
  gcongr

lemma SqCgTower_gap (hu : u < i) (hi : i < T.V) :
    T.exponent i + T.F ≤ T.exponent u := by
  unfold SqAnTower.exponent SqAnLevelPower
  rw [ite_eq_right hi.ne,ite_eq_right (hu.trans hi).ne]
  have hh := Nat.mul_le_mul_left T.F (show T.V-i+1+1 ≤ T.V-u+1 by omega)
  rw [mul_add,mul_one] at hh
  exact hh

lemma SqCgTower_decay (ht : 2 ≤ T.t) (hF : 3 ≤ T.F) (hu : u < i) (hi : i < T.V) :
    (T.R i + T.R i)*T.t^2 ≤ T.R u := by
  rw [T.R_eq,T.R_eq,← mul_two,mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ T.t^T.exponent i * (T.t*T.t^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = T.t^(T.exponent i + 3) := by rw [pow_add,← pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right (by omega)
      ((Nat.add_le_add_left hF _).trans (SqCgTower_gap hu hi))

lemma SqCgDigitCost (ht : 2 ≤ T.t) (hF : 3 ≤ T.F) (hj : j < T.J)
    (w : T.Sample A d B j) (hu : u < T.index j w.2) :
    sqMLiftDigit T j u w * T.t^2 ≤ T.start u := by
  have hi := SqAnTower.index_valid hj w.2
  have hz : (w.1.2 w.2).val ≤ T.start (T.index j w.2) :=
    Nat.le_of_lt_succ (w.1.2 w.2).isLt
  have he : T.localStep j w.2 * (w.1.2 w.2).val ≤ T.R (T.index j w.2) :=
    (Nat.mul_le_mul_left _ hz).trans_eq (SqAnTower.start_mul hi.le)
  apply Nat.le_of_mul_le_mul_left _ (T.Q_pos u)
  rw [← mul_assoc,sqMLiftDigit_mul w hj hu.le,SqAnTower.start_mul (hu.trans hi).le]
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left he _)).trans (SqCgTower_decay ht hF hu hi)

theorem SqCgLiftDigit_late (ht : 2 ≤ T.t) (hF : 3 ≤ T.F) (hj : j < T.J)
    (w : T.Sample A d B j) (hu : u < T.index j w.2) :
    |((sqMLiftDigit T j u w:ℤ):ℝ)| * (T.t:ℝ)^2 ≤ SqAnScales T.Q T.R u 0 := by
  rw [SqCgScales_start (hu.trans (SqAnTower.index_valid hj w.2)).le,Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast SqCgDigitCost ht hF hj w hu

lemma SqCgNorm_lift (w : T.Sample A d B j) (hu : u ≤ T.index j w.2) :
    T.norm j u w = (sqMLiftDigit T j u w:ℤ) := by
  rw [T.norm_eq _ _ _ hu,sqMLiftDigit,Nat.cast_mul]
  rfl

theorem SqCgNorm_late (ht : 2 ≤ T.t) (hF : 3 ≤ T.F) (hj : j < T.J)
    (w : T.Sample A d B j) (hu : u < T.index j w.2) :
    |(T.norm j u w:ℝ)| * (T.t:ℝ)^2 ≤ SqAnScales T.Q T.R u 0 := by
  rw [SqCgNorm_lift w hu.le]
  exact SqCgLiftDigit_late ht hF hj w hu

end
end


section
open Finset

open scoped Classical BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R A : κ → ι → ℤ} {U V : ℝ}



def SqAnOperator (R : κ → ι → ℤ) (U : ℝ) : Prop :=
  ∀ x : ι → ℝ, (∑ j, SqAnDot (R j) x ^ 2) ≤ U * ∑ i, (x i)^2

theorem SqAnOperator_mono (h : SqAnOperator R U) (hu : U ≤ V) : SqAnOperator R V :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hu (sum_nonneg fun _ _ => sq_nonneg _))

theorem SqAnOperator_add (hR : SqAnOperator R U) (hA : SqAnOperator A V) :
    SqAnOperator (fun j i => R j i + A j i) (2*(U+V)) := by
  intro x
  have he (j : κ) : SqAnDot (fun i => R j i + A j i) x ^ 2 ≤
      2 * (SqAnDot (R j) x ^ 2 + SqAnDot (A j) x ^ 2) := by
    simp only [SqAnDot, add_smul,sum_add_distrib]
    nlinarith [sq_nonneg ((∑ i, R j i • x i) - (∑ i, A j i • x i))]
  refine (sum_le_sum (s:=univ) (fun j _ => he j)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  linarith [hR x,hA x]

theorem SqAnOperator_length (h : SqAnOperator R U) (hu : 0 ≤ U) (j : κ) :
    SqAnLength (R j) ≤ U := by
  let x (i : ι) := (R j i : ℝ)
  have he : SqAnDot (R j) x = SqPrSq x := by simp [SqAnDot_apply,SqPrSq,x,pow_two]
  have hl := (single_le_sum (s:=univ) (f:=fun a => SqAnDot (R a) x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (h x)
  rw [he,pow_two] at hl
  change _ ≤ U * SqPrSq x at hl
  refine (SqAnLength_sq (R j)).trans ?_
  rcases (SqPrSq_nonneg x).eq_or_lt with hh|hh
  · exact hh.ge.trans hu
  exact le_of_mul_le_mul_right hl hh

theorem SqAnOperator_transpose (h : SqAnOperator R U) (hu : 0 ≤ U) :
    SqAnOperator (fun i j => R j i) U := by
  intro y
  let x (i : ι) := SqAnDot (fun j => R j i) y
  have he : SqPrSq x = SqPrDot (fun j => SqAnDot (R j) x) y := by
    rw [← SqPrDot_self]
    simp only [SqPrDot,SqAnDot_apply,sum_mul]
    conv_lhs => arg 2; ext i; lhs; unfold x; rw [SqAnDot_apply]
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have hc := (SqPrDot_cs (fun j => SqAnDot (R j) x) y).trans
    (mul_le_mul_of_nonneg_right (h x) (SqPrSq_nonneg y))
  change _ ≤ U * SqPrSq x * SqPrSq y at hc
  rw [← he,pow_two,mul_right_comm U] at hc
  rcases (SqPrSq_nonneg x).eq_or_lt with hz|hz
  · exact hz.ge.trans (mul_nonneg hu (SqPrSq_nonneg _))
  exact le_of_mul_le_mul_right hc hz

noncomputable def SqAnDiagonal (f : κ ↪ ι) (Y : ℤ) (j : κ) (i : ι) : ℤ := if f j = i then Y else 0

noncomputable def SqAnShift (f : κ ↪ ι) (Y : ℤ) (A : κ → ι → ℤ) (j : κ) (i : ι) : ℤ :=
  SqAnDiagonal f Y j i + A j i

omit [Fintype κ] in
theorem SqAnDiagonal_dot (f : κ ↪ ι) (Y : ℤ) (j : κ) (x : ι → ℝ) :
    SqAnDot (SqAnDiagonal f Y j) x = Y * x (f j) := by
  simp [SqAnDot_apply,SqAnDiagonal,ite_mul]

theorem SqAnDiagonal_sum (f : κ ↪ ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ j, x (f j) ≤ ∑ i, x i := by
  rw [← sum_map univ f x]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hx i)

theorem SqAnDiagonal_op (f : κ ↪ ι) (Y : ℤ) :
    SqAnOperator (SqAnDiagonal f Y) ((Y:ℝ)^2) := by
  intro x
  simp only [SqAnDiagonal_dot,mul_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (SqAnDiagonal_sum f (fun i => (x i)^2) (fun _ => sq_nonneg _)) (sq_nonneg _)

theorem SqAnShift_op (f : κ ↪ ι) (Y : ℤ) (hA : SqAnOperator A U) :
    SqAnOperator (SqAnShift f Y A) (2*((Y:ℝ)^2+U)) :=
  SqAnOperator_add (SqAnDiagonal_op f Y) hA


end





section
open Matrix Finset

section
variable {ι κ J : Type*}

theorem SqTwSq_split [Fintype ι] [Fintype κ] (x : ι ⊕ κ → ℝ) :
    SqPrSq x = SqPrSq (x ∘ Sum.inl) + SqPrSq (x ∘ Sum.inr) := by
  simp only [SqPrSq, Fintype.sum_sum_type, Function.comp_apply]

theorem SqTwSq_pair [Fintype ι] [Fintype κ] (x : ι → ℝ) (y : κ → ℝ) :
    SqPrSq (Sum.elim x y) = SqPrSq x + SqPrSq y := by
  rw [SqTwSq_split, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem SqTwSq_add [Fintype ι] (a b : ι → ℝ) :
    SqPrSq (a + b) ≤ 2 * (SqPrSq a + SqPrSq b) := by
  unfold SqPrSq
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [Pi.add_apply]
    nlinarith [sq_nonneg (a i - b i)]

theorem SqTwSq_sub [Fintype ι] (a b : ι → ℝ) :
    SqPrSq (a - b) ≤ 2 * (SqPrSq a + SqPrSq b) := by
  simpa only [sub_eq_add_neg, SqPrSq, Pi.neg_apply, neg_sq] using SqTwSq_add a (-b)

theorem SqTwSq_from_add [Fintype ι] (a b : ι → ℝ) :
    SqPrSq b ≤ 2 * (SqPrSq (a+b) + SqPrSq a) := by
  simpa only [add_sub_cancel_left] using SqTwSq_sub (a+b) a


noncomputable def SqTwAction [Fintype κ] (A : Matrix ι κ ℤ) (x : κ → ℝ) : ι → ℝ :=
  fun i => SqAnDot (A i) x

theorem SqTwAction_cast [Fintype κ] (A : Matrix ι κ ℤ) (x : κ → ℝ) :
    SqTwAction A x = A.map (Int.castRingHom ℝ) *ᵥ x := by
  ext i
  simp [SqTwAction, SqAnDot_apply, mulVec, dotProduct]

theorem SqTwAction_mul [Fintype κ] [Fintype J] (A : Matrix ι κ ℤ)
    (D : Matrix κ J ℤ) (x : J → ℝ) :
    SqTwAction A (SqTwAction D x) = SqTwAction (A * D) x := by
  simp only [SqTwAction_cast, mulVec_mulVec]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

theorem SqTwAction_scale [Fintype ι] [DecidableEq ι] (d : ℤ) (x : ι → ℝ) :
    SqTwAction (d • (1 : Matrix ι ι ℤ)) x = fun i => (d : ℝ) * x i := by
  ext i
  simp only [SqTwAction, SqAnDot_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [ite_mul]

theorem SqTwAction_solve [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}
    (hA : A.det ≠ 0) : Function.Surjective (SqTwAction A) := by
  have hd : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hA
  intro b
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)) b
  exact ⟨x, by rw [SqTwAction_cast, hx]⟩

theorem SqTwAction_adjoin [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ)
    (B : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) (x : ι ⊕ κ → ℝ) :
    SqTwAction (SqTwAdjoin A B D) x = Sum.elim
      (SqTwAction A (x ∘ Sum.inl))
      (SqTwAction B (x ∘ Sum.inl) + SqTwAction D (x ∘ Sum.inr)) := by
  funext i
  cases i <;> simp [SqTwAction, SqTwAdjoin, SqAnDot_apply, Fintype.sum_sum_type]

theorem SqTwAction_id [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    SqTwAction (1 : Matrix ι ι ℤ) x = x := by
  simpa using SqTwAction_scale 1 x


def SqTwLower [Fintype ι] [Fintype κ] (A : Matrix ι κ ℤ) (V : ℝ) : Prop :=
  ∀ x, SqPrSq x ≤ V * SqPrSq (SqTwAction A x)

structure SqTwBound [Fintype ι] (A : Matrix ι ι ℤ) (U V : ℝ) : Prop where
  up_one : 1 ≤ U
  inv_one : 1 ≤ V
  upper : SqAnOperator A U
  lower : SqTwLower A V

variable [Fintype ι] {A : Matrix ι ι ℤ}
  {U V U' V' : ℝ}

theorem SqTwBound_mono (h : SqTwBound A U V) (hu : U ≤ U') (hv : V ≤ V') :
    SqTwBound A U' V' :=
  ⟨h.up_one.trans hu, h.inv_one.trans hv, SqAnOperator_mono h.upper hu,
    fun x => (h.lower x).trans (mul_le_mul_of_nonneg_right hv (SqPrSq_nonneg _))⟩

theorem SqTwBound_upper (h : SqTwBound A U V) (x : ι → ℝ) :
    SqPrSq (SqTwAction A x) ≤ U * SqPrSq x := h.upper x

theorem SqTwOperator_neg {J : Type*} [Fintype J] {B : Matrix J ι ℤ}
    (h : SqAnOperator B U) : SqAnOperator (-B) U := by
  intro x
  simpa only [SqAnDot_apply, Matrix.neg_apply, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, neg_sq] using h x

theorem SqTwBound_id [DecidableEq ι] :
    SqTwBound (1 : Matrix ι ι ℤ) 1 1 := by
  refine ⟨le_rfl, le_rfl, fun x => ?_, fun x => ?_⟩
  · change SqPrSq (SqTwAction 1 x) ≤ 1 * SqPrSq x
    rw [SqTwAction_id, one_mul]
  · rw [SqTwAction_id, one_mul]

variable [Fintype κ]


theorem SqTwBound_calc {a b d f X Y C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ C)
    (hf : X ≤ V * a) (hg : Y ≤ V' * d) (hd : d ≤ 2 * (b + f))
    (hk : f ≤ C * X) (hv : 1 ≤ V) (hv' : 1 ≤ V') :
    X + Y ≤ V * (1 + 2 * V' * (1 + C)) * (a + b) := by
  have v0 : 0 ≤ V := by linarith
  have v'0 : 0 ≤ V' := by linarith
  have hn := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hk) (by norm_num))) v'0
  calc
    _ ≤ X + V' * (2 * (b + C * X)) := add_le_add le_rfl (hg.trans hn)
    _ ≤ V*a + V' * (2 * (b + C * (V*a))) := by gcongr
    _ = V * (1 + 2*V'*C) * a + 2*V' * b := by ring
    _ ≤ V * (1 + 2*V'*(1+C)) * a + V * (1 + 2*V'*(1+C)) * b := by
      apply add_le_add
      · gcongr
        linarith
      · apply mul_le_mul_of_nonneg_right _ hb
        exact (show 2*V' ≤ 1 + 2*V'*(1+C) by nlinarith).trans
          (le_mul_of_one_le_left (by positivity) hv)
    _ = _ := by ring



theorem SqTwBound_adjoin {B : Matrix κ ι ℤ} {D : Matrix κ κ ℤ} {C : ℝ}
    (h : SqTwBound A U V) (hd : SqTwBound D U' V') (hb : SqAnOperator B C)
    (hc : 0 ≤ C) :
    SqTwBound (SqTwAdjoin A B D) (U + 2*(C+U')) (V * (1 + 2*V'*(1+C))) := by
  have hu := h.up_one
  have hv := h.inv_one
  have hu' := hd.up_one
  have hv' := hd.inv_one
  refine ⟨by linarith, one_le_mul_of_one_le_of_one_le hv (by
    have : 0 ≤ V' := by linarith
    exact le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
  · intro x
    change SqPrSq (SqTwAction (SqTwAdjoin A B D) x) ≤ _ * SqPrSq x
    rw [SqTwAction_adjoin, SqTwSq_pair, SqTwSq_split x]
    let a := x ∘ Sum.inl
    let b := x ∘ Sum.inr
    have hk : SqPrSq (SqTwAction B a) ≤ C * SqPrSq a := hb a
    refine le_trans (add_le_add (SqTwBound_upper h a)
      ((SqTwSq_add _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add hk (SqTwBound_upper hd b)) (by norm_num)))) ?_
    have ha := SqPrSq_nonneg a
    have hb' := SqPrSq_nonneg b
    change U * SqPrSq a + 2 * (C * SqPrSq a + U' * SqPrSq b) ≤
      (U + 2 * (C + U')) * (SqPrSq a + SqPrSq b)
    nlinarith [mul_nonneg (show 0 ≤ U by linarith) hb',
      mul_nonneg (show 0 ≤ U' by linarith) ha, mul_nonneg hc hb']
  · intro x
    rw [SqTwAction_adjoin, SqTwSq_pair, SqTwSq_split x]
    exact SqTwBound_calc (SqPrSq_nonneg _) (SqPrSq_nonneg _) hc (h.lower _) (hd.lower _) (SqTwSq_from_add _ _) (hb _) hv hv'

end
end




section
open Matrix Finset


theorem SqTwDet_abs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {Y : ℕ}
    (h : ∀ i j, |A i j| ≤ (Y : ℤ)) :
    |A.det| ≤ (n.factorial : ℤ) * (Y : ℤ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [det_succ_column_zero]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans
      (sum_le_sum (g := fun _ => (Y : ℤ) * (n.factorial * (Y : ℤ)^n)) ?_) ?_)
    · intro i _
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact mul_le_mul (h i 0) (ih _ (fun j k => h _ _)) (abs_nonneg _) (by positivity)
    · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.factorial_succ]
      push_cast
      exact le_of_eq (by ring)

theorem SqTwDigit_adj {n y p : ℕ} (hy : 0 < y)
    (i j : Fin (n+1)) :
    |(SqTwDigit n y p).adjugate i j| ≤ (n.factorial : ℤ) * (y : ℤ)^n := by
  rw [adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  apply SqTwDet_abs
  intro k l
  rw [submatrix_apply, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (SqTwDigit_entry _ _ _ hy _ _)


theorem SqTwOperator_entry {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) {Y : ℝ}
    (h : ∀ i j, |(A i j : ℝ)| ≤ Y) :
    SqAnOperator A ((Fintype.card ι * Y)^2) := by
  intro x
  have he (i : ι) : SqAnDot (A i) x ^ 2 ≤
      Fintype.card ι * Y^2 * SqPrSq x := by
    have hu : SqPrSq (fun j => (A i j : ℝ)) ≤ Fintype.card ι * Y^2 := by
      refine (sum_le_sum (s := univ) (g := fun _ => Y^2) ?_).trans ?_
      · intro j _
        exact sq_le_sq.mpr ((h i j).trans (le_abs_self _))
      · simp
    rw [SqAnDot_apply]
    exact (SqPrDot_cs _ _).trans (mul_le_mul_of_nonneg_right hu (SqPrSq_nonneg x))
  refine (sum_le_sum (s := univ) fun i _ => he i).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]
  change _ ≤ _ * SqPrSq x
  exact le_of_eq (by ring)

def SqTwDigitConst (n : ℕ) : ℕ := (n+1) * n.factorial * 2^(n+1)

theorem SqTwDigitConst_pos (n : ℕ) : 0 < SqTwDigitConst n :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.factorial_pos n)) (by positivity)

theorem SqTwDigit_lower {n y p : ℕ} (hy : 0 < y) (hp : 0 < p)
    (hb : p < y ^ (n + 1)) (he : y ^ (n+1) ≤ 2 ^ (n+1) * p)
    (x : Fin (n+1) → ℝ) :
    (y:ℝ)^2 * SqPrSq x ≤ (SqTwDigitConst n:ℝ)^2 * SqPrSq (SqTwAction (SqTwDigit n y p) x) := by
  let A := SqTwDigit n y p
  have hentry (i j) : |(A.adjugate i j : ℝ)| ≤
      (n.factorial : ℝ) * (y : ℝ)^n := by
    exact_mod_cast SqTwDigit_adj (p := p) hy i j
  have h := SqTwOperator_entry A.adjugate hentry (SqTwAction A x)
  change SqPrSq (SqTwAction A.adjugate (SqTwAction A x)) ≤
    (Fintype.card (Fin (n+1)) * (n.factorial * (y:ℝ)^n))^2 * SqPrSq (SqTwAction A x) at h
  have hd : A.det = (p : ℤ) := SqTwDigit_det n y p hy hb
  rw [SqTwAction_mul, adjugate_mul, SqTwAction_scale, SqPrSq_scale, hd,
    Int.cast_natCast, Fintype.card_fin] at h
  have hle : (y:ℝ) * ((↑(n+1:ℕ) : ℝ) * (n.factorial * (y:ℝ)^n)) ≤
      p * (SqTwDigitConst n:ℝ) := by
    have he' : (y:ℝ)^(n+1) ≤ 2^(n+1) * (p:ℝ) := by exact_mod_cast he
    unfold SqTwDigitConst
    push_cast
    calc
      _ = ((n:ℝ) + 1) * n.factorial * (y:ℝ)^(n+1) := by ring
      _ ≤ ((n:ℝ) + 1) * n.factorial * (2^(n+1) * (p:ℝ)) := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (p:ℝ)^2 by positivity)
  calc
    _ = (y:ℝ)^2 * ((p:ℝ)^2 * SqPrSq x) := by ring
    _ ≤ (y:ℝ)^2 * (((↑(n+1:ℕ) : ℝ) * (n.factorial * (y:ℝ)^n))^2 *
        SqPrSq (SqTwAction A x)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ((y:ℝ) * ((↑(n+1:ℕ) : ℝ) * (n.factorial * (y:ℝ)^n)))^2 *
        SqPrSq (SqTwAction A x) := by ring
    _ ≤ ((p : ℝ) * (SqTwDigitConst n:ℝ))^2 * SqPrSq (SqTwAction A x) := by
      have := SqPrSq_nonneg (SqTwAction A x)
      gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem SqTwDigit_bound {n y p : ℕ} {Y : ℝ} (hy : 0 < y) (hp : 0 < p)
    (hb : p < y ^ (n + 1)) (he : y ^ (n+1) ≤ 2 ^ (n+1) * p)
    (hu : (y:ℝ) ≤ Y) :
    SqTwBound (SqTwDigit n y p) ((((n:ℝ)+1)*Y)^2) ((SqTwDigitConst n:ℝ)^2) := by
  have h₁ : 1 ≤ (y:ℝ) := by exact_mod_cast hy
  have h₂ : 1 ≤ (SqTwDigitConst n:ℝ) := by exact_mod_cast SqTwDigitConst_pos n
  refine ⟨one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) (h₁.trans hu)),
    one_le_pow₀ h₂, ?_, ?_⟩
  · rw [show (n:ℝ) + 1 = (Fintype.card (Fin (n+1)) : ℝ) by simp]
    apply SqTwOperator_entry
    intro i j
    refine le_trans ?_ hu
    have hi := Int.ofNat_le.mpr (SqTwDigit_entry n y p hy i j)
    rw [Int.natCast_natAbs] at hi
    exact_mod_cast hi
  · intro x
    exact (le_mul_of_one_le_left (SqPrSq_nonneg x) (one_le_pow₀ h₁)).trans
      (SqTwDigit_lower hy hp hb he x)

section
variable {J P : Type*} [Fintype J] [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
theorem SqTwSq_prod (x : J × P → ℝ) :
    SqPrSq x = ∑ i : P, SqPrSq (fun j => x (j,i)) := by
  simp only [SqPrSq, Fintype.sum_prod_type_right]

theorem SqTwBlock_action (A : P → Matrix J J ℤ) (x : J × P → ℝ) (i : P) :
    (fun j => SqTwAction (blockDiagonal A) x (j,i)) =
      SqTwAction (A i) (fun j => x (j,i)) := by
  funext j
  simp [SqTwAction, SqAnDot_apply, Fintype.sum_prod_type, blockDiagonal_apply', ite_mul]

theorem SqTwBlock_bound {U V : ℝ} {A : P → Matrix J J ℤ} (hu : 1 ≤ U) (hv : 1 ≤ V)
    (h : ∀ i, SqTwBound (A i) U V) : SqTwBound (blockDiagonal A) U V := by
  refine ⟨hu,hv,?_,?_⟩
  · intro x
    change SqPrSq (SqTwAction (blockDiagonal A) x) ≤ U * SqPrSq x
    rw [SqTwSq_prod, SqTwSq_prod x, mul_sum]
    exact sum_le_sum fun i _ => by rw [SqTwBlock_action]; exact (h i).upper _
  · intro x
    rw [SqTwSq_prod, SqTwSq_prod (SqTwAction _ _), mul_sum]
    exact sum_le_sum fun i _ => by rw [SqTwBlock_action]; exact (h i).lower _

theorem SqTwChains_bound {p y : P → ℕ} {n : ℕ} {Y : ℝ} (hY : 1 ≤ Y)
    (hy : ∀ i, 0 < y i) (hp : ∀ i, 0 < p i)
    (hb : ∀ i, p i < y i ^ (n+1)) (he : ∀ i, y i ^ (n+1) ≤ 2 ^ (n+1) * p i)
    (hu : ∀ i, (y i:ℝ) ≤ Y) :
    SqTwBound (SqTwChains p y n) ((((n:ℝ)+1)*Y)^2) ((SqTwDigitConst n:ℝ)^2) := by
  have h₂ : 1 ≤ (SqTwDigitConst n:ℝ) := by exact_mod_cast SqTwDigitConst_pos n
  exact SqTwBlock_bound (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) hY))
    (one_le_pow₀ h₂) (fun i => SqTwDigit_bound (hy i) (hp i) (hb i) (he i) (hu i))

end
end
