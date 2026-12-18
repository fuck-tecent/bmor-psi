import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part030
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part025
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.SevenFinish

-- PreSingle
section
open Finset Real Filter NumberField CMGold
open scoped Classical
namespace Seven
noncomputable section
namespace Aux
open ConeSelection WedgeGrid

def stepW (i : ℕ) := ⌈exp ((2:ℝ)^i)⌉₊
def stepR (i : ℕ) := ⌈exp (((2:ℝ)^i)^4)⌉₊

variable {Y n i : ℕ} {z : O} {ε δ c C t : ℝ}

structure StepData (q : FiberShell (freezeStep Y) z ε δ c C t) (n i : ℕ) [Fintype (Γ n)] : Prop where
  small : stepW i ≤ stepR i
  budget : (stepR i:ℝ)^2400 ≤ t
  tail : ((stepW i:ℝ)^5)^2400 ≤ t
  size : ∀ {M : ℕ} {J : Finset (Ideal O)}, J ⊆ q.selGood M →
    (∀ P∈J,log (Ideal.absNorm P) ≤ stepLog (i+1)) →
    stepMass J ≤ (stepW i:ℝ)^5 ∧ exp (-((2:ℝ)^i)) ≤ primeDensity J ∧
    (∀ P∈J,Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed) ∧
    (J.card:ℝ)+1 ≤ exp (2*stepLog (i+1))
  single : ∀ {M : ℕ} {W A : Finset (Ideal O)}, Disjoint W A → W ∪ A ⊆ q.selGood M →
    (∀ P∈W∪A,log (Ideal.absNorm P) ≤ stepLog (i+1)) →
    (∀ P∈A,stepLog i ≤ log (Ideal.absNorm P)) →
    ∀ {a : ℝ} {u v j : Fin 6}, 1/(stepW i:ℝ) ≤ a → Gate.Ready q n u v j a (stepW i) →
    |(∑ x, q.selMask n (inner t) (W ∪ A) j x * ‖auxGate q n u v j a x‖^2) -
      primeDensity A * (∑ x, q.selMask n (inner t) W j x * ‖auxGate q n u v j a x‖^2)| ≤
      exp (-5*((2:ℝ)^i)^4)*totalMass (q.F n)*q.density

lemma stepW_left (i : ℕ) : exp ((2:ℝ)^i) ≤ (stepW i:ℝ) := Nat.le_ceil _
lemma stepR_left (i : ℕ) : exp (((2:ℝ)^i)^4) ≤ (stepR i:ℝ) := Nat.le_ceil _

private lemma ceil_exp {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊:ℝ) ≤ exp (x+1) := by
  refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
  rw [exp_add]
  nlinarith only [Real.add_one_le_exp 1,Real.add_one_le_exp x,hx,exp_pos x]

lemma stepW_right (i : ℕ) : (stepW i:ℝ) ≤ exp ((2:ℝ)^i+1) := ceil_exp (by positivity)
lemma stepR_right (i : ℕ) : (stepR i:ℝ) ≤ exp (((2:ℝ)^i)^4+1) := ceil_exp (by positivity)

private lemma step_r_eq (i : ℕ) : stepR i = screenRadius ((2^i)^4) := by
  simp only [stepR,screenRadius,Nat.cast_pow,Nat.cast_ofNat]

private lemma step_budget (hi : 100 ≤ (2:ℝ)^i) (ht : 1 ≤ t)
    (h : stepLog i ≤ (log (t^100))^2) : (stepR i:ℝ)^2400 ≤ t := by
  have hv : 1 ≤ (2:ℝ)^i := by linarith
  have he : (100:ℕ) ≤ (2^i)^4 := by
    exact_mod_cast hi.trans (le_self_pow₀ hv (by decide : 4 ≠ 0))
  rw [stepLog_pow] at h
  rw [step_r_eq]
  refine (layer_budget he ht ?_).2
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  exact le_trans (pow_le_pow_right₀ hv (by decide : 4*1000 ≤ 10000)) h

private lemma step_sqrt {v a r : ℝ} (hv : 100000 ≤ v) (hr : 0 < r)
    (hr' : r ≤ exp (v^4+1)) (ha : v^10000 ≤ a) : exp (-sqrt a) ≤ 1/(2*r^40026) := by
  have h₁ : 1 ≤ v := by linarith
  have hs : v^5 ≤ sqrt a := by
    rw [← sqrt_sq (show 0 ≤ v^5 by positivity)]
    exact Real.sqrt_le_sqrt (le_trans (by rw [← pow_mul])
      ((pow_le_pow_right₀ h₁ (by decide : 5*2 ≤ 10000)).trans ha))
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul h₂ (pow_le_pow_left₀ hr.le hr' 40026) (by positivity)
    (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
  linarith only [hs,one_le_pow₀ (n:=4) h₁,
    mul_le_mul_of_nonneg_right hv (show 0 ≤ v^4 by positivity)]

private lemma budgets {v w r : ℝ} (hv : 100 ≤ v) (hw : exp v ≤ w)
    (hw' : w ≤ exp (v+1)) (hr : exp (v^4) ≤ r) :
    w ≤ r ∧ w^5 ≤ r ∧ (∀ θ : ℝ,1/w ≤ θ → 1/r ≤ θ/4 ∧ 1 ≤ (θ/4)^10*r) ∧
    20*w^32/r^10 ≤ exp (-5*v^4) := by
  have h₁ : 1 ≤ v := by linarith
  have h₂ : 100*v ≤ v^4 := by
    apply (mul_le_mul_of_nonneg_right hv (show 0 ≤ v by linarith)).trans
    rw [← sq]
    exact pow_le_pow_right₀ h₁ (by decide)
  have hw₀ : 1 ≤ w := by linarith only [hv,hw,add_one_le_exp v]
  have hw₁ : 0 < w := zero_lt_one.trans_le hw₀
  have hr₀ : 0 < r := (exp_pos _).trans_le hr
  have hs : (4*w)^10 ≤ r := by
    have h₃ : 4 ≤ exp 3 := by linarith [add_one_le_exp 3]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul h₃ hw' hw₁.le (exp_pos _).le) 10).trans
      (le_trans ?_ hr)
    rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    linarith
  have h₄ := (le_self_pow₀ (by linarith : 1 ≤ 4*w) (by decide : 10 ≠ 0)).trans hs
  refine ⟨by linarith,?_,?_,?_⟩
  · exact (pow_le_pow_right₀ hw₀ (by decide : 5 ≤ 10)).trans
      ((pow_le_pow_left₀ hw₁.le (by linarith : w ≤ 4*w) 10).trans hs)
  · intro θ h
    have hp : 0 < θ := (one_div_pos.mpr hw₁).trans_le h
    have ht : 1/(4*w) ≤ θ/4 := by rw [mul_comm,← div_div]; gcongr
    refine ⟨(one_div_le_one_div_of_le (by positivity) h₄).trans ht,?_⟩
    rw [← div_le_iff₀ hr₀]
    refine (one_div_le_one_div_of_le (by positivity) hs).trans ?_
    rw [← one_pow 10,← div_pow]
    exact pow_le_pow_left₀ (by positivity) ht _
  · have h₅ : 20 ≤ exp 19 := by linarith [add_one_le_exp 19]
    have hh : 20*w^32/r^10 ≤ exp 19 * exp (v+1)^32 / exp (v^4)^10 := by gcongr
    apply hh.trans
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_sub,exp_le_exp]
    push_cast
    linarith

private lemma poly_room (k : ℕ) (D : ℝ) :
    ∀ᶠ v : ℝ in atTop, D*v^k ≤ exp (v/4) := by
  filter_upwards [((tendsto_exp_div_pow_atTop k).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<4))).eventually
      (eventually_ge_atTop (D*4^k)),eventually_gt_atTop (0:ℝ)] with v h hv
  change D*4^k ≤ exp (v/4)/(v/4)^k at h
  rw [le_div_iff₀ (by positivity),mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num)] at h
  exact h

private lemma stepTop : Tendsto (fun i : ℕ => (2:ℝ)^i) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private lemma nextTop : Tendsto (fun i : ℕ => 2*stepLog (i+1)) atTop atTop := by
  simp only [stepLog_pow]
  exact (((tendsto_pow_atTop (by decide : 10000 ≠ 0)).comp
    (stepTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop (by norm_num : (0:ℝ)<2))

private lemma next_budget :
    ∀ᶠ i : ℕ in atTop, 2*stepLog (i+1) ≤ exp (((2:ℝ)^i)/4) := by
  filter_upwards [stepTop.eventually (poly_room 10000 (2*2^10000))] with i hi
  rw [stepLog_pow,pow_succ' (2:ℝ) i,mul_pow,← mul_assoc]
  exact hi

private lemma step_sqrt_bound (hv : 100000 ≤ (2:ℝ)^i) {a : ℝ} (ha : stepLog i ≤ a) :
    exp (-sqrt a) ≤ 1/(2*(stepR i:ℝ)^40026) := by
  rw [stepLog_pow] at ha
  exact step_sqrt hv ((exp_pos _).trans_le (stepR_left i)) (stepR_right i) ha



private lemma step_mertens :
    ∀ᶠ i : ℕ in atTop, ∀ J : Finset (Ideal O), (∀ P ∈ J,Prime P) →
    (∀ P ∈ J,log (Ideal.absNorm P) ≤ stepLog (i+1)) →
    stepMass J ≤ ((2:ℝ)^i)/2 := by
  obtain ⟨B,_,hB⟩ := mertens_all_powers K
  filter_upwards [nextTop.eventually hB,next_budget,stepTop.eventually (eventually_ge_atTop (4*B))]
    with i hi h h' J hp hj
  have h₁ := (abs_le.mp (show |(∑ n ∈ Finset.Icc 1
    ⌊exp (2*stepLog (i+1))⌋₊, mertensCoeff K n / (n:ℝ)) -
    log (2*stepLog (i+1))| ≤ B from hi)).2
  have hx := stepLog_pos (i+1)
  have he : J = prior J (2*stepLog (i+1)) := by
    exact (filter_true_of_mem (fun P hP =>
      (hj P hP).trans_lt (by linarith only [hx] : stepLog (i+1) < 2*stepLog (i+1)))).symm
  rw [he,stepMass]
  refine (prefix_weight J hp _).trans ?_
  have hh := (log_le_iff_le_exp (show 0 < 2*stepLog (i+1) by positivity)).mpr h
  linarith only [h₁,h',hh]

private lemma step_card :
    ∀ᶠ i : ℕ in atTop, ∀ J : Finset (Ideal O), (∀ P ∈ J,Prime P) →
    (∀ P ∈ J,log (Ideal.absNorm P) ≤ stepLog (i+1)) →
    (J.card:ℝ)+1 ≤ exp (2*stepLog (i+1)) ∧ (J.card:ℝ)*36 ≤ exp (2*stepLog (i+1)) := by
  filter_upwards [nextTop.eventually Window.sample_card,nextTop.eventually
    (eventually_ge_atTop 1)] with i h hi J hp hj
  have hh := h J (fun P hP => ⟨hp P hP,(hj P hP).trans (by rw [mul_div_cancel_left₀ _
    (by norm_num)])⟩)
  exact ⟨by linarith only [hh,hi,add_one_le_exp (2*stepLog (i+1))],hh⟩

private lemma radius_top : Tendsto (fun i : ℕ => (stepR i:ℝ)) atTop atTop :=
  tendsto_atTop_mono stepR_left (tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp stepTop))

private lemma step_prepared : ∀ᶠ i : ℕ in atTop,(stepR i:ℝ)^20 ≤ exp (stepW i) := by
  filter_upwards [stepTop.eventually (poly_room 4 40),stepTop.eventually (eventually_ge_atTop 1)]
    with i hi hv
  refine (pow_le_pow_left₀ (by positivity) (stepR_right i) 20).trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  apply le_trans _ (stepW_left i)
  apply le_trans _ (exp_le_exp.mpr (show ((2:ℝ)^i)/4 ≤ (2:ℝ)^i by linarith))
  linarith only [hi,one_le_pow₀ (n:=4) hv]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem step_data :
    ∀ᶠ i₀ : ℕ in atTop, ∀ {z : O}, z ≠ 0 → ∀ {Y : ℕ}, nrm z ≤ Y →
    ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → ∀ c C : ℝ, ∀ᶠ t : ℝ in atTop,
    ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (b : UnitGridChoice q)
      {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ i ≥ i₀, stepLog i ≤ (log (t^100))^2 →
      StepData q n i := by
  obtain ⟨i₁,hi₁⟩ := eventually_atTop.mp (step_mertens.and (step_card.and
    (step_prepared.and (next_budget.and
    ((stepTop.eventually (eventually_ge_atTop 100000)).and
    ((radius_top.eventually (eventually_ge_atTop 20000)).and
      (radius_top.eventually (eventually_ge_atTop (Window.collisionCost 20000)))))))))
  filter_upwards [eventually_ge_atTop i₁] with i₀ hi₀ z hz Y hY ε δ he he' hδ c C
  filter_upwards [eventually_ge_atTop (1:ℝ),Window.unit_screen hz hY,
    screen_single (freezeStep Y) z he he' hδ c C] with t ht hu hs q b n inst hn i hi h
  obtain ⟨hM,hJ,hp,hb,hv,hr,hc⟩ := hi₁ i (hi₀.trans hi)
  have hv' : 100 ≤ (2:ℝ)^i := by linarith
  have hr' : 100 ≤ stepR i := Nat.cast_le (α:=ℝ) |>.mp (by push_cast; linarith)
  have hr₀ : 1 ≤ (stepR i:ℝ) := by linarith
  have hw₀ : 1 ≤ (stepW i:ℝ) := one_le_exp (by positivity) |>.trans (stepW_left i)
  have hw₁ : 0 < (stepW i:ℝ) := zero_lt_one.trans_le hw₀
  have hrt := step_budget hv' ht h
  obtain ⟨hwr,hwr',hθ,he₁⟩ := budgets hv' (stepW_left i) (stepW_right i) (stepR_left i)
  have h₂ : 2*stepLog (i+1) ≤ stepR i := hb.trans
    ((exp_le_exp.mpr (by linarith : (2:ℝ)^i/4 ≤ (2:ℝ)^i)).trans ((stepW_left i).trans hwr))
  have h₃ : stepLog (i+1) ≤ t := (show stepLog (i+1) ≤ (stepR i:ℝ) by
    linarith only [h₂,hr₀]).trans ((le_self_pow₀ hr₀ (by decide : 2400 ≠ 0)).trans hrt)
  have hmain {M : ℕ} {J : Finset (Ideal O)} (hj : J ⊆ q.selGood M)
      (hupp : ∀ P∈J,log (Ideal.absNorm P) ≤ stepLog (i+1)) :
      stepMass J ≤ (stepW i:ℝ)^5 ∧ exp (-((2:ℝ)^i)) ≤ primeDensity J ∧
      (∀ P∈J,Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed) ∧
      (J.card:ℝ)+1 ≤ exp (2*stepLog (i+1)) := by
    have hJp (P) (hP : P ∈ J) := (q.selGood_properties (hj hP)).1
    have h₁ := hM J hJp hupp
    refine ⟨h₁.trans (le_trans ?_ (le_self_pow₀ hw₀ (by decide : 5 ≠ 0))),
      le_trans (exp_le_exp.mpr ?_) (density_lower hJp),?_,(hJ J hJp hupp).1⟩
    · exact le_trans (by linarith only [hv,add_one_le_exp ((2:ℝ)^i)]) (stepW_left i)
    · unfold stepMass at h₁
      linarith only [h₁]
    · intro P hP
      exact ⟨hJp _ hP,(log_le_iff_le_exp
        (Nat.cast_pos.mpr (absNorm_pos (hJp _ hP).ne_zero))).mp ((hupp P hP).trans h₃),
        (mem_sdiff.mp (mem_filter.mp (hj hP)).1).2⟩
  refine ⟨Nat.cast_le.mp hwr,hrt,(pow_le_pow_left₀ (by positivity) hwr' _).trans hrt,
    hmain,?_⟩
  intro M W A hd hj hupp hlow a u v j ha ready
  obtain ⟨hm,_,hf,_⟩ := hmain hj hupp
  obtain ⟨hθ₁,hθ₂⟩ := hθ a ha
  have hAc : (A.card:ℝ)*36 ≤ exp (stepR i) :=
    (hJ A (fun _ hP => (hf _ (mem_union_right _ hP)).1)
      (fun _ hP => hupp _ (mem_union_right _ hP))).2.trans (exp_le_exp.mpr h₂)
  have hA : A ⊆ q.selGood M := fun _ hP => hj (mem_union_right _ hP)
  have hτ := hu q j _ hr hc hrt hθ₁ hθ₂ hA
    hAc (fun _ hP => step_sqrt_bound hv (hlow _ hP))
    ready.edge (ready.prepared (Nat.cast_le.mp hwr) hp)
  apply (hs q b hn hr' hrt hd hf (hm.trans
    (hwr'.trans (le_self_pow₀ hr₀ (by decide : 8 ≠ 0)))) j (pow_pos hw₁ 32) _ hτ).trans
  rw [div_eq_mul_inv,mul_right_comm _ q.density,mul_right_comm _ (totalMass (q.F n)),
    ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he₁ ready.mass) ready.density.le

end Aux
end
end Seven
end

-- BlendGrid
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open WedgeGrid ConeSelection CMGold
namespace Sift

variable {m T h d n : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
  (q : ConeSelection m z ε δ c C T h S)

def places (n d : ℕ) := (slideCell h (d+d) q.n).image (gridMap n)

def localMass (d : ℕ) (f : Γ n → ℂ) (x : Γ n) : ℝ :=
  if x ∈ places q n d then ‖f x‖^2 else 0

def pattern (n d : ℕ) (j : Fin 6) (P : Ideal O) (x : Γ n) : Prop :=
  ∃ y ∈ slideCell h (d+d) q.n, gridMap n y = x ∧ y + shiftedPosition z q.b₀ j ∈ P

lemma hit_eq (n d : ℕ) (j : Fin 6) (A : Finset (Ideal O)) (x : Γ n) :
    hits (pattern q n d j) A x = (q.selLarge n d A j x).card := by
  unfold hits selLarge
  congr 1
  exact filter_congr fun _ _ => Iff.rfl

lemma places_cover : q.selCenters d n ⊆ places q n d := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨y,?_,rfl⟩
  simpa only [sub_zero] using slideCell_sub (mem_filter.mp hy).1
    (by rw [ht_zero]; positivity : ht (0:O) ≤ d)

lemma localMass_nn (d : ℕ) (f : Γ n → ℂ) (x) : 0 ≤ localMass q d f x := by
  unfold localMass
  split <;> positivity

lemma localMass_le (d : ℕ) (f : Γ n → ℂ) (x) : localMass q d f x ≤ ‖f x‖^2 := by
  unfold localMass
  split
  · exact le_rfl
  · positivity

variable [Fintype (Γ n)]

lemma score_actual (hn : h+4*d<n) (j : Fin 6) (A : Finset (Ideal O)) (f : Γ n → ℂ) :
    score (localMass q d f) (alive (pattern q n d j) A) =
      ∑ x, q.selMask n d A j x * ‖f x‖^2 := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ places q n d
  · rw [localMass,ite_eq_left hx,alive]
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have he (P : Ideal O) : pattern q n d j P (gridMap n y) ↔
        y + shiftedPosition z q.b₀ j ∈ P := by
      refine ⟨?_,fun h => ⟨y,hy,rfl,h⟩⟩
      rintro ⟨y',hy',he,hP⟩
      exact (slideCell_inj q.n (by omega : h+2*(d+d)<n) hy' hy he) ▸ hP
    rw [q.selMask_val hn A j hy]
    simp only [he]
  rw [localMass,ite_eq_right hx,mul_zero,selMask,liftWeights,
    sum_eq_zero (fun y hy => ite_eq_right (fun h => hx (mem_image.mpr ⟨y,hy,h⟩))),zero_mul]

lemma score_inside {J f : Γ n → ℂ} {k : ℕ} {A : ℕ → Finset (Ideal O)} {j : Fin 6}
    (hJ : ∀ x ∈ places q n d,
      J x = ((∏ b ∈ range k, (1-((q.selLarge n d (A b) j x).card:ℝ)) : ℝ):ℂ)) :
    ∑ x ∈ places q n d, ‖J x * f x‖^2 =
      score (localMass q d f) (raw (pattern q n d j) A k) := by
  rw [score,← sum_subset (subset_univ (places q n d))
    (fun x _ hx => by rw [localMass,ite_eq_right hx,mul_zero])]
  refine sum_congr rfl fun x hx => ?_
  rw [hJ x hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    localMass,ite_eq_left hx,raw,← prod_pow]
  simp only [hit_eq]

end Sift

end Aux
end
end Seven
end

-- BlendStage
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open WedgeGrid ConeSelection CMGold
namespace Sift

variable {Y n i M l u b : ℕ} {z : O} {ε δ c C t a : ℝ}
  {q : FiberShell (freezeStep Y) z ε δ c C t} {e f j : Fin 6} [Fintype (Γ n)]

structure Stage (q : FiberShell (freezeStep Y) z ε δ c C t) (n : ℕ) [Fintype (Γ n)]
    (e f j : Fin 6) (a : ℝ) (i : ℕ) : Prop where
  data : StepData q n i
  ready : Gate.Ready q n e f j a (stepW i)
  low : 1/(stepW i:ℝ) ≤ a
  bounds : Budget ((2:ℝ)^i) (stepW i)
  room : gridSide δ (scaleT t)+4*inner t<n
  hit : ∀ (J : Finset (Ideal O)),
      (∀ P∈J, Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed) →
      stepMass J ≤ (stepW i:ℝ)^5 →
      (((q.selCenters (inner t) n).filter fun x =>
        (stepW i)^30 ≤ (q.selLarge n (inner t) J j x).card).card:ℝ) ≤
        exp (-((stepW i:ℝ)^25))*totalMass (q.F n)/q.density

lemma Stage.scarce (p : Stage q n e f j a i) {J : Finset (Ideal O)}
    (hJ : J ⊆ q.selGood M) (hn : ∀ P∈J, log (Ideal.absNorm P) ≤ stepLog (i+1)) :
    ∃ S : Finset (Γ n),
      (∀ x ∉ S, (hits (pattern q n (inner t) j) J x:ℝ) ≤ (stepW i:ℝ)^30) ∧
      (∑ x ∈ S,localMass q (inner t) (auxGate q n e f j a) x) ≤
        4*exp (-(stepW i:ℝ))*(totalMass (q.F n)*q.density) := by
  obtain ⟨hs,_,hp,_⟩ := p.data.size hJ hn
  let G := q.selLarge n (inner t) J j
  let S := univ.filter fun x => (stepW i)^30 ≤ (G x).card
  refine ⟨S,?_,?_⟩
  · intro x hx
    have h : (G x).card < (stepW i)^30 :=
      lt_of_not_ge fun hg => hx (mem_filter.mpr ⟨mem_univ _,hg⟩)
    rw [hit_eq]
    exact_mod_cast h.le
  have he : S ∩ q.selCenters (inner t) n = (q.selCenters (inner t) n).filter
      (fun x => (stepW i)^30 ≤ (G x).card) := by
    ext x
    simp [S,and_comm]
  have hh := p.ready.sparse S (by rw [he]; exact p.hit J hp hs)
  rw [← mul_assoc]
  exact (sum_le_sum fun x _ => localMass_le q _ _ x).trans hh

set_option maxHeartbeats 850000 in
set_option maxRecDepth 4096 in
lemma Stage.make (p : Stage q n e f j a i) {A : ℕ → Finset (Ideal O)}
    (hb : b+1 ≤ 2^i) (hd : Disjoint (seen A b) (A b)) (hμ : stepMass (A b) ≤ 1/4)
    (hJ : seen A (b+1) ⊆ q.selGood M)
    (hn : ∀ P ∈ seen A (b+1), log (Ideal.absNorm P) ≤ stepLog (i+1))
    (hl : ∀ P ∈ A b, stepLog i ≤ log (Ideal.absNorm P)) :
    Input (pattern q n (inner t) j) A b (localMass q (inner t) (auxGate q n e f j a))
      ((2:ℝ)^i) (stepW i) (totalMass (q.F n)*q.density) := by
  obtain ⟨_,hρ,hp,hu⟩ := p.data.size hJ hn
  refine ⟨p.bounds,by exact_mod_cast hb,hρ,?_,fun P hP =>
    (hp P (seen_sub A (by omega : b<b+1) hP)).1,hμ,?_,p.scarce hJ hn⟩
  · rw [stepLog_pow,pow_succ' (2:ℝ) i] at hu
    exact hu
  intro s hs t' ht'
  have hh : s ∪ t' ⊆ seen A (b+1) := by
    rw [seen_succ]
    exact union_subset_union hs ht'
  rw [score_actual q p.room,score_actual q p.room,← mul_assoc]
  exact p.data.single (hd.mono hs ht') (hh.trans hJ) (fun _ hP => hn _ (hh hP))
    (fun _ hP => hl _ (ht' hP)) p.low p.ready


private lemma credit_rate (k : ℕ) : ∀ᶠ v : ℝ in atTop, 4*(2*v)^k*v ≤ exp v/2 := by
  filter_upwards [(tendsto_exp_div_pow_atTop (k+1)).eventually
    (eventually_ge_atTop (8*(2:ℝ)^k)),eventually_gt_atTop (0:ℝ)] with v h hv
  rw [le_div_iff₀ (by positivity),pow_succ] at h
  rw [mul_pow,le_div_iff₀ (by norm_num)]
  exact (le_of_eq (by ring)).trans h

lemma budget_late : ∀ᶠ i : ℕ in atTop, Budget ((2:ℝ)^i) (stepW i) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  filter_upwards [h.eventually (credit_rate 10000),h.eventually
    (eventually_ge_atTop (100:ℝ))] with i hi hv
  refine ⟨hv,stepW_left _,(stepW_right i).trans (exp_le_exp.mpr (by linarith)),?_⟩
  exact hi.trans (div_le_div_of_nonneg_right (stepW_left i) (by norm_num))


end Sift

end Aux
end
end Seven
end

-- BlendOuter
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open ConeSelection WedgeGrid
namespace Sift

lemma Budget.tail {v w H : ℝ} (p : Budget v w) (h : 10 * H ≤ exp v) :
    exp H ^ 2 * (4 * exp (-w)) ≤ exp (-v) := by
  have hv := p.large
  have hw := p.lo
  have h₁ : 4 ≤ exp v := by linarith only [hv,add_one_le_exp v]
  have h₂ : 4*v ≤ exp v := by
    have h₃ : 1 + v/2 ≤ exp (v/2) := by linarith only [add_one_le_exp (v/2)]
    apply le_trans _ ((pow_le_pow_left₀ (by linarith) h₃ 2).trans_eq ?_)
    · nlinarith
    rw [← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
    (sq_nonneg _)).trans
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,Nat.cast_ofNat]
  linarith

variable {Y n i M : ℕ} {z : O} {ε δ c C t a H : ℝ}
  {q : FiberShell (freezeStep Y) z ε δ c C t} {e f j : Fin 6} [Fintype (Γ n)]

lemma Stage.outside (p : Stage q n e f j a i) (h : 10 * H ≤ exp ((2:ℝ)^i))
    {J : Γ n → ℂ} (hJ : ∀ x, ‖J x‖ ≤ exp H) {A : Finset (Ideal O)}
    (hA : A ⊆ q.selGood M) (hR : ∀ P∈A, log (Ideal.absNorm P) ≤ stepLog (i+1)) :
    (∑ x ∈ (places q n (inner t))ᶜ, ‖J x * auxGate q n e f j a x‖^2) ≤
      primeDensity A * (totalMass (q.F n)*q.density) := by
  have hM := p.ready.mass
  have hp := p.ready.density
  have he : (places q n (inner t))ᶜ ∩ q.selCenters (inner t) n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact mem_compl.mp (mem_inter.mp hx).1 (places_cover q (mem_inter.mp hx).2)
  have h₁ := p.ready.sparse (places q n (inner t))ᶜ (by
    rw [he,card_empty,Nat.cast_zero];positivity)
  have h₂ := (p.bounds.tail h).trans (p.data.size hA hR).2.1
  simp only [norm_mul,mul_pow]
  refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hJ x) 2) (sq_nonneg ‖auxGate q n e f j a x‖))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hM hp.le)))

end Sift

end Aux
end
end Seven
end

-- BlendRows
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open ConeSelection WedgeGrid
namespace Sift

variable {Y n k l u M b : ℕ} {z : O} {ε δ c C t a H D : ℝ}
  {q : FiberShell (freezeStep Y) z ε δ c C t} {e f j : Fin 6} [Fintype (Γ n)]
  {A : ℕ → Finset (Ideal O)} {ν : ℕ → ℕ}

structure Rows (A : ℕ → Finset (Ideal O)) (ν : ℕ → ℕ) (k l u : ℕ) (D : ℝ) : Prop where
  disjoint : (↑(range k) : Set ℕ).PairwiseDisjoint A
  sorted : MonotoneOn ν (↑(range k) : Set ℕ)
  valid : ∀ b < k, ν b ∈ Ico l u ∧ b+1 ≤ 2^(ν b) ∧ stepMass (A b) ≤ 1/4 ∧
    A b ⊆ stepBand (seen A k) (ν b)
  bill : (∑ b ∈ range k,stepMass (A b)^2) ≤ D

lemma Rows.high (p : Rows A ν k l u D) (hb : b < k) :
    ∀ P ∈ seen A (b+1), log (Ideal.absNorm P) ≤ stepLog (ν b+1) := by
  intro P hP
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have h := p.sorted (mem_range.mpr (hi'.trans_lt hb)) (mem_range.mpr hb) hi'
  exact (stepBand_mem.mp ((p.valid i (hi'.trans_lt hb)).2.2.2 hp)).2.2.le.trans
    (stepLog_mono (Nat.succ_le_succ h))

lemma Rows.total (p : Rows A ν k l u D) :
    ∀ P ∈ seen A k, log (Ideal.absNorm P) ≤ stepLog (u+1) := by
  intro P hP
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
  obtain ⟨hh,_,_,h⟩ := p.valid i (mem_range.mp hi)
  exact (stepBand_mem.mp (h hp)).2.2.le.trans
    (stepLog_mono (Nat.succ_le_succ (mem_Ico.mp hh).2.le))

lemma Rows.group (p : Rows A ν k l u D) (hb : b < k)
    (hp : Stage q n e f j a (ν b)) (hJ : seen A k ⊆ q.selGood M) :
    0 ≤ stepLog (ν b+1) ∧ ((A b).card:ℝ)+1 ≤ exp (2*stepLog (ν b+1)) ∧
    ∀ P ∈ A b, Prime P ∧ log (Ideal.absNorm P) ≤ stepLog (ν b+1) := by
  have hl (P) (hP : P ∈ A b) := p.high hb P (seen_sub A (Nat.lt_succ_self _) hP)
  have he := hp.data.size ((seen_sub A hb).trans hJ) hl
  exact ⟨(stepLog_pos _).le,he.2.2.2,fun P hP => ⟨(he.2.2.1 P hP).1,hl P hP⟩⟩

lemma Rows.item (p : Rows A ν k l u D) (hb : b < k)
    (hp : Stage q n e f j a (ν b)) (hJ : seen A k ⊆ q.selGood M) :
    Input (pattern q n (inner t) j) A b (localMass q (inner t) (auxGate q n e f j a))
      ((2:ℝ)^(ν b)) (stepW (ν b)) (totalMass (q.F n)*q.density) := by
  obtain ⟨_,hb',hμ,hA⟩ := p.valid b hb
  have hs : seen A (b+1) ⊆ seen A k := by
    intro P hP
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
    exact seen_sub A (lt_of_lt_of_le (mem_range.mp hi) hb) hp
  exact hp.make hb' (seen_disjoint A p.disjoint hb) hμ (hs.trans hJ) (p.high hb)
    fun P hP => (stepBand_mem.mp (hA hP)).2.1


lemma Rows.inside (p : Rows A ν k l u D) (h : ∀ b < k, Stage q n e f j a (ν b))
    (hM : 0 ≤ totalMass (q.F n)*q.density) (hJ : seen A k ⊆ q.selGood M)
    {J : Γ n → ℂ} (he : ∀ x ∈ places q n (inner t),
      J x = ((∏ b ∈ range k, (1-((q.selLarge n (inner t) (A b) j x).card:ℝ)) : ℝ):ℂ)) :
    ∑ x ∈ places q n (inner t), ‖J x * auxGate q n e f j a x‖^2 ≤
      primeDensity (seen A k) * exp (1+4*D) *
        ((∑ x, ‖auxGate q n e f j a x‖^2)+totalMass (q.F n)*q.density) := by
  rw [score_inside q he]
  have h₁ := accumulate (V:=fun b => (2:ℝ)^(ν b)) (U:=fun b => (stepW (ν b):ℝ))
    (localMass_nn q (inner t) (auxGate q n e f j a)) hM p.disjoint p.bill
    (fun b hb => p.item hb (h b hb) hJ)
  have hp := primeDensity_pos (fun P hP => (q.selGood_properties (hJ hP)).1)
  exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum (fun x _ =>
    localMass_le q _ _ x)) le_rfl) (mul_nonneg hp.le (exp_pos _).le))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma Rows.both (p : Rows A ν k l u D) (h : ∀ b < k, Stage q n e f j a (ν b))
    (hu : Stage q n e f j a u) (hu' : 10 * H ≤ exp ((2:ℝ)^u))
    (hJ : seen A k ⊆ q.selGood M)
    {J : Γ n → ℂ} (hsize : ∀ x, ‖J x‖ ≤ exp H)
    (he : ∀ x ∈ places q n (inner t),
      J x = ((∏ b ∈ range k, (1-((q.selLarge n (inner t) (A b) j x).card:ℝ)) : ℝ):ℂ)) :
    ∑ x, ‖J x * auxGate q n e f j a x‖^2 ≤
      (exp (1+4*D)+1) * primeDensity (seen A k) *
        ((∑ x, ‖auxGate q n e f j a x‖^2)+q.density*totalMass (q.F n)) := by
  have hm := mul_nonneg hu.ready.mass hu.ready.density.le
  have h₁ := p.inside h hm hJ he
  have h₂ := hu.outside hu' hsize hJ p.total
  have hp := primeDensity_pos (fun P hP => (q.selGood_properties (hJ hP)).1)
  have h₃ := mul_nonneg hp.le (sum_nonneg (s:=univ)
    (fun x _ => sq_nonneg ‖auxGate q n e f j a x‖))
  rw [← sum_add_sum_compl (places q n (inner t))]
  linarith only [h₁,h₂,h₃]


end Sift

end Aux
end
end Seven
end

-- BlendSupply
section
open Finset Filter Real
open scoped Classical
namespace Seven
noncomputable section
namespace Aux
open WedgeGrid ConeSelection CMGold
namespace Sift

variable {z : O}

lemma stepW_top : Tendsto (fun i => (stepW i:ℝ)) atTop atTop :=
  tendsto_atTop_mono stepW_left (tendsto_exp_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))

private lemma price_top : ∀ᶠ i : ℕ in atTop,
    (stepW i:ℝ)^32 ≤ exp (stepW i) ∧ 100 ≤ (stepW i:ℝ) := by
  obtain ⟨w₀,h⟩ := eventually_atTop.mp Gate.price_late
  filter_upwards [stepW_top.eventually (eventually_ge_atTop (w₀:ℝ))] with i hi
  exact h _ (Nat.cast_le.mp hi)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem stage_eventually (hz : z ≠ 0) :
    ∀ᶠ i₀ : ℕ in atTop, ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ},
      0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (g : UnitGridChoice q)
        {n : ℕ} [Fintype (Γ n)], g.n ≤ n → principalGrid n ≤ principalGrid g.n →
      ∀ i ≥ i₀, stepLog i ≤ (log (t^100))^2 →
      ∀ a : ℝ, 1/(stepW i:ℝ) ≤ a → a ≤ 1 →
      ∀ e f : Fin 6, e ≠ f → ∀ j : Fin 6, Stage q n e f j a i := by
  obtain ⟨D,_,hD⟩ := Fourth.shifted_fourth hz
  obtain ⟨i₁,hi₁⟩ := eventually_atTop.mp (budget_late.and (price_top.and
    (stepW_top.eventually (eventually_ge_atTop (1+D)))))
  filter_upwards [eventually_ge_atTop i₁,step_data] with i₀ hi₀ hstep
  filter_upwards [eventually_ge_atTop (nrm z),hD] with Y hY hD ε δ c C he he' hδ hc
  have hm := freezeStep_pos Y
  filter_upwards [hstep hz hY he he' hδ c C, hD he he' hδ hc,
    screen_hit_tail (freezeStep Y) z he he' hδ c C,Window.label_height hm z,
    Window.radius_budget hm,scaleT_log,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ))]
    with t hs hf hh hu hr hT ht q g n inst hn hg i hi h a ha ha' e f hef j
  obtain ⟨hb,⟨hw,hw'⟩,hd⟩ := hi₁ i (hi₀.trans hi)
  have data := hs q g hn i hi h
  have hw₀ : 100 ≤ stepW i := by exact_mod_cast hw'
  refine ⟨data,?_,ha,hb,(inner_size ht hT.2.1 g.lo).trans_le hn,?_⟩
  · have hu' := hr (hw'.trans (Nat.cast_le.mpr data.small)) data.budget
    refine Gate.ready (exp_pos _).le hu hu'.1 hw' data.small hw ha ha' hef hd
      (q.density_pos hT.1) ?_ ?_
    · exact sum_nonneg fun j _ => sum_nonneg fun x _ => Gate.source_nn q j n x
    · let _ : Finite (Γ g.n) := g.finite
      let _ : Fintype (Γ g.n) := Fintype.ofFinite _
      rw [q.F_mass,← q.F_mass g.n]
      exact (Gate.shift_fourth q e f j hg).trans (hf q g j e f hef)
  · intro J hJ hμ
    have hw₅ := hw₀.trans (le_self_pow₀ (show 1 ≤ stepW i by omega) (by decide : 5 ≠ 0))
    have hx := hh q g hn hw₅ (by rw [Nat.cast_pow]; exact data.tail) j J hJ
      (by rw [Nat.cast_pow]; exact hμ)
    rw [Nat.cast_pow,← pow_mul,← pow_mul] at hx
    exact hx

end Sift
end Aux
end
end Seven
end

-- PreSupport
section
open Finset Filter Real CMGold
open scoped Classical ComplexConjugate BigOperators
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

def bandSupport (f : G → ℂ) (B : ℝ) : Prop :=
  ∃ W : Finset (AddChar G ℂ), (W.card:ℝ) ≤ B ∧ ∀ ξ ∉ W, fiberFourier f ξ = 0

lemma bandSupport.mono {f : G → ℂ} {B C : ℝ} (h : bandSupport f B) (hc : B ≤ C) :
    bandSupport f C := by
  obtain ⟨W,hW,h⟩ := h
  exact ⟨W,hW.trans hc,h⟩

lemma bandSupport_one : bandSupport (fun _ : G => 1) 1 := by
  refine ⟨{0},by simp,?_⟩
  intro ξ hξ
  simpa [fiberFourier] using AddChar.sum_eq_zero_iff_ne_zero.mpr
    (show ξ ≠ 0 by simpa using hξ)

lemma bandSupport.mul {f g : G → ℂ} {B C : ℝ} (hf : bandSupport f B)
    (hg : bandSupport g C) : bandSupport (fun x => f x * g x) (B*C) := by
  obtain ⟨U,hU,hu⟩ := hf
  obtain ⟨V,hV,hv⟩ := hg
  refine ⟨(U ×ˢ V).image fun z => z.1+z.2,?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul hU hV (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hU)
  intro ξ hξ
  rw [product_transform]
  refine expect_eq_zero fun χ _ => ?_
  by_cases hx : χ ∈ U
  · have hy : ξ-χ ∉ V := fun hz => hξ (mem_image.mpr
      ⟨(χ,ξ-χ),mem_product.mpr ⟨hx,hz⟩,show χ+(ξ-χ)=ξ by abel⟩)
    rw [hv _ hy,mul_zero]
  rw [hu _ hx,zero_mul]

lemma bandSupport.sub {f g : G → ℂ} {B C : ℝ} (hf : bandSupport f B)
    (hg : bandSupport g C) : bandSupport (fun x => f x - g x) (B+C) := by
  obtain ⟨U,hU,hu⟩ := hf
  obtain ⟨V,hV,hv⟩ := hg
  refine ⟨U ∪ V,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    exact add_le_add hU hV
  intro ξ hξ
  have h : fiberFourier f ξ = 0 := hu _ (fun h => hξ (mem_union_left _ h))
  have h' : fiberFourier g ξ = 0 := hv _ (fun h => hξ (mem_union_right _ h))
  have he : fiberFourier (fun x => f x-g x) ξ = fiberFourier f ξ - fiberFourier g ξ := by
    simp only [fiberFourier,sub_mul,sum_sub_distrib]
  rw [he,h,h',sub_self]

lemma bandSupport.flag {H : Type*} [AddCommGroup H] [Fintype H]
    (p : G →+ H) (a : H) :
    bandSupport (fun x : G => if p x = a then 1 else 0) (Fintype.card H) := by
  refine ⟨(univ : Finset (AddChar H ℂ)).image (fun χ => χ.compAddMonoidHom p),?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_univ,AddChar.card_eq]
  intro ξ hξ
  have he (x : G) : (if p x = a then (1:ℂ) else 0) = 𝔼 χ : AddChar H ℂ, χ (a-p x) := by
    simp only [AddChar.expect_apply_eq_ite, sub_eq_zero,(eq_comm : p x = a ↔ a = p x)]
  have hm (χ : AddChar H ℂ) (x : G) : χ (a-p x) * ξ x =
      χ a * (ξ - χ.compAddMonoidHom p) x := by
    rw [AddChar.sub_apply,sub_eq_add_neg a,AddChar.map_add_eq_mul,
      AddChar.compAddMonoidHom_apply,map_neg p]
    ring
  simp only [fiberFourier,he,expect_mul,hm]
  rw [← expect_sum_comm]
  refine expect_eq_zero fun χ _ => ?_
  rw [← mul_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr (show ξ - χ.compAddMonoidHom p ≠ 0 from
    sub_ne_zero.mpr (fun h => hξ (mem_image.mpr ⟨χ,mem_univ _,h.symm⟩))),mul_zero]

end


variable {N : ℕ} [Fintype (Γ N)] {k : ℕ} {A : Finset (Ideal O)}

def preBad (N : ℕ) (P : Ideal O) (b : O) (x : Γ N) :=
  ∃ y : O, gridMap N y = x ∧ y+b ∈ P

omit [Fintype (Γ N)] in
lemma preBad_iff {P : Ideal O} (h : principalGrid N ≤ P) (b : O) (x : Γ N) :
    preBad N P b x ↔ (Ideal.Quotient.factor h) x = -Ideal.Quotient.mk P b := by
  constructor
  · rintro ⟨y,rfl,hy⟩
    change Ideal.Quotient.mk P y = -Ideal.Quotient.mk P b
    rwa [eq_neg_iff_add_eq_zero,← map_add,Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  intro he
  refine ⟨y,rfl,?_⟩
  change Ideal.Quotient.mk P y = -Ideal.Quotient.mk P b at he
  rwa [← Ideal.Quotient.eq_zero_iff_mem,map_add,← eq_neg_iff_add_eq_zero]

lemma preBad_spec {P : Ideal O} (hp : Prime P) (h : principalGrid N ≤ P) (b : O) :
    bandSupport (fun x => if preBad N P b x then 1 else 0) P.absNorm := by
  let _ : Fintype (O ⧸ P) := @Fintype.ofFinite _ ((Ideal.absNorm_ne_zero_iff P).mp
    (CMGold.absNorm_pos hp.ne_zero).ne')
  have he : (fun x => if preBad N P b x then (1:ℂ) else 0) =
      (fun x => if (Ideal.Quotient.factor h).toAddMonoidHom x = -Ideal.Quotient.mk P b
        then 1 else 0) := by
    funext x
    simp only [preBad_iff h]
    rfl
  rw [he,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]
  exact bandSupport.flag _ _

def preFactor (N : ℕ) (A : Finset (Ideal O)) (b : O) (x : Γ N) : ℂ :=
  1 - ∑ P ∈ A, if preBad N P b x then 1 else 0

lemma preFactor_support (b : O)
    (hp : ∀ P ∈ A, Prime P ∧ principalGrid N ≤ P) :
    bandSupport (preFactor N A b) (1 + ∑ P ∈ A, (P.absNorm:ℝ)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [show preFactor N ∅ b = fun _ => 1 by funext; simp [preFactor],sum_empty,add_zero]
    exact bandSupport_one
  | @insert P A hP ih =>
    have h₀ := hp P (mem_insert_self _ _)
    have he : preFactor N (insert P A) b = fun x =>
        preFactor N A b x - if preBad N P b x then 1 else 0 := by
      funext x
      rw [preFactor,preFactor,sum_insert hP]
      ring
    rw [he,sum_insert hP, add_comm (P.absNorm:ℝ),← add_assoc]
    exact (ih (fun Q hQ => hp Q (mem_insert_of_mem hQ))).sub (preBad_spec h₀.1 h₀.2 b)

omit [Fintype (Γ N)] in
lemma preFactor_card (A : Finset (Ideal O)) (b : O) (x : Γ N) :
    preFactor N A b x = ((1 - ((A.filter (fun P => preBad N P b x)).card:ℝ) : ℝ):ℂ) := by
  simp [preFactor]

omit [Fintype (Γ N)] in
lemma preFactor_norm (A : Finset (Ideal O)) (b : O) (x : Γ N) :
    ‖preFactor N A b x‖ ≤ A.card + (1:ℝ) := by
  rw [preFactor_card,Complex.norm_real, Real.norm_eq_abs]
  have hh : ((A.filter (fun P => preBad N P b x)).card:ℝ) ≤ A.card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  have hp := Nat.cast_nonneg (α:=ℝ) (A.filter (fun P => preBad N P b x)).card
  exact abs_le.mpr ⟨by linarith,by linarith⟩


lemma preFactor_budget {R : ℝ} (hR : 0 ≤ R) (b : O)
    (hc : (A.card:ℝ) + 1 ≤ exp (2*R))
    (hp : ∀ P ∈ A, Prime P ∧ principalGrid N ≤ P ∧ log (P.absNorm:ℝ) ≤ R) :
    bandSupport (preFactor N A b) (exp (4*R)) := by
  apply (preFactor_support b (fun P hP => ⟨(hp P hP).1,(hp P hP).2.1⟩)).mono
  have h₁ : (∑ P ∈ A, (P.absNorm:ℝ)) ≤ A.card * exp R := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun P hP => ?_
    have hN : 0 < (P.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos (hp P hP).1.ne_zero
    exact (log_le_iff_le_exp hN).mp (hp P hP).2.2
  have he := mul_le_mul_of_nonneg_right hc (exp_pos R).le
  rw [add_mul,one_mul,← exp_add] at he
  exact le_trans (by linarith only [h₁,he,one_le_exp hR] :
    1 + ∑ P ∈ A, (P.absNorm:ℝ) ≤ exp (2*R+R)) (exp_le_exp.mpr (by linarith))

def preProduct (N k : ℕ) (A : ℕ → Finset (Ideal O)) (b : O) (x : Γ N) : ℂ :=
  ∏ a ∈ range k, preFactor N (A a) b x

variable {A' : ℕ → Finset (Ideal O)} {R : ℕ → ℝ}

lemma preProduct_support (b : O)
    (h : ∀ a < k, 0 ≤ R a ∧ ((A' a).card:ℝ)+1 ≤ exp (2*R a) ∧
      ∀ P ∈ A' a, Prime P ∧ principalGrid N ≤ P ∧ log (P.absNorm:ℝ) ≤ R a) :
    bandSupport (preProduct N k A' b) (exp (∑ a ∈ range k, 4 * R a)) := by
  induction k with
  | zero =>
    rw [show preProduct N 0 A' b = fun _ => 1 by funext; simp [preProduct],range_zero,
      sum_empty,Real.exp_zero]
    exact bandSupport_one
  | succ k ih =>
    have hk := h k (Nat.lt_succ_self _)
    have he : preProduct N (k+1) A' b = fun x =>
        preProduct N k A' b x * preFactor N (A' k) b x := by
      funext x
      exact prod_range_succ _ _
    rw [he,sum_range_succ,exp_add]
    exact (ih (fun a ha => h a (by omega))).mul
      (preFactor_budget hk.1 b hk.2.1 hk.2.2)

omit [Fintype (Γ N)] in
lemma preProduct_bound (b : O)
    (h : ∀ a < k, 0 ≤ R a ∧ ((A' a).card:ℝ)+1 ≤ exp (2*R a)) (x : Γ N) :
    ‖preProduct N k A' b x‖ ≤ exp (∑ a ∈ range k, 4 * R a) := by
  rw [preProduct,norm_prod,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a ha => ?_
  have he := h a (mem_range.mp ha)
  exact (preFactor_norm _ _ _).trans (he.2.trans (exp_le_exp.mpr (by linarith only [he.1])))

omit [Fintype (Γ N)] in
lemma preBad_grid {P : Ideal O} (h : principalGrid N ≤ P) (b y : O) :
    preBad N P b (gridMap N y) ↔ y+b ∈ P := by
  rw [preBad_iff h]
  change Ideal.Quotient.mk P y = -Ideal.Quotient.mk P b ↔ _
  rw [eq_neg_iff_add_eq_zero,← map_add,Ideal.Quotient.eq_zero_iff_mem]

omit [Fintype (Γ N)] in
lemma preFactor_grid (h : ∀ P ∈ A, principalGrid N ≤ P) (b y : O) :
    preFactor N A b (gridMap N y) =
      ((1 - ((A.filter (fun P => y+b ∈ P)).card:ℝ) : ℝ):ℂ) := by
  have he : A.filter (fun P => preBad N P b (gridMap N y)) = A.filter (fun P => y+b ∈ P) :=
    filter_congr fun P hP => preBad_grid (h P hP) b y
  rw [preFactor_card,he]

end Aux
end
end Seven
end

-- PreLift
section
open Finset Filter Real CMGold
open scoped Classical
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

variable {k n N : ℕ} {A : ℕ → Finset (Ideal O)} {R : ℕ → ℝ}

lemma pre_grid (hn : 0 < n) (hp : ∀ a < k, ∀ P ∈ A a, Prime P) :
    ∃ (N : ℕ) (_ : Fintype (Γ N)), n ≤ N ∧ principalGrid N ≤ principalGrid n ∧
      ∀ a < k, ∀ P ∈ A a, principalGrid N ≤ P := by
  let Q := ∏ a ∈ range k, ∏ P ∈ A a, P
  let I := principalGrid n * Q
  have hI : 0 < I.absNorm := by
    rw [show I = principalGrid n * Q by rfl,map_mul,principal_grid_norm]
    refine Nat.mul_pos (pow_pos hn _) (CMGold.absNorm_pos ?_)
    exact prod_ne_zero_iff.mpr fun a ha => prod_ne_zero_iff.mpr fun P hP =>
      (hp a (mem_range.mp ha) P hP).ne_zero
  obtain ⟨N,hN,_,hi,hf⟩ := principal_grid_choose I hI (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨N,Fintype.ofFinite _,Nat.cast_le.mp hN.le,hi.trans Ideal.mul_le_left,?_⟩
  intro a ha P hP
  apply (hi.trans Ideal.mul_le_right).trans
  unfold Q
  rw [← prod_erase_mul _ _ (mem_range.mpr ha)]
  apply Ideal.mul_le_right.trans
  rw [← prod_erase_mul _ _ hP]
  exact Ideal.mul_le_right

variable {m : ℕ} {z : O} {ε δ c C t : ℝ} (q : FiberShell m z ε δ c C t)

lemma pre_product_unchanged (hc : 0 ≤ c) (j : Fin 6)
    (hp : ∀ a < k, ∀ P ∈ A a, Prime P ∧ principalGrid N ≤ P ∧
      (P.absNorm:ℝ) < (c*(8*scaleT t))^6) (x : Γ N) :
    preProduct N k A (shiftedPosition z q.b₀ j) x * q.slideSource N j x =
      q.slideSource N j x := by
  by_cases hx : q.F N j x = 0
  · simp [slideSource,hx]
  suffices preProduct N k A (shiftedPosition z q.b₀ j) x = 1 from by rw [this,one_mul]
  obtain ⟨y,hy,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  change (if gridMap N y = x then q.P j y else 0) ≠ 0 at he
  split at he
  · rename_i heq
    have hh : y ∈ q.hits j := mem_filter.mpr ⟨hy,he⟩
    rw [← heq,preProduct]
    refine prod_eq_one fun a ha => ?_
    have h₀ := hp a (mem_range.mp ha)
    rw [preFactor_grid (fun P hP => (h₀ P hP).2.1)]
    have hz : (A a).filter (fun P => y+shiftedPosition z q.b₀ j ∈ P) = ∅ := by
      exact filter_eq_empty_iff.mpr fun P hP =>
        q.selPrime_avoids hc (h₀ P hP).1 (h₀ P hP).2.2 j hh
    simp [hz]
  contradiction

lemma pre_product_cell (j : Fin 6) (d : ℕ) (hn : gridSide δ (scaleT t) + 4*d < N)
    (hp : ∀ a < k, ∀ P ∈ A a, principalGrid N ≤ P)
    (x : Γ N) (hx : x ∈ (slideCell (gridSide δ (scaleT t)) (d+d) q.n).image (gridMap N)) :
    preProduct N k A (shiftedPosition z q.b₀ j) x =
      ((∏ a ∈ range k, (1-((q.selLarge N d (A a) j x).card:ℝ)) : ℝ):ℂ) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [preProduct,Complex.ofReal_prod]
  refine prod_congr rfl fun a ha => ?_
  rw [q.selLarge_val hn (A a) j hy,preFactor_grid (hp a (mem_range.mp ha))]


set_option maxRecDepth 4096 in
lemma pre_late (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, 100000 ≤ t^100 ∧ t^100/2 ≤ log (scaleT t:ℝ) ∧
      exp (highK t * log (t^100)) < (c * (8*scaleT t))^6 := by
  filter_upwards [ready_width hc, scaleT_log,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    ((tendsto_exp_div_pow_atTop 2).comp scale_log_top).eventually
      (eventually_ge_atTop 800000)] with t he hs hl ht hh
  have h₀ : 0 < log (t^100) := by linarith only [hl,high_log t]
  change 800000 ≤ exp (log (t^100)) / (log (t^100))^2 at hh
  rw [exp_log (by linarith),le_div_iff₀ (by positivity)] at hh
  refine ⟨ht,hs.2.1,lt_of_le_of_lt (exp_le_exp.mpr ?_) he⟩
  have hk := mul_le_mul_of_nonneg_right (highK_bounds hl).2.2 h₀.le
  linarith only [hk,hh,h₀]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1250000 in
theorem pre_lift (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
      (j : Fin 6) (k : ℕ) (A : ℕ → Finset (Ideal O)) (R : ℕ → ℝ),
      (∀ a < k, 0 ≤ R a ∧ ((A a).card:ℝ)+1 ≤ exp (2*R a) ∧
        ∀ P ∈ A a, Prime P ∧ log (P.absNorm:ℝ) ≤ R a) →
      (∑ a ∈ range k, 4 * R a) ≤ highK t * log (t^100) →
      ∃ (N : ℕ) (_ : Fintype (Γ N)), g.n ≤ N ∧ principalGrid N ≤ principalGrid g.n ∧
      ∃ W : Finset (AddChar (Γ N) ℂ), (W.card:ℝ) ≤ (t^100)^(highK t) ∧
      ∃ J : Γ N → ℂ, (∀ x, J x * q.slideSource N j x = q.slideSource N j x) ∧
        (∀ ξ ∉ W, fiberFourier J ξ = 0) ∧
        (∀ x, ‖J x‖ ≤ exp (highK t * log (t^100))) ∧
        ∀ x ∈ (slideCell (gridSide δ (scaleT t))
          (WedgeGrid.inner t+WedgeGrid.inner t) q.n).image (gridMap N),
          J x = ((∏ a ∈ range k,
            (1-((q.selLarge N (WedgeGrid.inner t) (A a) j x).card:ℝ)) : ℝ):ℂ) := by
  filter_upwards [pre_late hc] with t ht q g j k A R ha hsum
  obtain ⟨h₁,h₂,h₃⟩ := ht
  obtain ⟨N,hN,hn,hn',hP⟩ := pre_grid (grid_pos g) (A:=A) (k:=k)
    (fun a h P hp => ((ha a h).2.2 P hp).1)
  let b := shiftedPosition z q.b₀ j
  obtain ⟨W,hW,hJ⟩ := preProduct_support (N:=N) (k:=k) (A':=A) (R:=R) b
    (fun a h => ⟨(ha a h).1,(ha a h).2.1,fun P hp =>
      ⟨((ha a h).2.2 P hp).1,hP a h P hp,((ha a h).2.2 P hp).2⟩⟩)
  refine ⟨N,hN,hn,hn',W,?_,preProduct N k A b,?_,hJ,?_,?_⟩
  · refine (hW.trans (exp_le_exp.mpr hsum)).trans_eq ?_
    rw [exp_nat_mul,exp_log (by linarith only [h₁])]
  · refine pre_product_unchanged q hc.le j ?_
    intro a h P hp
    obtain ⟨hh,hlog⟩ := (ha a h).2.2 P hp
    have hx : 4*R a ≤ ∑ u ∈ range k, 4*R u :=
      single_le_sum (fun u hu => mul_nonneg (by norm_num) (ha u (mem_range.mp hu)).1)
        (mem_range.mpr h)
    refine ⟨hh,hP a h P hp,lt_of_le_of_lt ?_ h₃⟩
    rw [← exp_log (by exact_mod_cast CMGold.absNorm_pos hh.ne_zero : (0:ℝ) < P.absNorm),
      exp_le_exp]
    exact hlog.trans ((by linarith only [(ha a h).1,hx] :
      R a ≤ ∑ u ∈ range k, 4*R u).trans hsum)
  · exact fun x => (preProduct_bound (k:=k) (A':=A) (R:=R) b
      (fun a h => ⟨(ha a h).1,(ha a h).2.1⟩) x).trans (exp_le_exp.mpr hsum)
  exact pre_product_cell q j (WedgeGrid.inner t)
    ((WedgeGrid.inner_size h₁ h₂ g.lo).trans_le hn) hP

end Aux
end
end Seven
end

-- PreRange
section
open Filter Real Finset
open scoped Classical
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

def preBase : ℝ := exp (10000 * log 2)

lemma preBase_eq : preBase = (2:ℝ)^10000 := by
  have h (n : ℕ) : exp (n * log 2) = (2:ℝ)^n := by
    rw [exp_nat_mul, exp_log (by norm_num)]
  exact h 10000

lemma preBase_one : 1 < preBase := by
  apply one_lt_exp_iff.mpr
  exact mul_pos (by norm_num) (log_pos (by norm_num))

lemma stepLog_eq (i : ℕ) : stepLog i = preBase ^ i := rfl

lemma stepLog_top : Tendsto stepLog atTop atTop := by
  rw [show stepLog = fun i => preBase ^ i from funext stepLog_eq]
  exact tendsto_pow_atTop_atTop_of_one_lt preBase_one

private lemma pre_power_exp (k : ℕ) (D r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, D*x^k ≤ exp (r*x) := by
  filter_upwards [((tendsto_exp_div_pow_atTop k).comp (tendsto_id.const_mul_atTop hr)).eventually
    (eventually_ge_atTop (D/r^k)),eventually_gt_atTop (0:ℝ)] with x hx hx'
  change D/r^k ≤ exp (r*x)/(r*x)^k at hx
  rwa [le_div_iff₀ (by positivity),mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hx

private lemma pre_fourth {a : ℝ} (ha : 0 < a) :
    exp ((1/4) * log (1/a)) = 1 / sqrt (sqrt a) := by
  apply (pow_left_inj₀ (exp_pos _).le (by positivity) (by decide : 4 ≠ 0)).mp
  rw [← exp_nat_mul, Nat.cast_ofNat, show 4*((1:ℝ)/4 * log (1/a)) = log (1/a) by ring,
    exp_log (by positivity),div_pow,one_pow,show 4 = 2*2 by rfl,pow_mul,sq_sqrt (by positivity),
    sq_sqrt ha.le]

private lemma pre_argument {t a : ℝ} (ht : 10 ≤ log t)
    (ha : midCut t/10 ≤ a) :
    0 < a ∧ log (1/a) ≤ 500 * log (log (t^100)) := by
  have ht' : 0 < log t := by linarith
  rw [midCut,highWidth,← pow_mul,← one_div,div_div] at ha
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hh : 1/a ≤ (log t)^(10*40) * 10 := by
    rw [div_le_iff₀ ha',mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ha
  have hy := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by norm_num),log_pow] at hy
  have hu := log_le_log ht' (show log t ≤ log (t^100) by rw [high_log]; linarith)
  have hw := log_le_log (by norm_num) ht
  rw [show ((10*40:ℕ):ℝ) = 400 by norm_num] at hy
  exact ⟨ha',by linarith only [hy,hu,hw,log_nonneg (by norm_num : (1:ℝ) ≤ 10)]⟩

private theorem pre_lower :
    ∀ᶠ l₀ : ℕ in atTop, ∃ L : ℝ, 0 < L ∧ ∀ᶠ t : ℝ in atTop,
      ∀ a, midCut t / 10 ≤ a → a ≤ 1 → ∃ l : ℕ, l₀ ≤ l ∧
        1/(⌈exp ((2:ℝ)^l)⌉₊:ℝ) ≤ a ∧ stepLog l ≤ log (t^100) ∧
        stepLog l ≤ L / sqrt (sqrt a) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((pre_power_exp 10000 preBase (1/4) (by norm_num)).and
      (pre_power_exp 10000 preBase (1/500) (by norm_num)))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop R)] with l₀ hl
  let v := (2:ℝ)^l₀
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  let L := exp ((1/4)*v)
  have hL : 1 ≤ L := one_le_exp (by linarith)
  refine ⟨L,zero_lt_one.trans_le hL,?_⟩
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 10),
    (tendsto_log_atTop.comp scale_log_top).eventually (eventually_ge_atTop v)] with t ht hh a ha hu
  obtain ⟨ha',hay⟩ := pre_argument ht ha
  let y := max v (log (1/a))
  have hy : v ≤ y := le_max_left _ _
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (hv.trans hy) (by norm_num : (1:ℝ)<2)
  have h₁ : l₀ ≤ n+1 := le_of_not_gt fun h =>
    hn'.not_ge ((pow_le_pow_right₀ (by norm_num) h.le).trans hy)
  have h₂ : 1/a ≤ (⌈exp ((2:ℝ)^(n+1))⌉₊:ℝ) :=
    ((log_le_iff_le_exp (by positivity)).mp
      ((le_max_right v _).trans hn'.le)).trans (Nat.le_ceil _)
  have hc := (show 0 < 1/a by positivity).trans_le h₂
  have he : stepLog (n+1) ≤ preBase * y^10000 := by
    rw [stepLog_pow,pow_succ' (2:ℝ) n,mul_pow,← preBase_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _)
      (zero_lt_one.trans preBase_one).le
  obtain ⟨h₃,h₄⟩ := hR y (hl.trans hy)
  refine ⟨n+1,h₁,?_,(he.trans h₄).trans ?_,(he.trans h₃).trans ?_⟩
  · rw [div_le_iff₀ hc,mul_comm,← div_le_iff₀ ha']
    exact h₂
  · have hx : 0 < log (t^100) := by rw [high_log]; linarith
    apply (le_log_iff_exp_le hx).mp
    change v ≤ log (log (t^100)) at hh
    have h₅ : y ≤ 500 * log (log (t^100)) := max_le (by linarith) hay
    linarith
  · rcases max_choice v (log (1/a)) with h | h
    · change y = v at h
      rw [h]
      exact le_div_self (zero_le_one.trans hL) (by positivity)
        (sqrt_le_one.mpr (sqrt_le_one.mpr hu))
    · change y = log (1/a) at h
      rw [h,pre_fourth ha']
      exact div_le_div_of_nonneg_right hL (by positivity)

def prePad (D : ℝ) := 8000000 * (D * preBase)

private lemma pre_within {D t : ℝ} (hD : 1 ≤ D)
    (hx : 1 ≤ log t) (ht : D * preBase ≤ log (t^100)) :
    ∃ u : ℕ, log (t^100) < stepLog u ∧ D * stepLog u ≤ highK t * log (t^100) ∧
      stepLog u ≤ log (t^100)^2 ∧ highStart t ≤ prePad D * stepLog u := by
  let b := log (t^100)
  have hb : 1 ≤ b := by unfold b; rw [high_log]; linarith only [hx]
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hd := zero_lt_one.trans_le hD
  have hd' : D ≤ b := (le_mul_of_one_le_right hd.le preBase_one.le).trans ht
  have he : 1 ≤ b^2 / D := (one_le_div hd).mpr (hd'.trans (le_self_pow₀ hb (by decide)))
  obtain ⟨u,hu,hu'⟩ := exists_nat_pow_near he preBase_one
  rw [le_div_iff₀' hd] at hu
  rw [pow_succ' preBase u,div_lt_iff₀' hd,← mul_assoc] at hu'
  simp only [stepLog_eq]
  have hp : 0 < preBase ^ u := pow_pos (zero_lt_one.trans preBase_one) _
  obtain ⟨_,h₁,h₂⟩ := highK_bounds hx
  change 4*b ≤ _ at h₁
  change _ ≤ 8*b at h₂
  refine ⟨u,?_,hu.trans ?_,(le_mul_of_one_le_left hp.le hD).trans hu,?_⟩
  · by_contra! hn
    have h₃ := mul_le_mul ht hn hp.le hb'.le
    exact hu'.not_ge (h₃.trans_eq (sq b).symm)
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (by change b ≤ _; linarith only [h₁,hb]) hb'.le
  · change 1000000 * (highK t:ℝ) * b ≤ _
    have h₃ : (highK t:ℝ) ≤ 8*b := by linarith only [h₂]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
      (show (0:ℝ) ≤ 1000000 by norm_num)) hb'.le).trans ?_
    rw [prePad,mul_assoc (8000000:ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu'.le (show (0:ℝ) ≤ 8000000 by norm_num))
    exact le_of_eq (by ring)

theorem pre_range {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ l₀ : ℕ in atTop, ∃ L : ℝ, 0 < L ∧ ∀ᶠ t : ℝ in atTop,
      ∀ a, midCut t / 10 ≤ a → a ≤ 1 → ∃ l u : ℕ, l₀ ≤ l ∧ l < u ∧
        1/(⌈exp ((2:ℝ)^l)⌉₊:ℝ) ≤ a ∧ D * stepLog u ≤ highK t * log (t^100) ∧
        stepLog u ≤ log (t^100)^2 ∧ 10 * highK t * log (t^100) ≤ exp ((2:ℝ)^u) ∧
        stepLog l ≤ L / sqrt (sqrt a) ∧ log (t^100) < stepLog u ∧
        highStart t ≤ prePad D * stepLog u := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (pre_power_exp 10000 (prePad D) 1 zero_lt_one)
  filter_upwards [pre_lower,(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop R)] with l₀ hl hr
  obtain ⟨L,hL,he⟩ := hl
  refine ⟨L,hL,?_⟩
  filter_upwards [he,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    scale_log_top.eventually (eventually_ge_atTop (D * preBase))] with t hl' ht hd a ha hu
  have hlow := hl' a ha hu
  have htop := pre_within hD ht hd
  simp only [stepLog_eq] at hlow htop ⊢
  obtain ⟨l,hl₀,hla,hlt,hll⟩ := hlow
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := htop
  have hlu : l < u := lt_of_not_ge fun hn =>
    h₁.not_ge ((pow_le_pow_right₀ preBase_one.le hn).trans hlt)
  have hh : R ≤ (2:ℝ)^u := hr.trans (pow_le_pow_right₀ (by norm_num) (hl₀.trans hlu.le))
  have hs := hR _ hh
  rw [one_mul,← stepLog_pow,stepLog_eq] at hs
  have hv := h₄.trans hs
  refine ⟨l,u,hl₀,hlu,hla,h₂,h₃,le_trans ?_ hv,hll,h₁,h₄⟩
  have hp : 0 ≤ log (t^100) := by rw [high_log]; linarith only [ht]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (Nat.cast_nonneg _)) hp

end Aux
end
end Seven
end

-- PreDensity
section
open NumberField CMGold Finset Filter Real
open scoped Classical
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

private lemma density_factor {P : Ideal O} (hp : Prime P) : 0 ≤ 1-1/(P.absNorm:ℝ) := by
  have ht : (1:ℝ) < P.absNorm := by exact_mod_cast two_le_absNorm_of_prime hp
  exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one ht.le).trans (by simp))

lemma density_restrict {G B U : Finset (Ideal O)} (hp : ∀ P ∈ U, Prime P)
    (hg : G ⊆ U) (hb : B ⊆ U) {w : ℝ} (hw : primeDensity G ≤ w * primeDensity U) :
    primeDensity (G ∩ B) ≤ w * primeDensity B := by
  have hj := primeDensity_pos (A:=G ∩ B) fun _ h => hp _ (hg (mem_inter.mp h).1)
  have hm : primeDensity U ≤ primeDensity (G ∪ B) :=
    prod_le_prod_of_subset_of_le_one₀ (union_subset hg hb)
      (fun P h => density_factor (hp P h)) (fun _ _ _ => sub_le_self _ (by positivity))
  apply le_of_mul_le_mul_left _ (primeDensity_pos hp)
  calc
    _ ≤ primeDensity (G ∪ B) * primeDensity (G ∩ B) := mul_le_mul_of_nonneg_right hm hj.le
    _ = primeDensity G * primeDensity B := by rw [primeDensity,primeDensity,prod_union_inter]; rfl
    _ ≤ w * primeDensity U * primeDensity B := mul_le_mul_of_nonneg_right hw
      (primeDensity_pos fun _ h => hp _ (hb h)).le
    _ = _ := by ring

lemma band_density_bound {B R r s : ℝ} (h : BandAverage B R)
    (hr : 0 < r) (hr' : R ≤ r) (hs : r ≤ s) :
    s * primeDensity (oneDegreeBand K r s) ≤ exp B * r := by
  have hp : 0 < s := hr.trans_le hs
  have he : primeDensity (oneDegreeBand K r s) ≤ exp (-(bandSum r s)) := by
    rw [bandSum,← sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod₀
    · exact fun I hi => density_factor (prime_of_prime_norm K ((mem_oneDegreeBand K).mp hi).1)
    · intro I _
      rw [sub_eq_neg_add]
      exact add_one_le_exp _
  have hl := (abs_le.mp (h _ hr' _ hs)).1
  have hu : -bandSum r s ≤ B - log (s/r) := by linarith only [hl]
  refine (mul_le_mul_of_nonneg_left (he.trans (exp_le_exp.mpr hu)) hp.le).trans_eq ?_
  rw [exp_sub,exp_log (by positivity)]
  field_simp

lemma band_sel_bound {r s : ℝ} (hs : 0 < s) :
    oneDegreeBand K r (s/2) ⊆ selPrimes ⌊exp s⌋₊ := by
  intro P hP
  obtain ⟨h,_,hu⟩ := (mem_oneDegreeBand K).mp hP
  exact selPrimes_mem.mpr ⟨prime_of_prime_norm K h,Nat.le_floor (hu.trans
    (exp_le_exp.mpr (by linarith only [hs])))⟩

lemma band_sel_range {r s : ℝ} (hs : 0 < s) {P : Ideal O}
    (hp : P ∈ oneDegreeBand K r (s/2)) :
    r ≤ log (P.absNorm:ℝ) ∧ log (P.absNorm:ℝ) < s := by
  obtain ⟨_,h₁,h₂⟩ := (mem_oneDegreeBand K).mp hp
  have hn := (exp_pos _).trans h₁
  exact ⟨((lt_log_iff_exp_lt hn).mpr h₁).le,((log_le_iff_le_exp hn).mpr h₂).trans_lt
    (by linarith only [hs])⟩

lemma step_mass_bound {B R : ℝ} (h : BandAverage B R)
    {J : Finset (Ideal O)} (hj : ∀ P ∈ J, P.absNorm.Prime)
    {i : ℕ} (hi : R ≤ stepLog i/2) :
    stepMass (stepBand J i) ≤ B + log (2*preBase) := by
  have hx : 0 < preBase ^ i := pow_pos (zero_lt_one.trans preBase_one) _
  have hs : stepBand J i ⊆ oneDegreeBand K (preBase^i/2) (preBase^(i+1)) := by
    intro P hP
    have hw := stepBand_mem.mp hP
    simp only [stepLog_eq] at hw
    obtain ⟨hJ,h₁,h₂⟩ := hw
    have hp := hj P hJ
    have hn : (0:ℝ) < P.absNorm := Nat.cast_pos.mpr hp.pos
    exact (mem_oneDegreeBand K).mpr ⟨hp,(lt_log_iff_exp_lt hn).mp
      (lt_of_lt_of_le (half_lt_self hx) h₁),(log_le_iff_le_exp hn).mp h₂.le⟩
  refine (stepMass_mono hs).trans ?_
  rw [stepLog_eq] at hi
  have he : preBase^i/2 ≤ preBase^(i+1) := (half_lt_self hx).le.trans
    (pow_le_pow_right₀ preBase_one.le (Nat.le_succ _))
  have h₃ := (abs_le.mp (h _ hi _ he)).2
  have h₄ : preBase^(i+1)/(preBase^i/2) = 2*preBase := by rw [pow_succ]; field_simp
  rw [h₄] at h₃
  exact sub_le_iff_le_add.mp h₃

set_option maxRecDepth 4096 in
lemma pre_level (m : ℕ) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, log (t^100) < s →
      (frozenLevel m).absNorm ≤ ⌊exp s⌋₊ ∧
      ∀ p ∈ shellSplit m z (scaleT t), p ≤ ⌊exp s⌋₊ := by
  filter_upwards [WedgeGrid.selLog_bounds,scaleT_log,eventually_ge_atTop 1,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop ((frozenLevel m).absNorm:ℝ))] with t hl ht ht' hw s hs
  have h₀ : 1 ≤ t^100 := one_le_pow₀ ht'
  have hh : t^100 < exp s := (log_lt_iff_lt_exp (pow_pos (zero_lt_one.trans_le ht') _)).mp hs
  refine ⟨Nat.le_floor (hw.trans hh.le),?_⟩
  intro p h
  have h₂ : 0 < shellY (scaleT t) := by have := ht.1; unfold shellY; positivity
  have h₃ : 0 ≤ log (shellY (scaleT t):ℝ) := log_natCast_nonneg _
  have h₄ : log (shellY (scaleT t):ℝ) ≤ WedgeGrid.selLog t := by
    apply log_le_log (Nat.cast_pos.mpr h₂)
    exact Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 7 ≤ 8)) _)
  have h₅ : splitScale (shellY (scaleT t)) ≤ t^100 := by
    rw [splitScale]
    refine (Real.rpow_le_rpow h₃ (h₄.trans hl.2.2) (by positivity)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ ht') (by norm_num :
      (1:ℝ)/240 ≤ 1/2)).trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact sqrt_le_iff.mpr ⟨zero_le_one.trans h₀, by
      rw [← pow_mul]
      exact pow_le_pow_right₀ ht' (by decide)⟩
  have h₆ : p ≤ ⌊splitScale (shellY (scaleT t))⌋₊ :=
    (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  exact h₆.trans (Nat.floor_mono (h₅.trans hh.le))

def preTax : ℝ := 8 * dedekindZeta_residue K

lemma preTax_pos : 0 < preTax := mul_pos (by norm_num) (dedekindZeta_residue_pos K)

theorem pre_restrict :
    ∀ᶠ Y : ℕ in atTop, ∀ (z : O) {ε δ c C : ℝ}, ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (s : ℝ), 0 < s → log (t^100) < s →
        ∀ r, primeDensity (q.selGood ⌊exp s⌋₊ ∩ oneDegreeBand K r (s/2)) ≤
          (preTax * q.density * t^100) * primeDensity (oneDegreeBand K r (s/2)) := by
  filter_upwards [selGood_density] with Y hy z ε δ c C
  filter_upwards [pre_level (freezeStep Y) z,WedgeGrid.selLog_bounds,scaleT_log]
    with t hl hh ht q s hs hts r
  let M := ⌊exp s⌋₊
  have hq := q.density_pos ht.1
  have hk := dedekindZeta_residue_pos K
  have hp := primeDensity_pos (selPrimes_prime M)
  refine density_restrict (selPrimes_prime M)
    (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1) (band_sel_bound hs) ?_
  obtain ⟨hw,hw'⟩ := hl s hts
  have hn : 0 < WedgeGrid.selLog t := by
    have h : 0 < log (shellX (scaleT t):ℝ) := by
      apply log_pos
      have hx : 1 < shellX (scaleT t) := one_lt_pow₀ (by
        have := ht.1
        omega) (by decide)
      exact_mod_cast hx
    exact h
  have he := q.selSmall_normalization hw hw'
  change primeDensity (q.selSmall M) / (dedekindZeta_residue K * WedgeGrid.selLog t *
    primeDensity (selPrimes M)) = q.density at he
  rw [div_eq_iff (by positivity)] at he
  apply (hy q M).trans
  rw [he]
  have h₁ : 1.001 * WedgeGrid.selLog t ≤ 8 * t^100 := by
    linarith only [hh.2.1,show 0 ≤ t^100 by positivity]
  refine le_trans (b := 1.001 * WedgeGrid.selLog t *
    (dedekindZeta_residue K * q.density * primeDensity (selPrimes M))) ?_ ?_
  · exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
  unfold preTax
  exact le_of_eq (by ring)

end Aux
end
end Seven
end

-- PreChoice
section
open NumberField CMGold Finset Filter Real
open scoped Classical
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

private lemma pre_price {s b h d j p a B r g L t : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hj : 0 ≤ j) (hp : 0 ≤ p)
    (hh : h ≤ d*s) (hn : j ≤ (g * p * t^100) * b) (hg : 0 ≤ g)
    (hm : s/2*b ≤ exp B * r) (hl : r ≤ L / sqrt (sqrt a)) :
    h*j ≤ (2*d*g*exp B*L) / sqrt (sqrt a) * p * t^100 := by
  calc
    _ ≤ d*s * ((g * p * t^100) * b) := mul_le_mul hh hn hj (mul_nonneg hd hs.le)
    _ = (2*d*g*p*t^100) * (s/2*b) := by ring
    _ ≤ (2*d*g*p*t^100) * (exp B * (L / sqrt (sqrt a))) :=
      mul_le_mul_of_nonneg_left
        (hm.trans (mul_le_mul_of_nonneg_left hl (exp_pos _).le)) (by positivity)
    _ = _ := by ring

theorem pre_layers_eventually :
    ∃ B : ℝ, 0 < B ∧ ∀ D : ℝ, 1 ≤ D → ∀ᶠ l₀ : ℕ in atTop,
      ∃ E : ℝ, 0 < E ∧ ∀ᶠ Y : ℕ in atTop, ∀ {z : O}, z ≠ 0 →
        ∀ {ε δ c C : ℝ}, ∀ᶠ t : ℝ in atTop,
          ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (a : ℝ),
            midCut t / 10 ≤ a → a ≤ 1 → ∃ (l u : ℕ) (J : Finset (Ideal O)),
              l₀ ≤ l ∧ l ≤ u ∧ 1/(⌈exp ((2:ℝ)^l)⌉₊:ℝ) ≤ a ∧
              D * stepLog u ≤ highK t * log (t^100) ∧ stepLog u ≤ (log (t^100))^2 ∧
              10 * highK t * log (t^100) ≤ exp ((2:ℝ)^u) ∧
              J ⊆ q.selGood ⌊exp (stepLog u)⌋₊ ∧
              (∀ P ∈ J, stepLog l ≤ log (P.absNorm:ℝ) ∧ log (P.absNorm:ℝ) < stepLog u) ∧
              (∀ i ∈ Ico l u, stepMass (stepBand J i) ≤ B) ∧
              highStart t * primeDensity J ≤ E / sqrt (sqrt a) * q.density * t^100 := by
  obtain ⟨B,hB,h⟩ := band_average_top
  obtain ⟨t₀,h₀⟩ := h.exists
  let R := highStart t₀
  have hR : BandAverage B R := h₀
  have hx := preBase_one
  have hb : 0 < preBase := zero_lt_one.trans hx
  refine ⟨B + log (2*preBase), by
    exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hB)
      (log_nonneg (by linarith only [hx])),?_⟩
  intro D hD
  have hd : 0 < prePad D := by
    have := zero_lt_one.trans_le hD
    unfold prePad
    positivity
  filter_upwards [pre_range hD,(tendsto_pow_atTop_atTop_of_one_lt preBase_one).eventually
    (eventually_ge_atTop (2*R))] with l₀ hl₀ hlR
  obtain ⟨L,hL,hL'⟩ := hl₀
  have hg := preTax_pos
  refine ⟨2*prePad D*preTax*exp B*L,by positivity,?_⟩
  filter_upwards [pre_restrict] with Y hy z _ ε δ c C
  filter_upwards [hy z (ε:=ε) (δ:=δ) (c:=c) (C:=C),hL',scaleT_log] with t hq ht ht' q a ha ha'
  have hf := ht a ha ha'
  simp only [stepLog_eq] at hf ⊢
  obtain ⟨l,u,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hf
  let s := preBase^u
  let r := preBase^l
  let M := ⌊exp s⌋₊
  let J := q.selGood M ∩ oneDegreeBand K r (s/2)
  have hs : 0 < s := pow_pos hb _
  have hr : 0 < r := pow_pos hb _
  have hl : 2*R ≤ r := hlR.trans (pow_le_pow_right₀ hx.le h₁)
  have hlim : R ≤ r := by linarith only [hl,hr]
  have hmid : r ≤ s/2 := by
    have hgrow := stepLog_grow l
    simp only [stepLog_eq] at hgrow
    have hsu : preBase^(l+1) ≤ s := pow_le_pow_right₀ hx.le (Nat.succ_le_iff.mpr h₂)
    unfold r at *
    linarith only [hr,hgrow,hsu]
  have hj : J ⊆ q.selGood M := inter_subset_left
  have hp : ∀ P ∈ J, Prime P := fun P hP => (q.selGood_properties (hj hP)).1
  refine ⟨l,u,J,h₁,h₂.le,h₃,h₄,h₅,h₆,hj,
    fun _ hP => band_sel_range hs (mem_inter.mp hP).2,?_,?_⟩
  · intro i hi
    refine step_mass_bound hR (fun P hP =>
      ((mem_oneDegreeBand K).mp (mem_inter.mp hP).2).1) ?_
    rw [stepLog_eq]
    have hu : 2*R ≤ preBase^i :=
      hl.trans (pow_le_pow_right₀ hx.le (mem_Ico.mp hi).1)
    linarith only [hu]
  exact pre_price hs hd.le (primeDensity_pos hp).le
    (q.density_pos ht'.1).le h₉ (hq q s hs h₈ r) hg.le
    (band_density_bound hR hr hlim hmid) h₇

end Aux
end
end Seven
end

-- SiftFinish
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open ConeSelection WedgeGrid
namespace Sift

lemma stepW_compare {l i : ℕ} (h : l ≤ i) : 1/(stepW i:ℝ) ≤ 1/(stepW l:ℝ) := by
  have hh : stepW l ≤ stepW i := Nat.ceil_mono (exp_le_exp.mpr
    (pow_le_pow_right₀ (by norm_num) h))
  exact one_div_le_one_div_of_le ((exp_pos _).trans_le (stepW_left _)) (Nat.cast_le.mpr hh)

lemma price {E a D M p R X Y H β : ℝ} (hH : 0 ≤ H) (hp : 0 ≤ p)
    (hM : 0 ≤ M) (hX : 0 ≤ X)
    (hY : Y ≤ (exp (1+4*D)+1)*β*(X+p*M))
    (hb : H * β ≤ E/sqrt (sqrt a)*p*R) :
    H*Y ≤ ((exp (1+4*D)+1)*E)/sqrt (sqrt a)*p*R*(X+p*M) := by
  apply (mul_le_mul_of_nonneg_left hY hH).trans
  convert mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (exp (1+4*D)+1)*(X+p*M) by positivity) using 1 <;> ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem last : Last := by
  intro z hz
  obtain ⟨B,hB,hchoice⟩ := pre_layers_eventually
  obtain ⟨D,hD,hpack⟩ := step_pack hB
  obtain ⟨start,hs⟩ := eventually_atTop.mp hpack
  obtain ⟨l₀,h₀,hst,E,hE,hch⟩ := ((eventually_ge_atTop start).and
    ((stage_eventually hz).and (hchoice (D+1) (by linarith)))).exists
  refine ⟨(exp (1+4*D)+1)*E,by positivity,?_⟩
  filter_upwards [hst,hch] with Y h₁ h₂ ε δ c C he he' hd hc hC
  filter_upwards [h₁ (C:=C) he he' hd hc,h₂ (ε:=ε) (δ:=δ) (c:=c) (C:=C) hz,
    pre_lift (m:=freezeStep Y) (z:=z) (ε:=ε) (δ:=δ) (C:=C) hc,
    eventually_ge_atTop (1:ℝ)] with t hstage hget hlift ht
  intro q g a ha hu e f hef j
  obtain ⟨l,u,I,hl,hlu,ha',hbudget,htop,hh,hgood,hlog,hband,hβ⟩ := hget q a ha hu
  obtain ⟨k,A,ν,hall,hdis,hmon,hvalid,hsq,hpay⟩ := hs l (h₀.trans hl) u hlu I hlog hband
  have hseen : seen A k = I := hall
  have rows : Rows A ν k l u D := ⟨hdis,hmon,by rw [hseen]; exact hvalid,hsq⟩
  rw [← hseen] at hgood hβ
  have hrun {N : ℕ} [Fintype (Γ N)] (hn : g.n ≤ N) (hn' : principalGrid N ≤ principalGrid g.n)
      (i : ℕ) (hi : l ≤ i) (hi' : i ≤ u) : Stage q N e f j a i :=
    hstage q g hn hn' i (hl.trans hi) ((stepLog_mono hi').trans htop)
      a ((stepW_compare hi).trans ha') hu e f hef j
  have hrow {N : ℕ} [Fintype (Γ N)] (hn : g.n ≤ N) (hn' : principalGrid N ≤ principalGrid g.n)
      (b : ℕ) (hb : b < k) : Stage q N e f j a (ν b) := by
    obtain ⟨hi,hi'⟩ := mem_Ico.mp (hvalid b hb).1
    exact hrun hn hn' (ν b) hi hi'.le
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  have hsp : D * stepLog u ≤ highK t * log (t^100) := le_trans
    (mul_le_mul_of_nonneg_right (by linarith only : D ≤ D+1) (stepLog_pos u).le) hbudget
  obtain ⟨N,hN,hn,hn',W,hW,J,hJ,hF,hsize,hinside⟩ :=
    hlift q g j k A (fun b => stepLog (ν b+1))
      (fun b hb => rows.group hb (hrow le_rfl le_rfl b hb) hgood) (hpay.trans hsp)
  refine ⟨N,hN,hn,hn',W,hW,J,hJ,hF,?_⟩
  have top := hrun hn hn' u hlu le_rfl
  have hh' : 10*(highK t*log (t^100)) ≤ exp ((2:ℝ)^u) := by
    rw [← mul_assoc];exact hh
  have ans := rows.both (hrow hn hn') top hh' hgood hsize hinside
  have hlog' : 0 ≤ log (t^100) := log_nonneg (one_le_pow₀ ht)
  exact price (by unfold highStart;positivity) top.ready.density.le top.ready.mass
    (sum_nonneg fun _ _ => sq_nonneg _) ans hβ

end Sift

end Aux
end
end Seven
end

